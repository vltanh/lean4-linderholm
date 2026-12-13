"""Exploratory unrestricted shape searches; none of the output is a proof.

This complements, rather than improves the certification in,
``refined_roof_64_certificate.json``.  The fixed-frame product computation and
the independent flush-side candidate calculation are imported from the
existing discovery module.  Every reported candidate is checked with both a
dense angular minimization and the separate floating-point quartic enumeration.

Examples (NumPy/SciPy, not Lean):
    python research/unrestricted/global_shape_search.py affine --output /tmp/affine.json
    python research/unrestricted/global_shape_search.py polygons --seed 41 --output /tmp/polygons.json
    python research/unrestricted/global_shape_search.py radial --seed 43 --output /tmp/radial.json
    python research/unrestricted/global_shape_search.py local --seed 47 --output /tmp/local.json

Numerical nonsmooth optimization and numerical root finding do not establish
global optimality, even in one of the finite-dimensional families below.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
import time

import numpy as np
from scipy.optimize import differential_evolution, minimize, minimize_scalar
from scipy.spatial import ConvexHull, QhullError

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from unrestricted_search import (  # noqa: E402
    flush_minimum_area,
    frame_areas,
    leg_angles,
    minimum_area,
    polygon_area,
)

HERE = Path(__file__).resolve().parent
TAU = 2 * np.pi


def convex_hull(points):
    points = np.asarray(points, dtype=float)
    return points[ConvexHull(points).vertices]


def load_roof():
    d = json.loads((HERE / "refined_roof_64_certificate.json").read_text())
    return np.asarray(d["vertices"], dtype=float) / d["scale"]


def sampled_ratio(points, mesh=192):
    p = convex_hull(points)
    a = polygon_area(p)
    angles = np.r_[np.arange(mesh) * TAU / mesh, leg_angles(p)]
    return float(np.min(frame_areas(p, angles)) / a)


def prescribed_vertical_side_ratio(points):
    """Independent section-width formula from the prescribed-side proof.

    For a polygon the vertical width is piecewise linear in x.  The two
    products are quadratic on each interval, so no numerical optimizer is
    needed.  Arithmetic here is still floating point.
    """
    p = convex_hull(points)
    knots = np.unique(p[:, 0])
    widths = []
    for x in knots:
        values = []
        for a, b in zip(p, np.roll(p, -1, axis=0)):
            if a[0] == b[0]:
                if x == a[0]:
                    values.extend([a[1], b[1]])
            elif min(a[0], b[0]) <= x <= max(a[0], b[0]):
                t = (x - a[0]) / (b[0] - a[0])
                values.append(a[1] + t * (b[1] - a[1]))
        widths.append(max(values) - min(values))
    maxima = []
    for sign, origin in ((1., knots[0]), (-1., knots[-1])):
        maximum = 0.
        for a, b, wa, wb in zip(knots[:-1], knots[1:], widths[:-1], widths[1:]):
            x0 = sign * (a - origin)
            dx = sign * (b - a)
            dw = wb - wa
            quadratic = dx * dw
            linear = x0 * dw + dx * wa
            ts = [0., 1.]
            if quadratic < 0:
                ts.append(float(np.clip(-linear / (2 * quadratic), 0., 1.)))
            maximum = max(maximum, *(float((x0 + t * dx) * (wa + t * dw)) for t in ts))
        maxima.append(maximum)
    return 2 * min(maxima) / polygon_area(p)


def validate(points, mesh=8192):
    """Two independent floating-point orientation procedures; not a certificate."""
    p = convex_hull(points)
    a = polygon_area(p)
    triangle, angle = minimum_area(p, mesh=mesh)
    flush = flush_minimum_area(p)
    return {
        "vertices": p.tolist(),
        "vertex_count": len(p),
        "area": a,
        "dense_mesh": mesh,
        "dense_ratio": triangle / a,
        "dense_angle": angle,
        "flush_ratio": flush[0] / a,
        "flush_kind": flush[1],
        "flush_contact": flush[2],
        "agreement_error": abs(triangle - flush[0]) / a,
    }


def orientation_minima(points, mesh=1024):
    """All local minima seen in a mesh augmented by polygon leg directions."""
    p = convex_hull(points)
    angles = np.unique(np.r_[np.arange(mesh) * TAU / mesh, leg_angles(p)])
    values = frame_areas(p, angles)
    found = []
    for i, value in enumerate(values):
        if value <= values[i - 1] and value <= values[(i + 1) % len(values)]:
            lo = angles[i - 1] if i else angles[-1] - TAU
            hi = angles[i + 1] if i + 1 < len(values) else angles[0] + TAU
            result = minimize_scalar(lambda a: frame_areas(p, a)[0],
                                     bounds=(lo, hi), method="bounded",
                                     options={"xatol": 1e-13})
            found.append(float(result.x % TAU))
            found.append(float(angles[i]))
    return found


def refine_free_points(points, maxiter=160, rounds=12, radius=.4):
    """Allow every vertex to move independently, with affine gauge fixed.

    Two endpoints of the lowest edge are held at (-1,0),(1,0).  The other
    vertices may move independently; convex hulls remove redundant points.
    The epigraph constraints include a uniform angular mesh, all current raw
    edge directions, and angular separators found after each optimization.
    The last set changes with the shape and is essential: optimizing against
    a fixed angular grid alone can produce spurious improvements.
    """
    p = convex_hull(points)
    # Pick the longest edge as a nonzero normalization segment.
    e = np.roll(p, -1, axis=0) - p
    i = np.argmax(np.linalg.norm(e, axis=1))
    p = np.roll(p, -int(i), axis=0)
    midpoint = (p[0] + p[1]) / 2
    u = (p[1] - p[0]) / np.linalg.norm(p[1] - p[0])
    v = np.array([-u[1], u[0]])
    p = (p - midpoint) @ np.column_stack([u, v])
    p /= np.linalg.norm(p[1] - p[0]) / 2
    fixed = np.array([[-1., 0.], [1., 0.]])
    start = p[2:].ravel()
    bounds = [(x - radius, x + radius) for x in start]
    # Every free point must stay above the distinguished support line.
    for j in range(1, len(bounds), 2):
        bounds[j] = (max(1e-6, bounds[j][0]), bounds[j][1])
    bounds += [(1.5, 2.2)]
    base_angles = list(np.arange(256) * TAU / 256) + orientation_minima(p)
    x = np.r_[start, minimum_area(p, mesh=512)[0] / polygon_area(p)]
    best_p = p.copy()
    best_ratio = float(x[-1])
    history = []

    def unpack(w):
        return np.vstack([fixed, w[:-1].reshape(-1, 2)])

    for iteration in range(rounds):
        def constraints(w):
            raw = unpack(w)
            pp = convex_hull(raw)
            edge = np.roll(raw, -1, axis=0) - raw
            aa = np.arctan2(edge[:, 1], edge[:, 0])
            angles = np.r_[base_angles, *(aa + k * np.pi / 2 for k in range(4))]
            return frame_areas(pp, angles) / polygon_area(pp) - w[-1]

        result = minimize(
            lambda w: -w[-1], x, method="SLSQP", bounds=bounds,
            constraints={"type": "ineq", "fun": constraints},
            options={"maxiter": maxiter, "ftol": 2e-10, "disp": False},
        )
        pp = convex_hull(unpack(result.x))
        m, angle = minimum_area(pp, mesh=2048)
        actual = m / polygon_area(pp)
        history.append({"round": iteration, "reported": result.x[-1],
                        "angular_ratio": actual, "success": bool(result.success),
                        "iterations": int(result.nit), "message": result.message})
        if actual > best_ratio:
            best_ratio, best_p = actual, pp.copy()
        x = result.x.copy()
        x[-1] = actual
        if result.x[-1] - actual < 5e-9:
            break
        base_angles.extend(orientation_minima(pp))
    # A nonsmooth constrained optimizer may return a worse shape, even after
    # reporting successful termination.  Preserve the best independently
    # minimized iterate, including the starting shape.
    return best_p, history


def run_affine(args):
    p = load_roof()

    def shape(w):
        a, shear = w
        return p @ np.array([[np.exp(a), 0.], [shear, np.exp(-a)]]).T

    result = differential_evolution(
        lambda w: -sampled_ratio(shape(w), mesh=256),
        [(-.9, .9), (-1.5, 1.5)], seed=args.seed, popsize=12,
        maxiter=args.maxiter, tol=1e-9, polish=False,
    )
    return [{"family": "all affine maps modulo similarity", "seed": args.seed,
             "parameters": result.x.tolist(), "evaluations": int(result.nfev),
             "validation": validate(shape(result.x))}]


def run_polygons(args):
    reports = []
    for n in (5, 6, 8, 12):
        def shape(w):
            return convex_hull(np.vstack([[[-1., 0.], [1., 0.]],
                                          np.asarray(w).reshape(-1, 2)]))

        bounds = [bound for _ in range(n - 2) for bound in [(-2., 2.), (.02, 3.5)]]

        def objective(w):
            try:
                return -sampled_ratio(shape(w))
            except (QhullError, FloatingPointError):
                return 0.

        result = differential_evolution(
            objective, bounds, seed=args.seed + n, popsize=8,
            maxiter=args.maxiter, tol=1e-8, polish=False,
        )
        p, history = refine_free_points(shape(result.x), maxiter=120, rounds=args.rounds)
        report = {"family": "independent free points above a fixed edge",
                  "point_budget": n, "seed": args.seed + n,
                  "evaluations": int(result.nfev), "refinement": history,
                  "validation": validate(p)}
        reports.append(report)
        print(json.dumps({"point_budget": n, "ratio": report["validation"]["flush_ratio"]}), flush=True)
    return reports


def run_radial(args):
    reports = []
    angles = np.arange(96) * TAU / 96
    directions = np.column_stack([np.cos(angles), np.sin(angles)])
    for top_degree in (4, 6, 9):
        basis = np.array([f(k * angles) for k in range(2, top_degree + 1)
                          for f in (np.cos, np.sin)])

        def shape(w):
            radius = np.exp(np.asarray(w) @ basis)
            return convex_hull(radius[:, None] * directions)

        result = differential_evolution(
            lambda w: -sampled_ratio(shape(w)),
            [(-.65, .65)] * len(basis), seed=args.seed + top_degree,
            popsize=7, maxiter=args.maxiter, tol=1e-8, polish=False,
        )
        report = {"family": "unconstrained asymmetric Fourier radial hull",
                  "top_degree": top_degree, "sample_count": 96,
                  "seed": args.seed + top_degree,
                  "parameters": result.x.tolist(),
                  "evaluations": int(result.nfev),
                  "validation": validate(shape(result.x))}
        reports.append(report)
        print(json.dumps({"degree": top_degree, "ratio": report["validation"]["flush_ratio"]}), flush=True)
    return reports


def run_local(args):
    rng = np.random.default_rng(args.seed)
    p = load_roof()
    # Retain base, shoulders, and selected roof points.  There is no reflection
    # constraint on perturbations or subsequent optimization.
    ordered = np.roll(p, -int(np.argmin(p[:, 1])), axis=0)
    indices = np.unique(np.r_[0, 1, 2, np.arange(3, len(ordered) - 1, 6), len(ordered) - 1])
    small = ordered[indices]
    reports = []
    for perturb in (0., .01, .05, .15):
        q = small.copy()
        if perturb:
            q[2:] += rng.normal(scale=perturb, size=q[2:].shape)
        pp, history = refine_free_points(q, maxiter=args.maxiter, rounds=args.rounds, radius=.25)
        report = {"family": "independent nonsymmetric vertex perturbations",
                  "seed": args.seed, "initial_noise": perturb,
                  "initial_vertex_count": len(convex_hull(q)),
                  "refinement": history, "validation": validate(pp)}
        reports.append(report)
        print(json.dumps({"noise": perturb, "ratio": report["validation"]["flush_ratio"]}), flush=True)
    return reports


def run_full_local(args):
    p = load_roof()
    reports = []
    for warp in (0., .005, -.01):
        q = p.copy()
        # This is not an affine transform: the quadratic horizontal warp and
        # cubic vertical warp allow reflection symmetry to break independently.
        q[:, 0] += warp * (q[:, 1] - .7) ** 2
        q[:, 1] += warp * q[:, 0] ** 3
        pp, history = refine_free_points(q, maxiter=args.maxiter, rounds=args.rounds, radius=.015)
        report = {"family": "64 independently moving vertices after asymmetric warp",
                  "seed": args.seed, "initial_warp": warp,
                  "initial_vertex_count": len(convex_hull(q)),
                  "refinement": history, "validation": validate(pp)}
        reports.append(report)
        print(json.dumps({"warp": warp, "ratio": report["validation"]["flush_ratio"]}), flush=True)
    return reports


def run_flatten(args):
    rng = np.random.default_rng(args.seed)
    families = [("roof", load_roof())]
    for n in (5, 8, 16, 32):
        for trial in range(4):
            angles = np.sort(rng.uniform(0., TAU, n))
            radial = np.exp(rng.uniform(-.5, .5, n))
            p = convex_hull(radial[:, None] * np.column_stack([np.cos(angles), np.sin(angles)]))
            families.append((f"random_{n}_{trial}", p))
    reports = []
    for name, p in families:
        ratios = []
        for epsilon in (1., .1, .01, .001, .0001):
            pp = p * [1., epsilon]
            flush = flush_minimum_area(pp)
            ratios.append({"epsilon": epsilon, "ratio": flush[0] / polygon_area(pp),
                           "contact": flush[2], "kind": flush[1]})
        reports.append({"family": name, "seed": args.seed,
                        "vertices_before_flattening": p.tolist(), "flattening": ratios,
                        "prescribed_vertical_side_ratio": prescribed_vertical_side_ratio(p),
                        "validation": validate(p * [1., .0001])})
        print(json.dumps({"family": name, "ratios": [q["ratio"] for q in ratios]}), flush=True)
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("experiment", choices=["affine", "polygons", "radial", "local", "full_local", "flatten"])
    parser.add_argument("--seed", type=int, default=41)
    parser.add_argument("--maxiter", type=int, default=220)
    parser.add_argument("--rounds", type=int, default=12)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists():
        raise FileExistsError("Choose a new output path; search data is never overwritten.")
    started = time.monotonic()
    reports = globals()["run_" + args.experiment](args)
    data = {"status": "numerical exploration only; no sharpness or global optimum claim",
            "experiment": args.experiment, "seed": args.seed,
            "elapsed_seconds": time.monotonic() - started,
            "reports": reports}
    args.output.write_text(json.dumps(data, indent=2) + "\n")
    print(json.dumps({"output": str(args.output), "seconds": data["elapsed_seconds"],
                      "best_ratio": max(r["validation"]["flush_ratio"] for r in reports)}), flush=True)


if __name__ == "__main__":
    main()
