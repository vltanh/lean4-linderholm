"""Support-height searches beyond the two-parameter continuum roof.

Exploration only. A finite family of triangle inequalities is never accepted
as a proof of an unrestricted minimum. Final polygons are separately checked
by dense-angle minimization and flush-side quartic enumeration.
No Lean, Lake, compilation, build, kernel replay, or CI is invoked.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

import numpy as np
from scipy.optimize import brentq, linprog, minimize
from scipy.spatial import ConvexHull

from continuum_sharp import Roof
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from unrestricted_search import (frame_areas, minimum_area, polygon_area,
                                 flush_minimum_area, leg_angles)

TAU = 2 * np.pi


def normal_system(roof, curve_points=20, corner_normals=48, near_edge=0.):
    ts = np.r_[np.linspace(0, roof.tc, curve_points),
               np.linspace(roof.tc, roof.ts, max(4, curve_points // 2))]
    angles = np.r_[np.arange(corner_normals) * TAU / corner_normals,
                   np.arctan2(np.ones_like(ts), ts),
                   np.pi - np.arctan2(np.ones_like(ts), ts),
                   -np.arctan(roof.d/roof.h),
                   np.pi + np.arctan(roof.d/roof.h), 3*np.pi/2]
    if near_edge:
        primary = np.array([-np.arctan(roof.d/roof.h),
                            np.pi+np.arctan(roof.d/roof.h), 3*np.pi/2])
        angles = np.r_[angles, primary-near_edge, primary+near_edge]
    angles = np.sort(np.unique(np.round(angles % TAU, 12)))
    gaps = (np.roll(angles, -1) - angles) % TAU
    assert gaps.min() > 1e-10 and gaps.max() < np.pi
    normals = np.column_stack([np.cos(angles), np.sin(angles)])
    count = len(angles)
    Q = np.zeros((count, count))
    for i in range(count):
        j = (i + 1) % count
        cot = 1 / np.tan(gaps[i])
        csc = 1 / np.sin(gaps[i])
        Q[i, i] -= cot
        Q[j, j] -= cot
        Q[i, j] += csc
        Q[j, i] += csc
    corners = np.array([[-1., 0.], [1., 0.],
                        [-roof.b, roof.h], [roof.b, roof.h]])
    support = []
    for nx, ny in normals:
        value = np.max(corners @ [nx, ny])
        if ny > 0:
            slope = abs(nx) / ny
            if slope <= roof.tc:
                if slope < 1e-13:
                    x, y = 0., roof.y0
                else:
                    x = brentq(lambda x: roof.central_t(x) - slope,
                               0., roof.xc + 1e-10)
                    y = roof.central(x)
                value = max(value, abs(nx)*x + ny*y)
            elif slope <= roof.ts:
                x, y = roof.parabola(slope)
                value = max(value, abs(nx)*x + ny*y)
        support.append(value)
    return angles, normals, Q, np.array(support)


def polygon_from_support(normals, heights):
    nxt = np.roll(normals, -1, axis=0)
    det = normals[:, 0]*nxt[:, 1] - normals[:, 1]*nxt[:, 0]
    hh = np.roll(heights, -1)
    vertices = np.column_stack([
        (heights*nxt[:, 1] - hh*normals[:, 1])/det,
        (normals[:, 0]*hh - nxt[:, 0]*heights)/det])
    # Zero-length edges and rounding at corners can produce duplicate points.
    return vertices[ConvexHull(vertices).vertices]


def support_rows(angles, vectors):
    vectors = np.atleast_2d(vectors)
    phi = np.arctan2(vectors[:, 1], vectors[:, 0]) % TAU
    mag = np.linalg.norm(vectors, axis=1)
    i = (np.searchsorted(angles, phi, side='right') - 1) % len(angles)
    j = (i + 1) % len(angles)
    gap = (angles[j] - angles[i]) % TAU
    part = (phi - angles[i]) % TAU
    rows = np.zeros((len(vectors), len(angles)))
    rows[np.arange(len(vectors)), i] += mag*np.sin(gap-part)/np.sin(gap)
    rows[np.arange(len(vectors)), j] += mag*np.sin(part)/np.sin(gap)
    return rows


def frame_minimizing_aspects(p, theta):
    c, s = np.cos(theta), np.sin(theta)
    x = c[:, None]*p[:, 0] + s[:, None]*p[:, 1]
    y = -s[:, None]*p[:, 0] + c[:, None]*p[:, 1]
    x -= x.min(axis=1)[:, None]
    y -= y.min(axis=1)[:, None]
    dx = np.roll(x, -1, axis=1) - x
    dy = np.roll(y, -1, axis=1) - y
    aa, bb = dx*dy, x*dy + y*dx
    with np.errstate(divide='ignore', invalid='ignore'):
        t = np.where(aa < -1e-16, np.clip(-bb/(2*aa), 0., 1.), 0.)
    xx, yy = x + t*dx, y + t*dy
    j = np.argmax(xx*yy, axis=1)
    return xx[np.arange(len(theta)), j]/yy[np.arange(len(theta)), j]


def triangle_rows(angles, p, theta):
    theta = np.array(theta)
    u = np.column_stack([np.cos(theta), np.sin(theta)])
    v = np.column_stack([-np.sin(theta), np.cos(theta)])
    aspect = frame_minimizing_aspects(p, theta)
    return (support_rows(angles, -u)
            + aspect[:, None]*support_rows(angles, -v)
            + support_rows(angles, u + aspect[:, None]*v)) / np.sqrt(2*aspect[:, None])


def active_angles(roof, count=80, support_angles=None):
    x = np.linspace(0, roof.xc, count)
    y = np.array([roof.central(xx) for xx in x])
    central = np.arctan2((1-x*x+y*y)/2, x*y)/2
    outer = np.pi - np.arctan(np.linspace(roof.tc, roof.ts, count))
    first = np.r_[central, outer, np.arctan(roof.d/roof.h)]
    result = list(np.r_[first, (np.pi/2-first) % TAU])
    # Include the exact active triangle corresponding to every tangent line
    # used in the outer polygon, rather than only a nearby angular grid point.
    for phi in ([] if support_angles is None else support_angles):
        nx, ny = np.cos(phi), np.sin(phi)
        if ny <= 0:
            continue
        slope = abs(nx)/ny
        if slope <= roof.tc:
            x = 0. if slope < 1e-13 else brentq(
                lambda xx: roof.central_t(xx)-slope, 0., roof.xc+1e-10)
            x *= np.sign(nx)
            y = roof.central(abs(x))
            result.append(float(np.arctan2((1-x*x+y*y)/2, x*y)/2))
        elif slope <= roof.ts:
            result.append(float((np.pi-np.arctan(slope)) if nx >= 0
                                else (3*np.pi/2+np.arctan(slope))))
    return np.array(result)


def numerical_validate(p, mesh=8192):
    area = polygon_area(p)
    direct, theta = minimum_area(p, mesh=mesh)
    flush = flush_minimum_area(p)
    return {'vertices': p.tolist(), 'vertex_count': len(p), 'area': area,
            'dense_ratio': direct/area, 'dense_angle': float(theta),
            'flush_ratio': flush[0]/area, 'agreement_error': abs(direct-flush[0])/area}


def run(args):
    roof = Roof(1.0920021672677134, 1.46954842346277)
    angles, normals, Q, initial = normal_system(roof, args.curve_points,
                                               args.corner_normals, args.near_edge)
    heights = initial.copy()
    initial_polygon = polygon_from_support(normals, heights)
    target = np.sqrt(2*roof.M)
    theta = np.unique(np.r_[np.arange(args.mesh)*TAU/args.mesh,
                            active_angles(roof, max(80, args.curve_points*4), angles),
                            leg_angles(initial_polygon)])
    A = triangle_rows(angles, initial_polygon, theta)
    # Support interpolation is a globally valid linear formula on the cone
    # Qh>=0 of convex polygons with this fixed normal system.
    best = initial_polygon.copy()
    best_ratio = minimum_area(best, mesh=2048)[0]/polygon_area(best)
    history = []
    for iteration in range(args.rounds):
        length = Q @ heights
        residual = A @ heights - target
        matrices = np.vstack([-Q, -A])
        rhs = np.r_[length, residual]
        translation = normals.T
        lp = linprog(length, A_ub=matrices, b_ub=rhs,
                     A_eq=translation, b_eq=np.zeros(2),
                     bounds=[(-args.radius, args.radius)]*len(heights),
                     method='highs', options={'dual_feasibility_tolerance':1e-9,
                                              'primal_feasibility_tolerance':1e-9})
        if not lp.success:
            history.append({'round': iteration, 'lp_failed': lp.message})
            break
        if iteration == 0 and args.dual_output:
            dual_path = Path(args.dual_output)
            if dual_path.exists():
                raise ValueError('Refusing to overwrite existing dual data')
            np.savez(dual_path, angles=angles, normals=normals, heights=heights,
                     Q=Q, triangle_rows=A, triangle_angles=theta,
                     triangle_weights=-lp.ineqlin.marginals[len(heights):],
                     convexity_weights=-lp.ineqlin.marginals[:len(heights)],
                     equality_weights=lp.eqlin.marginals,
                     lower_weights=lp.lower.marginals,
                     upper_weights=lp.upper.marginals,
                     initial_step=lp.x, target=target)
        step = lp.x
        qp_status = None
        if args.quadratic:
            constraint = {'type': 'ineq', 'fun': lambda z: rhs-matrices@z,
                          'jac': lambda z: -matrices}
            equality = {'type':'eq', 'fun':lambda z: translation@z,
                        'jac':lambda z: translation}
            result = minimize(lambda z: .5*(heights+z)@Q@(heights+z), step,
                              jac=lambda z: Q@(heights+z), method='SLSQP',
                              constraints=[constraint,equality],
                              bounds=[(-args.radius,args.radius)]*len(heights),
                              options={'ftol':2e-13,'maxiter':args.maxiter,'disp':False})
            step = result.x
            qp_status = {'success': bool(result.success), 'message': result.message,
                         'iterations': int(result.nit)}
        next_heights = heights + step
        p = polygon_from_support(normals, next_heights)
        area = polygon_area(p)
        actual, tmin = minimum_area(p, mesh=2048)
        ratio = actual / area
        record = {'round': iteration, 'linear_area_change': float(length@step),
                  'quadratic_area_change': float(length@step + .5*step@Q@step),
                  'support_convexity_minimum':float(np.min(Q@next_heights)),
                  'support_halfplane_violation':float(np.max(p@normals.T-next_heights)),
                  'triangle_constraint_slack':float(np.min(A@next_heights-target)),
                  'actual_area':area,'actual_triangle_area':actual,
                  'actual_ratio':ratio,'minimizing_angle':float(tmin),
                  'qp_status':qp_status}
        history.append(record)
        print(json.dumps(record), flush=True)
        if ratio > best_ratio:
            best, best_ratio = p.copy(), ratio
        # Refresh aspects and augment with a fresh angular separator.
        heights = next_heights
        theta = np.unique(np.r_[theta, tmin, leg_angles(p)])
        A = np.vstack([A, triangle_rows(angles, p, theta)])
        if np.max(np.abs(step)) < 1e-10:
            break
    return {'method':'fixed-normal support-height exchange search',
            'parameters': vars(args), 'normal_count':len(angles),
            'continuum_family_candidate_ratio':roof.ratio(),
            'initial_polygon':numerical_validate(initial_polygon),
            'history':history,'best_polygon':numerical_validate(best),
            'proof_status':'numerical exploration only; no sharpness certificate'}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--curve-points',type=int,default=16)
    ap.add_argument('--corner-normals',type=int,default=32)
    ap.add_argument('--mesh',type=int,default=256)
    ap.add_argument('--rounds',type=int,default=8)
    ap.add_argument('--radius',type=float,default=1e-4)
    ap.add_argument('--near-edge',type=float,default=0.,
                    help='Add this angular offset on both sides of base/flank normals')
    ap.add_argument('--quadratic',action='store_true')
    ap.add_argument('--maxiter',type=int,default=50)
    ap.add_argument('--output',required=True)
    ap.add_argument('--dual-output')
    args=ap.parse_args()
    dest=Path(args.output)
    if dest.exists():raise SystemExit('Refusing to overwrite an existing output file')
    report=run(args)
    dest.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'output':str(dest),'best_ratio':report['best_polygon']['flush_ratio'],
                      'agreement':report['best_polygon']['agreement_error']}),flush=True)


if __name__=='__main__':main()
