"""Replay the frozen 64-gon certificate using only Python rational arithmetic.

This development check is not a Lean import, proof premise, or trusted oracle.
The mathematical proof is in docs/unrestricted/refined-roof.md; all certificate
entries are explicit rational data. Running this does not run Lean or a build.
"""
from fractions import Fraction as F
from pathlib import Path
import argparse
import json


def determinant(a, b):
    return a[0] * b[1] - a[1] * b[0]


def difference(a, b):
    return (a[0] - b[0], a[1] - b[1])


def replay(path):
    data = json.loads(Path(path).read_text())
    vertices = [tuple(map(F, point)) for point in data['vertices']]
    n = len(vertices)
    assert n == 64 and len(set(vertices)) == n
    assert set(vertices) == {(-x, y) for x, y in vertices}
    for i in range(n):
        edge = difference(vertices[(i + 1) % n], vertices[i])
        assert all(determinant(edge, difference(p, vertices[i])) >= 0 for p in vertices)
        assert determinant(edge, difference(vertices[(i + 2) % n], vertices[(i + 1) % n])) > 0
    area = sum(determinant(vertices[i], vertices[(i + 1) % n]) for i in range(n)) / 2
    assert area > 0 and area == F(data['area'])
    ratio = F(data['strict_ratio_lower_bound'])
    product = F(data['target_product'])
    assert ratio == F(633277, 312500) and 2 * product == ratio * area
    margins = []
    assert sorted(chart['sign'] for chart in data['charts']) == [-1, 1]
    for chart in data['charts']:
        sign = chart['sign']
        cursor = F(-1)
        for row in chart['rows']:
            left, right = map(F, row['interval'])
            assert left == cursor and left < right <= 1
            cursor = right
            i, j, k = (row[name] for name in ['i', 'j', 'k'])
            assert all(0 <= index < n for index in [i, j, k])
            tau = F(row['tau'])
            assert 0 <= tau <= 1
            z = tuple((1 - tau) * vertices[k][a] + tau * vertices[(k + 1) % n][a] for a in range(2))
            x = [sign * (z[0] - vertices[i][0]), sign * (z[1] - vertices[i][1])]
            y = [sign * (z[1] - vertices[j][1]), -sign * (z[0] - vertices[j][0])]
            coefficients = [x[0] * y[0] - product, x[0] * y[1] + x[1] * y[0], x[1] * y[1] - product]
            assert x == list(map(F, row['X']))
            assert y == list(map(F, row['Y']))
            assert coefficients == list(map(F, row['Q']))
            assert all(a + b * t >= 0 for a, b in [x, y] for t in [left, right])
            c, b, a = coefficients
            assert a < 0  # Every quadratic in this particular certificate is concave.
            minimum = min(c + b * t + a * t * t for t in [left, right])
            assert minimum == F(row['minimum']) and minimum > 0
            margins.append(minimum)
        assert cursor == 1
    assert len(margins) == 311
    # Published explicit containing triangle / published polygon area.
    prior_upper = F(6368386456630823524, 3142577444171462949)
    assert ratio > prior_upper
    base_halfwidth = 10 ** 12
    top = max(y for x, y in vertices)
    assert top == 1523566217182
    assert all(abs(x) <= y + base_halfwidth for x, y in vertices)
    own_upper = (top + base_halfwidth) ** 2 / area
    assert own_upper < F(4052973, 2000000)
    return {
        'vertices': n,
        'area': str(area),
        'ratio_lower_bound': str(ratio),
        'rows': len(margins),
        'minimum_quadratic_margin': str(min(margins)),
        'uniform_ratio_margin_decimal': float(min(margins) / area),
        'prior_32gon_upper_bound': str(prior_upper),
        'strict_improvement': str(ratio - prior_upper),
        'explicit_upper_bound': str(own_upper),
        'explicit_upper_bound_decimal': float(own_upper),
        'verification': 'exact rational development replay; no Lean/kernel verification',
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', nargs='?', default=str(Path(__file__).with_name('refined_roof_64_certificate.json')))
    args = parser.parse_args()
    print(json.dumps(replay(args.certificate), indent=2))


if __name__ == '__main__':
    main()
