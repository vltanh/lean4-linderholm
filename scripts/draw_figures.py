"""Render the heptagon and its optimal enclosures as repository SVGs."""

from math import atan, atan2, cos, floor, hypot, isclose, pi, sin, sqrt, tan
from pathlib import Path

OUT = Path(__file__).resolve().parents[1] / "docs" / "figures"
P = pi / 7
L = P / 2
RADIUS = 1 / (2 * cos(L))
VERTICES = [(RADIUS * cos(2 * j * P), RADIUS * sin(2 * j * P)) for j in range(7)]
BODY_AREA = (pi - 7 * tan(L)) / 2

STYLE = """
  text { font: 16px system-ui, sans-serif; fill: #203248; }
  .title { font-size: 20px; font-weight: 650; }
  .muted { fill: #4a6177; }
  .body { fill: #d7ecf5; stroke: #196681; stroke-width: 2.5; }
  .triangle { fill: #fff1da; stroke: #9d4c19; stroke-width: 2.5; stroke-linejoin: round; }
  .contact { fill: #9d4c19; stroke: #fff; stroke-width: 1.5; }
  .vertex { fill: #196681; stroke: #fff; stroke-width: 1.3; }
  .guide { fill: none; stroke: #577289; stroke-width: 1.5; }
  .dashed { stroke-dasharray: 5 4; }
  .accent { fill: none; stroke: #9d4c19; stroke-width: 2.6; }
"""


def xy(point):
    return f"{point[0]:.3f},{point[1]:.3f}"


def path(points, css, closed=False):
    end = " Z" if closed else ""
    return f'<path class="{css}" d="M {" L ".join(map(xy, points))}{end}"/>'


def dot(point, css, radius=4):
    x, y = point
    return f'<circle class="{css}" cx="{x:.3f}" cy="{y:.3f}" r="{radius}"/>'


def label(x, y, text, css="", anchor="start"):
    return f'<text x="{x}" y="{y}" class="{css}" text-anchor="{anchor}">{text}</text>'


def heptagon(to_svg, scale):
    vertices = [to_svg(*point) for point in VERTICES]
    # Each boundary arc has unit radius and joins consecutive disk centers.
    arcs = " ".join(f"A {scale} {scale} 0 0 0 {xy(point)}" for point in vertices[1:] + vertices[:1])
    return f'<path class="body" d="M {xy(vertices[0])} {arcs} Z"/>'


def support_point(angle):
    sector = floor((angle + L) / (2 * P))
    if angle - 2 * P * sector <= L:
        return VERTICES[sector % 7]
    x, y = VERTICES[(sector + 4) % 7]
    return x + cos(angle), y + sin(angle)


def support(angle):
    x, y = support_point(angle)
    return x * cos(angle) + y * sin(angle)


def right_minimum():
    a = 4 * sin(L) ** 2
    d = 2 * sin(L) * sin(2 * P)
    e = 2 * sin(L) * cos(2 * P)

    def equation(z):
        return z + (z * z - 1) / hypot(1, z) - (z * z - a) / sqrt(z * z - 2 * d * z + a)

    lo, hi = 1.11, 1.13
    assert equation(lo) < 0 < equation(hi)
    for _ in range(55):
        z = (lo + hi) / 2
        if equation(z) < 0:
            lo = z
        else:
            hi = z
    z = (lo + hi) / 2
    return atan(e / (z - d)), atan(z)


def isosceles_minimum():
    u = sqrt(2) - 2 * sin(L) * sin(L / 2)
    v = 2 * cos(L) * sin(L / 2)
    # Rotate an isosceles leg maximum by P to get a minimum,
    # then subtract the angle from the leg to the hypotenuse normal.
    return atan2(v, u) + P - pi / 4, pi / 4


def enclosure_panel(origin_x, t, alpha, title, expected_ratio):
    a, b = support(t + pi), support(t + 3 * pi / 2)
    c, s = cos(alpha), sin(alpha)
    h = support(t + alpha) + c * a + s * b
    x_leg, y_leg = h / c, h / s
    ratio = x_leg * y_leg / (2 * BODY_AREA)
    assert isclose(ratio, expected_ratio, rel_tol=1e-12)
    scale, origin_y = 145, 330

    def plot(x, y):
        return origin_x + scale * x, origin_y - scale * y

    def leg_coordinates(x, y):
        return x * cos(t) + y * sin(t) + a, -x * sin(t) + y * cos(t) + b

    def plot_body(x, y):
        return plot(*leg_coordinates(x, y))

    contacts = [leg_coordinates(*support_point(angle)) for angle in (t + pi, t + 3 * pi / 2, t + alpha)]
    assert abs(contacts[0][0]) < 1e-12
    assert abs(contacts[1][1]) < 1e-12
    assert abs(c * contacts[2][0] + s * contacts[2][1] - h) < 1e-12
    return [
        label(origin_x + 115, 40, title, "title", "middle"),
        label(origin_x + 115, 65, f"Area ratio ≈ {ratio:.10f}", "muted", "middle"),
        path([plot(0, 0), plot(x_leg, 0), plot(0, y_leg)], "triangle", closed=True),
        heptagon(plot_body, scale),
        path([plot(.105, 0), plot(.105, .105), plot(0, .105)], "accent"),
        *(dot(plot(*contact), "contact", 5) for contact in contacts),
    ]


def write_svg(name, width, height, title, description, elements):
    contents = "\n  ".join(elements)
    (OUT / name).write_text(
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" '
        'role="img" aria-labelledby="title desc">\n'
        f'  <title id="title">{title}</title>\n  <desc id="desc">{description}</desc>\n'
        f'  <style>{STYLE}</style>\n'
        f'  <rect width="{width}" height="{height}" rx="12" fill="#f7fafc"/>\n'
        f'  {contents}\n</svg>\n',
        encoding="utf-8",
    )


def draw_enclosures():
    elements = [
        *enclosure_panel(58, *right_minimum(), "Right triangle", 1.8759621693976204),
        *enclosure_panel(378, *isosceles_minimum(), "Isosceles right triangle", 1.8841974735258338),
    ]
    write_svg(
        "optimal-enclosures.svg", 660, 354,
        "Optimal right-triangle enclosures of the regular Reuleaux heptagon",
        "Two supporting triangles at the same scale enclose the blue heptagon. "
        "Orange dots mark the contacts with the sides.",
        elements,
    )


def draw_construction():
    scale = 186

    def plot(x, y):
        return 180 + scale * x, 143 - scale * y

    left, right = RADIUS - 1, RADIUS
    x_left, _ = plot(left, 0)
    x_right, _ = plot(right, 0)
    arc_start, arc_end = (plot(*VERTICES[index]) for index in (3, 4))
    elements = [
        heptagon(plot, scale),
        path([plot(*v) for v in VERTICES], "guide dashed", closed=True),
        f'<path class="accent" d="M {xy(arc_start)} A {scale} {scale} 0 0 0 {xy(arc_end)}"/>',
        *(dot(plot(*v), "vertex") for v in VERTICES),
        path([plot(left, 0), plot(right, 0)], "accent"),
        path([(x_left, 34), (x_left, 263)], "guide dashed"),
        path([(x_right, 34), (x_right, 263)], "guide dashed"),
        path([(x_left, 251), (x_right, 251)], "guide"),
        path([(x_left + 7, 247), (x_left, 251), (x_left + 7, 255)], "guide"),
        path([(x_right - 7, 247), (x_right, 251), (x_right - 7, 255)], "guide"),
        label((x_left + x_right) / 2, 279, "Width 1", "muted", "middle"),
        label(343, 95, "Regular Reuleaux heptagon", "title"),
        dot((359, 130), "vertex"),
        label(387, 136, "Centers of the unit disks"),
        path([(343, 166), (375, 166)], "accent"),
        label(387, 172, "A boundary arc and its radius"),
    ]
    write_svg(
        "reuleaux-heptagon.svg", 660, 300, "The regular Reuleaux heptagon",
        "The dashed polygon joins the centers of the unit disks. The arc on the left "
        "has its center at the rightmost vertex. Parallel supports are one unit apart.",
        elements,
    )


if __name__ == "__main__":
    OUT.mkdir(parents=True, exist_ok=True)
    draw_enclosures()
    draw_construction()
