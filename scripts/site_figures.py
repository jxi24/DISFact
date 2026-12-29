"""Draw the diagrams of the documentation site: python3 scripts/site_figures.py  (writes site/figures/*.svg)."""
import math
import os

OUT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "site", "figures")


def path(d, extra=""):
    return f'<path d="{d}" fill="none" stroke="currentColor" stroke-width="2" {extra}/>'


def quark(x1, y1, x2, y2):
    a = math.degrees(math.atan2(y2 - y1, x2 - x1))
    mx, my = (x1 + x2) / 2, (y1 + y2) / 2
    return path(f"M{x1} {y1}L{x2} {y2}") + f'<path d="M7 0L-5 -5.5L-5 5.5Z" fill="currentColor" transform="translate({mx:.1f} {my:.1f}) rotate({a:.1f})"/>'


def wave(x1, y1, x2, y2, amp=5, n=None):
    L = math.hypot(x2 - x1, y2 - y1)
    n = n or max(3, round(L / 18))
    ux, uy = (x2 - x1) / L, (y2 - y1) / L
    p = []
    for i in range(n * 12 + 1):
        s = i / (n * 12)
        o = amp * math.sin(2 * math.pi * n * s)
        p.append(f"{x1 + s * L * ux - o * uy:.1f} {y1 + s * L * uy + o * ux:.1f}")
    return path("M" + "L".join(p))


def gluon(pts, r=6, extra=""):
    """coil along a polyline given as a function t -> (x, y) sampled in pts"""
    d = [0]
    for a, b in zip(pts, pts[1:]):
        d.append(d[-1] + math.hypot(b[0] - a[0], b[1] - a[1]))
    n = max(3, round(d[-1] / 13))

    def at(s):
        i = max(j for j in range(len(d)) if d[j] <= s + 1e-9)
        i = min(i, len(pts) - 2)
        f = (s - d[i]) / (d[i + 1] - d[i])
        (x, y), (u, v) = pts[i], pts[i + 1]
        q = d[i + 1] - d[i]
        return x + f * (u - x), y + f * (v - y), (u - x) / q, (v - y) / q

    out = []
    for i in range(n * 20 + 1):
        t = i / 20
        ph = 2 * math.pi * t
        s = min(max(d[-1] * t / n - r * math.sin(ph) * min(1, 4 * t / n, 4 * (1 - t / n)), 0), d[-1])
        o = r * (1 - math.cos(ph))
        x, y, ux, uy = at(s)
        out.append(f"{x + o * uy:.1f} {y - o * ux:.1f}")
    return path("M" + "L".join(out), extra)


def line(x1, y1, x2, y2, n=1):
    return [(x1 + (x2 - x1) * i / n, y1 + (y2 - y1) * i / n) for i in range(n + 1)]


def quad(a, c, b, n=40):
    return [tuple((1 - t) ** 2 * a[k] + 2 * t * (1 - t) * c[k] + t * t * b[k] for k in (0, 1)) for t in (i / n for i in range(n + 1))]


def text(x, y, s, size=15, anchor="middle", fill="currentColor", extra=""):
    return f'<text x="{x}" y="{y}" font-size="{size}" text-anchor="{anchor}" fill="{fill}" {extra}>{s}</text>'


def region(x, y, w, h, color, rx=16):
    return f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{rx}" fill="{color}" fill-opacity=".13" stroke="{color}" stroke-width="1.5"/>'


def blob(cx, cy, rx=105, ry=26):
    return f'<ellipse cx="{cx}" cy="{cy}" rx="{rx}" ry="{ry}" fill="currentColor" fill-opacity=".16" stroke="currentColor" stroke-width="2"/>' + text(cx - rx * .55, cy + 5, "T")


def cut(x, y1, y2):
    return path(f"M{x} {y1}L{x} {y2}", 'stroke-dasharray="7 6"')


def dot(x, y):
    return f'<circle cx="{x}" cy="{y}" r="3.5" fill="currentColor"/>'


def save(name, w, h, title, body):
    os.makedirs(OUT, exist_ok=True)
    with open(os.path.join(OUT, name + ".svg"), "w", encoding="utf-8") as f:
        f.write(f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" role="img" aria-label="{title}" font-family="inherit">\n' + "\n".join(body) + "\n</svg>\n")


def handbag(x, photons=True):
    """struck line at y = 90 between x-65 and x+65, target blob at y = 235"""
    a, b = x - 65, x + 65
    out = [quark(a, 212, a, 90), quark(a, 90, x, 90), quark(x, 90, b, 90), quark(b, 90, b, 212), blob(x, 235), cut(x, 30, 285), dot(a, 90), dot(b, 90)]
    if photons:
        out += [wave(a - 75, 40, a, 90), wave(b, 90, b + 75, 40)]
    return out


HARD, COL = "var(--hard)", "var(--col)"

save("handbag", 700, 300, "Handbag graph with its hard and collinear parts", [
    region(215, 58, 270, 62, HARD), region(205, 150, 290, 125, COL)] + handbag(350) + [
    text(195, 38, "γ*(q)", anchor="end"), text(505, 38, "γ*(q)", anchor="start"), text(272, 182, "k", anchor="end"),
    text(505, 94, "hard part H", anchor="start", fill=HARD), text(510, 217, "target-collinear part A", anchor="start", fill=COL),
    text(350, 22, "cut (final state)", 13)])

save("vertex-regions", 760, 330, "The two regions of a one-loop vertex correction", sum(([
    region(cx - 175, *r1, HARD), region(cx - 150, *r2, COL)] + handbag(cx) + [
    gluon(quad((cx - 65, 165), (cx - 25, 160), (cx - 28, 90))), dot(cx - 65, 165), dot(cx - 28, 90), text(cx, 318, cap, 14)]
    for cx, r1, r2, cap in ((190, (58, 350, 122), (192, 300, 82), "gluon hard: contributes to C"),
                            (570, (58, 350, 62), (127, 300, 147), "gluon collinear: contributes to f"))), []))

save("wilson", 760, 320, "A longitudinal gluon from the target moves from the hard line to the Wilson line", handbag(185) + [
    gluon(line(155, 210, 155, 90)), dot(155, 90), text(380, 160, "→", 34), text(380, 190, "sum of graphs", 13), text(185, 312, "attached to the struck quark", 14)] + [
    quark(505, 212, 505, 90), quark(635, 90, 635, 212), blob(570, 235), cut(570, 30, 285), path("M505 87L635 87"), path("M505 93L635 93"),
    gluon(line(540, 210, 540, 93)), dot(540, 90), text(570, 72, "Wilson line n", 14, extra='dx="62"'), text(570, 312, "attached to the Wilson line", 14)])


def box(x, y, w, h, a, b="", c="currentColor"):
    return (f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="6" fill="{c}" fill-opacity=".09" stroke="{c}" stroke-width="1.5"/>'
            + text(x + w / 2, y + (h / 2 + 5 if not b else h / 2 - 4), a, 15, extra='font-weight="600"') + (text(x + w / 2, y + h / 2 + 16, b, 12.5) if b else ""))


def arrow(x1, y1, x2, y2):
    a = math.degrees(math.atan2(y2 - y1, x2 - x1))
    return path(f"M{x1} {y1}L{x2} {y2}") + f'<path d="M0 0L-10 -5L-10 5Z" fill="currentColor" transform="translate({x2} {y2}) rotate({a:.1f})"/>'


save("logic", 760, 372, "How the hypotheses lead to the theorem", [
    box(20, 16, 220, 56, "H4, H5", "power counting, accuracy", COL), box(270, 16, 220, 56, "H1", "finite limits as ε → 0", COL),
    box(520, 16, 220, 56, "H2, H3", "MS-bar scheme, target", COL),
    box(20, 124, 220, 60, "Remainder is small", "P3: r(Γ) = O((m/Q)ᵖ logᴺ)", HARD), box(270, 124, 220, 60, "Same UV treatment", "R.15: 4-d versus MS-bar", HARD),
    box(520, 124, 220, 60, "Regions = C ⊗ f", "P4: Ward step, matching", HARD),
    box(190, 252, 380, 68, "F = C ⊗ f + O((m/Q)ᵖ logᴺ(Q/m))", "P5.1: through one loop, quark channels", "var(--ok)"),
    arrow(130, 72, 130, 122), arrow(380, 72, 380, 122), arrow(630, 72, 630, 122), arrow(490, 60, 540, 122), arrow(520, 60, 470, 122), arrow(210, 72, 300, 122),
    arrow(130, 184, 250, 250), arrow(380, 184, 380, 250), arrow(630, 184, 510, 250),
    text(20, 350, "assumed", 13, "start", COL), text(100, 350, "proved in Lean", 13, "start", HARD), text(215, 350, "the theorem", 13, "start", "var(--ok)")])
