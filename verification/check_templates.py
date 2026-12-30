"""Check the triangle templates for torus double cosets and for characteristic three.

Standard library only. A row is a triangle with one label on each of its cyclic edges
01, 12, 20. A label read against the increasing direction of a pair is inverted first.
Rows are developed by translation of the finite points; the last of eight points is fixed.
Every increasing pair must receive every label of the stated set exactly once.
"""
from itertools import combinations, product
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
DATA = json.loads((HERE / "templates.json").read_text())


def incidences(v, points, labels):
    """All (pair, label, reversed?) triples from one row under the translations."""
    m = v if v == 5 else 7
    assert len(set(points)) == 3 and set(points) <= set(range(v))
    for t in range(m):
        w = [x if x == 7 else (x + t) % m for x in points]
        for i in range(3):
            a, b = w[i], w[(i + 1) % 3]
            yield (min(a, b), max(a, b)), labels[i], a > b


def exact(v, rows, everything, inverse):
    seen = {}
    for points, labels in rows:
        for pair, x, back in incidences(v, points, labels):
            key = pair, inverse(x) if back else x
            seen[key] = seen.get(key, 0) + 1
    want = {(p, x) for p in combinations(range(v), 2) for x in everything}
    return seen == dict.fromkeys(want, 1)


def turn(seq, j):
    return [seq[(i + j) % 3] for i in range(3)]


def signed_templates():
    """Digits 2c, 2c+1 are the two cells of colour c. A seed may be rotated and conjugated."""
    seen = {}
    for mask, seeds, rows in DATA["eight_points"]:
        dec = []
        for r in rows:
            pts, t = r.split("/")
            a, j, s = map(int, t)
            dec.append((list(map(int, pts)), [int(c) ^ s for c in turn(seeds[a], j)]))
        inv = lambda x, mask=mask: x ^ (mask >> x // 2 & 1)
        assert exact(8, dec, range(6), inv)
        assert not exact(8, dec[:-1] + [dec[0]], range(6), inv)
        seen.setdefault(mask, set()).add(tuple(seeds))
    assert seen[1] == seen[7] == {("024",)} and set(seen) == {1, 3, 7}
    for a, b, c, d in product((0, 1), repeat=4):
        assert ("024", f"{a}{b}2", f"{4 + c}{4 + d}2") in seen[3]
        assert a == 0 or ("024", f"{a}{b}4", f"{2 + c}{2 + d}4") in seen[3]
    print("PASS", len(DATA["eight_points"]), "eight-point templates, all sign cases present")


def any_inversion():
    assert len(DATA["any_inversion"]) == 8
    for mask, rows in enumerate(DATA["any_inversion"]):
        dec = []
        for r in rows:
            pts, t = r.split("/")
            a, j, s = map(int, t)
            dec.append((list(map(int, pts)), [int(c) ^ s for c in turn(("024", "025")[a], j)]))
        assert exact(8, dec, range(6), lambda x: x ^ (mask >> x // 2 & 1))
    print("PASS all 8 inversion patterns with seeds 024 and 025")


class PSL:
    def __init__(self, p):
        self.p = p
        self.nonsquare = next(x for x in range(2, p) if pow(x, (p - 1) // 2, p) == p - 1)
        self.torus = {self.norm((a, 0, 0, pow(a, -1, p))) for a in range(1, p)}

    def norm(self, g):
        g = tuple(x % self.p for x in g)
        return min(g, tuple(-x % self.p for x in g))

    def mul(self, g, h):
        a, b, c, d = g
        e, f, k, m = h
        return self.norm((a * e + b * k, a * f + b * m, c * e + d * k, c * f + d * m))

    def inv(self, g):
        a, b, c, d = g
        return self.norm((d, -b, -c, a))

    def cell(self, g):
        return frozenset(self.mul(self.mul(s, g), t) for s in self.torus for t in self.torus)

    def conj(self, g):
        a, b, c, d = g
        return self.norm((a, b * self.nonsquare, c * pow(self.nonsquare, -1, self.p), d))


def exceptional_types():
    """The types with one zero among a, d, c. The seed is checked on group elements."""
    assert len(DATA["exceptional"]) == 2
    tested = []
    for p in (7, 19, 31, 43):
        G = PSL(p)
        x, m = (1, 1, -1, 0), (0, 1, -1, 1)
        seed = [G.norm(x), G.norm(m), G.inv(G.mul(x, m))]
        cells = [c for g in seed for c in (G.cell(g), G.cell(G.conj(g)))]
        zero = lambda g: g[0] * g[2] * g[3] == 0 and (g[0], g[3]) != (0, 0) and (g[1], g[2]) != (0, 0)
        every = {G.norm((a, b, c, d)) for a, c, d in product(range(p), repeat=3) for b in
                 ([(a * d - 1) * pow(c, -1, p) % p] if c else range(p) if a * d % p == 1 else [])}
        target = {g for g in every if zero(g) and not (g[1] == 0)}
        assert len(every) == p * (p * p - 1) // 2
        assert set().union(*cells) == target and sum(map(len, cells)) == len(target)
        inverse = {i: cells.index(frozenset(map(G.inv, c))) for i, c in enumerate(cells)}
        for v, rows in zip((5, 8), DATA["exceptional"]):
            dec = [(list(map(int, r.split("/")[0])), [c ^ int(r[-1]) for c in turn((0, 2, 4), int(r[4]))])
                   for r in rows]
            assert exact(v, dec, range(6), inverse.get)
        tested.append(p)
    print("PASS exceptional types at five and eight points, seed checked for p =", *tested)
    return tested


def field_of_seven():
    """Every element of PSL(2,7) with a, c, d nonzero, once on every pair."""
    assert len(DATA["field_of_seven"]) == 2
    G = PSL(7)
    target = {G.norm((a, (a * d - 1) * pow(c, -1, 7), c, d)) for a, c, d in product(range(1, 7), repeat=3)}
    assert len(target) == 108
    for v, rows in zip((5, 8), DATA["field_of_seven"]):
        seen = {}
        for points, gs in rows:
            for a, b, c, d in gs:
                assert (a * d - b * c) % 7 == 1
            gs = [G.norm(g) for g in gs]
            assert G.mul(G.mul(gs[0], gs[1]), gs[2]) == (1, 0, 0, 1)
            for pair, g, back in incidences(v, points, gs):
                for h in G.cell(G.inv(g) if back else g):
                    seen[pair, h] = seen.get((pair, h), 0) + 1
        want = {(p, h) for p in combinations(range(v), 2) for h in target}
        assert seen == dict.fromkeys(want, 1)
    print("PASS the remaining 108 elements of PSL(2,7) at five and eight points")


def characteristic_three():
    """Labels: ('in', r, i) with r nonzero, or ('out', r, i, s, j) with (r, s) nonzero, all mod 3."""
    def decode(k):
        if k >= 72:
            return "in", (k - 72) // 3 + 1, k % 3
        r, s = divmod(k // 9 + 1, 3)
        return "out", r, k // 3 % 3, s, k % 3

    def inverse(x):
        return ("in", -x[1] % 3, -x[2] % 3) if x[0] == "in" else ("out", x[3], x[4], x[1], x[2])

    def arises(labels):
        inside = [x[0] == "in" for x in labels]
        for d in ((0,) if sum(inside) == 1 else (1, 2) if not any(inside) else ()):
            for w in product(product(range(3), repeat=2), repeat=3):
                got = []
                for i in range(3):
                    (a, b), (a2, b2) = w[i], w[(i + 1) % 3]
                    got.append(("in", (a - a2) % 3, (b - b2) % 3) if inside[i]
                               else ("out", a, (b + d) % 3, a2, b2))
                if got == labels:
                    return True
        return False

    rows = []
    for line in (HERE / "characteristic-three.txt").read_text().splitlines():
        j, k, *codes = map(int, line.split())
        labels = [decode(c) for c in codes]
        assert len(labels) == 3 and arises(labels)
        rows.append(((0, j, k), labels))
    everything = {("in", r, i) for r in (1, 2) for i in range(3)}
    everything |= {("out", r, i, s, j) for r, i, s, j in product(range(3), repeat=4) if (r, s) != (0, 0)}
    assert len(everything) == 78 and {decode(c) for c in range(78)} == everything
    assert exact(8, rows, everything, inverse)
    assert not exact(8, rows[1:] + rows[1:2], everything, inverse)
    print("PASS characteristic three:", len(rows), "rows cover", 28 * 78, "incidences once")


if __name__ == "__main__":
    signed_templates()
    any_inversion()
    exceptional_types()
    field_of_seven()
    characteristic_three()
