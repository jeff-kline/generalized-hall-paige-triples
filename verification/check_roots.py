"""Check the root tables for F4, E6, twisted E6, E7 and E8.

Standard library only. The reflecting roots are read from the table in paper/exceptional.tex.
For the highest root t and i = 2, 1, 0, -1, -2 the slice i holds the long roots b with
2(t,b)/(t,t) = i. The program checks that each slice is one orbit of the reflections fixing t,
that the listed product of reflections takes t into the slice, that the listed roots are
strongly orthogonal and pair positively with t, and the type of the roots perpendicular to
both t and its image. For twisted E6 the same is done with reflections that commute with
the diagram involution.
"""
from itertools import combinations
from pathlib import Path
import re

TEX = (Path(__file__).resolve().parent.parent / "paper" / "exceptional.tex").read_text()
EDGES = {"E6": [(1, 2), (2, 3), (3, 4), (3, 5), (5, 6)]}
EDGES["E7"] = EDGES["E6"] + [(6, 7)]
EDGES["E8"] = EDGES["E7"] + [(7, 8)]
LEVI = {"F4": ["C3", "A2", "B2"], "E6": ["A5", "A2 A2", "A3"], "E7": ["D6", "A5", "A1 D4"],
        "E8": ["E7", "E6", "D6"]}


def gram(name):
    if name == "F4":
        g = [[4, -2, 0, 0], [-2, 4, -2, 0], [0, -2, 2, -1], [0, 0, -1, 2]]
    else:
        n = int(name[1])
        g = [[2 * (i == j) for j in range(n)] for i in range(n)]
        for a, b in EDGES[name]:
            g[a - 1][b - 1] = g[b - 1][a - 1] = -1
    return g


class System:
    def __init__(self, name):
        self.g = gram(name)
        n = len(self.g)
        self.simple = [tuple(int(i == j) for j in range(n)) for i in range(n)]
        self.roots = self.close(set(self.simple), self.simple)

    def dot(self, x, y):
        return sum(a * self.g[i][j] * b for i, a in enumerate(x) if a for j, b in enumerate(y) if b)

    def reflect(self, a, x):
        c, r = divmod(2 * self.dot(x, a), self.dot(a, a))
        assert r == 0
        return tuple(p - c * q for p, q in zip(x, a))

    def close(self, start, mirrors):
        """Orbit of a set under products of the mirrors; a mirror is a root or a tuple of roots."""
        found, todo = set(start), list(start)
        while todo:
            x = todo.pop()
            for m in mirrors:
                y = x
                for a in (m if isinstance(m[0], tuple) else (m,)):
                    y = self.reflect(a, y)
                if y not in found:
                    found.add(y)
                    todo.append(y)
        return found

    def type_of(self, roots):
        """Type of a closed subsystem, from its simple roots."""
        positive = [r for r in roots if min(r) >= 0]
        sums = {tuple(p + q for p, q in zip(a, b)) for a, b in combinations(positive, 2)}
        simple = [r for r in positive if r not in sums]
        left, names = set(simple), []
        while left:
            part, todo = set(), [left.pop()]
            while todo:
                x = todo.pop()
                part.add(x)
                near = [y for y in left if self.dot(x, y)]
                left -= set(near)
                todo += near
            n = len(part)
            count = sum(1 for r in roots if any(self.dot(r, x) for x in part))
            lengths = {self.dot(x, x) for x in part}
            shorts = sum(self.dot(x, x) == 2 for x in part)
            if len(lengths) == 2:
                assert count == 2 * n * n
                names.append("B2" if n == 2 else ("C" if shorts > n - shorts else "B") + str(n))
            else:
                kinds = {n * (n + 1): f"A{n}"}
                if n >= 4:
                    kinds[2 * n * (n - 1)] = f"D{n}"
                kinds.update({6: {72: "E6"}, 7: {126: "E7"}}.get(n, {}))
                names.append(kinds[count])
        return " ".join(sorted(names)), simple


def flip(x):
    return (x[5], x[4], x[2], x[3], x[1], x[0])


def tables():
    out = {}
    for name in LEVI:
        cells = re.search(re.escape(name[0] + "_" + name[1]) + r"&([\d,&]{20,})", TEX).group(1).split("&")
        out[name] = [[tuple(map(int, r)) for r in cell.split(",")] for cell in cells]
        assert len(out[name]) == 4 and len(out[name][0]) == 1
    return out


def main():
    for name, (top, *lists) in tables().items():
        s = System(name)
        theta = max(s.roots, key=sum)
        assert [theta] == top
        long = {r for r in s.roots if s.dot(r, r) == s.dot(theta, theta)}
        assert len(long) == {"F4": 24, "E6": 72, "E7": 126, "E8": 240}[name]
        assert s.close({theta}, s.simple) == long
        level = lambda b: 2 * s.dot(theta, b) // s.dot(theta, theta)
        slices = {i: {b for b in long if level(b) == i} for i in (2, 1, 0, -1, -2)}
        assert set().union(*slices.values()) == long
        fixing = [a for a in s.simple if s.dot(a, theta) == 0]
        products = dict(zip((2, 1, 0, -1, -2), [[], *lists, [theta]]))
        for i, roots in products.items():
            for a in roots:
                assert a in s.roots and min(a) >= 0 and s.dot(a, theta) > 0
            for a, b in combinations(roots, 2):
                assert s.dot(a, b) == 0
                for m in range(-4, 5):
                    for n in range(-4, 5):
                        if m and n:
                            assert tuple(m * p + n * q for p, q in zip(a, b)) not in s.roots
            image = theta
            for a in roots:
                image = s.reflect(a, image)
            assert image in slices[i] and s.close({image}, fixing) == slices[i]
            common = {r for r in s.roots if s.dot(r, theta) == 0 == s.dot(r, image)}
            kind, simple = s.type_of(common)
            assert kind == LEVI[name][abs(2 - abs(i))]
            if name == "E6":
                assert {flip(a) for a in roots} == set(roots) and flip(image) == image
                assert {flip(x) for x in simple} == set(simple)
                same = [flip(x) in s.close({x}, simple) for x in simple]
                # the involution exchanges the two A2 components and reverses the A5 and A3 chains
                assert not any(same) if abs(i) == 1 else all(same) and any(flip(x) != x for x in simple)
        print(f"PASS {name}: {len(long)} long roots, five slices, common types {LEVI[name]}")
        if name == "E6":
            fixed = {r for r in long if flip(r) == r}
            assert len(fixed) == 24 and s.close({theta}, list(fixed)) == fixed
            mirrors = [r for r in fixed if s.dot(r, theta) == 0]
            mirrors += [(a, flip(a)) for a in fixing if flip(a) != a and s.dot(a, flip(a)) == 0]
            for i, part in slices.items():
                part = part & fixed
                assert s.close({next(iter(part))}, mirrors) == part
            print("PASS twisted E6: 24 fixed roots, each slice one orbit of the fixed reflections")


if __name__ == "__main__":
    main()
