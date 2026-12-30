"""Check the small combinatorial tables: the 21 rows for graph actions in dimension three,
the two directed schedules used for unitary groups, and the six-point trade for small Ree groups.

Standard library only.
"""
from itertools import combinations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent


def graph_rows():
    """Entries are doubled. Each of the three positions runs once over all pairs from
    2E = {0, -2, 2, -4, -1} with product different from 4, and every determinant is zero."""
    rows = [tuple(map(int, s.split())) for s in (HERE / "graph-rows.txt").read_text().splitlines()]
    E = (0, -2, 2, -4, -1)
    want = sorted((a, b) for a, b in product(E, repeat=2) if a * b != 4)
    assert len(rows) == len(want) == 21
    for i in range(3):
        assert sorted(r[2 * i:2 * i + 2] for r in rows) == want
    for x, X, y, Y, z, Z in rows:
        assert 8 - 2 * (x * X + y * Y + z * Z) + x * y * z + X * Y * Z == 0
    # the five entries stay distinct, and no product becomes 4, in characteristic at least five
    for p in (5, 11, 17, 23, 29, 41, 47):
        assert len({e % p for e in E}) == 5
        assert all((a * b - 4) % p for a, b in want)
    print("PASS 21 determinant rows")


def schedules():
    data = {
        5: ("2 6 7 8 12 / 12 8 2 6 7", "1 6 11 12 15 / 6 11 15 1 12", "1 2 7 11 12 / 12 1 11 7 2", (2, 12, 7)),
        7: ("2 3 8 9 10 11 16 / 16 2 11 10 9 8 3", "1 2 9 16 18 19 21 / 18 9 16 2 21 1 19",
            "2 6 11 13 17 19 20 / 20 19 17 6 11 2 13", (2, 9, 16)),
    }
    for r, (*lists, triple) in data.items():
        top = 3 * r
        move = lambda x, t: x if x == top else x // r * r + (x + t) % r
        maps = {top: {i: (i + 1) % r for i in range(r)}}
        for layer, text in enumerate(lists):
            a, b = [list(map(int, s.split())) for s in text.split("/")]
            assert sorted(a) == sorted(b) and len(set(a)) == r
            for t in range(r):
                maps[move(layer * r, t)] = {move(x, t): move(y, t) for x, y in zip(a, b)}
        assert len(maps) == top + 1
        B = [(z, x) for z, f in maps.items() for x in f]
        used = B + [(x, z) for z, x in B] + [p for f in maps.values() for p in f.items()]
        assert len(used) == (top + 1) * top
        assert set(used) == {(x, y) for x in range(top + 1) for y in range(top + 1) if x != y}
        cycles = [tuple(move(x, t) for x in triple) for t in range(r)]
        assert sorted(x for c in cycles for x in c) == list(range(top))
        for a, b, c in cycles:
            assert any(f.get(a) == b and f.get(b) == c and f.get(c) == a for f in maps.values())
        print(f"PASS directed schedule on {top + 1} points")


def ree_trade():
    first = ["012", "034", "153", "245"]
    parts = ["05", "14", "23"]
    after = {"05": "14", "14": "23", "23": "05"}
    for order in (after, {v: k for k, v in after.items()}):
        mixed = [p + x for p in parts for x in order[p]]
        count = {}
        for t in first + mixed:
            for e in combinations(sorted(t), 2):
                count[e] = count.get(e, 0) + 1
        assert len(mixed) == 6 and set(count) == set(combinations("012345", 2)) and set(count.values()) == {2}
    crossing = [tuple(sorted(e)) for t in first for e in combinations(t, 2)]
    assert len(set(crossing)) == 12 and not set(crossing) & {tuple(p) for p in parts}
    before = {j: sorted(t[i - 1] for t in first for i in range(3) if t[i] == j) for j in "012345"}
    assert all(len(v) == 2 for v in before.values())
    assert [("".join(before[j])) for j in "012345"] == ["24", "03", "15", "05", "23", "14"]
    ring = "241503"
    assert {frozenset(x) for x in before.values()} == {frozenset((ring[i], ring[i - 1])) for i in range(6)}
    tokens = "011 120 021 010 131 031 040 451 051 020 241 041 130 340 140 121 250 151 231 350 251 341 450 351".split()
    for i in range(0, 24, 3):
        row = tokens[i:i + 3]
        assert len(set("".join(t[:2] for t in row))) == 3 and sum(int(t[2]) for t in row) % 2 == 0
    extra = ["".join(before[j]) + ("1" if j == "5" else "0") for j in "012345"]
    want = {a + b + c for a, b in combinations("012345", 2) for c in "01"}
    assert sorted(tokens + extra) == sorted(want)
    print("PASS six-point trade for the small Ree groups")


if __name__ == "__main__":
    graph_rows()
    schedules()
    ree_trade()
