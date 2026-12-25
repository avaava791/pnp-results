"""Finite regression tests for SMALL.md. No random witnesses or extra packages."""
from functools import lru_cache
from itertools import combinations, product
from math import comb


def flats(k):
    """All nonempty affine flats via unique binary row-reduced bases."""
    for dim in range(k + 1):
        for pivots in combinations(range(k), dim):
            free = [j for j in range(k) if j not in pivots]
            slots = [(i, j) for i, p in enumerate(pivots) for j in free if j > p]
            for mask in range(1 << len(slots)):
                basis = [1 << p for p in pivots]
                for r, (i, j) in enumerate(slots):
                    if mask >> r & 1:
                        basis[i] ^= 1 << j
                points = [0]
                for v in basis:
                    points += [x ^ v for x in points]
                for m in range(1 << len(free)):
                    base = sum(1 << j for r, j in enumerate(free) if m >> r & 1)
                    yield dim, [x ^ base for x in points]


def table_columns(n):
    """One bit per truth table, bit t of column i is bit i of integer t."""
    all_ones = (1 << (1 << n)) - 1
    return all_ones, [all_ones // ((1 << (1 << i)) + 1) << (1 << i)
                      for i in range(n)]


def acceptable(columns, mask, points, constant=False):
    """Bitset of functions affine (or constant) on a parametrized flat."""
    vals = [columns[x] for x in points]
    for i in range(1, len(vals)):
        j = i & -i
        if constant:
            mask &= ~(vals[i] ^ vals[0])
        elif i != j:
            mask &= ~(vals[i] ^ vals[i ^ j] ^ vals[j] ^ vals[0])
        if not mask:
            break
    return mask


def small_widths():
    for k in range(5):
        all_tables, values = table_columns(1 << k)
        affine = constant = 0
        for dim, points in flats(k):
            if dim == (k + 1) // 2:
                affine |= acceptable(values, all_tables, points)
                if k % 2 == 0:
                    constant |= acceptable(values, all_tables, points, True)
        assert affine == all_tables
        assert k % 2 or constant == all_tables
        print("width, affine tables, half-dimension constant tables", k,
              affine.bit_count(), constant.bit_count() if k % 2 == 0 else "-")
    assert comb(16, 2) > 63 and comb(32, 2) > 63 * 7
    for a, b in combinations(range(1, 128), 2):
        assert min(a.bit_count(), b.bit_count(), (a ^ b).bit_count()) < 5


@lru_cache(None)
def costs(n):
    """Minimum costs for every ordered n-tuple of arbitrary two-bit functions."""
    all_tables, v = table_columns(4*n)
    values = []
    for x in range(1 << (2*n)):
        row = 0
        for j in range(n):
            row ^= v[4*j + (x >> (2*j) & 3)]
        values.append(row)
    hits = [0] * (2*n + 1)
    count = 0
    for dim, points in flats(2*n):
        hits[2*n-dim] |= acceptable(values, all_tables, points)
        count += 1
    assert count == {1: 11, 2: 307, 3: 26387}[n]
    print("blocks, function tuples, affine flats", n, 1 << (4*n), count)
    return [next(i for i, h in enumerate(hits) if h >> t & 1)
            for t in range(1 << (4*n))]


def three_blocks():
    one, two, three = map(costs, (1, 2, 3))
    alpha = [two[17*f] for f in range(16)]
    tight = 0
    for triple in product(range(16), repeat=3):
        idx = sum(f << (4*i) for i, f in enumerate(triple))
        target = sum(alpha[f] for f in triple)
        assert 2*three[idx] >= target
        if 2*three[idx] == target:
            tight += 1
            assert any(2*one[f] == alpha[f] for f in triple)
    print("ordered triples at affine equality", tight)


def dimension_checks():
    count = 0
    for t1, t2, t3 in product(range(13), repeat=3):
        if t1 <= t2 <= t3 and t2+t3 <= 12:
            assert t2 <= 6
            for h in range(t1+1):
                lower = h + (t1-h+1)//2 + (t2-h+1)//2
                assert 2*lower >= t1+t2
                count += 1
    print("feasible ordered kernel and intersection dimension tests", count)


if __name__ == "__main__":
    small_widths()
    three_blocks()
    dimension_checks()
