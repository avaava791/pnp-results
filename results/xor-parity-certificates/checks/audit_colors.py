"""Finite incidence and color checks, independent of any Boolean witness."""

from collections import deque
from functools import cache
from itertools import combinations, combinations_with_replacement, product


LIMIT = 7


def histogram(k, colors):
    counts = [0] * k
    for c in colors:
        counts[c] += 1
    return tuple(counts)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


@cache
def balanced_modes(lengths):
    """Brute force edge multisets. Components have disjoint vertex IDs."""
    edges = []
    start = 0
    for j, size in enumerate(lengths):
        for i in range(size):
            edges.append((start + i, start + (i + 1) % size, 1 << j))
        start += size
    balanced = []
    for count in range(LIMIT + 1):
        for picked in combinations_with_replacement(range(len(edges)), count):
            parity = [0] * start
            used = 0
            for edge in picked:
                u, v, component = edges[edge]
                parity[u] ^= 1
                parity[v] ^= 1  # A loop contributes twice at the same vertex.
                used |= component  # A second occurrence cannot erase a dirty slope.
            if not any(parity):
                balanced.append((picked, used))
    return tuple(balanced)


@cache
def even_offsets(k, remaining):
    """Ordinary pairs are independent of the selected edge modes."""
    return tuple(v for v in product(range(0, remaining + 1, 2), repeat=k)
                 if sum(v) <= remaining)


def modal_multisets(lengths, forbidden):
    return (picked for picked, used in balanced_modes(lengths)
            if not used & forbidden)


def incidence_language(k, cycles, forbidden):
    colors = tuple(c for word in cycles for c in word)
    totals = set()
    for picked in modal_multisets(tuple(map(len, cycles)), forbidden):
        base = histogram(k, (colors[i] for i in picked))
        for extra in even_offsets(k, LIMIT - len(picked)):
            totals.add(add(base, extra))
    return totals


@cache
def generated_language(k, cycle_vectors):
    """Independent search by generator additions, truncated by total size."""
    generators = list(cycle_vectors) + [histogram(k, (c, c)) for c in range(k)]
    zero = (0,) * k
    seen = {zero}
    queue = deque([zero])
    while queue:
        x = queue.popleft()
        for g in generators:
            y = add(x, g)
            if sum(y) <= LIMIT and y not in seen:
                seen.add(y)
                queue.append(y)
    return frozenset(seen)


def check(k, cycles, forbidden):
    vectors = tuple(sorted(histogram(k, word) for j, word in enumerate(cycles)
                           if not forbidden & (1 << j)))
    expected = generated_language(k, vectors)
    actual = incidence_language(k, cycles, forbidden)
    assert actual == expected, (k, cycles, forbidden, sorted(actual ^ expected))
    return actual


def all_words():
    """All single cycles and ordered pairs of combined length at most five."""
    singles = doubles = 0
    for k in range(1, 4):
        for length in range(1, 6):
            for word in product(range(k), repeat=length):
                for forbidden in range(2):
                    check(k, (word,), forbidden)
                    singles += 1
                for cut in range(1, length):
                    for forbidden in range(4):
                        check(k, (word[:cut], word[cut:]), forbidden)
                        doubles += 1
    return singles, doubles


def examples():
    pentagon = (0, 1, 0, 1, 0)
    parallel = (0, 1)
    p = check(2, (pentagon,), 0)
    assert (3, 2) in p and (5, 2) in p and (1, 2) not in p
    assert (3, 2) not in check(2, (pentagon,), 1)
    mixed = check(2, (parallel,), 0)
    assert mixed == {(a, b) for a in range(LIMIT + 1) for b in range(LIMIT + 1 - a)
                     if a % 2 == b % 2}
    # Cover longer disjoint pairs with all choices of clean and dirty modes.
    for k, cycles in [(2, (pentagon, parallel)), (2, (pentagon, pentagon)),
                      (3, ((0, 1, 2, 1), (1, 0, 1, 2, 2)))]:
        for forbidden in range(4):
            check(k, cycles, forbidden)
    cycles = ((0,) * 3, (0,) * 5)
    affine = check(1, cycles, 0)
    constant = check(1, cycles, 1)  # The triangle is dirty.
    assert check(1, cycles, 2) == affine
    assert check(1, cycles, 3) == {(i,) for i in range(0, LIMIT + 1, 2)}
    # A doubled dirty loop still uses a forbidden mode. The corresponding
    # two copies are available by the ordinary pair construction.
    assert (0, 0) in modal_multisets((1,), 0)
    assert (0, 0) not in modal_multisets((1,), 1)
    assert (2,) in check(1, ((0,),), 1)
    a, c = sorted(x for x, in affine), sorted(x for x, in constant)
    assert a == [0, 2, 3, 4, 5, 6, 7] and c == [0, 2, 4, 5, 6, 7]
    return a, c


def tag_counts():
    """No four distinct points sum to zero iff unordered pair sums are unique."""
    results = []
    for k, modulus in enumerate((0b11, 0b111, 0b1011, 0b10011, 0b100101), 1):
        size = 1 << k

        def mul(x, y):
            value = 0
            while y:
                if y & 1:
                    value ^= x
                y >>= 1
                x <<= 1
                if x & size:
                    x ^= modulus
            return value

        # Check that multiplication by every nonzero element is a permutation.
        field = set(range(size))
        for x in range(1, size):
            assert {mul(x, y) for y in range(size)} == field
        points = [(z, mul(mul(z, z), z)) for z in range(size)]
        sums = {(x ^ y, a ^ b) for (x, a), (y, b) in combinations(points, 2)}
        assert (0, 0) not in sums and len(sums) == size * (size - 1) // 2
        results.append(len(sums))
    return results


def parameters():
    q = 128
    d = 8 * q
    h = (d**3 - 1).bit_length()
    length = 2**(q // 2) - 1
    gap = q - 2*h + 2
    assert q >= 4*h and length % 2 and length < 2**(q // 2)
    result = d, q, h, length, gap
    assert result == (1024, 128, 30, 18446744073709551615, 70)
    return result


if __name__ == "__main__":
    print("total limit", LIMIT, "single and disjoint-pair cases", all_words())
    print("generators (3,2), (1,1) and longer pairs checked",
          "one-color affine and constant totals", examples())
    print("distinct tag pair sums for k=1,...,5", tag_counts())
    print("d, q, h, L, gap", parameters())
