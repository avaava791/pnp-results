"""Exercise third-difference isolation and two failure modes in tiny spaces."""
from itertools import product


def parity(table, cube):
    return sum((table >> x) & 1 for x in cube) % 2


def cube_points(x, u, v, w):
    return [x ^ a ^ b ^ c for a in (0,u) for b in (0,v) for c in (0,w)]


def test_third():
    # A projection of a three-parameter affine cube into a 3-bit word.
    # Repeated vertices are included with their multiplicities.
    count = full = 0
    for u, v, w in product(range(8),repeat=3):
        for x in range(8):
            points = cube_points(x,u,v,w)
            independent = len(set(points)) == 8
            full += int(independent)
            for table in range(256):
                assert parity(table, points) == (table.bit_count() % 2 if independent else 0)
                count += 1
    assert full == 8*7*6*4 and count == 1048576
    print("3-bit table and affine map pairs, full-rank maps", count, full)


def test_overlaps():
    # nuisance terms may each involve any two of the three parameters.
    # There are three such pairs, each supporting all 16 Boolean functions.
    def bit(t, a, b):
        return (t >> (2*a + b)) & 1
    def cubic(a, b, c):
        return a & b & c
    for p, q, r in product(range(16), repeat=3):
        values = [cubic(a,b,c) ^ bit(p,a,b) ^ bit(q,b,c) ^ bit(r,a,c)
                  for a,b,c in product(range(2), repeat=3)]
        assert sum(values) % 2 == 1
    print("all triples of arbitrary two-parameter perturbations", 16**3)


def quadratic_control():
    # This equality witness has no matching of full 2-bit restrictions.
    # It illustrates why a third-difference assumption matters.
    words = [(x,y,u,v,x,y^v,x^u,v) for x,y,u,v in product(range(2), repeat=4)]
    assert len(set(words)) == 16
    val = lambda row: sum(row[j]*row[j+1] for j in range(0,8,2)) % 2
    assert all(val(row) == 0 for row in words)
    assert all(len({row[j:j+2] for row in words}) == 4 for j in range(0,8,2))
    dims = []
    for i in range(4):
        for j in range(i):
            fiber = [row for row in words if all(
                not any(row[2*k:2*k+2]) for k in range(4) if k not in (i,j))]
            assert len(fiber) in (1, 2)
            dims.append(len(fiber).bit_length()-1)
    print("quadratic witness, pair-only dimensions", dims)


if __name__ == "__main__":
    test_third()
    test_overlaps()
    quadratic_control()
