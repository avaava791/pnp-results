"""Exact integer checks for the numerical claims in SPECTRA, THREE and UPPER."""
from math import comb


def default_h(q):
    return ((8*q)**3 - 1).bit_length()


def verify(q, h):
    # log2(p+r) <= 1+q/2, even for the maximum permitted counts.
    d = 8*q
    assert q % 2 == 0 and 5 <= h <= default_h(q) and q >= 2*h
    first = 1+q//2+d*(h+1)+3*h-(1 << (h-5))
    second = 2*(1+q//2)+2*d*(h+1)+h+1-(1 << (h-2))
    assert max(first, second) < -1
    gap = q-2*h+2
    assert gap > 0 and 2*q-2 >= 2*gap
    print("q, d, h, gap, log2 failure bounds", q, d, h, gap, first, second)
    return gap


def gaussian(d, c):
    num = den = 1
    for i in range(c):
        num *= 2**d-2**i
        den *= 2**c-2**i
    assert num % den == 0
    return num//den


if __name__ == "__main__":
    assert [q for q in range(2, 121, 2) if q >= 4*default_h(q)] == [120]
    assert default_h(120) == default_h(128) == 30
    assert verify(120, 30) == 62
    assert verify(128, 30) == 70
    assert verify(128, 20) == 90
    assert verify(36, 18) == 2
    L = (1 << 64)-1
    assert L == 18446744073709551615 and L % 2
    assert (128+384)*L == 1024*L//2
    for n in [1, 3, 5, 7, L-2, L]:
        exact = (n >= L)
        print("n, lower, upper", n, 512*n+(0 if exact else 70), 512*n+(0 if exact else 128))
    # THREE. Each of these four union-bound terms is strictly below 1/4.
    exponents = [37+7-64, 34+7+1-64, 132+12-2048, 44*23+22+1-2**18]
    assert all(x < -4 for x in exponents)
    assert 4*11 == 44 and 6*11 == 66
    print("44-bit construction, exponents before factors 3,3,3,1", *exponents)
    assert comb(32, 2) > 63*7
    for d in range(129):
        total = sum(2**c * gaussian(d,c) for c in range(d//2+1))
        assert total <= 4*(d+1)*2**((d+1)**2//4)
    print("Gaussian bound checked for widths 0 through 128")
