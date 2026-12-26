#!/usr/bin/env python3
"""Numerical check of the counting step in Theorem L (see PROOF.md, Section 4).

For N >= 4, a fixed alpha > 0 and 2 <= m <= N**alpha put D = floor(alpha*log2(N)/log2(m)),
d = D + 1 and K' = ceil((N+1)/d).  Whenever d <= N, the theorem uses

    ceil(log2 K') <= log2 N - log2 log2 N + log2 log2 m - log2 alpha + 2.

This script checks D >= 1 and the inequality on a grid of (N, m, alpha).  It is a sanity
check of the arithmetic only; the proof is on paper.  D is computed with exact integer
arithmetic for rational alpha = p/q (m**(D*q) <= N**p < m**((D+1)*q)).
Usage: python3 theorem_l_arithmetic_check.py
"""
import math
from fractions import Fraction


def ceil_log2(k):
    return (k - 1).bit_length()  # exact ceil(log2 k) for k >= 1


def floor_D(N, m, alpha):
    # largest D with m**(D*q) <= N**p, i.e. D = floor(alpha*log N/log m), computed exactly
    p, q = alpha.numerator, alpha.denominator
    target = N ** p
    D = 0
    while m ** ((D + 1) * q) <= target:
        D += 1
    return D


def main():
    alphas = [Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2)]
    Ns = sorted(set([4, 5, 6, 7, 8, 15, 16, 17, 31, 32, 33, 100, 255, 256, 1000, 1023, 1024,
                     4095, 4096, 10 ** 4, 65536, 10 ** 5, 10 ** 6, 2 ** 20 + 1, 10 ** 7]))
    checked = violations = skipped = 0
    worst = None
    for alpha in alphas:
        for N in Ns:
            mmax = int(N ** float(alpha))
            ms = sorted(set([2, 3, 4, 5, 7, 8, 16, 100, 1000, mmax, mmax - 1,
                             int(math.log2(N)), int(math.log2(N) ** 2)]))
            for m in ms:
                if m < 2 or Fraction(m) ** alpha.denominator > Fraction(N) ** alpha.numerator:
                    continue  # need m <= N**alpha
                D = floor_D(N, m, alpha)
                d = D + 1
                if D < 1:
                    violations += 1
                    print("D < 1 at", N, m, alpha)
                    continue
                if d > N:
                    skipped += 1
                    continue
                K = -(-(N + 1) // d)
                lhs = ceil_log2(K)
                rhs = (math.log2(N) - math.log2(math.log2(N)) + math.log2(math.log2(m))
                       - math.log2(float(alpha)) + 2)
                checked += 1
                slack = rhs - lhs
                if worst is None or slack < worst[0]:
                    worst = (slack, N, m, str(alpha), D, K)
                if lhs > rhs + 1e-9:
                    violations += 1
                    print("violation", N, m, alpha, D, K, lhs, rhs)
    print("cases checked:", checked, "skipped (d > N):", skipped, "violations:", violations)
    print("smallest slack rhs - lhs = %.4f at N=%d m=%d alpha=%s D=%d K'=%d" % worst)


if __name__ == "__main__":
    main()
