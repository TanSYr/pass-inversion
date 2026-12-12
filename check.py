"""Independent finite checks. The universal statements are proved in Lean."""
from fractions import Fraction
from itertools import combinations, product
from math import comb
from audit import normalizer, integer_gaps, scores, threshold, witness, invert


def histograms(b, n):
    if b == 0:
        yield (n,)
        return
    for first in range(n+1):
        for more in histograms(b-1, n-first):
            yield (first, *more)


def direct(b, a):
    # Give each prompt failing candidates 0,...,i-1. Enumerate actual subsets.
    return [sum(a[i] * sum(max(subset) >= i for subset in combinations(range(b), k))
                for i in range(b+1)) for k in range(1, b+1)]


def exhaustive():
    pairs = tested = 0
    for b in range(1, 6):
        seen = [dict() for _ in range(b)]
        for n in range(5):
            outcomes = []
            for a in histograms(b, n):
                u = direct(b, a)
                if n:
                    assert scores(a) == [Fraction(m, n*comb(b, k)) for k, m in enumerate(u, 1)]
                outcomes.append((a, u))
            for (a, u), (c, v) in product(outcomes, repeat=2):
                pairs += 1
                d = tuple(y-x for x, y in zip(u, v))
                assert n - sum(map(min, a, c)) == witness(b, d)[0]
                for start in range(b):
                    seen[start].setdefault(d[start:], n)
        # For every observed tail, compare with its first appearance as n grows.
        for records in seen:
            for d, n in records.items():
                m, (a, c) = witness(b, d)
                assert m == n == sum(a) == sum(c)
                u, v = direct(b, a), direct(b, c)
                assert tuple(y-x for x,y in zip(u,v))[-len(d):] == d
                if n:
                    assert witness(b, d, n-1)[1] is None
                tested += 1
    print(f"{pairs} ordered histogram pairs, {tested} separate minimum-size checks")


def identities():
    for b in range(1, 41):
        for s in range(1, b+1):
            d = [(-1)**k for k in range(s, b+1)]
            n, (a, c) = witness(b, d)
            assert n == threshold(b, s) == sum(a) == sum(c)
            assert invert(b, d) == [(-1)**i * comb(b+1, i+1) for i in range(s, b+1)]
            if s == 1:
                assert n == 2**b - 1
            if b <= 12:
                gaps = [y-x for x,y in zip(scores(a), scores(c))]
                assert integer_gaps(b, n, gaps[s-1:]) == d
            scaled = [(-1)**k * comb(b, k) for k in range(s,b+1)]
            m, (x, y) = witness(b, scaled)
            assert m == normalizer(b, s)
            if b <= 12:
                assert [q-p for p,q in zip(scores(x), scores(y))][s-1:] == [
                    Fraction((-1)**k, m) for k in range(s,b+1)]
            one = [0]*b
            one[s-1] = 1
            assert witness(b, one)[0] == 2**(s-1)
        d = [(-1)**k * comb(b, k) for k in range(1, b+1)]
        n, (a, c) = witness(b, d)
        assert 2*n + 1 == 3**b
        assert [y-x for x,y in zip(scores(a), scores(c))] == [
            Fraction((-1)**k, n) for k in range(1,b+1)]
    # Lattice and histogram obstructions differ.
    try:
        integer_gaps(3, 4, ["1/7"])
    except ValueError:
        pass
    else:
        raise AssertionError("off-lattice rational accepted")
    assert witness(3, integer_gaps(3, 3, [0,0,"1/3"]), 3) == (4, None)
    assert threshold(8, 4) == 163
    print("All terminal thresholds, isolated gaps and optimal margins through b = 40 passed.")


if __name__ == "__main__":
    exhaustive()
    identities()
