"""Exact feasibility and witnesses for the empirical pass@k estimator.

A histogram is ordered by the number of failures, from 0 to b.
Every score difference is B minus A. All arithmetic is exact.
"""
import argparse
import json
from fractions import Fraction
from math import comb


def scores(a):
    """Average probabilities of seeing any success in a k-subset."""
    b, n = len(a) - 1, sum(a)
    if b < 1 or n <= 0 or any(type(x) is not int or x < 0 for x in a):
        raise ValueError("expected a nonempty histogram with b >= 1")
    return [1 - Fraction(sum(a[i]*comb(i, k) for i in range(k, b+1)), n*comb(b, k))
            for k in range(1, b+1)]


def invert(b, d):
    """Given signed integer gaps d_s,...,d_b, return the forced bins h_s,...,h_b."""
    s = b + 1 - len(d)
    if not 1 <= s <= b or any(type(v) is not int for v in d):
        raise ValueError("supply 1 to b consecutive integer gaps ending at b")
    return [sum((-1)**(k-i) * comb(k, i) * d[k-s] for k in range(i, b+1))
            for i in range(s, b+1)]


def witness(b, d, n=None):
    """Return minimum size and an attaining pair, or None for an infeasible size."""
    h = invert(b, d)
    s = b + 1 - len(h)
    a = [0]*s + [max(x, 0) for x in h]
    c = [0]*s + [max(-x, 0) for x in h]
    minimum = max(sum(a), sum(c))
    if n is None:
        n = minimum
    if n < minimum:
        return minimum, None
    a[0], c[0] = n - sum(a), n - sum(c)
    return minimum, (a, c)


def integer_gaps(b, n, gaps):
    s = b + 1 - len(gaps)
    if not 1 <= s <= b or n <= 0:
        raise ValueError("expected a positive task count and 1 to b exact gaps")
    d = []
    for k, gap in enumerate(gaps, start=s):
        z = Fraction(gap)*n*comb(b, k)
        if z.denominator != 1:
            raise ValueError(f"gap at {k} is off the score lattice (scaled value {z})")
        d.append(int(z))
    return d


def threshold(b, s=1):
    if not 1 <= s <= b:
        raise ValueError("expected 1 <= start <= b")
    return sum(comb(b, k) for k in range(s, b+1))


def normalizer(b, s=1):
    """Reciprocal of the optimal common margin over all positive task counts."""
    if not 1 <= s <= b:
        raise ValueError("expected 1 <= start <= b")
    return sum(comb(b, k)*sum(comb(k-1, j) for j in range(s-1, k))
               for k in range(s, b+1))


def report(b, d, n=None):
    minimum, pair = witness(b, d, n)
    s = b + 1 - len(d)
    out = dict(b=b, start=s, integer_gaps=d, minimum_for_integer_gaps=minimum,
               tasks=minimum if n is None else n, feasible=pair is not None)
    if pair and sum(pair[0]):
        a, c = pair
        delta = [y-x for x, y in zip(scores(a), scores(c))]
        if integer_gaps(b, sum(a), delta[s-1:]) != d:
            raise ArithmeticError("constructed pair failed independent score evaluation")
        out.update(A_failures=a, B_failures=c, all_score_gaps_B_minus_A=list(map(str, delta)))
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    alt = sub.add_parser("threshold", help="smallest task count for strict alternation")
    alt.add_argument("b", type=int)
    alt.add_argument("--start", type=int, default=1)
    margin = sub.add_parser("margin", help="attain the largest common alternating margin")
    margin.add_argument("b", type=int)
    margin.add_argument("--start", type=int, default=1)
    audit = sub.add_parser("audit", help="check exact B-A gaps ending at budget b")
    audit.add_argument("b", type=int)
    audit.add_argument("tasks", type=int)
    audit.add_argument("gaps", nargs="+", help="exact fractions in order, use -- before negative gaps")
    args = parser.parse_args()
    b = args.b
    if b < 1:
        parser.error("b must be positive")
    try:
        if args.command == "threshold":
            s = args.start
            n = threshold(b, s)
            out = report(b, [(-1)**k for k in range(s, b+1)])
            assert out["tasks"] == n
        elif args.command == "margin":
            s = args.start
            n = normalizer(b, s)
            out = report(b, [(-1)**k * comb(b, k) for k in range(s, b+1)])
            assert out["tasks"] == n
            out["optimal_margin"] = str(Fraction(1, out["tasks"]))
        else:
            d = integer_gaps(b, args.tasks, args.gaps)
            out = report(b, d, args.tasks)
    except (ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
