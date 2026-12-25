"""Verify Propositions 3.4 and 4.2 directly in the action on S_8."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from operator import gt, lt

# Table 1. Permutations are in one-line notation, with zero-based string indices.
STARTS = ("15276834", "15286734", "25176834", "15267834", "12374856")
TARGETS = tuple("".join(u[int(j) - 1] for j in "65423817") for u in STARTS)
LETTERS = tuple(combinations(range(8), 2))


def swap(u, i, j):
    v = list(u)
    v[i], v[j] = v[j], v[i]
    return "".join(v)


def half_words(starts, compare):
    """Count four-letter paths by their five endpoints, grouped by the first."""
    counts = Counter({starts: 1})
    for _ in range(4):
        following = Counter()
        for states, count in counts.items():
            for i, j in LETTERS:
                ends = tuple(
                    swap(u, i, j) if u is not None and compare(u[i], u[j]) else None
                    for u in states
                )
                if ends[0] is not None:
                    following[ends] += count
        counts = following

    groups = defaultdict(list)
    for states, count in counts.items():
        groups[states[0]].append((states[1:], count))
    return groups


def check_inequality():
    """Join at the midpoint of every word with phi_0 = 1."""
    left = half_words(STARTS, lt)
    # The partial inverse of a letter swaps a decreasing pair.
    right = half_words(TARGETS, gt)
    histogram = Counter()
    for mid in left.keys() & right.keys():
        for prefix, a in left[mid]:
            for suffix, b in right[mid]:
                # Two killed paths never constitute a match.
                hits = sum(x is not None and x == y for x, y in zip(prefix, suffix))
                histogram[hits] += a * b
    if histogram != {1: 27968, 2: 125856, 3: 96824, 4: 9320}:
        raise ArithmeticError(f"Unexpected word counts: {histogram}")
    print(f"Words with phi_0 = 1: {sum(histogram.values()):,}")
    print(f"Violations: {histogram[0]}")


def schubert(w):
    """Compute the Schubert polynomial as a map from exponent tuples to integers."""
    for i in range(len(w) - 1):
        if w[i] < w[i + 1]:
            # Apply the divided difference at i to the polynomial for w s_i.
            result = Counter()
            for powers, coeff in schubert(swap(w, i, i + 1)).items():
                a, b = powers[i : i + 2]
                for t in range(min(a, b), max(a, b)):
                    term = powers[:i] + (a + b - 1 - t, t) + powers[i + 2 :]
                    result[term] += coeff if a > b else -coeff
            return {e: c for e, c in result.items() if c}
    return {tuple(reversed(range(len(w)))): 1}


def h_product(r, s):
    """h_r h_s in the first three variables."""
    return Counter(
        tuple((a + b).count(i) for i in range(8))
        for a in combinations_with_replacement(range(3), r)
        for b in combinations_with_replacement(range(3), s)
    )


def dunkl(vector, i):
    """Apply theta_i on the right, including the signs from [ji] = -[ij]."""
    result = Counter()
    for u, coeff in vector.items():
        for j in range(8):
            if i < j and u[i] < u[j]:
                result[swap(u, i, j)] += coeff
            elif j < i and u[j] < u[i]:
                result[swap(u, i, j)] -= coeff
    return {v: c for v, c in result.items() if c}


def entry(poly, start, target):
    value = 0
    for powers, coeff in poly.items():
        vector = {start: coeff}
        for i, power in enumerate(powers):
            for _ in range(power):
                vector = dunkl(vector, i)
        value += vector.get(target, 0)
    return value


def check_values(name, poly, expected):
    values = tuple(entry(poly, u, v) for u, v in zip(STARTS, TARGETS))
    if values != expected:
        raise ArithmeticError(f"Unexpected entries for {name}: {values}")
    print(f"{name}: {values}")
    return values


def check_entries():
    f = schubert("16723458")
    square, product = h_product(4, 4), h_product(3, 5)
    difference = square.copy()
    difference.subtract(product)
    if f != {e: c for e, c in difference.items() if c}:
        raise ArithmeticError("Schubert polynomial differs from h_4^2 - h_3 h_5")

    check_values("h_4^2", square, (2, 1, 1, 0, 0))
    check_values("h_3 h_5", product, (1, 1, 1, 0, 0))
    values = check_values("F", f, (1, 0, 0, 0, 0))
    print("psi(F) =", sum(values[1:]) - values[0])


if __name__ == "__main__":
    check_inequality()
    check_entries()
