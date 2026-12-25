"""Find the five permutations of Remark 4.4 by a search over covers."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations

# Both positions and values are numbered from 1 to 8.
IDENTITY = tuple(range(1, 9))
LETTERS = tuple(combinations(IDENTITY, 2))
WORD = ((1, 4), (1, 5), (1, 6), (2, 4), (2, 7), (2, 8), (2, 6), (3, 5))


def swap(p, letter):
    i, j = letter
    q = list(p)
    q[i - 1], q[j - 1] = q[j - 1], q[i - 1]
    return tuple(q)


def product(word):
    p = IDENTITY
    for letter in word:
        p = swap(p, letter)
    return p


def successful_starts(word):
    """List the permutations on which the word acts nontrivially."""
    # Track original positions. Each letter requires u(a) < u(b).
    p = IDENTITY
    predecessors = {i: set() for i in IDENTITY}
    for i, j in word:
        predecessors[p[j - 1]].add(p[i - 1])
        p = swap(p, (i, j))

    # Each topological ordering assigns the values 1 through 8 in turn.
    u = [""] * 8

    def fill(remaining):
        if not remaining:
            yield "".join(u)
            return
        for i in remaining:
            if predecessors[i].isdisjoint(remaining):
                u[i - 1] = str(9 - len(remaining))
                yield from fill(remaining - {i})

    yield from fill(set(IDENTITY))


def pieri_words(r):
    for low in combinations_with_replacement((1, 2, 3), r):
        for high in permutations((4, 5, 6, 7, 8), r):
            yield tuple(zip(low, high))


def pieri_expansion(g):
    """Terms of h_4^2 - h_3 h_5 with product g, by Corollary 2.2."""
    terms = Counter()
    for r, sign in ((4, 1), (3, -1)):
        right = defaultdict(list)
        for b in pieri_words(8 - r):
            right[product(b)].append(b)
        for a in pieri_words(r):
            p = product(a)
            # The right factor must have product p^{-1} g.
            required = tuple(p.index(i) + 1 for i in g)
            for b in right.get(required, ()):
                terms[a + b] += sign
    return terms


def schur_entries(terms):
    """Nonzero entries (u, ug) of the matrix of F = h_4^2 - h_3 h_5."""
    entries = Counter()
    for word, coeff in terms.items():
        for u in successful_starts(word):
            entries[u] += coeff
    return {u: value for u, value in entries.items() if value}


def distance(p):
    """Minimum transposition length, equal to 8 minus the number of cycles."""
    unseen = set(IDENTITY)
    length = 8
    while unseen:
        length -= 1
        i = next(iter(unseen))
        while i in unseen:
            unseen.remove(i)
            i = p[i - 1]
    return length


def can_append(word, last):
    """Test the new letter for commutations, squares and triangle splits."""
    i, j = last
    blocked = set()
    for earlier in reversed(word):
        # A letter sharing an index with an intervening predecessor
        # is itself a predecessor, but cannot become adjacent to last.
        if not blocked.isdisjoint(earlier):
            blocked.update(earlier)
        elif i in earlier or j in earlier:
            a, b = earlier
            if earlier == last or b == i or a == j:
                return False
            blocked.update(earlier)
        elif not blocked and earlier > last:
            # Moving last to the left gives a lexicographically smaller word.
            return False
    return True


@cache
def representatives(p, length):
    """Build representatives with product p by choosing the last letter."""
    if distance(p) > length:
        return ()
    if length == 0:
        return ((),)
    return tuple(
        word + (last,)
        for last in LETTERS
        for word in representatives(swap(p, last), length - 1)
        if can_append(word, last)
    )


def cover(sets, budget):
    """Choose at most budget permutations meeting every set."""
    if not sets:
        return ()
    if not budget:
        return None
    for u in sorted(min(sets, key=len)):
        rest = cover([s for s in sets if u not in s], budget - 1)
        if rest is not None:
            return (u,) + rest
    return None


def main():
    g = product(WORD)
    terms = pieri_expansion(g)
    if g != (6, 5, 4, 2, 3, 8, 1, 7) or terms[WORD] != -1:
        raise ArithmeticError("Unexpected product or coefficient in Remark 4.4")
    entries = schur_entries(terms)
    if Counter(entries.values()) != {1: 64, 2: 40}:
        raise ArithmeticError("Unexpected entries at (u, ug)")
    words = representatives(g, 8)
    if len(words) != 10713:
        raise ArithmeticError(f"Unexpected number of representatives: {len(words)}")
    supports = [set(successful_starts(word)) for word in words]
    print("g =", "".join(map(str, g)))
    print(f"Word representatives: {len(words):,}")

    # A word successful at u must succeed at one of the selected zeros.
    solutions = {}
    for u in sorted(entries):
        choices = [s - entries.keys() for s in supports if u in s]
        result = cover(choices, 4)
        if result is not None:
            if len(result) != 4 or any(s.isdisjoint(result) for s in choices):
                raise ArithmeticError(f"Invalid cover for {u}")
            solutions[u] = sorted(result)
            print(u, "->", *solutions[u])

    table = sorted(("15286734", "25176834", "15267834", "12374856"))
    if len(solutions) != 6 or solutions.get("15276834") != table:
        raise ArithmeticError("Expected six covers including Table 1")


if __name__ == "__main__":
    main()
