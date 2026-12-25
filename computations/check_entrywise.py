"""Compute the full action matrix in Section 7, with starting permutations as rows."""

from collections import Counter
from itertools import permutations

from scipy.sparse import csr_matrix, identity


def dunkl(i, index):
    """Matrix of theta_i = sum_{j != i} [ij]. Positions are zero-based."""
    rows, cols, signs = [], [], []
    for u, row in index.items():
        for j in range(8):
            a, b = sorted((i, j))
            if u[a] < u[b]:
                v = list(u)
                v[i], v[j] = v[j], v[i]
                rows.append(row)
                cols.append(index["".join(v)])
                signs.append(1 if i < j else -1)
    return csr_matrix((signs, (rows, cols)), shape=(len(index),) * 2, dtype="int64")


def schur_matrix(index):
    size = len(index)
    h = [identity(size, dtype="int64", format="csr")]
    h.extend(csr_matrix((size, size), dtype="int64") for _ in range(5))
    for i in range(3):
        theta = dunkl(i, index)
        # h_r(X, t) = h_r(X) + h_{r-1}(X, t) t, so update in increasing degree.
        for r in range(1, 6):
            h[r] = h[r] + h[r - 1] @ theta
    return h[4] @ h[4] - h[3] @ h[5]


def main():
    index = {"".join(u): i for i, u in enumerate(permutations("12345678"))}
    matrix = schur_matrix(index)
    matrix.sum_duplicates()
    matrix.eliminate_zeros()
    counts = Counter(matrix.data.tolist())
    if counts != {1: 633600, 2: 305280, 3: 86400, 4: 34560, 5: 5760}:
        raise ArithmeticError(f"Unexpected nonzero entries: {counts}")

    starts = ("15276834", "15286734", "25176834", "15267834", "12374856")
    entries = []
    for u in starts:
        v = "".join(u[int(j) - 1] for j in "65423817")
        entries.append(int(matrix[index[u], index[v]]))
    if entries != [1, 0, 0, 0, 0]:
        raise ArithmeticError(f"Unexpected five entries: {entries}")

    print(f"Nonzero entries: {matrix.nnz:,}")
    print("Counts by value:", dict(sorted(counts.items())))
    print("Five entries:", entries)


if __name__ == "__main__":
    main()
