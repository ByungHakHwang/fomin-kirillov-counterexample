# Computations for the counterexample in $\mathcal E_8$

Each script runs independently and exits with an error if a check fails. The proofs in
the paper and the Lean formalization do not depend on these scripts.

From this directory, run the search and the verification with Python 3.9 or later.

```sh
python3 action_cover.py
python3 verify_five_starts.py
```

Only the full matrix computation requires SciPy. In a Python environment of your choice, run

```sh
python3 -m pip install scipy
python3 check_entrywise.py
```

## Finding the five permutations (Remark 4.4)

Let $F = h_4^2 - h_3 h_5$, evaluated at the first three Dunkl elements.
[`action_cover.py`](action_cover.py) computes $g = 65423817$ from the word in Remark 4.4
and uses the Pieri formula to find the 104 permutations $u$ for which the entry
$(u,ug)$ of $F$ is nonzero.

For each such $u$, the script looks for four permutations with zero entries that
cover all degree-eight words sending $u$ to $ug$. A word is covered if it sends
at least one of the four permutations $v$ to $vg$. Such a cover gives an inequality as in
Proposition 3.4, with $u$ in place of $u_0$ and the four permutations in place of
$u_1,\dots,u_4$. The script prints one cover for each of six choices of $u$. The line for
Table 1, with the four permutations in lexicographic order, is

```text
15276834 -> 12374856 15267834 15286734 25176834
```

Only words with product $g$ can send $u$ to $ug$. The search keeps the lexicographically
first word in each class under commutation of disjoint letters. It skips a class if any
word in it contains a square or a pair $[ij][jk]$ or $[jk][ij]$ with $i<j<k$.
Squares vanish, and the triangle relations write either pair as a sum of two words.
Each summand has a larger sum of edge lengths, so repeated splitting terminates.
An inequality valid on the remaining words therefore holds on all the original words.

This leaves 10,713 representatives. Each letter imposes a comparison between two
initial values. The topological orders of these comparisons give exactly the starting
permutations on which the word acts nontrivially.

## Checking the counterexample (Propositions 3.4 and 4.2)

[`verify_five_starts.py`](verify_five_starts.py) uses Table 1 directly. It counts
four-letter paths forward from the permutations $u_i$ and backward from the permutations
$u_ig$. Backward steps exchange decreasing pairs. Matching the two halves for $u_0$ and
$u_0g$ counts all 259,968 words with $\varphi_0=1$. For every such word, the two halves
also match for at least one of $u_1,\dots,u_4$.

The script computes the Schubert polynomial by divided differences and applies the
signed Dunkl sums directly. The five entries of $F$ are $(1,0,0,0,0)$, so $\psi(F)=-1$.

## Computing the full matrix (Sections 1 and 7)

[`check_entrywise.py`](check_entrywise.py) builds the three sparse Dunkl matrices on
$\mathbb Q[S_8]$ and uses $h_r(X,t)=h_r(X)+h_{r-1}(X,t)t$. The calculation uses signed
64-bit integers. Even before cancellation, each entry is bounded in absolute value by
$(15^2+10\cdot21)7^8<2^{63}$, counting the terms in the two products and the seven choices
in each Dunkl sum.

Of the $40{,}320^2$ entries, 1,065,600 are nonzero. Their distribution is

| Value | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Count | 633,600 | 305,280 | 86,400 | 34,560 | 5,760 |
