# A counterexample to the Fomin–Kirillov nonnegativity conjecture

This repository contains the paper *A counterexample to the Fomin–Kirillov nonnegativity
conjecture* by Byung-Hak Hwang, a Lean 4 formalization of its main results, and Python scripts
for the computations in the paper.

Fomin and Kirillov conjectured that every Schubert polynomial 𝔖_w, evaluated at the Dunkl
elements θ_1, …, θ_n of the Fomin–Kirillov algebra E_n, is a nonnegative integer combination of
monomials in the generators [ij] with i < j. The paper shows that this fails for n = 8 and
w = 16723458, even with nonnegative rational coefficients. It also shows that the conjecture holds
for every Grassmannian permutation in S_n with n ≤ 7, so n = 8 is the smallest n for which it fails
for a Grassmannian permutation.

## Contents

- `paper.pdf`: the paper.
- `formalization/`: a Lean 4 formalization of Sections 1–5 and Appendix A of the paper, built on
  Mathlib. Every theorem, lemma, proposition and corollary of these parts is proved, with no `sorry` and only
  the standard axioms. The main theorem is `FKNonneg.Paper.thm_main` in
  `formalization/FKNonneg/Paper.lean`. See `formalization/README.md`, and
  `formalization/MAPPING.md` for the correspondence with the paper.
- `computations/`: Python scripts that find the five permutations of Table 1, check the
  counterexample independently, and compute the matrix of s_(4,4)(θ_1, θ_2, θ_3) on ℚ[S_8]
  (Sections 1 and 7). See `computations/README.md`.

## Checking the formalization

Install [elan](https://github.com/leanprover/elan), then run

```sh
cd formalization
lake exe cache get
lake build
```

## License

The code in `formalization/` and `computations/` is licensed under the Apache License 2.0 (see
`formalization/LICENSE` and `computations/LICENSE`). The paper (`paper.pdf`) is not covered by
this license. All rights reserved.
