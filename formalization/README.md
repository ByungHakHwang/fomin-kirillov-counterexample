# FKNonneg

A Lean 4 formalization of Sections 1–5 and Appendix A of the paper *A counterexample to the
Fomin–Kirillov nonnegativity conjecture*, built on Mathlib.

Every theorem, lemma, proposition and corollary of Sections 1–5 and Appendix A is stated and
proved, and so are Remarks 4.3 and 5.8 and the definitions, examples and tables that the proofs use. This includes
the results the paper cites and uses as steps: the Pieri formula of Postnikov, Macdonald's formula
for Schubert polynomials of Grassmannian permutations, and the commutation of the Dunkl elements.
Sections 6 (the Nichols–Woronowicz algebra) and 7 (consequences for related conjectures) are not
formalized. `MAPPING.md` lists the other parts of the paper that are not formalized.

## Main results

`FKNonneg/Paper.lean` states the results in the order of the paper, in namespace
`FKNonneg.Paper`. Each numbered result is stated by a theorem named after its LaTeX label. For
example, Theorem 1.2 reads

```lean
theorem thm_main :
    oneLine wMain = [1, 6, 7, 2, 3, 4, 5, 8] ∧
      schubertTheta ℚ wMain = schurTheta ℚ 8 3 (twoRow 4 4) ∧
      schurTheta ℚ 8 3 (twoRow 4 4) ∉ Eplus ℚ 8 ∧
      schubertTheta ℤ wMain ∉ EplusNat ℤ 8

theorem not_conj_FK : ¬ FKConjecture
```

`MAPPING.md` lists, for every item of the paper, the corresponding theorem of
`FKNonneg/Paper.lean`, and the differences in form between the two.

## Axioms

The proofs contain no `sorry` and no `native_decide`. Finite computations use the kernel's
`decide`. `FKNonneg/Audit.lean` runs `#assert_std_axioms` on every theorem of
`FKNonneg/Paper.lean`, so the build fails unless each of them depends only on `propext`,
`Classical.choice` and `Quot.sound`.

## Building

Install [elan](https://github.com/leanprover/elan), then run, in this directory,

```sh
lake exe cache get   # download the compiled Mathlib
lake build           # build the library and run the axiom audit
```

The build of the library takes a few minutes. The axioms of the main theorems are printed at the
end of the build log. For a check that replays every declaration in the Lean kernel, run

```sh
lake env leanchecker --fresh FKNonneg
```

Versions (pinned in `lake-manifest.json`): Lean `v4.35.0`, Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679` (tag `v4.35.0`), Tau Ceti
`040e460d13a512f97280ca701265d75f71114490` (tag `v4.35.0+patch1`).

## Layout

| Directory | Content |
|---|---|
| `FKNonneg/Basic` | words, the permutation `π(m)`, the sets `𝓗_{k,n}(r)`, conditions of Lemma 2.4, the data of §3 |
| `FKNonneg/Algebra` | the algebra `E_n`, Dunkl elements, nonnegative combinations, grading, restriction and the automorphism `ω` |
| `FKNonneg/Symm` | two-row Schur polynomials and complete homogeneous symmetric polynomials |
| `FKNonneg/Schubert` | Schubert polynomials, Grassmannian permutations, Macdonald's formula |
| `FKNonneg/Pieri` | Theorem 2.1 and Corollary 2.2 |
| `FKNonneg/Rep` | the action on permutations, Lemmas 2.3, 2.4 and 3.1 |
| `FKNonneg/Degree8` | Lemmas 3.2 and 3.3, the forms `φ_i` and `ψ`, Proposition 3.4 |
| `FKNonneg/Main` | Lemma 4.1, Tables 2 and 3, Proposition 4.2, Theorem 1.2, Remark 4.3 |
| `FKNonneg/Family` | Section 5 |
| `FKNonneg/Appendix` | Appendix A: the grading by set partitions, closed sets, Lemmas A.2–A.4, Theorem A.1, Corollary A.5 |
| `FKNonneg/Port/TauCeti` | the dual Jacobi–Trudi identity, ported from Tau Ceti |
| `FKNonneg/Vendor/SchubertLift` | Schubert polynomials and divided differences, from SchubertLift |
| `FKNonneg/Paper.lean` | the results of the paper, in order |
| `FKNonneg/Audit.lean`, `FKNonneg/AuditCmd.lean` | the axiom audit |

`CREDITS.md` describes the code taken from Tau Ceti and SchubertLift.

## License

The code in this directory is licensed under the Apache License 2.0 (see `LICENSE`).
