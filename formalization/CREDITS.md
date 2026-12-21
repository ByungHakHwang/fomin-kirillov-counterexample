# Credits

## Dependencies

| Library | Revision | License |
|---|---|---|
| [Mathlib](https://github.com/leanprover-community/mathlib4) | `56a005855ea17e0b0958f73ec801ae140b0a1679` (tag `v4.35.0`) | Apache-2.0 |
| [Tau Ceti](https://github.com/TauCetiProject/TauCeti) | `040e460d13a512f97280ca701265d75f71114490` (tag `v4.35.0+patch1`) | Apache-2.0 |

Tau Ceti provides Schur polynomials, the Jacobi–Trudi identity and the factorization of full
columns. All revisions, including those
of Mathlib's own dependencies, are pinned in `lake-manifest.json`.

## Code ported from Tau Ceti

The dual Jacobi–Trudi identity is not in Tau Ceti `v4.35.0+patch1`, and Tau Ceti `main` needs a
later version of Lean. The eight files of `FKNonneg/Port/TauCeti/` are therefore ported from Tau
Ceti `main` at commit `b38e00ea26b2f42e0e196c69c8d0c17898deef93`, keeping only what the proof of
the dual Jacobi–Trudi identity uses. They remain under the Apache-2.0 license, with copyright held
by the Tau Ceti contributors. Each file keeps the Apache-2.0 header of its source and names the
source file. The changes are the following.

* The files are plain Lean files: `module`, `public import` and `public section` are removed.
* The namespace `TauCeti` becomes `FKNonneg.Port`, with `_root_.` added where needed.
* A few declarations are merged from several source files or adapted to `v4.35.0+patch1`, as
  the header of each file describes.

| File | Source in Tau Ceti `main` |
|---|---|
| `Port/TauCeti/Parity.lean` | `TauCeti/Algebra/Ring/Parity.lean` |
| `Port/TauCeti/OffsetSign.lean` | `TauCeti/LinearAlgebra/Matrix/Determinant/OffsetSign.lean` |
| `Port/TauCeti/ComplementaryMinor.lean` | `TauCeti/LinearAlgebra/Matrix/Determinant/ComplementaryMinor.lean` |
| `Port/TauCeti/BoxShuffle.lean` | `TauCeti/Combinatorics/Young/BoxShuffle.lean` |
| `Port/TauCeti/ToeplitzMinor.lean` | `TauCeti/RingTheory/MvPolynomial/Symmetric/Complete/ToeplitzMinor.lean` |
| `Port/TauCeti/EsymmInt.lean` | `TauCeti/RingTheory/MvPolynomial/Symmetric/Elementary.lean` (section `esymmInt`) |
| `Port/TauCeti/CompleteElementary.lean` | `TauCeti/RingTheory/MvPolynomial/Symmetric/Complete/Elementary.lean`, with lemmas from `Symmetric/Elementary.lean` and `PowerSeries/Geometric/Basic.lean` |
| `Port/TauCeti/DualJacobiTrudi.lean` | `TauCeti/RingTheory/MvPolynomial/Symmetric/Schur/DualJacobiTrudi.lean` |

## Code from SchubertLift

The definition of Schubert polynomials uses SchubertLift, a separate formalization of Schubert
polynomials by the author. The seven files of `FKNonneg/Vendor/SchubertLift/` are taken from
SchubertLift at commit `d22d702` (namespace `SchubertLift`), which was written for Lean
`v4.33.1`. Apart from imports and comments, 28 lines of statements and proofs changed:

* `import Mathlib` is replaced by narrower imports.
* The deprecated lemmas `if_pos`, `if_neg`, `if_true` and `if_false` are replaced by
  `ite_eq_left`, `ite_eq_right`, `ite_true` and `ite_false` in rewriting steps.
* Seven lines follow changes in Mathlib's API (for example, `coeff m f` becomes `f.coeff m`, and
  `Finsupp.mapDomain_apply` becomes `Finsupp.mapDomain_apply_of_injective`).

No definition changed.

| File | Source in SchubertLift |
|---|---|
| `Vendor/SchubertLift/Basic.lean` | `formal/SchubertLift/Basic.lean` |
| `Vendor/SchubertLift/Length.lean` | `formal/SchubertLift/Perm/Length.lean` |
| `Vendor/SchubertLift/Action.lean` | `formal/SchubertLift/Poly/Action.lean` |
| `Vendor/SchubertLift/DividedDiff.lean` | `formal/SchubertLift/Poly/DividedDiff.lean` |
| `Vendor/SchubertLift/NilCoxeter.lean` | `formal/SchubertLift/Poly/NilCoxeter.lean` |
| `Vendor/SchubertLift/Double.lean` | `formal/SchubertLift/Schubert/Double.lean` |
| `Vendor/SchubertLift/Chain.lean` | `formal/SchubertLift/Newton/Chain.lean` |
