import FKNonneg.Basic.Gen
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.BigOperators.Fin

/-!
# The Fomin–Kirillov algebra

The Fomin–Kirillov algebra `FKAlg R n`, the paper's `E_n` over a commutative ring `R` in place of
`ℚ`, in the presentation of §2.1: generators `[ij]` with `i < j` (`gen`), and relations given by
the squares, the commutators of generators with disjoint indices, and the relations (2.1). The
file also defines `[ij]` for all `i, j` (`br`, with `[ji] = -[ij]`), the monomial of a word
(`mono`) and the Dunkl elements `θ_i` (`theta`, `thetaN`) of §1.
-/

namespace FKNonneg

/-! ### The algebra `E_n`, the elements `[ij]`, monomials and `θ_i` -/

section Defs
variable (R : Type*) [CommRing R] (n : ℕ)

/-- The defining relations of `E_n` in the `i < j` presentation (paper §2.1): the squares, the
commutators of disjoint generators and the triangle relations (2.1). -/
inductive FKRel : FreeAlgebra R (Gen n) → FreeAlgebra R (Gen n) → Prop
  /-- `[ij]² = 0`. -/
  | sq (a : Gen n) : FKRel (FreeAlgebra.ι R a * FreeAlgebra.ι R a) 0
  /-- `[ij][kl] = [kl][ij]` for `{i,j} ∩ {k,l} = ∅`. -/
  | comm (a b : Gen n)
      (h : a.1.1 ≠ b.1.1 ∧ a.1.1 ≠ b.1.2 ∧ a.1.2 ≠ b.1.1 ∧ a.1.2 ≠ b.1.2) :
      FKRel (FreeAlgebra.ι R a * FreeAlgebra.ι R b) (FreeAlgebra.ι R b * FreeAlgebra.ι R a)
  /-- `[ij][jk] = [jk][ik] + [ik][ij]` for `i < j < k`. -/
  | tri₁ (i j k : Fin n) (hij : i < j) (hjk : j < k) :
      FKRel (FreeAlgebra.ι R ⟨(i, j), hij⟩ * FreeAlgebra.ι R ⟨(j, k), hjk⟩)
        (FreeAlgebra.ι R ⟨(j, k), hjk⟩ * FreeAlgebra.ι R ⟨(i, k), hij.trans hjk⟩ +
          FreeAlgebra.ι R ⟨(i, k), hij.trans hjk⟩ * FreeAlgebra.ι R ⟨(i, j), hij⟩)
  /-- `[jk][ij] = [ik][jk] + [ij][ik]` for `i < j < k`. -/
  | tri₂ (i j k : Fin n) (hij : i < j) (hjk : j < k) :
      FKRel (FreeAlgebra.ι R ⟨(j, k), hjk⟩ * FreeAlgebra.ι R ⟨(i, j), hij⟩)
        (FreeAlgebra.ι R ⟨(i, k), hij.trans hjk⟩ * FreeAlgebra.ι R ⟨(j, k), hjk⟩ +
          FreeAlgebra.ι R ⟨(i, j), hij⟩ * FreeAlgebra.ι R ⟨(i, k), hij.trans hjk⟩)

/-- The Fomin–Kirillov algebra `E_n` over `R`. -/
def FKAlg : Type _ := RingQuot (FKRel R n)

noncomputable instance : Ring (FKAlg R n) := inferInstanceAs (Ring (RingQuot (FKRel R n)))
noncomputable instance : Algebra R (FKAlg R n) :=
  inferInstanceAs (Algebra R (RingQuot (FKRel R n)))

end Defs

namespace FKAlg
variable (R : Type*) [CommRing R] {n : ℕ}

/-- The generator `[ij]`, `i < j`. -/
noncomputable def gen (a : Gen n) : FKAlg R n :=
  RingQuot.mkAlgHom R (FKRel R n) (FreeAlgebra.ι R a)

/-- `[ij]` for all `i, j`: `[ji] = -[ij]` (paper's convention) and `[ii] = 0`. -/
noncomputable def br (i j : Fin n) : FKAlg R n :=
  if h : i < j then gen R ⟨(i, j), h⟩ else if h' : j < i then -gen R ⟨(j, i), h'⟩ else 0

/-- The monomial `[i₁j₁] ⋯ [i_dj_d]` of a word (the empty word gives `1`). -/
noncomputable def mono (w : List (Gen n)) : FKAlg R n := (w.map (gen R)).prod

/-- The Dunkl element `θ_i = Σ_{j ≠ i} [ij]`. -/
noncomputable def theta (i : Fin n) : FKAlg R n := ∑ j, br R i j

variable (n) in
/-- `θ_i` for a natural-number index (0-based), and `0` if `i ≥ n`. -/
noncomputable def thetaN (i : ℕ) : FKAlg R n := if h : i < n then theta R ⟨i, h⟩ else 0

end FKAlg

end FKNonneg
