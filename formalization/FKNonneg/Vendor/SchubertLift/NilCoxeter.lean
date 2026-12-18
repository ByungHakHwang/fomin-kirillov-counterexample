import FKNonneg.Vendor.SchubertLift.DividedDiff
import FKNonneg.Vendor.SchubertLift.Length

-- Adapted from SchubertLift, `formal/SchubertLift/Poly/NilCoxeter.lean` at commit d22d702 (see `CREDITS.md`).

/-!
# From SchubertLift: `Poly/NilCoxeter.lean`

* Changes from the source, which was written for Lean v4.33.1: `import Mathlib` replaced
  by narrow imports; the deprecated `if_pos`/`if_neg`/`if_true`/`if_false` replaced by
  `ite_eq_left`/`ite_eq_right`/`ite_true`/`ite_false` (same statements).
  Every declaration, statement and proof is otherwise verbatim.
* References to "the paper" in this file are to SchubertLift's own notes, not to the paper
  formalized in `FKNonneg/Paper.lean`.
-/

/-!
# The operators `∂_w` and the nil-Coxeter relations

For a word `a = [i₁, …, iₚ]` we set `ddWord a = ∂_{i₁} ∘ ⋯ ∘ ∂_{iₚ}` (the rightmost factor
acts first), and `∂_w = ddWord a` for a chosen reduced word `a` of `w`.

The main result is **word independence**: `ddWord a = ∂_{wordProd a}` for *every* reduced
word `a`, proved *without* Matsumoto's theorem by a strong induction on the length which
simultaneously establishes the left-descent recursion `∂_w = ∂ᵢ ∂_{sᵢ w}` for *every* left
descent `i` of `w` (using only `∂ᵢ² = 0`, the commutation and braid relations).

Consequences: non-reduced words give the zero operator, the nil-Coxeter product rule
`∂_w ∂_v = ∂_{wv}` if `ℓ(wv) = ℓ(w) + ℓ(v)` and `0` otherwise, naturality in the coefficient
ring, and the behaviour of `∂_w` with respect to degree, homogeneity and variable support.
-/

namespace SchubertLift

open MvPolynomial Perm

variable {A : Type*} [CommRing A]

/-! ### Definitions -/

/-- `ddWord [i₁, …, iₚ] = ∂_{i₁} ∘ ⋯ ∘ ∂_{iₚ}` (the rightmost factor acts first). -/
noncomputable def ddWord : List ℕ → Module.End A (Poly A)
  | [] => LinearMap.id
  | i :: a => dd i ∘ₗ ddWord a

/-- A chosen reduced word of `w`. -/
noncomputable def reducedWord (w : Perm) : List ℕ := Classical.choose (exists_reduced_word w)

/-- `∂_w`, via the chosen reduced word. -/
noncomputable def ddPerm (w : Perm) : Module.End A (Poly A) := ddWord (reducedWord w)

/-! ### Words -/

@[simp] theorem ddWord_nil : ddWord (A := A) [] = LinearMap.id := rfl

@[simp] theorem ddWord_cons (i : ℕ) (a : List ℕ) :
    ddWord (A := A) (i :: a) = dd i ∘ₗ ddWord a := rfl

theorem ddWord_append (a b : List ℕ) : ddWord (A := A) (a ++ b) = ddWord a ∘ₗ ddWord b := by
  induction a with
  | nil => rw [List.nil_append, ddWord_nil, LinearMap.id_comp]
  | cons i a ih => rw [List.cons_append, ddWord_cons, ddWord_cons, ih, LinearMap.comp_assoc]

theorem ddWord_singleton (i : ℕ) : ddWord (A := A) [i] = dd i := by
  rw [ddWord_cons, ddWord_nil, LinearMap.comp_id]

theorem ddWord_apply_cons (i : ℕ) (a : List ℕ) (f : Poly A) :
    ddWord (i :: a) f = dd i (ddWord a f) := rfl

theorem ddWord_apply_append (a b : List ℕ) (f : Poly A) :
    ddWord (a ++ b) f = ddWord a (ddWord b f) := by
  rw [ddWord_append, LinearMap.comp_apply]

theorem reducedWord_isReduced (w : Perm) : IsReduced (reducedWord w) :=
  (Classical.choose_spec (exists_reduced_word w)).1

theorem wordProd_reducedWord (w : Perm) : wordProd (reducedWord w) = w :=
  (Classical.choose_spec (exists_reduced_word w)).2

theorem length_reducedWord (w : Perm) : (reducedWord w).length = length w := by
  rw [← (reducedWord_isReduced w).length_eq, wordProd_reducedWord]

theorem ddPerm_def (w : Perm) : ddPerm (A := A) w = ddWord (reducedWord w) := rfl

theorem reducedWord_one : reducedWord 1 = [] := by
  rw [← List.length_eq_zero_iff, length_reducedWord, length_one]

/-! ### Operator identities for `dd`, as equalities of linear maps -/

theorem dd_comp_dd (i : ℕ) : dd i ∘ₗ dd i = (0 : Module.End A (Poly A)) :=
  LinearMap.ext fun f => dd_dd i f

theorem dd_comp_dd_comm {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    dd i ∘ₗ dd j = (dd j ∘ₗ dd i : Module.End A (Poly A)) :=
  LinearMap.ext fun f => dd_dd_comm h f

theorem dd_comp_braid (i : ℕ) :
    dd i ∘ₗ dd (i + 1) ∘ₗ dd i = (dd (i + 1) ∘ₗ dd i ∘ₗ dd (i + 1) : Module.End A (Poly A)) :=
  LinearMap.ext fun f => dd_braid i f

/-! ### Descent bookkeeping -/

/-- Far-apart simple reflections do not affect left descents. -/
theorem isLeftDescent_s_mul_iff_of_far {w : Perm} {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    IsLeftDescent (s j * w) i ↔ IsLeftDescent w i := by
  unfold IsLeftDescent
  rw [mul_inv_rev, s_inv]
  simp only [Perm.mul_apply]
  rw [s_apply_of_ne j (j := i) (by omega) (by omega),
    s_apply_of_ne j (j := i + 1) (by omega) (by omega)]

theorem length_s_mul_of_isLeftDescent {w : Perm} {i : ℕ} (h : IsLeftDescent w i) :
    length (s i * w) + 1 = length w :=
  (isLeftDescent_iff.mp h).symm

/-! ### Word independence -/

/-- The braid step of the word-independence induction: if the left-descent recursion holds
for all elements of length `< m`, and `i, i+1` are both left descents of `w` (of length `m`),
then `∂ᵢ ∂_{sᵢ w} = ∂ᵢ₊₁ ∂_{sᵢ₊₁ w}`. -/
private theorem braid_step {m : ℕ}
    (ih : ∀ m' < m, ∀ w : Perm, length w = m' → ∀ i, IsLeftDescent w i →
      ddPerm (A := A) w = dd i ∘ₗ ddPerm (s i * w))
    {w : Perm} (hw : length w = m) {i : ℕ} (h1 : IsLeftDescent w i)
    (h2 : IsLeftDescent w (i + 1)) :
    dd i ∘ₗ ddPerm (A := A) (s i * w) = dd (i + 1) ∘ₗ ddPerm (s (i + 1) * w) := by
  have hd1 : w⁻¹ (i + 1) < w⁻¹ i := h1
  have hd2 : w⁻¹ (i + 1 + 1) < w⁻¹ (i + 1) := h2
  -- lengths
  have hl1 := length_s_mul_of_isLeftDescent h1
  have hl2 := length_s_mul_of_isLeftDescent h2
  -- descents of `x₁ = s (i+1) * w`, `y₁ = s i * w`
  have hx1 : IsLeftDescent (s (i + 1) * w) i := by
    unfold IsLeftDescent
    rw [mul_inv_rev, s_inv]
    simp only [Perm.mul_apply, s_apply_self]
    rw [s_apply_of_ne (i + 1) (j := i) (by omega) (by omega)]
    exact lt_trans hd2 hd1
  have hy1 : IsLeftDescent (s i * w) (i + 1) := by
    unfold IsLeftDescent
    rw [mul_inv_rev, s_inv]
    simp only [Perm.mul_apply, s_apply_succ]
    rw [s_apply_of_ne i (j := i + 1 + 1) (by omega) (by omega)]
    exact lt_trans hd2 hd1
  have hlx1 := length_s_mul_of_isLeftDescent hx1
  have hly1 := length_s_mul_of_isLeftDescent hy1
  -- descents of `x₂ = s i * x₁`, `y₂ = s (i+1) * y₁`
  have hx2 : IsLeftDescent (s i * (s (i + 1) * w)) (i + 1) := by
    unfold IsLeftDescent
    rw [mul_inv_rev, mul_inv_rev, s_inv, s_inv]
    simp only [Perm.mul_apply, s_apply_succ]
    rw [s_apply_of_ne i (j := i + 1 + 1) (by omega) (by omega),
      s_apply_of_ne (i + 1) (j := i) (by omega) (by omega), s_apply_succ]
    exact hd1
  have hy2 : IsLeftDescent (s (i + 1) * (s i * w)) i := by
    unfold IsLeftDescent
    rw [mul_inv_rev, mul_inv_rev, s_inv, s_inv]
    simp only [Perm.mul_apply, s_apply_self]
    rw [s_apply_of_ne (i + 1) (j := i) (by omega) (by omega),
      s_apply_of_ne i (j := i + 1 + 1) (by omega) (by omega), s_apply_self]
    exact hd2
  -- the two chains
  have e1 : ddPerm (A := A) (s (i + 1) * w) = dd i ∘ₗ ddPerm (s i * (s (i + 1) * w)) :=
    ih _ (by omega) _ rfl i hx1
  have e2 : ddPerm (A := A) (s i * (s (i + 1) * w))
      = dd (i + 1) ∘ₗ ddPerm (s (i + 1) * (s i * (s (i + 1) * w))) :=
    ih _ (by omega) _ rfl (i + 1) hx2
  have e3 : ddPerm (A := A) (s i * w) = dd (i + 1) ∘ₗ ddPerm (s (i + 1) * (s i * w)) :=
    ih _ (by omega) _ rfl (i + 1) hy1
  have e4 : ddPerm (A := A) (s (i + 1) * (s i * w))
      = dd i ∘ₗ ddPerm (s i * (s (i + 1) * (s i * w))) :=
    ih _ (by omega) _ rfl i hy2
  have hbraid : s (i + 1) * (s i * (s (i + 1) * w)) = s i * (s (i + 1) * (s i * w)) := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, s_braid]
  rw [e3, e4, e1, e2, hbraid]
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.comp_apply]
  exact dd_braid i _

/-- The combined induction statement: for every `m`, the left-descent recursion holds for
every element of length `m` and every left descent, and `ddWord a = ∂_{wordProd a}` for
every reduced word `a` of length `m`. -/
private theorem key (m : ℕ) :
    (∀ w : Perm, length w = m → ∀ i, IsLeftDescent w i →
        ddPerm (A := A) w = dd i ∘ₗ ddPerm (s i * w)) ∧
      (∀ a : List ℕ, IsReduced a → a.length = m → ddWord (A := A) a = ddPerm (wordProd a)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have ihT : ∀ m' < m, ∀ w : Perm, length w = m' → ∀ i, IsLeftDescent w i →
        ddPerm (A := A) w = dd i ∘ₗ ddPerm (s i * w) := fun m' hm' => (ih m' hm').1
    have ihC : ∀ m' < m, ∀ a : List ℕ, IsReduced a → a.length = m' →
        ddWord (A := A) a = ddPerm (wordProd a) := fun m' hm' => (ih m' hm').2
    -- Part T: the left-descent recursion at length `m`.
    have hT : ∀ w : Perm, length w = m → ∀ i, IsLeftDescent w i →
        ddPerm (A := A) w = dd i ∘ₗ ddPerm (s i * w) := by
      intro w hw i hi
      have hli := length_s_mul_of_isLeftDescent hi
      -- the chosen reduced word of `w` is nonempty
      have hne : reducedWord w ≠ [] := by
        intro h
        have := length_reducedWord w
        rw [h, List.length_nil] at this
        omega
      obtain ⟨j, a', hja⟩ := List.exists_cons_of_ne_nil hne
      have hred : IsReduced (j :: a') := hja ▸ reducedWord_isReduced w
      obtain ⟨hred', hlen'⟩ := isReduced_cons_iff.mp hred
      have hprod : s j * wordProd a' = w := by
        rw [← wordProd_cons, ← hja, wordProd_reducedWord]
      have hprod' : wordProd a' = s j * w := by rw [← hprod, s_mul_s_mul]
      have hlena : a'.length + 1 = m := by
        have := length_reducedWord w
        rw [hja, List.length_cons] at this
        omega
      have hdj : IsLeftDescent w j := by
        rw [isLeftDescent_iff, ← hprod', ← hprod]
        exact hlen'
      have hlj := length_s_mul_of_isLeftDescent hdj
      -- (★)
      have star : ddPerm (A := A) w = dd j ∘ₗ ddPerm (s j * w) := by
        rw [ddPerm_def w, hja, ddWord_cons, ihC (m - 1) (by omega) a' hred' (by omega), hprod']
      by_cases hij : i = j
      · rw [hij]; exact star
      by_cases hfar : i + 2 ≤ j ∨ j + 2 ≤ i
      · -- commuting case
        have hi' : IsLeftDescent (s j * w) i := (isLeftDescent_s_mul_iff_of_far hfar).mpr hi
        have hj' : IsLeftDescent (s i * w) j := (isLeftDescent_s_mul_iff_of_far hfar.symm).mpr hdj
        have e1 : ddPerm (A := A) (s j * w) = dd i ∘ₗ ddPerm (s i * (s j * w)) :=
          ihT _ (by omega) _ rfl i hi'
        have e2 : ddPerm (A := A) (s i * w) = dd j ∘ₗ ddPerm (s j * (s i * w)) :=
          ihT _ (by omega) _ rfl j hj'
        have hcomm : s i * (s j * w) = s j * (s i * w) := by
          rw [← mul_assoc, s_comm hfar, mul_assoc]
        rw [star, e1, e2, hcomm]
        refine LinearMap.ext fun f => ?_
        simp only [LinearMap.comp_apply]
        exact dd_dd_comm hfar.symm _
      · -- braid case
        rcases (show j = i + 1 ∨ i = j + 1 by omega) with hji | hij'
        · subst hji
          rw [star, braid_step ihT hw hi hdj]
        · subst hij'
          rw [star, braid_step ihT hw hdj hi]
    refine ⟨hT, ?_⟩
    -- Part C: word independence at length `m`.
    intro a ha hlen
    cases a with
    | nil =>
      rw [ddWord_nil, wordProd_nil, ddPerm_def, reducedWord_one, ddWord_nil]
    | cons k a' =>
      obtain ⟨ha', hlen'⟩ := isReduced_cons_iff.mp ha
      rw [List.length_cons] at hlen
      have hdk : IsLeftDescent (wordProd (k :: a')) k := by
        rw [isLeftDescent_iff, wordProd_cons, s_mul_s_mul]
        exact hlen'
      have hlenk : length (wordProd (k :: a')) = m := by rw [ha.length_eq, List.length_cons, hlen]
      rw [ddWord_cons, ihC (m - 1) (by omega) a' ha' (by omega), hT _ hlenk k hdk, wordProd_cons,
        s_mul_s_mul]

/-- **Word independence**: `ddWord a = ∂_{wordProd a}` for every reduced word `a`. -/
theorem ddWord_eq_ddPerm {a : List ℕ} (ha : IsReduced a) :
    ddWord (A := A) a = ddPerm (wordProd a) :=
  (key a.length).2 a ha rfl

/-- Left-descent recursion (for *every* left descent, not just the chosen one). -/
theorem ddPerm_eq_dd_comp_of_isLeftDescent {w : Perm} {i : ℕ} (h : IsLeftDescent w i) :
    ddPerm (A := A) w = dd i ∘ₗ ddPerm (s i * w) :=
  (key (length w)).1 w rfl i h

/-- Non-reduced words give the zero operator. -/
theorem ddWord_eq_zero_of_not_isReduced {a : List ℕ} (ha : ¬ IsReduced a) :
    ddWord (A := A) a = 0 := by
  induction a with
  | nil => exact absurd isReduced_nil ha
  | cons k a' ih =>
    by_cases ha' : IsReduced a'
    · have hdk : IsLeftDescent (wordProd a') k := by
        rw [isLeftDescent_iff]
        rcases length_s_mul_eq_or (wordProd a') k with h | h
        · exact absurd (isReduced_cons_iff.mpr ⟨ha', h⟩) ha
        · exact h
      rw [ddWord_cons, ddWord_eq_ddPerm ha', ddPerm_eq_dd_comp_of_isLeftDescent hdk,
        ← LinearMap.comp_assoc, dd_comp_dd, LinearMap.zero_comp]
    · rw [ddWord_cons, ih ha', LinearMap.comp_zero]

open scoped Classical in
theorem ddWord_eq_ite (a : List ℕ) :
    ddWord (A := A) a = if IsReduced a then ddPerm (wordProd a) else 0 := by
  split_ifs with h
  · exact ddWord_eq_ddPerm h
  · exact ddWord_eq_zero_of_not_isReduced h

@[simp] theorem ddPerm_one : ddPerm (A := A) 1 = LinearMap.id := by
  rw [ddPerm_def, reducedWord_one, ddWord_nil]

@[simp] theorem ddPerm_s (i : ℕ) : ddPerm (A := A) (s i) = dd i := by
  rw [← wordProd_singleton i, ← ddWord_eq_ddPerm (isReduced_singleton i), ddWord_singleton]

/-! ### The nil-Coxeter product rule -/

theorem ddPerm_mul_of_length_add {w v : Perm} (h : length (w * v) = length w + length v) :
    ddPerm (A := A) (w * v) = ddPerm w ∘ₗ ddPerm v := by
  have hred : IsReduced (reducedWord w ++ reducedWord v) := by
    rw [isReduced_append_iff, wordProd_reducedWord, wordProd_reducedWord]
    exact ⟨reducedWord_isReduced w, reducedWord_isReduced v, h⟩
  have := ddWord_eq_ddPerm (A := A) hred
  rw [ddWord_append, wordProd_append, wordProd_reducedWord, wordProd_reducedWord] at this
  rw [← this, ddPerm_def w, ddPerm_def v]

theorem ddPerm_eq_comp_dd_of_isRightDescent {w : Perm} {i : ℕ} (h : IsRightDescent w i) :
    ddPerm (A := A) w = ddPerm (w * s i) ∘ₗ dd i := by
  have hlen : length (w * s i * s i) = length (w * s i) + length (s i) := by
    rw [mul_s_mul_s, length_s]
    exact isRightDescent_iff.mp h
  rw [← ddPerm_s i, ← ddPerm_mul_of_length_add hlen, mul_s_mul_s]

/-- Nil-Coxeter product rule: `∂_w ∂_v = ∂_{wv}` if lengths add, `0` otherwise. -/
theorem ddPerm_comp_ddPerm (w v : Perm) :
    ddPerm (A := A) w ∘ₗ ddPerm v =
      if length (w * v) = length w + length v then ddPerm (w * v) else 0 := by
  split_ifs with h
  · exact (ddPerm_mul_of_length_add h).symm
  · have hnot : ¬ IsReduced (reducedWord w ++ reducedWord v) := by
      rw [isReduced_append_iff, wordProd_reducedWord, wordProd_reducedWord]
      exact fun h' => h h'.2.2
    have := ddWord_eq_zero_of_not_isReduced (A := A) hnot
    rwa [ddWord_append] at this

theorem ddPerm_comp_ddPerm_eq_zero {w v : Perm} (h : length (w * v) ≠ length w + length v) :
    ddPerm (A := A) w ∘ₗ ddPerm v = 0 := by
  rw [ddPerm_comp_ddPerm, ite_eq_right h]

open scoped Classical in
theorem dd_comp_ddPerm (i : ℕ) (w : Perm) :
    dd i ∘ₗ ddPerm (A := A) w = if IsLeftDescent w i then 0 else ddPerm (s i * w) := by
  split_ifs with h
  · rw [ddPerm_eq_dd_comp_of_isLeftDescent h, ← LinearMap.comp_assoc, dd_comp_dd,
      LinearMap.zero_comp]
  · have hlen : length (s i * w) = length (s i) + length w := by
      rw [length_s, not_isLeftDescent_iff.mp h, add_comm]
    rw [ddPerm_mul_of_length_add hlen, ddPerm_s]

open scoped Classical in
theorem ddPerm_comp_dd (w : Perm) (i : ℕ) :
    ddPerm (A := A) w ∘ₗ dd i = if IsRightDescent w i then 0 else ddPerm (w * s i) := by
  split_ifs with h
  · rw [ddPerm_eq_comp_dd_of_isRightDescent h, LinearMap.comp_assoc, dd_comp_dd,
      LinearMap.comp_zero]
  · have hlen : length (w * s i) = length w + length (s i) := by
      rw [length_s, not_isRightDescent_iff.mp h]
    rw [ddPerm_mul_of_length_add hlen, ddPerm_s]

theorem dd_comp_ddPerm_of_isLeftDescent {w : Perm} {i : ℕ} (h : IsLeftDescent w i) :
    dd i ∘ₗ ddPerm (A := A) w = 0 := by
  rw [dd_comp_ddPerm, ite_eq_left h]

theorem dd_comp_ddPerm_of_not_isLeftDescent {w : Perm} {i : ℕ} (h : ¬ IsLeftDescent w i) :
    dd i ∘ₗ ddPerm (A := A) w = ddPerm (s i * w) := by
  rw [dd_comp_ddPerm, ite_eq_right h]

theorem ddPerm_comp_dd_of_isRightDescent {w : Perm} {i : ℕ} (h : IsRightDescent w i) :
    ddPerm (A := A) w ∘ₗ dd i = 0 := by
  rw [ddPerm_comp_dd, ite_eq_left h]

theorem ddPerm_comp_dd_of_not_isRightDescent {w : Perm} {i : ℕ} (h : ¬ IsRightDescent w i) :
    ddPerm (A := A) w ∘ₗ dd i = ddPerm (w * s i) := by
  rw [ddPerm_comp_dd, ite_eq_right h]

/-- Pointwise form of the left-descent recursion. -/
theorem ddPerm_apply_of_isLeftDescent {w : Perm} {i : ℕ} (h : IsLeftDescent w i) (f : Poly A) :
    ddPerm w f = dd i (ddPerm (s i * w) f) := by
  rw [ddPerm_eq_dd_comp_of_isLeftDescent h, LinearMap.comp_apply]

/-- Pointwise form of the right-descent recursion. -/
theorem ddPerm_apply_of_isRightDescent {w : Perm} {i : ℕ} (h : IsRightDescent w i)
    (f : Poly A) : ddPerm w f = ddPerm (w * s i) (dd i f) := by
  rw [ddPerm_eq_comp_dd_of_isRightDescent h, LinearMap.comp_apply]

/-- Pointwise form of the product rule when lengths add. -/
theorem ddPerm_mul_apply_of_length_add {w v : Perm} (h : length (w * v) = length w + length v)
    (f : Poly A) : ddPerm (w * v) f = ddPerm w (ddPerm v f) := by
  rw [ddPerm_mul_of_length_add h, LinearMap.comp_apply]

/-! ### Naturality, degree, variable support -/

theorem map_ddWord {B : Type*} [CommRing B] (φ : A →+* B) (a : List ℕ) (f : Poly A) :
    map φ (ddWord a f) = ddWord a (map φ f) := by
  induction a with
  | nil => rfl
  | cons i a ih => rw [ddWord_apply_cons, ddWord_apply_cons, map_dd, ih]

theorem map_ddPerm {B : Type*} [CommRing B] (φ : A →+* B) (w : Perm) (f : Poly A) :
    map φ (ddPerm w f) = ddPerm w (map φ f) :=
  map_ddWord φ (reducedWord w) f

theorem ddWord_C_mul (a : List ℕ) (c : A) (f : Poly A) : ddWord a (C c * f) = C c * ddWord a f := by
  induction a with
  | nil => rfl
  | cons i a ih => rw [ddWord_apply_cons, ddWord_apply_cons, ih, dd_C_mul]

theorem ddPerm_C_mul (w : Perm) (c : A) (f : Poly A) : ddPerm w (C c * f) = C c * ddPerm w f :=
  ddWord_C_mul (reducedWord w) c f

/-- If `f` is homogeneous of degree `d + |a|` then `ddWord a f` is homogeneous of degree `d`. -/
protected theorem _root_.MvPolynomial.IsHomogeneous.ddWord {f : Poly A} {d : ℕ} {a : List ℕ}
    (hf : IsHomogeneous f (d + a.length)) : IsHomogeneous (SchubertLift.ddWord a f) d := by
  induction a generalizing d with
  | nil => simpa using hf
  | cons i a ih =>
    have hf' : IsHomogeneous f (d + 1 + a.length) := by
      have e : d + 1 + a.length = d + (i :: a).length := by rw [List.length_cons]; omega
      rw [e]; exact hf
    rw [ddWord_apply_cons]
    exact (ih hf').dd i

/-- If `f` is homogeneous of degree `d + |a|` then `ddWord a f` is homogeneous of degree `d`. -/
theorem IsHomogeneous.ddWord {f : Poly A} {d : ℕ} {a : List ℕ}
    (hf : IsHomogeneous f (d + a.length)) : IsHomogeneous (SchubertLift.ddWord a f) d :=
  MvPolynomial.IsHomogeneous.ddWord hf

/-- If `f` is homogeneous of degree `d + ℓ(w)` then `∂_w f` is homogeneous of degree `d`. -/
protected theorem _root_.MvPolynomial.IsHomogeneous.ddPerm {f : Poly A} {d : ℕ} {w : Perm}
    (hf : IsHomogeneous f (d + length w)) : IsHomogeneous (SchubertLift.ddPerm w f) d := by
  rw [← length_reducedWord] at hf
  exact hf.ddWord

/-- If `f` is homogeneous of degree `d + ℓ(w)` then `∂_w f` is homogeneous of degree `d`. -/
theorem IsHomogeneous.ddPerm {f : Poly A} {d : ℕ} {w : Perm}
    (hf : IsHomogeneous f (d + length w)) : IsHomogeneous (SchubertLift.ddPerm w f) d :=
  MvPolynomial.IsHomogeneous.ddPerm hf

/-- Each nonzero `ddWord a f` has total degree at most `deg f - |a|`. -/
theorem totalDegree_ddWord_add_length_le {f : Poly A} {a : List ℕ} (h : ddWord a f ≠ 0) :
    (ddWord a f).totalDegree + a.length ≤ f.totalDegree := by
  induction a with
  | nil => simp
  | cons i a ih =>
    rw [ddWord_apply_cons] at h ⊢
    have hne : ddWord a f ≠ 0 := fun h0 => h (by rw [h0, map_zero])
    have h1 := totalDegree_dd_add_one_le h
    have h2 := ih hne
    rw [List.length_cons]
    omega

theorem totalDegree_ddPerm_add_length_le {f : Poly A} {w : Perm} (h : ddPerm w f ≠ 0) :
    (ddPerm w f).totalDegree + length w ≤ f.totalDegree := by
  rw [← length_reducedWord]
  exact totalDegree_ddWord_add_length_le h

theorem ddWord_eq_zero_of_totalDegree_lt {f : Poly A} {a : List ℕ} (h : f.totalDegree < a.length) :
    ddWord a f = 0 := by
  by_contra hne
  have := totalDegree_ddWord_add_length_le hne
  omega

theorem ddPerm_eq_zero_of_totalDegree_lt {f : Poly A} {w : Perm} (h : f.totalDegree < length w) :
    ddPerm w f = 0 := by
  by_contra hne
  have := totalDegree_ddPerm_add_length_le hne
  omega

theorem length_le_totalDegree_of_ddPerm_ne_zero {f : Poly A} {w : Perm} (h : ddPerm w f ≠ 0) :
    length w ≤ f.totalDegree := by
  by_contra hlt
  exact h (ddPerm_eq_zero_of_totalDegree_lt (by omega))

theorem VarsLt.ddWord {f : Poly A} {N : ℕ} (hf : VarsLt f N) {a : List ℕ}
    (ha : ∀ i ∈ a, i + 2 ≤ N) : VarsLt (SchubertLift.ddWord a f) N := by
  induction a with
  | nil => exact hf
  | cons i a ih =>
    rw [ddWord_apply_cons]
    exact (ih fun j hj => ha j (List.mem_cons_of_mem i hj)).dd (ha i List.mem_cons_self)

theorem VarsLt.ddPerm {f : Poly A} {N : ℕ} (hf : VarsLt f N) {w : Perm} (hw : w ∈ Sn N) :
    VarsLt (SchubertLift.ddPerm w f) N :=
  hf.ddWord ((reducedWord_isReduced w).letter_add_two_le (by rwa [wordProd_reducedWord]))

/-- Variable growth along a word: if `g` involves only `x₀..x_{M-1}` and `ddWord a g ≠ 0`,
then `ddWord a g` involves only `x₀..x_{M+|a|-1}` and every letter `i` of `a` satisfies
`i + 2 ≤ M + |a|`. -/
theorem varsLt_ddWord_of_ne_zero {g : Poly A} {M : ℕ} (hg : VarsLt g M) {a : List ℕ}
    (h : ddWord a g ≠ 0) :
    VarsLt (ddWord a g) (M + a.length) ∧ ∀ i ∈ a, i + 2 ≤ M + a.length := by
  induction a with
  | nil =>
    refine ⟨?_, by simp⟩
    rw [ddWord_nil, LinearMap.id_apply, List.length_nil, Nat.add_zero]
    exact hg
  | cons i a ih =>
    rw [ddWord_apply_cons] at h ⊢
    have hne : ddWord a g ≠ 0 := fun h0 => h (by rw [h0, map_zero])
    obtain ⟨hv, hl⟩ := ih hne
    have hi : i < M + a.length := by
      by_contra hcon
      exact h (dd_eq_zero_of_varsLt hv (not_lt.mp hcon))
    rw [List.length_cons]
    refine ⟨(hv.mono (by omega)).dd (by omega), ?_⟩
    intro j hj
    rw [List.mem_cons] at hj
    rcases hj with rfl | hj
    · omega
    · have := hl j hj
      omega

/-- Variable growth is bounded by the degree: if `f` involves only `x₀..x_{N-1}` and
`∂_w f ≠ 0`, then `w ∈ S_{N + deg f}`.  (Note: `∂_w f = 0` for `w ∉ S_N` is FALSE in
general, e.g. `∂₁∂₀ x₀² = 1`; each nonzero `∂ᵢ` may introduce one new variable but
lowers the degree by one.) -/
theorem mem_Sn_of_ddPerm_ne_zero {f : Poly A} {N : ℕ} (hf : VarsLt f N) {w : Perm}
    (h : ddPerm w f ≠ 0) : w ∈ Sn (N + f.totalDegree) := by
  have hl := (varsLt_ddWord_of_ne_zero hf (a := reducedWord w) h).2
  have hmem : wordProd (reducedWord w) ∈ Sn (N + (reducedWord w).length) := wordProd_mem_Sn hl
  have hle := length_le_totalDegree_of_ddPerm_ne_zero h
  rw [wordProd_reducedWord, length_reducedWord] at hmem
  exact Sn_mono (by omega) hmem

theorem Sn_finite (n : ℕ) : (Sn n : Set Perm).Finite := by
  let F : ↥(Sn n : Set Perm) → (Fin n → Fin n) := fun w i => ⟨w.1 i, apply_lt_of_mem_Sn w.2 i.2⟩
  have hF : Function.Injective F := by
    intro w v hwv
    apply Subtype.ext
    apply Perm.ext
    intro i
    by_cases hi : i < n
    · have := congrArg (fun G => (G ⟨i, hi⟩ : Fin n).1) hwv
      exact this
    · rw [apply_of_mem_Sn w.2 (not_lt.mp hi), apply_of_mem_Sn v.2 (not_lt.mp hi)]
  exact Set.finite_coe_iff.mp (Finite.of_injective F hF)

theorem finite_ddPerm_ne_zero (f : Poly A) : {w : Perm | ddPerm w f ≠ 0}.Finite := by
  obtain ⟨N, hN⟩ := exists_varsLt f
  exact (Sn_finite (N + f.totalDegree)).subset fun w hw => mem_Sn_of_ddPerm_ne_zero hN hw

end SchubertLift
