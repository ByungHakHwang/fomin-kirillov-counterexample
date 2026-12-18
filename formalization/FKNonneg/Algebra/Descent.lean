import FKNonneg.Algebra.Presentation

/-!
# Linear maps out of `E_n` defined on words

A function `φ` on words that respects the defining relations of §2.1 in every context (`WordRel`)
gives a linear map `wordLinear φ` on `E_n` with `mono w ↦ φ w`. This defines the degree
projections `degProj` and the deletion maps `deltaMap` (the maps `δ_{n,q}` of §5.2).
-/

namespace FKNonneg

/-! ### Linear maps out of `E_n` defined on words -/

namespace FKAlg
variable (R : Type*) [CommRing R] {n : ℕ}

/-- A word function that respects the defining relations of §2.1 (squares, commutators, the
triangle relations (2.1)) in every context `P ++ _ ++ Q`. -/
def WordRel {M : Type*} [AddCommGroup M] [Module R M] (φ : List (Gen n) → M) : Prop :=
  (∀ (P Q : List (Gen n)) (a : Gen n), φ (P ++ a :: a :: Q) = 0) ∧
  (∀ (P Q : List (Gen n)) (a b : Gen n),
    (a.1.1 ≠ b.1.1 ∧ a.1.1 ≠ b.1.2 ∧ a.1.2 ≠ b.1.1 ∧ a.1.2 ≠ b.1.2) →
      φ (P ++ a :: b :: Q) = φ (P ++ b :: a :: Q)) ∧
  (∀ (P Q : List (Gen n)) (i j k : Fin n) (hij : i < j) (hjk : j < k),
    φ (P ++ ⟨(i, j), hij⟩ :: ⟨(j, k), hjk⟩ :: Q) =
      φ (P ++ ⟨(j, k), hjk⟩ :: ⟨(i, k), hij.trans hjk⟩ :: Q) +
        φ (P ++ ⟨(i, k), hij.trans hjk⟩ :: ⟨(i, j), hij⟩ :: Q)) ∧
  (∀ (P Q : List (Gen n)) (i j k : Fin n) (hij : i < j) (hjk : j < k),
    φ (P ++ ⟨(j, k), hjk⟩ :: ⟨(i, j), hij⟩ :: Q) =
      φ (P ++ ⟨(i, k), hij.trans hjk⟩ :: ⟨(j, k), hjk⟩ :: Q) +
        φ (P ++ ⟨(i, j), hij⟩ :: ⟨(i, k), hij.trans hjk⟩ :: Q))

/-! #### Construction

`wordRelSubmodule` is the submodule of word functions `F : List (Gen n) → M` with `WordRel R F`.
It is stable under the right shifts `wordShift S : F ↦ (w ↦ F (w ++ S))`, and the shifts by one
letter satisfy the defining relations of §2.1 on it, because `WordRel` holds in every context.
This gives an algebra map `wordRep : E_n → End (wordRelSubmodule)` with `mono w ↦ wordShift w`,
and `wordLinear φ x` is the value at the empty word of `wordRep x` applied to `φ`. -/

section DescentAux
variable {R} {M : Type*} [AddCommGroup M] [Module R M]

/-- `WordRel` is preserved by appending a fixed suffix to the argument. -/
theorem WordRel.append_right {F : List (Gen n) → M} (hF : WordRel R F) (S : List (Gen n)) :
    WordRel R (fun w => F (w ++ S)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hF
  refine ⟨fun P Q a => ?_, fun P Q a b hab => ?_, fun P Q i j k hij hjk => ?_,
    fun P Q i j k hij hjk => ?_⟩
  · simpa [List.append_assoc] using h1 P (Q ++ S) a
  · simpa [List.append_assoc] using h2 P (Q ++ S) a b hab
  · simpa [List.append_assoc] using h3 P (Q ++ S) i j k hij hjk
  · simpa [List.append_assoc] using h4 P (Q ++ S) i j k hij hjk

variable (R M n) in
/-- The submodule of word functions respecting the relations in every context. -/
def wordRelSubmodule : Submodule R (List (Gen n) → M) where
  carrier := {F | WordRel R F}
  zero_mem' := by
    refine ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => ?_,
      fun _ _ _ _ _ _ _ => ?_⟩ <;> simp
  add_mem' := by
    rintro F G ⟨f1, f2, f3, f4⟩ ⟨g1, g2, g3, g4⟩
    refine ⟨fun P Q a => ?_, fun P Q a b hab => ?_, fun P Q i j k hij hjk => ?_,
      fun P Q i j k hij hjk => ?_⟩
    · simp [f1, g1]
    · simp [f2 P Q a b hab, g2 P Q a b hab]
    · simp only [Pi.add_apply, f3 P Q i j k hij hjk, g3 P Q i j k hij hjk]; abel
    · simp only [Pi.add_apply, f4 P Q i j k hij hjk, g4 P Q i j k hij hjk]; abel
  smul_mem' := by
    rintro c F ⟨f1, f2, f3, f4⟩
    refine ⟨fun P Q a => ?_, fun P Q a b hab => ?_, fun P Q i j k hij hjk => ?_,
      fun P Q i j k hij hjk => ?_⟩
    · simp [f1]
    · simp [f2 P Q a b hab]
    · simp [f3 P Q i j k hij hjk, smul_add]
    · simp [f4 P Q i j k hij hjk, smul_add]

/-- Right shift by a suffix, as an endomorphism of `wordRelSubmodule`. -/
def wordShift (S : List (Gen n)) : Module.End R (wordRelSubmodule R n M) where
  toFun F := ⟨fun w => F.1 (w ++ S), WordRel.append_right (R := R) F.2 S⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem wordShift_apply (S : List (Gen n)) (F : wordRelSubmodule R n M)
    (w : List (Gen n)) : (wordShift S F).1 w = F.1 (w ++ S) := rfl

/-- The one-letter shifts satisfy the defining relations of §2.1 (`FKRel`) on
`wordRelSubmodule`. -/
theorem wordShift_freeLift (x y : FreeAlgebra R (Gen n)) (h : FKRel R n x y) :
    FreeAlgebra.lift R (fun a => (wordShift [a] : Module.End R (wordRelSubmodule R n M))) x =
      FreeAlgebra.lift R (fun a => (wordShift [a] : Module.End R (wordRelSubmodule R n M))) y := by
  cases h with
  | sq a =>
    ext F w
    obtain ⟨h1, -, -, -⟩ := F.2
    simpa [List.append_assoc] using h1 w [] a
  | comm a b hab =>
    ext F w
    obtain ⟨-, h2, -, -⟩ := F.2
    simpa [List.append_assoc] using h2 w [] a b hab
  | tri₁ i j k hij hjk =>
    ext F w
    obtain ⟨-, -, h3, -⟩ := F.2
    simpa [List.append_assoc] using h3 w [] i j k hij hjk
  | tri₂ i j k hij hjk =>
    ext F w
    obtain ⟨-, -, -, h4⟩ := F.2
    simpa [List.append_assoc] using h4 w [] i j k hij hjk

/-- The right-shift representation of `E_n` on `wordRelSubmodule`. -/
noncomputable def wordRep : FKAlg R n →ₐ[R] Module.End R (wordRelSubmodule R n M) :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (fun a => wordShift [a]),
    fun _ _ h => wordShift_freeLift _ _ h⟩

theorem wordRep_gen (a : Gen n) : wordRep (M := M) (gen R a) = wordShift [a] := by
  unfold wordRep gen
  exact (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem wordRep_mono (w : List (Gen n)) : wordRep (M := M) (mono R w) = wordShift w := by
  induction w with
  | nil => ext F u; simp [mono, map_one]
  | cons a w ih =>
    have : mono R (a :: w) = gen R a * mono R w := by simp [mono]
    rw [this, map_mul, ih, wordRep_gen]
    ext F u
    simp [List.append_assoc]

end DescentAux

/-- The linear map `E_n → M` with `mono w ↦ φ w`. It is determined by `wordLinear_mono`, since the
monomials span `E_n` (`linearMap_ext_mono`). -/
noncomputable def wordLinear {M : Type*} [AddCommGroup M] [Module R M] (φ : List (Gen n) → M)
    (hφ : WordRel R φ) : FKAlg R n →ₗ[R] M where
  toFun x := (wordRep (M := M) x ⟨φ, hφ⟩).1 []
  map_add' x y := by simp
  map_smul' c x := by simp

theorem wordLinear_mono {M : Type*} [AddCommGroup M] [Module R M] (φ : List (Gen n) → M)
    (hφ : WordRel R φ) (w : List (Gen n)) : wordLinear R φ hφ (mono R w) = φ w := by
  simp [wordLinear, wordRep_mono]

end FKAlg

end FKNonneg
