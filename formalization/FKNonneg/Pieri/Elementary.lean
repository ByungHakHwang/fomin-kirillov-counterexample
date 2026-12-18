import FKNonneg.Pieri.Complete
import FKNonneg.Algebra.Relabel
import FKNonneg.Algebra.Cone

/-!
# Theorem 2.1

`pieri` is Theorem 2.1 ([Pos99, Theorem 3.1], classical case) for every `I ⊆ [n]`, with the sum
written over pairs of functions `a, b : Fin r → Fin n`, `a` injective with values in `I` and `b`
monotone with values in `Iᶜ`. The Lean proof reverses the order of the paper: it deduces Theorem 2.1
from Corollary 2.2 and the identity `e_r(θ_{Iᶜ}) = (-1)^r h_r(θ_I)` of `FKNonneg.Pieri.Complete`
by relabeling the indices. The file also proves `e_r(θ_1, …, θ_k) ∈ E_n⁺` (`eThetaSet_mem_Eplus`).
-/

open MvPolynomial

namespace FKNonneg

/-! ### Relabeling the indices -/

namespace FKAlg

/-- The block permutation of `J`: `i < |J|` goes to the `i`th element of `J` (in increasing order),
and `i ≥ |J|` to the `(i - |J|)`th element of `Jᶜ`. -/
noncomputable def blockFun {n : ℕ} (J : Finset (Fin n)) (i : Fin n) : Fin n :=
  if h : (i : ℕ) < J.card then J.orderEmbOfFin rfl ⟨i, h⟩
  else Jᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])
    ⟨i - J.card, by have := i.isLt; omega⟩

theorem blockFun_mem_iff {n : ℕ} (J : Finset (Fin n)) (i : Fin n) :
    blockFun J i ∈ J ↔ (i : ℕ) < J.card := by
  unfold blockFun
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]
    exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem _ _ _)

theorem blockFun_injective {n : ℕ} (J : Finset (Fin n)) : Function.Injective (blockFun J) := by
  intro i j hij
  have hi := blockFun_mem_iff J i
  have hj := blockFun_mem_iff J j
  rw [hij] at hi
  unfold blockFun at hij
  split_ifs at hij with h1 h2 h2
  · have := (J.orderEmbOfFin rfl).injective hij
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · exact absurd ((hi.symm.trans hj).mp h1) h2
  · exact absurd ((hi.symm.trans hj).mpr h2) h1
  · have := (Jᶜ.orderEmbOfFin _).injective hij
    have h3 := congrArg Fin.val this
    simp only at h3
    exact Fin.ext (by omega)

/-- `blockFun J` as a permutation. -/
noncomputable def blockPerm {n : ℕ} (J : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (blockFun J) (Finite.injective_iff_bijective.mp (blockFun_injective J))

theorem blockPerm_apply {n : ℕ} (J : Finset (Fin n)) (i : Fin n) :
    blockPerm J i = blockFun J i := rfl

theorem blockPerm_mem_iff {n : ℕ} (J : Finset (Fin n)) (i : Fin n) :
    blockPerm J i ∈ J ↔ (i : ℕ) < J.card :=
  blockFun_mem_iff J i

theorem blockPerm_symm_lt_iff {n : ℕ} (J : Finset (Fin n)) (x : Fin n) :
    (((blockPerm J).symm x : Fin n) : ℕ) < J.card ↔ x ∈ J := by
  rw [← blockPerm_mem_iff, Equiv.apply_symm_apply]

theorem blockPerm_castLE {n : ℕ} (J : Finset (Fin n)) (i : Fin J.card) :
    blockPerm J (Fin.castLE (card_finset_fin_le J) i) = J.orderEmbOfFin rfl i := by
  rw [blockPerm_apply, blockFun, dite_eq_left (by simp)]
  rfl

theorem blockPerm_le_iff {n : ℕ} (J : Finset (Fin n)) {i j : Fin n} (hi : (i : ℕ) < J.card)
    (hj : (j : ℕ) < J.card) : blockPerm J i ≤ blockPerm J j ↔ i ≤ j := by
  rw [blockPerm_apply, blockPerm_apply, blockFun, blockFun, dite_eq_left hi, dite_eq_left hj,
    OrderEmbedding.le_iff_le, Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]

/-- `h_r(θ_J)` is the image of `h_r(θ_1, …, θ_{|J|})` under the automorphism
`relabel σ : [ab] ↦ [σ(a) σ(b)]`, for the block permutation `σ` of `J`. -/
theorem evalTheta_hsymm_eq_relabel (R : Type*) [CommRing R] {n : ℕ} (J : Finset (Fin n))
    (r : ℕ) :
    evalTheta R n (fun i : ↥J => ((i : Fin n) : ℕ)) (hsymm (↥J) R r) =
      relabel R (blockPerm J) (hTheta R n J.card r) := by
  have hJ := card_finset_fin_le J
  have key := algHom_evalTheta R (relabel R (blockPerm J) : FKAlg R n →ₐ[R] FKAlg R n)
    (fun i : Fin J.card => (i : ℕ))
    (fun i => ((blockPerm J (Fin.castLE hJ i) : Fin n) : ℕ)) (fun _ => 1) ?_
    (hsymm (Fin J.card) R r)
  · rw [AlgEquiv.coe_toAlgHom] at key
    rw [hTheta, key, ← rename_hsymm (Fin J.card) R r (J.orderIsoOfFin rfl).toEquiv, evalTheta_rename]
    simp only [one_smul, aeval_X_left_apply]
    congr 2
    funext i
    simp [blockPerm_castLE]
  · intro i
    have hi : (i : ℕ) < n := lt_of_lt_of_le i.isLt hJ
    rw [AlgEquiv.coe_toAlgHom, thetaN_of_lt R hi, relabel_theta, one_smul,
      thetaN_of_lt R (blockPerm J (Fin.castLE hJ i)).isLt]
    rfl

theorem isHWord_ofFn_iff {n k r : ℕ} (g : Fin r → Gen n) :
    IsHWord k (List.ofFn g) ↔
      (∀ t, ((g t).1.1 : ℕ) < k ∧ k ≤ ((g t).1.2 : ℕ)) ∧ Monotone (fun t => (g t).1.1) ∧
        Function.Injective (fun t => (g t).1.2) := by
  simp [IsHWord, List.pairwise_ofFn, List.nodup_ofFn,
    monotone_iff_forall_lt, Function.comp_def]

open scoped Classical in
/-- Reindexing for `pieri`: relabel the words of `𝓗_{k,n}(r)` by a permutation `σ` that maps
`[0, k)` increasingly onto `Iᶜ` and `[k, n)` onto `I`, and reverse each letter, using
`(-1)^r [a₁b₁] ⋯ [a_rb_r] = [b₁a₁] ⋯ [b_ra_r]`. -/
theorem sum_HSet_relabel_eq (R : Type*) [CommRing R] {n : ℕ} (I : Finset (Fin n)) (k r : ℕ)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ i ∉ I ↔ (i : ℕ) < k)
    (hle : ∀ i j : Fin n, (i : ℕ) < k → (j : ℕ) < k → (σ i ≤ σ j ↔ i ≤ j)) :
    ∑ w ∈ HSet n k r, (-1) ^ r * (w.map fun a => br R (σ a.1.1) (σ a.1.2)).prod =
      ∑ a : Fin r → Fin n, ∑ b : Fin r → Fin n,
        if Function.Injective a ∧ (∀ t, a t ∈ I) ∧ Monotone b ∧ (∀ t, b t ∉ I) then
          (List.ofFn fun t => br R (a t) (b t)).prod
        else 0 := by
  have hsymm_lt : ∀ x : Fin n, x ∉ I ↔ ((σ.symm x : Fin n) : ℕ) < k := fun x => by
    rw [← hσ, Equiv.apply_symm_apply]
  have hlt : ∀ x y : Fin n, x ∈ I → y ∉ I → σ.symm y < σ.symm x := fun x y hx hy => by
    have h1 := (hsymm_lt y).mp hy
    have h2 : ¬ ((σ.symm x : Fin n) : ℕ) < k := fun h => (hsymm_lt x).mpr h hx
    rw [Fin.lt_def]
    omega
  calc ∑ w ∈ HSet n k r, (-1) ^ r * (w.map fun a => br R (σ a.1.1) (σ a.1.2)).prod
      = ∑ w ∈ HSet n k r, (w.map fun a => br R (σ a.1.2) (σ a.1.1)).prod := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have hneg := List.prod_map_neg (w.map fun a => br R (σ a.1.1) (σ a.1.2))
        rw [List.length_map] at hneg
        rw [← ((mem_HSet w).mp hw).1, ← hneg, List.map_map]
        congr 1
        refine List.map_congr_left fun a _ => ?_
        exact (br_antisymm R (σ a.1.1) (σ a.1.2)).symm
    _ = ∑ g ∈ Finset.univ.filter (fun g : Fin r → Gen n => IsHWord k (List.ofFn g)),
          (List.ofFn fun t => br R (σ (g t).1.2) (σ (g t).1.1)).prod := by
        rw [HSet, Finset.filter_image,
          Finset.sum_image (fun _ _ _ _ h => List.ofFn_injective h)]
        simp only [List.map_ofFn, Function.comp_def]
    _ = ∑ ab ∈ Finset.univ.filter (fun ab : (Fin r → Fin n) × (Fin r → Fin n) =>
          Function.Injective ab.1 ∧ (∀ t, ab.1 t ∈ I) ∧ Monotone ab.2 ∧ (∀ t, ab.2 t ∉ I)),
          (List.ofFn fun t => br R (ab.1 t) (ab.2 t)).prod := by
        refine Finset.sum_bij' (fun g _ => ((fun t => σ (g t).1.2), (fun t => σ (g t).1.1)))
          (fun ab hab t => ⟨(σ.symm (ab.2 t), σ.symm (ab.1 t)),
            hlt _ _ ((Finset.mem_filter.mp hab).2.2.1 t) ((Finset.mem_filter.mp hab).2.2.2.2 t)⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro g hg
          rw [Finset.mem_filter, isHWord_ofFn_iff] at hg
          obtain ⟨-, hbd, hmono, hinj⟩ := hg
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
          · exact σ.injective.comp hinj
          · intro t
            by_contra h
            have h1 := (hσ _).mp h
            have h2 := (hbd t).2
            omega
          · intro t t' htt'
            exact (hle _ _ (hbd t).1 (hbd t').1).mpr (hmono htt')
          · intro t
            exact (hσ _).mpr (hbd t).1
        · intro ab hab
          obtain ⟨hinj, hI, hmono, hJ⟩ := (Finset.mem_filter.mp hab).2
          rw [Finset.mem_filter, isHWord_ofFn_iff]
          refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · intro t
            refine ⟨(hsymm_lt _).mp (hJ t), ?_⟩
            show k ≤ ((σ.symm (ab.1 t) : Fin n) : ℕ)
            by_contra h
            exact (hsymm_lt _).mpr (by omega) (hI t)
          · intro t t' htt'
            show σ.symm (ab.2 t) ≤ σ.symm (ab.2 t')
            rw [← hle _ _ ((hsymm_lt _).mp (hJ t)) ((hsymm_lt _).mp (hJ t')),
              Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact hmono htt'
          · exact σ.symm.injective.comp hinj
        · intro g hg
          funext t
          apply Subtype.ext
          simp
        · intro ab hab
          simp
        · intro g hg
          rfl
    _ = _ := by
        rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]

end FKAlg

/-! ### Theorem 2.1, and `e_r(θ_1, …, θ_k) ∈ E_n⁺` -/

open FKAlg in
open scoped Classical in
/-- Theorem 2.1 ([Pos99, Theorem 3.1], classical case): `e_r(θ_I)` is the sum of
`[a₁b₁] ⋯ [a_rb_r]` over the injective `a` with values in `I` and the monotone `b` with values in
`Iᶜ`. -/
theorem pieri (K : Type*) [Field K] [CharZero K] (n : ℕ) (I : Finset (Fin n)) (r : ℕ) :
    eThetaSet K n I r =
      ∑ a : Fin r → Fin n, ∑ b : Fin r → Fin n,
        if Function.Injective a ∧ (∀ t, a t ∈ I) ∧ Monotone b ∧ (∀ t, b t ∉ I) then
          (List.ofFn fun t => br K (a t) (b t)).prod
        else 0 := by
  have h1 := eThetaSet_compl K n Iᶜ r
  rw [compl_compl] at h1
  rw [h1, evalTheta_hsymm_eq_relabel, hTheta_eq_sum_HSet_of_le K n _ r (card_finset_fin_le _),
    map_sum, Finset.mul_sum]
  simp only [relabel_mono]
  exact sum_HSet_relabel_eq K I Iᶜ.card r (blockPerm Iᶜ)
    (fun i => by rw [← Finset.mem_compl]; exact blockPerm_mem_iff _ i)
    (fun i j hi hj => blockPerm_le_iff _ hi hj)

open FKAlg in
/-- `e_r(θ_1, …, θ_k) ∈ E_n⁺`, by Theorem 2.1 (used in Remark 5.8). -/
theorem eThetaSet_mem_Eplus (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n k r : ℕ) (hkn : k ≤ n) :
    eThetaSet K n (Finset.univ.filter fun i : Fin n => (i : ℕ) < k) r ∈ Eplus K n := by
  -- By `pieri` with `I = [0, k)`, every term `[a₁b₁]⋯[a_rb_r]` has `a_t < k ≤ b_t`,
  -- so it is a monomial. The hypothesis `k ≤ n` is not needed (`k > n` gives `I = univ`).
  refine (fun _ : k ≤ n => ?_) hkn
  rw [pieri K n _ r]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
  split_ifs with h
  · obtain ⟨-, ha, -, hb⟩ := h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha hb
    have hab : ∀ t, a t < b t := fun t => by
      rw [Fin.lt_def]
      exact lt_of_lt_of_le (ha t) (hb t)
    have : (List.ofFn fun t => br K (a t) (b t)).prod =
        mono K (List.ofFn fun t => (⟨(a t, b t), hab t⟩ : Gen n)) := by
      rw [mono, List.map_ofFn]
      refine congrArg List.prod (congrArg List.ofFn (funext fun t => ?_))
      simp [gen_eq_br]
    rw [this]
    exact mono_mem_Eplus K _
  · exact zero_mem _

end FKNonneg
