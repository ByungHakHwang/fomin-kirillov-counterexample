import FKNonneg.Family.Evaluation
import FKNonneg.Algebra.Relabel
import FKNonneg.Algebra.Grading
import FKNonneg.Degree8.Inequality
import FKNonneg.Symm.Schur
import FKNonneg.Pieri.Elementary
import FKNonneg.Schubert.Theta
import FKNonneg.Main.Theorem

/-!
# Proofs of Theorem 1.3 and Corollary 1.4

Theorem 1.3 (`thm_family`): for `a ≥ b ≥ 4`, `k ≥ 3` and `n ≥ a + b + k - 3`,
`s_{(a,b)}(θ_1, …, θ_k) ∉ E_n⁺`. Also Corollary 1.4 (`cor_sharp`), Remark 5.8 (`rmk_small_mem`,
`rmk_small_two`, `rmk_small_one`), and the consequence stated after Theorem 1.3 that Conjecture 1.1
fails for every `n ≥ 8` (`wMain_counterexample`).
-/

open MvPolynomial

namespace FKNonneg

namespace FamilyAux

open FKAlg

/-! #### Transport of evaluations along algebra maps -/

/-- If `f(θ_{v s}) = g_s(θ)` for all `s`, then `f(p(θ)) = p(g)(θ)`. -/
theorem algHom_evalTheta_aeval (R : Type*) [CommRing R] {n m : ℕ} {σ τ : Type*}
    (f : FKAlg R n →ₐ[R] FKAlg R m) (v : σ → ℕ) (u : τ → ℕ) (g : σ → MvPolynomial τ R)
    (hf : ∀ s, f (thetaN R n (v s)) = evalTheta R m u (g s)) (p : MvPolynomial σ R) :
    f (evalTheta R n v p) = evalTheta R m u (aeval g p) := by
  have h : f.comp (evalTheta R n v) = (evalTheta R m u).comp (aeval g) := by
    apply MvPolynomial.algHom_ext
    intro s
    simp only [AlgHom.comp_apply, evalTheta_X, aeval_X, hf]
  exact DFunLike.congr_fun h p

/-- The cast `E_m ≅ E_{m'}` maps `θ_i` to `θ_i`. -/
theorem castAlgEquiv_thetaN (R : Type*) [CommRing R] {m m' : ℕ} (h : m = m') (i : ℕ) :
    castAlgEquiv R h (thetaN R m i) = thetaN R m' i := by
  have := castAlgEquiv_evalTheta R h (fun _ : Unit => i) (X ())
  simpa only [evalTheta_X] using this

/-! #### The set `S = {1, 2, 3} ∪ {k+1, …, k+N-3}` of the proof of Theorem 1.3 -/

/-- `[N] → [n]`: `j ↦ j` for `j < 3` and `j ↦ j + k - 3` otherwise (0-based). -/
def embFun (k n N : ℕ) (hk : 3 ≤ k) (hN : k + N ≤ n + 3) (j : Fin N) : Fin n :=
  ⟨if (j : ℕ) < 3 then (j : ℕ) else (j : ℕ) + (k - 3), by have := j.isLt; split_ifs <;> omega⟩

theorem embFun_val (k n N : ℕ) (hk : 3 ≤ k) (hN : k + N ≤ n + 3) (j : Fin N) :
    (embFun k n N hk hN j : ℕ) = if (j : ℕ) < 3 then (j : ℕ) else (j : ℕ) + (k - 3) := rfl

theorem embFun_strictMono (k n N : ℕ) (hk : 3 ≤ k) (hN : k + N ≤ n + 3) :
    StrictMono (embFun k n N hk hN) := by
  intro i j hij
  rw [Fin.lt_def] at hij ⊢
  rw [embFun_val, embFun_val]
  split_ifs <;> omega

/-- The set `S` (0-based: `{0,1,2} ∪ {k, …, k+N-4}`). -/
def embS (k n N : ℕ) (hk : 3 ≤ k) (hN : k + N ≤ n + 3) : Finset (Fin n) :=
  Finset.univ.map ⟨embFun k n N hk hN, (embFun_strictMono k n N hk hN).injective⟩

theorem card_embS (k n N : ℕ) (hk : 3 ≤ k) (hN : k + N ≤ n + 3) :
    (embS k n N hk hN).card = N := by
  simp [embS]

theorem mem_embS_of_lt (k n N : ℕ) (hk : 3 ≤ k) (hN : k + N ≤ n + 3) (h3 : 3 ≤ N) (i : Fin n)
    (hi : (i : ℕ) < 3) : i ∈ embS k n N hk hN := by
  refine Finset.mem_map.2 ⟨⟨i, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
  simp [embFun_val, hi]

theorem not_mem_embS (k n N : ℕ) (hk : 3 ≤ k) (hN : k + N ≤ n + 3) (i : Fin n)
    (hi3 : 3 ≤ (i : ℕ)) (hik : (i : ℕ) < k) : i ∉ embS k n N hk hN := by
  intro hmem
  obtain ⟨j, -, hj⟩ := Finset.mem_map.1 hmem
  have := congrArg Fin.val hj
  simp only [Function.Embedding.coeFn_mk, embFun_val] at this
  split_ifs at this <;> omega

theorem posIn_embS (k n N : ℕ) (hk : 3 ≤ k) (hN : k + N ≤ n + 3) (i : Fin n)
    (hi : (i : ℕ) < 3) (hmem : i ∈ embS k n N hk hN) :
    ((posIn (embS k n N hk hN) i hmem : Fin _) : ℕ) = i := by
  set S := embS k n N hk hN
  have hS : S.card = N := card_embS k n N hk hN
  have hiS : (i : ℕ) < S.card := by
    rw [hS]
    obtain ⟨j, -, hj⟩ := Finset.mem_map.1 hmem
    have hj' := congrArg Fin.val hj
    simp only [Function.Embedding.coeFn_mk, embFun_val] at hj'
    have hjN := j.isLt
    split_ifs at hj' <;> omega
  have hf : (fun j : Fin S.card => embFun k n N hk hN (Fin.cast hS j)) = S.orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique rfl
      (fun j => Finset.mem_map.2 ⟨Fin.cast hS j, Finset.mem_univ _, rfl⟩)
      (fun x y hxy => embFun_strictMono k n N hk hN (by exact hxy))
  have key : S.orderIsoOfFin rfl ⟨i, hiS⟩ = ⟨i, hmem⟩ := by
    apply Subtype.ext
    rw [Finset.coe_orderIsoOfFin_apply, ← hf]
    apply Fin.ext
    simp [embFun_val, hi]
  unfold posIn
  rw [← key, OrderIso.symm_apply_apply]

/-- `res_S : E_n → E_N`, composed with the identification of `E_{|S|}` with `E_N`. -/
noncomputable def resS (R : Type*) [CommRing R] (k n N : ℕ) (hk : 3 ≤ k) (hN : k + N ≤ n + 3) :
    FKAlg R n →ₐ[R] FKAlg R N :=
  (castAlgEquiv R (card_embS k n N hk hN)).toAlgHom.comp (res R (embS k n N hk hN))

theorem resS_apply (R : Type*) [CommRing R] (k n N : ℕ) (hk : 3 ≤ k) (hN : k + N ≤ n + 3)
    (x : FKAlg R n) :
    resS R k n N hk hN x = castAlgEquiv R (card_embS k n N hk hN) (res R (embS k n N hk hN) x) :=
  rfl

theorem resS_mem_Eplus (k n N : ℕ) (hk : 3 ≤ k) (hN : k + N ≤ n + 3) (x : FKAlg ℚ n)
    (hx : x ∈ Eplus ℚ n) : resS ℚ k n N hk hN x ∈ Eplus ℚ N := by
  rw [resS_apply, castAlgEquiv_mem_Eplus]
  exact res_Eplus ℚ _ x hx

theorem resS_thetaN (R : Type*) [CommRing R] (k n N : ℕ) (hk : 3 ≤ k) (hN : k + N ≤ n + 3)
    (h3 : 3 ≤ N) (s : Fin k) :
    resS R k n N hk hN (thetaN R n s) =
      evalTheta R N (fun i : Fin 3 => (i : ℕ))
        (if h : (s : ℕ) < 3 then (X (⟨s, h⟩ : Fin 3) : MvPolynomial (Fin 3) R) else 0) := by
  have hsn : (s : ℕ) < n := by have := s.isLt; omega
  rw [resS_apply, thetaN_of_lt R hsn, res_theta]
  split_ifs with hmem hs hs
  · rw [evalTheta_X]
    have hpos := posIn_embS k n N hk hN ⟨s, hsn⟩ hs hmem
    have hlt : (s : ℕ) < (embS k n N hk hN).card := by rw [card_embS]; omega
    rw [show posIn (embS k n N hk hN) ⟨s, hsn⟩ hmem = ⟨s, hlt⟩ from Fin.ext hpos,
      ← thetaN_of_lt R hlt, castAlgEquiv_thetaN]
  · exact absurd hmem (not_mem_embS k n N hk hN ⟨s, hsn⟩ (by simpa using hs) s.isLt)
  · exact absurd (mem_embS_of_lt k n N hk hN h3 ⟨s, hsn⟩ hs) hmem
  · rw [map_zero, map_zero]

/-- `res_S(h_r(θ_1, …, θ_k)) = h_r(θ_1, θ_2, θ_3)` (proof of Theorem 1.3). -/
theorem resS_hTheta (R : Type*) [CommRing R] (k n N : ℕ) (hk : 3 ≤ k) (hN : k + N ≤ n + 3)
    (h3 : 3 ≤ N) (r : ℕ) : resS R k n N hk hN (hTheta R n k r) = hTheta R N 3 r := by
  unfold hTheta
  rw [algHom_evalTheta_aeval R _ _ _ _ (resS_thetaN R k n N hk hN h3),
    aeval_hsymm_zero_tail R hk r]

/-! #### Coefficients of products `h_{m₁}(x_{J₁}) h_{m₂}(x_{J₂})` -/

/-- `[x^ν] h_m(x_J)` for `m ∈ ℤ`. -/
theorem coeff_hOnZ (J : Finset (Fin 8)) (m : ℤ) (ν : Fin 8 →₀ ℕ) :
    (hOnZ J m).coeff ν = if (∀ j, ν j ≠ 0 → j ∈ J) ∧ (ν.degree : ℤ) = m then 1 else 0 := by
  unfold hOnZ
  by_cases hm : 0 ≤ m
  · rw [ite_eq_left hm, coeff_hOn]
    by_cases h : (∀ j, ν j ≠ 0 → j ∈ J) ∧ (ν.degree : ℤ) = m
    · rw [ite_eq_left h, ite_eq_left ⟨h.1, by omega⟩]
    · rw [ite_eq_right h, ite_eq_right]
      rintro ⟨h1, h2⟩
      exact h ⟨h1, by omega⟩
  · rw [ite_eq_right hm, ite_eq_right (by omega)]
    rfl

/-- The coefficient vanishes if no splitting `μ = x + y` meets both conditions. -/
theorem coeff_hOnZ_mul_eq_zero (J₁ J₂ : Finset (Fin 8)) (m₁ m₂ : ℤ) (μ : Fin 8 →₀ ℕ)
    (h : ∀ x y : Fin 8 →₀ ℕ, x + y = μ → (∀ j, x j ≠ 0 → j ∈ J₁) → (x.degree : ℤ) = m₁ →
      (∀ j, y j ≠ 0 → j ∈ J₂) → (y.degree : ℤ) = m₂ → False) :
    (hOnZ J₁ m₁ * hOnZ J₂ m₂).coeff μ = 0 := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [coeff_hOnZ, coeff_hOnZ]
  by_cases h1 : (∀ j, p.1 j ≠ 0 → j ∈ J₁) ∧ (p.1.degree : ℤ) = m₁
  · by_cases h2 : (∀ j, p.2 j ≠ 0 → j ∈ J₂) ∧ (p.2.degree : ℤ) = m₂
    · exact (h _ _ hp h1.1 h1.2 h2.1 h2.2).elim
    · rw [ite_eq_right h2, mul_zero]
  · rw [ite_eq_right h1, zero_mul]

/-- The coefficient is `1` if exactly one splitting `μ = x₀ + y₀` meets both conditions. -/
theorem coeff_hOnZ_mul_eq_one (J₁ J₂ : Finset (Fin 8)) (m₁ m₂ : ℤ) (μ x₀ y₀ : Fin 8 →₀ ℕ)
    (h₀ : x₀ + y₀ = μ) (hx₀ : (∀ j, x₀ j ≠ 0 → j ∈ J₁) ∧ (x₀.degree : ℤ) = m₁)
    (hy₀ : (∀ j, y₀ j ≠ 0 → j ∈ J₂) ∧ (y₀.degree : ℤ) = m₂)
    (h : ∀ x y : Fin 8 →₀ ℕ, x + y = μ → (∀ j, x j ≠ 0 → j ∈ J₁) → (x.degree : ℤ) = m₁ →
      (∀ j, y j ≠ 0 → j ∈ J₂) → (y.degree : ℤ) = m₂ → x = x₀) :
    (hOnZ J₁ m₁ * hOnZ J₂ m₂).coeff μ = 1 := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (x₀, y₀)]
  · rw [coeff_hOnZ, coeff_hOnZ, ite_eq_left hx₀, ite_eq_left hy₀, mul_one]
  · rintro ⟨x, y⟩ hp hne
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_hOnZ, coeff_hOnZ]
    by_cases h1 : (∀ j, x j ≠ 0 → j ∈ J₁) ∧ (x.degree : ℤ) = m₁
    · by_cases h2 : (∀ j, y j ≠ 0 → j ∈ J₂) ∧ (y.degree : ℤ) = m₂
      · exfalso
        have hx := h x y hp h1.1 h1.2 h2.1 h2.2
        subst hx
        have hy : y = y₀ := add_left_cancel (hp.trans h₀.symm)
        exact hne (by rw [hy])
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]
  · intro hn
    exact absurd (Finset.mem_antidiagonal.2 h₀) hn

theorem degree_fin8 (x : Fin 8 →₀ ℕ) :
    x.degree = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_eight]

theorem five_not_mem_Uset : (5 : Fin 8) ∉ Uset := by decide

theorem zero_mem_Uset : (0 : Fin 8) ∈ Uset := by decide

/-! #### The numbers `q_ℓ` of the proof of Theorem 1.3 -/

/-- `q_ℓ = 1` for `9 ≤ ℓ ≤ b + 4` and `q_ℓ = 6` for `b + 5 ≤ ℓ ≤ N`. In Lean,
`chiFam b d t = q_{9+t} - 1`, so the values are `0` and `5`. -/
def chiFam (b d : ℕ) : Fin d → Fin 8 := fun q => if (q : ℕ) < b - 4 then 0 else 5

/-- `x^μ = x_1^{b-4} x_6^{a-4}` (0-based coordinates `0` and `5`). -/
theorem muVec_chiFam (a b d : ℕ) (hd : a + b = 8 + d) (hb : 4 ≤ b) (hba : b ≤ a) (j : Fin 8) :
    muVec (chiFam b d) j = if j = 0 then b - 4 else if j = 5 then a - 4 else 0 := by
  have hval : muVec (chiFam b d) j = (Finset.univ.filter fun q => chiFam b d q = j).card := rfl
  rw [hval]
  have hlt : (Finset.univ.filter fun q : Fin d => (q : ℕ) < b - 4).card = b - 4 := by
    rw [Fin.card_filter_val_lt]; omega
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
    (fun q : Fin d => (q : ℕ) < b - 4)
  rw [Finset.card_univ, Fintype.card_fin, hlt] at hsum
  split_ifs with h0 h5
  · subst h0
    have : (Finset.univ.filter fun q => chiFam b d q = 0) =
        Finset.univ.filter fun q : Fin d => (q : ℕ) < b - 4 :=
      Finset.filter_congr fun q _ => by unfold chiFam; split_ifs with hq <;> simp [hq]
    rw [this, hlt]
  · subst h5
    have : (Finset.univ.filter fun q => chiFam b d q = 5) =
        Finset.univ.filter fun q : Fin d => ¬ (q : ℕ) < b - 4 :=
      Finset.filter_congr fun q _ => by unfold chiFam; split_ifs with hq <;> simp [hq]
    rw [this]
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q _
    unfold chiFam
    split_ifs
    · exact fun h => h0 h.symm
    · exact fun h => h5 h.symm

/-- Each coordinate of a splitting `x + y = μ`. -/
theorem split_coord (a b d : ℕ) (hd : a + b = 8 + d) (hb : 4 ≤ b) (hba : b ≤ a)
    (x y : Fin 8 →₀ ℕ) (hxy : x + y = muVec (chiFam b d)) :
    x 0 + y 0 = b - 4 ∧ x 1 + y 1 = 0 ∧ x 2 + y 2 = 0 ∧ x 3 + y 3 = 0 ∧ x 4 + y 4 = 0 ∧
      x 5 + y 5 = a - 4 ∧ x 6 + y 6 = 0 ∧ x 7 + y 7 = 0 := by
  have h := fun j => (DFunLike.congr_fun hxy j).trans (muVec_chiFam a b d hd hb hba j)
  simp only [Finsupp.add_apply] at h
  exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2, by simpa using h 3,
    by simpa using h 4, by simpa using h 5, by simpa using h 6, by simpa using h 7⟩

theorem apply_five_of_supp (x : Fin 8 →₀ ℕ) (h : ∀ j, x j ≠ 0 → j ∈ Uset) : x 5 = 0 := by
  by_contra hne
  exact five_not_mem_Uset (h 5 hne)

/-- The coefficient of `x^μ` in the formula of Lemma 5.7 for `(r, r') = (a, b)` is `0`. -/
theorem coeff_ab (a b d : ℕ) (hd : a + b = 8 + d) (hb : 4 ≤ b) (hba : b ≤ a) :
    (hOnZ Uset ((a : ℤ) - 3) * hOnZ Finset.univ ((b : ℤ) - 5) +
      hOnZ Finset.univ ((a : ℤ) - 5) * hOnZ Uset ((b : ℤ) - 3)).coeff (muVec (chiFam b d)) =
      0 := by
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
  rw [coeff_hOnZ_mul_eq_zero, coeff_hOnZ_mul_eq_zero]
  · intro x y hxy _ hx2 hy1 _
    have hc := split_coord a b d hd hb hba x y hxy
    have h5 := apply_five_of_supp y hy1
    rw [degree_fin8] at hx2
    omega
  · intro x y hxy hx1 _ _ hy2
    have hc := split_coord a b d hd hb hba x y hxy
    have h5 := apply_five_of_supp x hx1
    rw [degree_fin8] at hy2
    omega

/-- The coefficient of `x^μ` in the formula of Lemma 5.7 for `(r, r') = (a + 1, b - 1)` is `1`. -/
theorem coeff_ab' (a b d : ℕ) (hd : a + b = 8 + d) (hb : 4 ≤ b) (hba : b ≤ a) :
    (hOnZ Uset (((a + 1 : ℕ) : ℤ) - 3) * hOnZ Finset.univ (((b - 1 : ℕ) : ℤ) - 5) +
      hOnZ Finset.univ (((a + 1 : ℕ) : ℤ) - 5) * hOnZ Uset (((b - 1 : ℕ) : ℤ) - 3)).coeff
        (muVec (chiFam b d)) = 1 := by
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
  rw [coeff_hOnZ_mul_eq_zero, coeff_hOnZ_mul_eq_one _ _ _ _ _
    (Finsupp.single 5 (a - 4)) (Finsupp.single 0 (b - 4))]
  · ext j
    rw [Finsupp.add_apply, muVec_chiFam a b d hd hb hba j]
    fin_cases j <;> simp
  · refine ⟨fun j _ => Finset.mem_univ j, ?_⟩
    rw [Finsupp.degree_single]
    omega
  · refine ⟨fun j hj => ?_, ?_⟩
    · rw [Finsupp.single_apply] at hj
      split_ifs at hj with h0
      · rw [← h0]; exact zero_mem_Uset
      · exact absurd rfl hj
    · rw [Finsupp.degree_single]
      omega
  · intro x y hxy _ hx2 hy1 _
    have hc := split_coord a b d hd hb hba x y hxy
    have h5 := apply_five_of_supp y hy1
    rw [degree_fin8] at hx2
    ext j
    fin_cases j <;> simp <;> omega
  · intro x y hxy hx1 _ _ hy2
    have hc := split_coord a b d hd hb hba x y hxy
    have h5 := apply_five_of_supp x hx1
    rw [degree_fin8] at hy2
    omega

/-- `ψ ∘ δ` is nonnegative on monomials of degree `N = 8 + d` (Lemma 5.2 and Proposition 3.4). -/
theorem T_mono_nonneg (d : ℕ) (χ : Fin d → Fin 8) (w : List (Gen (8 + d)))
    (hw : w.length = 8 + d) : 0 ≤ ((Deg8.psi ℚ).comp (deltaChain ℚ d χ)) (mono ℚ w) := by
  rw [LinearMap.comp_apply, deltaChain_mono]
  obtain hL | ⟨w₀, hL⟩ : deltaChainWord d χ w = none ∨ ∃ w₀, deltaChainWord d χ w = some w₀ := by
    cases deltaChainWord d χ w <;> simp
  · rw [hL]; simp
  · rw [hL]
    have := deltaChainWord_length d χ w w₀ hL
    exact Deg8.psi_mono_nonneg ℚ w₀ (by omega)

/-- The Jacobi–Trudi identity (2.2) at Dunkl elements:
`s_{(a,b)}(θ_1, …, θ_k) = h_a h_b - h_{a+1} h_{b-1}`, where `h_r = h_r(θ_1, …, θ_k)`. -/
theorem schurTheta_twoRow (R : Type*) [CommRing R] (n k a b : ℕ) (hba : b ≤ a) (hb : 1 ≤ b) :
    schurTheta R n k (twoRow a b) =
      hTheta R n k a * hTheta R n k b - hTheta R n k (a + 1) * hTheta R n k (b - 1) := by
  unfold schurTheta hTheta
  rw [schurPoly_twoRow (Fin k) R a b hba hb, map_sub, map_mul, map_mul]

/-! #### Remark 5.8 and Corollary 1.4: membership in `E_n⁺` -/

/-- `E_n⁺` is closed under powers. -/
theorem Eplus_pow (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    {x : FKAlg K n} (hx : x ∈ Eplus K n) (m : ℕ) : x ^ m ∈ Eplus K n := by
  induction m with
  | zero => rw [pow_zero]; exact one_mem_Eplus K
  | succ m ih => rw [pow_succ]; exact Eplus_mul K ih hx

/-- `h_r` in one variable. -/
theorem hsymm_fin_one (R : Type*) [CommRing R] (r : ℕ) :
    hsymm (Fin 1) R r = X 0 ^ r := by
  induction r with
  | zero => rw [hsymm_zero, pow_zero]
  | succ r ih =>
    rw [hsymm_succ_last R 0 r, ih, pow_succ]
    have h0 : hsymm (Fin 0) R (r + 1) = 0 := by
      simp [hsymm]
    rw [h0, map_zero, zero_add, mul_comm]
    rfl

/-- `Fin k ≃ {i : Fin n | i < k}`. -/
def finEquivLt (n k : ℕ) (hk : k ≤ n) :
    Fin k ≃ ↥(Finset.univ.filter fun i : Fin n => (i : ℕ) < k) where
  toFun j := ⟨⟨j, by omega⟩, by simp⟩
  invFun i := ⟨i.1, (Finset.mem_filter.1 i.2).2⟩
  left_inv j := rfl
  right_inv i := rfl

/-- `e_r(θ_1, …, θ_k)` as an evaluation of `e_r(x_1, …, x_k)`. -/
theorem evalTheta_esymm (R : Type*) [CommRing R] (n k r : ℕ) (hk : k ≤ n) :
    evalTheta R n (fun i : Fin k => (i : ℕ)) (esymm (Fin k) R r) =
      eThetaSet R n (Finset.univ.filter fun i : Fin n => (i : ℕ) < k) r := by
  unfold eThetaSet
  rw [← rename_esymm (Fin k) R r (finEquivLt n k hk), evalTheta_rename]
  rfl

/-- Remark 5.8 (second part of the proof of Corollary 1.4): for `n ≤ k + a`,
`h_{a+1}(θ_1, …, θ_k) = 0`, so
`s_{(a,b)}(θ_1, …, θ_k) = h_a(θ_1, …, θ_k) h_b(θ_1, …, θ_k) ∈ E_n⁺`. -/
theorem schurTheta_twoRow_mem_Eplus (a b k n : ℕ) (hba : b ≤ a) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (hkn : k < n) (hn : n ≤ k + a) : schurTheta ℚ n k (twoRow a b) ∈ Eplus ℚ n := by
  rw [schurTheta_twoRow ℚ n k a b hba hb, hTheta_eq_zero ℚ n k (a + 1) hk hkn (by omega),
    zero_mul, sub_zero]
  exact Eplus_mul ℚ (hTheta_mem_Eplus ℚ n k a hk hkn) (hTheta_mem_Eplus ℚ n k b hk hkn)

end FamilyAux

open FamilyAux

/-! ### Theorem 1.3 and Corollary 1.4 -/

open FKAlg in
/-- Theorem 1.3 (`n ≥ k + a + b - 3` is written `k + a + b ≤ n + 3`). -/
theorem thm_family (a b k n : ℕ) (hba : b ≤ a) (hb : 4 ≤ b) (hk : 3 ≤ k)
    (hn : k + a + b ≤ n + 3) : schurTheta ℚ n k (twoRow a b) ∉ Eplus ℚ n := by
  intro hmem
  obtain ⟨d, hd⟩ : ∃ d, a + b = 8 + d := ⟨a + b - 8, by omega⟩
  have hN : k + (8 + d) ≤ n + 3 := by omega
  have hG := resS_mem_Eplus k n (8 + d) hk hN _ hmem
  rw [schurTheta_twoRow ℚ n k a b hba (by omega), map_sub, map_mul, map_mul,
    resS_hTheta ℚ k n (8 + d) hk hN (by omega), resS_hTheta ℚ k n (8 + d) hk hN (by omega),
    resS_hTheta ℚ k n (8 + d) hk hN (by omega), resS_hTheta ℚ k n (8 + d) hk hN (by omega)] at hG
  have hhom : IsHomog ℚ (8 + d) (hTheta ℚ (8 + d) 3 a * hTheta ℚ (8 + d) 3 b -
      hTheta ℚ (8 + d) 3 (a + 1) * hTheta ℚ (8 + d) 3 (b - 1)) := by
    refine IsHomog.sub ?_ ?_
    · rw [← hd]; exact (hTheta_isHomog ℚ _ 3 a).mul (hTheta_isHomog ℚ _ 3 b)
    · have h := (hTheta_isHomog ℚ (8 + d) 3 (a + 1)).mul (hTheta_isHomog ℚ (8 + d) 3 (b - 1))
      rwa [show a + 1 + (b - 1) = 8 + d by omega] at h
  have hnn := nonneg_of_mem_Eplus_of_isHomog ℚ (8 + d)
    ((Deg8.psi ℚ).comp (deltaChain ℚ d (chiFam b d))) (T_mono_nonneg d (chiFam b d)) hG hhom
  rw [LinearMap.comp_apply, map_sub, map_sub, lem_evaluation ℚ d (chiFam b d) a b hd,
    lem_evaluation ℚ d (chiFam b d) (a + 1) (b - 1) (by omega), coeff_ab a b d hd hb hba,
    coeff_ab' a b d hd hb hba] at hnn
  norm_num at hnn

open FKAlg in
/-- Corollary 1.4. -/
theorem cor_sharp (a k n : ℕ) (ha : 4 ≤ a) (hk : 3 ≤ k) (hkn : k < n) :
    schurTheta ℚ n k (twoRow a 4) ∈ Eplus ℚ n ↔ n ≤ k + a := by
  constructor
  · intro h
    by_contra hlt
    exact thm_family a 4 k n ha le_rfl hk (by omega) h
  · intro h
    exact schurTheta_twoRow_mem_Eplus a 4 k n ha (by norm_num) (by omega) hkn h

/-! ### Remark 5.8, and consequences of Theorem 1.3 stated in §1 -/

open FKAlg in
/-- Remark 5.8: if `n ≤ k + a`, then `s_{(a,b)}(θ_1, …, θ_k) ∈ E_n⁺`. -/
theorem rmk_small_mem (a b k n : ℕ) (hba : b ≤ a) (hb : 1 ≤ b) (hk : 1 ≤ k) (hkn : k < n)
    (hn : n ≤ k + a) : schurTheta ℚ n k (twoRow a b) ∈ Eplus ℚ n :=
  schurTheta_twoRow_mem_Eplus a b k n hba hb hk hkn hn

open FKAlg in
/-- Remark 5.8, `k = 2`: `s_{(a,b)}(θ_1, θ_2) ∈ E_n⁺`, since it equals
`e_2(θ_1, θ_2)^b h_{a-b}(θ_1, θ_2)`. -/
theorem rmk_small_two (a b n : ℕ) (hba : b ≤ a) (hn : 2 < n) :
    schurTheta ℚ n 2 (twoRow a b) ∈ Eplus ℚ n := by
  unfold schurTheta
  rw [schurPoly_twoRow_fin_two ℚ a b hba, map_mul, map_pow, evalTheta_esymm ℚ n 2 2 hn.le]
  exact Eplus_mul ℚ (Eplus_pow ℚ (eThetaSet_mem_Eplus ℚ n 2 2 hn.le) b)
    (hTheta_mem_Eplus ℚ n 2 (a - b) (by norm_num) hn)

open FKAlg in
/-- Remark 5.8, `k = 1`: `s_{(a,b)}(θ_1) = 0`. -/
theorem rmk_small_one (R : Type*) [CommRing R] (a b n : ℕ) (hba : b ≤ a) (hb : 1 ≤ b) :
    schurTheta R n 1 (twoRow a b) = 0 := by
  unfold schurTheta
  rw [schurPoly_twoRow (Fin 1) R a b hba hb]
  simp only [hsymm_fin_one, ← pow_add]
  rw [show a + 1 + (b - 1) = a + b by omega, sub_self, map_zero]

/-- Under the hypotheses of Theorem 1.3, `a < n - k`. Hence `s_{(a,b)}(θ_1, …, θ_k)` is `𝔖_w(θ)`
for a Grassmannian permutation `w`, by the paragraph before Theorem 1.3
(see `family_counterexample`). -/
theorem thm_family_a_lt (a b k n : ℕ) (hba : b ≤ a) (hb : 4 ≤ b) (_hk : 3 ≤ k)
    (hn : k + a + b ≤ n + 3) : a < n - k := by omega

/-- The sentence after Theorem 1.3: for every `n ≥ 8` and `w = 16723458` followed by the fixed
points `9, …, n`, `𝔖_w(θ) ∉ E_n⁺`, and `𝔖_w(θ)` over `ℤ` is not a nonnegative integer combination
of monomials. So Conjecture 1.1 fails for every `n ≥ 8`. -/
theorem wMain_counterexample (n : ℕ) (hn : 8 ≤ n) :
    schubertTheta ℚ (extendFix hn wMain) ∉ Eplus ℚ n ∧
      schubertTheta ℤ (extendFix hn wMain) ∉ EplusNat ℤ n := by
  have heq : schubertTheta ℚ (extendFix hn wMain) = FKAlg.schurTheta ℚ n 3 (twoRow 4 4) := by
    unfold schubertTheta FKAlg.thetaEval FKAlg.schurTheta
    rw [schubertPoly_extendFix, schubertPoly_wMain, FKAlg.evalTheta_rename,
      FKAlg.evalTheta_rename]
    rfl
  have hQ : schubertTheta ℚ (extendFix hn wMain) ∉ Eplus ℚ n := by
    rw [heq]
    exact thm_family 4 4 3 n le_rfl le_rfl le_rfl (by omega)
  refine ⟨hQ, fun h => hQ ?_⟩
  have h' := FKAlg.map_mem_Eplus_of_mem_EplusNat ℚ h
  rwa [schubertTheta_map] at h'

end FKNonneg
