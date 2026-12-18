import FKNonneg.Algebra.Descent
import FKNonneg.Algebra.Cone
import FKNonneg.Family.DeltaWord
import FKNonneg.Family.DeltaChain

/-!
# The deletion maps on `E_n`

Lemma 5.2: the map `δ_{n,q}` of §5.2 extends linearly to a well-defined map `E_n → E_{n-1}`
(`deltaMap`), and it maps `E_n⁺` into `E_{n-1}⁺` (`deltaMap_Eplus`). The file also defines the
composite `δ : E_N → E_8` of (5.1) (`deltaChain`) and computes it on monomials.

In Lean, `deltaMap R χ` has `n = M + 1` and `χ = q - 1`, and `deltaChain R d χ` has `N = 8 + d` and
`χ t = q_{9+t} - 1`.
-/

namespace FKNonneg

/-! ### Auxiliary lemmas

The function `deltaFun R χ`, which is `δ_{n,q}` on words, respects every defining relation `η` of
`E_n` in every context `P η Q` (`deltaFun_wordRel`). As in the proof of Lemma 5.2:
* if `η` does not involve `n`, then `deltaFun_mid` writes `δ_{n,q}(P X Q) = A(π(X)) · X · B` for all
  words `X` that do not involve `n`, and all terms of `η` have the same `π`;
* if `η` involves `n`, then every term is killed if `P` or `Q` involves `n` (`deltaFun_mid_zero`),
  the term that contains `n` twice is killed (`deltaFun_toLast_toLast`), and the conditions for the
  other two terms are equivalent. -/

namespace DeltaAux

open FKAlg

/-! #### The defining relations for generators: squares, commutators and (2.1) -/

section GenRel
variable (R : Type*) [CommRing R] {n : ℕ}

theorem gen_sq (a : Gen n) : gen R a * gen R a = 0 := by
  have := RingQuot.mkAlgHom_rel R (FKRel.sq (R := R) a)
  rw [map_mul, map_zero] at this
  exact this

theorem gen_comm (a b : Gen n)
    (h : a.1.1 ≠ b.1.1 ∧ a.1.1 ≠ b.1.2 ∧ a.1.2 ≠ b.1.1 ∧ a.1.2 ≠ b.1.2) :
    gen R a * gen R b = gen R b * gen R a := by
  have := RingQuot.mkAlgHom_rel R (FKRel.comm (R := R) a b h)
  rw [map_mul, map_mul] at this
  exact this

theorem gen_tri₁ (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    gen R ⟨(i, j), hij⟩ * gen R ⟨(j, k), hjk⟩ =
      gen R ⟨(j, k), hjk⟩ * gen R ⟨(i, k), hij.trans hjk⟩ +
        gen R ⟨(i, k), hij.trans hjk⟩ * gen R ⟨(i, j), hij⟩ := by
  have := RingQuot.mkAlgHom_rel R (FKRel.tri₁ (R := R) i j k hij hjk)
  rw [map_mul, map_add, map_mul, map_mul] at this
  exact this

theorem gen_tri₂ (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    gen R ⟨(j, k), hjk⟩ * gen R ⟨(i, j), hij⟩ =
      gen R ⟨(i, k), hij.trans hjk⟩ * gen R ⟨(j, k), hjk⟩ +
        gen R ⟨(i, j), hij⟩ * gen R ⟨(i, k), hij.trans hjk⟩ := by
  have := RingQuot.mkAlgHom_rel R (FKRel.tri₂ (R := R) i j k hij hjk)
  rw [map_mul, map_add, map_mul, map_mul] at this
  exact this

theorem mono_pair (a b : Gen n) : mono R [a, b] = gen R a * gen R b := by
  simp [mono]

end GenRel

/-! #### `castPredList?` and `splitLast` on concatenations -/

section Split
variable {M : ℕ}

theorem castPredList?_append_none_right (u : List (Gen (M + 1))) {v : List (Gen (M + 1))}
    (hv : Gen.castPredList? v = none) : Gen.castPredList? (u ++ v) = none := by
  induction u with
  | nil => exact hv
  | cons a u ih =>
    simp only [List.cons_append, Gen.castPredList?, ih]
    split <;> simp_all

theorem castPredList?_append_none_left {u : List (Gen (M + 1))} (v : List (Gen (M + 1)))
    (hu : Gen.castPredList? u = none) : Gen.castPredList? (u ++ v) = none := by
  induction u with
  | nil => simp [Gen.castPredList?] at hu
  | cons a u ih =>
    simp only [List.cons_append, Gen.castPredList?]
    simp only [Gen.castPredList?] at hu
    split at hu
    · simp at hu
    · rename_i h
      cases ha : Gen.castPred? a with
      | none => rfl
      | some b =>
        cases hu' : Gen.castPredList? u with
        | none => rw [ih hu']
        | some u' => exact absurd (h b u' ha hu') (by simp)

theorem castPredList?_map_castSucc_append (u : List (Gen M)) (v : List (Gen (M + 1))) :
    Gen.castPredList? (u.map Gen.castSucc ++ v) = (Gen.castPredList? v).map (u ++ ·) := by
  induction u with
  | nil => simp
  | cons b u ih =>
    simp only [List.map_cons, List.cons_append, Gen.castPredList?, Gen.castPred?_castSucc, ih]
    cases Gen.castPredList? v <;> rfl

/-- If both parts involve the largest index, then `splitLast` returns `none`. -/
theorem splitLast_append_none {u v : List (Gen (M + 1))} (hu : Gen.castPredList? u = none)
    (hv : Gen.castPredList? v = none) : splitLast (u ++ v) = none := by
  induction u with
  | nil => simp [Gen.castPredList?] at hu
  | cons a u ih =>
    simp only [List.cons_append, splitLast]
    cases ha : Gen.castPred? a with
    | none => simp [castPredList?_append_none_right u hv]
    | some b =>
      simp only
      have hu' : Gen.castPredList? u = none := by
        simp only [Gen.castPredList?, ha] at hu
        cases hu' : Gen.castPredList? u with
        | none => rfl
        | some u' => rw [hu'] at hu; simp at hu
      rw [ih hu', Option.map_none]

theorem splitLast_map_castSucc_append (u : List (Gen M)) (v : List (Gen (M + 1))) :
    splitLast (u.map Gen.castSucc ++ v) =
      (splitLast v).map fun t => (u ++ t.1, t.2.1, t.2.2) := by
  induction u with
  | nil => simp
  | cons b u ih =>
    simp only [List.map_cons, List.cons_append, splitLast, Gen.castPred?_castSucc, ih,
      Option.map_map]
    rfl

theorem castPredList?_append_map_castSucc (u : List (Gen (M + 1))) (v : List (Gen M)) :
    Gen.castPredList? (u ++ v.map Gen.castSucc) = (Gen.castPredList? u).map (· ++ v) := by
  induction u with
  | nil => simp [Gen.castPredList?_map_castSucc, Gen.castPredList?]
  | cons a u ih =>
    simp only [List.cons_append, Gen.castPredList?, ih]
    cases Gen.castPred? a <;> cases Gen.castPredList? u <;> rfl

theorem splitLast_append_map_castSucc (u : List (Gen (M + 1))) (v : List (Gen M)) :
    splitLast (u ++ v.map Gen.castSucc) =
      (splitLast u).map fun t => (t.1, t.2.1, t.2.2 ++ v) := by
  induction u with
  | nil => simp [splitLast_map_castSucc, splitLast]
  | cons a u ih =>
    simp only [List.cons_append, splitLast]
    cases Gen.castPred? a with
    | some b => simp only [ih, Option.map_map]; rfl
    | none =>
      simp only [castPredList?_append_map_castSucc, Option.map_map]
      rfl

end Split

/-! #### `δ_{n,q}` as a function on words -/

/-- `δ_{n,q}` on words with values in `E_{n-1}`: a word goes to the monomial `m'm''` or to `0`. -/
noncomputable def deltaFun (R : Type*) [CommRing R] {M : ℕ} (χ : Fin M)
    (w : List (Gen (M + 1))) : FKAlg R M :=
  (deltaWord χ w).elim 0 (FKAlg.mono R)

section Fun
variable (R : Type*) [CommRing R] {M : ℕ} (χ : Fin M)

theorem deltaFun_of_none {w : List (Gen (M + 1))} (h : deltaWord χ w = none) :
    deltaFun R χ w = 0 := by
  simp [deltaFun, h]

theorem deltaFun_of_splitLast_none {w : List (Gen (M + 1))} (h : splitLast w = none) :
    deltaFun R χ w = 0 :=
  deltaFun_of_none R χ (by simp [deltaWord, h])

theorem deltaFun_eq (w' w'' : List (Gen M)) (ℓ : Fin M) :
    deltaFun R χ (w'.map Gen.castSucc ++ Gen.toLast ℓ :: w''.map Gen.castSucc) =
      if wordPerm w'' χ = ℓ then FKAlg.mono R (w' ++ w'') else 0 := by
  unfold deltaFun
  rw [deltaWord_eq]
  split_ifs <;> rfl

/-- If the middle word and one of the outer words involve `n`, then the word is killed. -/
theorem deltaFun_mid_zero (P X Q : List (Gen (M + 1))) (hX : Gen.castPredList? X = none)
    (hPQ : Gen.castPredList? P = none ∨ Gen.castPredList? Q = none) :
    deltaFun R χ (P ++ (X ++ Q)) = 0 := by
  apply deltaFun_of_splitLast_none
  rcases hPQ with hP | hQ
  · exact splitLast_append_none hP (castPredList?_append_none_left Q hX)
  · rw [← List.append_assoc]
    exact splitLast_append_none (castPredList?_append_none_right P hX) hQ

/-- For fixed `P` and `Q`, there are `A` and `B` with `δ_{n,q}(P X Q) = A(π(X)) · X · B` for all
words `X` that do not involve `n`. -/
theorem deltaFun_mid (P Q : List (Gen (M + 1))) :
    ∃ (A : Equiv.Perm (Fin M) → FKAlg R M) (B : FKAlg R M), ∀ X : List (Gen M),
      deltaFun R χ (P ++ (X.map Gen.castSucc ++ Q)) = A (wordPerm X) * FKAlg.mono R X * B := by
  cases hP : Gen.castPredList? P with
  | some P' =>
    rw [Gen.castPredList?_eq_some_iff] at hP
    subst hP
    cases hQs : splitLast Q with
    | none =>
      refine ⟨0, 0, fun X => ?_⟩
      rw [Pi.zero_apply, zero_mul, zero_mul]
      apply deltaFun_of_splitLast_none
      rw [← List.append_assoc, ← List.map_append, splitLast_map_castSucc_append, hQs,
        Option.map_none]
    | some t =>
      obtain ⟨Q1, ℓ, Q2⟩ := t
      rw [splitLast_eq_some_iff] at hQs
      subst hQs
      refine ⟨fun _ => if wordPerm Q2 χ = ℓ then FKAlg.mono R P' else 0,
        FKAlg.mono R (Q1 ++ Q2), fun X => ?_⟩
      have : P'.map Gen.castSucc ++ (X.map Gen.castSucc ++
          (Q1.map Gen.castSucc ++ Gen.toLast ℓ :: Q2.map Gen.castSucc)) =
          (P' ++ X ++ Q1).map Gen.castSucc ++ Gen.toLast ℓ :: Q2.map Gen.castSucc := by
        simp
      rw [this, deltaFun_eq]
      split_ifs
      · simp only [FKAlg.mono_append, mul_assoc]
      · simp
  | none =>
    cases hQ : Gen.castPredList? Q with
    | some Q' =>
      rw [Gen.castPredList?_eq_some_iff] at hQ
      subst hQ
      cases hPs : splitLast P with
      | none =>
        refine ⟨0, 0, fun X => ?_⟩
        rw [Pi.zero_apply, zero_mul, zero_mul]
        apply deltaFun_of_splitLast_none
        rw [← List.map_append, splitLast_append_map_castSucc, hPs, Option.map_none]
      | some t =>
        obtain ⟨P1, ℓ, P2⟩ := t
        rw [splitLast_eq_some_iff] at hPs
        subst hPs
        refine ⟨fun σ => if (wordPerm P2 * σ * wordPerm Q') χ = ℓ then
            FKAlg.mono R (P1 ++ P2) else 0, FKAlg.mono R Q', fun X => ?_⟩
        have : P1.map Gen.castSucc ++ Gen.toLast ℓ :: P2.map Gen.castSucc ++
            (X.map Gen.castSucc ++ Q'.map Gen.castSucc) =
            P1.map Gen.castSucc ++ Gen.toLast ℓ :: (P2 ++ X ++ Q').map Gen.castSucc := by
          simp
        rw [this, deltaFun_eq, wordPerm_append, wordPerm_append]
        beta_reduce
        split_ifs
        · simp only [FKAlg.mono_append, mul_assoc]
        · simp
    | none =>
      refine ⟨0, 0, fun X => ?_⟩
      rw [Pi.zero_apply, zero_mul, zero_mul]
      apply deltaFun_of_splitLast_none
      exact splitLast_append_none hP
        (castPredList?_append_none_right _ hQ)

/-- Either neither `P` nor `Q` involves `n`, or one of them does. -/
theorem ctx_cases (P Q : List (Gen (M + 1))) :
    (∃ P' Q' : List (Gen M), P = P'.map Gen.castSucc ∧ Q = Q'.map Gen.castSucc) ∨
      (Gen.castPredList? P = none ∨ Gen.castPredList? Q = none) := by
  cases hP : Gen.castPredList? P with
  | none => exact Or.inr (Or.inl rfl)
  | some P' =>
    cases hQ : Gen.castPredList? Q with
    | none => exact Or.inr (Or.inr rfl)
    | some Q' =>
      exact Or.inl ⟨P', Q', (Gen.castPredList?_eq_some_iff _ _).mp hP,
        (Gen.castPredList?_eq_some_iff _ _).mp hQ⟩

theorem deltaFun_toLast_castSucc (P Q : List (Gen M)) (ℓ : Fin M) (b : Gen M) :
    deltaFun R χ (P.map Gen.castSucc ++ (Gen.toLast ℓ :: b.castSucc :: Q.map Gen.castSucc)) =
      if Equiv.swap b.1.1 b.1.2 (wordPerm Q χ) = ℓ then FKAlg.mono R (P ++ b :: Q) else 0 := by
  have := deltaFun_eq R χ P (b :: Q) ℓ
  rw [List.map_cons, wordPerm_cons, Equiv.Perm.mul_apply] at this
  exact this

theorem deltaFun_castSucc_toLast (P Q : List (Gen M)) (ℓ : Fin M) (b : Gen M) :
    deltaFun R χ (P.map Gen.castSucc ++ (b.castSucc :: Gen.toLast ℓ :: Q.map Gen.castSucc)) =
      if wordPerm Q χ = ℓ then FKAlg.mono R (P ++ b :: Q) else 0 := by
  have := deltaFun_eq R χ (P ++ [b]) Q ℓ
  simpa using this

theorem castPredList?_toLast_cons (ℓ : Fin M) (Q : List (Gen (M + 1))) :
    Gen.castPredList? (Gen.toLast ℓ :: Q) = none := by
  simp [Gen.castPredList?, Gen.castPred?_toLast]

theorem castPredList?_cons_toLast (a : Gen (M + 1)) (ℓ : Fin M) :
    Gen.castPredList? [a, Gen.toLast ℓ] = none :=
  castPredList?_append_none_right [a] (castPredList?_toLast_cons ℓ [])

theorem deltaFun_toLast_toLast (P Q : List (Gen (M + 1))) (ℓ ℓ' : Fin M) :
    deltaFun R χ (P ++ (Gen.toLast ℓ :: Gen.toLast ℓ' :: Q)) = 0 := by
  apply deltaFun_of_splitLast_none
  have : P ++ (Gen.toLast ℓ :: Gen.toLast ℓ' :: Q) =
      (P ++ [Gen.toLast ℓ]) ++ (Gen.toLast ℓ' :: Q) := by simp
  rw [this]
  exact splitLast_append_none (castPredList?_append_none_right P (castPredList?_toLast_cons ℓ []))
    (castPredList?_toLast_cons ℓ' Q)

theorem deltaFun_mid_zero₂ (P Q : List (Gen (M + 1))) (a b : Gen (M + 1))
    (hX : Gen.castPredList? [a, b] = none)
    (hPQ : Gen.castPredList? P = none ∨ Gen.castPredList? Q = none) :
    deltaFun R χ (P ++ a :: b :: Q) = 0 :=
  deltaFun_mid_zero R χ P [a, b] Q hX hPQ

/-- A transposition of two numbers different from `ℓ` fixes `ℓ`. -/
theorem swap_apply_eq_iff_of_ne {p q ℓ x : Fin M} (hp : p ≠ ℓ) (hq : q ≠ ℓ) :
    Equiv.swap p q x = ℓ ↔ x = ℓ := by
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne hp.symm hq.symm]

/-- The commutation relation with one letter that involves `n`. -/
theorem deltaFun_comm_toLast (P Q : List (Gen (M + 1))) (ℓ : Fin M) (b : Gen M)
    (h1 : b.1.1 ≠ ℓ) (h2 : b.1.2 ≠ ℓ) :
    deltaFun R χ (P ++ Gen.toLast ℓ :: b.castSucc :: Q) =
      deltaFun R χ (P ++ b.castSucc :: Gen.toLast ℓ :: Q) := by
  rcases ctx_cases P Q with ⟨P', Q', rfl, rfl⟩ | hPQ
  · rw [deltaFun_toLast_castSucc, deltaFun_castSucc_toLast]
    simp only [swap_apply_eq_iff_of_ne h1 h2]
  · have e1 : deltaFun R χ (P ++ Gen.toLast ℓ :: b.castSucc :: Q) = 0 :=
      deltaFun_mid_zero R χ P [_, _] Q (castPredList?_toLast_cons ℓ _) hPQ
    have e2 : deltaFun R χ (P ++ b.castSucc :: Gen.toLast ℓ :: Q) = 0 :=
      deltaFun_mid_zero R χ P [_, _] Q (castPredList?_cons_toLast _ ℓ) hPQ
    rw [e1, e2]

theorem deltaFun_wordRel : FKAlg.WordRel R (deltaFun R χ) := by
  refine ⟨fun P Q a => ?_, fun P Q a b hab => ?_, fun P Q i j k hij hjk => ?_,
    fun P Q i j k hij hjk => ?_⟩
  · -- `[ij]² = 0`
    cases ha : Gen.castPred? a with
    | some a' =>
      rw [Gen.castPred?_eq_some_iff] at ha
      subst ha
      obtain ⟨A, B, hAB⟩ := deltaFun_mid R χ P Q
      have h := hAB [a', a']
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at h
      rw [h, mono_pair, gen_sq, mul_zero, zero_mul]
    | none =>
      obtain ⟨ℓ, rfl⟩ := (Gen.castPred?_eq_none_iff a).mp ha
      exact deltaFun_toLast_toLast R χ P Q ℓ ℓ
  · -- commutation
    cases ha : Gen.castPred? a with
    | some a' =>
      rw [Gen.castPred?_eq_some_iff] at ha
      subst ha
      cases hb : Gen.castPred? b with
      | some b' =>
        rw [Gen.castPred?_eq_some_iff] at hb
        subst hb
        have hab' : a'.1.1 ≠ b'.1.1 ∧ a'.1.1 ≠ b'.1.2 ∧ a'.1.2 ≠ b'.1.1 ∧ a'.1.2 ≠ b'.1.2 := by
          obtain ⟨h1, h2, h3, h4⟩ := hab
          refine ⟨fun h => h1 ?_, fun h => h2 ?_, fun h => h3 ?_, fun h => h4 ?_⟩ <;>
            simp [Gen.castSucc, h]
        obtain ⟨A, B, hAB⟩ := deltaFun_mid R χ P Q
        have h1 := hAB [a', b']
        have h2 := hAB [b', a']
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at h1 h2
        rw [h1, h2, wordPerm_comm a' b' hab', mono_pair, mono_pair, gen_comm R a' b' hab']
      | none =>
        obtain ⟨ℓ, rfl⟩ := (Gen.castPred?_eq_none_iff b).mp hb
        obtain ⟨h1, h2, h3, h4⟩ := hab
        refine (deltaFun_comm_toLast R χ P Q ℓ a' (fun h => h1 ?_) (fun h => h3 ?_)).symm <;>
          simp [Gen.castSucc, Gen.toLast, h]
    | none =>
      obtain ⟨ℓ, rfl⟩ := (Gen.castPred?_eq_none_iff a).mp ha
      cases hb : Gen.castPred? b with
      | some b' =>
        rw [Gen.castPred?_eq_some_iff] at hb
        subst hb
        obtain ⟨h1, h2, h3, h4⟩ := hab
        refine deltaFun_comm_toLast R χ P Q ℓ b' (fun h => h1 ?_) (fun h => h2 ?_) <;>
          simp [Gen.castSucc, Gen.toLast, h]
      | none =>
        obtain ⟨ℓ', rfl⟩ := (Gen.castPred?_eq_none_iff b).mp hb
        exact absurd rfl hab.2.2.2
  · -- `[ij][jk] = [jk][ik] + [ik][ij]`
    by_cases hk : k = Fin.last M
    · subst hk
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hjk)
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (hij.trans hjk))
      have hij' : i' < j' := Fin.castSucc_lt_castSucc_iff.mp hij
      change deltaFun R χ (P ++ (Gen.castSucc ⟨(i', j'), hij'⟩ :: Gen.toLast j' :: Q)) =
        deltaFun R χ (P ++ (Gen.toLast j' :: Gen.toLast i' :: Q)) +
          deltaFun R χ (P ++ (Gen.toLast i' :: Gen.castSucc ⟨(i', j'), hij'⟩ :: Q))
      rw [deltaFun_toLast_toLast, zero_add]
      rcases ctx_cases P Q with ⟨P', Q', rfl, rfl⟩ | hPQ
      · rw [deltaFun_castSucc_toLast, deltaFun_toLast_castSucc]
        simp only [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
      · rw [deltaFun_mid_zero₂ R χ P Q _ _ (castPredList?_cons_toLast _ _) hPQ,
          deltaFun_mid_zero₂ R χ P Q _ _ (castPredList?_toLast_cons _ _) hPQ]
    · obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr hk
      obtain ⟨j', rfl⟩ :=
        Fin.exists_castSucc_eq.mpr (ne_of_lt (lt_trans hjk (Fin.castSucc_lt_last k')))
      obtain ⟨i', rfl⟩ :=
        Fin.exists_castSucc_eq.mpr (ne_of_lt (lt_trans hij (Fin.castSucc_lt_last j')))
      have hij' : i' < j' := Fin.castSucc_lt_castSucc_iff.mp hij
      have hjk' : j' < k' := Fin.castSucc_lt_castSucc_iff.mp hjk
      obtain ⟨A, B, hAB⟩ := deltaFun_mid R χ P Q
      have h1 := hAB [⟨(i', j'), hij'⟩, ⟨(j', k'), hjk'⟩]
      have h2 := hAB [⟨(j', k'), hjk'⟩, ⟨(i', k'), hij'.trans hjk'⟩]
      have h3 := hAB [⟨(i', k'), hij'.trans hjk'⟩, ⟨(i', j'), hij'⟩]
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at h1 h2 h3
      change deltaFun R χ (P ++ (Gen.castSucc ⟨(i', j'), hij'⟩ ::
          Gen.castSucc ⟨(j', k'), hjk'⟩ :: Q)) =
        deltaFun R χ (P ++ (Gen.castSucc ⟨(j', k'), hjk'⟩ ::
          Gen.castSucc ⟨(i', k'), hij'.trans hjk'⟩ :: Q)) +
        deltaFun R χ (P ++ (Gen.castSucc ⟨(i', k'), hij'.trans hjk'⟩ ::
          Gen.castSucc ⟨(i', j'), hij'⟩ :: Q))
      rw [h1, h2, h3]
      obtain ⟨e1, e2⟩ := wordPerm_tri₁ i' j' k' hij' hjk'
      rw [← e1, ← e2, mono_pair, mono_pair, mono_pair, gen_tri₁ R i' j' k' hij' hjk', mul_add,
        add_mul]
  · -- `[jk][ij] = [ik][jk] + [ij][ik]`
    by_cases hk : k = Fin.last M
    · subst hk
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hjk)
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (hij.trans hjk))
      have hij' : i' < j' := Fin.castSucc_lt_castSucc_iff.mp hij
      change deltaFun R χ (P ++ (Gen.toLast j' :: Gen.castSucc ⟨(i', j'), hij'⟩ :: Q)) =
        deltaFun R χ (P ++ (Gen.toLast i' :: Gen.toLast j' :: Q)) +
          deltaFun R χ (P ++ (Gen.castSucc ⟨(i', j'), hij'⟩ :: Gen.toLast i' :: Q))
      rw [deltaFun_toLast_toLast, zero_add]
      rcases ctx_cases P Q with ⟨P', Q', rfl, rfl⟩ | hPQ
      · rw [deltaFun_castSucc_toLast, deltaFun_toLast_castSucc]
        simp only [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
      · rw [deltaFun_mid_zero₂ R χ P Q _ _ (castPredList?_toLast_cons _ _) hPQ,
          deltaFun_mid_zero₂ R χ P Q _ _ (castPredList?_cons_toLast _ _) hPQ]
    · obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr hk
      obtain ⟨j', rfl⟩ :=
        Fin.exists_castSucc_eq.mpr (ne_of_lt (lt_trans hjk (Fin.castSucc_lt_last k')))
      obtain ⟨i', rfl⟩ :=
        Fin.exists_castSucc_eq.mpr (ne_of_lt (lt_trans hij (Fin.castSucc_lt_last j')))
      have hij' : i' < j' := Fin.castSucc_lt_castSucc_iff.mp hij
      have hjk' : j' < k' := Fin.castSucc_lt_castSucc_iff.mp hjk
      obtain ⟨A, B, hAB⟩ := deltaFun_mid R χ P Q
      have h1 := hAB [⟨(j', k'), hjk'⟩, ⟨(i', j'), hij'⟩]
      have h2 := hAB [⟨(i', k'), hij'.trans hjk'⟩, ⟨(j', k'), hjk'⟩]
      have h3 := hAB [⟨(i', j'), hij'⟩, ⟨(i', k'), hij'.trans hjk'⟩]
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at h1 h2 h3
      change deltaFun R χ (P ++ (Gen.castSucc ⟨(j', k'), hjk'⟩ ::
          Gen.castSucc ⟨(i', j'), hij'⟩ :: Q)) =
        deltaFun R χ (P ++ (Gen.castSucc ⟨(i', k'), hij'.trans hjk'⟩ ::
          Gen.castSucc ⟨(j', k'), hjk'⟩ :: Q)) +
        deltaFun R χ (P ++ (Gen.castSucc ⟨(i', j'), hij'⟩ ::
          Gen.castSucc ⟨(i', k'), hij'.trans hjk'⟩ :: Q))
      rw [h1, h2, h3]
      obtain ⟨e1, e2⟩ := wordPerm_tri₂ i' j' k' hij' hjk'
      rw [← e1, ← e2, mono_pair, mono_pair, mono_pair, gen_tri₂ R i' j' k' hij' hjk', mul_add,
        add_mul]

end Fun

end DeltaAux

/-! ### Lemma 5.2 -/

/-- Lemma 5.2: `δ_{n,q}` extends linearly to a well-defined map `E_n → E_{n-1}`, with `n = M + 1`
and `χ = q - 1`. Its values on monomials are given by `deltaMap_mono`. -/
noncomputable def deltaMap (R : Type*) [CommRing R] {M : ℕ} (χ : Fin M) :
    FKAlg R (M + 1) →ₗ[R] FKAlg R M :=
  FKAlg.wordLinear R (DeltaAux.deltaFun R χ) (DeltaAux.deltaFun_wordRel R χ)

theorem deltaMap_mono (R : Type*) [CommRing R] {M : ℕ} (χ : Fin M) (w : List (Gen (M + 1))) :
    deltaMap R χ (FKAlg.mono R w) = (deltaWord χ w).elim 0 (FKAlg.mono R) :=
  FKAlg.wordLinear_mono R _ _ w

/-- Lemma 5.2: `δ_{n,q}(E_n⁺) ⊆ E_{n-1}⁺`. -/
theorem deltaMap_Eplus (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] {M : ℕ}
    (χ : Fin M) (x : FKAlg K (M + 1)) (hx : x ∈ Eplus K (M + 1)) : deltaMap K χ x ∈ Eplus K M := by
  refine Eplus_map_of_mono K (deltaMap K χ) (fun w => ?_) hx
  rw [deltaMap_mono]
  cases deltaWord χ w with
  | none => exact Or.inl rfl
  | some w' => exact Or.inr ⟨w', rfl⟩

/-! ### The composite `δ` of (5.1) -/

/-- The map `δ = δ_{9,q_9} ∘ ⋯ ∘ δ_{N,q_N} : E_N → E_8` of (5.1), with `N = 8 + d` and
`χ t = q_{9+t} - 1`. -/
noncomputable def deltaChain (R : Type*) [CommRing R] :
    (d : ℕ) → (Fin d → Fin 8) → FKAlg R (8 + d) →ₗ[R] FKAlg R 8
  | 0, _ => LinearMap.id
  | d + 1, χ =>
    (deltaChain R d (χ ∘ Fin.castSucc)).comp
      (deltaMap R (M := 8 + d) (Fin.castLE (by omega) (χ (Fin.last d))))

theorem deltaChain_mono (R : Type*) [CommRing R] (d : ℕ) (χ : Fin d → Fin 8)
    (w : List (Gen (8 + d))) :
    deltaChain R d χ (FKAlg.mono R w) = (deltaChainWord d χ w).elim 0 (FKAlg.mono R) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    show deltaChain R d (χ ∘ Fin.castSucc)
        (deltaMap R (M := 8 + d) (Fin.castLE (by omega) (χ (Fin.last d))) (FKAlg.mono R w)) = _
    rw [deltaMap_mono, deltaChainWord_succ]
    cases deltaWord (M := 8 + d) (Fin.castLE (by omega) (χ (Fin.last d))) w with
    | none => exact map_zero _
    | some w₀ => exact ih (χ ∘ Fin.castSucc) w₀

end FKNonneg
