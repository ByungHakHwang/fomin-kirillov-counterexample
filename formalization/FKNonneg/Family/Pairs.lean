import FKNonneg.Degree8.Forms
import FKNonneg.Rep.MoveWord
import FKNonneg.Main.Admissible
import FKNonneg.Family.DeltaChain

/-!
# Pairs of monomials in `E_8`

Lemma 5.6 (`lem_pairs`): the pairs `(m₁, m₂) ∈ 𝓗_{3,8}(r_1) × 𝓗_{3,8}(8 - r_1)` with
`φ_i(m₁m₂) = 1` for some `i` are the six pairs of Table 4, and `φ_i(m₁m₂) = 1` exactly for the
indices `i` listed in their rows. The file also checks the columns `[8] ∖ U_1`, `[8] ∖ U_2` and
`ψ(m₁m₂)` of Table 4. In Lean, `s` is `r_1`, and the finite checks are done by `decide`.
-/

namespace FKNonneg

/-! ### Table 4 -/

namespace Deg8
/-- Table 4, with rows `(r_1, m₁, m₂, is)`, where `is` lists the indices `i` with
`φ_i(m₁m₂) = 1`. -/
def table4 : List (ℕ × List (Gen 8) × List (Gen 8) × List (Fin 5)) :=
  [(3, word1 [(3,7),(3,5),(3,4)], word1 [(1,7),(1,5),(1,8),(1,6),(2,4)], [0, 1]),
   (3, word1 [(1,5),(1,4),(1,6)], word1 [(2,4),(3,5),(3,7),(3,8),(3,6)], [2]),
   (4, word1 [(1,7),(1,5),(1,4),(1,6)], word1 [(2,4),(3,5),(3,8),(3,6)], [0, 2]),
   (4, word1 [(3,7),(3,8),(3,5),(3,4)], word1 [(1,7),(1,5),(1,6),(2,4)], [0, 1]),
   (5, word1 [(1,7),(1,8),(1,5),(1,4),(1,6)], word1 [(2,4),(3,5),(3,6)], [0, 2]),
   (5, word1 [(2,5),(3,7),(3,8),(3,6),(3,4)], word1 [(1,7),(1,5),(1,4)], [1])]
end Deg8

/-! ### Proof of Lemma 5.6

As in the paper, a pair `(m₁, m₂)` with `u_i · m₁m₂ = u_i g` passes through `v = u_i · m₁`, which
is admissible for `(i, r_1)` by the inequalities of Lemma 2.4 and the paragraph after it
(`hword_bounds`, `admissible_of_steps`), hence a row of Table 3 by Lemma 4.1 (`lem_admissible`). By
Lemma 2.4 (`hword_move`, in the chain form `chainWord` used inside the proofs), `v` determines `m₁`
and `m₂`. The 18 rows of Table 3 are checked by `decide` (`table3_pairsStep`), and the converse by
`table4_act`. -/

namespace Deg8

/-- The check for a row `x = (i, r, v)` of Table 3 and a permutation `v`: `v` has the one-line
notation of the row, and if the conditions of Lemma 2.4 (in chain form) hold for `(u_i, v)` with `r`
and for `(v, u_i g)` with `8 - r`, then the pair of monomials given by Lemma 2.4 is a row of Table 4
that lists `i`. -/
def PairsStep (x : Fin 5 × ℕ × List ℕ) (v : Equiv.Perm (Fin 8)) : Prop :=
  oneLine v = x.2.2 ∧
    (MoveCondChain 3 x.2.1 (u x.1) v → MoveCondChain 3 (8 - x.2.1) v (u x.1 * g) →
      ∃ e ∈ table4, e.1 = x.2.1 ∧ e.2.1 = chainWord 3 (u x.1) v ∧
        e.2.2.1 = chainWord 3 v (u x.1 * g) ∧ x.1 ∈ e.2.2.2)

instance (x : Fin 5 × ℕ × List ℕ) (v : Equiv.Perm (Fin 8)) : Decidable (PairsStep x v) := by
  unfold PairsStep; infer_instance

/-- For every row of Table 3, some permutation in `table3Perm` passes the check `PairsStep`. -/
theorem table3_pairsStep : ∀ x ∈ table3, ∃ v ∈ table3Perm, PairsStep x v := by
  decide

/-- Every pair of Table 4 maps `u_i` to `u_i g` for the listed indices `i`. -/
theorem table4_act : ∀ e ∈ table4, ∀ i ∈ e.2.2.2,
    actWord (u i) (e.2.1 ++ e.2.2.1) = some (u i * g) := by
  decide

/-- Every pair of Table 4 maps `u_i` to `u_i g` exactly for the listed indices `i`. -/
theorem table4_actWord_iff : ∀ e ∈ table4, ∀ i : Fin 5,
    actWord (u i) (e.2.1 ++ e.2.2.1) = some (u i * g) ↔ i ∈ e.2.2.2 := by
  decide

theorem oneLine_injective : Function.Injective (oneLine : Equiv.Perm (Fin 8) → List ℕ) := by
  intro v w h
  have h' := List.ofFn_injective h
  ext k
  have := congrFun h' k
  omega

/-- The intermediate permutation `v = u_i · m₁` is admissible for `(i, s)`, where `s = r_1`. -/
theorem admissible_of_steps {i : Fin 5} {s : ℕ} {m₁ m₂ : List (Gen 8)}
    (h₁ : m₁ ∈ HSet 8 3 s) (h₂ : m₂ ∈ HSet 8 3 (8 - s)) {v : Equiv.Perm (Fin 8)}
    (hv₁ : actWord (u i) m₁ = some v) (hv₂ : actWord v m₂ = some (u i * g)) :
    Admissible i s v := by
  obtain ⟨a1, a2, a3⟩ := hword_bounds 3 s (by decide) (by decide) (u i) v m₁ h₁ hv₁
  obtain ⟨b1, b2, b3⟩ := hword_bounds 3 (8 - s) (by decide) (by decide) v (u i * g) m₂ h₂ hv₂
  refine ⟨fun j hj => ⟨a1 j hj, b1 j hj⟩, fun c hc => ⟨b2 c hc, a2 c hc⟩, ?_, ?_⟩
  · rw [← a3]; rfl
  · rw [← b3]
    unfold moveD
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun _ => ne_comm

/-- Lemma 5.6 in terms of the action: `u_i · m₁m₂ = u_i g` iff `(m₁, m₂)` is a row of Table 4
that lists `i`. -/
theorem pairs_iff (s : ℕ) (m₁ m₂ : List (Gen 8))
    (h₁ : m₁ ∈ HSet 8 3 s) (h₂ : m₂ ∈ HSet 8 3 (8 - s)) (i : Fin 5) :
    actWord (u i) (m₁ ++ m₂) = some (u i * g) ↔
      ∃ e ∈ table4, e.1 = s ∧ e.2.1 = m₁ ∧ e.2.2.1 = m₂ ∧ i ∈ e.2.2.2 := by
  constructor
  · intro h
    rw [actWord_append] at h
    obtain ⟨v, hv₁, hv₂⟩ := Option.bind_eq_some_iff.mp h
    have hmem := (lem_admissible i s v).mp (admissible_of_steps h₁ h₂ hv₁ hv₂)
    obtain ⟨v', -, hv'1, hv'2⟩ := table3_pairsStep _ hmem
    have hvv : v' = v := oneLine_injective hv'1
    subst hvv
    obtain ⟨hc₁, rfl⟩ := hword_move 3 s (by decide) (by decide) (u i) v' m₁ h₁ hv₁
    obtain ⟨hc₂, rfl⟩ := hword_move 3 (8 - s) (by decide) (by decide) v' (u i * g) m₂ h₂ hv₂
    exact hv'2 hc₁ hc₂
  · rintro ⟨e, he, rfl, rfl, rfl, hi⟩
    exact table4_act e he i hi

end Deg8

/-- Lemma 5.6: `φ_i(m₁m₂)` is `1` if `(m₁, m₂)` is a row of Table 4 that lists `i`, and `0`
otherwise. The statement holds for every `s`; for `s ∉ {3, 4, 5}`, both sides are `0`. -/
theorem lem_pairs (R : Type*) [CommRing R] (s : ℕ) (m₁ m₂ : List (Gen 8))
    (h₁ : m₁ ∈ HSet 8 3 s) (h₂ : m₂ ∈ HSet 8 3 (8 - s)) (i : Fin 5) :
    Deg8.phi R i (FKAlg.mono R (m₁ ++ m₂)) =
      if ∃ e ∈ Deg8.table4, e.1 = s ∧ e.2.1 = m₁ ∧ e.2.2.1 = m₂ ∧ i ∈ e.2.2.2 then 1
      else 0 := by
  rw [Deg8.phi_mono]
  exact if_congr (Deg8.pairs_iff s m₁ m₂ h₁ h₂ i) rfl rfl

/-- Table 4 has six rows, each a pair `(m₁, m₂) ∈ 𝓗_{3,8}(r_1) × 𝓗_{3,8}(8 - r_1)`. -/
theorem table4_wf :
    Deg8.table4.length = 6 ∧
      ∀ e ∈ Deg8.table4, e.2.1 ∈ HSet 8 3 e.1 ∧ e.2.2.1 ∈ HSet 8 3 (8 - e.1) := by
  refine ⟨rfl, fun e he => ?_⟩
  rw [mem_HSet, mem_HSet]
  revert e
  decide

/-- Table 4, columns `[8] ∖ U₁` and `[8] ∖ U₂` (0-based). -/
theorem table4_U :
    Deg8.table4.map (fun e => (Finset.univ \ U₁ e.2.1 e.2.2.1, Finset.univ \ U₂ e.2.2.1)) =
      [({0, 5}, ∅), ({5, 7}, ∅), ({5}, {6}), ({0}, {7}), (∅, {6, 7}), (∅, {5, 7})] := by decide

/-- Table 4, column `i`: `φ_i(m₁m₂) = 1` for the listed indices `i`, and `0` for the others. -/
theorem table4_phi (R : Type*) [CommRing R] :
    ∀ e ∈ Deg8.table4, ∀ i : Fin 5,
      Deg8.phi R i (FKAlg.mono R (e.2.1 ++ e.2.2.1)) = if i ∈ e.2.2.2 then 1 else 0 := by
  intro e he i
  rw [Deg8.phi_mono]
  exact if_congr (Deg8.table4_actWord_iff e he i) rfl rfl

/-- Table 4, column `ψ(m₁m₂)`. -/
theorem table4_psi (R : Type*) [CommRing R] :
    Deg8.table4.map (fun e => Deg8.psi R (FKAlg.mono R (e.2.1 ++ e.2.2.1))) =
      [0, 1, 0, 0, 0, 1] := by
  rw [List.map_congr_left fun e he => by
    rw [Deg8.psi, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.add_apply, table4_phi R e he, table4_phi R e he, table4_phi R e he,
      table4_phi R e he, table4_phi R e he]]
  simp [Deg8.table4]

end FKNonneg
