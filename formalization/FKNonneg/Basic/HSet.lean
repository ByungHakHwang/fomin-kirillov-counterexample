import FKNonneg.Basic.Gen
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# The set `𝓗_{k,n}(r)`

The set `𝓗_{k,n}(r)` of §2.2 (`HSet`) of words `[i₁c₁] ⋯ [i_rc_r]` with low indices
`i₁ ≤ ⋯ ≤ i_r` and distinct high indices `c₁, …, c_r`, and the fact that it is empty for
`r > n - k`. Indices are 0-based: the low indices are `0, …, k-1` and the high indices are
`k, …, n-1`.
-/

namespace FKNonneg

/-! ### The set `𝓗_{k,n}(r)` -/

/-- The condition for `𝓗_{k,n}(r)` apart from the length: every letter `[a b]` has a low index
`a < k` and a high index `b ≥ k`, the low indices weakly increase, and the high indices are
distinct. -/
def IsHWord {n : ℕ} (k : ℕ) (w : List (Gen n)) : Prop :=
  (∀ a ∈ w, (a.1.1 : ℕ) < k ∧ k ≤ (a.1.2 : ℕ)) ∧
  (w.map fun a => a.1.1).Pairwise (· ≤ ·) ∧ (w.map fun a => a.1.2).Nodup

instance {n : ℕ} (k : ℕ) (w : List (Gen n)) : Decidable (IsHWord k w) := by
  unfold IsHWord; infer_instance

/-- `𝓗_{k,n}(r)`. It is built from all maps `Fin r → Gen n`, so membership should be decided
through `mem_HSet` rather than by evaluating this set. -/
def HSet (n k r : ℕ) : Finset (List (Gen n)) :=
  ((Finset.univ : Finset (Fin r → Gen n)).image List.ofFn).filter (IsHWord k)

theorem mem_HSet {n k r : ℕ} (w : List (Gen n)) :
    w ∈ HSet n k r ↔ w.length = r ∧ IsHWord k w := by
  simp only [HSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨f, rfl⟩
    exact List.length_ofFn
  · rintro rfl
    exact ⟨w.get, List.ofFn_get w⟩

/-! ### A word in `𝓗_{k,n}(r)` needs `r` distinct high indices -/

theorem IsHWord.length_le {n k : ℕ} {w : List (Gen n)} (h : IsHWord k w) : w.length ≤ n - k := by
  obtain ⟨hmem, -, hnd⟩ := h
  have hnd' : (w.map fun a => (a.1.2 : ℕ)).Nodup := by
    have : (w.map fun a => (a.1.2 : ℕ)) = (w.map fun a => a.1.2).map Fin.val := by
      simp [List.map_map, Function.comp_def]
    rw [this]
    exact hnd.map Fin.val_injective
  have hsub : (w.map fun a => (a.1.2 : ℕ)) ⊆ List.range' k (n - k) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have h1 := (hmem a ha).2
    have h2 := a.1.2.isLt
    rw [List.mem_range'_1]
    omega
  have := (hnd'.subperm hsub).length_le
  simpa using this

theorem HSet_eq_empty_of_lt {n k r : ℕ} (h : n - k < r) : HSet n k r = ∅ := by
  ext w
  simp only [Finset.notMem_empty, iff_false, mem_HSet]
  rintro ⟨rfl, hw⟩
  exact absurd hw.length_le (by omega)

end FKNonneg
