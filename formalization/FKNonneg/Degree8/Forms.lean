import FKNonneg.Rep.Action
import FKNonneg.Basic.Data

/-!
# The linear forms `φ_i` and `ψ`

The linear forms `φ_i(z) = ⟨u_i · z, u_i g⟩` (`Deg8.phi`) and `ψ = φ_1 + φ_2 + φ_3 + φ_4 - φ_0`
(`Deg8.psi`) on `E_8` of §3, and the pairs of values whose order `σ_i` reverses, used in the proof
of Proposition 3.4.
-/

namespace FKNonneg

/-! ### The forms `φ_i` and `ψ`, and the pairs reversed by `σ_i` -/

namespace Deg8
/-- `φ_i(z) = ⟨u_i · z, u_i g⟩`. -/
noncomputable def phi (R : Type*) [CommRing R] (i : Fin 5) : FKAlg R 8 →ₗ[R] R :=
  coeffForm R (u i) (u i * g)

/-- `ψ = φ_1 + φ_2 + φ_3 + φ_4 - φ_0`. -/
noncomputable def psi (R : Type*) [CommRing R] : FKAlg R 8 →ₗ[R] R :=
  phi R 1 + phi R 2 + phi R 3 + phi R 4 - phi R 0

theorem phi_mono (R : Type*) [CommRing R] (i : Fin 5) (w : List (Gen 8)) :
    phi R i (FKAlg.mono R w) = if actWord (u i) w = some (u i * g) then 1 else 0 :=
  coeffForm_mono R (u i) (u i * g) w

/-- Proof of Proposition 3.4: the pairs `α < β` with `σ_i(α) > σ_i(β)` are `{7,8}`, `{1,2}` and
`{6,7}` for `i = 1, 2, 3`, and `{2,5}, {3,5}, {4,5}, {3,6}, {4,6}` for `i = 4` (0-based in the
statement; there are none for `i = 0`). -/
theorem sigma_reversed :
    (List.finRange 5).map (fun i => (Finset.univ.filter fun p : Fin 8 × Fin 8 =>
        p.1 < p.2 ∧ sigma i p.2 < sigma i p.1)) =
      [∅, {(6, 7)}, {(0, 1)}, {(5, 6)}, {(1, 4), (2, 4), (3, 4), (2, 5), (3, 5)}] := by decide
end Deg8

end FKNonneg
