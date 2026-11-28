import Kuramoto.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.Normed.Group.AddCircle

/-! Shared angular geometry for the cluster and bulk arguments. -/

namespace Kuramoto

noncomputable def quarterPhase : Fin 4 → ℝ := ![0, Real.pi/2, Real.pi, -(Real.pi/2)]

/-- Genuine circular distance, measured in radians. -/
def NearPhase (x y r : ℝ) : Prop := dist (x : Real.Angle) (y : Real.Angle) ≤ r

theorem angle_norm_eq_abs_toReal (x : Real.Angle) : ‖x‖ = |x.toReal| := by
  have hh : ‖(x.toReal : Real.Angle)‖ = |x.toReal| := by
    apply (AddCircle.norm_coe_eq_abs_iff (2*Real.pi) (ne_of_gt Real.two_pi_pos)).mpr
    rw [abs_of_pos Real.two_pi_pos]
    have hx := Real.Angle.abs_toReal_le_pi x
    linarith
  simpa only [Real.Angle.coe_toReal] using hh

theorem nearPhase_iff_abs_toReal (x y r : ℝ) :
    NearPhase x y r ↔ |((x-y : ℝ) : Real.Angle).toReal| ≤ r := by
  unfold NearPhase
  rw [dist_eq_norm, angle_norm_eq_abs_toReal]
  rfl

theorem nearPhase_symm {x y r : ℝ} (h : NearPhase x y r) : NearPhase y x r := by
  simpa only [NearPhase, dist_comm] using h

theorem nearPhase_triangle {x y z r s : ℝ}
    (hxy : NearPhase x y r) (hyz : NearPhase y z s) : NearPhase x z (r+s) :=
  (dist_triangle (x : Real.Angle) (y : Real.Angle) (z : Real.Angle)).trans (add_le_add hxy hyz)

theorem nearPhase_mono {x y r s : ℝ} (h : NearPhase x y r) (hrs : r ≤ s) :
    NearPhase x y s := h.trans hrs

theorem nearPhase_add_right {x y r : ℝ} (h : NearPhase x y r) (c : ℝ) :
    NearPhase (x+c) (y+c) r := by
  simpa only [NearPhase, Real.Angle.coe_add, dist_add_right] using h

theorem nearPhase_of_abs_sub_le {x y r : ℝ} (h : |x-y| ≤ r) : NearPhase x y r := by
  unfold NearPhase
  rw [dist_eq_norm, ← Real.Angle.coe_sub]
  exact (show ‖((x-y : ℝ) : Real.Angle)‖ ≤ |x-y| from
    QuotientAddGroup.norm_mk_le_norm).trans h

theorem nearPhase_canonical_offset {x y r : ℝ} (h : NearPhase x y r) :
    ∃ t : ℝ, |t| ≤ r ∧ (x : Real.Angle) = ((y+t : ℝ) : Real.Angle) := by
  refine ⟨((x-y : ℝ) : Real.Angle).toReal, (nearPhase_iff_abs_toReal x y r).mp h, ?_⟩
  simp only [Real.Angle.coe_add, Real.Angle.coe_toReal, Real.Angle.coe_sub]
  abel

end Kuramoto
