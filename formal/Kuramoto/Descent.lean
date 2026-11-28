import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The actual cubic obstruction, including the local-minimum quantifier.
The graph-to-scalar energy identity is a separate, still required step. -/
namespace Kuramoto

theorem cubic_energy_identity (m t : ℝ) :
    m * (2 * Real.sin t - Real.sin (2*t)) =
      2*m*Real.sin t*(1-Real.cos t) := by
  rw [Real.sin_two_mul]
  ring

theorem cubic_energy_negative {m t : ℝ} (hm : 0 < m)
    (ht : -Real.pi < t) (ht0 : t < 0) :
    2*m*Real.sin t*(1-Real.cos t) < 0 := by
  have hs := Real.sin_neg_of_neg_of_neg_pi_lt ht0 ht
  have hc : Real.cos t < 1 := by
    have hh := Real.cos_lt_cos_of_nonneg_of_le_pi
      (x := 0) (y := -t) (by norm_num) (by linarith) (by linarith)
    simpa only [Real.cos_zero, Real.cos_neg] using hh
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hs)
    (sub_pos.mpr hc)

theorem not_local_min_cubic {m E : ℝ} (hm : 0 < m) :
    ¬ IsLocalMin (fun t : ℝ => E + 2*m*Real.sin t*(1-Real.cos t)) 0 := by
  intro h
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff.mp h
  let a : ℝ := min r Real.pi / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have har : a < r := by dsimp [a]; linarith [min_le_left r Real.pi]
  have hap : a < Real.pi := by
    dsimp [a]; linarith [min_le_right r Real.pi, Real.pi_pos]
  have he := hh (show dist (-a) 0 < r by simpa [Real.dist_eq, abs_of_pos ha] using har)
  have hn := cubic_energy_negative hm (show -Real.pi < -a by linarith)
    (show -a < 0 by linarith)
  simp only [Real.sin_zero, mul_zero, zero_mul, add_zero] at he
  linarith

theorem mass_zero_of_local_min_cubic {m E : ℝ} (hm : 0 ≤ m)
    (h : IsLocalMin (fun t : ℝ => E + m*(2*Real.sin t-Real.sin (2*t))) 0) :
    m = 0 := by
  by_contra hne
  have hp : 0 < m := lt_of_le_of_ne hm (Ne.symm hne)
  apply not_local_min_cubic hp
  simpa only [cubic_energy_identity] using h

end Kuramoto
