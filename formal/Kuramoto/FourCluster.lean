import Kuramoto.Descent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Matrix.Notation

/-! Exact quarter-turn energy with six nonnegative inter-cluster edge masses.
The combinatorial identification of these masses for a graph is separate. -/
namespace Kuramoto

noncomputable def fourEnergy (a b c d p q : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  -a*Real.sin (x 0-x 1) - b*Real.sin (x 1-x 2) - c*Real.sin (x 2-x 3) +
  d*Real.sin (x 0-x 3) + p*Real.cos (x 0-x 2) + q*Real.cos (x 1-x 3)

def fourLine (v : Fin 4 → ℝ) (t : ℝ) : Fin 4 → ℝ := fun j => t*v j

theorem continuous_fourLine (v : Fin 4 → ℝ) : Continuous (fourLine v) := by
  apply continuous_pi
  intro j
  exact continuous_id.mul continuous_const

@[simp] theorem fourLine_zero (v : Fin 4 → ℝ) : fourLine v 0 = 0 := by
  funext j
  simp [fourLine]

theorem fourEnergy_line_min {a b c d p q : ℝ}
    (h : IsLocalMin (fourEnergy a b c d p q) 0) (v : Fin 4 → ℝ) :
    IsLocalMin (fun t => fourEnergy a b c d p q (fourLine v t)) 0 := by
  have hh : IsLocalMin (fourEnergy a b c d p q) (fourLine v 0) := by simpa using h
  exact hh.comp_continuous (continuous_fourLine v).continuousAt

theorem fourEnergy_line_deriv (a b c d p q : ℝ) (v : Fin 4 → ℝ) :
    HasDerivAt (fun t => fourEnergy a b c d p q (fourLine v t))
      (-a*(v 0-v 1)-b*(v 1-v 2)-c*(v 2-v 3)+d*(v 0-v 3)) 0 := by
  have hs (j k : Fin 4) : HasDerivAt
      (fun t : ℝ => Real.sin (t*v j-t*v k)) (v j-v k) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (v j)).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (v k))).sin
  have hc (j k : Fin 4) : HasDerivAt
      (fun t : ℝ => Real.cos (t*v j-t*v k)) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (v j)).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (v k))).cos
  simpa only [fourEnergy, fourLine, mul_zero, add_zero] using
    (((((hs 0 1).const_mul (-a)).sub ((hs 1 2).const_mul b)).sub
      ((hs 2 3).const_mul c)).add ((hs 0 3).const_mul d)).add
      ((hc 0 2).const_mul p) |>.add ((hc 1 3).const_mul q)

theorem fourEnergy_balanced {a b c d p q : ℝ}
    (h : IsLocalMin (fourEnergy a b c d p q) 0) :
    b = a ∧ c = a ∧ d = a := by
  have h0 := (fourEnergy_line_min h ![1,0,0,0]).hasDerivAt_eq_zero
    (fourEnergy_line_deriv a b c d p q ![1,0,0,0])
  have h1 := (fourEnergy_line_min h ![0,1,0,0]).hasDerivAt_eq_zero
    (fourEnergy_line_deriv a b c d p q ![0,1,0,0])
  have h2 := (fourEnergy_line_min h ![0,0,1,0]).hasDerivAt_eq_zero
    (fourEnergy_line_deriv a b c d p q ![0,0,1,0])
  simp [Fin.reduceFinMk] at h0 h1 h2
  constructor
  · linarith
  constructor <;> linarith

/-- A positive cosine mass has a strict local maximum at zero. -/
theorem cosine_mass_nonpos {p E : ℝ}
    (h : IsLocalMin (fun t : ℝ => E+p*Real.cos t) 0) : p ≤ 0 := by
  by_contra hp
  have hp : 0 < p := lt_of_not_ge hp
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff.mp h
  let t : ℝ := min r Real.pi / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htr : t < r := by dsimp [t]; linarith [min_le_left r Real.pi]
  have htp : t ≤ Real.pi := by dsimp [t]; linarith [min_le_right r Real.pi, Real.pi_pos]
  have hc : Real.cos t < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (show (0 : ℝ) ≤ 0 by norm_num) htp ht
  have he := hh (show dist t 0 < r by simpa [Real.dist_eq, abs_of_pos ht] using htr)
  simp only [Real.cos_zero, mul_one] at he
  nlinarith

theorem fourEnergy_opposites_zero {a p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : IsLocalMin (fourEnergy a a a a p q) 0) : p = 0 ∧ q = 0 := by
  have h0 := fourEnergy_line_min h ![1,0,0,0]
  have h1 := fourEnergy_line_min h ![0,1,0,0]
  have he0 : (fun t => fourEnergy a a a a p q (fourLine ![1,0,0,0] t)) =
      (fun t => q+p*Real.cos t) := by
    funext t
    simp [fourEnergy, fourLine, add_comm]
  have he1 : (fun t => fourEnergy a a a a p q (fourLine ![0,1,0,0] t)) =
      (fun t => p+q*Real.cos t) := by
    funext t
    simp [fourEnergy, fourLine, Real.sin_neg]
  rw [he0] at h0
  rw [he1] at h1
  exact ⟨le_antisymm (cosine_mass_nonpos h0) hp, le_antisymm (cosine_mass_nonpos h1) hq⟩

theorem fourEnergy_all_masses_zero {a b c d p q : ℝ}
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : IsLocalMin (fourEnergy a b c d p q) 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ p = 0 ∧ q = 0 := by
  obtain ⟨hb, hc, hd⟩ := fourEnergy_balanced h
  subst b c d
  obtain ⟨hp0, hq0⟩ := fourEnergy_opposites_zero hp hq h
  subst p q
  have hh := fourEnergy_line_min h ![1,-1,0,0]
  have he : (fun t => fourEnergy a a a a 0 0 (fourLine ![1,-1,0,0] t)) =
      (fun t => (0 : ℝ)+a*(2*Real.sin t-Real.sin (2*t))) := by
    funext t
    simp [fourEnergy, fourLine, Real.sin_neg]
    rw [show t+t = 2*t by ring]
    ring
  rw [he] at hh
  have ha0 := mass_zero_of_local_min_cubic ha hh
  simp [ha0]

end Kuramoto
