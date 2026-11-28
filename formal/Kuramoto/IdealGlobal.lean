import Kuramoto.Exceptional
import Kuramoto.PhaseGeometry

namespace Kuramoto.Exceptional

/-- Sign changes of the two real coordinates reduce all four sectors to
the positive quadrant without choosing a branch of the angle. -/
theorem ideal_all_signs (w₀ w₁ w₂ w₃ s c h : ℝ)
    (hh : 0 < h) (hhmax : h ≤ 1/4)
    (hw₀ : 0 ≤ w₀ ∧ w₀ ≤ 1/4) (hw₁ : 0 ≤ w₁ ∧ w₁ ≤ 1/4)
    (hw₂ : 0 ≤ w₂ ∧ w₂ ≤ 1/4) (hw₃ : 0 ≤ w₃ ∧ w₃ ≤ 1/4)
    (hQ : 23/32 ≤ w₀+w₁+w₂+w₃)
    (hs : h/4 ≤ |s|) (hc : h/4 ≤ |c|) (hcircle : s^2+c^2=1)
    (hbalance : (w₀-w₂)*s = (w₁-w₃)*c) :
    ∃ x y : ℝ, x^2+y^2=1 ∧ fourPointCost w₀ w₁ w₂ w₃ s c x y ≤ -h^2/320000 := by
  rcases le_total 0 s with hsn | hsn <;> rcases le_total 0 c with hcn | hcn
  · exact ideal_quadrant w₀ w₁ w₂ w₃ s c h hh hhmax hw₀ hw₁ hw₂ hw₃ hQ
      (by simpa only [abs_of_nonneg hsn] using hs) (by simpa only [abs_of_nonneg hcn] using hc)
      hcircle hbalance
  · obtain ⟨x,y,hunit,hcost⟩ := ideal_quadrant w₂ w₁ w₀ w₃ s (-c) h hh hhmax hw₂ hw₁ hw₀ hw₃
      (by linarith only [hQ]) (by simpa only [abs_of_nonneg hsn] using hs)
      (by simpa only [abs_of_nonpos hcn] using hc) (by nlinarith only [hcircle]) (by nlinarith only [hbalance])
    refine ⟨-x,y,by nlinarith only [hunit],?_⟩
    have hid : fourPointCost w₀ w₁ w₂ w₃ s c (-x) y = fourPointCost w₂ w₁ w₀ w₃ s (-c) x y := by
      unfold fourPointCost; ring
    rwa [hid]
  · obtain ⟨x,y,hunit,hcost⟩ := ideal_quadrant w₀ w₃ w₂ w₁ (-s) c h hh hhmax hw₀ hw₃ hw₂ hw₁
      (by linarith only [hQ]) (by simpa only [abs_of_nonpos hsn] using hs)
      (by simpa only [abs_of_nonneg hcn] using hc) (by nlinarith only [hcircle]) (by nlinarith only [hbalance])
    refine ⟨x,-y,by nlinarith only [hunit],?_⟩
    have hid : fourPointCost w₀ w₁ w₂ w₃ s c x (-y) = fourPointCost w₀ w₃ w₂ w₁ (-s) c x y := by
      unfold fourPointCost; ring
    rwa [hid]
  · obtain ⟨x,y,hunit,hcost⟩ := ideal_quadrant w₂ w₃ w₀ w₁ (-s) (-c) h hh hhmax hw₂ hw₃ hw₀ hw₁
      (by linarith only [hQ]) (by simpa only [abs_of_nonpos hsn] using hs)
      (by simpa only [abs_of_nonpos hcn] using hc) (by nlinarith only [hcircle]) (by nlinarith only [hbalance])
    refine ⟨-x,-y,by nlinarith only [hunit],?_⟩
    have hid : fourPointCost w₀ w₁ w₂ w₃ s c (-x) (-y) = fourPointCost w₂ w₃ w₀ w₁ (-s) (-c) x y := by
      unfold fourPointCost; ring
    rwa [hid]

/-- Distance from both zeros of sine gives an explicit absolute sine bound. -/
theorem abs_sin_lower_of_far (φ h : ℝ)
    (hzero : ¬ NearPhase φ 0 (h/2)) (hpi : ¬ NearPhase φ Real.pi (h/2)) :
    h/4 ≤ |Real.sin φ| := by
  let q := (φ : Real.Angle).toReal
  have hq : (q : Real.Angle) = (φ : Real.Angle) := Real.Angle.coe_toReal _
  have hqmax : |q| ≤ Real.pi := Real.Angle.abs_toReal_le_pi _
  have hzero' : h/2 ≤ |q| := by
    by_contra hn
    have hh : NearPhase q 0 (h/2) := nearPhase_of_abs_sub_le (by simpa only [sub_zero] using (le_of_lt (lt_of_not_ge hn)))
    exact hzero (by simpa only [NearPhase, hq] using hh)
  have hnearpi : NearPhase φ Real.pi (Real.pi-|q|) := by
    rcases le_total 0 q with hqn | hqn
    · have hreal : |q-Real.pi| ≤ Real.pi-|q| := by
        rw [abs_of_nonneg hqn, abs_of_nonpos (by linarith [(abs_le.mp hqmax).2])]
        linarith
      have hh := nearPhase_of_abs_sub_le hreal
      simpa only [NearPhase, hq] using hh
    · have hreal : |q-(-Real.pi)| ≤ Real.pi-|q| := by
        rw [abs_of_nonpos hqn, abs_of_nonneg (by linarith [(abs_le.mp hqmax).1])]
        linarith
      have hh := nearPhase_of_abs_sub_le hreal
      simpa only [NearPhase, hq, Real.Angle.coe_neg, Real.Angle.neg_coe_pi] using hh
  have hpigap : h/2 ≤ Real.pi-|q| := by
    by_contra hn
    exact hpi (nearPhase_mono hnearpi (le_of_lt (lt_of_not_ge hn)))
  have hsabs : |Real.sin q| = Real.sin |q| := by
    rcases le_total 0 q with hqn | hqn
    · rw [abs_of_nonneg hqn, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hqn (le_trans (le_abs_self q) hqmax))]
    · rw [abs_of_nonpos hqn, Real.sin_neg,
        abs_of_nonpos (Real.sin_nonpos_of_nonnpos_of_neg_pi_le hqn (abs_le.mp hqmax).1)]
  have hsin : h/4 ≤ Real.sin |q| := by
    by_cases hhalf : |q| ≤ Real.pi/2
    · have hh := sin_ge_half |q| (abs_nonneg q) hhalf
      linarith only [hh, hzero']
    · have hh := sin_ge_half (Real.pi-|q|) (by linarith) (by linarith)
      rw [Real.sin_pi_sub] at hh
      linarith only [hh, hpigap]
  have hsinq : Real.sin q = Real.sin φ := (Real.Angle.sin_toReal _).trans (Real.Angle.sin_coe φ)
  rwa [← hsabs, hsinq] at hsin

/-- The cosine estimate follows by a quarter-turn translation. -/
theorem abs_cos_lower_of_far (φ h : ℝ)
    (hplus : ¬ NearPhase φ (Real.pi/2) (h/2))
    (hminus : ¬ NearPhase φ (-(Real.pi/2)) (h/2)) :
    h/4 ≤ |Real.cos φ| := by
  have hz : ¬ NearPhase (φ-Real.pi/2) 0 (h/2) := by
    intro hn
    have hh := nearPhase_add_right hn (Real.pi/2)
    apply hplus
    convert hh using 1 <;> ring
  have hp : ¬ NearPhase (φ-Real.pi/2) Real.pi (h/2) := by
    intro hn
    have hh := nearPhase_add_right hn (Real.pi/2)
    have hperiod : ((Real.pi+Real.pi/2 : ℝ) : Real.Angle) = ((-(Real.pi/2) : ℝ) : Real.Angle) := by
      apply Real.Angle.angle_eq_iff_two_pi_dvd_sub.mpr
      refine ⟨1, ?_⟩
      norm_num
      ring
    apply hminus
    simpa only [NearPhase, sub_add_cancel, hperiod] using hh
  have hh := abs_sin_lower_of_far (φ-Real.pi/2) h hz hp
  simpa only [Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two,
    mul_zero, zero_sub, mul_one, abs_neg] using hh

/-- The ideal inequality G for genuine circular separation from all four
quarter phases, with no sector assumption. -/
theorem ideal_circular (w₀ w₁ w₂ w₃ φ h : ℝ)
    (hh : 0 < h) (hhmax : h ≤ 1/4)
    (hw₀ : 0 ≤ w₀ ∧ w₀ ≤ 1/4) (hw₁ : 0 ≤ w₁ ∧ w₁ ≤ 1/4)
    (hw₂ : 0 ≤ w₂ ∧ w₂ ≤ 1/4) (hw₃ : 0 ≤ w₃ ∧ w₃ ≤ 1/4)
    (hQ : 23/32 ≤ w₀+w₁+w₂+w₃)
    (hfar : ∀ j : Fin 4, ¬ NearPhase φ (quarterPhase j) (h/2))
    (hbalance : (w₀-w₂)*Real.sin φ = (w₁-w₃)*Real.cos φ) :
    ∃ x y : ℝ, x^2+y^2=1 ∧
      fourPointCost w₀ w₁ w₂ w₃ (Real.sin φ) (Real.cos φ) x y ≤ -h^2/320000 := by
  have hs := abs_sin_lower_of_far φ h (by simpa [quarterPhase] using hfar 0)
    (by simpa [quarterPhase] using hfar 2)
  have hc := abs_cos_lower_of_far φ h (by simpa [quarterPhase] using hfar 1)
    (by simpa [quarterPhase] using hfar 3)
  exact ideal_all_signs w₀ w₁ w₂ w₃ (Real.sin φ) (Real.cos φ) h hh hhmax hw₀ hw₁ hw₂ hw₃ hQ hs hc
    (Real.sin_sq_add_cos_sq φ) hbalance

/-- Centering offsets loses at most half the exclusion radius. -/
theorem shift_preserves_far (θ m h : ℝ) (hm : |m| ≤ h/2)
    (hfar : ∀ j : Fin 4, ¬ NearPhase θ (quarterPhase j) h) :
    ∀ j : Fin 4, ¬ NearPhase (θ-m) (quarterPhase j) (h/2) := by
  intro j hn
  have hshift : NearPhase θ (θ-m) (h/2) := nearPhase_of_abs_sub_le (by simpa only [sub_sub_cancel] using hm)
  apply hfar j
  have hh := nearPhase_triangle hshift hn
  simpa only [add_halves] using hh

end Kuramoto.Exceptional

