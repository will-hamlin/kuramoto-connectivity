import Kuramoto.Exceptional

namespace Kuramoto.Repair

/-- A dominant coordinate on the unit circle has reciprocal magnitude at
most sqrt(2). -/
theorem dominant_coordinate (s c : ℝ) (hcircle : s^2+c^2=1) (hdom : |c| ≤ |s|) :
    0 < |s| ∧ 1 ≤ Real.sqrt 2*|s| := by
  have hsq : c^2 ≤ s^2 := by
    have hh := (sq_le_sq₀ (abs_nonneg c) (abs_nonneg s)).mpr hdom
    simpa only [sq_abs] using hh
  have hs2 : (1/2 : ℝ) ≤ s^2 := by linarith only [hsq, hcircle]
  have hsp : 0 < |s| := by
    have hsne : s ≠ 0 := by intro h; subst s; norm_num at hs2
    exact abs_pos.mpr hsne
  refine ⟨hsp, ?_⟩
  apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
  nlinarith only [hs2]

/-- Correct one coordinate pair in a box, while making the scalar sine
imbalance exactly zero and controlling the movement. -/
theorem repair_dominant_pair (a b f u s c : ℝ)
    (ha : 0 ≤ a ∧ a ≤ u) (hb : 0 ≤ b ∧ b ≤ u) (hf : |f| ≤ u)
    (hcircle : s^2+c^2=1) (hdom : |c| ≤ |s|) :
    ∃ a' b' : ℝ, (0 ≤ a' ∧ a' ≤ u) ∧ (0 ≤ b' ∧ b' ≤ u) ∧
      s*(b'-a')+c*f=0 ∧
      |a'-a|+|b'-b| ≤ Real.sqrt 2*|s*(b-a)+c*f| := by
  obtain ⟨hsp, hden⟩ := dominant_coordinate s c hcircle hdom
  have hsne : s ≠ 0 := abs_pos.mp hsp
  have hu : 0 ≤ u := le_trans ha.1 ha.2
  have htarget : |-c*f/s| ≤ u := by
    rw [abs_div, abs_mul, abs_neg]
    apply (div_le_iff₀ hsp).mpr
    calc
      |c| * |f| ≤ |s| * u := mul_le_mul hdom hf (abs_nonneg f) (abs_nonneg s)
      _ = u*|s| := by ring
  obtain ⟨a',b',ha',hb',heq,hcost⟩ :=
    Exceptional.repair_pair a b u (-c*f/s) ha hb (abs_le.mp htarget)
  refine ⟨a',b',ha',hb',?_,?_⟩
  · rw [heq]
    field_simp
    ring
  · rw [hcost]
    have hid : -c*f/s-(b-a) = -(s*(b-a)+c*f)/s := by field_simp; ring
    rw [hid, abs_div, abs_neg]
    apply (div_le_iff₀ hsp).mpr
    have hmul := mul_le_mul_of_nonneg_right hden (abs_nonneg (s*(b-a)+c*f))
    nlinarith only [hmul]

/-- Exact repair of all four ideal weights. No positivity of the angle's
sine or cosine is required; either dominant coordinate can be used. -/
theorem repair_four_weights (w₀ w₁ w₂ w₃ u s c : ℝ)
    (hw₀ : 0 ≤ w₀ ∧ w₀ ≤ u) (hw₁ : 0 ≤ w₁ ∧ w₁ ≤ u)
    (hw₂ : 0 ≤ w₂ ∧ w₂ ≤ u) (hw₃ : 0 ≤ w₃ ∧ w₃ ≤ u)
    (hcircle : s^2+c^2=1) :
    ∃ v₀ v₁ v₂ v₃ : ℝ,
      (0 ≤ v₀ ∧ v₀ ≤ u) ∧ (0 ≤ v₁ ∧ v₁ ≤ u) ∧
      (0 ≤ v₂ ∧ v₂ ≤ u) ∧ (0 ≤ v₃ ∧ v₃ ≤ u) ∧
      s*(v₂-v₀)+c*(v₁-v₃)=0 ∧
      |v₀-w₀|+|v₁-w₁|+|v₂-w₂|+|v₃-w₃|
        ≤ Real.sqrt 2*|s*(w₂-w₀)+c*(w₁-w₃)| := by
  have hf : |w₁-w₃| ≤ u := abs_le.mpr ⟨by linarith [hw₁.1,hw₃.2], by linarith [hw₁.2,hw₃.1]⟩
  have hd : |w₂-w₀| ≤ u := abs_le.mpr ⟨by linarith [hw₂.1,hw₀.2], by linarith [hw₂.2,hw₀.1]⟩
  rcases le_total |c| |s| with hdom | hdom
  · obtain ⟨a,b,ha,hb,heq,hcost⟩ := repair_dominant_pair w₀ w₂ (w₁-w₃) u s c hw₀ hw₂ hf hcircle hdom
    refine ⟨a,w₁,b,w₃,ha,hw₁,hb,hw₃,heq,?_⟩
    simpa only [sub_self, abs_zero, add_zero] using hcost
  · obtain ⟨a,b,ha,hb,heq,hcost⟩ := repair_dominant_pair w₃ w₁ (w₂-w₀) u c s hw₃ hw₁ hd (by linarith) hdom
    refine ⟨w₀,b,w₂,a,hw₀,hb,hw₂,ha,?_,?_⟩
    · linarith only [heq]
    · simpa only [sub_self, abs_zero, zero_add, add_zero, add_comm] using hcost

/-- Scaling an enlarged quarter box gives an actual quarter-box weight. -/
theorem scale_quarter_weight (w ρ : ℝ) (hρ : 0 ≤ ρ)
    (hw : 0 ≤ w ∧ w ≤ 1/4+ρ) :
    (0 ≤ w/(1+4*ρ) ∧ w/(1+4*ρ) ≤ 1/4) ∧ w/(1+4*ρ) ≤ w := by
  have hden : 0 < 1+4*ρ := by linarith
  refine ⟨⟨div_nonneg hw.1 hden.le, ?_⟩, ?_⟩
  · apply (div_le_iff₀ hden).mpr
    nlinarith only [hw.2]
  · apply (div_le_iff₀ hden).mpr
    nlinarith only [mul_nonneg hw.1 hρ]

/-- H2 in scalar form, including the initial scaling of enlarged weights.
The repair is exact for every angle, with explicit L1 movement. -/
theorem repair_expanded_weights (w₀ w₁ w₂ w₃ ρ s c : ℝ) (hρ : 0 ≤ ρ)
    (hw₀ : 0 ≤ w₀ ∧ w₀ ≤ 1/4+ρ) (hw₁ : 0 ≤ w₁ ∧ w₁ ≤ 1/4+ρ)
    (hw₂ : 0 ≤ w₂ ∧ w₂ ≤ 1/4+ρ) (hw₃ : 0 ≤ w₃ ∧ w₃ ≤ 1/4+ρ)
    (hcircle : s^2+c^2=1) :
    ∃ v₀ v₁ v₂ v₃ : ℝ,
      (0 ≤ v₀ ∧ v₀ ≤ 1/4) ∧ (0 ≤ v₁ ∧ v₁ ≤ 1/4) ∧
      (0 ≤ v₂ ∧ v₂ ≤ 1/4) ∧ (0 ≤ v₃ ∧ v₃ ≤ 1/4) ∧
      s*(v₂-v₀)+c*(v₁-v₃)=0 ∧
      |v₀-w₀|+|v₁-w₁|+|v₂-w₂|+|v₃-w₃|
        ≤ 4*ρ+Real.sqrt 2*|s*(w₂-w₀)+c*(w₁-w₃)| := by
  let D := 1+4*ρ
  have hD : 0 < D := by dsimp [D]; linarith
  have hDne : D ≠ 0 := ne_of_gt hD
  have hscale₀ := scale_quarter_weight w₀ ρ hρ hw₀
  have hscale₁ := scale_quarter_weight w₁ ρ hρ hw₁
  have hscale₂ := scale_quarter_weight w₂ ρ hρ hw₂
  have hscale₃ := scale_quarter_weight w₃ ρ hρ hw₃
  obtain ⟨v₀,v₁,v₂,v₃,hv₀,hv₁,hv₂,hv₃,hbal,hcost⟩ :=
    repair_four_weights (w₀/D) (w₁/D) (w₂/D) (w₃/D) (1/4) s c
      hscale₀.1 hscale₁.1 hscale₂.1 hscale₃.1 hcircle
  have hscaleCost : |w₀/D-w₀|+|w₁/D-w₁|+|w₂/D-w₂|+|w₃/D-w₃| ≤ 4*ρ := by
    rw [abs_of_nonpos (sub_nonpos.mpr hscale₀.2),
      abs_of_nonpos (sub_nonpos.mpr hscale₁.2),
      abs_of_nonpos (sub_nonpos.mpr hscale₂.2),
      abs_of_nonpos (sub_nonpos.mpr hscale₃.2)]
    have htotal : w₀+w₁+w₂+w₃ ≤ D := by dsimp [D]; linarith [hw₀.2, hw₁.2, hw₂.2, hw₃.2]
    calc
      _ = 4*ρ*(w₀+w₁+w₂+w₃)/D := by dsimp [D]; field_simp; ring
      _ ≤ 4*ρ := by
        apply (div_le_iff₀ hD).mpr
        exact mul_le_mul_of_nonneg_left htotal (by positivity)
  have hscaledBalance : |s*(w₂/D-w₀/D)+c*(w₁/D-w₃/D)| ≤ |s*(w₂-w₀)+c*(w₁-w₃)| := by
    have hid : s*(w₂/D-w₀/D)+c*(w₁/D-w₃/D) = (s*(w₂-w₀)+c*(w₁-w₃))/D := by ring
    rw [hid, abs_div, abs_of_pos hD]
    apply div_le_self (abs_nonneg _)
    dsimp [D]
    linarith
  have hcost' := hcost.trans (mul_le_mul_of_nonneg_left hscaledBalance (Real.sqrt_nonneg 2))
  refine ⟨v₀,v₁,v₂,v₃,hv₀,hv₁,hv₂,hv₃,hbal,?_⟩
  have ht₀ : |v₀-w₀| ≤ |v₀-w₀/D|+|w₀/D-w₀| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (v₀-w₀/D) (w₀/D-w₀)
  have ht₁ : |v₁-w₁| ≤ |v₁-w₁/D|+|w₁/D-w₁| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (v₁-w₁/D) (w₁/D-w₁)
  have ht₂ : |v₂-w₂| ≤ |v₂-w₂/D|+|w₂/D-w₂| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (v₂-w₂/D) (w₂/D-w₂)
  have ht₃ : |v₃-w₃| ≤ |v₃-w₃/D|+|w₃/D-w₃| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (v₃-w₃/D) (w₃/D-w₃)
  linarith only [ht₀, ht₁, ht₂, ht₃, hcost', hscaleCost]

end Kuramoto.Repair

