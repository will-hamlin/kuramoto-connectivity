import Kuramoto.ClusteringGeometry
import Kuramoto.ClusteringCounts
import Kuramoto.Rotation

/-! The second moment forces most of the remaining vertices near quarter turns. -/

open scoped BigOperators Classical

namespace Kuramoto

variable {V : Type*} [Fintype V]

theorem rotated_second_cosine_sum_le {θ : V → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hm : momentSquare θ 2 ≤ γ^2*(Fintype.card V : ℝ)^2) (c : ℝ) :
    (∑ u, Real.cos (2*(θ u-c))) ≤ γ*(Fintype.card V : ℝ) := by
  rw [← momentSquare_sub_const θ c 2] at hm
  unfold momentSquare at hm
  have hn : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hprod := mul_nonneg hγ hn
  nlinarith [sq_nonneg (∑ u, Real.sin (2*(θ u-c)))]

theorem remaining_quarter_defect_bound {θ : V → ℝ} {γ r w c : ℝ} (T : Finset V)
    (hγ : 0 ≤ γ) (hm : momentSquare θ 2 ≤ γ^2*(Fintype.card V : ℝ)^2)
    (hT : (1/2-2*r)*(Fintype.card V : ℝ) ≤ (T.card : ℝ))
    (hphase : ∀ x ∈ T, 1-8*w^2 ≤ Real.cos (2*(θ x-c))) :
    (∑ x ∈ Finset.univ \ T, (1+Real.cos (2*(θ x-c)))) ≤
      (4*r+γ+8*w^2)*(Fintype.card V : ℝ) := by
  have hsum := rotated_second_cosine_sum_le hγ hm c
  have hTsum : (1-8*w^2)*(T.card : ℝ) ≤ ∑ x ∈ T, Real.cos (2*(θ x-c)) := by
    have hh := Finset.sum_le_sum hphase
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using hh
  have hsplit := Finset.sum_sdiff (f := fun x => Real.cos (2*(θ x-c))) (Finset.subset_univ T)
  have hcards : ((Finset.univ \ T).card : ℝ)+(T.card : ℝ) = (Fintype.card V : ℝ) := by
    simpa using Finset.sum_sdiff (f := fun _ : V => (1 : ℝ)) (Finset.subset_univ T)
  have hTupper : (T.card : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.subset_univ T)
  have hwT := mul_le_mul_of_nonneg_left hTupper (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg w))
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  nlinarith only [hsum, hTsum, hsplit, hcards, hT, hwT]

noncomputable def farQuarterVertices (θ : V → ℝ) (c : ℝ) (R : Finset V) : Finset V :=
  R.filter (fun x => Parameters.ε^2/8 < 1+Real.cos (2*(θ x-c)))

theorem far_quarter_vertices_few {θ : V → ℝ} {c : ℝ} (R : Finset V)
    (hn : 0 < (Fintype.card V : ℝ))
    (hR : (∑ x ∈ R, (1+Real.cos (2*(θ x-c)))) ≤
      (4*Parameters.r+Parameters.γ+8*Parameters.w^2)*(Fintype.card V : ℝ)) :
    ((farQuarterVertices θ c R).card : ℝ) < (Fintype.card V : ℝ)/16 := by
  have hmarkov := card_mul_le_sum_of_lower_bound R (farQuarterVertices θ c R)
    (fun x => 1+Real.cos (2*(θ x-c))) (Parameters.ε^2/8)
    (Finset.filter_subset _ _) (fun x _ => by
      change 0 ≤ 1+Real.cos (2*(θ x-c))
      linarith [Real.neg_one_le_cos (2*(θ x-c))])
    (fun x hx => ((Finset.mem_filter.mp hx).2).le)
  have heps := Parameters.epsilon_pos
  have hmargin := Parameters.quarter_test_margin
  have hnmargin := mul_lt_mul_of_pos_right hmargin hn
  have hbound : ((farQuarterVertices θ c R).card : ℝ) ≤
      (8*(4*Parameters.r+Parameters.γ+8*Parameters.w^2)/Parameters.ε^2)*(Fintype.card V : ℝ) := by
    apply (mul_le_mul_right (sq_pos_of_pos heps)).mp
    have he : (8*(4*Parameters.r+Parameters.γ+8*Parameters.w^2)/Parameters.ε^2)*
        (Fintype.card V : ℝ)*Parameters.ε^2 =
        8*(4*Parameters.r+Parameters.γ+8*Parameters.w^2)*(Fintype.card V : ℝ) := by
      field_simp [ne_of_gt heps]
    rw [he]
    nlinarith only [hmarkov, hR]
  nlinarith only [hbound, hnmargin]

theorem near_quarter_of_not_far {θ : V → ℝ} {c : ℝ} {R : Finset V} {x : V}
    (hx : x ∈ R) (hfar : x ∉ farQuarterVertices θ c R) :
    NearPhase (θ x) (c+Real.pi/2) (Parameters.ε/2) ∨
      NearPhase (θ x) (c-Real.pi/2) (Parameters.ε/2) := by
  have hdef : 1+Real.cos (2*(θ x-c)) ≤ Parameters.ε^2/8 := by
    have hh : ¬ Parameters.ε^2/8 < 1+Real.cos (2*(θ x-c)) := by
      intro hf
      exact hfar (Finset.mem_filter.mpr ⟨hx, hf⟩)
    exact le_of_not_gt hh
  rcases near_quarter_of_defect_le Parameters.epsilon_pos.le hdef with hp | hm
  · left
    have hh := nearPhase_add_right hp c
    rw [sub_add_cancel] at hh
    simpa only [add_comm] using hh
  · right
    have hh := nearPhase_add_right hm c
    rw [sub_add_cancel] at hh
    simpa only [add_comm, sub_eq_add_neg] using hh

end Kuramoto
