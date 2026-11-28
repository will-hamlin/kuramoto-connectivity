import Kuramoto.BulkMoments
import Kuramoto.GraphWeights
import Kuramoto.Proposition

namespace Kuramoto
open scoped BigOperators Classical

def AdjQuarter (j k : Fin 4) : Prop := NextQuarter j k ∨ NextQuarter k j
instance (j k : Fin 4) : Decidable (AdjQuarter j k) := inferInstanceAs
  (Decidable (NextQuarter j k ∨ NextQuarter k j))
def oppositeQuarter : Fin 4 → Fin 4 := ![2,3,0,1]

theorem oppQuarter_iff (j k : Fin 4) : OppQuarter j k ↔ k=oppositeQuarter j := by
  fin_cases j <;> fin_cases k <;> simp [OppQuarter,NextQuarter,oppositeQuarter,Fin.reduceFinMk]

theorem adj_opp_disjoint {j k : Fin 4} (ha : AdjQuarter j k) (ho : OppQuarter j k) : False := by
  rcases ha with ha | ha
  · exact ho.2.1 ha
  · exact ho.2.2 ha

variable {V : Type*} [Fintype V]

noncomputable def adjMissingRow (G : SimpleGraph V) (B : Finset V) (label : V → Fin 4)
    (u : V) : ℝ := ∑ v ∈ B, if AdjQuarter (label u) (label v) then 1-loopWeight G u v else 0
noncomputable def oppEdgeRow (G : SimpleGraph V) (B : Finset V) (label : V → Fin 4)
    (u : V) : ℝ := ∑ v ∈ B, if OppQuarter (label u) (label v) then loopWeight G u v else 0

theorem opp_card_row (B : Finset V) (label : V → Fin 4) (u : V) :
    (∑ v ∈ B, if OppQuarter (label u) (label v) then (1 : ℝ) else 0) =
      ((clusterFiber B label (oppositeQuarter (label u))).card : ℝ) := by
  simp only [oppQuarter_iff]
  rw [← Finset.sum_filter]
  simp [clusterFiber]

/-- Exact degree subtraction B30; bookkeeping loops avoid any extra 1/n. -/
theorem adjMissingRow_le (G : SimpleGraph V) (B : Finset V) (label : V → Fin 4)
    (ρ η : ℝ) (hn : 0 < (Fintype.card V : ℝ))
    (hdeg : 3/4-η ≤ ((G.minDegree : ℝ)+1)/(Fintype.card V : ℝ))
    (hlo : ∀ j, (1/4-ρ)*(Fintype.card V : ℝ) ≤ ((clusterFiber B label j).card : ℝ))
    (u : V) :
    adjMissingRow G B label u ≤ (η+ρ)*(Fintype.card V : ℝ)+oppEdgeRow G B label u := by
  have hmiss (v : V) : 0 ≤ 1-loopWeight G u v := sub_nonneg.mpr (loopWeight_le_one G u v)
  have hpoint (v : V) :
      (if AdjQuarter (label u) (label v) then 1-loopWeight G u v else 0) +
      (if OppQuarter (label u) (label v) then 1-loopWeight G u v else 0) ≤ 1-loopWeight G u v := by
    by_cases ha : AdjQuarter (label u) (label v)
    · have ho : ¬OppQuarter (label u) (label v) := fun ho => adj_opp_disjoint ha ho
      simp [ha,ho]
    · by_cases ho : OppQuarter (label u) (label v) <;> simp [ha,ho,hmiss v]
  have hsum := Finset.sum_le_sum (fun v (_ : v ∈ B) => hpoint v)
  have hsub : (∑ v ∈ B, (1-loopWeight G u v)) ≤ ∑ v, (1-loopWeight G u v) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun v _ _ => hmiss v)
  have hcomp := complement_degree_le_of_internal_connectivity G hn hdeg u
  rw [← sum_one_sub_loopWeight] at hcomp
  have hopp : (∑ v ∈ B, if OppQuarter (label u) (label v) then 1-loopWeight G u v else 0) =
      ((clusterFiber B label (oppositeQuarter (label u))).card : ℝ)-oppEdgeRow G B label u := by
    rw [← opp_card_row B label u]
    simp only [oppEdgeRow,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    split <;> simp_all
  simp only [Finset.sum_add_distrib] at hsum
  rw [hopp] at hsum
  change adjMissingRow G B label u + _ ≤ _ at hsum
  linarith [hlo (oppositeQuarter (label u))]

/-- The two ends of each one-orientation adjacent pair supply one row incidence each. -/
theorem adjacent_endpoint_sum (G : SimpleGraph V) (B : Finset V) (label : V → Fin 4)
    (t : V → ℝ) :
    nextSum B label (fun u v => (1-loopWeight G u v)*(t u^2+t v^2)) =
      ∑ u ∈ B, t u^2*adjMissingRow G B label u := by
  have hsplit : nextSum B label (fun u v => (1-loopWeight G u v)*(t u^2+t v^2)) =
      nextSum B label (fun u v => (1-loopWeight G u v)*t u^2) +
      nextSum B label (fun u v => (1-loopWeight G u v)*t v^2) := by
    simp only [nextSum,pairSum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    split <;> simp_all [mul_add]
  rw [hsplit]
  unfold nextSum
  rw [← pairSum_swap B (fun u v => if NextQuarter (label u) (label v)
      then (1-loopWeight G u v)*t v^2 else 0)]
  simp only [pairSum,adjMissingRow,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  rw [loopWeight_symm G v u]
  by_cases ha : NextQuarter (label u) (label v)
  · have hb := next_quarter_asymm ha
    simp [ha,hb,AdjQuarter]
    ring
  · by_cases hb : NextQuarter (label v) (label u) <;> simp [ha,hb,AdjQuarter] <;> ring

/-- Manuscript B31, with explicit graph/cluster assumptions and actual finite sums. -/
theorem missing_adjacent_bound (G : SimpleGraph V) (B : Finset V) (label : V → Fin 4)
    (t : V → ℝ) (ρ η K : ℝ) (hn : 0 < (Fintype.card V : ℝ))
    (hdeg : 3/4-η ≤ ((G.minDegree : ℝ)+1)/(Fintype.card V : ℝ))
    (hlo : ∀ j, (1/4-ρ)*(Fintype.card V : ℝ) ≤ ((clusterFiber B label j).card : ℝ))
    (ht : ∀ u ∈ B, t u^2 ≤ K^2) :
    nextSum B label (fun u v => (1-loopWeight G u v)*(t u-t v)^2) ≤
      2*(η+ρ)*(Fintype.card V : ℝ)*(∑ u ∈ B, t u^2) +
      2*K^2*oppSum B label (loopWeight G) := by
  have hpoint (u v : V) : (1-loopWeight G u v)*(t u-t v)^2 ≤
      2*((1-loopWeight G u v)*(t u^2+t v^2)) := by
    have hh := mul_le_mul_of_nonneg_left
      (show (t u-t v)^2 ≤ 2*(t u^2+t v^2) by nlinarith [sq_nonneg (t u+t v)])
      (sub_nonneg.mpr (loopWeight_le_one G u v))
    nlinarith only [hh]
  have hfirst : nextSum B label (fun u v => (1-loopWeight G u v)*(t u-t v)^2) ≤
      2*nextSum B label (fun u v => (1-loopWeight G u v)*(t u^2+t v^2)) := by
    simp only [nextSum,pairSum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u hu
    apply Finset.sum_le_sum
    intro v hv
    split
    · exact hpoint u v
    · simp
  rw [adjacent_endpoint_sum] at hfirst
  have hrow (u : V) (hu : u ∈ B) : t u^2*adjMissingRow G B label u ≤
      (η+ρ)*(Fintype.card V : ℝ)*t u^2 + K^2*oppEdgeRow G B label u := by
    have hw := adjMissingRow_le G B label ρ η hn hdeg hlo u
    have hh := mul_le_mul_of_nonneg_left hw (sq_nonneg (t u))
    have hnonneg : 0 ≤ oppEdgeRow G B label u := by
      apply Finset.sum_nonneg
      intro v hv
      split
      · exact loopWeight_nonneg _ _ _
      · exact le_rfl
    have hk := mul_le_mul_of_nonneg_right (ht u hu) hnonneg
    nlinarith only [hh,hk]
  have hsum := Finset.sum_le_sum hrow
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  have hO : (∑ u ∈ B, oppEdgeRow G B label u) = oppSum B label (loopWeight G) := rfl
  rw [hO] at hsum
  linarith

end Kuramoto
