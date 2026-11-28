import Kuramoto.QuarterGraph
import Kuramoto.ClusterData
import Kuramoto.Rotation

namespace Kuramoto
open scoped BigOperators Classical

variable {V : Type*} [Fintype V]

theorem energy_eq_of_phase_eq (G : SimpleGraph V) {θ φ : V → ℝ}
    (h : ∀ v, (θ v : Real.Angle) = (φ v : Real.Angle)) : energy G θ = energy G φ := by
  unfold energy
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  by_cases he : G.Adj u v
  · simp only [he,if_true]
    have hh := congrArg Real.Angle.cos (congrArg₂ (fun a b : Real.Angle => a-b) (h u) (h v))
    simpa only [← Real.Angle.coe_sub,Real.Angle.cos_coe] using hh
  · simp [he]

/-- Local minimality is invariant under vertexwise changes of real representatives. -/
theorem localMin_of_phase_eq {G : SimpleGraph V} {θ φ : V → ℝ}
    (h : ∀ v, (θ v : Real.Angle) = (φ v : Real.Angle))
    (hm : IsLocalMin (energy G) θ) : IsLocalMin (energy G) φ := by
  let T : (V → ℝ) → (V → ℝ) := fun ψ v => ψ v+(θ v-φ v)
  have hc : Continuous T := by
    apply continuous_pi
    intro v
    exact (continuous_apply v).add continuous_const
  have hT : T φ = θ := by funext v; dsimp [T]; ring
  have hbase : IsLocalMin (energy G) (T φ) := hT.symm ▸ hm
  have he (ψ : V → ℝ) : energy G (T ψ) = energy G ψ := by
    apply energy_eq_of_phase_eq G
    intro v
    simp [T,Real.Angle.coe_add,Real.Angle.coe_sub,h v]
  have hh := hbase.comp_continuous hc.continuousAt
  simpa only [Function.comp_def,he] using hh

/-- The terminal graph contradiction after the quadratic test forces zero error.
Every hypothesis here is an actual graph/cluster quantity. -/
theorem exact_cluster_contradiction {G : SimpleGraph V} {θ : V → ℝ}
    {d : ClusterData V} {h ρ α β η : ℝ}
    (H : Clustered d θ h ρ α β) (hn : 0 < (Fintype.card V : ℝ))
    (hm : IsLocalMin (energy G) θ)
    (hdeg : 3/4-η ≤ ((G.minDegree : ℝ)+1)/(Fintype.card V : ℝ))
    (hgap : 1/4+ρ < 3/4-η)
    (hX : d.exceptional.card = 0)
    (hvar : (∑ v ∈ d.bulk, d.deviation v^2) = 0) : False := by
  have hbulk (v : V) : v ∈ d.bulk := by
    by_contra hv
    have hx : v ∈ d.exceptional := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,hv⟩
    have he : d.exceptional = ∅ := Finset.card_eq_zero.mp hX
    simpa [he] using hx
  have ht (v : V) : d.deviation v = 0 := by
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun u (_ : u ∈ d.bulk) => sq_nonneg (d.deviation u))).mp hvar
    exact sq_eq_zero_iff.mp (hh v (hbulk v))
  have hoff (v : V) : d.offset v = d.meanOffset := by
    have hh := ht v
    exact sub_eq_zero.mp hh
  have hphase (v : V) : ((θ v-d.meanOffset : ℝ) : Real.Angle) =
      (quarterLift d.label 0 v : Real.Angle) := by
    have hh := H.phase_eq v (hbulk v)
    rw [hoff] at hh
    simp only [Real.Angle.coe_sub,hh,Real.Angle.coe_add,add_sub_cancel_right,
      quarterLift,Pi.zero_apply,add_zero]
  have hquarter : IsLocalMin (energy G) (quarterLift d.label 0) :=
    localMin_of_phase_eq hphase (localMin_sub_const hm d.meanOffset)
  letI : Nonempty V := Fintype.card_pos_iff.mp (by exact_mod_cast hn)
  let u : V := Classical.choice (inferInstance : Nonempty V)
  have hsub : insert u (G.neighborFinset u) ⊆ d.cluster (d.label u) := by
    intro v hv
    apply Finset.mem_filter.mpr
    refine ⟨hbulk v,?_⟩
    rcases Finset.mem_insert.mp hv with he | he
    · subst v; rfl
    · exact (localMin_quarter_edges_same hquarter (G.mem_neighborFinset u v |>.mp he)).symm
  have hcard : G.degree u+1 ≤ (d.cluster (d.label u)).card := by
    have hh := Finset.card_le_card hsub
    simpa [Finset.card_insert_of_not_mem (show u ∉ G.neighborFinset u by simp),
      SimpleGraph.card_neighborFinset_eq_degree] using hh
  have hmin : (G.minDegree : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast G.minDegree_le_degree u
  have hcard' : (G.degree u : ℝ)+1 ≤ ((d.cluster (d.label u)).card : ℝ) := by exact_mod_cast hcard
  have hupper := H.cluster_upper (d.label u)
  have hd := (le_div_iff₀ hn).mp hdeg
  have hstrict := mul_lt_mul_of_pos_right hgap hn
  linarith

end Kuramoto
