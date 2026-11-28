import Kuramoto.PhaseGeometry

/-! The exact cluster data consumed by the bulk and exceptional estimates.
This file defines the data and predicates. Existence is a separate theorem.
-/

open scoped BigOperators Classical

namespace Kuramoto

structure ClusterData (V : Type*) where
  bulk : Finset V
  label : V → Fin 4
  offset : V → ℝ

namespace ClusterData

variable {V : Type*} [Fintype V]

noncomputable def cluster (d : ClusterData V) (j : Fin 4) : Finset V :=
  d.bulk.filter (fun v => d.label v = j)

noncomputable def meanOffset (d : ClusterData V) : ℝ :=
  (∑ v ∈ d.bulk, d.offset v)/(d.bulk.card : ℝ)

noncomputable def deviation (d : ClusterData V) (v : V) : ℝ := d.offset v-d.meanOffset

noncomputable def exceptional (d : ClusterData V) : Finset V := Finset.univ \ d.bulk

noncomputable def actualExceptionalFraction (d : ClusterData V) : ℝ :=
  (d.exceptional.card : ℝ)/(Fintype.card V : ℝ)

@[simp] theorem mem_cluster (d : ClusterData V) (v : V) (j : Fin 4) :
    v ∈ d.cluster j ↔ v ∈ d.bulk ∧ d.label v = j := Finset.mem_filter

theorem cluster_subset_bulk (d : ClusterData V) (j : Fin 4) : d.cluster j ⊆ d.bulk :=
  Finset.filter_subset _ _

theorem clusters_disjoint (d : ClusterData V) {j k : Fin 4} (hjk : j ≠ k) :
    Disjoint (d.cluster j) (d.cluster k) := by
  apply Finset.disjoint_left.mpr
  intro v hvj hvk
  exact hjk (((d.mem_cluster v j).mp hvj).2.symm.trans ((d.mem_cluster v k).mp hvk).2)

theorem sum_cluster_sum (d : ClusterData V) (f : V → ℝ) :
    (∑ j : Fin 4, ∑ v ∈ d.cluster j, f v) = ∑ v ∈ d.bulk, f v := by
  simp only [cluster, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem sum_cluster_card (d : ClusterData V) :
    (∑ j : Fin 4, ((d.cluster j).card : ℝ)) = (d.bulk.card : ℝ) := by
  simpa using d.sum_cluster_sum (fun _ => (1 : ℝ))

theorem sum_bulk_add_exceptional (d : ClusterData V) (f : V → ℝ) :
    (∑ v ∈ d.bulk, f v) + (∑ v ∈ d.exceptional, f v) = ∑ v, f v := by
  have hh := Finset.sum_sdiff (f := f) (Finset.subset_univ d.bulk)
  dsimp [exceptional]
  linarith

theorem bulk_card_add_exceptional_card (d : ClusterData V) :
    (d.bulk.card : ℝ)+(d.exceptional.card : ℝ) = (Fintype.card V : ℝ) := by
  simpa using d.sum_bulk_add_exceptional (fun _ => (1 : ℝ))

theorem sum_deviation_eq_zero (d : ClusterData V) :
    (∑ v ∈ d.bulk, d.deviation v) = 0 := by
  by_cases hb : d.bulk = ∅
  · simp [hb]
  · have hc : (d.bulk.card : ℝ) ≠ 0 := by
      exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hb)
    simp only [deviation, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      meanOffset]
    field_simp
    <;> ring

end ClusterData

/-- Saturated four-arc clustering after rotating the center to zero. -/
structure Clustered {V : Type*} [Fintype V]
    (d : ClusterData V) (θ : V → ℝ) (h ρ α β : ℝ) : Prop where
  phase_eq : ∀ v ∈ d.bulk,
    (θ v : Real.Angle) = ((quarterPhase (d.label v)+d.offset v : ℝ) : Real.Angle)
  offset_bound : ∀ v ∈ d.bulk, |d.offset v| ≤ h
  cluster_lower : ∀ j, (1/4-ρ)*(Fintype.card V : ℝ) ≤ (d.cluster j).card
  cluster_upper : ∀ j, ((d.cluster j).card : ℝ) ≤ (1/4+ρ)*(Fintype.card V : ℝ)
  mean_bound : |d.meanOffset| ≤ α/2
  deviation_bound : (∑ v ∈ d.bulk, |d.deviation v|) ≤ α*(d.bulk.card : ℝ)
  exceptional_bound : (d.exceptional.card : ℝ) ≤ β*(Fintype.card V : ℝ)
  saturated : ∀ v, v ∉ d.bulk → ∀ j, ¬ NearPhase (θ v) (quarterPhase j) h

namespace Clustered

variable {V : Type*} [Fintype V] {d : ClusterData V} {θ : V → ℝ} {h ρ α β : ℝ}

theorem actual_exceptional_fraction_le (H : Clustered d θ h ρ α β)
    (hn : 0 < (Fintype.card V : ℝ)) : d.actualExceptionalFraction ≤ β := by
  exact (div_le_iff₀ hn).mpr H.exceptional_bound

theorem with_actual_exceptional_fraction (H : Clustered d θ h ρ α β)
    (hn : 0 < (Fintype.card V : ℝ)) :
    Clustered d θ h ρ α d.actualExceptionalFraction := by
  refine { H with exceptional_bound := ?_ }
  dsimp [ClusterData.actualExceptionalFraction]
  rw [div_mul_cancel₀ _ (ne_of_gt hn)]

end Clustered

end Kuramoto
