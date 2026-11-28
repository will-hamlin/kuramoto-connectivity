import Kuramoto.BulkSums
import Mathlib.Algebra.BigOperators.Fin

namespace Kuramoto
open scoped BigOperators

noncomputable def clusterFiber {V : Type*} (B : Finset V) (label : V → Fin 4) (j : Fin 4) : Finset V :=
  B.filter (fun v => label v=j)

theorem sum_cluster_fibers {V : Type*} (B : Finset V) (label : V → Fin 4) (f : V → ℝ) :
    (∑ j, ∑ v ∈ clusterFiber B label j, f v) = ∑ v ∈ B, f v :=
  Finset.sum_fiberwise B label f

theorem pairSum_fibers {V : Type*} (B : Finset V) (label : V → Fin 4) (f : V → V → ℝ) :
    pairSum B f = ∑ j, ∑ k, ∑ u ∈ clusterFiber B label j,
      ∑ v ∈ clusterFiber B label k, f u v := by
  unfold pairSum
  rw [← sum_cluster_fibers B label (fun u => ∑ v ∈ B, f u v)]
  apply Finset.sum_congr rfl
  intro j hj
  calc
    (∑ u ∈ clusterFiber B label j, ∑ v ∈ B, f u v) =
        ∑ u ∈ clusterFiber B label j, ∑ k, ∑ v ∈ clusterFiber B label k, f u v := by
      apply Finset.sum_congr rfl
      intro u hu
      exact (sum_cluster_fibers B label (f u)).symm
    _ = _ := Finset.sum_comm

theorem cross_fiber_predicate {V : Type*} (B : Finset V) (label : V → Fin 4)
    (P : Fin 4 → Fin 4 → Prop) [DecidableRel P] (f : V → V → ℝ) (j k : Fin 4) :
    (∑ u ∈ clusterFiber B label j, ∑ v ∈ clusterFiber B label k,
      if P (label u) (label v) then f u v else 0) =
      if P j k then (∑ u ∈ clusterFiber B label j, ∑ v ∈ clusterFiber B label k, f u v) else 0 := by
  calc
    _ = ∑ u ∈ clusterFiber B label j, ∑ v ∈ clusterFiber B label k,
        if P j k then f u v else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro v hv
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      rw [hu',hv']
    _ = _ := by by_cases h : P j k <;> simp [h]

theorem sameSum_fibers {V : Type*} (B : Finset V) (label : V → Fin 4) (f : V → V → ℝ) :
    sameSum B label f = ∑ j, ∑ u ∈ clusterFiber B label j,
      ∑ v ∈ clusterFiber B label j, f u v := by
  unfold sameSum
  rw [pairSum_fibers B label]
  simp_rw [cross_fiber_predicate B label Eq f]
  simp

theorem nextSum_fibers {V : Type*} (B : Finset V) (label : V → Fin 4) (f : V → V → ℝ) :
    nextSum B label f =
      (∑ u ∈ clusterFiber B label 0, ∑ v ∈ clusterFiber B label 1, f u v) +
      (∑ u ∈ clusterFiber B label 1, ∑ v ∈ clusterFiber B label 2, f u v) +
      (∑ u ∈ clusterFiber B label 2, ∑ v ∈ clusterFiber B label 3, f u v) +
      (∑ u ∈ clusterFiber B label 3, ∑ v ∈ clusterFiber B label 0, f u v) := by
  unfold nextSum
  rw [pairSum_fibers B label]
  simp_rw [cross_fiber_predicate B label NextQuarter f]
  simp [Fin.sum_univ_succ,NextQuarter,Fin.reduceFinMk]
  ring

theorem same_square_moments {V : Type*} (B : Finset V) (label : V → Fin 4) (t : V → ℝ) :
    sameSum B label (fun u v => (t u-t v)^2) =
      ∑ j, (2*(clusterFiber B label j).card * (∑ u ∈ clusterFiber B label j, t u^2) -
        2*(∑ u ∈ clusterFiber B label j, t u)^2) := by
  rw [sameSum_fibers]
  apply Finset.sum_congr rfl
  intro j hj
  rw [cross_square_difference]
  ring

theorem next_square_moments {V : Type*} (B : Finset V) (label : V → Fin 4) (t : V → ℝ) :
    nextSum B label (fun u v => (t u-t v)^2) =
      let m := fun j => ((clusterFiber B label j).card : ℝ)
      let S := fun j => ∑ u ∈ clusterFiber B label j, t u^2
      let T := fun j => ∑ u ∈ clusterFiber B label j, t u
      (m 1+m 3)*S 0+(m 0+m 2)*S 1+(m 1+m 3)*S 2+(m 2+m 0)*S 3 -
        2*(T 0*T 1+T 1*T 2+T 2*T 3+T 3*T 0) := by
  rw [nextSum_fibers]
  simp_rw [cross_square_difference]
  ring

/-- Manuscript B28, with exact finite sums and centered offsets. -/
theorem bulk_unweighted_coercivity {V : Type*} (B : Finset V) (label : V → Fin 4)
    (t : V → ℝ) (n ρ : ℝ)
    (hlo : ∀ j, (1/4-ρ)*n ≤ ((clusterFiber B label j).card : ℝ))
    (hhi : ∀ j, ((clusterFiber B label j).card : ℝ) ≤ (1/4+ρ)*n)
    (ht : ∑ u ∈ B, t u = 0) :
    3*sameSum B label (fun u v => (t u-t v)^2) -
      4*nextSum B label (fun u v => (t u-t v)^2) ≤
      (-1/2+14*ρ)*n*(∑ u ∈ B, t u^2) := by
  have hS (j : Fin 4) : 0 ≤ ∑ u ∈ clusterFiber B label j, t u^2 :=
    Finset.sum_nonneg fun u _ => sq_nonneg _
  have hT : (∑ j, ∑ u ∈ clusterFiber B label j, t u) = 0 := by
    rw [sum_cluster_fibers,ht]
  have hh := four_moment_coercivity (fun j => ((clusterFiber B label j).card : ℝ))
    (fun j => ∑ u ∈ clusterFiber B label j, t u^2)
    (fun j => ∑ u ∈ clusterFiber B label j, t u) n ρ hS hlo hhi hT
  rw [same_square_moments,next_square_moments]
  simpa only [sum_cluster_fibers] using hh

end Kuramoto
