import Kuramoto.BlockDecomposition
import Kuramoto.BulkEstimate
import Kuramoto.ExactCluster

open scoped BigOperators Classical
namespace Kuramoto
variable {V : Type*} [Fintype V]

/-- The added bookkeeping self-loops do not alter the bulk Hessian block. -/
theorem bulk_block_eq_bulkForm (G : SimpleGraph V) (d : ClusterData V) (θ fr fi : V → ℝ)
    (hre : ∀ v ∈ d.bulk, fr v=bulkRe (d.label v) (d.deviation v))
    (him : ∀ v ∈ d.bulk, fi v=bulkIm (d.label v) (d.deviation v)) :
    (∑ u ∈ d.bulk, ∑ v ∈ d.bulk, testPair G θ fr fi u v)=bulkForm G θ d := by
  unfold bulkForm pairSum
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  unfold testPair
  rw [hre u hu,hre v hv,him u hu,him v hv]
  by_cases huv : u=v
  · subst v; simp
  · simp [loopWeight,Exceptional.edgeWeight,huv]

/-- The complete quadratic test at the fixed explicit parameters forces
both the actual exceptional count and the actual offset variance to vanish.
The allowed exceptional fraction is explicitly replaced by its actual value. -/
theorem clustered_localMin_vanishing {G : SimpleGraph V} {θ : V → ℝ} {d : ClusterData V}
    (hm : IsLocalMin (energy G) θ)
    (H : Clustered d θ Parameters.h Parameters.ρ Parameters.α Parameters.β)
    (hn : 0 < (Fintype.card V : ℝ))
    (hdegree : 3/4-Parameters.η ≤ ((G.minDegree : ℝ)+1)/(Fintype.card V : ℝ)) :
    (∑ v ∈ d.bulk, (d.deviation v)^2)=0 ∧ d.exceptional.card=0 := by
  have Hactual := H.with_actual_exceptional_fraction hn
  have hb : d.actualExceptionalFraction ≤ Parameters.β := H.actual_exceptional_fraction_le hn
  have hbnonneg : 0 ≤ d.actualExceptionalFraction :=
    div_nonneg (Nat.cast_nonneg _) hn.le
  have hτeq : Parameters.τ=Parameters.h^2/30720000 := by
    unfold Parameters.τ Parameters.κ
    ring
  have hρ : 0 ≤ Parameters.ρ ∧ Parameters.ρ ≤ Parameters.h^2/30720000 :=
    ⟨by norm_num [Parameters.ρ], by simpa only [hτeq] using Parameters.rho_below_tau⟩
  have hα : 0 ≤ Parameters.α ∧ Parameters.α ≤ Parameters.h^2/30720000 :=
    ⟨by norm_num [Parameters.α], by simpa only [hτeq] using Parameters.alpha_below_tau⟩
  have hη : 0 ≤ Parameters.η ∧ Parameters.η ≤ Parameters.h^2/30720000 :=
    ⟨Parameters.eta_pos.le, by simpa only [hτeq] using Parameters.eta_below_tau⟩
  have hβ : 0 ≤ d.actualExceptionalFraction ∧ d.actualExceptionalFraction ≤ Parameters.h^2/30720000 :=
    ⟨hbnonneg, hb.trans (by simpa only [hτeq] using Parameters.beta_below_tau)⟩
  have hrows (u : V) (hu : u ∉ d.bulk) : ∃ x y : ℝ, x^2+y^2=1 ∧
      Exceptional.exceptionalRow G d θ u x y ≤ -Parameters.κ*(Fintype.card V : ℝ)/2 := by
    simpa only [Parameters.κ] using Exceptional.exceptional_row_negative Hactual hn
      Parameters.h_pos Parameters.exceptional_h hρ hα hβ hη hdegree u hu (localMin_equilibrium hm u)
  obtain ⟨fr,fi,hre,him,hunit,hrow⟩ := exists_bulk_extension G d θ Parameters.κ hrows
  have hbulk := bulk_form_bound (equilibrium_of_localMin hm) Hactual hn Parameters.h_pos.le
    (by norm_num [Parameters.h]) hα.1 Parameters.offset_bound Parameters.eta_pos.le hdegree
  have hBB : (∑ u ∈ d.bulk, ∑ v ∈ d.bulk, testPair G θ fr fi u v) ≤
      (-1/4+22*(Parameters.ρ+Parameters.η))*(Fintype.card V : ℝ)*(∑ v ∈ d.bulk, (d.deviation v)^2)
        +22*Parameters.α*(Fintype.card V : ℝ)*(d.exceptional.card : ℝ) := by
    rw [bulk_block_eq_bulkForm G d θ fr fi hre him]
    exact hbulk
  have hXB := mixed_block_bound d θ fr fi Parameters.κ hrow
  have hXX := exceptional_block_bound (G := G) d θ fr fi hunit
  have hQ := localMin_testPair_nonneg hm fr fi
  have hupper : (∑ u, ∑ v, testPair G θ fr fi u v) ≤
      (-1/4+22*(Parameters.ρ+Parameters.η))*(Fintype.card V : ℝ)*(∑ v ∈ d.bulk, (d.deviation v)^2)
        +22*Parameters.α*(Fintype.card V : ℝ)*(d.exceptional.card : ℝ)
        -Parameters.κ*(Fintype.card V : ℝ)*(d.exceptional.card : ℝ)+4*(d.exceptional.card : ℝ)^2 := by
    rw [cluster_block_decomposition d (testPair G θ fr fi) (testPair_symm G θ fr fi)]
    have hh := add_le_add (add_le_add hBB hXB) hXX
    convert hh using 1 <;> ring
  obtain ⟨hS,hX⟩ := vanishing_of_assembled_counts hn
    (Finset.sum_nonneg (fun v _ => sq_nonneg (d.deviation v))) (Nat.cast_nonneg d.exceptional.card)
    H.exceptional_bound hQ hupper
  exact ⟨hS,by exact_mod_cast hX⟩

/-- No local minimum at the explicit high-connectivity threshold can have
the quantitative four-cluster structure supplied by the clustering theorem. -/
theorem clustered_localMin_impossible {G : SimpleGraph V} {θ : V → ℝ} {d : ClusterData V}
    (hm : IsLocalMin (energy G) θ)
    (H : Clustered d θ Parameters.h Parameters.ρ Parameters.α Parameters.β)
    (hn : 0 < (Fintype.card V : ℝ))
    (hdegree : 3/4-Parameters.η ≤ ((G.minDegree : ℝ)+1)/(Fintype.card V : ℝ)) : False := by
  obtain ⟨hS,hX⟩ := clustered_localMin_vanishing hm H hn hdegree
  exact exact_cluster_contradiction H hn hm hdegree Parameters.final_degree_contradiction hX hS

end Kuramoto
