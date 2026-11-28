import Kuramoto.Clustering
import Kuramoto.ClusterUpgrade
import Kuramoto.Assembly
import Kuramoto.Torus
import Kuramoto.CriticalConnectivity

namespace Kuramoto
open scoped Classical

/-- The mission's bound for arbitrary finite vertex types and actual local minima.
All analytic and combinatorial inputs are proved in the imported modules. -/
theorem synchronized_of_connectivity {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V)
    (hconn : (3/4 : ℝ)-1/2^601 ≤ connectivity G)
    (θ : V → ℝ) (hm : IsLocalMin (energy G) θ) : Synchronized θ := by
  by_contra hns
  have hnR : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hn1 : 1 < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card V)
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let u : V := Classical.choice (inferInstance : Nonempty V)
  have hδnat : G.minDegree+1 ≤ Fintype.card V :=
    Nat.succ_le_of_lt ((G.minDegree_le_degree u).trans_lt (G.degree_lt_card_verts u))
  have hδR : (G.minDegree : ℝ)+1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hδnat
  have hnorm := connectivity_normalization hn1 (show (G.minDegree : ℝ) ≤ (Fintype.card V : ℝ)-1 by linarith)
  have hp : (3/4 : ℝ)-Parameters.η ≤ ((G.minDegree : ℝ)+1)/(Fintype.card V : ℝ) := by
    change (3/4 : ℝ)-Parameters.η ≤ (G.minDegree : ℝ)/((Fintype.card V : ℝ)-1) at hconn
    exact hconn.trans hnorm
  have hpcl : (3/4 : ℝ)-Parameters.ηcl ≤ ((G.minDegree : ℝ)+1)/(Fintype.card V : ℝ) := by
    linarith [Parameters.clustering_allowance]
  obtain ⟨c,S,hsize,hnear,_⟩ := four_arcs_of_dense_nonsynchronized_localMin hnR hm hns hpcl
  let φ : V → ℝ := fun v => θ v-c
  have hnear' (j : Fin 4) (v : V) (hv : v ∈ S j) :
      NearPhase (φ v) (quarterPhase j) Parameters.ε := by
    have hh := nearPhase_add_right (hnear j v hv) (-c)
    have he : c+quarterPhase j+ -c = quarterPhase j := by ring
    simpa only [φ,sub_eq_add_neg,he] using hh
  have H := saturated_cluster_upgrade φ S hnR hsize hnear'
  have hmφ : IsLocalMin (energy G) φ := localMin_sub_const hm c
  exact clustered_localMin_impossible hmφ H hnR hp

theorem explicitSynchronizationBound : ExplicitSynchronizationBound := by
  intro n G hn hc θ hm
  exact synchronized_of_connectivity G (by simpa using hn) hc θ hm

theorem torusSynchronizationBound : TorusSynchronizationBound :=
  torusSynchronizationBound_of_real explicitSynchronizationBound

theorem criticalConnectivity_le_explicit :
    criticalConnectivity ≤ (3/4 : ℝ)-1/2^601 := by
  apply criticalConnectivity_le_of_sufficient
  · norm_num
  · norm_num
  · exact torusSynchronizationBound_iff_sufficient.mp torusSynchronizationBound

end Kuramoto
