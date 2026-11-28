import Kuramoto.ApproximateIdeal
import Kuramoto.ClusterData
import Kuramoto.BulkPointwise
import Kuramoto.Perturbation
import Kuramoto.Calculus

namespace Kuramoto.Exceptional
open scoped BigOperators Classical
variable {V : Type*} [Fintype V]

noncomputable def edgeWeight (G : SimpleGraph V) (u v : V) : ℝ := if G.Adj u v then 1 else 0

@[simp] theorem edgeWeight_nonneg (G : SimpleGraph V) (u v : V) : 0 ≤ edgeWeight G u v := by
  unfold edgeWeight; split <;> norm_num
@[simp] theorem edgeWeight_le_one (G : SimpleGraph V) (u v : V) : edgeWeight G u v ≤ 1 := by
  unfold edgeWeight; split <;> norm_num
@[simp] theorem edgeWeight_self (G : SimpleGraph V) (u : V) : edgeWeight G u u = 0 := by simp [edgeWeight]

theorem sum_edgeWeight (G : SimpleGraph V) (u : V) :
    (∑ v, edgeWeight G u v) = (G.degree u : ℝ) := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  simp [edgeWeight]

noncomputable def rowWeight (G : SimpleGraph V) (d : ClusterData V) (u : V) (j : Fin 4) : ℝ :=
  (∑ v ∈ d.cluster j, edgeWeight G u v)/(Fintype.card V : ℝ)

/-- Exact grouping of an actual graph row by the four cluster labels. -/
theorem rowWeight_group (G : SimpleGraph V) (d : ClusterData V) (u : V) (f : Fin 4 → ℝ)
    (hn : 0 < (Fintype.card V : ℝ)) :
    (Fintype.card V : ℝ)*(∑ j, rowWeight G d u j*f j) =
      ∑ v ∈ d.bulk, edgeWeight G u v*f (d.label v) := by
  rw [← d.sum_cluster_sum (fun v => edgeWeight G u v*f (d.label v)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  calc
    _ = (∑ v ∈ d.cluster j, edgeWeight G u v)*f j := by
      unfold rowWeight
      field_simp
    _ = ∑ v ∈ d.cluster j, edgeWeight G u v*f (d.label v) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v hv
      rw [(d.mem_cluster v j).mp hv |>.2]

theorem rowWeight_bounds {G : SimpleGraph V} {d : ClusterData V} {θ : V → ℝ} {h ρ α β : ℝ}
    (H : Clustered d θ h ρ α β) (u : V) (hn : 0 < (Fintype.card V : ℝ)) (j : Fin 4) :
    0 ≤ rowWeight G d u j ∧ rowWeight G d u j ≤ 1/4+ρ := by
  unfold rowWeight
  refine ⟨div_nonneg (Finset.sum_nonneg (fun v _ => edgeWeight_nonneg G u v)) hn.le, ?_⟩
  apply (div_le_iff₀ hn).mpr
  calc
    _ ≤ ((d.cluster j).card : ℝ) := by
      calc
        _ ≤ ∑ v ∈ d.cluster j, (1 : ℝ) := Finset.sum_le_sum (fun v _ => edgeWeight_le_one G u v)
        _ = _ := by simp
    _ ≤ _ := H.cluster_upper j

/-- The missing self-loop is accounted for exactly in the finite row mass. -/
theorem rowWeight_mass {G : SimpleGraph V} {d : ClusterData V} {θ : V → ℝ} {h ρ α β η : ℝ}
    (H : Clustered d θ h ρ α β) (u : V) (hu : u ∉ d.bulk)
    (hn : 0 < (Fintype.card V : ℝ))
    (hdegree : 3/4-η ≤ ((G.minDegree : ℝ)+1)/(Fintype.card V : ℝ)) :
    3/4-η-β ≤ ∑ j, rowWeight G d u j := by
  have huX : u ∈ d.exceptional := by simp [ClusterData.exceptional, hu]
  have hX : (∑ v ∈ d.exceptional, edgeWeight G u v) ≤ (d.exceptional.card : ℝ)-1 := by
    calc
      _ ≤ ∑ v ∈ d.exceptional, (1-(if v=u then (1 : ℝ) else 0)) := by
        apply Finset.sum_le_sum
        intro v hv
        by_cases heq : v=u
        · subst v; simp
        · simp [heq, edgeWeight_le_one]
      _ = _ := by simp [Finset.sum_sub_distrib, huX]
  have hsplit := d.sum_bulk_add_exceptional (fun v => edgeWeight G u v)
  rw [sum_edgeWeight] at hsplit
  have hmin : (G.minDegree : ℝ) ≤ G.degree u := by exact_mod_cast G.minDegree_le_degree u
  have hgroup := rowWeight_group G d u (fun _ => 1) hn
  simp only [mul_one] at hgroup
  have hdeg := (le_div_iff₀ hn).mp hdegree
  have hweighted : (3/4-η-β)*(Fintype.card V : ℝ) ≤
      (∑ j, rowWeight G d u j)*(Fintype.card V : ℝ) := by
    nlinarith only [hX, hsplit, hmin, hgroup, hdeg, H.exceptional_bound]
  exact (mul_le_mul_right hn).mp hweighted

/-- The centered phase identity is valid for arbitrary real lifts. -/
theorem clustered_sin {d : ClusterData V} {θ : V → ℝ} {h ρ α β : ℝ}
    (H : Clustered d θ h ρ α β) (u v : V) (hv : v ∈ d.bulk) :
    Real.sin (θ v-θ u) =
      Real.sin (quarterPhase (d.label v)-(θ u-d.meanOffset)+d.deviation v) := by
  have heq := congrArg (fun a : Real.Angle => Real.Angle.sin (a-(θ u : Real.Angle))) (H.phase_eq v hv)
  simp only [← Real.Angle.coe_sub, Real.Angle.sin_coe] at heq
  convert heq using 1
  congr 1
  unfold ClusterData.deviation
  ring

theorem clustered_cos {d : ClusterData V} {θ : V → ℝ} {h ρ α β : ℝ}
    (H : Clustered d θ h ρ α β) (u v : V) (hv : v ∈ d.bulk) :
    Real.cos (θ v-θ u) =
      Real.cos (quarterPhase (d.label v)-(θ u-d.meanOffset)+d.deviation v) := by
  have heq := congrArg (fun a : Real.Angle => Real.Angle.cos (a-(θ u : Real.Angle))) (H.phase_eq v hv)
  simp only [← Real.Angle.coe_sub, Real.Angle.cos_coe] at heq
  convert heq using 1
  congr 1
  unfold ClusterData.deviation
  ring

theorem deviation_abs_le {d : ClusterData V} {θ : V → ℝ} {h ρ α β : ℝ}
    (H : Clustered d θ h ρ α β) (v : V) (hv : v ∈ d.bulk) : |d.deviation v| ≤ h+α/2 := by
  unfold ClusterData.deviation
  exact (abs_sub _ _).trans (add_le_add (H.offset_bound v hv) H.mean_bound)

theorem weighted_deviation_bound {G : SimpleGraph V} {d : ClusterData V} {θ : V → ℝ} {h ρ α β : ℝ}
    (H : Clustered d θ h ρ α β) (u : V) (hα : 0 ≤ α) :
    (∑ v ∈ d.bulk, edgeWeight G u v*|d.deviation v|) ≤ α*(Fintype.card V : ℝ) := by
  have hc : (d.bulk.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ d.bulk
  exact (Perturbation.weighted_offset_le d.bulk (edgeWeight G u) d.deviation
    (fun v _ => edgeWeight_le_one G u v)).trans
      (H.deviation_bound.trans (mul_le_mul_of_nonneg_left hc hα))

/-- Four ideal sine coefficients, with the sign convention from the flow. -/
theorem sum_quarter_sin (w : Fin 4 → ℝ) (φ : ℝ) :
    (∑ j, w j*Real.sin (quarterPhase j-φ)) =
      Real.sin φ*(w 2-w 0)+Real.cos φ*(w 1-w 3) := by
  simp [Fin.sum_univ_succ,quarterPhase,Real.sin_sub,Real.sin_neg,Real.cos_neg]
  ring

/-- Equilibrium and the exceptional-cardinality bound give the actual
approximately balanced four weights in H1--H2. -/
theorem rowWeight_imbalance {G : SimpleGraph V} {d : ClusterData V} {θ : V → ℝ} {h ρ α β : ℝ}
    (H : Clustered d θ h ρ α β) (u : V) (hn : 0 < (Fintype.card V : ℝ)) (hα : 0 ≤ α)
    (hequ : (∑ v, if G.Adj u v then Real.sin (θ v-θ u) else 0)=0) :
    |Real.sin (θ u-d.meanOffset)*(rowWeight G d u 2-rowWeight G d u 0)
      +Real.cos (θ u-d.meanOffset)*(rowWeight G d u 1-rowWeight G d u 3)| ≤ α+β := by
  let actual := ∑ v ∈ d.bulk, edgeWeight G u v*Real.sin (θ v-θ u)
  let outside := ∑ v ∈ d.exceptional, edgeWeight G u v*Real.sin (θ v-θ u)
  let ideal := ∑ v ∈ d.bulk, edgeWeight G u v*Real.sin (quarterPhase (d.label v)-(θ u-d.meanOffset))
  have htotal : actual+outside=0 := by
    have hh := d.sum_bulk_add_exceptional (fun v => edgeWeight G u v*Real.sin (θ v-θ u))
    have hz : (∑ v, edgeWeight G u v*Real.sin (θ v-θ u))=0 := by simpa [edgeWeight] using hequ
    exact hh.trans hz
  have hout : |outside| ≤ β*(Fintype.card V : ℝ) := by
    calc
      _ ≤ ∑ v ∈ d.exceptional, |edgeWeight G u v*Real.sin (θ v-θ u)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ (d.exceptional.card : ℝ) := by
        calc
          _ ≤ ∑ v ∈ d.exceptional, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro v hv
            by_cases he : G.Adj u v
            · simpa [edgeWeight,he] using Real.abs_sin_le_one (θ v-θ u)
            · simp [edgeWeight,he]
          _ = _ := by simp
      _ ≤ _ := H.exceptional_bound
  have hact : |actual| ≤ β*(Fintype.card V : ℝ) := by
    have hh : actual = -outside := by linarith only [htotal]
    rw [hh,abs_neg]
    exact hout
  have hphase : |actual-ideal| ≤ α*(Fintype.card V : ℝ) := by
    have hh := Perturbation.row_phase_error d.bulk (edgeWeight G u)
      (fun v => quarterPhase (d.label v)-(θ u-d.meanOffset)) d.deviation
      (fun v _ => edgeWeight_nonneg G u v)
    have hidentity : (∑ v ∈ d.bulk, edgeWeight G u v*Real.sin
        (quarterPhase (d.label v)-(θ u-d.meanOffset)+d.deviation v))=actual := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [← clustered_sin H u v hv]
    rw [hidentity] at hh
    exact hh.trans (weighted_deviation_bound H u hα)
  have hideal : |ideal| ≤ (α+β)*(Fintype.card V : ℝ) := by
    calc
      _ = |actual-(actual-ideal)| := by congr 1; ring
      _ ≤ |actual|+|actual-ideal| := abs_sub _ _
      _ ≤ β*(Fintype.card V : ℝ)+α*(Fintype.card V : ℝ) := add_le_add hact hphase
      _ = _ := by ring
  have hgroup := rowWeight_group G d u (fun j => Real.sin (quarterPhase j-(θ u-d.meanOffset))) hn
  rw [sum_quarter_sin] at hgroup
  have habs := congrArg abs hgroup
  rw [abs_mul,abs_of_pos hn] at habs
  apply (mul_le_mul_left hn).mp
  calc
    _ = |ideal| := habs
    _ ≤ _ := by simpa only [mul_comm] using hideal

/-- The graph's one-sided bulk contribution for a real unit exceptional value. -/
noncomputable def exceptionalRow (G : SimpleGraph V) (d : ClusterData V) (θ : V → ℝ)
    (u : V) (x y : ℝ) : ℝ :=
  ∑ v ∈ d.bulk, edgeWeight G u v*Real.cos (θ v-θ u)*
    ((x-bulkRe (d.label v) (d.deviation v))^2+(y-bulkIm (d.label v) (d.deviation v))^2)

theorem shiftedDistanceSq_eq_bulk (j : Fin 4) (t x y : ℝ) :
    Perturbation.shiftedDistanceSq x y (Real.cos (quarterPhase j)) (Real.sin (quarterPhase j)) t =
      (x-bulkRe j t)^2+(y-bulkIm j t)^2 := by
  unfold Perturbation.shiftedDistanceSq bulkRe bulkIm
  ring

/-- Actual graph-row H5, including phase lifts, centered offsets and all
finite sums. -/
theorem exceptionalRow_error {G : SimpleGraph V} {d : ClusterData V} {θ : V → ℝ} {h ρ α β : ℝ}
    (H : Clustered d θ h ρ α β) (u : V) (hn : 0 < (Fintype.card V : ℝ))
    (hα : 0 ≤ α) (ht : ∀ v ∈ d.bulk, |d.deviation v| ≤ 1)
    (x y : ℝ) (hunit : x^2+y^2=1) :
    |exceptionalRow G d θ u x y-(Fintype.card V : ℝ)*
      (∑ j, rowWeight G d u j*quarterCost j (θ u-d.meanOffset) x y)|
      ≤ 9*α*(Fintype.card V : ℝ) := by
  have hh := Perturbation.row_cost_error d.bulk (edgeWeight G u)
    (fun v => Real.cos (quarterPhase (d.label v)))
    (fun v => Real.sin (quarterPhase (d.label v)))
    (fun v => quarterPhase (d.label v)-(θ u-d.meanOffset)) d.deviation x y
    (fun v _ => edgeWeight_nonneg G u v) hunit (fun v _ => Real.cos_sq_add_sin_sq _) ht
  have hactual : (∑ v ∈ d.bulk, edgeWeight G u v*(Real.cos
      (quarterPhase (d.label v)-(θ u-d.meanOffset)+d.deviation v)*
      Perturbation.shiftedDistanceSq x y (Real.cos (quarterPhase (d.label v)))
        (Real.sin (quarterPhase (d.label v))) (d.deviation v)))=exceptionalRow G d θ u x y := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [← clustered_cos H u v hv, shiftedDistanceSq_eq_bulk]
    ring
  have hbase : (∑ v ∈ d.bulk, edgeWeight G u v*(Real.cos
      (quarterPhase (d.label v)-(θ u-d.meanOffset))*
      Perturbation.shiftedDistanceSq x y (Real.cos (quarterPhase (d.label v)))
        (Real.sin (quarterPhase (d.label v))) 0))=
      (Fintype.card V : ℝ)*(∑ j, rowWeight G d u j*quarterCost j (θ u-d.meanOffset) x y) := by
    exact (rowWeight_group G d u (fun j => quarterCost j (θ u-d.meanOffset) x y) hn).symm
  rw [hactual,hbase] at hh
  have hdev := weighted_deviation_bound (G := G) H u hα
  exact hh.trans (by nlinarith only [hdev])

/-- H: every actual exceptional graph vertex has a negative bulk row with
κ(h)=h²/320000. The only dynamical hypothesis is the original equilibrium
row equation, and the graph is finite, simple and unweighted. -/
theorem exceptional_row_negative {G : SimpleGraph V} {d : ClusterData V} {θ : V → ℝ} {h ρ α β η : ℝ}
    (H : Clustered d θ h ρ α β) (hn : 0 < (Fintype.card V : ℝ))
    (hh : 0 < h) (hhmax : h ≤ 1/4)
    (hρ : 0 ≤ ρ ∧ ρ ≤ h^2/30720000)
    (hα : 0 ≤ α ∧ α ≤ h^2/30720000)
    (hβ : 0 ≤ β ∧ β ≤ h^2/30720000)
    (hη : 0 ≤ η ∧ η ≤ h^2/30720000)
    (hdegree : 3/4-η ≤ ((G.minDegree : ℝ)+1)/(Fintype.card V : ℝ))
    (u : V) (hu : u ∉ d.bulk)
    (hequ : (∑ v, if G.Adj u v then Real.sin (θ v-θ u) else 0)=0) :
    ∃ x y : ℝ, x^2+y^2=1 ∧
      exceptionalRow G d θ u x y ≤ -(h^2/320000)*(Fintype.card V : ℝ)/2 := by
  have hh2 : h^2 ≤ (1/4 : ℝ)^2 := (sq_le_sq₀ hh.le (by norm_num)).mpr hhmax
  have hτ : h^2/30720000 ≤ (1/288 : ℝ) := by nlinarith only [hh2]
  have hαh : α ≤ h := by
    have hsq : h^2 ≤ h/4 := by nlinarith only [mul_nonneg hh.le (sub_nonneg.mpr hhmax)]
    nlinarith only [hα.2,hsq,hh]
  have hfar : ∀ j : Fin 4, ¬ NearPhase (θ u-d.meanOffset) (quarterPhase j) (h/2) := by
    apply shift_preserves_far (θ u) d.meanOffset h
    · exact H.mean_bound.trans (by linarith only [hαh])
    · exact H.saturated u hu
  obtain ⟨x,y,hunit,hideal⟩ := approximate_ideal_circular (rowWeight G d u)
    (θ u-d.meanOffset) h ρ α β η (h^2/30720000) hh hhmax hρ.1 hα.1 hβ.1 hη.1
    hρ.2 hα.2 hβ.2 hη.2 hτ (rowWeight_bounds H u hn)
    (rowWeight_mass H u hu hn hdegree) (rowWeight_imbalance H u hn hα.1 hequ) hfar
  have ht : ∀ v ∈ d.bulk, |d.deviation v| ≤ 1 := by
    intro v hv
    exact (deviation_abs_le H v hv).trans (by linarith only [hαh,hhmax])
  have hrow := exceptionalRow_error (G := G) H u hn hα.1 ht x y hunit
  have hroot : Real.sqrt (2 : ℝ) ≤ 3/2 := by
    have heq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hpert : 16*ρ+4*Real.sqrt 2*(α+β)+9*α ≤ h^2/640000 := by
    have hr := mul_le_mul_of_nonneg_right hroot (add_nonneg hα.1 hβ.1)
    nlinarith only [hr,hρ.2,hα.2,hβ.2,hα.1,hβ.1]
  have hidn := mul_le_mul_of_nonneg_left hideal hn.le
  have hpertn := mul_le_mul_of_nonneg_right hpert hn.le
  have hside := le_abs_self (exceptionalRow G d θ u x y-(Fintype.card V : ℝ)*
    (∑ j, rowWeight G d u j*quarterCost j (θ u-d.meanOffset) x y))
  exact ⟨x,y,hunit,by nlinarith only [hside,hrow,hidn,hpertn]⟩

end Kuramoto.Exceptional


