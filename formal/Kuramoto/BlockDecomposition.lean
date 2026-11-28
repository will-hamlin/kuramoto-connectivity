import Kuramoto.RowWeights
import Kuramoto.Stability
import Kuramoto.Constants

open scoped BigOperators Classical
namespace Kuramoto
variable {V : Type*} [Fintype V]

/-- The ordered real-plus-imaginary graph Hessian kernel. -/
noncomputable def testPair (G : SimpleGraph V) (θ fr fi : V → ℝ) (u v : V) : ℝ :=
  Exceptional.edgeWeight G u v*Real.cos (θ u-θ v)*((fr u-fr v)^2+(fi u-fi v)^2)

theorem testPair_symm (G : SimpleGraph V) (θ fr fi : V → ℝ) (u v : V) :
    testPair G θ fr fi u v = testPair G θ fr fi v u := by
  have hw : Exceptional.edgeWeight G u v = Exceptional.edgeWeight G v u := by
    simp only [Exceptional.edgeWeight]
    rw [G.adj_comm]
  unfold testPair
  rw [hw, show θ u-θ v = -(θ v-θ u) by ring, Real.cos_neg]
  ring

theorem sum_testPair_eq (G : SimpleGraph V) (θ fr fi : V → ℝ) :
    (∑ u, ∑ v, testPair G θ fr fi u v) = quadraticForm G θ fr+quadraticForm G θ fi := by
  have he (u v : V) : testPair G θ fr fi u v =
      (if G.Adj u v then Real.cos (θ u-θ v)*(fr u-fr v)^2 else 0) +
      (if G.Adj u v then Real.cos (θ u-θ v)*(fi u-fi v)^2 else 0) := by
    by_cases h : G.Adj u v <;> simp [testPair,Exceptional.edgeWeight,h] <;> ring
  simp only [he,Finset.sum_add_distrib,quadraticForm]

theorem localMin_testPair_nonneg {G : SimpleGraph V} {θ : V → ℝ}
    (H : IsLocalMin (energy G) θ) (fr fi : V → ℝ) :
    0 ≤ ∑ u, ∑ v, testPair G θ fr fi u v := by
  rw [sum_testPair_eq]
  exact add_nonneg (localMin_quadraticForm_nonneg H fr) (localMin_quadraticForm_nonneg H fi)

/-- Exact BB + 2XB + XX decomposition of a symmetric ordered kernel. -/
theorem cluster_block_decomposition (d : ClusterData V) (K : V → V → ℝ)
    (hsym : ∀ u v, K u v=K v u) :
    (∑ u, ∑ v, K u v) =
      (∑ u ∈ d.bulk, ∑ v ∈ d.bulk, K u v) +
      2*(∑ u ∈ d.exceptional, ∑ v ∈ d.bulk, K u v) +
      (∑ u ∈ d.exceptional, ∑ v ∈ d.exceptional, K u v) := by
  have hinner (u : V) := d.sum_bulk_add_exceptional (fun v => K u v)
  have hcross : (∑ u ∈ d.bulk, ∑ v ∈ d.exceptional, K u v) =
      ∑ u ∈ d.exceptional, ∑ v ∈ d.bulk, K u v := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    exact hsym v u
  calc
    _ = (∑ u ∈ d.bulk, ∑ v, K u v)+(∑ u ∈ d.exceptional, ∑ v, K u v) :=
      (d.sum_bulk_add_exceptional (fun u => ∑ v, K u v)).symm
    _ = ((∑ u ∈ d.bulk, ∑ v ∈ d.bulk, K u v)+(∑ u ∈ d.bulk, ∑ v ∈ d.exceptional, K u v)) +
      ((∑ u ∈ d.exceptional, ∑ v ∈ d.bulk, K u v)+(∑ u ∈ d.exceptional, ∑ v ∈ d.exceptional, K u v)) := by
        simp_rw [← hinner,Finset.sum_add_distrib]
    _ = _ := by rw [hcross]; ring

/-- Independently chosen unit exceptional values extend the fixed bulk test. -/
theorem exists_bulk_extension (G : SimpleGraph V) (d : ClusterData V) (θ : V → ℝ) (κ : ℝ)
    (hrows : ∀ u, u ∉ d.bulk → ∃ x y : ℝ, x^2+y^2=1 ∧
      Exceptional.exceptionalRow G d θ u x y ≤ -κ*(Fintype.card V : ℝ)/2) :
    ∃ fr fi : V → ℝ,
      (∀ v ∈ d.bulk, fr v=bulkRe (d.label v) (d.deviation v)) ∧
      (∀ v ∈ d.bulk, fi v=bulkIm (d.label v) (d.deviation v)) ∧
      (∀ u ∈ d.exceptional, (fr u)^2+(fi u)^2=1) ∧
      (∀ u ∈ d.exceptional, (∑ v ∈ d.bulk, testPair G θ fr fi u v) ≤ -κ*(Fintype.card V : ℝ)/2) := by
  choose x y hunit hrow using hrows
  let fr : V → ℝ := fun v => if hv : v ∈ d.bulk then bulkRe (d.label v) (d.deviation v) else x v hv
  let fi : V → ℝ := fun v => if hv : v ∈ d.bulk then bulkIm (d.label v) (d.deviation v) else y v hv
  have hre (v : V) (hv : v ∈ d.bulk) : fr v=bulkRe (d.label v) (d.deviation v) := by simp [fr,hv]
  have him (v : V) (hv : v ∈ d.bulk) : fi v=bulkIm (d.label v) (d.deviation v) := by simp [fi,hv]
  refine ⟨fr,fi,hre,him,?_,?_⟩
  · intro u hu
    have hu' : u ∉ d.bulk := (Finset.mem_sdiff.mp hu).2
    simpa [fr,fi,hu'] using hunit u hu'
  · intro u hu
    have hu' : u ∉ d.bulk := (Finset.mem_sdiff.mp hu).2
    have hidentity : (∑ v ∈ d.bulk, testPair G θ fr fi u v)=
        Exceptional.exceptionalRow G d θ u (x u hu') (y u hu') := by
      apply Finset.sum_congr rfl
      intro v hv
      unfold testPair
      rw [hre v hv,him v hv]
      simp only [fr,fi,dif_neg hu']
      rw [show θ u-θ v = -(θ v-θ u) by ring, Real.cos_neg]
    rw [hidentity]
    exact hrow u hu'

/-- Unit values uniformly bound the exceptional block, including negative
cosine edge weights. -/
theorem testPair_le_four {G : SimpleGraph V} {θ fr fi : V → ℝ} {u v : V}
    (hu : (fr u)^2+(fi u)^2=1) (hv : (fr v)^2+(fi v)^2=1) :
    testPair G θ fr fi u v ≤ 4 := by
  have hdist := Perturbation.unit_distance_bound (fr u) (fi u) (fr v) (fi v) hu hv
  simp only [Perturbation.shiftedDistanceSq,mul_zero,add_zero,sub_zero] at hdist
  have hw : Exceptional.edgeWeight G u v*Real.cos (θ u-θ v) ≤ 1 :=
    (mul_le_of_le_one_right (Exceptional.edgeWeight_nonneg G u v) (Real.cos_le_one _)).trans
      (Exceptional.edgeWeight_le_one G u v)
  exact (mul_le_of_le_one_left hdist.1 hw).trans hdist.2

theorem exceptional_block_bound {G : SimpleGraph V} (d : ClusterData V) (θ fr fi : V → ℝ)
    (hunit : ∀ u ∈ d.exceptional, (fr u)^2+(fi u)^2=1) :
    (∑ u ∈ d.exceptional, ∑ v ∈ d.exceptional, testPair G θ fr fi u v) ≤
      4*(d.exceptional.card : ℝ)^2 := by
  calc
    _ ≤ ∑ u ∈ d.exceptional, ∑ v ∈ d.exceptional, (4 : ℝ) := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro v hv
      exact testPair_le_four (hunit u hu) (hunit v hv)
    _ = _ := by simp; ring

theorem mixed_block_bound {G : SimpleGraph V} (d : ClusterData V) (θ fr fi : V → ℝ) (κ : ℝ)
    (hrows : ∀ u ∈ d.exceptional, (∑ v ∈ d.bulk, testPair G θ fr fi u v) ≤ -κ*(Fintype.card V : ℝ)/2) :
    2*(∑ u ∈ d.exceptional, ∑ v ∈ d.bulk, testPair G θ fr fi u v) ≤
      -κ*(Fintype.card V : ℝ)*(d.exceptional.card : ℝ) := by
  have hh := Finset.sum_le_sum hrows
  simp only [Finset.sum_const,nsmul_eq_mul] at hh
  nlinarith only [hh]

/-- Scalar version of the final Hessian contradiction using raw finite
counts rather than divisions by n. -/
theorem vanishing_of_assembled_counts {n S X q : ℝ} (hn : 0 < n) (hS : 0 ≤ S) (hX : 0 ≤ X)
    (hXmax : X ≤ Parameters.β*n) (hq : 0 ≤ q)
    (hupper : q ≤ (-1/4+22*(Parameters.ρ+Parameters.η))*n*S +
      22*Parameters.α*n*X-Parameters.κ*n*X+4*X^2) : S=0 ∧ X=0 := by
  have hnS := mul_nonneg hn.le hS
  have hnX := mul_nonneg hn.le hX
  have hb := mul_le_mul_of_nonneg_right Parameters.bulk_negative_coefficient hnS
  have he := mul_le_mul_of_nonneg_right Parameters.exceptional_negative_coefficient hnX
  have hXX := mul_le_mul_of_nonneg_right hXmax hX
  have hupper' : q ≤ -(n*S)/8-(Parameters.κ*n*X)/2 := by
    nlinarith only [hupper,hb,he,hXX]
  have hkX : 0 ≤ Parameters.κ*n*X :=
    mul_nonneg (mul_nonneg Parameters.kappa_pos.le hn.le) hX
  have hSz : n*S ≤ 0 := by nlinarith only [hq,hupper',hkX]
  have hXz : Parameters.κ*n*X ≤ 0 := by nlinarith only [hq,hupper',hnS]
  have hSle : S ≤ 0 := (mul_le_mul_left hn).mp (by simpa only [mul_zero] using hSz)
  have hXle : X ≤ 0 := (mul_le_mul_left (mul_pos Parameters.kappa_pos hn)).mp
    (by simpa only [mul_zero] using hXz)
  exact ⟨le_antisymm hSle hS,le_antisymm hXle hX⟩

end Kuramoto
