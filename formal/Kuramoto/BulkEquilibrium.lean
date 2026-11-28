import Kuramoto.BulkSums
import Kuramoto.ClusterData
import Kuramoto.GraphWeights
import Kuramoto.Semicircle

open scoped BigOperators Classical

namespace Kuramoto

variable {V : Type*} [Fintype V]

theorem quarter_sin_difference (j k : Fin 4) (a b : ℝ) :
    Real.sin ((quarterPhase j + a) - (quarterPhase k + b)) =
      if j = k then Real.sin (a-b) else
      if NextQuarter j k then -Real.cos (a-b) else
      if NextQuarter k j then Real.cos (a-b) else -Real.sin (a-b) := by
  fin_cases j <;> fin_cases k <;>
    simp [quarterPhase, NextQuarter, Fin.reduceFinMk, Real.cos_sub, Real.cos_add,
      Real.sin_add, Real.sin_sub] <;> ring

theorem Clustered.pair_phase {d : ClusterData V} {θ : V → ℝ} {h ρ α β : ℝ}
    (hd : Clustered d θ h ρ α β) {u v : V} (hu : u ∈ d.bulk) (hv : v ∈ d.bulk) :
    ((θ u - θ v : ℝ) : Real.Angle) =
      (((quarterPhase (d.label u) + d.deviation u) -
        (quarterPhase (d.label v) + d.deviation v) : ℝ) : Real.Angle) := by
  rw [Real.Angle.coe_sub, hd.phase_eq u hu, hd.phase_eq v hv, ← Real.Angle.coe_sub]
  congr 1
  dsimp [ClusterData.deviation]
  ring

theorem Clustered.pair_cos {d : ClusterData V} {θ : V → ℝ} {h ρ α β : ℝ}
    (hd : Clustered d θ h ρ α β) {u v : V} (hu : u ∈ d.bulk) (hv : v ∈ d.bulk) :
    Real.cos (θ u - θ v) = Real.cos ((quarterPhase (d.label u) + d.deviation u) -
        (quarterPhase (d.label v) + d.deviation v)) :=
  congrArg Real.Angle.cos (hd.pair_phase hu hv)

theorem Clustered.pair_sin {d : ClusterData V} {θ : V → ℝ} {h ρ α β : ℝ}
    (hd : Clustered d θ h ρ α β) {u v : V} (hu : u ∈ d.bulk) (hv : v ∈ d.bulk) :
    Real.sin (θ u - θ v) = Real.sin ((quarterPhase (d.label u) + d.deviation u) -
        (quarterPhase (d.label v) + d.deviation v)) :=
  congrArg Real.Angle.sin (hd.pair_phase hu hv)

theorem pairSum_weighted_antisymmetric (B : Finset V) (f : V → V → ℝ) (t : V → ℝ)
    (hf : ∀ u ∈ B, ∀ v ∈ B, f v u = -f u v) :
    2 * pairSum B (fun u v => t u * f u v) =
      pairSum B (fun u v => (t u - t v) * f u v) := by
  have hs : pairSum B (fun u v => t v * f u v) =
      -pairSum B (fun u v => t u * f u v) := by
    rw [← pairSum_swap B (fun u v => t v * f u v)]
    simp only [pairSum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    rw [hf u hu v hv]
    ring
  have he : pairSum B (fun u v => (t u-t v)*f u v) =
      pairSum B (fun u v => t u*f u v) - pairSum B (fun u v => t v*f u v) := by
    simp only [pairSum, sub_mul, Finset.sum_sub_distrib]
  rw [he, hs]
  ring

noncomputable def bulkResidual (G : SimpleGraph V) (θ : V → ℝ) (d : ClusterData V) : ℝ :=
  ∑ u ∈ d.bulk, ∑ v ∈ d.exceptional,
    d.deviation u * loopWeight G u v * Real.sin (θ u - θ v)

theorem equilibrium_loop_sine_sum {G : SimpleGraph V} {θ : V → ℝ}
    (heq : Equilibrium G θ) (u : V) :
    (∑ v, loopWeight G u v * Real.sin (θ u - θ v)) = 0 := by
  simp_rw [loopWeight_mul_sin]
  have he := heq u
  have hp (v : V) : (if G.Adj u v then Real.sin (θ u - θ v) else 0) =
      -(if G.Adj u v then Real.sin (θ v - θ u) else 0) := by
    by_cases hv : G.Adj u v
    · simp only [hv, if_true]
      rw [show θ u-θ v = -(θ v-θ u) by ring, Real.sin_neg]
    · simp [hv]
  simp_rw [hp, Finset.sum_neg_distrib, he, neg_zero]

theorem equilibrium_bulk_residual {G : SimpleGraph V} {θ : V → ℝ}
    (heq : Equilibrium G θ) (d : ClusterData V) :
    pairSum d.bulk (fun u v =>
      d.deviation u * loopWeight G u v * Real.sin (θ u - θ v)) +
      bulkResidual G θ d = 0 := by
  have hp (u : V) : (∑ v ∈ d.bulk, loopWeight G u v * Real.sin (θ u-θ v)) +
      (∑ v ∈ d.exceptional, loopWeight G u v * Real.sin (θ u-θ v)) = 0 := by
    have hh := Finset.sum_sdiff (f := fun v => loopWeight G u v * Real.sin (θ u-θ v))
      (Finset.subset_univ d.bulk)
    rw [equilibrium_loop_sine_sum heq u] at hh
    change _ + _ = 0 at hh
    simpa only [ClusterData.exceptional, add_comm] using hh
  have hz : (∑ u ∈ d.bulk, d.deviation u *
      ((∑ v ∈ d.bulk, loopWeight G u v * Real.sin (θ u-θ v)) +
       (∑ v ∈ d.exceptional, loopWeight G u v * Real.sin (θ u-θ v)))) = 0 := by
    apply Finset.sum_eq_zero
    intro u _
    rw [hp u, mul_zero]
  simpa only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc,
    pairSum, bulkResidual] using hz

theorem bulk_sine_moment_identity {G : SimpleGraph V} {θ : V → ℝ}
    (heq : Equilibrium G θ) (d : ClusterData V) :
    pairSum d.bulk (fun u v => loopWeight G u v * (d.deviation u-d.deviation v) *
      Real.sin (θ u-θ v)) = -2 * bulkResidual G θ d := by
  have hs := pairSum_weighted_antisymmetric d.bulk
    (fun u v => loopWeight G u v * Real.sin (θ u-θ v)) d.deviation (by
      intro u hu v hv
      dsimp
      rw [loopWeight_symm G v u, show θ v-θ u = -(θ u-θ v) by ring, Real.sin_neg]
      ring)
  have he := equilibrium_bulk_residual heq d
  simp only [mul_assoc] at he
  have hr : pairSum d.bulk (fun u v =>
      (d.deviation u-d.deviation v)*(loopWeight G u v*Real.sin (θ u-θ v))) =
      pairSum d.bulk (fun u v => loopWeight G u v*(d.deviation u-d.deviation v)*
        Real.sin (θ u-θ v)) := by
    apply pairSum_congr
    intros
    ring
  rw [hr] at hs
  linarith

/-- The exact cancellation (B17), retaining the actual exceptional-vertex sum. -/
theorem bulk_equilibrium_cancellation {G : SimpleGraph V} {θ : V → ℝ}
    {d : ClusterData V} {h ρ α β : ℝ} (heq : Equilibrium G θ)
    (hd : Clustered d θ h ρ α β) :
    nextSum d.bulk d.label (fun u v => loopWeight G u v *
      (d.deviation u-d.deviation v) * Real.cos (d.deviation u-d.deviation v)) =
    (1/2 : ℝ) * sameSum d.bulk d.label (fun u v => loopWeight G u v *
      (d.deviation u-d.deviation v) * Real.sin (d.deviation u-d.deviation v)) -
    (1/2 : ℝ) * oppSum d.bulk d.label (fun u v => loopWeight G u v *
      (d.deviation u-d.deviation v) * Real.sin (d.deviation u-d.deviation v)) +
    bulkResidual G θ d := by
  let f := fun u v => loopWeight G u v * (d.deviation u-d.deviation v) *
    Real.sin (θ u-θ v)
  have hf (u : V) (_hu : u ∈ d.bulk) (v : V) (_hv : v ∈ d.bulk) : f u v = f v u := by
    dsimp [f]
    rw [loopWeight_symm G v u, show θ v-θ u = -(θ u-θ v) by ring, Real.sin_neg]
    ring
  have hparts := pairSum_partition d.bulk d.label f hf
  have hsame : sameSum d.bulk d.label f = sameSum d.bulk d.label (fun u v =>
      loopWeight G u v * (d.deviation u-d.deviation v) *
        Real.sin (d.deviation u-d.deviation v)) := by
    unfold sameSum
    apply pairSum_congr
    intro u hu v hv
    by_cases hj : d.label u = d.label v
    · simp only [hj, if_true]
      dsimp [f]
      rw [hd.pair_sin hu hv, quarter_sin_difference]
      simp only [hj, if_true]
    · simp [hj]
  have hnext : nextSum d.bulk d.label f = -nextSum d.bulk d.label (fun u v =>
      loopWeight G u v * (d.deviation u-d.deviation v) *
        Real.cos (d.deviation u-d.deviation v)) := by
    simp only [nextSum, pairSum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hj : NextQuarter (d.label u) (d.label v)
    · simp only [hj, if_true]
      dsimp [f]
      rw [hd.pair_sin hu hv, quarter_sin_difference]
      simp only [next_quarter_ne hj, hj, if_false, if_true]
      ring
    · simp [hj]
  have hopp : oppSum d.bulk d.label f = -oppSum d.bulk d.label (fun u v =>
      loopWeight G u v * (d.deviation u-d.deviation v) *
        Real.sin (d.deviation u-d.deviation v)) := by
    simp only [oppSum, pairSum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hj : OppQuarter (d.label u) (d.label v)
    · simp only [hj, if_true]
      dsimp [f]
      rw [hd.pair_sin hu hv, quarter_sin_difference]
      simp only [hj.1, hj.2.1, hj.2.2, if_false]
      ring
    · simp [hj]
  rw [hsame, hnext, hopp] at hparts
  have hmoment := bulk_sine_moment_identity heq d
  change pairSum d.bulk f = _ at hmoment
  linarith only [hparts, hmoment]

theorem bulkResidual_abs_le (G : SimpleGraph V) (θ : V → ℝ) (d : ClusterData V) :
    |bulkResidual G θ d| ≤ (d.exceptional.card : ℝ) *
      (∑ u ∈ d.bulk, |d.deviation u|) := by
  have hp (u v : V) :
      |d.deviation u * loopWeight G u v * Real.sin (θ u-θ v)| ≤ |d.deviation u| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (loopWeight_nonneg G u v)]
    calc
      _ ≤ |d.deviation u| * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (loopWeight_le_one G u v) (abs_nonneg _))
          (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  unfold bulkResidual
  calc
    _ ≤ ∑ u ∈ d.bulk, |∑ v ∈ d.exceptional,
        d.deviation u * loopWeight G u v * Real.sin (θ u-θ v)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ d.bulk, ∑ v ∈ d.exceptional,
        |d.deviation u * loopWeight G u v * Real.sin (θ u-θ v)| :=
      Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ d.bulk, ∑ _v ∈ d.exceptional, |d.deviation u| :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hp u v
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]

theorem Clustered.bulkResidual_abs_le {G : SimpleGraph V} {θ : V → ℝ}
    {d : ClusterData V} {h ρ α β : ℝ} (hd : Clustered d θ h ρ α β) (hα : 0 ≤ α) :
    |bulkResidual G θ d| ≤ α * (Fintype.card V : ℝ) * (d.exceptional.card : ℝ) := by
  have hb : (d.bulk.card : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Finset.card_le_univ d.bulk
  have hdev : (∑ u ∈ d.bulk, |d.deviation u|) ≤ α * (Fintype.card V : ℝ) :=
    hd.deviation_bound.trans (mul_le_mul_of_nonneg_left hb hα)
  have hh := (Kuramoto.bulkResidual_abs_le G θ d).trans
    (mul_le_mul_of_nonneg_left hdev (Nat.cast_nonneg _))
  nlinarith only [hh]

end Kuramoto
