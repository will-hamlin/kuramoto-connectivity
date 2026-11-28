import Kuramoto.BulkEquilibrium
import Kuramoto.BulkEstimatesAux
import Kuramoto.MissingEdges

open scoped BigOperators Classical

namespace Kuramoto

variable {V : Type*} [Fintype V]

/-- The actual bulk block of the real-plus-imaginary Hessian test. -/
noncomputable def bulkForm (G : SimpleGraph V) (θ : V → ℝ) (d : ClusterData V) : ℝ :=
  pairSum d.bulk (fun u v => loopWeight G u v * Real.cos (θ u-θ v) *
    ((bulkRe (d.label u) (d.deviation u)-bulkRe (d.label v) (d.deviation v))^2 +
     (bulkIm (d.label u) (d.deviation u)-bulkIm (d.label v) (d.deviation v))^2))

theorem bulkForm_expansion {G : SimpleGraph V} {θ : V → ℝ}
    {d : ClusterData V} {h ρ α β : ℝ} (hd : Clustered d θ h ρ α β) :
    bulkForm G θ d =
      sameSum d.bulk d.label (fun u v => loopWeight G u v *
        (d.deviation u-d.deviation v)^2 * Real.cos (d.deviation u-d.deviation v)) +
      2 * nextSum d.bulk d.label (fun u v => loopWeight G u v *
        (2-2*(d.deviation u-d.deviation v)+(d.deviation u)^2+(d.deviation v)^2) *
          Real.sin (d.deviation u-d.deviation v)) +
      oppSum d.bulk d.label (fun u v => -loopWeight G u v *
        (4+(d.deviation u+d.deviation v)^2) * Real.cos (d.deviation u-d.deviation v)) := by
  let f := fun u v => loopWeight G u v * Real.cos (θ u-θ v) *
    ((bulkRe (d.label u) (d.deviation u)-bulkRe (d.label v) (d.deviation v))^2 +
     (bulkIm (d.label u) (d.deviation u)-bulkIm (d.label v) (d.deviation v))^2)
  have hf (u : V) (_hu : u ∈ d.bulk) (v : V) (_hv : v ∈ d.bulk) : f u v = f v u := by
    dsimp [f]
    rw [loopWeight_symm G v u, show θ v-θ u = -(θ u-θ v) by ring, Real.cos_neg]
    ring
  have hp (u : V) (hu : u ∈ d.bulk) (v : V) (hv : v ∈ d.bulk) : f u v =
      loopWeight G u v *
        (if d.label u = d.label v then
          (d.deviation u-d.deviation v)^2*Real.cos (d.deviation u-d.deviation v) else
        if NextQuarter (d.label u) (d.label v) then
          (2-2*(d.deviation u-d.deviation v)+(d.deviation u)^2+(d.deviation v)^2)*
            Real.sin (d.deviation u-d.deviation v) else
        if NextQuarter (d.label v) (d.label u) then
          -(2+2*(d.deviation u-d.deviation v)+(d.deviation u)^2+(d.deviation v)^2)*
            Real.sin (d.deviation u-d.deviation v) else
          -(4+(d.deviation u+d.deviation v)^2)*Real.cos (d.deviation u-d.deviation v)) := by
    dsimp [f]
    rw [hd.pair_cos hu hv, mul_assoc, bulk_pair_cost]
  have hs : sameSum d.bulk d.label f = sameSum d.bulk d.label (fun u v =>
      loopWeight G u v*(d.deviation u-d.deviation v)^2*Real.cos (d.deviation u-d.deviation v)) := by
    unfold sameSum
    apply pairSum_congr
    intro u hu v hv
    by_cases hj : d.label u = d.label v
    · simp only [hj, if_true]
      rw [hp u hu v hv]
      simp only [hj, if_true]
      ring
    · simp [hj]
  have hn : nextSum d.bulk d.label f = nextSum d.bulk d.label (fun u v =>
      loopWeight G u v*(2-2*(d.deviation u-d.deviation v)+(d.deviation u)^2+(d.deviation v)^2)*
        Real.sin (d.deviation u-d.deviation v)) := by
    unfold nextSum
    apply pairSum_congr
    intro u hu v hv
    by_cases hj : NextQuarter (d.label u) (d.label v)
    · simp only [hj, if_true]
      rw [hp u hu v hv]
      simp only [next_quarter_ne hj, hj, if_false, if_true]
      ring
    · simp [hj]
  have ho : oppSum d.bulk d.label f = oppSum d.bulk d.label (fun u v =>
      -loopWeight G u v*(4+(d.deviation u+d.deviation v)^2)*Real.cos (d.deviation u-d.deviation v)) := by
    unfold oppSum
    apply pairSum_congr
    intro u hu v hv
    by_cases hj : OppQuarter (d.label u) (d.label v)
    · simp only [hj, if_true]
      rw [hp u hu v hv]
      simp only [hj.1, hj.2.1, hj.2.2, if_false]
      ring
    · simp [hj]
  have hpart := pairSum_partition d.bulk d.label f hf
  rw [hs, hn, ho] at hpart
  exact hpart

theorem Clustered.deviation_difference_bound {d : ClusterData V} {θ : V → ℝ}
    {h ρ α β : ℝ} (hd : Clustered d θ h ρ α β)
    {u v : V} (hu : u ∈ d.bulk) (hv : v ∈ d.bulk) :
    |d.deviation u-d.deviation v| ≤ 2*h := by
  have he : d.deviation u-d.deviation v = d.offset u-d.offset v := by
    dsimp [ClusterData.deviation]
    ring
  rw [he]
  calc
    _ ≤ |d.offset u|+|d.offset v| := abs_sub _ _
    _ ≤ 2*h := by linarith [hd.offset_bound u hu, hd.offset_bound v hv]

theorem next_difference_square_le (d : ClusterData V) :
    nextSum d.bulk d.label (fun u v => (d.deviation u-d.deviation v)^2) ≤
      2*(Fintype.card V : ℝ)*(∑ u ∈ d.bulk, (d.deviation u)^2) := by
  have hnext := nextSum_le_pairSum d.bulk d.label (fun u _ v _ => sq_nonneg (d.deviation u-d.deviation v))
  have hcenter := centered_square_difference d.bulk d.deviation d.sum_deviation_eq_zero
  have hb : (d.bulk.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ d.bulk
  have hs : 0 ≤ ∑ u ∈ d.bulk, (d.deviation u)^2 := Finset.sum_nonneg (fun u _ => sq_nonneg _)
  change _ ≤ _ at hnext
  dsimp [pairSum] at hnext
  rw [hcenter] at hnext
  nlinarith only [hnext, mul_le_mul_of_nonneg_right hb hs]

theorem next_deviation_squares_le (d : ClusterData V) :
    nextSum d.bulk d.label (fun u v => (d.deviation u)^2+(d.deviation v)^2) ≤
      2*(Fintype.card V : ℝ)*(∑ u ∈ d.bulk, (d.deviation u)^2) := by
  have hnext := nextSum_le_pairSum d.bulk d.label
    (fun u _ v _ => add_nonneg (sq_nonneg (d.deviation u)) (sq_nonneg (d.deviation v)))
  have hall : pairSum d.bulk (fun u v => (d.deviation u)^2+(d.deviation v)^2) =
      2*(d.bulk.card : ℝ)*(∑ u ∈ d.bulk, (d.deviation u)^2) := by
    simp only [pairSum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hall] at hnext
  have hb : (d.bulk.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ d.bulk
  have hs : 0 ≤ ∑ u ∈ d.bulk, (d.deviation u)^2 := Finset.sum_nonneg (fun u _ => sq_nonneg _)
  nlinarith only [hnext, mul_le_mul_of_nonneg_right hb hs]

/-- Taylor-stage bound from the actual equilibrium equations. The harmless
factor-two relaxation permits simpler pair counting; the final use has h≤1/64. -/
theorem bulk_form_taylor_estimate {G : SimpleGraph V} {θ : V → ℝ}
    {d : ClusterData V} {h ρ α β : ℝ} (heq : Equilibrium G θ)
    (hd : Clustered d θ h ρ α β) (hh : 0 ≤ h) (hh32 : h ≤ 1/32) (hα : 0 ≤ α) :
    bulkForm G θ d ≤
      3*sameSum d.bulk d.label (fun u v => (d.deviation u-d.deviation v)^2) -
      4*nextSum d.bulk d.label (fun u v => loopWeight G u v*(d.deviation u-d.deviation v)^2) -
      (4-8*h^2)*oppSum d.bulk d.label (loopWeight G) +
      ((40/3 : ℝ)*h+(16/3 : ℝ)*h^2)*(Fintype.card V : ℝ)*
        (∑ u ∈ d.bulk, (d.deviation u)^2) +
      4*α*(Fintype.card V : ℝ)*(d.exceptional.card : ℝ) := by
  let t := d.deviation
  let w := loopWeight G
  let A := sameSum d.bulk d.label (fun u v => (t u-t v)^2)
  let D := nextSum d.bulk d.label (fun u v => w u v*(t u-t v)^2)
  let O := oppSum d.bulk d.label w
  let N := nextSum d.bulk d.label (fun u v => w u v*(t u-t v)*Real.cos (t u-t v))
  let H := nextSum d.bulk d.label (fun u v => (t u-t v)^2)
  let J := nextSum d.bulk d.label (fun u v => (t u)^2+(t v)^2)
  let C : ℝ := (8/3)*h+(8/3)*h^2
  have hdelta (u : V) (hu : u ∈ d.bulk) (v : V) (hv : v ∈ d.bulk) :
      |t u-t v| ≤ 2*h := hd.deviation_difference_bound hu hv
  have hs := sameSum_mono d.bulk d.label (fun u _ v _ =>
    bulk_same_cost_le (a := t u) (b := t v) (loopWeight_nonneg G u v) (loopWeight_le_one G u v))
  have hn := nextSum_mono d.bulk d.label (fun u hu v hv =>
    bulk_adjacent_cost_le (a := t u) (b := t v) (loopWeight_nonneg G u v)
      (loopWeight_le_one G u v) hh hh32 (hdelta u hu v hv))
  have hnleft : nextSum d.bulk d.label (fun u v =>
      2*w u v*(2-2*(t u-t v)+(t u)^2+(t v)^2)*Real.sin (t u-t v)) =
      2*nextSum d.bulk d.label (fun u v =>
        w u v*(2-2*(t u-t v)+(t u)^2+(t v)^2)*Real.sin (t u-t v)) := by
    simp only [nextSum, pairSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hj : NextQuarter (d.label u) (d.label v) <;> simp [hj] <;> ring
  have hnright : nextSum d.bulk d.label (fun u v =>
      4*w u v*(t u-t v)*Real.cos (t u-t v)-4*w u v*(t u-t v)^2 +
      C*(t u-t v)^2+4*h*((t u)^2+(t v)^2)) = 4*N-4*D+C*H+4*h*J := by
    dsimp [N, D, H, J]
    simp only [nextSum, pairSum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hj : NextQuarter (d.label u) (d.label v) <;> simp [hj] <;> ring
  change nextSum d.bulk d.label (fun u v =>
      2*w u v*(2-2*(t u-t v)+(t u)^2+(t v)^2)*Real.sin (t u-t v)) ≤
    nextSum d.bulk d.label (fun u v =>
      4*w u v*(t u-t v)*Real.cos (t u-t v)-4*w u v*(t u-t v)^2 +
      C*(t u-t v)^2+4*h*((t u)^2+(t v)^2)) at hn
  rw [hnleft, hnright] at hn
  have ho := oppSum_mono d.bulk d.label (fun u hu v hv =>
    bulk_opposite_cost_le (a := t u) (b := t v) (loopWeight_nonneg G u v)
      hh hh32 (hdelta u hu v hv))
  have horight : oppSum d.bulk d.label (fun u v => -(4-8*h^2)*w u v) = -(4-8*h^2)*O := by
    dsimp [O]
    simp only [oppSum, pairSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hj : OppQuarter (d.label u) (d.label v) <;> simp [hj]
  change oppSum d.bulk d.label (fun u v =>
      -w u v*(4+(t u+t v)^2)*Real.cos (t u-t v)) ≤
      oppSum d.bulk d.label (fun u v => -(4-8*h^2)*w u v) at ho
  rw [horight] at ho
  have hsamedsin : sameSum d.bulk d.label (fun u v =>
      w u v*(t u-t v)*Real.sin (t u-t v)) ≤ A := by
    apply sameSum_mono
    intro u hu v hv
    have hsmall := small_phase_estimates hh hh32 (hdelta u hu v hv)
    have hw := mul_le_mul_of_nonneg_right (loopWeight_le_one G u v) hsmall.1
    nlinarith only [hw, hsmall.2.1]
  have hoppsin : 0 ≤ oppSum d.bulk d.label (fun u v =>
      w u v*(t u-t v)*Real.sin (t u-t v)) := by
    apply oppSum_nonneg
    intro u hu v hv
    have hsmall := small_phase_estimates hh hh32 (hdelta u hu v hv)
    have hw := mul_nonneg (loopWeight_nonneg G u v) hsmall.1
    nlinarith only [hw]
  have hcancel := bulk_equilibrium_cancellation heq hd
  change N = _ at hcancel
  have hN : 4*N ≤ 2*A+4*bulkResidual G θ d := by
    nlinarith only [hcancel, hsamedsin, hoppsin]
  have hR : bulkResidual G θ d ≤ α*(Fintype.card V : ℝ)*(d.exceptional.card : ℝ) :=
    (le_abs_self _).trans (hd.bulkResidual_abs_le hα)
  have hH := next_difference_square_le d
  have hJ := next_deviation_squares_le d
  change H ≤ _ at hH
  change J ≤ _ at hJ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCH := mul_le_mul_of_nonneg_left hH hC
  have hhJ := mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ 4*h)
  have he := bulkForm_expansion (G := G) hd
  change bulkForm G θ d =
    sameSum d.bulk d.label (fun u v => w u v*(t u-t v)^2*Real.cos (t u-t v)) +
    2*nextSum d.bulk d.label (fun u v =>
      w u v*(2-2*(t u-t v)+(t u)^2+(t v)^2)*Real.sin (t u-t v)) +
    oppSum d.bulk d.label (fun u v => -w u v*(4+(t u+t v)^2)*Real.cos (t u-t v)) at he
  change sameSum d.bulk d.label (fun u v => w u v*(t u-t v)^2*Real.cos (t u-t v)) ≤ A at hs
  change bulkForm G θ d ≤ 3*A-4*D-(4-8*h^2)*O+
    ((40/3 : ℝ)*h+(16/3 : ℝ)*h^2)*(Fintype.card V : ℝ)*
      (∑ u ∈ d.bulk, (t u)^2)+4*α*(Fintype.card V : ℝ)*(d.exceptional.card : ℝ)
  dsimp [C] at hn hCH
  change ((8/3 : ℝ)*h+(8/3 : ℝ)*h^2)*H ≤
    ((8/3 : ℝ)*h+(8/3 : ℝ)*h^2)*(2*(Fintype.card V : ℝ)*∑ u ∈ d.bulk, (t u)^2) at hCH
  change 4*h*J ≤ 4*h*(2*(Fintype.card V : ℝ)*∑ u ∈ d.bulk, (t u)^2) at hhJ
  linear_combination hs + hn + ho + hN + 4*hR + hCH + hhJ + he

/-- The complete bulk estimate at the radius needed for the final theorem.
The exceptional error uses the actual number of exceptional vertices. -/
theorem bulk_form_bound {G : SimpleGraph V} {θ : V → ℝ}
    {d : ClusterData V} {h ρ α β η : ℝ} (heq : Equilibrium G θ)
    (hd : Clustered d θ h ρ α β) (hn : 0 < (Fintype.card V : ℝ))
    (hh : 0 ≤ h) (hh64 : h ≤ 1/64) (hα : 0 ≤ α) (hαh : α ≤ h/2)
    (hη : 0 ≤ η)
    (hdegree : (3/4 : ℝ)-η ≤ ((G.minDegree : ℝ)+1)/(Fintype.card V : ℝ)) :
    bulkForm G θ d ≤ (-1/4+22*(ρ+η))*(Fintype.card V : ℝ)*
      (∑ u ∈ d.bulk, (d.deviation u)^2) +
      22*α*(Fintype.card V : ℝ)*(d.exceptional.card : ℝ) := by
  let n : ℝ := Fintype.card V
  let S := ∑ u ∈ d.bulk, (d.deviation u)^2
  let A := sameSum d.bulk d.label (fun u v => (d.deviation u-d.deviation v)^2)
  let D := nextSum d.bulk d.label (fun u v => (d.deviation u-d.deviation v)^2)
  let W := nextSum d.bulk d.label (fun u v => loopWeight G u v*(d.deviation u-d.deviation v)^2)
  let M := nextSum d.bulk d.label (fun u v => (1-loopWeight G u v)*(d.deviation u-d.deviation v)^2)
  let O := oppSum d.bulk d.label (loopWeight G)
  have hh32 : h ≤ 1/32 := by linarith
  have ht := bulk_form_taylor_estimate heq hd hh hh32 hα
  change bulkForm G θ d ≤ 3*A-4*W-(4-8*h^2)*O+
    ((40/3 : ℝ)*h+(16/3 : ℝ)*h^2)*n*S+4*α*n*(d.exceptional.card : ℝ) at ht
  have hlo (j : Fin 4) : (1/4-ρ)*n ≤ ((clusterFiber d.bulk d.label j).card : ℝ) := hd.cluster_lower j
  have hhi (j : Fin 4) : ((clusterFiber d.bulk d.label j).card : ℝ) ≤ (1/4+ρ)*n := hd.cluster_upper j
  have hcount := bulk_unweighted_coercivity d.bulk d.label d.deviation n ρ hlo hhi d.sum_deviation_eq_zero
  change 3*A-4*D ≤ (-1/2+14*ρ)*n*S at hcount
  have hdev (u : V) (hu : u ∈ d.bulk) : (d.deviation u)^2 ≤ (h+α)^2 := by
    have ha : |d.deviation u| ≤ h+α := by
      dsimp [ClusterData.deviation]
      calc
        _ ≤ |d.offset u|+|d.meanOffset| := abs_sub _ _
        _ ≤ h+α := by linarith [hd.offset_bound u hu, hd.mean_bound]
    calc
      _ = |d.deviation u|^2 := (sq_abs _).symm
      _ ≤ (h+α)^2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hmissing := missing_adjacent_bound G d.bulk d.label d.deviation ρ η (h+α) hn hdegree hlo hdev
  change M ≤ 2*(η+ρ)*n*S+2*(h+α)^2*O at hmissing
  have hsplit : D = W+M := by
    dsimp [D, W, M]
    simp only [nextSum, pairSum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hj : NextQuarter (d.label u) (d.label v) <;> simp [hj] <;> ring
  have hrough : bulkForm G θ d ≤
      (-1/2+22*ρ+8*η+(40/3 : ℝ)*h+(16/3 : ℝ)*h^2)*n*S -
      (4-8*h^2-8*(h+α)^2)*O+4*α*n*(d.exceptional.card : ℝ) := by
    nlinarith only [ht, hcount, hmissing, hsplit]
  have hS : 0 ≤ S := Finset.sum_nonneg (fun u _ => sq_nonneg _)
  have hnS : 0 ≤ n*S := mul_nonneg hn.le hS
  have hO : 0 ≤ O := oppSum_nonneg d.bulk d.label (fun u _ v _ => loopWeight_nonneg G u v)
  have hh2 : h^2 ≤ (1/64 : ℝ)^2 := by nlinarith
  have hα2 : (h+α)^2 ≤ (3/2 : ℝ)^2*h^2 := by nlinarith
  have hcoef : 0 ≤ 4-8*h^2-8*(h+α)^2 := by nlinarith only [hh2, hα2]
  have hneg := mul_nonneg hcoef hO
  have herr : (40/3 : ℝ)*h+(16/3 : ℝ)*h^2 ≤ 1/4 := by nlinarith only [hh64, hh2]
  have hscaled := mul_le_mul_of_nonneg_right herr hnS
  have hηscaled := mul_nonneg hη hnS
  have hαscaled : 0 ≤ α*n*(d.exceptional.card : ℝ) := by positivity
  change bulkForm G θ d ≤ (-1/4+22*(ρ+η))*n*S+22*α*n*(d.exceptional.card : ℝ)
  nlinarith only [hrough, hneg, hscaled, hηscaled, hαscaled]

end Kuramoto
