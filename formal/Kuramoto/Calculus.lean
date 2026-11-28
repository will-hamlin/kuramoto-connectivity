import Kuramoto.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.BigOperators.Field

open scoped BigOperators Topology
open Filter

namespace Kuramoto

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V]

theorem hasDerivAt_energy_perturb (G : SimpleGraph V) (θ q : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s => energy G (perturb θ q s))
      (firstVariation G (perturb θ q t) q) t := by
  classical
  have hp (u v : V) : HasDerivAt
      (fun s => Real.cos ((θ u + s * q u) - (θ v + s * q v)))
      (-Real.sin ((θ u + t * q u) - (θ v + t * q v)) * (q u - q v)) t := by
    convert (((hasDerivAt_const t (θ u)).add ((hasDerivAt_id t).mul_const (q u))).sub
      ((hasDerivAt_const t (θ v)).add ((hasDerivAt_id t).mul_const (q v)))).cos using 1 <;> simp
  have he (u v : V) : HasDerivAt
      (fun s => if G.Adj u v then Real.cos ((θ u + s * q u) - (θ v + s * q v)) else 0)
      (if G.Adj u v then -Real.sin ((θ u + t * q u) - (θ v + t * q v)) * (q u - q v) else 0) t := by
    by_cases h : G.Adj u v
    · simpa [h] using hp u v
    · simpa [h] using hasDerivAt_const t (0 : ℝ)
  convert ((HasDerivAt.sum fun u _ => HasDerivAt.sum fun v _ => he u v).const_mul
    (-(1 / 2 : ℝ))) using 1
  dsimp [firstVariation, perturb]
  have hs : (∑ u, ∑ v, if G.Adj u v then
      -Real.sin (θ u + t * q u - (θ v + t * q v)) * (q u - q v) else 0) =
      -(∑ u, ∑ v, if G.Adj u v then
        Real.sin (θ u + t * q u - (θ v + t * q v)) * (q u - q v) else 0) := by
    simp_rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : G.Adj u v <;> simp [h, neg_mul]
  rw [hs]
  ring

/-- First-order necessary condition from actual local minimality. -/
theorem localMin_firstVariation_eq_zero {G : SimpleGraph V} {θ : V → ℝ}
    (h : IsLocalMin (energy G) θ) (q : V → ℝ) : firstVariation G θ q = 0 := by
  simpa using (isLocalMin_along_perturb h q).hasDerivAt_eq_zero
    (hasDerivAt_energy_perturb G θ q 0)

theorem firstVariation_eq_vertex_sum (G : SimpleGraph V) (θ q : V → ℝ) :
    firstVariation G θ q =
      ∑ u, q u * ∑ v, if G.Adj u v then Real.sin (θ u - θ v) else 0 := by
  classical
  have hsplit : (∑ u, ∑ v, if G.Adj u v then
      Real.sin (θ u - θ v) * (q u - q v) else 0) =
      (∑ u, ∑ v, if G.Adj u v then Real.sin (θ u - θ v) * q u else 0) -
      (∑ u, ∑ v, if G.Adj u v then Real.sin (θ u - θ v) * q v else 0) := by
    simp_rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : G.Adj u v <;> simp [h, mul_sub]
  have hswap : (∑ u, ∑ v, if G.Adj u v then Real.sin (θ u - θ v) * q v else 0) =
      -(∑ u, ∑ v, if G.Adj u v then Real.sin (θ u - θ v) * q u else 0) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : G.Adj u v
    · have h' : G.Adj v u := G.symm h
      simp only [h, h', if_true]
      rw [show θ v - θ u = -(θ u - θ v) by ring, Real.sin_neg]
      ring
    · have h' : ¬G.Adj v u := fun hv => h (G.symm hv)
      simp [h, h']
  dsimp [firstVariation]
  rw [hsplit, hswap]
  have hm : (∑ u, q u * ∑ v, if G.Adj u v then Real.sin (θ u - θ v) else 0) =
      ∑ u, ∑ v, if G.Adj u v then Real.sin (θ u - θ v) * q u else 0 := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : G.Adj u v <;> simp [h, mul_comm]
  rw [hm]
  ring

/-- The original per-vertex equilibrium equations, derived from local minimality. -/
theorem localMin_equilibrium {G : SimpleGraph V} {θ : V → ℝ}
    (h : IsLocalMin (energy G) θ) (u : V) :
    ∑ v, (if G.Adj u v then Real.sin (θ v - θ u) else 0) = 0 := by
  classical
  have hh := localMin_firstVariation_eq_zero h (fun v => if v = u then 1 else 0)
  rw [firstVariation_eq_vertex_sum] at hh
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hh
  have hneg : (∑ v, if G.Adj u v then Real.sin (θ v - θ u) else 0) =
      -(∑ v, if G.Adj u v then Real.sin (θ u - θ v) else 0) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases ha : G.Adj u v
    · simp only [ha, if_true]
      rw [show θ v - θ u = -(θ u - θ v) by ring, Real.sin_neg]
    · simp [ha]
  rw [hneg, hh, neg_zero]

private theorem cos_symmetric_difference (a b : ℝ) :
    -(1 / 2 : ℝ) * Real.cos (a + b) - (1 / 2 : ℝ) * Real.cos (a - b) +
      Real.cos a = 2 * Real.cos a * Real.sin (b / 2) ^ 2 := by
  rw [Real.cos_add, Real.cos_sub, Real.sin_sq_eq_half_sub]
  have hb : 2 * (b / 2) = b := by ring
  rw [hb]
  ring

private theorem sin_mul_half_quotient_limit (d : ℝ) :
    Tendsto (fun t : ℝ => Real.sin (t * d / 2) / t)
      (𝓝[≠] 0) (𝓝 (d / 2)) := by
  have hd : HasDerivAt (fun t : ℝ => Real.sin (t * d / 2)) (d / 2) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).mul_const d).div_const 2).sin using 1 <;> simp
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero

/-- Exact symmetric difference; no differentiability approximation is involved. -/
theorem energy_symmetric_difference (G : SimpleGraph V) (θ q : V → ℝ) (t : ℝ) :
    energy G (perturb θ q t) + energy G (perturb θ q (-t)) - 2 * energy G θ =
      2 * ∑ u, ∑ v, if G.Adj u v then
        Real.cos (θ u - θ v) * Real.sin (t * (q u - q v) / 2) ^ 2 else 0 := by
  classical
  simp only [energy, perturb]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : G.Adj u v
  · simp only [h, if_true]
    have hp : θ u + t * q u - (θ v + t * q v) =
        (θ u - θ v) + t * (q u - q v) := by ring
    have hm : θ u + -t * q u - (θ v + -t * q v) =
        (θ u - θ v) - t * (q u - q v) := by ring
    rw [hp, hm]
    nlinarith [cos_symmetric_difference (θ u - θ v) (t * (q u - q v))]
  · simp [h]

private noncomputable def symmetricQuotient (G : SimpleGraph V) (θ q : V → ℝ)
    (t : ℝ) : ℝ := by
  classical
  exact 2 * ∑ u, ∑ v, if G.Adj u v then
    Real.cos (θ u - θ v) * (Real.sin (t * (q u - q v) / 2) / t) ^ 2 else 0

private theorem symmetricQuotient_eq (G : SimpleGraph V) (θ q : V → ℝ)
    {t : ℝ} (ht : t ≠ 0) :
    symmetricQuotient G θ q t =
      (energy G (perturb θ q t) + energy G (perturb θ q (-t)) - 2 * energy G θ) / t ^ 2 := by
  classical
  rw [energy_symmetric_difference]
  simp only [symmetricQuotient]
  simp_rw [div_pow, mul_div_assoc, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : G.Adj u v <;> simp [h, mul_div_assoc]

private theorem symmetricQuotient_limit (G : SimpleGraph V) (θ q : V → ℝ) :
    Tendsto (symmetricQuotient G θ q) (𝓝[≠] 0) (𝓝 (quadraticForm G θ q / 2)) := by
  classical
  have he (u v : V) : Tendsto
      (fun t : ℝ => if G.Adj u v then
        Real.cos (θ u - θ v) * (Real.sin (t * (q u - q v) / 2) / t) ^ 2 else 0)
      (𝓝[≠] 0) (𝓝 (if G.Adj u v then
        Real.cos (θ u - θ v) * ((q u - q v) / 2) ^ 2 else 0)) := by
    by_cases h : G.Adj u v
    · simpa [h] using (sin_mul_half_quotient_limit (q u - q v)).pow 2 |>.const_mul
        (Real.cos (θ u - θ v))
    · simp only [h, if_false]
      exact tendsto_const_nhds
  convert (tendsto_finset_sum Finset.univ fun u _ =>
    tendsto_finset_sum Finset.univ fun v _ => he u v).const_mul 2 using 1
  congr 1
  dsimp [quadraticForm]
  simp_rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : G.Adj u v <;> simp [h] <;> ring

/-- The actual local-minimum hypothesis implies the nonnegative Hessian quadratic form.
This also covers degenerate local minima. -/
theorem localMin_quadraticForm_nonneg {G : SimpleGraph V} {θ : V → ℝ}
    (h : IsLocalMin (energy G) θ) (q : V → ℝ) : 0 ≤ quadraticForm G θ q := by
  have hp : ∀ᶠ t : ℝ in 𝓝 0, energy G θ ≤ energy G (perturb θ q t) := by
    simpa only [IsLocalMin, IsMinFilter, perturb_zero] using isLocalMin_along_perturb h q
  have hn : ∀ᶠ t : ℝ in 𝓝 0, energy G θ ≤ energy G (perturb θ q (-t)) := by
    have hc : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa only [neg_zero] using
        (continuous_neg.tendsto (0 : ℝ) : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 (-0)))
    exact hc.eventually hp
  have hq : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 ≤ symmetricQuotient G θ q t := by
    filter_upwards [hp.filter_mono nhdsWithin_le_nhds, hn.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t hpt hnt ht
    have ht' : t ≠ 0 := ht
    rw [symmetricQuotient_eq G θ q ht']
    apply div_nonneg
    · linarith
    · positivity
  have hlim : 0 ≤ quadraticForm G θ q / 2 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (symmetricQuotient_limit G θ q) hq
  linarith

end Kuramoto
