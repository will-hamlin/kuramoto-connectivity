import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Exact real-valued constants and the scalar last step of the proposed proof.
These are auxiliary results, not the synchronization theorem. No graph-analytic
estimate is assumed silently: the assembly lemma lists its estimates explicitly.
-/

namespace Kuramoto
namespace Parameters

noncomputable def h : ℝ := 1 / 2^6
noncomputable def ρ : ℝ := 1 / 2^40
noncomputable def α : ℝ := 1 / 2^40
noncomputable def β : ℝ := 1 / 2^40
noncomputable def ε : ℝ := 1 / 2^43
noncomputable def γ : ℝ := 1 / 2^298
noncomputable def ηcl : ℝ := 1 / 2^600
noncomputable def η : ℝ := 1 / 2^601
noncomputable def κ : ℝ := h^2 / 320000
noncomputable def τ : ℝ := κ / 96
noncomputable def w : ℝ := ε / 64
noncomputable def r : ℝ := ε^2 / 1024

theorem eta_pos : 0 < η := by norm_num [η]
theorem h_pos : 0 < h := by norm_num [h]
theorem bulk_h : h < 1/32 := by norm_num [h]
theorem exceptional_h : h ≤ 1/4 := by norm_num [h]
theorem offset_bound : α ≤ h/2 := by norm_num [α, h]

theorem epsilon_min : ε = min (1/16) (min (h/2) (min (ρ/4) (min (β/8) (α/8)))) := by
  norm_num [ε, h, ρ, β, α]
theorem gamma_power : γ = ε^6 / 2^40 := by norm_num [γ, ε]
theorem clustering_power : ηcl = γ^2/16 := by norm_num [ηcl, γ]
theorem clustering_allowance : η ≤ ηcl := by norm_num [η, ηcl]
theorem order_parameter_domain : ηcl ≤ 1/64 := by norm_num [ηcl]
theorem degree_allowance : ηcl ≤ γ := by norm_num [ηcl, γ]
theorem epsilon_domain : ε ≤ 1/16 := by norm_num [ε]
theorem retained_degree_error : r ≤ ε := by norm_num [r, ε]
theorem good_vertex_fraction : 34*γ/(r*w*w) < 1/1024 := by norm_num [γ, r, w, ε]
theorem quarter_angle_exception : (3/64 : ℝ)+8*γ/ε^2 < 1/16 := by norm_num [γ, ε]
theorem remaining_vertices : (1/2 : ℝ)-2*γ > 1/4 := by norm_num [γ]
theorem good_degree : (1/4 : ℝ)-r > 1/8 := by norm_num [r, ε]
theorem cluster_mass_error : 3*ε ≤ ρ := by norm_num [ε, ρ]
theorem cluster_exceptional_error : 4*ε ≤ β := by norm_num [ε, β]
theorem mean_offset_bound : ε+4*ε*h/(1-4*ε) ≤ α/2 := by norm_num [ε, h, α]
theorem eta_below_tau : η ≤ τ := by norm_num [η, τ, κ, h]
theorem rho_below_tau : ρ ≤ τ := by norm_num [ρ, τ, κ, h]
theorem alpha_below_tau : α ≤ τ := by norm_num [α, τ, κ, h]
theorem beta_below_tau : β ≤ τ := by norm_num [β, τ, κ, h]
theorem kappa_exact : κ = 1/1310720000 := by norm_num [κ, h]
theorem kappa_pos : 0 < κ := by norm_num [κ, h]
theorem tau_exact : τ = 1/125829120000 := by norm_num [τ, κ, h]
theorem repair_total_mass : (3/4 : ℝ)-9*τ ≥ 23/32 := by norm_num [τ, κ, h]
theorem exceptional_perturbation : 48*τ = κ/2 := by norm_num [τ, κ, h]
theorem bulk_negative_coefficient : (1/4 : ℝ)-22*(ρ+η) ≥ 1/8 := by norm_num [ρ, η]
theorem exceptional_negative_coefficient : κ-22*α-4*β ≥ κ/2 := by norm_num [κ, h, α, β]
theorem final_degree_contradiction : (3/4 : ℝ)-η > 1/4+ρ := by norm_num [η, ρ]
theorem auxiliary_square_bound : 12*(17/64 : ℝ)^2 < 1 := by norm_num
theorem ideal_mass_rational_gap : (23/32 : ℝ)-567/800 = 1/100 := by norm_num
theorem sqrt_two_rational_enclosure : (567/800 : ℝ)^2 > 1/2 := by norm_num
theorem bulk_endpoint_remainder : (20/3 : ℝ)*(1/32)+(8/3)*(1/32)^2 = 27/128 := by norm_num
theorem opposite_coefficient : (4 : ℝ)-26*(1/32)^2 = 2035/512 := by norm_num

end Parameters

/-- The exact finite-size conversion between the two connectivity conventions. -/
theorem connectivity_normalization {n δ : ℝ} (hn : 1 < n) (hδ : δ ≤ n-1) :
    δ/(n-1) ≤ (δ+1)/n := by
  apply (div_le_div_iff₀ (by linarith : 0 < n-1) (by linarith : 0 < n)).2
  nlinarith

/-- Transport a lower threshold from delta/(n-1) to (delta+1)/n. -/
theorem threshold_normalization {n δ c : ℝ} (hn : 1 < n) (hδ : δ ≤ n-1)
    (hc : c ≤ δ/(n-1)) : c ≤ (δ+1)/n :=
  hc.trans (connectivity_normalization hn hδ)

/-- The purely scalar consequence of the assembled Hessian estimates.
`s` denotes the nonnegative quantity called `sigma^2` in the manuscript.
Obtaining `hupper` for a graph is a separate analytic obligation. -/
theorem vanishing_of_assembled_estimate {n s b q : ℝ}
    (hn : 0 < n) (hs : 0 ≤ s) (hb : 0 ≤ b) (hβ : b ≤ Parameters.β)
    (hq : 0 ≤ q)
    (hupper : q ≤ (-1/4+22*(Parameters.ρ+Parameters.η))*n^2*s +
      n^2*b*(22*Parameters.α-Parameters.κ+4*b)) : s = 0 ∧ b = 0 := by
  have hn2 : 0 < n^2 := sq_pos_of_pos hn
  have hc := Parameters.bulk_negative_coefficient
  have hd := Parameters.exceptional_negative_coefficient
  have hk := Parameters.kappa_pos
  have hbcoef : 22*Parameters.α-Parameters.κ+4*b ≤ -Parameters.κ/2 := by
    linarith
  have hscoef : -1/4+22*(Parameters.ρ+Parameters.η) ≤ (-1/8 : ℝ) := by
    linarith
  have hn2s : 0 ≤ n^2*s := mul_nonneg (le_of_lt hn2) hs
  have hn2b : 0 ≤ n^2*b := mul_nonneg (le_of_lt hn2) hb
  have hfirst := mul_le_mul_of_nonneg_right hscoef hn2s
  have hsecond := mul_le_mul_of_nonneg_left hbcoef hn2b
  have hnegative : q ≤ -(1/8)*n^2*s -(Parameters.κ/2)*n^2*b := by
    nlinarith [hfirst, hsecond]
  have hs_zero : n^2*s = 0 := by
    have hkb : 0 ≤ (Parameters.κ/2)*(n^2*b) := mul_nonneg (by positivity) hn2b
    nlinarith
  have hb_zero : n^2*b = 0 := by
    have : (Parameters.κ/2)*(n^2*b) ≤ 0 := by nlinarith
    nlinarith
  constructor
  · exact (mul_eq_zero.mp hs_zero).resolve_left (ne_of_gt hn2)
  · exact (mul_eq_zero.mp hb_zero).resolve_left (ne_of_gt hn2)

end Kuramoto
