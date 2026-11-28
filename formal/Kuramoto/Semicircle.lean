import Kuramoto.Calculus
import Kuramoto.Torus
import Mathlib.Combinatorics.SimpleGraph.Path

open scoped BigOperators Classical

namespace Kuramoto

variable {V : Type*} [Fintype V]

/-- The original Kuramoto equilibrium equations, with no stability condition. -/
def Equilibrium (G : SimpleGraph V) (θ : V → ℝ) : Prop :=
  ∀ u, ∑ v, (if G.Adj u v then Real.sin (θ v - θ u) else 0) = 0

theorem equilibrium_of_localMin {G : SimpleGraph V} {θ : V → ℝ}
    (h : IsLocalMin (energy G) θ) : Equilibrium G θ :=
  fun u => localMin_equilibrium h u

/-- Maximum principle for an equilibrium whose real lifts occupy an interval
strictly shorter than a semicircle. -/
theorem equilibrium_constant_of_short_interval {G : SimpleGraph V} {θ : V → ℝ}
    (hc : G.Connected) (heq : Equilibrium G θ) {a b : ℝ}
    (hwidth : b - a < Real.pi) (hphase : ∀ u, a ≤ θ u ∧ θ u ≤ b) :
    ∀ u v, θ u = θ v := by
  classical
  letI : Nonempty V := hc.nonempty
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ θ Finset.univ_nonempty
  have hmax (u : V) : θ u ≤ θ m := hm u (Finset.mem_univ u)
  have hprop (u v : V) (huv : G.Adj u v) (hu : θ u = θ m) : θ v = θ m := by
    have hdiff (w : V) : -Real.pi < θ w - θ u := by
      have hw := (hphase w).1
      have hu' := (hphase u).2
      linarith
    have hnonpos (w : V) :
        (if G.Adj u w then Real.sin (θ w - θ u) else 0) ≤ 0 := by
      split_ifs
      · apply Real.sin_nonpos_of_nonnpos_of_neg_pi_le
        · have hw := hmax w
          rw [hu]
          linarith
        · exact (hdiff w).le
      · rfl
    have hz : ∀ w ∈ (Finset.univ : Finset V),
        (if G.Adj u w then Real.sin (θ w - θ u) else 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos (fun w _ => hnonpos w)).mp (heq u)
    have hsin : Real.sin (θ v - θ u) = 0 := by
      simpa only [huv, if_true] using hz v (Finset.mem_univ v)
    have hupper : θ v - θ u < Real.pi := by
      have hv := hmax v
      have hpi := Real.pi_pos
      rw [hu]
      linarith
    have hzero := (Real.sin_eq_zero_iff_of_lt_of_lt (hdiff v) hupper).mp hsin
    linarith
  have hwalk : ∀ {u v : V}, G.Walk u v → θ u = θ m → θ v = θ m := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons u v w huv p ih =>
      intro hu
      exact ih (hprop u v huv hu)
  have hall (v : V) : θ v = θ m := by
    obtain ⟨p⟩ := hc m v
    exact hwalk p rfl
  intro u v
  exact (hall u).trans (hall v).symm

theorem localMin_synchronized_of_short_interval {G : SimpleGraph V} {θ : V → ℝ}
    (hc : G.Connected) (hmin : IsLocalMin (energy G) θ) {a b : ℝ}
    (hwidth : b - a < Real.pi) (hphase : ∀ u, a ≤ θ u ∧ θ u ≤ b) :
    Synchronized θ := by
  have he := equilibrium_constant_of_short_interval hc (equilibrium_of_localMin hmin)
    hwidth hphase
  intro u v
  simp [he u v]

/-- The open-semicircle criterion for arbitrary phase lifts, using canonical
representatives of the angle quotient before applying the maximum principle. -/
theorem equilibrium_synchronized_of_cos_pos {G : SimpleGraph V} {θ : V → ℝ}
    (hc : G.Connected) (heq : Equilibrium G θ) (hcos : ∀ u, 0 < Real.cos (θ u)) :
    Synchronized θ := by
  classical
  letI : Nonempty V := hc.nonempty
  let φ : V → ℝ := fun u => (θ u : Real.Angle).toReal
  have hφ (u : V) : -(Real.pi / 2) < φ u ∧ φ u < Real.pi / 2 := by
    apply abs_lt.mp
    exact Real.Angle.cos_pos_iff_abs_toReal_lt_pi_div_two.mp (hcos u)
  have hsin (u v : V) : Real.sin (φ v - φ u) = Real.sin (θ v - θ u) := by
    calc
      Real.sin (φ v - φ u) = Real.Angle.sin ((φ v - φ u : ℝ) : Real.Angle) := rfl
      _ = Real.Angle.sin ((θ v : Real.Angle) - (θ u : Real.Angle)) := by
        simp [φ]
      _ = Real.sin (θ v - θ u) := rfl
  have heqφ : Equilibrium G φ := by
    intro u
    simp_rw [hsin]
    exact heq u
  obtain ⟨imin, _, hmin⟩ := Finset.exists_min_image Finset.univ φ Finset.univ_nonempty
  obtain ⟨imax, _, hmax⟩ := Finset.exists_max_image Finset.univ φ Finset.univ_nonempty
  have hw : φ imax - φ imin < Real.pi := by
    have hl := (hφ imin).1
    have hu := (hφ imax).2
    linarith
  have hconst := equilibrium_constant_of_short_interval hc heqφ hw
    (fun u => ⟨hmin u (Finset.mem_univ u), hmax u (Finset.mem_univ u)⟩)
  apply (synchronized_iff_phaseQuotient_constant θ).mpr
  intro u v
  change (θ u : Real.Angle) = (θ v : Real.Angle)
  calc
    (θ u : Real.Angle) = (φ u : Real.Angle) := (Real.Angle.coe_toReal _).symm
    _ = (φ v : Real.Angle) := congrArg (fun x : ℝ => (x : Real.Angle)) (hconst u v)
    _ = (θ v : Real.Angle) := Real.Angle.coe_toReal _

theorem equilibrium_synchronized_of_rotated_cos_pos {G : SimpleGraph V} {θ : V → ℝ}
    (hc : G.Connected) (heq : Equilibrium G θ) (c : ℝ)
    (hcos : ∀ u, 0 < Real.cos (θ u - c)) : Synchronized θ := by
  have heq' : Equilibrium G (fun u => θ u - c) := by
    intro u
    simpa only [sub_sub_sub_cancel_right] using heq u
  have hs := equilibrium_synchronized_of_cos_pos hc heq' hcos
  intro u v
  simpa only [sub_sub_sub_cancel_right] using hs u v

end Kuramoto
