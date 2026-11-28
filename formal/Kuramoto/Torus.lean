import Kuramoto.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-! Transfer from real lifts to the actual phase torus.  The theorem here is a
modeling bridge; it does not supply the synchronization estimate itself. -/

open scoped BigOperators

namespace Kuramoto

variable {V : Type*} [Fintype V]

/-- Energy on the product of genuine angle quotients `ℝ / (2πℤ)`. -/
noncomputable def torusEnergy (G : SimpleGraph V) (θ : V → Real.Angle) : ℝ := by
  classical
  exact -(1 / 2 : ℝ) * ∑ u, ∑ v, if G.Adj u v then (θ u - θ v).cos else 0

def phaseQuotient (θ : V → ℝ) : V → Real.Angle := fun u => (θ u : Real.Angle)

theorem continuous_phaseQuotient : Continuous (phaseQuotient (V := V)) := by
  apply continuous_pi
  intro u
  exact Real.Angle.continuous_coe.comp (continuous_apply u)

@[simp] theorem torusEnergy_phaseQuotient (G : SimpleGraph V) (θ : V → ℝ) :
    torusEnergy G (phaseQuotient θ) = energy G θ := by
  classical
  simp only [torusEnergy, energy, phaseQuotient, ← Real.Angle.coe_sub,
    Real.Angle.cos_coe]

theorem synchronized_iff_phaseQuotient_constant (θ : V → ℝ) :
    Synchronized θ ↔ ∀ u v, phaseQuotient θ u = phaseQuotient θ v := by
  simp only [Synchronized, phaseQuotient]
  constructor
  · intro h u v
    have hc : Real.Angle.cos ((θ u : Real.Angle) - (θ v : Real.Angle)) =
        Real.Angle.cos 0 := by
      simpa only [← Real.Angle.coe_sub, Real.Angle.cos_coe, Real.Angle.cos_zero] using h u v
    have hz := Real.Angle.cos_eq_iff_eq_or_eq_neg.mp hc
    simpa only [neg_zero, or_self, sub_eq_zero] using hz
  · intro h u v
    have hz : ((θ u - θ v : ℝ) : Real.Angle) = 0 := by
      rw [Real.Angle.coe_sub, h u v, sub_self]
    have hc := congrArg Real.Angle.cos hz
    simpa only [Real.Angle.cos_coe, Real.Angle.cos_zero] using hc

/-- Local minima on the torus lift to local minima on real phase space. -/
theorem localMin_torus_lifts {G : SimpleGraph V} {θ : V → ℝ}
    (h : IsLocalMin (torusEnergy G) (phaseQuotient θ)) :
    IsLocalMin (energy G) θ := by
  have hh := h.comp_continuous continuous_phaseQuotient.continuousAt
  simpa only [Function.comp_def, torusEnergy_phaseQuotient] using hh

/-- Exact mission statement on the torus; a proposition, not an asserted result. -/
def TorusSynchronizationBound : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n →
    (3 / 4 : ℝ) - 1 / 2 ^ 601 ≤ connectivity G →
    ∀ θ : Fin n → Real.Angle, IsLocalMin (torusEnergy G) θ → ∀ u v, θ u = θ v

/-- Proving the real-lift target suffices for the user's torus statement. -/
theorem torusSynchronizationBound_of_real (h : ExplicitSynchronizationBound) :
    TorusSynchronizationBound := by
  intro n G hn hc θ hmin
  let φ : Fin n → ℝ := fun u => (θ u).toReal
  have hφ : phaseQuotient φ = θ := by
    funext u
    exact Real.Angle.coe_toReal (θ u)
  have hminφ : IsLocalMin (energy G) φ :=
    localMin_torus_lifts (hφ.symm ▸ hmin)
  have hs := h n G hn hc φ hminφ
  simpa only [hφ] using (synchronized_iff_phaseQuotient_constant φ).mp hs

end Kuramoto
