import Kuramoto.Torus

/-! The critical threshold for the local-minimum definition of synchronization.
Connectivity is `minDegree/(n-1)`, and the infimum ranges over the natural
parameter interval [0,1]. The generic infimum lemma does not assert that any
particular candidate threshold is sufficient. -/

namespace Kuramoto

/-- Every graph at or above c has only synchronized local minima on the phase torus. -/
def SynchronizingThreshold (c : ℝ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n → c ≤ connectivity G →
    ∀ θ : Fin n → Real.Angle, IsLocalMin (torusEnergy G) θ → ∀ u v, θ u = θ v

def sufficientThresholds : Set ℝ :=
  {c | 0 ≤ c ∧ c ≤ 1 ∧ SynchronizingThreshold c}

/-- Critical connectivity under the stated landscape/local-minimum convention. -/
noncomputable def criticalConnectivity : ℝ := sInf sufficientThresholds

theorem sufficientThresholds_bddBelow : BddBelow sufficientThresholds := by
  refine ⟨0, ?_⟩
  intro c hc
  exact hc.1

/-- A universal sufficient threshold gives the advertised upper bound on the infimum. -/
theorem criticalConnectivity_le_of_sufficient {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hc : SynchronizingThreshold c) :
    criticalConnectivity ≤ c := by
  exact csInf_le sufficientThresholds_bddBelow ⟨hc0, hc1, hc⟩

theorem synchronizingThreshold_mono {c d : ℝ}
    (hc : SynchronizingThreshold c) (hcd : c ≤ d) : SynchronizingThreshold d := by
  intro n G hn hd θ hmin
  exact hc n G hn (hcd.trans hd) θ hmin

/-- The previously defined fixed torus target is exactly threshold sufficiency. -/
theorem torusSynchronizationBound_iff_sufficient :
    TorusSynchronizationBound ↔ SynchronizingThreshold ((3/4 : ℝ)-1/2^601) := Iff.rfl

end Kuramoto
