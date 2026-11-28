import Kuramoto.ClusteringPrune
import Kuramoto.PhaseGeometry
import Kuramoto.Trigonometry
import Mathlib.Tactic.FinCases

/-! Circular geometry for the complement-neighborhood cluster construction. -/

open scoped BigOperators Classical

namespace Kuramoto

theorem near_antipode_of_defect_le {x y w : ℝ} (hw : 0 ≤ w)
    (hdef : cosineDefect (x-y)+2 ≤ w^2/8) : NearPhase x (y+Real.pi) w := by
  let z : Real.Angle := (x-y-Real.pi : ℝ)
  let d : ℝ := |z.toReal|
  have hd : 0 ≤ d := abs_nonneg _
  have hdpi : d ≤ Real.pi := Real.Angle.abs_toReal_le_pi z
  have hcos : Real.cos d = -Real.cos (x-y) := by
    dsimp [d, z]
    rw [Real.cos_abs, Real.Angle.cos_toReal]
    exact Real.cos_sub_pi _
  have hlow := antipodal_defect_lower hd hdpi
  rw [hcos] at hlow
  have hdw : d ≤ w := by
    unfold cosineDefect at hdef
    nlinarith only [hlow, hdef, hd, hw]
  apply (nearPhase_iff_abs_toReal x (y+Real.pi) w).mpr
  convert hdw using 1
  congr 3
  ring

variable {V : Type*} [Fintype V]

theorem pruned_edge_near_antipode {G : SimpleGraph V} {θ : V → ℝ} {w : ℝ}
    (hw : 0 ≤ w) {u v : V} (huv : (prunedComplement G θ (w^2/8)).Adj u v) :
    NearPhase (θ u) (θ v+Real.pi) w := near_antipode_of_defect_le hw huv.2

/-- Neighbors of the two ends of a retained edge occupy opposite narrow arcs. -/
theorem first_neighbor_arcs {G : SimpleGraph V} {θ : V → ℝ} {w : ℝ}
    (hw : 0 ≤ w) {u v : V} (huv : (prunedComplement G θ (w^2/8)).Adj u v) :
    (∀ x ∈ (prunedComplement G θ (w^2/8)).neighborFinset v, NearPhase (θ x) (θ u) (2*w)) ∧
    (∀ x ∈ (prunedComplement G θ (w^2/8)).neighborFinset u, NearPhase (θ x) (θ u+Real.pi) w) := by
  let H := prunedComplement G θ (w^2/8)
  have hxu := pruned_edge_near_antipode hw huv
  constructor
  · intro x hx
    have hvx : H.Adj v x := (H.mem_neighborFinset _ _).mp hx
    have hxx := pruned_edge_near_antipode hw (H.symm hvx)
    have ht := nearPhase_triangle hxx (nearPhase_symm hxu)
    simpa only [two_mul] using ht
  · intro x hx
    have hux : H.Adj u x := (H.mem_neighborFinset _ _).mp hx
    exact pruned_edge_near_antipode hw (H.symm hux)

theorem dist_phase_antipode (x : ℝ) :
    dist (x : Real.Angle) ((x+Real.pi : ℝ) : Real.Angle) = Real.pi := by
  rw [dist_eq_norm, Real.Angle.coe_add, sub_add_cancel_left, norm_neg]
  rw [angle_norm_eq_abs_toReal, Real.Angle.toReal_pi, abs_of_pos Real.pi_pos]

theorem disjoint_near_opposite_arcs {θ : V → ℝ} {s t : Finset V} {c r q : ℝ}
    (hs : ∀ x ∈ s, NearPhase (θ x) c r)
    (ht : ∀ x ∈ t, NearPhase (θ x) (c+Real.pi) q)
    (hsep : r+q < Real.pi) : Disjoint s t := by
  apply Finset.disjoint_left.mpr
  intro x hxs hxt
  have hh := nearPhase_triangle (nearPhase_symm (hs x hxs)) (ht x hxt)
  unfold NearPhase at hh
  rw [dist_phase_antipode] at hh
  linarith

theorem first_neighbor_arcs_disjoint {G : SimpleGraph V} {θ : V → ℝ} {w : ℝ}
    (hw : 0 ≤ w) (hsmall : 3*w < Real.pi) {u v : V}
    (huv : (prunedComplement G θ (w^2/8)).Adj u v) :
    Disjoint ((prunedComplement G θ (w^2/8)).neighborFinset v)
      ((prunedComplement G θ (w^2/8)).neighborFinset u) := by
  obtain ⟨h0, h2⟩ := first_neighbor_arcs hw huv
  exact disjoint_near_opposite_arcs h0 h2 (by linarith)

private theorem sin_sq_abs (x : ℝ) : (Real.sin |x|)^2 = (Real.sin x)^2 := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, Real.sin_neg, neg_sq]

/-- A small doubled-phase defect places a phase near one of the two quarter turns. -/
theorem near_quarter_of_defect_le {y ε : ℝ} (hε : 0 ≤ ε)
    (hdef : 1+Real.cos (2*y) ≤ ε^2/8) :
    NearPhase y (Real.pi/2) (ε/2) ∨ NearPhase y (-(Real.pi/2)) (ε/2) := by
  let t : ℝ := (y : Real.Angle).toReal
  have htlo : -Real.pi ≤ t := (Real.Angle.neg_pi_lt_toReal (y : Real.Angle)).le
  have hthi : t ≤ Real.pi := Real.Angle.toReal_le_pi (y : Real.Angle)
  have hcos : Real.cos t = Real.cos y := Real.Angle.cos_toReal _
  have hcast : (t : Real.Angle) = (y : Real.Angle) := Real.Angle.coe_toReal _
  have htransport {c r : ℝ} (hh : NearPhase t c r) : NearPhase y c r := by
    unfold NearPhase at hh ⊢
    rwa [hcast] at hh
  rcases le_total 0 t with ht | ht
  · left
    have hdist : |t-Real.pi/2| ≤ Real.pi/2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hlower := twice_sin_sq_lower (abs_nonneg (t-Real.pi/2)) hdist
    rw [sin_sq_abs, Real.sin_sub_pi_div_two, neg_sq, hcos] at hlower
    have hsmall : |t-Real.pi/2| ≤ ε/2 := by
      have hid := Real.cos_two_mul y
      nlinarith only [hlower, hdef, hid, hε, abs_nonneg (t-Real.pi/2)]
    exact htransport (nearPhase_of_abs_sub_le hsmall)
  · right
    have hdist : |t+Real.pi/2| ≤ Real.pi/2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hlower := twice_sin_sq_lower (abs_nonneg (t+Real.pi/2)) hdist
    rw [sin_sq_abs, Real.sin_add_pi_div_two, hcos] at hlower
    have hsmall : |t-(-(Real.pi/2))| ≤ ε/2 := by
      have hid := Real.cos_two_mul y
      have ha : |t-(-(Real.pi/2))| = |t+Real.pi/2| := by congr 1; ring
      rw [ha]
      nlinarith only [hlower, hdef, hid, hε, abs_nonneg (t+Real.pi/2)]
    exact htransport (nearPhase_of_abs_sub_le hsmall)

theorem cos_two_sub_eq_of_angle_eq {x y c : ℝ} (h : (x : Real.Angle) = (y : Real.Angle)) :
    Real.cos (2*(x-c)) = Real.cos (2*(y-c)) := by
  have hh := congrArg (fun z : Real.Angle => Real.Angle.cos ((z-(c : Real.Angle))+(z-c))) h
  simpa only [← Real.Angle.coe_sub, ← Real.Angle.coe_add, Real.Angle.cos_coe, ← two_mul] using hh

theorem nearPhase_cos_two_lower {x c r : ℝ} (hr : 0 ≤ r) (h : NearPhase x c r) :
    1-2*r^2 ≤ Real.cos (2*(x-c)) := by
  obtain ⟨t, ht, hcast⟩ := nearPhase_canonical_offset h
  rw [cos_two_sub_eq_of_angle_eq hcast]
  simp only [add_sub_cancel_left]
  have hlow := Real.one_sub_sq_div_two_le_cos (x := 2*t)
  have ht2 : t^2 ≤ r^2 := by nlinarith only [ht, hr, abs_nonneg t, sq_abs t]
  nlinarith only [hlow, ht2]

theorem cos_two_sub_antipode (x c : ℝ) :
    Real.cos (2*(x-(c+Real.pi))) = Real.cos (2*(x-c)) := by
  rw [show x-(c+Real.pi) = (x-c)-Real.pi by ring]
  rw [Real.cos_two_mul, Real.cos_sub_pi, Real.cos_two_mul, neg_sq]

theorem quarter_phase_separation {j k : Fin 4} (hjk : j ≠ k) :
    Real.pi/2 ≤ dist (quarterPhase j : Real.Angle) (quarterPhase k : Real.Angle) := by
  classical
  have hnonpos : Real.cos (quarterPhase j-quarterPhase k) ≤ 0 := by
    fin_cases j <;> fin_cases k <;> norm_num [quarterPhase, Real.cos_sub, Real.cos_add] at *
  rw [dist_eq_norm, angle_norm_eq_abs_toReal]
  by_contra hh
  have hpos := Real.Angle.cos_pos_iff_abs_toReal_lt_pi_div_two.mpr (lt_of_not_ge hh)
  change 0 < Real.cos (quarterPhase j-quarterPhase k) at hpos
  linarith

theorem quarter_phase_separation_shifted (c : ℝ) {j k : Fin 4} (hjk : j ≠ k) :
    Real.pi/2 ≤ dist ((c+quarterPhase j : ℝ) : Real.Angle)
      ((c+quarterPhase k : ℝ) : Real.Angle) := by
  simpa only [Real.Angle.coe_add, dist_add_left] using quarter_phase_separation hjk

theorem disjoint_quarter_arcs {θ : V → ℝ} {s t : Finset V} {c r : ℝ} {j k : Fin 4}
    (hjk : j ≠ k) (hsmall : 2*r < Real.pi/2)
    (hs : ∀ x ∈ s, NearPhase (θ x) (c+quarterPhase j) r)
    (ht : ∀ x ∈ t, NearPhase (θ x) (c+quarterPhase k) r) : Disjoint s t := by
  apply Finset.disjoint_left.mpr
  intro x hxs hxt
  have hh := nearPhase_triangle (nearPhase_symm (hs x hxs)) (ht x hxt)
  have hl := quarter_phase_separation_shifted c hjk
  unfold NearPhase at hh
  linarith

end Kuramoto
