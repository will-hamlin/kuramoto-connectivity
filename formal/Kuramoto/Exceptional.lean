import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

namespace Kuramoto.Exceptional

/-- Algebraic quadrant estimate used by the ideal exceptional-vertex lemma. -/
theorem xi_le (s c : ℝ) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hcircle : s ^ 2 + c ^ 2 = 1) :
    Real.sqrt (1 + s ^ 2) + Real.sqrt (1 + c ^ 2) ≤
      (1 + Real.sqrt 2) * (s + c) := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h2n := Real.sqrt_nonneg (2 : ℝ)
  have hsn := Real.sqrt_nonneg (1 + s ^ 2)
  have hcn := Real.sqrt_nonneg (1 + c ^ 2)
  have hss := Real.sq_sqrt (show 0 ≤ 1 + s ^ 2 by positivity)
  have hcs := Real.sq_sqrt (show 0 ≤ 1 + c ^ 2 by positivity)
  have hprod : 0 ≤ Real.sqrt 2 * s * c := by positivity
  have h2s : (Real.sqrt 2)^2 * s^2 = 2*s^2 := by rw [h2]
  have h2c : (Real.sqrt 2)^2 * c^2 = 2*c^2 := by rw [h2]
  have hleft : Real.sqrt (1 + s ^ 2) ≤ c + Real.sqrt 2 * s := by
    apply (sq_le_sq₀ hsn (by positivity)).mp
    nlinarith only [hss, hcircle, h2s, hprod]
  have hright : Real.sqrt (1 + c ^ 2) ≤ s + Real.sqrt 2 * c := by
    apply (sq_le_sq₀ hcn (by positivity)).mp
    nlinarith only [hcs, hcircle, h2c, hprod]
  nlinarith only [hleft, hright]

/-- A rational relaxation of `xi_le`, avoiding any numerical approximation. -/
theorem xi_le_rational (s c : ℝ) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hcircle : s ^ 2 + c ^ 2 = 1) :
    Real.sqrt (1 + s ^ 2) + Real.sqrt (1 + c ^ 2) ≤ (5 / 2 : ℝ) * (s + c) := by
  have hroot : Real.sqrt (2 : ℝ) ≤ 3 / 2 := by
    have hh := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  calc
    _ ≤ (1 + Real.sqrt 2) * (s + c) := xi_le s c hs hc hcircle
    _ ≤ (5 / 2 : ℝ) * (s + c) := by gcongr; linarith

/-- The mass and equilibrium constraints force a positive additive error.
The hypotheses are scalar estimates, not a replacement definition of stability. -/
theorem mass_error_lower (s c r Q D : ℝ) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hcircle : s ^ 2 + c ^ 2 = 1) (hr : 0 ≤ r)
    (hQ : 23 / 32 ≤ Q)
    (hcap : Q + r * (s + c) ≤ 1)
    (herr : Q ≤ r * (Real.sqrt (1 + s ^ 2) + Real.sqrt (1 + c ^ 2)) + D) :
    (1 / 64 : ℝ) ≤ D := by
  have hxi := mul_le_mul_of_nonneg_left (xi_le_rational s c hs hc hcircle) hr
  nlinarith only [hQ, hcap, herr, hxi]

/-- Removing a nonnegative squared error costs at most its square root. -/
theorem le_add_sqrt_of_sq_le (x y e : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : 0 ≤ e) (hxy : x ^ 2 ≤ y ^ 2 + e) : x ≤ y + Real.sqrt e := by
  apply (sq_le_sq₀ hx (by positivity)).mp
  have heq := Real.sq_sqrt he
  have hcross : 0 ≤ y * Real.sqrt e := by positivity
  nlinarith only [hxy, heq, hcross]

/-- A lower bound on a positive coordinate converts the Euclidean error into
an error in the corresponding weight. -/
theorem coordinate_error (a r c A e m : ℝ)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hc : 0 ≤ c) (hA : 0 ≤ A)
    (he : 0 ≤ e) (hm : 0 ≤ m) (hmc : m ≤ c)
    (hsq : (a*c)^2 ≤ (r*c*A)^2 + e) :
    (a - r*A)*m ≤ Real.sqrt e := by
  have hx := le_add_sqrt_of_sq_le (a*c) (r*c*A) e
    (by positivity) (by positivity) he hsq
  by_cases h : 0 ≤ a-r*A
  · have hh := mul_le_mul_of_nonneg_left hmc h
    nlinarith only [hx, hh]
  · have hh : (a-r*A)*m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hm
    exact hh.trans (Real.sqrt_nonneg e)

/-- Squared coordinate estimate, retaining the spectral error. -/
theorem coordinate_sq (a b r s c R e : ℝ)
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hcircle : s^2+c^2=1) (hbl : r*s ≤ b)
    (hR : R^2 = a^2*c^2+b^2*s^2) (he : R^2-r^2 ≤ e) :
    (a*c)^2 ≤ (r*c*Real.sqrt (1+s^2))^2 + e := by
  have hb2 : (r*s*s)^2 ≤ (b*s)^2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
    exact mul_le_mul_of_nonneg_right hbl hs
  have hroot := Real.sq_sqrt (show 0 ≤ 1+s^2 by positivity)
  have hid : c^2*(1+s^2)+s^4=1 := by
    nlinarith only [hcircle, congrArg (fun x : ℝ => x*s^2) hcircle]
  have hid2 : (r*c*Real.sqrt (1+s^2))^2 + (r*s*s)^2 = r^2 := by
    calc
      _ = r^2 * (c^2 * (Real.sqrt (1+s^2))^2 + s^4) := by ring
      _ = r^2 := by rw [hroot, hid]; ring
  nlinarith only [hb2, hR, he, hid2]

/-- Quantitative spectral gap in the positive-field case of the ideal lemma.
All quantities here are real scalars. The graph-to-weight reduction and the
unit-vector minimization identity are separate obligations. -/
theorem spectral_gap (a b r s c R h : ℝ)
    (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hs : h/4 ≤ s) (hc : h/4 ≤ c) (hcircle : s^2+c^2=1)
    (hal : r*c ≤ a) (hbl : r*s ≤ b)
    (hQ : 23/32 ≤ a+b) (hcap : a+b+r*(s+c) ≤ 1)
    (hR : R^2 = a^2*c^2+b^2*s^2) (hRn : 0 ≤ R) (hsum : R+r ≤ 1) :
    h^2/320000 ≤ 2*(R-r) := by
  let m := h/4
  let e := max (R^2-r^2) 0
  have hm : 0 < m := by dsimp [m]; positivity
  have hsn : 0 ≤ s := le_trans (le_of_lt hm) hs
  have hcn : 0 ≤ c := le_trans (le_of_lt hm) hc
  have he : 0 ≤ e := le_max_right _ _
  have heR : R^2-r^2 ≤ e := le_max_left _ _
  have hca := coordinate_error a r c (Real.sqrt (1+s^2)) e m ha hr hcn
    (Real.sqrt_nonneg _) he hm.le hc
    (coordinate_sq a b r s c R e hb hr hsn hcircle hbl hR heR)
  have hcb := coordinate_error b r s (Real.sqrt (1+c^2)) e m hb hr hsn
    (Real.sqrt_nonneg _) he hm.le hs
    (coordinate_sq b a r c s R e ha hr hcn (by linarith) hal (by nlinarith only [hR]) heR)
  have hxi := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (xi_le_rational s c hsn hcn hcircle) hr) hm.le
  have hcapm := mul_le_mul_of_nonneg_right hcap hm.le
  have hQm := mul_le_mul_of_nonneg_right hQ hm.le
  have hgap : m/128 ≤ Real.sqrt e := by
    nlinarith only [hca, hcb, hxi, hcapm, hQm]
  have hesq := Real.sq_sqrt he
  have hgap2 : m^2/16384 ≤ e := by
    have hz := (sq_le_sq₀ (show 0 ≤ m/128 by positivity) (Real.sqrt_nonneg e)).mpr hgap
    nlinarith only [hz, hesq]
  have hep : 0 < e := lt_of_lt_of_le (by positivity) hgap2
  have hexact : e = R^2-r^2 := by
    have hp : 0 < R^2-r^2 := (lt_max_iff.mp hep).resolve_right (lt_irrefl 0)
    exact max_eq_left hp.le
  have hdiff : 0 ≤ R-r := by nlinarith only [hRn, hr, hexact, hep]
  have hprod := mul_le_mul_of_nonneg_left hsum hdiff
  dsimp [m] at hgap2
  nlinarith only [hgap2, hprod, hexact, sq_nonneg h]

/-- The ideal four weights force the required gap. This version uses positive
quadrant coordinates with the explicit lower bound `h/4`. -/
theorem ideal_quadrant_gap (w₀ w₁ w₂ w₃ s c h : ℝ)
    (hh : 0 < h) (hhmax : h ≤ 1/4)
    (hw₀ : 0 ≤ w₀ ∧ w₀ ≤ 1/4) (hw₁ : 0 ≤ w₁ ∧ w₁ ≤ 1/4)
    (hw₂ : 0 ≤ w₂ ∧ w₂ ≤ 1/4) (hw₃ : 0 ≤ w₃ ∧ w₃ ≤ 1/4)
    (hQ : 23/32 ≤ w₀+w₁+w₂+w₃)
    (hs : h/4 ≤ s) (hc : h/4 ≤ c) (hcircle : s^2+c^2=1)
    (hbalance : (w₀-w₂)*s = (w₁-w₃)*c) :
    h^2/320000 ≤ 2*(Real.sqrt ((w₀+w₂)^2*c^2+(w₁+w₃)^2*s^2)
      - (c*(w₀-w₂)+s*(w₁-w₃))) := by
  let a := w₀+w₂
  let b := w₁+w₃
  let r := c*(w₀-w₂)+s*(w₁-w₃)
  let R := Real.sqrt (a^2*c^2+b^2*s^2)
  change h^2/320000 ≤ 2*(R-r)
  have hsn : 0 ≤ s := by linarith
  have hcn : 0 ≤ c := by linarith
  have hsmax : s ≤ 1 := by nlinarith [sq_nonneg c]
  have hcmax : c ≤ 1 := by nlinarith [sq_nonneg s]
  have ha : 0 ≤ a := add_nonneg hw₀.1 hw₂.1
  have hb : 0 ≤ b := add_nonneg hw₁.1 hw₃.1
  have hamax : a ≤ 1/2 := by dsimp [a]; linarith [hw₀.2, hw₂.2]
  have hbmax : b ≤ 1/2 := by dsimp [b]; linarith [hw₁.2, hw₃.2]
  have hminA : 7/32 ≤ a := by dsimp [a, b] at *; linarith
  have hminB : 7/32 ≤ b := by dsimp [a, b] at *; linarith
  have hRn : 0 ≤ R := Real.sqrt_nonneg _
  have hR : R^2 = a^2*c^2+b^2*s^2 := Real.sq_sqrt (by positivity)
  have hrc : r*c = w₀-w₂ := by
    dsimp [r]
    nlinarith only [congrArg (fun x : ℝ => x*s) hbalance,
      congrArg (fun x : ℝ => x*(w₀-w₂)) hcircle]
  have hrs : r*s = w₁-w₃ := by
    dsimp [r]
    nlinarith only [congrArg (fun x : ℝ => x*c) hbalance,
      congrArg (fun x : ℝ => x*(w₁-w₃)) hcircle]
  have hRmin : 7/32 ≤ R := by
    have ha2 : (7/32 : ℝ)^2 ≤ a^2 := (sq_le_sq₀ (by norm_num) ha).mpr hminA
    have hb2 : (7/32 : ℝ)^2 ≤ b^2 := (sq_le_sq₀ (by norm_num) hb).mpr hminB
    have hca := mul_le_mul_of_nonneg_right ha2 (sq_nonneg c)
    have hsb := mul_le_mul_of_nonneg_right hb2 (sq_nonneg s)
    apply (sq_le_sq₀ (by norm_num) hRn).mp
    calc
      _ = (7/32 : ℝ)^2*c^2+(7/32 : ℝ)^2*s^2 := by nlinarith only [hcircle]
      _ ≤ a^2*c^2+b^2*s^2 := add_le_add hca hsb
      _ = R^2 := hR.symm
  by_cases hr : 0 ≤ r
  · have hRmax : R ≤ 1/2 := by
      have ha2 : a^2 ≤ (1/2 : ℝ)^2 := (sq_le_sq₀ ha (by norm_num)).mpr hamax
      have hb2 : b^2 ≤ (1/2 : ℝ)^2 := (sq_le_sq₀ hb (by norm_num)).mpr hbmax
      have hca := mul_le_mul_of_nonneg_right ha2 (sq_nonneg c)
      have hsb := mul_le_mul_of_nonneg_right hb2 (sq_nonneg s)
      apply (sq_le_sq₀ hRn (by norm_num)).mp
      calc
        _ = a^2*c^2+b^2*s^2 := hR
        _ ≤ (1/2 : ℝ)^2*c^2+(1/2 : ℝ)^2*s^2 := add_le_add hca hsb
        _ = (1/2 : ℝ)^2 := by nlinarith only [hcircle]
    have hrmax : r ≤ 1/2 := by
      have hd₀ : w₀-w₂ ≤ 1/4 := by linarith [hw₀.2, hw₂.1]
      have hd₁ : w₁-w₃ ≤ 1/4 := by linarith [hw₁.2, hw₃.1]
      have h₀ := mul_le_mul_of_nonneg_left hd₀ hcn
      have h₁ := mul_le_mul_of_nonneg_left hd₁ hsn
      dsimp [r]
      nlinarith only [h₀, h₁, hsmax, hcmax]
    apply spectral_gap a b r s c R h hh ha hb hr hs hc hcircle
    · dsimp [a]; linarith [hw₂.1]
    · dsimp [b]; linarith [hw₃.1]
    · dsimp [a,b]; linarith only [hQ]
    · dsimp [a,b]; nlinarith only [hrc, hrs, hw₀.2, hw₁.2]
    · exact hR
    · exact hRn
    · calc
        R+r ≤ (1/2 : ℝ)+(1/2 : ℝ) := add_le_add hRmax hrmax
        _ = 1 := by norm_num
  · have hsmall : h^2 ≤ (1/4 : ℝ)^2 :=
      (sq_le_sq₀ hh.le (by norm_num)).mpr hhmax
    have hrn : r ≤ 0 := le_of_lt (lt_of_not_ge hr)
    have hdiff : (7/32 : ℝ) ≤ R-r := by
      exact le_sub_iff_add_le.mpr (le_trans (add_le_of_nonpos_right hrn) hRmin)
    have hmul := mul_le_mul_of_nonneg_left hdiff (show (0 : ℝ) ≤ 2 by norm_num)
    calc
      h^2/320000 ≤ (1/4 : ℝ)^2/320000 := div_le_div_of_nonneg_right hsmall (by norm_num)
      _ ≤ 2*(7/32 : ℝ) := by norm_num
      _ ≤ 2*(R-r) := hmul

/-- The real-coordinate version of the ideal four-point Hessian contribution.
The target points are (1,0), (0,1), (-1,0), (0,-1). -/
def fourPointCost (w₀ w₁ w₂ w₃ s c x y : ℝ) : ℝ :=
  w₀*c*((x-1)^2+y^2) + w₁*s*(x^2+(y-1)^2)
    - w₂*c*((x+1)^2+y^2) - w₃*s*(x^2+(y+1)^2)

/-- Exact expansion of the ideal four-point contribution on the unit circle. -/
theorem fourPointCost_identity (w₀ w₁ w₂ w₃ s c x y : ℝ)
    (hunit : x^2+y^2=1) :
    fourPointCost w₀ w₁ w₂ w₃ s c x y =
      2*(c*(w₀-w₂)+s*(w₁-w₃)) - 2*((w₀+w₂)*c*x+(w₁+w₃)*s*y) := by
  calc
    _ = (c*(w₀-w₂)+s*(w₁-w₃))*(x^2+y^2+1)
      - 2*((w₀+w₂)*c*x+(w₁+w₃)*s*y) := by unfold fourPointCost; ring
    _ = _ := by rw [hunit]; ring

/-- A complete ideal-vertex inequality in real quadrant coordinates.
The trigonometric sector reduction is not assumed silently: it remains a
separate step to turn circular-distance hypotheses into `hs`, `hc`, and balance. -/
theorem ideal_quadrant (w₀ w₁ w₂ w₃ s c h : ℝ)
    (hh : 0 < h) (hhmax : h ≤ 1/4)
    (hw₀ : 0 ≤ w₀ ∧ w₀ ≤ 1/4) (hw₁ : 0 ≤ w₁ ∧ w₁ ≤ 1/4)
    (hw₂ : 0 ≤ w₂ ∧ w₂ ≤ 1/4) (hw₃ : 0 ≤ w₃ ∧ w₃ ≤ 1/4)
    (hQ : 23/32 ≤ w₀+w₁+w₂+w₃)
    (hs : h/4 ≤ s) (hc : h/4 ≤ c) (hcircle : s^2+c^2=1)
    (hbalance : (w₀-w₂)*s = (w₁-w₃)*c) :
    ∃ x y : ℝ, x^2+y^2=1 ∧ fourPointCost w₀ w₁ w₂ w₃ s c x y ≤ -h^2/320000 := by
  let a := w₀+w₂
  let b := w₁+w₃
  let R := Real.sqrt (a^2*c^2+b^2*s^2)
  have ha : 0 < a := by dsimp [a]; linarith [hw₁.2, hw₃.2]
  have hcp : 0 < c := by linarith
  have hrad : 0 < a^2*c^2+b^2*s^2 := by positivity
  have hRp : 0 < R := Real.sqrt_pos.2 hrad
  have hRne : R ≠ 0 := ne_of_gt hRp
  have hR : R^2 = a^2*c^2+b^2*s^2 := Real.sq_sqrt hrad.le
  have hunit : (a*c/R)^2+(b*s/R)^2=1 := by
    field_simp
    nlinarith only [hR]
  have hinner : a*c*(a*c/R)+b*s*(b*s/R)=R := by
    field_simp
    nlinarith only [hR]
  refine ⟨a*c/R, b*s/R, hunit, ?_⟩
  rw [fourPointCost_identity _ _ _ _ _ _ _ _ hunit]
  change 2*(c*(w₀-w₂)+s*(w₁-w₃))-2*(a*c*(a*c/R)+b*s*(b*s/R)) ≤ _
  rw [hinner]
  have hgap := ideal_quadrant_gap w₀ w₁ w₂ w₃ s c h hh hhmax hw₀ hw₁ hw₂ hw₃ hQ hs hc hcircle hbalance
  change h^2/320000 ≤ 2*(R-(c*(w₀-w₂)+s*(w₁-w₃))) at hgap
  linarith only [hgap]

/-- The explicit sine lower bound needed to enter quadrant coordinates. -/
theorem sin_ge_half (x : ℝ) (hx : 0 ≤ x) (hxmax : x ≤ Real.pi/2) :
    x/2 ≤ Real.sin x := by
  have hcoef : (1/2 : ℝ) ≤ 2/Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).2
    linarith [Real.pi_le_four]
  have hmul := mul_le_mul_of_nonneg_right hcoef hx
  have hchord := Real.mul_le_sin hx hxmax
  linarith

/-- The ideal exceptional-vertex inequality for the closed fundamental sector,
including its two endpoints. -/
theorem ideal_sector (w₀ w₁ w₂ w₃ φ h : ℝ)
    (hh : 0 < h) (hhmax : h ≤ 1/4)
    (hw₀ : 0 ≤ w₀ ∧ w₀ ≤ 1/4) (hw₁ : 0 ≤ w₁ ∧ w₁ ≤ 1/4)
    (hw₂ : 0 ≤ w₂ ∧ w₂ ≤ 1/4) (hw₃ : 0 ≤ w₃ ∧ w₃ ≤ 1/4)
    (hQ : 23/32 ≤ w₀+w₁+w₂+w₃)
    (hφ : h/2 ≤ φ) (hφmax : φ ≤ Real.pi/2-h/2)
    (hbalance : (w₀-w₂)*Real.sin φ = (w₁-w₃)*Real.cos φ) :
    ∃ x y : ℝ, x^2+y^2=1 ∧
      fourPointCost w₀ w₁ w₂ w₃ (Real.sin φ) (Real.cos φ) x y ≤ -h^2/320000 := by
  apply ideal_quadrant w₀ w₁ w₂ w₃ (Real.sin φ) (Real.cos φ) h
    hh hhmax hw₀ hw₁ hw₂ hw₃ hQ
  · have hh₁ := sin_ge_half φ (by linarith) (by linarith)
    linarith
  · have hh₁ := sin_ge_half (Real.pi/2-φ) (by linarith) (by linarith)
    rw [Real.sin_pi_div_two_sub] at hh₁
    linarith
  · exact Real.sin_sq_add_cos_sq φ
  · exact hbalance

/-- Increase a bounded pair's difference with exactly the required movement. -/
theorem repair_pair_increase (a b u d : ℝ)
    (ha : 0 ≤ a ∧ a ≤ u) (hb : 0 ≤ b ∧ b ≤ u)
    (hd : b-a ≤ d) (hdu : d ≤ u) :
    ∃ a' b' : ℝ, (0 ≤ a' ∧ a' ≤ u) ∧ (0 ≤ b' ∧ b' ≤ u) ∧
      b'-a'=d ∧ |a'-a|+|b'-b|=d-(b-a) := by
  by_cases h : a+d ≤ u
  · refine ⟨a, a+d, ha, ⟨by linarith [hb.1], h⟩, by ring, ?_⟩
    rw [sub_self, abs_zero, zero_add, abs_of_nonneg (by linarith)]
    ring
  · refine ⟨u-d, u, ⟨by linarith, by linarith [ha.2]⟩,
      ⟨le_trans ha.1 ha.2, le_rfl⟩, by ring, ?_⟩
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith [hb.2])]
    ring

/-- Exact repair of a pair in a closed box; the L1 cost equals the change
in its difference. This is the constructive scalar ingredient of H2. -/
theorem repair_pair (a b u d : ℝ)
    (ha : 0 ≤ a ∧ a ≤ u) (hb : 0 ≤ b ∧ b ≤ u)
    (hd : -u ≤ d ∧ d ≤ u) :
    ∃ a' b' : ℝ, (0 ≤ a' ∧ a' ≤ u) ∧ (0 ≤ b' ∧ b' ≤ u) ∧
      b'-a'=d ∧ |a'-a|+|b'-b|=|d-(b-a)| := by
  by_cases h : b-a ≤ d
  · obtain ⟨a', b', ha', hb', heq, hcost⟩ := repair_pair_increase a b u d ha hb h hd.2
    exact ⟨a', b', ha', hb', heq, by rw [abs_of_nonneg (show 0 ≤ d-(b-a) by linarith)]; exact hcost⟩
  · obtain ⟨b', a', hb', ha', heq, hcost⟩ :=
      repair_pair_increase b a u (-d) hb ha (by linarith) (by linarith [hd.1])
    refine ⟨a', b', ha', hb', by linarith, ?_⟩
    rw [abs_of_nonpos (show d-(b-a) ≤ 0 by linarith)]
    linarith only [hcost]

end Kuramoto.Exceptional







