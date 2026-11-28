import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Scalar portion of the order-parameter estimate.  This file does not assert
that the square-root inequality holds for a Kuramoto equilibrium: that is a
separate graph-analytic obligation.
-/

namespace Kuramoto

/-- Exact polynomial identity used when squaring the input estimate. -/
theorem order_parameter_identity (a b e : ℝ) :
    16 * (1 / 4 + e)^2 - 8*a^2*(1-b) - (1-2*a^2+b^2)^2 =
      8*e + 16*e^2 - 4*a^2 + 8*a^2*b - 2*b^2 + 4*a^2*b^2 - 4*a^4 - b^4 := by
  ring

/-- The finite-error scalar estimate. Its square-root hypothesis is explicit. -/
theorem order_parameter_estimate {a b e : ℝ}
    (he : 0 ≤ e) (he64 : e ≤ 1/64)
    (ha : 0 ≤ a) (hae : a ≤ 1/4+e)
    (hrad : 0 ≤ 16*(1/4+e)^2 - 8*a^2*(1-b))
    (hin : 1-2*a^2+b^2 ≤ Real.sqrt (16*(1/4+e)^2 - 8*a^2*(1-b))) :
    2*a^2+b^2 ≤ (33/4)*e := by
  have ha17 : a ≤ 17/64 := by linarith
  have ha2 : a^2 ≤ (17/64 : ℝ)^2 := by nlinarith
  have hleft : 0 ≤ 1-2*a^2+b^2 := by nlinarith [sq_nonneg b]
  have hsq : (1-2*a^2+b^2)^2 ≤ 16*(1/4+e)^2 - 8*a^2*(1-b) := by
    calc
      (1-2*a^2+b^2)^2 ≤ (Real.sqrt (16*(1/4+e)^2 - 8*a^2*(1-b)))^2 :=
        pow_le_pow_left₀ hleft hin 2
      _ = _ := Real.sq_sqrt hrad
  have hid := order_parameter_identity a b e
  have hpoly : 0 ≤ 8*e+16*e^2-4*a^2+8*a^2*b-2*b^2+4*a^2*b^2-4*a^4-b^4 := by
    linarith
  have hcross : 8*a^2*b ≤ 2*a^2+8*a^2*b^2 := by
    have h := mul_nonneg (sq_nonneg a) (sq_nonneg (b-1/2))
    nlinarith
  have hcoef : 12*a^2*b^2 ≤ b^2 := by
    have h := mul_nonneg (by nlinarith [ha2] : 0 ≤ 1-12*a^2) (sq_nonneg b)
    nlinarith
  have he2 : 16*e^2 ≤ e/4 := by nlinarith
  nlinarith [sq_nonneg (a^2), sq_nonneg (b^2)]

/-- The convenient weakened constant used by subsequent quantitative steps. -/
theorem order_parameter_estimate_nine {a b e : ℝ}
    (he : 0 ≤ e) (he64 : e ≤ 1/64)
    (ha : 0 ≤ a) (hae : a ≤ 1/4+e)
    (hrad : 0 ≤ 16*(1/4+e)^2 - 8*a^2*(1-b))
    (hin : 1-2*a^2+b^2 ≤ Real.sqrt (16*(1/4+e)^2 - 8*a^2*(1-b))) :
    2*a^2+b^2 ≤ 9*e := by
  have h := order_parameter_estimate he he64 ha hae hrad hin
  linarith

/-- A small enough error gives strict bounds on both scalar order parameters. -/
theorem order_parameters_lt {a b e t : ℝ}
    (he : 0 ≤ e) (he64 : e ≤ 1/64)
    (ha : 0 ≤ a) (hae : a ≤ 1/4+e)
    (hrad : 0 ≤ 16*(1/4+e)^2 - 8*a^2*(1-b))
    (hin : 1-2*a^2+b^2 ≤ Real.sqrt (16*(1/4+e)^2 - 8*a^2*(1-b)))
    (ht : 0 < t) (het : e ≤ t^2/16) : a < t ∧ b < t := by
  have h := order_parameter_estimate_nine he he64 ha hae hrad hin
  constructor
  · nlinarith [sq_nonneg b]
  · nlinarith [sq_nonneg a]

end Kuramoto
