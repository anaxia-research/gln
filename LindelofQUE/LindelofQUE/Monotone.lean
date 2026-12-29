import Mathlib

/-!
# Monotonicity of the completed L-function off the critical line

Under the Riemann hypothesis for `L`, every zero `ρ` of the completed function has real part
`1/2`, and the logarithmic derivative of `|ξ(σ + it)|` in `σ` is `∑ Re 1/(s - ρ)`.  Each term is
nonnegative when `Re s ≥ 1/2`.  We also record the bounds for the polar factors used in the
paper.
-/

namespace LindelofQUE

open Complex

/-- `Re (1/z) ≥ 0` whenever `Re z ≥ 0`. -/
theorem re_inv_nonneg {z : ℂ} (hz : 0 ≤ z.re) : 0 ≤ (z⁻¹).re := by
  rw [Complex.inv_re]
  exact div_nonneg hz (Complex.normSq_nonneg z)

/-- Each zero on the critical line contributes a nonnegative term for `Re s ≥ 1/2`. -/
theorem zero_term_nonneg (s ρ : ℂ) (hρ : ρ.re = 1 / 2) (hs : 1 / 2 ≤ s.re) :
    0 ≤ ((s - ρ)⁻¹).re := by
  apply re_inv_nonneg
  simp only [Complex.sub_re]
  linarith

/-- The closed form of each term: `Re 1/(s-ρ) = (σ - 1/2)/|s-ρ|²`. -/
theorem zero_term_eq (s ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    ((s - ρ)⁻¹).re = (s.re - 1 / 2) / Complex.normSq (s - ρ) := by
  rw [Complex.inv_re, Complex.sub_re, hρ]

/-- Polar factor at `s = iτ`: `|σ + iy| ≤ 2σ |1/2 + iy|` for `σ ≥ 1/2`. -/
theorem polar_left (σ y : ℝ) (hσ : 1 / 2 ≤ σ) :
    σ ^ 2 + y ^ 2 ≤ (2 * σ) ^ 2 * ((1 / 2) ^ 2 + y ^ 2) := by
  have h : 1 ≤ 4 * σ ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.2 h)]

/-- Polar factor at `s = 1 + iτ`: `|σ - 1 + iy| ≤ |-1/2 + iy|` for `1/2 ≤ σ ≤ 1`. -/
theorem polar_right (σ y : ℝ) (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 1) :
    (σ - 1) ^ 2 + y ^ 2 ≤ (-1 / 2) ^ 2 + y ^ 2 := by
  nlinarith

/-- The factor `(s-1-iτ)/(s+1-iτ)` has modulus at most one when `Re s ≥ 0`. -/
theorem pole_remover_le_one (x y : ℝ) (hx : 0 ≤ x) :
    (x - 1) ^ 2 + y ^ 2 ≤ (x + 1) ^ 2 + y ^ 2 := by
  nlinarith

end LindelofQUE
