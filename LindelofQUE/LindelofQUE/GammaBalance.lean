import Mathlib

/-!
# Exponential balance of the archimedean factors in the triple product formula

For a Hecke–Maass form of spectral parameter `t` and a test form of spectral parameter `u`,
the eight archimedean factors of `Λ(1/2, φ × φ × ψ)` carry the exponential weight
`exp(-(π/4)(2|2t+u| + 2|2t-u| + 4u))`, and the three factors of
`Λ(1, Sym² φ)² Λ(1, Sym² ψ)` carry `exp(-(2πt + πu))`.  The difference of the exponents is
`π · max 0 (u - 2t)`, so the ratio never grows exponentially.
-/

namespace LindelofQUE

/-- The exponent difference equals `π · max 0 (u - 2t)`. -/
theorem exponent_balance (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    Real.pi / 4 * (2 * |2 * t + u| + 2 * |2 * t - u| + 4 * u) - (2 * Real.pi * t + Real.pi * u)
      = Real.pi * max 0 (u - 2 * t) := by
  have h1 : |2 * t + u| = 2 * t + u := abs_of_nonneg (by linarith)
  rcases le_total u (2 * t) with h | h
  · have h2 : |2 * t - u| = 2 * t - u := abs_of_nonneg (by linarith)
    have h3 : max 0 (u - 2 * t) = 0 := max_eq_left (by linarith)
    rw [h1, h2, h3]; ring
  · have h2 : |2 * t - u| = u - 2 * t := by
      rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    have h3 : max 0 (u - 2 * t) = u - 2 * t := max_eq_right (by linarith)
    rw [h1, h2, h3]; ring

/-- The exponent difference is nonnegative: the archimedean ratio is at most polynomial. -/
theorem exponent_balance_nonneg (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 ≤ Real.pi / 4 * (2 * |2 * t + u| + 2 * |2 * t - u| + 4 * u) - (2 * Real.pi * t + Real.pi * u) := by
  rw [exponent_balance t u ht hu]
  exact mul_nonneg Real.pi_pos.le (le_max_left _ _)

/-- The polynomial part: `(1+2t)^2 ≤ (1+|2t+u|)(1+|2t-u|)(1+u)^2`, which gives the uniform
decay `t^{-1}` of the squared archimedean ratio, whatever the size of `u`. -/
theorem polynomial_balance (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (1 + 2 * t) ^ 2 ≤ (1 + |2 * t + u|) * (1 + |2 * t - u|) * (1 + u) ^ 2 := by
  have h1 : |2 * t + u| = 2 * t + u := abs_of_nonneg (by linarith)
  have hA : 1 + 2 * t ≤ (1 + |2 * t + u|) * (1 + u) := by
    rw [h1]; nlinarith
  have hB : 1 + 2 * t ≤ (1 + |2 * t - u|) * (1 + u) := by
    have : 2 * t ≤ |2 * t - u| + u := by
      have := le_abs_self (2 * t - u); linarith
    nlinarith [abs_nonneg (2 * t - u)]
  have h0 : 0 ≤ 1 + 2 * t := by linarith
  calc (1 + 2 * t) ^ 2 = (1 + 2 * t) * (1 + 2 * t) := by ring
    _ ≤ ((1 + |2 * t + u|) * (1 + u)) * ((1 + |2 * t - u|) * (1 + u)) :=
        mul_le_mul hA hB h0 (by positivity)
    _ = (1 + |2 * t + u|) * (1 + |2 * t - u|) * (1 + u) ^ 2 := by ring

end LindelofQUE
