import Mathlib

/-!
# The exponent in the Hadamard three-circle step, and the Lindelöf limit

If `0 < r₁ < r₂ < r₃`, the interpolation exponent `a = log(r₂/r₁)/log(r₃/r₁)` lies strictly
between `0` and `1`.  A quantity bounded by `K₁^{1-a} (K₃ X)^a` is then `o(X)`, and adding the
term `(δ/2) X` from the passage to the critical line with `δ` arbitrary gives `≤ ε X` for large
`X = log C`.  This is the analytic skeleton of the Lindelöf bound `L(1/2+it) ≪ C^ε`.
-/

namespace LindelofQUE

open Real

theorem exponent_pos_lt_one {r₁ r₂ r₃ : ℝ} (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃) :
    0 < Real.log (r₂ / r₁) / Real.log (r₃ / r₁) ∧
      Real.log (r₂ / r₁) / Real.log (r₃ / r₁) < 1 := by
  have h2 : 1 < r₂ / r₁ := by rw [lt_div_iff₀ h₁]; linarith
  have h3 : r₂ / r₁ < r₃ / r₁ := div_lt_div_of_pos_right h₂₃ h₁
  have l2 : 0 < Real.log (r₂ / r₁) := Real.log_pos h2
  have l3 : Real.log (r₂ / r₁) < Real.log (r₃ / r₁) :=
    Real.log_lt_log (by linarith) h3
  have l3p : 0 < Real.log (r₃ / r₁) := lt_trans l2 l3
  exact ⟨div_pos l2 l3p, (div_lt_one l3p).2 l3⟩

/-- `K₁^{1-a} (K₃ X)^a ≤ ε X` for all large `X`, when `0 < a < 1`. -/
theorem interpolation_small {K₁ K₃ a ε : ℝ} (hK₁ : 0 < K₁) (hK₃ : 0 < K₃)
    (ha0 : 0 < a) (ha1 : a < 1) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ X ≥ X₀, K₁ ^ (1 - a) * (K₃ * X) ^ a ≤ ε * X := by
  -- write the left side as `B * X^a` with `B = K₁^{1-a} K₃^a`
  set B : ℝ := K₁ ^ (1 - a) * K₃ ^ a with hB
  have hBpos : 0 < B := by positivity
  -- choose `X₀ = (B/ε)^{1/(1-a)}`, so that `B ≤ ε X^{1-a}` for `X ≥ X₀`
  have h1a : 0 < 1 - a := by linarith
  refine ⟨(B / ε) ^ (1 / (1 - a)) + 1, by positivity, ?_⟩
  intro X hX
  have hXpos : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hX0 : (B / ε) ^ (1 / (1 - a)) ≤ X := by linarith
  have key : B / ε ≤ X ^ (1 - a) := by
    have := Real.rpow_le_rpow (by positivity) hX0 h1a.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1a.ne', Real.rpow_one] at this
  have key' : B ≤ ε * X ^ (1 - a) := by
    rwa [div_le_iff₀ hε, mul_comm] at key
  have hsplit : (K₃ * X) ^ a = K₃ ^ a * X ^ a := Real.mul_rpow hK₃.le hXpos.le
  have hX1 : X ^ (1 - a) * X ^ a = X := by
    rw [← Real.rpow_add hXpos]; simp
  calc K₁ ^ (1 - a) * (K₃ * X) ^ a = B * X ^ a := by rw [hsplit, hB]; ring
    _ ≤ (ε * X ^ (1 - a)) * X ^ a := mul_le_mul_of_nonneg_right key' (by positivity)
    _ = ε * X := by rw [mul_assoc, hX1]

/-- The Lindelöf limit.  Suppose that for every `δ ∈ (0, 1/4]` there are constants such that
`f X ≤ (δ/2) X + c + K₁^{1-a} (K₃ X)^a` with `0 < a < 1`.  Then `f X ≤ ε X` for all large `X`. -/
theorem lindelof_limit (f : ℝ → ℝ)
    (hyp : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ c K₁ K₃ a : ℝ, 0 < K₁ ∧ 0 < K₃ ∧ 0 < a ∧ a < 1 ∧
      ∀ X ≥ 1, f X ≤ δ / 2 * X + c + K₁ ^ (1 - a) * (K₃ * X) ^ a) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X ≥ X₀, f X ≤ ε * X := by
  intro ε hε
  set δ : ℝ := min (ε / 2) (1 / 4) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
  obtain ⟨c, K₁, K₃, a, hK₁, hK₃, ha0, ha1, hf⟩ := hyp δ hδpos (min_le_right _ _)
  obtain ⟨X₁, hX₁, hX⟩ := interpolation_small (ε := ε / 4) hK₁ hK₃ ha0 ha1 (by linarith)
  refine ⟨max (max X₁ 1) (4 * |c| / ε + 1), ?_⟩
  intro X hXge
  have hX1 : 1 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hXge
  have hXX₁ : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hXge
  have hXc : 4 * |c| / ε + 1 ≤ X := le_trans (le_max_right _ _) hXge
  have hc : c ≤ ε / 4 * X := by
    have h1 : 4 * |c| / ε ≤ X := by linarith
    have h2 : 4 * |c| ≤ ε * X := by
      have := (div_le_iff₀ hε).1 h1; linarith
    have := le_abs_self c
    nlinarith
  have hδX : δ / 2 * X ≤ ε / 4 * X := by
    have : δ ≤ ε / 2 := min_le_left _ _
    nlinarith
  have := hf X hX1
  have hI := hX X hXX₁
  have hεX : 0 ≤ ε * X := by positivity
  linarith

end LindelofQUE
