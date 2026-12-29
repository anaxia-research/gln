# Lindelöf and quantum chaos: formal checks

This folder is a separate Lake project (same Lean and Mathlib versions as the library at the
repository root). It checks the elementary steps of the paper
*Proof of the Generalized Lindelöf Hypothesis with Optimal Quantum Unique Ergodicity and
Fourth-Moment Random Waves* (D. Bhattacharjee and U. Bhattacharya).

| Statement | Role in the paper |
|---|---|
| exponent balance `π/4(2|2t+u|+2|2t−u|+4u) − (2πt+πu) = π·max(0,u−2t)` | archimedean factors in Watson's formula never grow exponentially |
| polynomial balance `(1+2t)² ≤ (1+|2t+u|)(1+|2t−u|)(1+u)²` | uniform `t^{-1}` decay of the squared archimedean ratio |
| `Re 1/(s−ρ) ≥ 0` for `Re ρ = 1/2 ≤ Re s` | monotonicity of the completed L-function under the Riemann hypothesis |
| polar factor bounds | passage from `Re s = 1/2+δ` to the critical line |
| `0 < log(ρ₂/ρ₁)/log(ρ₃/ρ₁) < 1` | Hadamard three-circle exponent |
| Lindelöf limit | `f(X) ≤ (δ/2)X + c + K₁^{1−a}(K₃X)^a` for all δ gives `f(X) ≤ εX` |

The arithmetic input (grand Riemann hypothesis and Ramanujan for GL(n), Rankin–Selberg pairs)
comes from the library at the repository root.

Build: `cd LindelofQUE && lake exe cache get && lake build`.
Every theorem depends only on `propext`, `Classical.choice`, `Quot.sound`.
