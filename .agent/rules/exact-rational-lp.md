---
description: "Enforce exact rational Farkas duality, anti-drift auditing, and model provenance for all Tuza LP scripts and certificates."
globs: ["lp/**/*.py", "certs/**/*.json", "experiments/**/lp_*.py"]
---

# Exact Rational LP Certification Rules

1. **Two-Stage Solve Protocol**:
   - Stage 1 (Discovery): Use `scipy.optimize.linprog(..., method="highs")` to locate an optimal basis $B$ and identify tight constraints (`slack < 1e-9`).
   - Stage 2 (Exact Certification): Reconstruct the exact `sympy.Matrix` $A_B, b_B, c_B$ using `sympy.Rational` (NEVER pass Python floats into `sympy.Rational()` without explicit numerator/denominator integers!). Solve $y_B^T A_B = c_B^T$ exactly over $\mathbb{Q}$.
2. **Mandatory Farkas Dual Checks**:
   - Verify `all(yi >= 0 for yi in y)` for every inequality row.
   - Verify `(y.T * A_ub + z.T * A_eq) == c.T` (or $\ge c^T$ for non-negative primal variables) using exact symbolic subtraction `== 0`.
   - Verify `exact_bound = y.T * b_ub + z.T * b_eq` satisfies `exact_bound < Rational(8, 3)`.
3. **Ablation Regression Check**:
   - Every certification script MUST run an automatic toggle-off baseline test confirming that removing the new candidate row(s) restores the exact baseline optimum `Rational(8, 3)` and preserves the $(12, 32)$ tight core.
4. **Certificate Artifact Schema**:
   - Write every verified result to `certs/<exp_id>_cert.json` containing: `provenance`, `exact_bound_num`, `exact_bound_den`, `gap_below_8_3_num`, `gap_below_8_3_den`, `active_rows`, `exact_dual_multipliers` (as `"p/q"` strings), and `baseline_ablation_passed: true`.
