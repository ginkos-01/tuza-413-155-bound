---
name: tuza-lp-certifier
description: "Independently audits candidate LP inequalities for Tuza's Conjecture, computes exact SymPy/Fraction Farkas dual certificates strictly below 8/3, runs ablation regression against the 8/3 baseline, and evaluates model-independent 3-way dual interpolation bounds."
---

# Skill: Tuza Exact Rational LP Certifier

## Purpose

Provide a hermetically sealed, zero-floating-point verification gate for any candidate inequality or 6th cover proposed to break the $8/3$ general-graph barrier.

## Input Contract

A JSON specification file `candidate.json` containing:

- `matrix_path`: path to base LP matrix JSON (must declare provenance).
- `candidate_rows`: list of `{ "name": str, "coeffs": {var: "num/den"}, "rhs": "num/den", "eta_scope": "all_eta" | "eta_zero_only", "audit_cert_path": str }`.
- Optional `interpolation_params`: `{ "delta_u": "p/q", "C_eta": "p/q", "C_u_grid": [18, 36, 72, 144] }` for model-independent bound calculation.

## Execution Protocol (Step-by-Step)

1. **Audit Prerequisite Check**: Reject immediately (`EXIT 1`) if `audit_cert_path` is missing or does not contain `"status": "PASS_ZERO_VIOLATIONS"` from `oap-counterexample-hunter`.
2. **Baseline Ablation Verification**: Solve the base matrix WITHOUT `candidate_rows` via exact rational arithmetic; assert exact optimum `== 8/3` and log primal $(12, 32)$ core + dual weights.
3. **Candidate Exact Certification**:
   - Append `candidate_rows` (if `eta_scope == "eta_zero_only"`, require explicit `-C_eta * eta` relaxation before running on general $\eta \ge 0$).
   - Run HiGHS to extract candidate optimal basis; invert basis matrix exactly in SymPy.
   - Verify non-negativity of all dual multipliers $y \ge 0$ and exact dual feasibility $y^T A \ge c^T$ over $\mathbb{Q}$.
   - Compute exact rational bound $B = p/q$ and exact gap $\Delta = 8/3 - B$.
4. **Model-Independent Sanity Cross-Check**: Whenever `delta_u > 0` is certified, compute exact 3-way elimination bound:
   $$B_{\text{uncond}} = \frac{8}{3} - \frac{8\delta_u}{3(9 C_\eta C_u + 108 C_u + 772\delta_u)}$$
   over `C_u_grid` to verify sensitivity robustness independent of base matrix provenance.
5. **Output**: Emit signed JSON certificate to `certs/<run_id>.cert.json` with `PASS_STRICT_BELOW_8_3`, `PASS_NO_IMPROVEMENT` (still `8/3`), or `FAIL_INVALID_DUAL`.
