module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru Meterez, Depen Morwani, Jingfeng
   Wu, Costin-Andrei Oncescu, Cengiz Pehlevan, Sham Kakade, "Seesaw: Accelerating Training by
   Balancing Learning Rate and Batch Size Scheduling", arXiv:2510.14717 (v1),
   https://arxiv.org/abs/2510.14717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14717.Defs
public import Papers.arxiv_2510_14717.Lemmas
public import Papers.arxiv_2510_14717.SchedulersAndSpeedup

/-!
# Main Equivalence Theorems for SGD and Normalized SGD Schedules

This module formalizes the two main theoretical results of `arXiv:2510.14717v1`:
1. **Theorem 1 (`thm:sgd_bounded_risks`, `arxiv.tex:317-335`)**: For mini-batch SGD on Gaussian
   linear regression with positive definite data covariance `H` and noise variance `σ^2`, two
   phase-indexed geometric schedules `(η_k, B_k) = (η / α_1^k, B b_1^k)` and
   `(η'_k, B'_k) = (η / α_2^k, B b_2^k)` with `α_1 b_1 = α_2 b_2` and `α_1 ≤ α_2`, processing
   the same number of samples `(b_2^s P_s) (B b_1^s) = (b_1^s P_s) (B b_2^s)` in every phase `s`,
   achieve equivalent excess and total population risks up to explicit `c`-dependent constants:
   `R(1.01 · η'_k, B'_k) ≤ 4.04 (1 + 4c) R(η_k, B_k)` and
   `R(η_k, B_k) ≤ 4 (1 + 4c) R(η'_k, B'_k)`.
2. **Variance-Dominated NSGD Reduction (`eq:nsgd_var_dom`, `arxiv.tex:732-740`)** and
   **Corollary 1 (`cor:normalized_sgd_bounded_risks`, `arxiv.tex:340-358`)**: Under the
   variance-dominated regime `E ‖g_t‖^2 = (σ^2 / B_k) Tr(H)`, normalized SGD reduces identically
   to SGD with rescaled learning rate `η̃ = η √B / √(σ^2 Tr(H))` and decay factor `α / √β`,
   yielding risk equivalence whenever `α_1 √b_1 = α_2 √b_2`, `α_i ≥ √b_i`, and `η̃ ≤ 0.01 / Tr(H)`.
3. **Intended-Domain Non-Vacuity Witness**: verifies that all hypotheses of Theorem 1 (including
   `AllPhasesBoundedRisk`) hold jointly on a non-degenerate 2D anisotropic Gaussian linear
   regression problem.

## Main declarations

- `phase_sample_count_eq`: equal sample complexity
  `(b_2^s * P s) * (B * b_1^s) = (b_1^s * P s) * (B * b_2^s)`.
- `sgd_bounded_excess_risks`: two-sided excess-risk equivalence for Theorem
  `thm:sgd_bounded_risks`.
- `sgd_bounded_risks`: two-sided total population risk equivalence for Theorem
  `thm:sgd_bounded_risks`.
- `nsgd_reduces_to_sgd_of_variance_dominated`: exact trajectory identity between variance-dominated
  NSGD and rescaled SGD (`eq:nsgd_var_dom`).
- `normalized_sgd_bounded_risks`: two-sided risk equivalence for Corollary
  `cor:normalized_sgd_bounded_risks`.
- `main_theorems_nonvacuous_witness`: concrete 2D joint inhabitation of all hypotheses of Theorem 1.

## Source correspondence

- Section 3.1 (`thm:sgd_bounded_risks`, `cor:normalized_sgd_bounded_risks`, `arxiv.tex:317-358`).
- Appendix A.2 (`arxiv.tex:521-637`): proof of Theorem 1.
- Appendix B (`app:normalized_sgd_analysis`, `arxiv.tex:644-740`): reduction of NSGD to SGD.

## Formalization notes

- In `arxiv.tex:342`, Corollary `cor:normalized_sgd_bounded_risks` states `η ≤ 0.01 / Tr(H)` and
  omits `α_i ≥ √β_i`; applying Theorem 1 to the rescaled SGD process requires the effective
  step-size bound `η̃ = η √B / √(σ^2 Tr(H)) ≤ 0.01 / Tr(H)` and non-divergence `α_i ≥ √b_i`.
-/

public section

namespace Papers.arxiv_2510_14717

open scoped BigOperators Matrix

section MainTheorems

variable {ι : Type*} [Fintype ι]

/-- Equal per-phase sample complexity: in phase `s`, running `b_2^s * P s` steps at batch size
`B * b_1^s` processes the exact same number of samples as `b_1^s * P s` steps at batch size
`B * b_2^s`. -/
theorem phase_sample_count_eq (B : ℝ) (b1 b2 : ℕ) (P : ℕ → ℕ) (s : ℕ) :
    ((b2 ^ s * P s : ℕ) : ℝ) * phaseBatch B (b1 : ℝ) s =
      ((b1 ^ s * P s : ℕ) : ℝ) * phaseBatch B (b2 : ℝ) s := by
  rw [phaseBatch_def, phaseBatch_def]
  push_cast
  ring

/-- **Theorem 1 (`thm:sgd_bounded_risks`, excess risk form, `arxiv.tex:317-335`)**:
For mini-batch SGD on noisy linear regression with positive definite data covariance `H`,
two phase-indexed schedules `(η_k, B_k) = (η / α_1^k, B b_1^k)` and
`(η'_k, B'_k) = (η / α_2^k, B b_2^k)` with `α_1 b_1 = α_2 b_2` and `α_1 ≤ α_2` satisfy
`excessRisk(1.01 · η'_k, B'_k) ≤ 4.04 (1 + 4c) excessRisk(η_k, B_k)` and
`excessRisk(η_k, B_k) ≤ 4 (1 + 4c) excessRisk(η'_k, B'_k)`. -/
theorem sgd_bounded_excess_risks [DecidableEq ι] {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {Sigma0 : Matrix ι ι ℝ} (hm0 : ∀ j, 0 ≤ diagIterates hH Sigma0 j)
    {sigmaSq eta B alpha1 alpha2 c : ℝ} {b1 b2 : ℕ}
    (hsigma : 0 ≤ sigmaSq) (heta : 0 < eta) (heta_ub : eta ≤ 0.01 / H.trace)
    (hB : 0 < B) (halpha1 : 1 ≤ alpha1) (halpha2 : 1 ≤ alpha2)
    (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (hbal : alpha1 * (b1 : ℝ) = alpha2 * (b2 : ℝ)) (halpha_le : alpha1 ≤ alpha2)
    (hc : 0 ≤ c) (P : ℕ → ℕ) (k : ℕ)
    (hrisk1 : AllPhasesBoundedRisk (eigvals hH) sigmaSq eta B alpha1 (b1 : ℝ)
      (fun s ↦ b2 ^ s * P s) (diagIterates hH Sigma0) c k)
    (hrisk2 : AllPhasesBoundedRisk (eigvals hH) sigmaSq (1.01 * eta) B alpha2 (b2 : ℝ)
      (fun s ↦ b1 ^ s * P s) (diagIterates hH Sigma0) c k) :
    excessRiskDiag (eigvals hH)
        (runPhases (eigvals hH) sigmaSq (1.01 * eta) B alpha2 (b2 : ℝ)
          (fun s ↦ b1 ^ s * P s) (diagIterates hH Sigma0) k) ≤
      4.04 * (1 + 4 * c) *
        excessRiskDiag (eigvals hH)
          (runPhases (eigvals hH) sigmaSq eta B alpha1 (b1 : ℝ)
            (fun s ↦ b2 ^ s * P s) (diagIterates hH Sigma0) k) ∧
    excessRiskDiag (eigvals hH)
        (runPhases (eigvals hH) sigmaSq eta B alpha1 (b1 : ℝ)
          (fun s ↦ b2 ^ s * P s) (diagIterates hH Sigma0) k) ≤
      4 * (1 + 4 * c) *
        excessRiskDiag (eigvals hH)
          (runPhases (eigvals hH) sigmaSq eta B alpha2 (b2 : ℝ)
            (fun s ↦ b1 ^ s * P s) (diagIterates hH Sigma0) k) := by
  have hlam_pos : ∀ j, 0 < eigvals hH j := eigvals_pos hH
  have htr_pos : 0 < H.trace := by
    have hnonempty : Nonempty ι := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have htr0 : H.trace = 0 := by simp [Matrix.trace]
      rw [htr0, div_zero] at heta_ub
      linarith
    exact trace_pos_of_posDef hH
  have hstep : ∀ j, eta * eigvals hH j ≤ 0.01 := by
    intro j
    calc
      eta * eigvals hH j ≤ eta * H.trace :=
        mul_le_mul_of_nonneg_left (eigvals_le_trace hH j) heta.le
      _ ≤ (0.01 / H.trace) * H.trace :=
        mul_le_mul_of_nonneg_right heta_ub htr_pos.le
      _ = 0.01 := div_mul_cancel₀ _ (ne_of_gt htr_pos)
  have hlow := runPhases_lower_bound hlam_pos hm0 hsigma heta hstep hB
    halpha1 halpha2 hb1 hb2 hbal halpha_le hc P k hrisk2
  have hupp := runPhases_upper_bound hlam_pos hm0 hsigma heta hstep hB
    halpha1 halpha2 hb1 hb2 hbal halpha_le hc P k hrisk1
  constructor
  · rw [excessRiskDiag_def, excessRiskDiag_def]
    have hsum : ∑ i, eigvals hH i *
        runPhases (eigvals hH) sigmaSq (1.01 * eta) B alpha2 (b2 : ℝ)
          (fun s ↦ b1 ^ s * P s) (diagIterates hH Sigma0) k i ≤
        ∑ i, eigvals hH i * (4 * 1.01 * (1 + 4 * c) *
          runPhases (eigvals hH) sigmaSq eta B alpha1 (b1 : ℝ)
            (fun s ↦ b2 ^ s * P s) (diagIterates hH Sigma0) k i) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hlow i) (eigvals_nonneg hH i)
    have hfactor : ∑ i, eigvals hH i * (4 * 1.01 * (1 + 4 * c) *
        runPhases (eigvals hH) sigmaSq eta B alpha1 (b1 : ℝ)
          (fun s ↦ b2 ^ s * P s) (diagIterates hH Sigma0) k i) =
        4 * 1.01 * (1 + 4 * c) * ∑ i, eigvals hH i *
          runPhases (eigvals hH) sigmaSq eta B alpha1 (b1 : ℝ)
            (fun s ↦ b2 ^ s * P s) (diagIterates hH Sigma0) k i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith
  · rw [excessRiskDiag_def, excessRiskDiag_def]
    have hsum : ∑ i, eigvals hH i *
        runPhases (eigvals hH) sigmaSq eta B alpha1 (b1 : ℝ)
          (fun s ↦ b2 ^ s * P s) (diagIterates hH Sigma0) k i ≤
        ∑ i, eigvals hH i * (4 * (1 + 4 * c) *
          runPhases (eigvals hH) sigmaSq eta B alpha2 (b2 : ℝ)
            (fun s ↦ b1 ^ s * P s) (diagIterates hH Sigma0) k i) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hupp i) (eigvals_nonneg hH i)
    have hfactor : ∑ i, eigvals hH i * (4 * (1 + 4 * c) *
        runPhases (eigvals hH) sigmaSq eta B alpha2 (b2 : ℝ)
          (fun s ↦ b1 ^ s * P s) (diagIterates hH Sigma0) k i) =
        4 * (1 + 4 * c) * ∑ i, eigvals hH i *
          runPhases (eigvals hH) sigmaSq eta B alpha2 (b2 : ℝ)
            (fun s ↦ b1 ^ s * P s) (diagIterates hH Sigma0) k i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith

/-- **Theorem 1 (`thm:sgd_bounded_risks`, total population risk `R(·) = excessRisk(·) + σ^2 / 2`,
`arxiv.tex:317-335`)**:
Under the hypotheses of `sgd_bounded_excess_risks`, the total population risks satisfy
`R(1.01 · η'_k, B'_k) ≤ 4.04 (1 + 4c) R(η_k, B_k)` and
`R(η_k, B_k) ≤ 4 (1 + 4c) R(η'_k, B'_k)`. -/
theorem sgd_bounded_risks [DecidableEq ι] {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {Sigma0 : Matrix ι ι ℝ} (hm0 : ∀ j, 0 ≤ diagIterates hH Sigma0 j)
    {sigmaSq eta B alpha1 alpha2 c : ℝ} {b1 b2 : ℕ}
    (hsigma : 0 ≤ sigmaSq) (heta : 0 < eta) (heta_ub : eta ≤ 0.01 / H.trace)
    (hB : 0 < B) (halpha1 : 1 ≤ alpha1) (halpha2 : 1 ≤ alpha2)
    (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (hbal : alpha1 * (b1 : ℝ) = alpha2 * (b2 : ℝ)) (halpha_le : alpha1 ≤ alpha2)
    (hc : 0 ≤ c) (P : ℕ → ℕ) (k : ℕ)
    (hrisk1 : AllPhasesBoundedRisk (eigvals hH) sigmaSq eta B alpha1 (b1 : ℝ)
      (fun s ↦ b2 ^ s * P s) (diagIterates hH Sigma0) c k)
    (hrisk2 : AllPhasesBoundedRisk (eigvals hH) sigmaSq (1.01 * eta) B alpha2 (b2 : ℝ)
      (fun s ↦ b1 ^ s * P s) (diagIterates hH Sigma0) c k) :
    (excessRiskDiag (eigvals hH)
        (runPhases (eigvals hH) sigmaSq (1.01 * eta) B alpha2 (b2 : ℝ)
          (fun s ↦ b1 ^ s * P s) (diagIterates hH Sigma0) k) + sigmaSq / 2) ≤
      4.04 * (1 + 4 * c) *
        (excessRiskDiag (eigvals hH)
          (runPhases (eigvals hH) sigmaSq eta B alpha1 (b1 : ℝ)
            (fun s ↦ b2 ^ s * P s) (diagIterates hH Sigma0) k) + sigmaSq / 2) ∧
    (excessRiskDiag (eigvals hH)
        (runPhases (eigvals hH) sigmaSq eta B alpha1 (b1 : ℝ)
          (fun s ↦ b2 ^ s * P s) (diagIterates hH Sigma0) k) + sigmaSq / 2) ≤
      4 * (1 + 4 * c) *
        (excessRiskDiag (eigvals hH)
          (runPhases (eigvals hH) sigmaSq eta B alpha2 (b2 : ℝ)
            (fun s ↦ b1 ^ s * P s) (diagIterates hH Sigma0) k) + sigmaSq / 2) := by
  obtain ⟨h1, h2⟩ := sgd_bounded_excess_risks hH hm0 hsigma heta heta_ub hB
    halpha1 halpha2 hb1 hb2 hbal halpha_le hc P k hrisk1 hrisk2
  have hc1 : 1 ≤ 4.04 * (1 + 4 * c) := by nlinarith
  have hc2 : 1 ≤ 4 * (1 + 4 * c) := by nlinarith
  have hs : 0 ≤ sigmaSq / 2 := by linarith
  constructor <;> nlinarith

/-- **Variance-Dominated NSGD Reduction (`eq:nsgd_var_dom`, `arxiv.tex:339, 732-740`)**:
When `E ‖g_{k,j}‖^2 = (σ^2 / (B β^k)) Tr(H)` across all steps, normalized SGD with base learning
rate `η`, batch size `B`, decay `α`, and ramp `β` is identical to mini-batch SGD with effective
base learning rate `η̃ = η √B / √(σ^2 Tr(H))` and decay factor `α̃ = α / √β`. -/
theorem nsgd_reduces_to_sgd_of_variance_dominated (lam : ι → ℝ)
    {trH sigmaSq eta B alpha beta : ℝ}
    (htrH : 0 < trH) (hsigma : 0 < sigmaSq) (hB : 0 < B) (halpha : 0 < alpha) (hbeta : 0 < beta)
    (steps : ℕ → ℕ) (gradSq : ℕ → ℕ → ℝ)
    (hvardom : IsVarianceDominated trH sigmaSq (phaseBatch B beta) gradSq)
    (m0 : ι → ℝ) (k : ℕ) :
    runNSGDPhases lam sigmaSq eta B alpha beta steps gradSq m0 k =
      runPhases lam sigmaSq (eta * Real.sqrt B / Real.sqrt (sigmaSq * trH)) B
        (alpha / Real.sqrt beta) beta steps m0 k := by
  have heff_lr : ∀ s j,
      nsgdEffectiveLR (phaseLR eta alpha s) (gradSq s j) =
        phaseLR (eta * Real.sqrt B / Real.sqrt (sigmaSq * trH)) (alpha / Real.sqrt beta) s := by
    intro s j
    rw [nsgdEffectiveLR_def, hvardom s j, phaseBatch_def, phaseLR_def, phaseLR_def]
    have hsqrt_beta_pos : 0 < Real.sqrt beta := Real.sqrt_pos.mpr hbeta
    have hsqrt_pow : Real.sqrt (beta ^ s) = Real.sqrt beta ^ s := by
      induction s with
      | zero => simp
      | succ n ih =>
          rw [pow_succ, Real.sqrt_mul (pow_nonneg hbeta.le n), ih, pow_succ]
    have hden_eq : Real.sqrt ((sigmaSq / (B * beta ^ s)) * trH) =
        Real.sqrt (sigmaSq * trH) / (Real.sqrt B * Real.sqrt beta ^ s) := by
      have hrew : (sigmaSq / (B * beta ^ s)) * trH = (sigmaSq * trH) / (B * beta ^ s) := by ring
      rw [hrew, Real.sqrt_div (mul_nonneg hsigma.le htrH.le), Real.sqrt_mul hB.le, hsqrt_pow]
    rw [hden_eq, div_pow]
    have h1 : Real.sqrt (sigmaSq * trH) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (mul_pos hsigma htrH))
    have h2 : Real.sqrt B ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hB)
    have h3 : Real.sqrt beta ^ s ≠ 0 := pow_ne_zero s (ne_of_gt hsqrt_beta_pos)
    have h4 : alpha ^ s ≠ 0 := pow_ne_zero s (ne_of_gt halpha)
    field_simp
  have hsingle : ∀ (s n : ℕ) (m : ι → ℝ),
      runNSGDSinglePhase lam sigmaSq (phaseLR eta alpha s) (phaseBatch B beta s)
        (gradSq s) n m =
      (sgdDiagStep lam sigmaSq
        (phaseLR (eta * Real.sqrt B / Real.sqrt (sigmaSq * trH)) (alpha / Real.sqrt beta) s)
        (phaseBatch B beta s))^[n] m := by
    intro s n
    induction n with
    | zero => intro m; rfl
    | succ n ih =>
        intro m
        rw [runNSGDSinglePhase_succ, ih m, heff_lr s n, Function.iterate_succ_apply']
  induction k with
  | zero =>
      rw [runNSGDPhases_zero, runPhases_zero, runSinglePhase_def]
      exact hsingle 0 (steps 0) m0
  | succ k ih =>
      rw [runNSGDPhases_succ, runPhases_succ, runSinglePhase_def, ih]
      exact hsingle (k + 1) (steps (k + 1)) _

/-- **Corollary 1 (`cor:normalized_sgd_bounded_risks`, `arxiv.tex:340-358`)**:
Under variance dominance `E ‖g_{k,j}‖^2 = (σ^2 / B_k) Tr(H)` and bounded risk, two normalized
SGD schedules `(η_k, B_k) = (η / α_1^k, B b_1^k)` and `(η'_k, B'_k) = (η / α_2^k, B b_2^k)`
with `α_1 √b_1 = α_2 √b_2`, `α_1 / √b_1 ≤ α_2 / √b_2`, non-divergence `√b_i ≤ α_i`, and
effective initial step size `η̃ = η √B / √(σ^2 Tr(H)) ≤ 0.01 / Tr(H)` achieve equivalent
population risks:
`R_NSGD(1.01 · η'_k, B'_k) ≤ 4.04 (1 + 4c) R_NSGD(η_k, B_k)` and
`R_NSGD(η_k, B_k) ≤ 4 (1 + 4c) R_NSGD(η'_k, B'_k)`. -/
theorem normalized_sgd_bounded_risks [DecidableEq ι] [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {Sigma0 : Matrix ι ι ℝ} (hm0 : ∀ j, 0 ≤ diagIterates hH Sigma0 j)
    {sigmaSq eta B alpha1 alpha2 c : ℝ} {b1 b2 : ℕ}
    (hsigma : 0 < sigmaSq) (heta : 0 < eta) (hB : 0 < B)
    (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (hnondiv1 : Real.sqrt (b1 : ℝ) ≤ alpha1) (hnondiv2 : Real.sqrt (b2 : ℝ) ≤ alpha2)
    (hbal : alpha1 * Real.sqrt (b1 : ℝ) = alpha2 * Real.sqrt (b2 : ℝ))
    (halpha_le : alpha1 / Real.sqrt (b1 : ℝ) ≤ alpha2 / Real.sqrt (b2 : ℝ))
    (heta_eff_ub : eta * Real.sqrt B / Real.sqrt (sigmaSq * H.trace) ≤ 0.01 / H.trace)
    (hc : 0 ≤ c) (P : ℕ → ℕ) (k : ℕ)
    (gradSq1 gradSq2 gradSq2_scaled : ℕ → ℕ → ℝ)
    (hvardom1 : IsVarianceDominated H.trace sigmaSq (phaseBatch B (b1 : ℝ)) gradSq1)
    (hvardom2 : IsVarianceDominated H.trace sigmaSq (phaseBatch B (b2 : ℝ)) gradSq2)
    (hvardom2s : IsVarianceDominated H.trace sigmaSq (phaseBatch B (b2 : ℝ)) gradSq2_scaled)
    (hrisk1 : AllPhasesBoundedRisk (eigvals hH) sigmaSq
      (eta * Real.sqrt B / Real.sqrt (sigmaSq * H.trace)) B
      (alpha1 / Real.sqrt (b1 : ℝ)) (b1 : ℝ)
      (fun s ↦ b2 ^ s * P s) (diagIterates hH Sigma0) c k)
    (hrisk2 : AllPhasesBoundedRisk (eigvals hH) sigmaSq
      (1.01 * (eta * Real.sqrt B / Real.sqrt (sigmaSq * H.trace))) B
      (alpha2 / Real.sqrt (b2 : ℝ)) (b2 : ℝ)
      (fun s ↦ b1 ^ s * P s) (diagIterates hH Sigma0) c k) :
    (excessRiskDiag (eigvals hH)
        (runNSGDPhases (eigvals hH) sigmaSq (1.01 * eta) B alpha2 (b2 : ℝ)
          (fun s ↦ b1 ^ s * P s) gradSq2_scaled (diagIterates hH Sigma0) k) + sigmaSq / 2) ≤
      4.04 * (1 + 4 * c) *
        (excessRiskDiag (eigvals hH)
          (runNSGDPhases (eigvals hH) sigmaSq eta B alpha1 (b1 : ℝ)
            (fun s ↦ b2 ^ s * P s) gradSq1 (diagIterates hH Sigma0) k) + sigmaSq / 2) ∧
    (excessRiskDiag (eigvals hH)
        (runNSGDPhases (eigvals hH) sigmaSq eta B alpha1 (b1 : ℝ)
          (fun s ↦ b2 ^ s * P s) gradSq1 (diagIterates hH Sigma0) k) + sigmaSq / 2) ≤
      4 * (1 + 4 * c) *
        (excessRiskDiag (eigvals hH)
          (runNSGDPhases (eigvals hH) sigmaSq eta B alpha2 (b2 : ℝ)
            (fun s ↦ b1 ^ s * P s) gradSq2 (diagIterates hH Sigma0) k) + sigmaSq / 2) := by
  have htr_pos : 0 < H.trace := trace_pos_of_posDef hH
  have hb1_pos : (0 : ℝ) < (b1 : ℝ) := by positivity
  have hb2_pos : (0 : ℝ) < (b2 : ℝ) := by positivity
  have hsq1_pos : 0 < Real.sqrt (b1 : ℝ) := Real.sqrt_pos.mpr hb1_pos
  have hsq2_pos : 0 < Real.sqrt (b2 : ℝ) := Real.sqrt_pos.mpr hb2_pos
  have ha1_pos : 0 < alpha1 := lt_of_lt_of_le hsq1_pos hnondiv1
  have ha2_pos : 0 < alpha2 := lt_of_lt_of_le hsq2_pos hnondiv2
  have ha1_eff : 1 ≤ alpha1 / Real.sqrt (b1 : ℝ) := (one_le_div hsq1_pos).mpr hnondiv1
  have ha2_eff : 1 ≤ alpha2 / Real.sqrt (b2 : ℝ) := (one_le_div hsq2_pos).mpr hnondiv2
  have hbal_eff : (alpha1 / Real.sqrt (b1 : ℝ)) * (b1 : ℝ) =
      (alpha2 / Real.sqrt (b2 : ℝ)) * (b2 : ℝ) := by
    have h1 : (alpha1 / Real.sqrt (b1 : ℝ)) * (b1 : ℝ) = alpha1 * Real.sqrt (b1 : ℝ) := by
      conv_lhs => arg 2; rw [← Real.mul_self_sqrt hb1_pos.le]
      rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (ne_of_gt hsq1_pos)]
    have h2 : (alpha2 / Real.sqrt (b2 : ℝ)) * (b2 : ℝ) = alpha2 * Real.sqrt (b2 : ℝ) := by
      conv_lhs => arg 2; rw [← Real.mul_self_sqrt hb2_pos.le]
      rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (ne_of_gt hsq2_pos)]
    rw [h1, h2, hbal]
  have heta_eff_pos : 0 < eta * Real.sqrt B / Real.sqrt (sigmaSq * H.trace) := by
    have : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
    have : 0 < Real.sqrt (sigmaSq * H.trace) := Real.sqrt_pos.mpr (mul_pos hsigma htr_pos)
    positivity
  rw [nsgd_reduces_to_sgd_of_variance_dominated _ htr_pos hsigma hB ha1_pos hb1_pos _ _ hvardom1,
    nsgd_reduces_to_sgd_of_variance_dominated _ htr_pos hsigma hB ha2_pos hb2_pos _ _ hvardom2,
    nsgd_reduces_to_sgd_of_variance_dominated _ htr_pos hsigma hB ha2_pos hb2_pos _ _ hvardom2s]
  have hmul_scale : (1.01 * eta) * Real.sqrt B / Real.sqrt (sigmaSq * H.trace) =
      1.01 * (eta * Real.sqrt B / Real.sqrt (sigmaSq * H.trace)) := by ring
  rw [hmul_scale]
  exact sgd_bounded_risks hH hm0 hsigma.le heta_eff_pos heta_eff_ub hB
    ha1_eff ha2_eff hb1 hb2 hbal_eff halpha_le hc P k hrisk1 hrisk2

end MainTheorems

section NonVacuityWitness

/-- Intended-domain non-vacuity check: exhibits a concrete 2D anisotropic positive-definite
covariance matrix `H = diag(1, 1/2)`, positive noise variance `σ^2 = 1`, initial zero error
covariance `Σ_0 = 0`, step size `η = 0.005 ≤ 0.01 / Tr(H)`, and paired schedules
`(α_1, b_1) = (1, 2)` and `(α_2, b_2) = (2, 1)` (`α_1 b_1 = α_2 b_2 = 2`) for which **all**
hypotheses of `sgd_bounded_risks` (including `AllPhasesBoundedRisk` with `c = 1`) hold jointly
for `k = 0`. -/
theorem main_theorems_nonvacuous_witness :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 / 2 : ℝ)]
    ∃ (hH : H.PosDef),
      let Sigma0 : Matrix (Fin 2) (Fin 2) ℝ := 0
      let sigmaSq : ℝ := 1
      let eta : ℝ := 0.005
      let B : ℝ := 1
      let alpha1 : ℝ := 1
      let alpha2 : ℝ := 2
      let b1 : ℕ := 2
      let b2 : ℕ := 1
      let c : ℝ := 1
      let P : ℕ → ℕ := fun _ ↦ 1
      (∀ j, 0 ≤ diagIterates hH Sigma0 j) ∧
        0 ≤ sigmaSq ∧ 0 < eta ∧ eta ≤ 0.01 / H.trace ∧ 0 < B ∧
        1 ≤ alpha1 ∧ 1 ≤ alpha2 ∧ 1 ≤ b1 ∧ 1 ≤ b2 ∧
        alpha1 * (b1 : ℝ) = alpha2 * (b2 : ℝ) ∧ alpha1 ≤ alpha2 ∧ 0 ≤ c ∧
        AllPhasesBoundedRisk (eigvals hH) sigmaSq eta B alpha1 (b1 : ℝ)
          (fun s ↦ b2 ^ s * P s) (diagIterates hH Sigma0) c 0 ∧
        AllPhasesBoundedRisk (eigvals hH) sigmaSq (1.01 * eta) B alpha2 (b2 : ℝ)
          (fun s ↦ b1 ^ s * P s) (diagIterates hH Sigma0) c 0 := by
  intro H
  have hH : H.PosDef := by
    rw [Matrix.PosDef]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [H]
    · intro x hx
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two,
        Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [H, Matrix.diagonal_apply, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        mul_zero, zero_mul, add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
        star_trivial]
      by_cases hx0 : x 0 = 0
      · have hx1 : x 1 ≠ 0 := by
          intro h1
          apply hx
          ext i
          fin_cases i <;> assumption
        have hsq1 : 0 < x 1 * x 1 := mul_self_pos.mpr hx1
        linarith [mul_self_nonneg (x 0)]
      · have hsq0 : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
        have hsq1 : 0 ≤ x 1 * x 1 := mul_self_nonneg (x 1)
        linarith
  refine ⟨hH, ?_⟩
  dsimp only
  have hdiag0 : diagIterates hH 0 = 0 := by
    ext i
    simp [diagIterates_def, rotateCov_def]
  have htr : H.trace = 3 / 2 := by
    simp [H, Matrix.trace]
    norm_num
  have heig_bound : ∀ i : Fin 2, eigvals hH i ≤ 3 / 2 := by
    intro i
    rw [← htr]
    exact eigvals_le_trace hH i
  have heig_pos : ∀ i : Fin 2, 0 < eigvals hH i := eigvals_pos hH
  have hstep1 : ∀ j,
      sgdDiagStep (eigvals hH) 1 (phaseLR 0.005 1 0) (phaseBatch 1 (2 : ℝ) 0) 0 j ≤ 0.0001 := by
    intro j
    rw [sgdDiagStep_apply, sgdDiagOperator_apply, phaseLR_def, phaseBatch_def]
    simp only [pow_zero, div_one, mul_one, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      zero_add]
    have hj := heig_bound j
    have hjp := heig_pos j
    nlinarith
  have hstep2 : ∀ j,
      sgdDiagStep (eigvals hH) 1 (phaseLR (1.01 * 0.005) 2 0)
        (phaseBatch 1 (1 : ℝ) 0) 0 j ≤ 0.0001 := by
    intro j
    rw [sgdDiagStep_apply, sgdDiagOperator_apply, phaseLR_def, phaseBatch_def]
    simp only [pow_zero, div_one, mul_one, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      zero_add]
    have hj := heig_bound j
    have hjp := heig_pos j
    nlinarith
  refine ⟨by simp [hdiag0], by norm_num, by norm_num, ?_, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_⟩
  · rw [htr]; norm_num
  · rw [hdiag0]
    refine ⟨?_, ?_⟩
    · intro s hs
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
      subst hs0
      intro j hj
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      simp only [Function.iterate_zero_apply, excessRiskDiag_def, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero]
      norm_num
    · simp only [runPhases_zero, runSinglePhase_def, pow_zero, mul_one,
        Function.iterate_one, excessRiskDiag_def]
      have hsum : ∑ i : Fin 2, eigvals hH i *
          sgdDiagStep (eigvals hH) 1 (phaseLR 0.005 1 0) (phaseBatch 1 (2 : ℝ) 0) 0 i ≤
          ∑ i : Fin 2, (3 / 2 : ℝ) * 0.0001 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul (heig_bound i) (hstep1 i)
          (sgdDiagStep_nonneg (fun j ↦ (heig_pos j).le) (fun _ ↦ le_rfl) (by norm_num)
            (by simp [phaseBatch_def]) i)
          (by norm_num)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      linarith
  · rw [hdiag0]
    refine ⟨?_, ?_⟩
    · intro s hs
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
      subst hs0
      intro j hj
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      simp only [Function.iterate_zero_apply, excessRiskDiag_def, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero]
      norm_num
    · simp only [runPhases_zero, runSinglePhase_def, pow_zero, mul_one,
        Function.iterate_one, excessRiskDiag_def]
      have hsum : ∑ i : Fin 2, eigvals hH i *
          sgdDiagStep (eigvals hH) 1 (phaseLR (1.01 * 0.005) 2 0)
            (phaseBatch 1 (1 : ℝ) 0) 0 i ≤
          ∑ i : Fin 2, (3 / 2 : ℝ) * 0.0001 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul (heig_bound i) (hstep2 i)
          (sgdDiagStep_nonneg (fun j ↦ (heig_pos j).le) (fun _ ↦ le_rfl) (by norm_num)
            (by simp [phaseBatch_def]) i)
          (by norm_num)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      linarith

end NonVacuityWitness

end Papers.arxiv_2510_14717
