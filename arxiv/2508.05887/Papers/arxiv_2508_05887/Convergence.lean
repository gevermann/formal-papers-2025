module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Nicola Bastianello,
   Themistoklis Charalambous, Karl H. Johansson, "Distributed Optimization and Learning for
   Automated Stepsize Selection with Finite Time Coordination", arXiv:2508.05887 (v1),
   https://arxiv.org/abs/2508.05887, DOI: https://doi.org/10.1109/CDC57313.2025.11312517.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2508_05887.ProblemFormulation

/-!
# Inexact Projected Gradient Descent Analysis and Appendix A Upstream Lemmas

This module formalizes the sound upstream definitions, contraction estimates, and intermediate
inequalities of Section V.B (Equations (11)–(12) and the exact contraction factor $\zeta^{[t]}$)
and Appendix A (Equations (17)–(20), pointwise Equation (21), and the telescoping recursion) of
`arXiv:2508.05887v1`, together with the sharp per-node noise projection bound ($\sqrt{|V|} \lambda
\sigma$), the counterexample to the $1$-based index range in Remark 2, and the 3-node unbalanced
strongly connected digraph witness used in `AlgorithmRefutation`:

1. **Inexact Projected Gradient Descent Representation (Equations (11)–(12))**:
   We define the stochastic-gradient projection error $\mathbf{e}_g^{[k]}$ (`stochGradError`,
   Equation (12)) and prove the inexact projected gradient descent
   decomposition
   $\mathbf{x}^{[k+1]} =
   \mathrm{proj}_C(\mathbf{x}^{[k]} - \lambda^{[k]} \nabla F(\mathbf{x}^{[k]})) +
   \mathbf{e}_g^{[k]}$ (`dlasStateStep_eq_inexact_projGrad`, Equation (11)).
2. **Exact Gradient-Step Contraction Factor $\zeta^{[t]}$**:
   We define $\zeta^{[t]} = \max\{|1 - \lambda^{[t]} L|, |1 - \lambda^{[t]} \mu|\}$
   (`contractionFactor`), prove that $\zeta^{[t]} \in (0, 1)$ whenever $0 < \mu < L$ and
   $0 < \lambda^{[t]} < 2 / L$, and prove the exact Taylor–Hendrickx–Glineur contraction bound
   $\|(\mathbf{x} - \lambda \nabla F(\mathbf{x})) - (\mathbf{y} - \lambda \nabla F(\mathbf{y}))\|
   \le \zeta \|\mathbf{x} - \mathbf{y}\|$ for all $\lambda \ge 0$ using Nesterov's interpolation
   inequality (`TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad`).
3. **Appendix A Intermediate Steps (Equations (17)–(21) and Telescoping Recursion)**:
   We formalize Equations (17)–(19) pointwise, Equation (20) for a deterministic stepsize
   $\lambda \ge 0$, the exact per-node projection error bound
   $\mathbb{E}[\|\mathbf{e}_g^{[k]}\|] \le \sqrt{|V|} \lambda \sigma$ under Assumption 3, and the
   telescoping linear recursion lemma.
4. **Refutation of Theorem 1 and Omission of Downstream Remark 2**:
   The compiled statement of Theorem 1 (Equation (13)) is refuted directly in
   `Papers.«arxiv-2508.05887».AlgorithmRefutation`, and downstream Remark 2 (Equation (14)) is
   omitted; we also prove an independent
   counterexample (`remark2_one_based_max_counterexample`) showing that the $1$-based running
   maxima $\max_{1 \le t \le k}$ written in Remark 2 fail to upper-bound Equation (13).

## Main declarations

- `Papers.«arxiv-2508.05887».stochGradError`,
  `Papers.«arxiv-2508.05887».dlasStateStep_eq_inexact_projGrad`,
  `Papers.«arxiv-2508.05887».contractionFactor`,
  `Papers.«arxiv-2508.05887».contractionFactor_mem_Ioo`,
  `Papers.«arxiv-2508.05887».norm_gradStep_sub_le_contractionFactor`
- `Papers.«arxiv-2508.05887».dlasStateStep_sub_opt_eq`,
  `Papers.«arxiv-2508.05887».norm_dlasStateStep_sub_opt_le`,
  `Papers.«arxiv-2508.05887».norm_projConsensus_gradStep_sub_opt_le`,
  `Papers.«arxiv-2508.05887».norm_dlasStateStep_sub_opt_le_contractionFactor`,
  `Papers.«arxiv-2508.05887».norm_stochGradError_le`,
  `Papers.«arxiv-2508.05887».norm_projConsensus_eq_inv_sqrt_card_mul_norm_sum`,
  `Papers.«arxiv-2508.05887».expected_norm_dlasStateStep_sub_opt_le_add_error`,
  `Papers.«arxiv-2508.05887».expected_norm_stochGradError_le_of_global_bound`,
  `Papers.«arxiv-2508.05887».expected_norm_stochGradError_le_sqrt_card_of_local_bound`,
  `Papers.«arxiv-2508.05887».oneStep_error_recursion_bound`,
  `Papers.«arxiv-2508.05887».remark2_one_based_max_counterexample`
- `Papers.«arxiv-2508.05887».unbalancedThreeNodeDigraph`,
  `Papers.«arxiv-2508.05887».isLoopless_unbalancedThreeNodeDigraph`,
  `Papers.«arxiv-2508.05887».isStronglyConnected_unbalancedThreeNodeDigraph`,
  `Papers.«arxiv-2508.05887».unbalancedThreeNodeDigraph_unbalanced`

## Source correspondence

- `main_old7_UPLOAD_Arxiv.tex` (`arXiv:2508.05887v1`):
  - Section V.B, Equations (11)–(12) (lines 640–651): `stochGradError`,
    `dlasStateStep_eq_inexact_projGrad`.
  - Section V.B, Theorem 1 contraction factor (line 661) and Appendix A, Equations (17)–(21)
    (lines 798–833): `contractionFactor`, `norm_gradStep_sub_le_contractionFactor`,
    `dlasStateStep_sub_opt_eq`, `norm_dlasStateStep_sub_opt_le`,
    `norm_projConsensus_gradStep_sub_opt_le`, `norm_stochGradError_le`,
    `expected_norm_dlasStateStep_sub_opt_le_add_error`,
    `expected_norm_stochGradError_le_sqrt_card_of_local_bound`, `oneStep_error_recursion_bound`.
  - Section V.B, Remark 2 (lines 669–678): `remark2_one_based_max_counterexample`.

## Formalization notes

See `Papers/arxiv-2508.05887/README.md` (`## Refuted Key Results` and `## Formalization Notes`)
and `Papers.«arxiv-2508.05887».AlgorithmRefutation` for the refutation of Theorem 1 (lines
655–662) and the independent $1$-based index discrepancy in Remark 2 (line 671).
-/

@[expose] public section

namespace Papers.arxiv_2508_05887

open Finset Matrix MeasureTheory TauCeti
open scoped InnerProductSpace

/-! ### 1. Inexact Projected Gradient Descent Representation (Equations (11)–(12)) -/

section InexactProjGrad

variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Equation (12) Stochastic Gradient Projection Error**:
$\mathbf{e}_g^{[k]} :=
\mathrm{proj}_C(\mathbf{x}^{[k]} - \lambda_i^{[k]} \hat{\nabla} f(\mathbf{x}^{[k]})) -
\mathrm{proj}_C(\mathbf{x}^{[k]} - \lambda_i^{[k]} \nabla f(\mathbf{x}^{[k]}))$. -/
noncomputable def stochGradError (x : PiLp 2 fun _ : V ↦ E) (lam : ℝ)
    (gHat gTrue : PiLp 2 fun _ : V ↦ E) : PiLp 2 fun _ : V ↦ E :=
  projConsensus (x - lam • gHat) - projConsensus (x - lam • gTrue)

/-- Definitional unfolding of `stochGradError`. -/
lemma stochGradError_def (x : PiLp 2 fun _ : V ↦ E) (lam : ℝ)
    (gHat gTrue : PiLp 2 fun _ : V ↦ E) :
    stochGradError x lam gHat gTrue =
      projConsensus (x - lam • gHat) - projConsensus (x - lam • gTrue) := rfl

/-- **Equation (11) Inexact Projected Gradient Descent Decomposition**:
$\mathbf{x}^{[k+1]} =
\mathrm{proj}_C(\mathbf{x}^{[k]} - \lambda_i^{[k]} \nabla f(\mathbf{x}^{[k]})) +
\mathbf{e}_g^{[k]}$. -/
theorem dlasStateStep_eq_inexact_projGrad (x : PiLp 2 fun _ : V ↦ E) (lam : ℝ)
    (gHat gTrue : PiLp 2 fun _ : V ↦ E) :
    dlasStateStep x lam gHat =
      projConsensus (x - lam • gTrue) + stochGradError x lam gHat gTrue := by
  rw [dlasStateStep_def, stochGradError, add_sub_cancel]

/-- **Appendix A Equation (17) (line 801)**:
$\mathbf{x}^{[k+1]} - \mathbf{x}^* =
\mathrm{proj}_C(\mathbf{x}^{[k]} - \lambda_i^{[k]} \nabla f(\mathbf{x}^{[k]})) - \mathbf{x}^* +
\mathbf{e}_g^{[k]}$. -/
theorem dlasStateStep_sub_opt_eq (x xStar : PiLp 2 fun _ : V ↦ E) (lam : ℝ)
    (gHat gTrue : PiLp 2 fun _ : V ↦ E) :
    dlasStateStep x lam gHat - xStar =
      (projConsensus (x - lam • gTrue) - xStar) + stochGradError x lam gHat gTrue := by
  rw [dlasStateStep_eq_inexact_projGrad x lam gHat gTrue]
  abel

/-- **Appendix A Equation (18) (lines 805–806)**:
$\|\mathbf{x}^{[k+1]} - \mathbf{x}^*\| \le
\|\mathrm{proj}_C(\mathbf{x}^{[k]} - \lambda_i^{[k]} \nabla f(\mathbf{x}^{[k]})) - \mathbf{x}^*\| +
\|\mathbf{e}_g^{[k]}\|$. -/
theorem norm_dlasStateStep_sub_opt_le (x xStar : PiLp 2 fun _ : V ↦ E) (lam : ℝ)
    (gHat gTrue : PiLp 2 fun _ : V ↦ E) :
    ‖dlasStateStep x lam gHat - xStar‖ ≤
      ‖projConsensus (x - lam • gTrue) - xStar‖ + ‖stochGradError x lam gHat gTrue‖ := by
  rw [dlasStateStep_sub_opt_eq x xStar lam gHat gTrue]
  exact norm_add_le _ _

/-- **Appendix A Equation (21) Pointwise Step (i) (lines 826–828)**:
Using $1$-Lipschitz continuity of $\mathrm{proj}_C$ (Bauschke & Combettes Proposition 4.16),
for $\lambda \ge 0$,
$\|\mathbf{e}_g^{[k]}\| \le \|(\mathbf{x}^{[k]} - \lambda \hat{\nabla} f(\mathbf{x}^{[k]})) -
(\mathbf{x}^{[k]} - \lambda \nabla f(\mathbf{x}^{[k]}))\| =
\lambda \|\hat{\nabla} f(\mathbf{x}^{[k]}) - \nabla f(\mathbf{x}^{[k]})\|$. -/
theorem norm_stochGradError_le (x : PiLp 2 fun _ : V ↦ E) {lam : ℝ} (hlam : 0 ≤ lam)
    (gHat gTrue : PiLp 2 fun _ : V ↦ E) :
    ‖stochGradError x lam gHat gTrue‖ ≤ lam * ‖gHat - gTrue‖ := by
  have h1 : ‖stochGradError x lam gHat gTrue‖ ≤ ‖(x - lam • gHat) - (x - lam • gTrue)‖ :=
    norm_projConsensus_sub_le (x - lam • gHat) (x - lam • gTrue)
  have h2 : (x - lam • gHat) - (x - lam • gTrue) = -(lam • (gHat - gTrue)) := by
    rw [smul_sub]
    abel
  rw [h2, norm_neg, norm_smul, Real.norm_of_nonneg hlam] at h1
  exact h1

/-- Exact $L^2$ norm of the consensus projection:
$\|\mathrm{proj}_C(\mathbf{d})\| = \frac{1}{\sqrt{|V|}} \left\|\sum_{j \in V} d_j\right\|$. -/
theorem norm_projConsensus_eq_inv_sqrt_card_mul_norm_sum [Nonempty V]
    (d : PiLp 2 fun _ : V ↦ E) :
    ‖projConsensus d‖ = (Real.sqrt (Fintype.card V : ℝ))⁻¹ * ‖∑ j : V, d j‖ := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ‖projConsensus d‖ ^ 2 =
      ((Real.sqrt (Fintype.card V : ℝ))⁻¹ * ‖∑ j : V, d j‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ i : V, ‖projConsensus d i‖ ^ 2 =
        ((Fintype.card V : ℝ)⁻¹ * ‖∑ j : V, d j‖) ^ 2 := fun i ↦ by
      rw [projConsensus_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
    simp_rw [hterm, sum_const, card_univ, nsmul_eq_mul, mul_pow, inv_pow,
      Real.sq_sqrt hcard_pos.le]
    have hne : (Fintype.card V : ℝ) ≠ 0 := hcard_pos.ne'
    field_simp
  have hnonneg : 0 ≤ (Real.sqrt (Fintype.card V : ℝ))⁻¹ * ‖∑ j : V, d j‖ := by positivity
  exact (sq_eq_sq₀ (norm_nonneg _) hnonneg).mp hsq

/-- Exact pointwise norm of `stochGradError`:
$\|\mathbf{e}_g^{[k]}\| = \frac{\lambda}{\sqrt{|V|}}
\left\|\sum_{j \in V} (\hat{g}_j - g_j)\right\|$ for $\lambda \ge 0$. -/
theorem norm_stochGradError_eq [Nonempty V] (x : PiLp 2 fun _ : V ↦ E) {lam : ℝ}
    (hlam : 0 ≤ lam) (gHat gTrue : PiLp 2 fun _ : V ↦ E) :
    ‖stochGradError x lam gHat gTrue‖ =
      lam * ((Real.sqrt (Fintype.card V : ℝ))⁻¹ * ‖∑ j : V, (gHat j - gTrue j)‖) := by
  have hlin : stochGradError x lam gHat gTrue = -(lam • projConsensus (gHat - gTrue)) := by
    rw [stochGradError_def, ← map_sub]
    have hsub : (x - lam • gHat) - (x - lam • gTrue) = -(lam • (gHat - gTrue)) := by
      rw [smul_sub]
      abel
    rw [hsub, map_neg, map_smul]
  rw [hlin, norm_neg, norm_smul, Real.norm_of_nonneg hlam,
    norm_projConsensus_eq_inv_sqrt_card_mul_norm_sum]
  rfl

end InexactProjGrad

/-! ### 2. Exact Gradient-Step Contraction Factor and Appendix A Equations (19)–(21) -/

section ContractionAndAppendixA

/-- **Theorem 1 Contraction Factor (line 661)**:
$\zeta^{[t]} = \max\{|1 - \lambda_i^{[t]} L|, |1 - \lambda_i^{[t]} \mu|\}$. -/
def contractionFactor (L μ lam : ℝ) : ℝ :=
  max |1 - lam * L| |1 - lam * μ|

/-- Definitional unfolding of `contractionFactor`. -/
lemma contractionFactor_def (L μ lam : ℝ) :
    contractionFactor L μ lam = max |1 - lam * L| |1 - lam * μ| := rfl

/-- The contraction factor $\zeta = \max\{|1 - \lambda L|, |1 - \lambda \mu|\}$ is non-negative. -/
theorem contractionFactor_nonneg (L μ lam : ℝ) : 0 ≤ contractionFactor L μ lam :=
  le_max_of_le_left (abs_nonneg _)

/-- For $0 < \mu \le L$ and $0 < \lambda < 2 / L$, the contraction factor
$\zeta = \max\{|1 - \lambda L|, |1 - \lambda \mu|\}$ satisfies $\zeta < 1$. -/
theorem contractionFactor_lt_one {L μ lam : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 2 / L) :
    contractionFactor L μ lam < 1 := by
  have hL_pos : 0 < L := hμ.trans_le hμL
  have hlamL : lam * L < 2 := (lt_div_iff₀ hL_pos).mp hlam_lt
  have hlamL_pos : 0 < lam * L := mul_pos hlam_pos hL_pos
  have hlamμ_pos : 0 < lam * μ := mul_pos hlam_pos hμ
  have hlamμ_le : lam * μ ≤ lam * L := mul_le_mul_of_nonneg_left hμL hlam_pos.le
  rw [contractionFactor, max_lt_iff, abs_lt, abs_lt]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- When $0 < \mu < L$ and $0 < \lambda < 2 / L$, $\zeta^{[t]} \in (0, 1)$ strictly. -/
theorem contractionFactor_mem_Ioo {L μ lam : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 2 / L) :
    contractionFactor L μ lam ∈ Set.Ioo 0 1 := by
  refine ⟨?_, contractionFactor_lt_one hμ hμL.le hlam_pos hlam_lt⟩
  by_cases h1 : 1 - lam * L = 0
  · have hne : 1 - lam * μ ≠ 0 := by nlinarith
    exact lt_max_of_lt_right (abs_pos.mpr hne)
  · exact lt_max_of_lt_left (abs_pos.mpr h1)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Exact Gradient-Step Contraction (Taylor, Hendrickx, Glineur 2018, cited in Appendix A
line 813)**:
For any $\mu$-strongly convex and $L$-smooth potential $F : H \to \mathbb{R}$ with gradient $G$
($0 < \mu$, $0 < L$) and any stepsize $\lambda \ge 0$,
$\|(x - \lambda G(x)) - (y - \lambda G(y))\| \le
\max\{|1 - \lambda L|, |1 - \lambda \mu|\}\, \|x - y\|$. -/
theorem norm_gradStep_sub_le_contractionFactor {L μ lam : ℝ} {F : H → ℝ} {G : H → H}
    (hμ : 0 < μ) (hL : 0 < L) (hsc : StrongConvexOn Set.univ μ F)
    (hsmooth : HasLipschitzGrad L F G) (hlam : 0 ≤ lam) (x y : H) :
    ‖(x - lam • G x) - (y - lam • G y)‖ ≤ contractionFactor L μ lam * ‖x - y‖ := by
  have hsum_pos : 0 < μ + L := add_pos hμ hL
  have hnest := nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad hμ hL hsc hsmooth x y
  have hnest_mul : μ * L * ‖x - y‖ ^ 2 + ‖G x - G y‖ ^ 2 ≤
      (μ + L) * ⟪G x - G y, x - y⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hnest hsum_pos.le
    have hlhs : (μ + L) * (μ * L / (μ + L) * ‖x - y‖ ^ 2 + 1 / (μ + L) * ‖G x - G y‖ ^ 2) =
        μ * L * ‖x - y‖ ^ 2 + ‖G x - G y‖ ^ 2 := by
      have hne : μ + L ≠ 0 := hsum_pos.ne'
      field_simp
    rwa [hlhs] at hmul
  have hstep_eq : (x - lam • G x) - (y - lam • G y) = (x - y) - lam • (G x - G y) := by
    rw [smul_sub]
    abel
  have hexp : ‖(x - lam • G x) - (y - lam • G y)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * lam * ⟪G x - G y, x - y⟫_ℝ + lam ^ 2 * ‖G x - G y‖ ^ 2 := by
    rw [hstep_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hlam, real_inner_smul_right,
      real_inner_comm, mul_pow]
    ring
  have h2 : lam ^ 2 * (μ * L * ‖x - y‖ ^ 2 + ‖G x - G y‖ ^ 2) ≤
      lam ^ 2 * ((μ + L) * ⟪G x - G y, x - y⟫_ℝ) :=
    mul_le_mul_of_nonneg_left hnest_mul (sq_nonneg lam)
  have hsq : ‖(x - lam • G x) - (y - lam • G y)‖ ^ 2 ≤
      (contractionFactor L μ lam * ‖x - y‖) ^ 2 := by
    rw [hexp, mul_pow]
    by_cases hcase : 0 ≤ 2 - lam * (μ + L)
    · have hmono := mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hsc hsmooth.hasFDerivAt x y
      have h1 : lam * (2 - lam * (μ + L)) * (μ * ‖x - y‖ ^ 2) ≤
          lam * (2 - lam * (μ + L)) * ⟪G x - G y, x - y⟫_ℝ :=
        mul_le_mul_of_nonneg_left hmono (mul_nonneg hlam hcase)
      have hle_μ : (1 - lam * μ) ^ 2 ≤ (contractionFactor L μ lam) ^ 2 := by
        rw [← sq_abs (1 - lam * μ)]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
      have hbound1 : ‖x - y‖ ^ 2 - 2 * lam * ⟪G x - G y, x - y⟫_ℝ + lam ^ 2 * ‖G x - G y‖ ^ 2 ≤
          (1 - lam * μ) ^ 2 * ‖x - y‖ ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg (sq_nonneg lam) hμ.le) (sq_nonneg ‖x - y‖)]
      exact hbound1.trans (mul_le_mul_of_nonneg_right hle_μ (sq_nonneg _))
    · have hlt : 2 - lam * (μ + L) < 0 := lt_of_not_ge hcase
      have hcs : ⟪G x - G y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2 := by
        calc ⟪G x - G y, x - y⟫_ℝ ≤ ‖G x - G y‖ * ‖x - y‖ := real_inner_le_norm _ _
          _ ≤ (L * ‖x - y‖) * ‖x - y‖ :=
              mul_le_mul_of_nonneg_right (hsmooth.lipschitz x y) (norm_nonneg _)
          _ = L * ‖x - y‖ ^ 2 := by ring
      have h1 : lam * (lam * (μ + L) - 2) * ⟪G x - G y, x - y⟫_ℝ ≤
          lam * (lam * (μ + L) - 2) * (L * ‖x - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (mul_nonneg hlam (by linarith))
      have hle_L : (1 - lam * L) ^ 2 ≤ (contractionFactor L μ lam) ^ 2 := by
        rw [← sq_abs (1 - lam * L)]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
      have hbound2 : ‖x - y‖ ^ 2 - 2 * lam * ⟪G x - G y, x - y⟫_ℝ + lam ^ 2 * ‖G x - G y‖ ^ 2 ≤
          (1 - lam * L) ^ 2 * ‖x - y‖ ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg (sq_nonneg lam) hL.le) (sq_nonneg ‖x - y‖)]
      exact hbound2.trans (mul_le_mul_of_nonneg_right hle_L (sq_nonneg _))
  exact le_of_sq_le_sq hsq (mul_nonneg (contractionFactor_nonneg L μ lam) (norm_nonneg _))

variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Appendix A Equation (19) Core Contraction Step (lines 810–815)**:
Under global $\mu$-strong convexity and $L$-smoothness of $F$, if $\mathbf{x}^* \in C$ minimizes
$F$ on $C$ (so $\mathbf{x}^* = \mathrm{proj}_C(\mathbf{x}^* - \lambda \nabla F(\mathbf{x}^*))$),
then for any $\lambda \ge 0$,
$\|\mathrm{proj}_C(\mathbf{x} - \lambda \nabla F(\mathbf{x})) - \mathbf{x}^*\| \le
\zeta \|\mathbf{x} - \mathbf{x}^*\|$. -/
theorem norm_projConsensus_gradStep_sub_opt_le [Nonempty V]
    {L μ lam : ℝ} {F : (PiLp 2 fun _ : V ↦ E) → ℝ}
    {G : (PiLp 2 fun _ : V ↦ E) → (PiLp 2 fun _ : V ↦ E)}
    (hμ : 0 < μ) (hL : 0 < L) (hsc : StrongConvexOn Set.univ μ F)
    (hsmooth : HasLipschitzGrad L F G) (hlam : 0 ≤ lam)
    {xStar : PiLp 2 fun _ : V ↦ E} (hxStar : xStar ∈ consensusSubspace V E)
    (hmin : IsMinOn F (consensusSubspace V E) xStar)
    (x : PiLp 2 fun _ : V ↦ E) :
    ‖projConsensus (x - lam • G x) - xStar‖ ≤ contractionFactor L μ lam * ‖x - xStar‖ := by
  have hfp := projConsensus_gradStep_eq_self_of_isMinOn_consensusSubspace hsmooth hxStar hmin lam
  calc ‖projConsensus (x - lam • G x) - xStar‖
      = ‖projConsensus (x - lam • G x) - projConsensus (xStar - lam • G xStar)‖ := by rw [hfp]
    _ ≤ ‖(x - lam • G x) - (xStar - lam • G xStar)‖ := norm_projConsensus_sub_le _ _
    _ ≤ contractionFactor L μ lam * ‖x - xStar‖ :=
        norm_gradStep_sub_le_contractionFactor hμ hL hsc hsmooth hlam x xStar

/-- **Appendix A Equations (18)–(19) Combined Pointwise Bound (lines 805–815)**:
$\|\mathbf{x}^{[k+1]} - \mathbf{x}^*\| \le
\zeta^{[k]} \|\mathbf{x}^{[k]} - \mathbf{x}^*\| + \|\mathbf{e}_g^{[k]}\|$. -/
theorem norm_dlasStateStep_sub_opt_le_contractionFactor [Nonempty V]
    {L μ lam : ℝ} {F : (PiLp 2 fun _ : V ↦ E) → ℝ}
    {G : (PiLp 2 fun _ : V ↦ E) → (PiLp 2 fun _ : V ↦ E)}
    (hμ : 0 < μ) (hL : 0 < L) (hsc : StrongConvexOn Set.univ μ F)
    (hsmooth : HasLipschitzGrad L F G) (hlam : 0 ≤ lam)
    {xStar : PiLp 2 fun _ : V ↦ E} (hxStar : xStar ∈ consensusSubspace V E)
    (hmin : IsMinOn F (consensusSubspace V E) xStar)
    (x gHat : PiLp 2 fun _ : V ↦ E) :
    ‖dlasStateStep x lam gHat - xStar‖ ≤
      contractionFactor L μ lam * ‖x - xStar‖ + ‖stochGradError x lam gHat (G x)‖ :=
  (norm_dlasStateStep_sub_opt_le x xStar lam gHat (G x)).trans
    (add_le_add (norm_projConsensus_gradStep_sub_opt_le hμ hL hsc hsmooth hlam hxStar hmin x)
      le_rfl)

variable {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}

/-- **Appendix A Equation (20) for Deterministic Stepsize (line 822)**:
When the stepsize $\lambda \ge 0$ is deterministic,
$\mathbb{E}[\|\mathbf{x}^{[k+1]} - \mathbf{x}^*\|] \le
\zeta \mathbb{E}[\|\mathbf{x}^{[k]} - \mathbf{x}^*\|] +
\mathbb{E}[\|\mathbf{e}_g^{[k]}\|]$. -/
theorem expected_norm_dlasStateStep_sub_opt_le_add_error [Nonempty V]
    {L μ lam : ℝ} {F : (PiLp 2 fun _ : V ↦ E) → ℝ}
    {G : (PiLp 2 fun _ : V ↦ E) → (PiLp 2 fun _ : V ↦ E)}
    (hμ : 0 < μ) (hL : 0 < L) (hsc : StrongConvexOn Set.univ μ F)
    (hsmooth : HasLipschitzGrad L F G) (hlam : 0 ≤ lam)
    {xStar : PiLp 2 fun _ : V ↦ E} (hxStar : xStar ∈ consensusSubspace V E)
    (hmin : IsMinOn F (consensusSubspace V E) xStar)
    {x gHat : Ω → PiLp 2 fun _ : V ↦ E}
    (hint_next : Integrable (fun ω ↦ ‖dlasStateStep (x ω) lam (gHat ω) - xStar‖) ℙ)
    (hint_curr : Integrable (fun ω ↦ ‖x ω - xStar‖) ℙ)
    (hint_err : Integrable (fun ω ↦ ‖stochGradError (x ω) lam (gHat ω) (G (x ω))‖) ℙ) :
    (∫ ω, ‖dlasStateStep (x ω) lam (gHat ω) - xStar‖ ∂ℙ) ≤
      contractionFactor L μ lam * (∫ ω, ‖x ω - xStar‖ ∂ℙ) +
        (∫ ω, ‖stochGradError (x ω) lam (gHat ω) (G (x ω))‖ ∂ℙ) := by
  have hpt : ∀ ω, ‖dlasStateStep (x ω) lam (gHat ω) - xStar‖ ≤
      contractionFactor L μ lam * ‖x ω - xStar‖ +
        ‖stochGradError (x ω) lam (gHat ω) (G (x ω))‖ := fun ω ↦
    norm_dlasStateStep_sub_opt_le_contractionFactor hμ hL hsc hsmooth hlam hxStar hmin
      (x ω) (gHat ω)
  have hint_rhs : Integrable (fun ω ↦ contractionFactor L μ lam * ‖x ω - xStar‖ +
      ‖stochGradError (x ω) lam (gHat ω) (G (x ω))‖) ℙ :=
    (hint_curr.const_mul (contractionFactor L μ lam)).add hint_err
  calc (∫ ω, ‖dlasStateStep (x ω) lam (gHat ω) - xStar‖ ∂ℙ)
      ≤ ∫ ω, (contractionFactor L μ lam * ‖x ω - xStar‖ +
          ‖stochGradError (x ω) lam (gHat ω) (G (x ω))‖) ∂ℙ :=
        integral_mono hint_next hint_rhs hpt
    _ = contractionFactor L μ lam * (∫ ω, ‖x ω - xStar‖ ∂ℙ) +
          (∫ ω, ‖stochGradError (x ω) lam (gHat ω) (G (x ω))‖ ∂ℙ) := by
        rw [integral_add (hint_curr.const_mul _) hint_err, integral_const_mul]

/-- **Appendix A Equation (21) Under a Global Stacked Noise Bound**:
If the *global* stacked stochastic gradient satisfies
$\mathbb{E}[\|\hat{\nabla} F(\mathbf{x}) - \nabla F(\mathbf{x})\|] \le \sigma$ and $\lambda \ge 0$
is deterministic, then $\mathbb{E}[\|\mathbf{e}_g\|] \le \lambda \sigma$. (By contrast, under the
per-node Assumption 3 bound $\forall i, \mathbb{E}[\|\hat{\nabla} f_i - \nabla f_i\|] \le \sigma$,
the sharp bound incurs a $\sqrt{|V|}$ factor; see
`expected_norm_stochGradError_le_sqrt_card_of_local_bound` and
`theorem_convergence_Alg1_refuted_noise_bound_at_zero`.) -/
theorem expected_norm_stochGradError_le_of_global_bound
    {lam σ : ℝ} (hlam : 0 ≤ lam)
    {x gHat gTrue : Ω → PiLp 2 fun _ : V ↦ E}
    (hint_err : Integrable (fun ω ↦ ‖stochGradError (x ω) lam (gHat ω) (gTrue ω)‖) ℙ)
    (hint_grad : Integrable (fun ω ↦ ‖gHat ω - gTrue ω‖) ℙ)
    (hσ : (∫ ω, ‖gHat ω - gTrue ω‖ ∂ℙ) ≤ σ) :
    (∫ ω, ‖stochGradError (x ω) lam (gHat ω) (gTrue ω)‖ ∂ℙ) ≤
      lam * (∫ ω, ‖gHat ω - gTrue ω‖ ∂ℙ) ∧
    lam * (∫ ω, ‖gHat ω - gTrue ω‖ ∂ℙ) ≤ lam * σ := by
  have h1 : (∫ ω, ‖stochGradError (x ω) lam (gHat ω) (gTrue ω)‖ ∂ℙ) ≤
      lam * (∫ ω, ‖gHat ω - gTrue ω‖ ∂ℙ) := by
    calc (∫ ω, ‖stochGradError (x ω) lam (gHat ω) (gTrue ω)‖ ∂ℙ)
        ≤ ∫ ω, lam * ‖gHat ω - gTrue ω‖ ∂ℙ :=
          integral_mono hint_err (hint_grad.const_mul lam) fun ω ↦
            norm_stochGradError_le (x ω) hlam (gHat ω) (gTrue ω)
      _ = lam * (∫ ω, ‖gHat ω - gTrue ω‖ ∂ℙ) := integral_const_mul lam _
  exact ⟨h1, mul_le_mul_of_nonneg_left hσ hlam⟩

/-- **Sharp Per-Node Noise Projection Bound under Assumption 3**:
Under Assumption 3 ($\forall v_i \in V$,
$\mathbb{E}[\|\hat{\nabla} f_i(x_i) - \nabla f_i(x_i)\|] \le \sigma$) and a deterministic stepsize
$\lambda \ge 0$, the expected norm of the projected stochastic gradient error satisfies
$\mathbb{E}[\|\mathbf{e}_g\|] \le \sqrt{|V|}\, \lambda \sigma$. -/
theorem expected_norm_stochGradError_le_sqrt_card_of_local_bound [Nonempty V]
    {lam σ : ℝ} (hlam : 0 ≤ lam)
    {x gHat gTrue : Ω → PiLp 2 fun _ : V ↦ E}
    (hint_err : Integrable (fun ω ↦ ‖stochGradError (x ω) lam (gHat ω) (gTrue ω)‖) ℙ)
    (hint_loc : ∀ j : V, Integrable (fun ω ↦ ‖gHat ω j - gTrue ω j‖) ℙ)
    (hσ : ∀ j : V, (∫ ω, ‖gHat ω j - gTrue ω j‖ ∂ℙ) ≤ σ) :
    (∫ ω, ‖stochGradError (x ω) lam (gHat ω) (gTrue ω)‖ ∂ℙ) ≤
      Real.sqrt (Fintype.card V : ℝ) * (lam * σ) := by
  set c : ℝ := lam * (Real.sqrt (Fintype.card V : ℝ))⁻¹
  have hc_nonneg : 0 ≤ c := by positivity
  have hsum_int : ∀ s : Finset V,
      Integrable (fun ω ↦ ∑ j ∈ s, ‖gHat ω j - gTrue ω j‖) ℙ ∧
      (∫ ω, ∑ j ∈ s, ‖gHat ω j - gTrue ω j‖ ∂ℙ) =
        ∑ j ∈ s, ∫ ω, ‖gHat ω j - gTrue ω j‖ ∂ℙ := by
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro a s ha ⟨hi, heq⟩
      have hfn : (fun ω ↦ ∑ j ∈ insert a s, ‖gHat ω j - gTrue ω j‖) =
          fun ω ↦ ‖gHat ω a - gTrue ω a‖ + ∑ j ∈ s, ‖gHat ω j - gTrue ω j‖ := by
        ext ω
        exact sum_insert ha
      rw [hfn, sum_insert ha]
      exact ⟨(hint_loc a).add hi, by rw [integral_add (hint_loc a) hi, heq]⟩
  have hint_sum : Integrable (fun ω ↦ ∑ j : V, ‖gHat ω j - gTrue ω j‖) ℙ := (hsum_int univ).1
  have hpt : ∀ ω, ‖stochGradError (x ω) lam (gHat ω) (gTrue ω)‖ ≤
      c * ∑ j : V, ‖gHat ω j - gTrue ω j‖ := fun ω ↦ by
    rw [norm_stochGradError_eq (x ω) hlam (gHat ω) (gTrue ω), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_sum_le univ fun j ↦ gHat ω j - gTrue ω j) hc_nonneg
  have hsum_bound : ∑ j : V, (∫ ω, ‖gHat ω j - gTrue ω j‖ ∂ℙ) ≤ (Fintype.card V : ℝ) * σ := by
    calc ∑ j : V, (∫ ω, ‖gHat ω j - gTrue ω j‖ ∂ℙ)
        ≤ ∑ _ : V, σ := sum_le_sum fun j _ ↦ hσ j
      _ = (Fintype.card V : ℝ) * σ := by simp
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcoeff : c * ((Fintype.card V : ℝ) * σ) = Real.sqrt (Fintype.card V : ℝ) * (lam * σ) := by
    dsimp only [c]
    have hsqrt_ne : Real.sqrt (Fintype.card V : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hcard_pos).ne'
    have hsq : Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) =
        (Fintype.card V : ℝ) := Real.mul_self_sqrt hcard_pos.le
    calc lam * (Real.sqrt (Fintype.card V : ℝ))⁻¹ * ((Fintype.card V : ℝ) * σ)
        = lam * (Real.sqrt (Fintype.card V : ℝ))⁻¹ *
            (Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) * σ) := by
              rw [hsq]
      _ = ((Real.sqrt (Fintype.card V : ℝ))⁻¹ * Real.sqrt (Fintype.card V : ℝ)) *
            (Real.sqrt (Fintype.card V : ℝ) * (lam * σ)) := by ring
      _ = Real.sqrt (Fintype.card V : ℝ) * (lam * σ) := by rw [inv_mul_cancel₀ hsqrt_ne, one_mul]
  calc (∫ ω, ‖stochGradError (x ω) lam (gHat ω) (gTrue ω)‖ ∂ℙ)
      ≤ ∫ ω, c * ∑ j : V, ‖gHat ω j - gTrue ω j‖ ∂ℙ :=
        integral_mono hint_err (hint_sum.const_mul c) hpt
    _ = c * ∫ ω, ∑ j : V, ‖gHat ω j - gTrue ω j‖ ∂ℙ := integral_const_mul c _
    _ = c * ∑ j : V, ∫ ω, ‖gHat ω j - gTrue ω j‖ ∂ℙ := by rw [(hsum_int univ).2]
    _ ≤ c * ((Fintype.card V : ℝ) * σ) := mul_le_mul_of_nonneg_left hsum_bound hc_nonneg
    _ = Real.sqrt (Fintype.card V : ℝ) * (lam * σ) := hcoeff

end ContractionAndAppendixA

/-! ### 3. Telescoping Linear Recursion and Remark 2 Index Counterexample -/

section RecursionAndRemark2Counterexample

/-- **Telescoping Linear Recursion Lemma (Appendix A line 832)**:
If a sequence $e : \mathbb{N} \to \mathbb{R}$ satisfies
$e(t + 1) \le \zeta(t) e(t) + \lambda(t) \sigma$ with $\zeta(t) \ge 0$ for all $t \in \mathbb{N}$,
then for every $k \in \mathbb{N}$,
$e(k + 1) \le \bigl(\prod_{t=0}^k \zeta(t)\bigr) e(0) +
\sigma \sum_{h=0}^k \lambda(h) \prod_{j=h+1}^k \zeta(j)$. -/
theorem oneStep_error_recursion_bound {e ζ lam : ℕ → ℝ} {σ : ℝ}
    (hζ : ∀ t, 0 ≤ ζ t) (hrec : ∀ t, e (t + 1) ≤ ζ t * e t + lam t * σ) (k : ℕ) :
    e (k + 1) ≤ (∏ t ∈ range (k + 1), ζ t) * e 0 +
      σ * ∑ h ∈ range (k + 1), lam h * ∏ j ∈ Icc (h + 1) k, ζ j := by
  induction k with
  | zero =>
    have hIcc : (Icc 1 0 : Finset ℕ) = ∅ := Icc_eq_empty (by omega)
    rw [range_one, prod_singleton, sum_singleton, Nat.zero_add, hIcc, prod_empty, mul_one,
      mul_comm σ (lam 0)]
    exact hrec 0
  | succ k ih =>
    have hstep := hrec (k + 1)
    have hmul := mul_le_mul_of_nonneg_left ih (hζ (k + 1))
    have hprod0 : ζ (k + 1) * ((∏ t ∈ range (k + 1), ζ t) * e 0) =
        (∏ t ∈ range (k + 2), ζ t) * e 0 := by
      rw [prod_range_succ _ (k + 1)]
      ring
    have hsum_step :
        ζ (k + 1) * (σ * ∑ h ∈ range (k + 1), lam h * ∏ j ∈ Icc (h + 1) k, ζ j) +
          lam (k + 1) * σ =
        σ * ∑ h ∈ range (k + 2), lam h * ∏ j ∈ Icc (h + 1) (k + 1), ζ j := by
      rw [sum_range_succ _ (k + 1)]
      have hlast : (Icc (k + 1 + 1) (k + 1) : Finset ℕ) = ∅ := Icc_eq_empty (by omega)
      rw [hlast, prod_empty, mul_one, ← mul_assoc, mul_comm (ζ (k + 1)) σ, mul_assoc,
        mul_sum, mul_add]
      congr 1
      · congr 1
        refine sum_congr rfl fun h hh ↦ ?_
        rw [mem_range] at hh
        have hIcc_succ : insert (k + 1) (Icc (h + 1) k) = Icc (h + 1) (k + 1) := by
          ext j
          simp only [mem_insert, mem_Icc]
          omega
        have hnotmem : k + 1 ∉ Icc (h + 1) k := by
          simp only [mem_Icc]
          omega
        rw [← hIcc_succ, prod_insert hnotmem]
        ring
      · ring
    linarith

/-- **Counterexample for $1$-based maxima $\max_{1 \le t \le k}$ in Remark 2 (line 671)**:
At $k = 1$ with $L = \mu = 1$, $E_0 = 0$, $\sigma = 1$, $\lambda^{[0]} = 3 / 4$, and
$\lambda^{[1]} = 1 / 2$ (so $\zeta^{[0]} = 1 / 4 \in (0, 1)$ and $\zeta^{[1]} = 1 / 2 \in (0, 1)$),
if $\nu_{\ge 1}^{[1]} = \max_{1 \le t \le 1} \zeta^{[t]} = 1 / 2$ and
$\overline{\lambda}_{\ge 1}^{[1]} = \max_{1 \le t \le 1} \lambda^{[t]} = 1 / 2$ omit $t = 0$, then
the Equation (13) right-hand side equals $\lambda^{[0]} \zeta^{[1]} + \lambda^{[1]} = 7 / 8$,
which strictly exceeds the $1$-based Equation (14) bound
$(\nu_{\ge 1}^{[1]})^1 E_0 + \overline{\lambda}_{\ge 1}^{[1]} \sigma
\frac{1 - (\nu_{\ge 1}^{[1]})^2}{1 - \nu_{\ge 1}^{[1]}} = 3 / 4$. -/
theorem remark2_one_based_max_counterexample :
    let L : ℝ := 1
    let μ : ℝ := 1
    let σ : ℝ := 1
    let E0 : ℝ := 0
    let lam : ℕ → ℝ := fun t ↦ if t = 0 then (3 : ℝ) / 4 else (1 : ℝ) / 2
    let ν_oneBased : ℝ := contractionFactor L μ (lam 1)
    let lamBar_oneBased : ℝ := lam 1
    contractionFactor L μ (lam 0) ∈ Set.Ioo 0 1 ∧
      contractionFactor L μ (lam 1) ∈ Set.Ioo 0 1 ∧
      ν_oneBased ^ 1 * E0 + (lamBar_oneBased * σ) * ((1 - ν_oneBased ^ 2) / (1 - ν_oneBased)) <
        (∏ t ∈ range 2, contractionFactor L μ (lam t)) * E0 +
          σ * ∑ h ∈ range 2, lam h * ∏ j ∈ Icc (h + 1) 1, contractionFactor L μ (lam j) := by
  dsimp
  have hI0 : (Icc 1 1 : Finset ℕ) = {1} := by decide
  have hI1 : (Icc 2 1 : Finset ℕ) = ∅ := by decide
  rw [sum_range_succ, range_one, sum_singleton, hI0, hI1, prod_singleton, prod_empty]
  simp only [contractionFactor, Set.mem_Ioo]
  norm_num

end RecursionAndRemark2Counterexample

/-! ### 4. Concrete 3-Node Unbalanced Strongly Connected Digraph -/

section UnbalancedThreeNodeDigraph

/-- Concrete 3-node unbalanced loopless digraph $\mathcal{G}_d = (\mathrm{Fin}\ 3, \mathcal{E})$
consisting of the directed 3-cycle $0 \to 1 \to 2 \to 0$ together with the chord $0 \to 2$
(so node $0$ has out-degree $2$ and in-degree $1$, node $2$ has in-degree $2$ and out-degree $1$,
and the network is unbalanced). -/
def unbalancedThreeNodeDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)

instance instDecidableRelUnbalancedThreeNodeDigraphAdj :
    DecidableRel unbalancedThreeNodeDigraph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)))

/-- `unbalancedThreeNodeDigraph` is loopless. -/
theorem isLoopless_unbalancedThreeNodeDigraph :
    unbalancedThreeNodeDigraph.IsLoopless := by
  intro u
  fin_cases u <;> decide

/-- `unbalancedThreeNodeDigraph` is strongly connected (satisfying Operational Assumption 1). -/
theorem isStronglyConnected_unbalancedThreeNodeDigraph :
    unbalancedThreeNodeDigraph.IsStronglyConnected := by
  have h01 : unbalancedThreeNodeDigraph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h02 : unbalancedThreeNodeDigraph.Adj 0 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h12 : unbalancedThreeNodeDigraph.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h20 : unbalancedThreeNodeDigraph.Adj 2 0 := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  intro u v
  fin_cases u <;> fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h01
  · exact Relation.ReflTransGen.single h02
  · exact (Relation.ReflTransGen.single h12).tail h20
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h12
  · exact Relation.ReflTransGen.single h20
  · exact (Relation.ReflTransGen.single h20).tail h01
  · exact Relation.ReflTransGen.refl

/-- `unbalancedThreeNodeDigraph` is genuinely unbalanced: node $0$ has out-degree $2$ and
in-degree $1$. -/
theorem unbalancedThreeNodeDigraph_unbalanced :
    unbalancedThreeNodeDigraph.outDegree 0 = 2 ∧
      unbalancedThreeNodeDigraph.inDegree 0 = 1 := by
  rw [Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  decide

end UnbalancedThreeNodeDigraph

end Papers.arxiv_2508_05887
