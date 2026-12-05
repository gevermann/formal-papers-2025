module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Scott, Tianshi Xu, Ziyuan Tang,
   Alexandra Pichette-Emmons, Qiang Ye, Yousef Saad, Yuanzhe Xi, "Design Criteria for SGD
   Preconditioners: Local Conditioning, Noise Floors, and Basin Stability", arXiv:2511.19716,
   https://arxiv.org/abs/2511.19716. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19716.GlobalCurvature
public import Papers.arxiv_2511_19716.PSGDProcess

import PaperLib.Analysis.Matrix.MetricEquivalence
import PaperLib.Optimization.Convex.WeightedInverse
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Calculus.Gradient

/-!
# Global One-Step Descent Lemmas and Iterate Integrability for Preconditioned SGD

This module formalizes the iterate integrability infrastructure, one-step conditional and
total-expectation descent lemmas, and step-level counterexamples for preconditioned stochastic
gradient descent (PSGD) on `EuclideanSpace ℝ ι`:

1. **Iterate `L²` and optimality-gap integrability**: inductive `MemLp ... 2 P` regularity of
   `psgdIterates`, integrability of the optimality gap `F(w_k) - F_*`, and integrability of
   `F(w_k)` under `M.PosDef`, `IsMStronglyConvex`, `HasMLipschitzGrad`, mutually independent
   sampling, and `HasMMomentBounds`.
2. **Global one-step descent lemmas (`\label{lemma:1}`, `\label{lemma:2}`, `\label{lemma:3}`)**:
   conditional quadratic descent in the `M⁻¹`-weighted inner product (`psgd_step_cond_descent`),
   the two-stage conditional moment descent inequalities (`psgd_step_moment_descent`), and the
   unconditional expected optimality-gap contraction (`psgd_expected_gap_step_le`).
3. **Genuine-carrier counterexamples**: concrete `EuclideanSpace ℝ (Fin 1)` witnesses refuting
   the literal unedited hypotheses/formulas of `\label{lemma:1}` and `\label{lemma:2}`.

All declarations are proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.19716».memLp_psgdIterates`,
  `Papers.«arxiv-2511.19716».integrable_sub_minVal_psgdIterates`,
  `Papers.«arxiv-2511.19716».integrable_psgdIterates`.
- `Papers.«arxiv-2511.19716».psgd_step_cond_descent`,
  `Papers.«arxiv-2511.19716».psgd_step_moment_descent`,
  `Papers.«arxiv-2511.19716».psgd_expected_gap_step_le`.
- `Papers.«arxiv-2511.19716».not_psgd_step_unweighted_inner_counterexample`,
  `Papers.«arxiv-2511.19716».not_psgd_step_without_lipschitz_counterexample`,
  `Papers.«arxiv-2511.19716».not_psgd_step_moment_descent_without_alignment_counterexample`.

## Source correspondence

Read against `main.tex` (`arXiv:2511.19716`):
- `\label{alg:PSGD}`, `\label{assumption:44}`, `\label{assumption:55}`, `\label{assumption:66}`,
  `\label{eq:9}` (iterate `L²` and objective integrability): `memLp_psgdIterates`,
  `integrable_sub_minVal_psgdIterates`, `integrable_psgdIterates`.
- `\label{lemma:1}` (lines 1280–1301): `psgd_step_cond_descent`,
  `not_psgd_step_unweighted_inner_counterexample`,
  `not_psgd_step_without_lipschitz_counterexample`.
- `\label{lemma:2}` (lines 1304–1320): `psgd_step_moment_descent`,
  `not_psgd_step_moment_descent_without_alignment_counterexample`.
- `\label{lemma:3}`, `\label{lemma:3result}` (lines 1323–1340): `psgd_expected_gap_step_le`.

## Formalization notes

- `\label{lemma:1}` (lines 1280–1301): the display inequality (line 1283) omits `\bfM^{-1}` in
  the first-order inner product `-\alpha_k \nabla F(\bfw_k)^\top \mathbb{E}_{\bfxi_k}[g]`
  (whereas line 1299 in its proof includes `\bfM^{-1}`), and the lemma header cites
  `\label{assumption:44}` (`M`-strong convexity) rather than `\label{assumption:55}`
  (`M`-Lipschitz gradient smoothness) used in line 1289 of the proof. Counterexamples
  `not_psgd_step_unweighted_inner_counterexample` and
  `not_psgd_step_without_lipschitz_counterexample` refute both literal variants on
  `EuclideanSpace ℝ (Fin 1)`, and `psgd_step_cond_descent` proves the sharp `M⁻¹`-weighted
  bound under `HasMLipschitzGrad`.
- `\label{lemma:2}` (lines 1304–1320): the lemma header lists only `\label{assumption:44}` and
  `\label{assumption:55}`, omitting `\label{assumption:66}` (`HasMMomentBounds`) used in lines
  1313–1317 of the proof. Counterexample
  `not_psgd_step_moment_descent_without_alignment_counterexample` refutes both inequalities
  (lines 1307–1308) on `EuclideanSpace ℝ (Fin 1)` under `IsMStronglyConvex` and
  `HasMLipschitzGrad` alone, and `psgd_step_moment_descent` proves both bounds under
  `HasMLipschitzGrad` and `HasMMomentBounds`.
-/

public section

namespace Papers.arxiv_2511_19716

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace MatrixOrder RealInnerProductSpace Topology

/-! ### Section 1: Iterate `L²` Regularity and Optimality-Gap Integrability -/

section L2AndIntegrability

variable {ι Ω Ξ : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Ξ]

private lemma weightedNorm_le_opNorm_mul_norm (W : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm W x ≤ Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ * ‖x‖ := by
  rw [Matrix.weightedNorm_def]
  have hinner : ⟪x, W.toEuclideanLin x⟫_ℝ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ * ‖x‖ ^ 2 := by
    calc ⟪x, W.toEuclideanLin x⟫_ℝ
        ≤ ‖x‖ * ‖W.toEuclideanLin x‖ := real_inner_le_norm x (W.toEuclideanLin x)
      _ = ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W x‖ := by rw [Matrix.toEuclideanCLM_apply]
      _ ≤ ‖x‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ * ‖x‖) := by
          gcongr; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) W).le_opNorm x
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ * ‖x‖ ^ 2 := by ring
  refine (Real.sqrt_le_sqrt hinner).trans_eq ?_
  rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private lemma norm_le_sqrt_opNorm_mul_weightedNorm {W : Matrix ι ι ℝ} (hW : W.PosDef)
    (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W⁻¹‖ * Matrix.weightedNorm W x := by
  have hcs_xx := Matrix.inner_le_weightedNorm_inv_mul_weightedNorm hW x x
  rw [real_inner_self_eq_norm_sq] at hcs_xx
  have hupp := weightedNorm_le_opNorm_mul_norm W⁻¹ x
  have hmul : ‖x‖ ^ 2 ≤ Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W⁻¹‖ *
      Matrix.weightedNorm W x * ‖x‖ := by
    calc ‖x‖ ^ 2 ≤ Matrix.weightedNorm W⁻¹ x * Matrix.weightedNorm W x := hcs_xx
      _ ≤ (Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W⁻¹‖ * ‖x‖) *
            Matrix.weightedNorm W x :=
          mul_le_mul_of_nonneg_right hupp (Matrix.weightedNorm_nonneg _ _)
      _ = Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W⁻¹‖ *
            Matrix.weightedNorm W x * ‖x‖ := by ring
  by_cases hx0 : ‖x‖ = 0
  · rw [hx0]
    exact mul_nonneg (Real.sqrt_nonneg _) (Matrix.weightedNorm_nonneg _ _)
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    nlinarith

private lemma continuous_gradient_of_hasMLipschitzGrad {M : Matrix ι ι ℝ} {L : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hL : HasMLipschitzGrad M L F) :
    Continuous (gradient F) := by
  let C : ℝ := Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * L *
    Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖
  have hL_nn : 0 ≤ L := hL.pos.le
  have hC_nn : 0 ≤ C := by positivity
  refine (LipschitzWith.of_dist_le_mul (K := ⟨C, hC_nn⟩) fun w₁ w₂ ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  have h1 : ‖gradient F w₁ - gradient F w₂‖ ≤
      Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ *
        Matrix.weightedNorm M⁻¹ (gradient F w₁ - gradient F w₂) := by
    have h0 := norm_le_sqrt_opNorm_mul_weightedNorm hM.inv (gradient F w₁ - gradient F w₂)
    have hinv : M⁻¹⁻¹ = M :=
      Matrix.nonsing_inv_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)
    rwa [hinv] at h0
  have h2 : Matrix.weightedNorm M⁻¹ (gradient F w₁ - gradient F w₂) ≤
      L * (Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖w₁ - w₂‖) :=
    (hL.weightedNorm_sub_le w₁ w₂).trans
      (mul_le_mul_of_nonneg_left (weightedNorm_le_opNorm_mul_norm M _) hL_nn)
  have hhm : Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ *
      (L * (Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖w₁ - w₂‖)) =
      (C : ℝ) * ‖w₁ - w₂‖ := by simp only [C]; ring
  have h01 : Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ *
      Matrix.weightedNorm M⁻¹ (gradient F w₁ - gradient F w₂) ≤
      Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ *
        (L * (Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖w₁ - w₂‖)) :=
    mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  exact (h1.trans h01).trans_eq hhm

omit [DecidableEq ι] in
private lemma memLp_comp_of_measurable_add_norm_sq {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX_mem : MemLp X 2 P)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ_meas : Measurable φ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbd : ∀ x : EuclideanSpace ℝ ι, |φ x| ≤ A + B * ‖x‖ ^ 2) :
    Integrable (fun ω ↦ φ (X ω)) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ φ (X ω)) P :=
    (hφ_meas.comp hX_mem.aestronglyMeasurable.measurable_mk).aestronglyMeasurable.congr
      (EventuallyEq.fun_comp hX_mem.aestronglyMeasurable.ae_eq_mk.symm φ)
  have hdom : Integrable (fun ω ↦ A + B * ‖X ω‖ ^ 2) P :=
    (integrable_const A).add
      ((memLp_two_iff_integrable_sq_norm hX_mem.aestronglyMeasurable).mp hX_mem |>.const_mul B)
  refine hdom.mono hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact hbd (X ω)

private lemma memLp_weightedNorm_inv_grad_of_memLp {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} {L : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    (hM : M.PosDef) (hL : HasMLipschitzGrad M L F)
    {X : Ω → EuclideanSpace ℝ ι} (hX_mem : MemLp X 2 P) :
    Integrable (fun ω ↦ Matrix.weightedNorm M⁻¹ (gradient F (X ω)) ^ 2) P := by
  have hcont_grad : Continuous (gradient F) := continuous_gradient_of_hasMLipschitzGrad hM hL
  have hcont_wn : Continuous (fun g : EuclideanSpace ℝ ι ↦ Matrix.weightedNorm M⁻¹ g ^ 2) := by
    have hfn : (fun g : EuclideanSpace ℝ ι ↦ Matrix.weightedNorm M⁻¹ g ^ 2) =
        fun g ↦ ⟪g, Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ g⟫_ℝ := funext fun g ↦ by
      rw [Matrix.weightedNorm_sq_of_posSemidef hM.inv.posSemidef, Matrix.toEuclideanCLM_apply]
    rw [hfn]
    exact continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹).continuous
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦
      Matrix.weightedNorm M⁻¹ (gradient F x) ^ 2) :=
    (hcont_wn.comp hcont_grad).measurable
  let g0 := Matrix.weightedNorm M⁻¹ (gradient F 0)
  let C1 := L * Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖
  have hL_nn : 0 ≤ L := hL.pos.le
  refine memLp_comp_of_measurable_add_norm_sq hX_mem hmeas (A := 2 * g0 ^ 2) (B := 2 * C1 ^ 2)
    (by positivity) (by positivity) (fun x ↦ ?_)
  have htri : Matrix.weightedNorm M⁻¹ (gradient F x) ≤
      Matrix.weightedNorm M⁻¹ (gradient F x - gradient F 0) + g0 := by
    have hsub : gradient F x = (gradient F x - gradient F 0) + gradient F 0 := by abel
    nth_rw 1 [hsub]
    exact Matrix.weightedNorm_add_le_of_posSemidef hM.inv.posSemidef _ _
  have hlip := hL.weightedNorm_sub_le x 0
  rw [sub_zero] at hlip
  have hwn := weightedNorm_le_opNorm_mul_norm M x
  have h1 : Matrix.weightedNorm M⁻¹ (gradient F x) ≤ C1 * ‖x‖ + g0 := by
    calc Matrix.weightedNorm M⁻¹ (gradient F x)
        ≤ Matrix.weightedNorm M⁻¹ (gradient F x - gradient F 0) + g0 := htri
      _ ≤ L * Matrix.weightedNorm M x + g0 := add_le_add hlip le_rfl
      _ ≤ L * (Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖x‖) + g0 :=
          add_le_add (mul_le_mul_of_nonneg_left hwn hL_nn) le_rfl
      _ = C1 * ‖x‖ + g0 := by simp only [C1]; ring
  have h2 : Matrix.weightedNorm M⁻¹ (gradient F x) ^ 2 ≤
      2 * g0 ^ 2 + (2 * C1 ^ 2) * ‖x‖ ^ 2 := by
    have hsq1 := pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _) h1 2
    nlinarith [sq_nonneg (C1 * ‖x‖ - g0)]
  rw [abs_of_nonneg (sq_nonneg _)]; exact h2

private lemma integrable_sub_minVal_of_memLp {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} {c L : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    (hM : M.PosDef) (hc : IsMStronglyConvex M c F) (hL : HasMLipschitzGrad M L F)
    {X : Ω → EuclideanSpace ℝ ι} (hX_mem : MemLp X 2 P) :
    Integrable (fun ω ↦ F (X ω) - hc.minVal hM) P := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦ F x - hc.minVal hM) :=
    (hc.differentiable.continuous.sub continuous_const).measurable
  have hbd : ∀ x, |F x - hc.minVal hM| ≤
      (1 / (2 * c)) * Matrix.weightedNorm M⁻¹ (gradient F x) ^ 2 := fun x ↦ by
    have hnonneg : 0 ≤ F x - hc.minVal hM := sub_nonneg.mpr (hc.minVal_le hM x)
    rw [abs_of_nonneg hnonneg]
    have hpl := hc.two_mul_sub_minVal_le_weightedNorm_inv_grad_sq hM x
    have hc_pos : 0 < c := hc.pos
    have hdiv := div_le_div_of_nonneg_right hpl (by positivity : (0 : ℝ) ≤ 2 * c)
    calc F x - hc.minVal hM
        = (2 * c * (F x - hc.minVal hM)) / (2 * c) := by field_simp
      _ ≤ Matrix.weightedNorm M⁻¹ (gradient F x) ^ 2 / (2 * c) := hdiv
      _ = (1 / (2 * c)) * Matrix.weightedNorm M⁻¹ (gradient F x) ^ 2 := by ring
  have hwn_int := memLp_weightedNorm_inv_grad_of_memLp hM hL hX_mem
  have hmeas_comp : AEStronglyMeasurable (fun ω ↦ F (X ω) - hc.minVal hM) P :=
    (hmeas.comp hX_mem.aestronglyMeasurable.measurable_mk).aestronglyMeasurable.congr
      (EventuallyEq.fun_comp hX_mem.aestronglyMeasurable.ae_eq_mk.symm _)
  refine (hwn_int.const_mul (1 / (2 * c))).mono hmeas_comp
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hc_pos : 0 < c := hc.pos
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
  exact hbd (X ω)

omit [MeasurableSpace Ω] [MeasurableSpace Ξ] in
private lemma map_prod_eq_map_prod_fst_snd {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*}
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → Ξ} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y P) :
    P.map (fun ω ↦ (X ω, Y ω)) = (P.prod P).map (fun p ↦ (X p.1, Y p.2)) := by
  have h1 : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hind_p : IndepFun (fun p : Ω × Ω ↦ X p.1) (fun p : Ω × Ω ↦ Y p.2) (P.prod P) :=
    indepFun_prod hX hY
  have hprod := hind_p.map_prod_eq_prod_map_map (hX.comp measurable_fst).aemeasurable
    (hY.comp measurable_snd).aemeasurable
  have hfst : (P.prod P).map (fun p : Ω × Ω ↦ X p.1) = P.map X := by
    change (P.prod P).map (X ∘ Prod.fst) = P.map X
    rw [← Measure.map_map hX measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : (P.prod P).map (fun p : Ω × Ω ↦ Y p.2) = P.map Y := by
    change (P.prod P).map (Y ∘ Prod.snd) = P.map Y
    rw [← Measure.map_map hY measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  have h2 : (P.prod P).map (fun p ↦ (X p.1, Y p.2)) = (P.map X).prod (P.map Y) := by
    simpa only [Function.comp_def, hfst, hsnd] using hprod
  exact h1.trans h2.symm

private lemma integrable_weightedNorm_inv_sq_of_memLp {P : Measure Ω}
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P) :
    Integrable (fun ω ↦ Matrix.weightedNorm M⁻¹ (X ω) ^ 2) P := by
  have hcomp : MemLp (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M⁻¹) (X ω)) 2 P :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M⁻¹)).comp_memLp' hX
  refine ((memLp_two_iff_integrable_sq_norm hcomp.aestronglyMeasurable).mp hcomp).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Matrix.toEuclideanCLM_apply, ← Matrix.weightedNorm_eq_norm_sqrt hM.inv.posSemidef]

/-- Square-integrability `MemLp ... 2 P` of every PSGD iterate `psgdIterates M α w₁ g ξ k`
(`k ≥ 1`) under `M.PosDef`, `HasMLipschitzGrad M L F`, mutually independent samples `ξ`, and
`HasMMomentBounds`. -/
theorem memLp_psgdIterates {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} {L μ μG K KV : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    {α : ℕ → ℝ} {w₁ : EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → Ξ}
    (hM : M.PosDef) (hL : HasMLipschitzGrad M L F)
    (hξ_meas : ∀ j, Measurable (ξ j)) (hξ_indep : iIndepFun ξ P)
    (hmom : HasMMomentBounds P M F g ξ (psgdIterates M α w₁ g ξ) μ μG K KV)
    {k : ℕ} (hk : 1 ≤ k) :
    MemLp (psgdIterates M α w₁ g ξ k) 2 P := by
  have hg_meas : Measurable (Function.uncurry g) := (hasMMomentBounds_iff.mp hmom).2.2.2.2.1
  induction k, hk using Nat.le_induction with
  | base =>
      rw [show psgdIterates M α w₁ g ξ 1 = fun _ ↦ w₁ from funext (psgdIterates_one M α w₁ g ξ)]
      exact memLp_const w₁
  | succ m hm ih =>
      set w := psgdIterates M α w₁ g ξ
      have hw_meas : Measurable (w m) := measurable_psgdIterates M α w₁ hg_meas hξ_meas m
      have hind : IndepFun (w m) (ξ m) P :=
        indepFun_psgdIterates_sample M α w₁ hg_meas hξ_meas hξ_indep hm
      let P2 : Measure (Ω × Ω) := P.prod P
      have hmap_pair : P.map (fun ω ↦ (w m ω, ξ m ω)) = P2.map (fun p ↦ (w m p.1, ξ m p.2)) :=
        map_prod_eq_map_prod_fst_snd hw_meas (hξ_meas m) hind
      let hnorm_g : EuclideanSpace ℝ ι × Ξ → ℝ := fun z ↦
        Matrix.weightedNorm M⁻¹ (g z.1 z.2) ^ 2
      have hnorm_g_meas : Measurable hnorm_g := by
        have hcont : Continuous (fun v : EuclideanSpace ℝ ι ↦ Matrix.weightedNorm M⁻¹ v ^ 2) := by
          have hfn : (fun v : EuclideanSpace ℝ ι ↦ Matrix.weightedNorm M⁻¹ v ^ 2) =
              fun v ↦ ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ v⟫_ℝ := funext fun v ↦ by
            rw [Matrix.weightedNorm_sq_of_posSemidef hM.inv.posSemidef,
              Matrix.toEuclideanCLM_apply]
          rw [hfn]
          exact continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹).continuous
        exact hcont.measurable.comp hg_meas
      have h_enorm_eq :
          ∫⁻ ω, ‖Matrix.weightedNorm M⁻¹ (g (w m ω) (ξ m ω)) ^ 2‖ₑ ∂P =
            ∫⁻ ω, ∫⁻ ω', ‖Matrix.weightedNorm M⁻¹ (g (w m ω) (ξ m ω')) ^ 2‖ₑ ∂P ∂P := by
        have h_prod_meas : Measurable (fun p : Ω × Ω ↦ ‖hnorm_g (w m p.1, ξ m p.2)‖ₑ) :=
          (hnorm_g_meas.comp ((hw_meas.comp measurable_fst).prodMk
            ((hξ_meas m).comp measurable_snd))).eNorm
        have hmap1 : ∫⁻ ω, ‖hnorm_g (w m ω, ξ m ω)‖ₑ ∂P =
            ∫⁻ z, ‖hnorm_g z‖ₑ ∂(P.map (fun ω ↦ (w m ω, ξ m ω))) :=
          (lintegral_map hnorm_g_meas.eNorm (hw_meas.prodMk (hξ_meas m))).symm
        have hmap2 : ∫⁻ p, ‖hnorm_g (w m p.1, ξ m p.2)‖ₑ ∂P2 =
            ∫⁻ z, ‖hnorm_g z‖ₑ ∂(P2.map (fun p ↦ (w m p.1, ξ m p.2))) :=
          (lintegral_map hnorm_g_meas.eNorm
            ((hw_meas.comp measurable_fst).prodMk ((hξ_meas m).comp measurable_snd))).symm
        calc ∫⁻ ω, ‖hnorm_g (w m ω, ξ m ω)‖ₑ ∂P
            = ∫⁻ z, ‖hnorm_g z‖ₑ ∂(P.map (fun ω ↦ (w m ω, ξ m ω))) := hmap1
          _ = ∫⁻ z, ‖hnorm_g z‖ₑ ∂(P2.map (fun p ↦ (w m p.1, ξ m p.2))) := by rw [hmap_pair]
          _ = ∫⁻ p, ‖hnorm_g (w m p.1, ξ m p.2)‖ₑ ∂P2 := hmap2.symm
          _ = ∫⁻ ω, ∫⁻ ω', ‖hnorm_g (w m ω, ξ m ω')‖ₑ ∂P ∂P :=
                lintegral_prod _ h_prod_meas.aemeasurable
      have h_inner_fin (ω : Ω) :
          Integrable (fun ω' ↦ Matrix.weightedNorm M⁻¹ (g (w m ω) (ξ m ω')) ^ 2) P :=
        integrable_weightedNorm_inv_sq_of_memLp hM
          ((hasMMomentBounds_iff.mp hmom).2.2.2.2.2.1 m hm ω)
      have h_inner_le (ω : Ω) :
          ∫⁻ ω', ‖Matrix.weightedNorm M⁻¹ (g (w m ω) (ξ m ω')) ^ 2‖ₑ ∂P ≤
            ENNReal.ofReal
              ((KV + μG ^ 2) * Matrix.weightedNorm M⁻¹ (gradient F (w m ω)) ^ 2 + K) := by
        have hboch := (second_moment_le_of_hasMMomentBounds hmom hm ω).2.2
        have hnn : ∀ ω', 0 ≤ Matrix.weightedNorm M⁻¹ (g (w m ω) (ξ m ω')) ^ 2 := fun _ ↦
          sq_nonneg _
        have heq_ofReal :
            ∫⁻ ω', ‖Matrix.weightedNorm M⁻¹ (g (w m ω) (ξ m ω')) ^ 2‖ₑ ∂P =
              ENNReal.ofReal (∫ ω', Matrix.weightedNorm M⁻¹ (g (w m ω) (ξ m ω')) ^ 2 ∂P) := by
          have h1 := (ofReal_integral_eq_lintegral_ofReal (h_inner_fin ω)
            (Filter.Eventually.of_forall hnn)).symm
          refine (lintegral_congr fun ω' ↦ ?_).trans h1
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn ω')]
        rw [heq_ofReal]
        exact ENNReal.ofReal_le_ofReal hboch
      have h_outer_int : Integrable (fun ω ↦
          (KV + μG ^ 2) * Matrix.weightedNorm M⁻¹ (gradient F (w m ω)) ^ 2 + K) P :=
        ((memLp_weightedNorm_inv_grad_of_memLp hM hL ih).const_mul (KV + μG ^ 2)).add
          (integrable_const K)
      have h_g_sq_lt_top :
          ∫⁻ ω, ‖Matrix.weightedNorm M⁻¹ (g (w m ω) (ξ m ω)) ^ 2‖ₑ ∂P < ⊤ := by
        calc ∫⁻ ω, ‖Matrix.weightedNorm M⁻¹ (g (w m ω) (ξ m ω)) ^ 2‖ₑ ∂P
            = ∫⁻ ω, ∫⁻ ω', ‖Matrix.weightedNorm M⁻¹ (g (w m ω) (ξ m ω')) ^ 2‖ₑ ∂P ∂P :=
                h_enorm_eq
          _ ≤ ∫⁻ ω, ENNReal.ofReal
                ((KV + μG ^ 2) * Matrix.weightedNorm M⁻¹ (gradient F (w m ω)) ^ 2 + K) ∂P :=
                lintegral_mono h_inner_le
          _ < ⊤ := h_outer_int.lintegral_lt_top
      have h_g_sq_int :
          Integrable (fun ω ↦ Matrix.weightedNorm M⁻¹ (g (w m ω) (ξ m ω)) ^ 2) P :=
        ⟨(hnorm_g_meas.comp (hw_meas.prodMk (hξ_meas m))).aestronglyMeasurable, h_g_sq_lt_top⟩
      have h_step_sq_int : Integrable (fun ω ↦
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ (g (w m ω) (ξ m ω))‖ ^ 2) P := by
        let Cstep : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹‖
        have hbound (ω : Ω) : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ (g (w m ω) (ξ m ω))‖ ^ 2 ≤
            Cstep * Matrix.weightedNorm M⁻¹ (g (w m ω) (ξ m ω)) ^ 2 := by
          have h1 := norm_le_sqrt_opNorm_mul_weightedNorm hM
            (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ (g (w m ω) (ξ m ω)))
          rw [Matrix.toEuclideanCLM_apply, Matrix.weightedNorm_toEuclideanLin_inv_eq hM] at h1
          have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          have hsqrt : Real.sqrt Cstep ^ 2 = Cstep := Real.sq_sqrt (norm_nonneg _)
          have hmul : (Real.sqrt Cstep * Matrix.weightedNorm M⁻¹ (g (w m ω) (ξ m ω))) ^ 2 =
              Cstep * Matrix.weightedNorm M⁻¹ (g (w m ω) (ξ m ω)) ^ 2 := by
            calc (Real.sqrt Cstep * Matrix.weightedNorm M⁻¹ (g (w m ω) (ξ m ω))) ^ 2
                = Real.sqrt Cstep ^ 2 * Matrix.weightedNorm M⁻¹ (g (w m ω) (ξ m ω)) ^ 2 := by
                    ring
              _ = Cstep * Matrix.weightedNorm M⁻¹ (g (w m ω) (ξ m ω)) ^ 2 := by rw [hsqrt]
          exact hsq1.trans_eq hmul
        have hmeas_step : Measurable (fun ω ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹
            (g (w m ω) (ξ m ω))‖ ^ 2) :=
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹).continuous.measurable.comp
            (hg_meas.comp (hw_meas.prodMk (hξ_meas m)))).norm.pow_const 2
        refine (h_g_sq_int.const_mul Cstep).mono hmeas_step.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _),
          Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
        exact hbound ω
      have h_step_memLp :
          MemLp (fun ω ↦ α m • Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ (g (w m ω) (ξ m ω))) 2 P := by
        have hmeas_vec : AEStronglyMeasurable (fun ω ↦
            Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ (g (w m ω) (ξ m ω))) P :=
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹).continuous.measurable.comp
            (hg_meas.comp (hw_meas.prodMk (hξ_meas m)))).aestronglyMeasurable
        exact ((memLp_two_iff_integrable_sq_norm hmeas_vec).mpr h_step_sq_int).const_smul (α m)
      have h_succ_eq : w (m + 1) =
          w m - fun ω ↦ α m • Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ (g (w m ω) (ξ m ω)) := by
        ext1 ω
        simp only [w, Pi.sub_apply, psgdIterates_succ M α w₁ g ξ hm ω, psgdStep_def,
          Matrix.toEuclideanCLM_apply]
      rw [h_succ_eq]
      exact ih.sub h_step_memLp

/-- Integrability of the optimality gap `ω ↦ F (psgdIterates M α w₁ g ξ k ω) - hc.minVal hM`
for every `k ≥ 1` under `M.PosDef`, `IsMStronglyConvex M c F`, `HasMLipschitzGrad M L F`,
mutually independent samples `ξ`, and `HasMMomentBounds`. -/
theorem integrable_sub_minVal_psgdIterates {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} {c L μ μG K KV : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    {α : ℕ → ℝ} {w₁ : EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → Ξ}
    (hM : M.PosDef) (hc : IsMStronglyConvex M c F) (hL : HasMLipschitzGrad M L F)
    (hξ_meas : ∀ j, Measurable (ξ j)) (hξ_indep : iIndepFun ξ P)
    (hmom : HasMMomentBounds P M F g ξ (psgdIterates M α w₁ g ξ) μ μG K KV)
    {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ F (psgdIterates M α w₁ g ξ k ω) - hc.minVal hM) P :=
  integrable_sub_minVal_of_memLp hM hc hL (memLp_psgdIterates hM hL hξ_meas hξ_indep hmom hk)

/-- Integrability of the objective value `ω ↦ F (psgdIterates M α w₁ g ξ k ω)` for every
`k ≥ 1`. -/
theorem integrable_psgdIterates {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} {c L μ μG K KV : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    {α : ℕ → ℝ} {w₁ : EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → Ξ}
    (hM : M.PosDef) (hc : IsMStronglyConvex M c F) (hL : HasMLipschitzGrad M L F)
    (hξ_meas : ∀ j, Measurable (ξ j)) (hξ_indep : iIndepFun ξ P)
    (hmom : HasMMomentBounds P M F g ξ (psgdIterates M α w₁ g ξ) μ μG K KV)
    {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ F (psgdIterates M α w₁ g ξ k ω)) P := by
  have hsub := integrable_sub_minVal_psgdIterates hM hc hL hξ_meas hξ_indep hmom hk
  have hadd := hsub.add (integrable_const (hc.minVal hM))
  refine hadd.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  exact sub_add_cancel (F (psgdIterates M α w₁ g ξ k ω)) (hc.minVal hM)

end L2AndIntegrability

/-! ### Section 2: Global One-Step Descent Lemmas -/

section DescentLemmas

variable {ι Ω Ξ : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Conditional one-step quadratic descent bound: holding `w k ω` fixed, integrating over the
fresh sample `ξ k` yields
`∫ ω', F (psgdStep M (α k) (w k ω) (g (w k ω) (ξ k ω'))) ∂P - F (w k ω) ≤`
`-α k * weightedInner M⁻¹ (gradient F (w k ω)) (∫ ω', g (w k ω) (ξ k ω') ∂P) +`
`(1 / 2) * (α k) ^ 2 * L * ∫ ω', weightedNorm M⁻¹ (g (w k ω) (ξ k ω')) ^ 2 ∂P`. -/
theorem psgd_step_cond_descent {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} {L : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    {α : ℕ → ℝ} {w₁ : EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → Ξ}
    (hM : M.PosDef) (hL : HasMLipschitzGrad M L F)
    (hg_meas : Measurable (Function.uncurry g)) (hξ_meas : ∀ j, Measurable (ξ j))
    (hmem_g : ∀ k : ℕ, 1 ≤ k → ∀ ω : Ω,
      MemLp (fun ω' ↦ g (psgdIterates M α w₁ g ξ k ω) (ξ k ω')) 2 P)
    {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    let w := psgdIterates M α w₁ g ξ
    ∫ ω', F (psgdStep M (α k) (w k ω) (g (w k ω) (ξ k ω'))) ∂P - F (w k ω) ≤
      -(α k) * Matrix.weightedInner M⁻¹ (gradient F (w k ω))
        (∫ ω', g (w k ω) (ξ k ω') ∂P) +
      (1 / 2) * (α k) ^ 2 * L *
        ∫ ω', Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω')) ^ 2 ∂P := by
  dsimp only
  set w := psgdIterates M α w₁ g ξ
  set wk := w k ω
  have hmem : MemLp (fun ω' ↦ g wk (ξ k ω')) 2 P := hmem_g k hk ω
  have hg_int : Integrable (fun ω' ↦ g wk (ξ k ω')) P := hmem.integrable one_le_two
  have hwn_sq_int : Integrable (fun ω' ↦ Matrix.weightedNorm M⁻¹ (g wk (ξ k ω')) ^ 2) P :=
    integrable_weightedNorm_inv_sq_of_memLp hM hmem
  have h_inner_int : Integrable (fun ω' ↦
      -(α k) * Matrix.weightedInner M⁻¹ (gradient F wk) (g wk (ξ k ω'))) P := by
    let hclm : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
      (-(α k)) • ((innerSL ℝ (gradient F wk)).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹))
    have hcoe : (fun ω' ↦ -(α k) * Matrix.weightedInner M⁻¹ (gradient F wk) (g wk (ξ k ω'))) =
        fun ω' ↦ hclm (g wk (ξ k ω')) := funext fun ω' ↦ by
      dsimp only [hclm]
      rw [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        Matrix.toEuclideanCLM_apply, smul_eq_mul, ← Matrix.weightedInner_def]
    rw [hcoe]
    exact hclm.integrable_comp hg_int
  have h_rhs_int : Integrable (fun ω' ↦ F wk -
      (α k) * Matrix.weightedInner M⁻¹ (gradient F wk) (g wk (ξ k ω')) +
      (1 / 2) * (α k) ^ 2 * L * Matrix.weightedNorm M⁻¹ (g wk (ξ k ω')) ^ 2) P := by
    have h1 : Integrable (fun ω' ↦
        F wk - (α k) * Matrix.weightedInner M⁻¹ (gradient F wk) (g wk (ξ k ω'))) P := by
      have hadd := (integrable_const (F wk)).add h_inner_int
      refine hadd.congr (Filter.Eventually.of_forall fun ω' ↦ ?_)
      change F wk + -(α k) * Matrix.weightedInner M⁻¹ (gradient F wk) (g wk (ξ k ω')) = _
      ring
    exact h1.add (hwn_sq_int.const_mul _)
  have h_pt (ω' : Ω) :
      F (psgdStep M (α k) wk (g wk (ξ k ω'))) ≤
        F wk - (α k) * Matrix.weightedInner M⁻¹ (gradient F wk) (g wk (ξ k ω')) +
          (1 / 2) * (α k) ^ 2 * L * Matrix.weightedNorm M⁻¹ (g wk (ξ k ω')) ^ 2 := by
    have hupp := hL.apply_le_quadratic_upper hM (psgdStep M (α k) wk (g wk (ξ k ω'))) wk
    have hdiff : psgdStep M (α k) wk (g wk (ξ k ω')) - wk =
        -(α k • M⁻¹.toEuclideanLin (g wk (ξ k ω'))) := psgdStep_sub_self _ _ _ _
    have hinner : ⟪gradient F wk, psgdStep M (α k) wk (g wk (ξ k ω')) - wk⟫_ℝ =
        -(α k) * Matrix.weightedInner M⁻¹ (gradient F wk) (g wk (ξ k ω')) := by
      rw [hdiff, inner_neg_right, inner_smul_right, ← Matrix.weightedInner_def]
      ring
    have hwn : Matrix.weightedNorm M (psgdStep M (α k) wk (g wk (ξ k ω')) - wk) ^ 2 =
        (α k) ^ 2 * Matrix.weightedNorm M⁻¹ (g wk (ξ k ω')) ^ 2 := by
      rw [weightedNorm_psgdStep_sub hM, mul_pow, sq_abs]
    rw [hinner, hwn] at hupp
    linarith
  have h_lhs_int : Integrable (fun ω' ↦ F (psgdStep M (α k) wk (g wk (ξ k ω')))) P := by
    have hmeas_lhs : AEStronglyMeasurable
        (fun ω' ↦ F (psgdStep M (α k) wk (g wk (ξ k ω')))) P :=
      (hL.differentiable.continuous.measurable.comp
        ((measurable_psgdStep M (α k)).comp
          (measurable_const.prodMk (hg_meas.comp (measurable_const.prodMk (hξ_meas k))))
        )).aestronglyMeasurable
    have h_abs_bd (v : EuclideanSpace ℝ ι) :
        |F v| ≤ |F wk| + Matrix.weightedNorm M⁻¹ (gradient F wk) ^ 2 / 2 +
          ((1 + 3 * L) / 2) * Matrix.weightedNorm M (v - wk) ^ 2 := by
      have hupp1 := hL.apply_le_quadratic_upper hM v wk
      have hupp2 := hL.apply_le_quadratic_upper hM wk v
      have hsub_neg : wk - v = -(v - wk) := by abel
      rw [hsub_neg, Matrix.weightedNorm_neg] at hupp2
      have hcs1 :=
        Matrix.abs_inner_le_weightedNorm_inv_mul_weightedNorm hM (gradient F wk) (v - wk)
      have hcs2 :=
        Matrix.abs_inner_le_weightedNorm_inv_mul_weightedNorm hM (gradient F v) (-(v - wk))
      have hgrad_diff := hL.weightedNorm_sub_le v wk
      have htri_grad : Matrix.weightedNorm M⁻¹ (gradient F v) ≤
          Matrix.weightedNorm M⁻¹ (gradient F wk) + L * Matrix.weightedNorm M (v - wk) := by
        have hsub : gradient F v = (gradient F v - gradient F wk) + gradient F wk := by abel
        nth_rw 1 [hsub]
        have htri := Matrix.weightedNorm_add_le_of_posSemidef hM.inv.posSemidef
          (gradient F v - gradient F wk) (gradient F wk)
        linarith
      set a := Matrix.weightedNorm M⁻¹ (gradient F wk)
      set b := Matrix.weightedNorm M (v - wk)
      have hb_nn : 0 ≤ b := Matrix.weightedNorm_nonneg _ _
      have h1_le : F v - F wk ≤ a * b + (1 / 2) * L * b ^ 2 := by
        have hab := (le_abs_self _).trans hcs1
        linarith
      have h2_le : F wk - F v ≤ a * b + (3 / 2) * L * b ^ 2 := by
        have h_abs_2 : |⟪gradient F v, -(v - wk)⟫_ℝ| ≤ (a + L * b) * b := by
          calc |⟪gradient F v, -(v - wk)⟫_ℝ|
              ≤ Matrix.weightedNorm M⁻¹ (gradient F v) *
                  Matrix.weightedNorm M (-(v - wk)) := hcs2
            _ = Matrix.weightedNorm M⁻¹ (gradient F v) * b := by rw [Matrix.weightedNorm_neg]
            _ ≤ (a + L * b) * b := mul_le_mul_of_nonneg_right htri_grad hb_nn
        have hinner_2 := (le_abs_self _).trans h_abs_2
        linarith
      have h_ab : a * b ≤ a ^ 2 / 2 + b ^ 2 / 2 := by nlinarith [sq_nonneg (a - b)]
      have hL_pos : 0 < L := hL.pos
      have h_abs_sub : |F v - F wk| ≤ a ^ 2 / 2 + ((1 + 3 * L) / 2) * b ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg b]
      have h_tri_abs : |F v| ≤ |F v - F wk| + |F wk| := by
        calc |F v| = |(F v - F wk) + F wk| := by rw [sub_add_cancel]
          _ ≤ |F v - F wk| + |F wk| := abs_add_le _ _
      linarith
    have h_dom : Integrable (fun ω' ↦ |F wk| + Matrix.weightedNorm M⁻¹ (gradient F wk) ^ 2 / 2 +
        ((1 + 3 * L) / 2) * (α k) ^ 2 * Matrix.weightedNorm M⁻¹ (g wk (ξ k ω')) ^ 2) P :=
      (integrable_const _).add (hwn_sq_int.const_mul (((1 + 3 * L) / 2) * (α k) ^ 2))
    refine h_dom.mono hmeas_lhs (Filter.Eventually.of_forall fun ω' ↦ ?_)
    have hL_pos : 0 < L := hL.pos
    have h_wn_eq : Matrix.weightedNorm M (psgdStep M (α k) wk (g wk (ξ k ω')) - wk) ^ 2 =
        (α k) ^ 2 * Matrix.weightedNorm M⁻¹ (g wk (ξ k ω')) ^ 2 := by
      rw [weightedNorm_psgdStep_sub hM, mul_pow, sq_abs]
    have hbd := h_abs_bd (psgdStep M (α k) wk (g wk (ξ k ω')))
    rw [h_wn_eq] at hbd
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have hmono := integral_mono h_lhs_int h_rhs_int h_pt
  have h_rhs_eval :
      ∫ ω', (F wk - (α k) * Matrix.weightedInner M⁻¹ (gradient F wk) (g wk (ξ k ω')) +
        (1 / 2) * (α k) ^ 2 * L * Matrix.weightedNorm M⁻¹ (g wk (ξ k ω')) ^ 2) ∂P =
      F wk - (α k) * Matrix.weightedInner M⁻¹ (gradient F wk) (∫ ω', g wk (ξ k ω') ∂P) +
        (1 / 2) * (α k) ^ 2 * L * ∫ ω', Matrix.weightedNorm M⁻¹ (g wk (ξ k ω')) ^ 2 ∂P := by
    have h1_int : Integrable (fun ω' ↦ F wk -
        (α k) * Matrix.weightedInner M⁻¹ (gradient F wk) (g wk (ξ k ω'))) P := by
      have hadd := (integrable_const (F wk)).add h_inner_int
      refine hadd.congr (Filter.Eventually.of_forall fun ω' ↦ ?_)
      change F wk + -(α k) * Matrix.weightedInner M⁻¹ (gradient F wk) (g wk (ξ k ω')) = _
      ring
    have h2_int : Integrable (fun ω' ↦
        (1 / 2) * (α k) ^ 2 * L * Matrix.weightedNorm M⁻¹ (g wk (ξ k ω')) ^ 2) P :=
      hwn_sq_int.const_mul _
    rw [integral_add h1_int h2_int]
    have h_inner_pos_int : Integrable
        (fun ω' ↦ (α k) * Matrix.weightedInner M⁻¹ (gradient F wk) (g wk (ξ k ω'))) P := by
      simpa [neg_mul] using h_inner_int.neg
    rw [integral_sub (integrable_const (F wk)) h_inner_pos_int, integral_const, smul_eq_mul,
      probReal_univ, one_mul]
    let hclm : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
      (innerSL ℝ (gradient F wk)).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹)
    have hinner_comm :
        (fun ω' ↦ (α k) * Matrix.weightedInner M⁻¹ (gradient F wk) (g wk (ξ k ω'))) =
        fun ω' ↦ (α k) * hclm (g wk (ξ k ω')) := funext fun ω' ↦ by
      dsimp only [hclm]
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, Matrix.toEuclideanCLM_apply,
        ← Matrix.weightedInner_def]
    rw [hinner_comm, integral_const_mul, hclm.integral_comp_comm hg_int, integral_const_mul]
    have heq_clm : hclm (∫ x, g wk (ξ k x) ∂P) =
        Matrix.weightedInner M⁻¹ (gradient F wk) (∫ x, g wk (ξ k x) ∂P) := by
      dsimp only [hclm]
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, Matrix.toEuclideanCLM_apply,
        ← Matrix.weightedInner_def]
    rw [heq_clm]
  rw [h_rhs_eval] at hmono
  linarith

/-- Two-stage conditional moment descent inequalities: under `HasMLipschitzGrad M L F`,
`HasMMomentBounds`, and `0 ≤ α k`, holding `w k ω` fixed,
1. `∫ ω', F (psgdStep M (α k) (w k ω) (g (w k ω) (ξ k ω'))) ∂P - F (w k ω) ≤`
   `-μ * α k * ‖∇F(w k ω)‖_{M⁻¹}^2 + (1 / 2) * (α k)^2 * L * ∫ ω', ‖g(w k ω, ξ k ω')‖_{M⁻¹}^2 ∂P`,
2. and applying the affine second-moment bound yields the further upper bound
   `-(μ - (1 / 2) * α k * L * (KV + μG^2)) * α k * ‖∇F(w k ω)‖_{M⁻¹}^2 +`
   `(1 / 2) * (α k)^2 * L * K`. -/
theorem psgd_step_moment_descent {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} {L μ μG K KV : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    {α : ℕ → ℝ} {w₁ : EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → Ξ}
    (hM : M.PosDef) (hL : HasMLipschitzGrad M L F) (hξ_meas : ∀ j, Measurable (ξ j))
    (hmom : HasMMomentBounds P M F g ξ (psgdIterates M α w₁ g ξ) μ μG K KV)
    {k : ℕ} (hk : 1 ≤ k) (hα : 0 ≤ α k) (ω : Ω) :
    let w := psgdIterates M α w₁ g ξ
    (∫ ω', F (psgdStep M (α k) (w k ω) (g (w k ω) (ξ k ω'))) ∂P - F (w k ω) ≤
      -μ * α k * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 +
        (1 / 2) * (α k) ^ 2 * L *
          ∫ ω', Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω')) ^ 2 ∂P) ∧
    (∫ ω', F (psgdStep M (α k) (w k ω) (g (w k ω) (ξ k ω'))) ∂P - F (w k ω) ≤
      -(μ - (1 / 2) * α k * L * (KV + μG ^ 2)) * α k *
          Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 +
        (1 / 2) * (α k) ^ 2 * L * K) := by
  dsimp only
  set w := psgdIterates M α w₁ g ξ
  rcases hasMMomentBounds_iff.mp hmom with ⟨_, _, _, _, hg_meas, hmem_g, hbd⟩
  obtain ⟨hinner, _, _⟩ := hbd k hk ω
  have hcond := psgd_step_cond_descent (α := α) (w₁ := w₁) hM hL hg_meas hξ_meas hmem_g hk ω
  have h1 :
      ∫ ω', F (psgdStep M (α k) (w k ω) (g (w k ω) (ξ k ω'))) ∂P - F (w k ω) ≤
        -μ * α k * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 +
          (1 / 2) * (α k) ^ 2 * L *
            ∫ ω', Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω')) ^ 2 ∂P := by
    have hmul : -(α k) * Matrix.weightedInner M⁻¹ (gradient F (w k ω))
        (∫ ω', g (w k ω) (ξ k ω') ∂P) ≤
        -μ * α k * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hinner hα
      linarith
    linarith
  have h2_mom := (second_moment_le_of_hasMMomentBounds hmom hk ω).2.2
  have hL_nn : 0 ≤ (1 / 2) * (α k) ^ 2 * L := by
    have hL_pos := hL.pos
    positivity
  have h2_scale := mul_le_mul_of_nonneg_left h2_mom hL_nn
  refine ⟨h1, ?_⟩
  linarith

/-- Unconditional one-step expected optimality-gap contraction: for `k ≥ 1`, `0 ≤ α k`, and
`α k ≤ μ / (L * (KV + μG ^ 2))`,
`∫ ω, (F (w (k + 1) ω) - hc.minVal hM) ∂P ≤`
`(1 - α k * c * μ) * ∫ ω, (F (w k ω) - hc.minVal hM) ∂P + (1 / 2) * (α k) ^ 2 * L * K`. -/
theorem psgd_expected_gap_step_le {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} {c L μ μG K KV : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    {α : ℕ → ℝ} {w₁ : EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → Ξ}
    (hM : M.PosDef) (hc : IsMStronglyConvex M c F) (hL : HasMLipschitzGrad M L F)
    (hξ_meas : ∀ j, Measurable (ξ j)) (hξ_indep : iIndepFun ξ P)
    (hmom : HasMMomentBounds P M F g ξ (psgdIterates M α w₁ g ξ) μ μG K KV)
    {k : ℕ} (hk : 1 ≤ k) (hα_nn : 0 ≤ α k) (hα_le : α k ≤ μ / (L * (KV + μG ^ 2))) :
    let w := psgdIterates M α w₁ g ξ
    ∫ ω, (F (w (k + 1) ω) - hc.minVal hM) ∂P ≤
      (1 - α k * c * μ) * ∫ ω, (F (w k ω) - hc.minVal hM) ∂P +
        (1 / 2) * (α k) ^ 2 * L * K := by
  dsimp only
  set w := psgdIterates M α w₁ g ξ
  rcases hasMMomentBounds_iff.mp hmom with ⟨hμ, hμG, _, hKV, hg_meas, _, _⟩
  have hL_pos : 0 < L := hL.pos
  have hc_pos : 0 < c := hc.pos
  have hKG_pos : 0 < KV + μG ^ 2 := by
    have hsq : μ ^ 2 ≤ μG ^ 2 := pow_le_pow_left₀ hμ.le hμG 2
    linarith [sq_pos_of_pos hμ]
  have h_half_mu : μ / 2 ≤ μ - (1 / 2) * α k * L * (KV + μG ^ 2) := by
    have hprod : α k * (L * (KV + μG ^ 2)) ≤ μ :=
      (le_div_iff₀ (mul_pos hL_pos hKG_pos)).mp hα_le
    linarith
  have h_pt_gap (ω : Ω) :
      ∫ ω', F (psgdStep M (α k) (w k ω) (g (w k ω) (ξ k ω'))) ∂P - hc.minVal hM ≤
        (1 - α k * c * μ) * (F (w k ω) - hc.minVal hM) + (1 / 2) * (α k) ^ 2 * L * K := by
    have h2 := (psgd_step_moment_descent hM hL hξ_meas hmom hk hα_nn ω).2
    have hpl := hc.two_mul_sub_minVal_le_weightedNorm_inv_grad_sq hM (w k ω)
    have hwn_nn : 0 ≤ Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 := sq_nonneg _
    have h_step1 : -(μ - (1 / 2) * α k * L * (KV + μG ^ 2)) * α k *
        Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 ≤
        -(μ / 2) * α k * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 := by
      have h1 : (μ / 2) * α k ≤ (μ - (1 / 2) * α k * L * (KV + μG ^ 2)) * α k :=
        mul_le_mul_of_nonneg_right h_half_mu hα_nn
      have h2m := mul_le_mul_of_nonneg_right h1 hwn_nn
      linarith
    have h_step2 : -(μ / 2) * α k * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 ≤
        -α k * c * μ * (F (w k ω) - hc.minVal hM) := by
      have h_scale : -(μ / 2) * α k ≤ 0 := by linarith [mul_nonneg (half_pos hμ).le hα_nn]
      have hmul := mul_le_mul_of_nonpos_left hpl h_scale
      linarith
    linarith
  let P2 : Measure (Ω × Ω) := P.prod P
  have hw_meas : Measurable (w k) := measurable_psgdIterates M α w₁ hg_meas hξ_meas k
  have hind : IndepFun (w k) (ξ k) P :=
    indepFun_psgdIterates_sample M α w₁ hg_meas hξ_meas hξ_indep hk
  have hmap_pair : P.map (fun ω ↦ (w k ω, ξ k ω)) = P2.map (fun p ↦ (w k p.1, ξ k p.2)) :=
    map_prod_eq_map_prod_fst_snd hw_meas (hξ_meas k) hind
  let Φ : EuclideanSpace ℝ ι × Ξ → ℝ :=
    fun z ↦ F (psgdStep M (α k) z.1 (g z.1 z.2)) - hc.minVal hM
  have hΦ_meas : Measurable Φ := by
    have hF_meas : Measurable F := hc.differentiable.continuous.measurable
    have hg_comp : Measurable (fun z : EuclideanSpace ℝ ι × Ξ ↦ (z.1, g z.1 z.2)) :=
      measurable_fst.prodMk hg_meas
    exact (hF_meas.comp ((measurable_psgdStep M (α k)).comp hg_comp)).sub measurable_const
  have hΦ_int : Integrable (fun ω ↦ Φ (w k ω, ξ k ω)) P := by
    have hsub := integrable_sub_minVal_psgdIterates hM hc hL hξ_meas hξ_indep hmom
      (Nat.le_succ_of_le hk)
    refine hsub.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [Φ, w, psgdIterates_succ M α w₁ g ξ hk ω]
  have hΦ_prod_int : Integrable (fun p : Ω × Ω ↦ Φ (w k p.1, ξ k p.2)) P2 := by
    have hmap_int : Integrable Φ (P.map (fun ω ↦ (w k ω, ξ k ω))) :=
      (integrable_map_measure hΦ_meas.aestronglyMeasurable
        (hw_meas.prodMk (hξ_meas k)).aemeasurable).mpr hΦ_int
    rw [hmap_pair] at hmap_int
    exact (integrable_map_measure hΦ_meas.aestronglyMeasurable
      ((hw_meas.comp measurable_fst).prodMk ((hξ_meas k).comp measurable_snd)).aemeasurable).mp
      hmap_int
  have h_fubini :
      ∫ ω, (F (w (k + 1) ω) - hc.minVal hM) ∂P =
        ∫ ω, (∫ ω', Φ (w k ω, ξ k ω') ∂P) ∂P := by
    have h_lhs_eq : (fun ω ↦ F (w (k + 1) ω) - hc.minVal hM) =
        fun ω ↦ Φ (w k ω, ξ k ω) := funext fun ω ↦ by
      simp [Φ, w, psgdIterates_succ M α w₁ g ξ hk ω]
    have hmap1 : ∫ ω, Φ (w k ω, ξ k ω) ∂P =
        ∫ z, Φ z ∂(P.map (fun ω ↦ (w k ω, ξ k ω))) :=
      (integral_map (hw_meas.prodMk (hξ_meas k)).aemeasurable
        hΦ_meas.aestronglyMeasurable).symm
    have hmap2 : ∫ p, Φ (w k p.1, ξ k p.2) ∂P2 =
        ∫ z, Φ z ∂(P2.map (fun p ↦ (w k p.1, ξ k p.2))) :=
      (integral_map
        ((hw_meas.comp measurable_fst).prodMk ((hξ_meas k).comp measurable_snd)).aemeasurable
        hΦ_meas.aestronglyMeasurable).symm
    calc ∫ ω, (F (w (k + 1) ω) - hc.minVal hM) ∂P
        = ∫ ω, Φ (w k ω, ξ k ω) ∂P := by rw [h_lhs_eq]
      _ = ∫ z, Φ z ∂(P.map (fun ω ↦ (w k ω, ξ k ω))) := hmap1
      _ = ∫ z, Φ z ∂(P2.map (fun p ↦ (w k p.1, ξ k p.2))) := by rw [hmap_pair]
      _ = ∫ p, Φ (w k p.1, ξ k p.2) ∂P2 := hmap2.symm
      _ = ∫ ω, (∫ ω', Φ (w k ω, ξ k ω') ∂P) ∂P :=
            integral_prod _ hΦ_prod_int
  have h_ae_int : ∀ᵐ ω ∂P, Integrable (fun ω' ↦ Φ (w k ω, ξ k ω')) P :=
    hΦ_prod_int.prod_right_ae
  have h_ae_le : (fun ω ↦ ∫ ω', Φ (w k ω, ξ k ω') ∂P) ≤ᵐ[P]
      fun ω ↦ (1 - α k * c * μ) * (F (w k ω) - hc.minVal hM) +
        (1 / 2) * (α k) ^ 2 * L * K := by
    filter_upwards [h_ae_int] with ω hω_int
    have h_f_int :
        Integrable (fun ω' ↦ F (psgdStep M (α k) (w k ω) (g (w k ω) (ξ k ω')))) P := by
      have hadd := hω_int.add (integrable_const (hc.minVal hM))
      refine hadd.congr (Filter.Eventually.of_forall fun ω' ↦ ?_)
      simp [Φ]
    have h_eq : ∫ ω', Φ (w k ω, ξ k ω') ∂P =
        ∫ ω', F (psgdStep M (α k) (w k ω) (g (w k ω) (ξ k ω'))) ∂P - hc.minVal hM := by
      simp only [Φ]
      rw [integral_sub h_f_int (integrable_const _), integral_const, smul_eq_mul,
        probReal_univ, one_mul]
    rw [h_eq]
    exact h_pt_gap ω
  have h_outer_lhs_int : Integrable (fun ω ↦ ∫ ω', Φ (w k ω, ξ k ω') ∂P) P :=
    hΦ_prod_int.integral_prod_left
  have h_wk_int : Integrable (fun ω ↦ F (w k ω) - hc.minVal hM) P :=
    integrable_sub_minVal_psgdIterates hM hc hL hξ_meas hξ_indep hmom hk
  have h_outer_rhs_int : Integrable (fun ω ↦
      (1 - α k * c * μ) * (F (w k ω) - hc.minVal hM) + (1 / 2) * (α k) ^ 2 * L * K) P :=
    (h_wk_int.const_mul (1 - α k * c * μ)).add (integrable_const _)
  have hmono_ae := integral_mono_ae h_outer_lhs_int h_outer_rhs_int h_ae_le
  have h_eval_rhs :
      ∫ ω, ((1 - α k * c * μ) * (F (w k ω) - hc.minVal hM) +
          (1 / 2) * (α k) ^ 2 * L * K) ∂P =
        (1 - α k * c * μ) * ∫ ω, (F (w k ω) - hc.minVal hM) ∂P +
          (1 / 2) * (α k) ^ 2 * L * K := by
    rw [integral_add (h_wk_int.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul]
  rw [h_fubini, ← h_eval_rhs]
  exact hmono_ae

end DescentLemmas

/-! ### Section 3: Genuine-Carrier Counterexamples -/

section Counterexamples

private lemma grad_norm_sq_fin_one (a : ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun x : EuclideanSpace ℝ (Fin 1) ↦ a * ‖x‖ ^ 2) w = (2 * a) • w := by
  have hfn : (fun x : EuclideanSpace ℝ (Fin 1) ↦ a * ‖x‖ ^ 2) =
      fun x ↦ (2 * a) / 2 * ‖x‖ ^ 2 + 0 := funext fun x ↦ by ring
  rw [hfn, TauCeti.gradient_mul_norm_sq_add]

private lemma toEuclideanLin_smul_one_fin_one (s : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin x = s • x := by
  apply WithLp.ofLp_injective 2
  ext i
  simp

/-- Counterexample showing that the conditional one-step descent bound fails if
`Matrix.weightedInner M⁻¹` in the first-order term is replaced by the unweighted Euclidean inner
product `⟪∇F(w), E[g(w, ξ)]⟫_ℝ`: on `Fin 1` with `M = 4 • 1`, `F(w) = 2 * ‖w‖ ^ 2`,
deterministic `g w _ = gradient F w`, `w = single 0 1`, and `α = 1`, `M.PosDef`,
`IsMStronglyConvex M 1 F`, and `HasMLipschitzGrad M 1 F` hold while the step change is `-2` and
the unweighted right-hand side is `-14`. -/
theorem not_psgd_step_unweighted_inner_counterexample :
    let M : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ 2 * ‖w‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) := fun w _ ↦ gradient F w
    let w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let α : ℝ := 1
    M.PosDef ∧ IsMStronglyConvex M 1 F ∧ HasMLipschitzGrad M 1 F ∧
      ¬ (F (psgdStep M α w (g w ())) - F w ≤
          -α * ⟪gradient F w, g w ()⟫_ℝ +
            (1 / 2) * α ^ 2 * 1 * Matrix.weightedNorm M⁻¹ (g w ()) ^ 2) := by
  dsimp only
  set M : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  set F : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ 2 * ‖w‖ ^ 2
  set g : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) := fun w _ ↦ gradient F w
  set w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hM : M.PosDef := (Matrix.PosDef.one (n := Fin 1)).smul (by norm_num)
  have hMinv : M⁻¹ = (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [M]
  have hF_diff : Differentiable ℝ F :=
    ((contDiff_norm_sq ℝ (E := EuclideanSpace ℝ (Fin 1)) (n := (2 : WithTop ℕ∞))).differentiable
      (by norm_num)).const_mul 2
  have hF_grad : ∀ x, gradient F x = (4 : ℝ) • x := fun x ↦ by
    have h := grad_norm_sq_fin_one 2 x; norm_num at h; exact h
  have hwn_M (x : EuclideanSpace ℝ (Fin 1)) : Matrix.weightedNorm M x ^ 2 = 4 * ‖x‖ ^ 2 := by
    rw [Matrix.weightedNorm_sq_of_posSemidef hM.posSemidef, show M = (4 : ℝ) • 1 from rfl,
      toEuclideanLin_smul_one_fin_one, inner_smul_right, real_inner_self_eq_norm_sq]
  have hwn_Minv (x : EuclideanSpace ℝ (Fin 1)) :
      Matrix.weightedNorm M⁻¹ x ^ 2 = (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
    rw [Matrix.weightedNorm_sq_of_posSemidef hM.inv.posSemidef, hMinv,
      toEuclideanLin_smul_one_fin_one, inner_smul_right, real_inner_self_eq_norm_sq]
  have hsc : IsMStronglyConvex M 1 F := isMStronglyConvex_iff.mpr
    ⟨zero_lt_one, hF_diff, fun x y ↦ by
      rw [hF_grad x, hwn_M (y - x)]
      have h_eq :
          F y - (F x + ⟪(4 : ℝ) • x, y - x⟫_ℝ + (1 / 2) * 1 * (4 * ‖y - x‖ ^ 2)) = 0 := by
        simp only [F]
        have hnorm : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 := by
          rw [norm_sub_sq_real, real_inner_comm y x]
        rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, hnorm]
        ring
      linarith⟩
  have hlip : HasMLipschitzGrad M 1 F := hasMLipschitzGrad_iff.mpr
    ⟨zero_lt_one, hF_diff, fun x y ↦ by
      rw [hF_grad x, hF_grad y, ← smul_sub, one_mul]
      refine (sq_le_sq₀ (Matrix.weightedNorm_nonneg _ _) (Matrix.weightedNorm_nonneg _ _)).mp ?_
      rw [hwn_Minv, hwn_M, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have heq : (1 / 4 : ℝ) * (4 * ‖x - y‖) ^ 2 = 4 * ‖x - y‖ ^ 2 := by ring
      rw [heq]⟩
  have hw_norm : ‖w‖ = 1 := by simp [w, PiLp.norm_single]
  have hstep : psgdStep M 1 w (g w ()) = 0 := by
    rw [psgdStep_def, one_smul, hMinv, toEuclideanLin_smul_one_fin_one]
    simp only [g, hF_grad]; rw [smul_smul]; norm_num
  refine ⟨hM, hsc, hlip, fun hbad ↦ ?_⟩
  rw [hstep] at hbad
  simp only [hF_grad, norm_zero, sq, mul_zero, zero_sub] at hbad
  rw [← sq (Matrix.weightedNorm M⁻¹ ((4 : ℝ) • w)), hwn_Minv, real_inner_smul_left,
    inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_of_nonneg (by norm_num), hw_norm] at hbad
  norm_num [F, hw_norm] at hbad

/-- Counterexample showing that the conditional one-step descent bound fails without
`HasMLipschitzGrad`, even when `F` is `1`-strongly convex and smooth: on `Fin 1` with `M = 1`,
`F(w) = (1 / 2) * ‖w‖ ^ 2 + ‖w‖ ^ 4`, deterministic `g w _ = gradient F w`, `L = 1`, `α = 1`,
and `w = single 0 2`, `M.PosDef` and `IsMStronglyConvex M 1 F` hold while the quadratic descent
inequality with `L = 1` fails. -/
theorem not_psgd_step_without_lipschitz_counterexample :
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 + ‖w‖ ^ 4
    let g : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) := fun w _ ↦ gradient F w
    let w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
    let α : ℝ := 1
    M.PosDef ∧ IsMStronglyConvex M 1 F ∧
      ¬ (F (psgdStep M α w (g w ())) - F w ≤
          -α * Matrix.weightedInner M⁻¹ (gradient F w) (g w ()) +
            (1 / 2) * α ^ 2 * 1 * Matrix.weightedNorm M⁻¹ (g w ()) ^ 2) := by
  dsimp only
  set M : Matrix (Fin 1) (Fin 1) ℝ := 1
  set F : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 + ‖w‖ ^ 4
  set g : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) := fun w _ ↦ gradient F w
  set w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  have h_nsq_diff : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) :=
    (contDiff_norm_sq ℝ (E := EuclideanSpace ℝ (Fin 1)) (n := (2 : WithTop ℕ∞))).differentiable
      (by norm_num)
  have hF_eq : F = fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + (‖x‖ ^ 2) ^ 2 := funext fun x ↦ by
    simp only [F]; ring
  have hF_diff : Differentiable ℝ F := by
    rw [hF_eq]; exact (h_nsq_diff.const_mul (1 / 2)).add (h_nsq_diff.pow 2)
  have hF_grad (x : EuclideanSpace ℝ (Fin 1)) : gradient F x = (1 + 4 * ‖x‖ ^ 2) • x := by
    have hg1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x x := by
      have hfn : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) =
          fun y ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := funext fun y ↦ by ring
      rw [hfn]; simpa only [one_smul] using TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 x
    have hg2 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (‖y‖ ^ 2) ^ 2)
        ((4 * ‖x‖ ^ 2) • x) x := by
      have h_nsq_grad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2)
          ((2 : ℝ) • x) x := by
        simpa using TauCeti.hasGradientAt_mul_norm_sq_add (2 : ℝ) 0 x
      have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (‖y‖ ^ 2) ^ 2)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) ((4 * ‖x‖ ^ 2) • x)) x :=
        HasFDerivAt.congr_fderiv (h_nsq_grad.hasFDerivAt.pow 2) (by
          ext v
          simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
            real_inner_smul_left, smul_eq_mul]
          ring)
      exact hasGradientAt_iff_hasFDerivAt.mpr hfd
    have hsum : HasGradientAt F (x + (4 * ‖x‖ ^ 2) • x) x := by
      have hadd : HasFDerivAt
          (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + (‖y‖ ^ 2) ^ 2)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (x + (4 * ‖x‖ ^ 2) • x)) x := by
        rw [map_add]; exact hg1.hasFDerivAt.add hg2.hasFDerivAt
      exact hF_eq ▸ hasGradientAt_iff_hasFDerivAt.mpr hadd
    rw [hsum.gradient, add_smul, one_smul]
  have hsc : IsMStronglyConvex M 1 F := isMStronglyConvex_one_iff.mpr
    ⟨zero_lt_one, hF_diff, fun x y ↦ by
      rw [hF_grad x]
      have h1 : (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪x, y - x⟫_ℝ + (1 / 2) * 1 * ‖y - x‖ ^ 2 =
          (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
        have hnorm : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 := by
          rw [norm_sub_sq_real, real_inner_comm y x]
        rw [inner_sub_right, real_inner_self_eq_norm_sq, hnorm]
        ring
      have h2 : ‖x‖ ^ 4 + ⟪(4 * ‖x‖ ^ 2) • x, y - x⟫_ℝ ≤ ‖y‖ ^ 4 := by
        have h_cauchy : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := (le_abs_self _).trans (abs_real_inner_le_norm x y)
        have h_ineq : ‖x‖ ^ 4 + 4 * ‖x‖ ^ 2 * (‖x‖ * ‖y‖ - ‖x‖ ^ 2) ≤ ‖y‖ ^ 4 := by
          nlinarith [sq_nonneg (‖y‖ ^ 2 - ‖x‖ ^ 2), sq_nonneg (‖x‖ * (‖x‖ - ‖y‖)),
            norm_nonneg x, norm_nonneg y]
        rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
        have h_mul : (4 * ‖x‖ ^ 2) * (⟪x, y⟫_ℝ - ‖x‖ ^ 2) ≤
            (4 * ‖x‖ ^ 2) * (‖x‖ * ‖y‖ - ‖x‖ ^ 2) := by gcongr
        linarith
      rw [add_smul, one_smul, inner_add_left]
      simp only [F]
      linarith⟩
  refine ⟨Matrix.PosDef.one, hsc, fun hbad ↦ ?_⟩
  have hw_norm : ‖w‖ = 2 := by simp [w, PiLp.norm_single]
  have hgrad_w : gradient F w = (17 : ℝ) • w := by rw [hF_grad w, hw_norm]; norm_num
  have hstep_w : psgdStep M 1 w (g w ()) = (-16 : ℝ) • w := by
    rw [psgdStep_one, one_smul]; simp only [g, hgrad_w]; module
  rw [hstep_w] at hbad; simp only [hgrad_w] at hbad
  rw [weightedInner_self_eq_weightedNorm_sq Matrix.PosDef.one.inv.posSemidef] at hbad
  have h_n16 : ‖(-16 : ℝ) • w‖ = 32 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num), hw_norm]; norm_num
  have h_n17 : ‖(17 : ℝ) • w‖ = 34 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hw_norm]; norm_num
  simp only [M, inv_one, Matrix.weightedNorm_one, h_n16, h_n17, hw_norm] at hbad
  norm_num at hbad

/-- Counterexample showing that both conditional moment-descent inequalities fail under
`M.PosDef`, `IsMStronglyConvex M 1 F`, and `HasMLipschitzGrad M 1 F` alone when first-moment
alignment from `HasMMomentBounds` is omitted: on `Fin 1` with `M = 1`,
`F(w) = (1 / 2) * ‖w‖ ^ 2`, adversarial direction `g w _ = -gradient F w`, `μ = 1`, `KG = 1`,
`K = 0`, `α = 1`, and `w = single 0 1`, the step change is `3 / 2` while both right-hand sides
equal `-1 / 2`. -/
theorem not_psgd_step_moment_descent_without_alignment_counterexample :
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) :=
      fun w _ ↦ -gradient F w
    let w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let α : ℝ := 1
    let μ : ℝ := 1
    let KG : ℝ := 1
    let K : ℝ := 0
    M.PosDef ∧ IsMStronglyConvex M 1 F ∧ HasMLipschitzGrad M 1 F ∧
      ¬ (F (psgdStep M α w (g w ())) - F w ≤
          -μ * α * Matrix.weightedNorm M⁻¹ (gradient F w) ^ 2 +
            (1 / 2) * α ^ 2 * 1 * Matrix.weightedNorm M⁻¹ (g w ()) ^ 2) ∧
      ¬ (F (psgdStep M α w (g w ())) - F w ≤
          -(μ - (1 / 2) * α * 1 * KG) * α * Matrix.weightedNorm M⁻¹ (gradient F w) ^ 2 +
            (1 / 2) * α ^ 2 * 1 * K) := by
  dsimp only
  set M : Matrix (Fin 1) (Fin 1) ℝ := 1
  set F : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
  set g : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) :=
    fun w _ ↦ -gradient F w
  set w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hF_diff : Differentiable ℝ F :=
    ((contDiff_norm_sq ℝ (E := EuclideanSpace ℝ (Fin 1)) (n := (2 : WithTop ℕ∞))).differentiable
      (by norm_num)).const_mul (1 / 2)
  have hF_grad : ∀ x, gradient F x = x := fun x ↦ by
    have h := grad_norm_sq_fin_one (1 / 2) x
    rw [show (2 * (1 / 2 : ℝ)) = 1 by norm_num, one_smul] at h
    exact h
  have hsc : IsMStronglyConvex M 1 F := isMStronglyConvex_one_iff.mpr
    ⟨zero_lt_one, hF_diff, fun x y ↦ by
      rw [hF_grad x]
      have hnorm : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_comm y x]
      simp only [F]
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hnorm]
      linarith⟩
  have hlip : HasMLipschitzGrad M 1 F := hasMLipschitzGrad_one_iff.mpr
    ⟨zero_lt_one, hF_diff, fun x y ↦ by rw [hF_grad x, hF_grad y, one_mul]⟩
  have hw_norm : ‖w‖ = 1 := by simp [w, PiLp.norm_single]
  have hstep_w : psgdStep M 1 w (g w ()) = (2 : ℝ) • w := by
    rw [psgdStep_one, one_smul]; simp only [g, hF_grad]; module
  have h_n2 : ‖(2 : ℝ) • w‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hw_norm]; norm_num
  refine ⟨Matrix.PosDef.one, hsc, hlip, fun hbad1 ↦ ?_, fun hbad2 ↦ ?_⟩
  · rw [hstep_w] at hbad1
    simp only [F, M, hF_grad, inv_one, Matrix.weightedNorm_one, norm_neg, h_n2,
      hw_norm] at hbad1
    norm_num at hbad1
  · rw [hstep_w] at hbad2
    simp only [F, M, hF_grad, inv_one, Matrix.weightedNorm_one, h_n2, hw_norm] at hbad2
    norm_num at hbad2

end Counterexamples

end Papers.arxiv_2511_19716
