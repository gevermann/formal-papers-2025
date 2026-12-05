module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibshankar Dey, Sanjay Mehrotra, Anirudh
   Subramanyam, "On Solving Chance-Constrained Models with Gaussian Mixture Distribution",
   arXiv:2511.16960, https://arxiv.org/abs/2511.16960v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16960.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.GaussianTail.SzarekWerner
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Continuity, Uniform Compactness, and $C^1$ Regularity of GMM Chance Constraints

This module formalizes Section 3.3 regularity results of Dey, Mehrotra, and Subramanyam,
*On Solving Chance-Constrained Models with Gaussian Mixture Distribution* (`arXiv:2511.16960v1`),
covering equation `(eq:G)`, Lemma 2 (`lem:uniform-compactness`), and Lemma 3 (`prop:diff-Phi` /
`eq:chain-rule`), together with an explicit Case-1 counterexample at `b = 0`.

## Main declarations

- `Papers.arxiv_2511_16960.compScore`, `Papers.arxiv_2511_16960.compProbGrad`,
  `Papers.arxiv_2511_16960.gmmProbGrad`: standardized normal argument `g(x)` and explicit
  gradient formulas for `compProb` and `gmmProb`.
- `Papers.arxiv_2511_16960.zero_not_mem_feasibleSet_of_b_neg`,
  `Papers.arxiv_2511_16960.continuousOn_compProb_compl_zero`,
  `Papers.arxiv_2511_16960.continuous_compProb_of_ne_zero`,
  `Papers.arxiv_2511_16960.continuousOn_compProb_feasibleSet`,
  `Papers.arxiv_2511_16960.continuousOn_gmmProb_feasibleSet`,
  `Papers.arxiv_2511_16960.isCompact_feasibleSet`,
  `Papers.arxiv_2511_16960.isUniformlyCompactNear_of_assumptions`: Lemma 2
  (`lem:uniform-compactness`) across all `n : ℕ` (including `n = 0`) and all `b : ℝ`.
- `Papers.arxiv_2511_16960.hasGradientAt_compProb_of_ne_zero`,
  `Papers.arxiv_2511_16960.contDiffOn_compProb_compl_zero`,
  `Papers.arxiv_2511_16960.contDiff_compProb_of_b_ne_zero`,
  `Papers.arxiv_2511_16960.hasGradientAt_compProb_of_b_ne_zero`,
  `Papers.arxiv_2511_16960.contDiff_gmmProb_of_b_ne_zero`,
  `Papers.arxiv_2511_16960.hasGradientAt_gmmProb_of_b_ne_zero`,
  `Papers.arxiv_2511_16960.exists_open_nhd_X_contDiffOn_gmmProb`: Lemma 3 (`prop:diff-Phi`)
  and `eq:chain-rule`, proving `C^1` regularity on `ℝ^n` for `b ≠ 0` and on an open neighborhood
  of `X` (and `P(θ)`) for `b = 0` under `AssumptionZeroInfeasible`.
- `Papers.arxiv_2511_16960.lemma3_b_zero_discontinuous_at_zero_counterexample`: Case-1
  counterexample showing `compProb` and `gmmProb` need not be continuous or differentiable at
  `0` when `b = 0`, even when all standing assumptions hold.

## Source correspondence

Anchored to `INFORMS-IJOC-Template.tex` (`arXiv:2511.16960v1`):
- Equation `\label{eq:G}` (L892–L898).
- Lemma 2 `\label{lem:uniform-compactness}` (L918–L964).
- Lemma 3 `\label{prop:diff-Phi}` and equation `\label{eq:chain-rule}` (L967–L1053).

## Formalization Notes

- Lemma 3 (`prop:diff-Phi`, L967–L976, proof L984) asserts `G` is `C^1` on all of `ℝ^n` under
  Assumption 3 (`AssumptionZeroInfeasible`) without assuming `b ≠ 0`. When `b = 0`, `G(0) = 1`
  whereas along rays `h • e_0` (`h ≠ 0`) `G(h e_0) < 1` is constant, so `G` is discontinuous and
  non-differentiable at `0` even when all standing assumptions (including LICQ) hold. The sharp
  repair holds: `G` and `p` are `C^1` on `ℝ^n \ {0}` for all `b`, on an open neighborhood of
  `X` (hence `P(θ)`) when `b = 0` under `AssumptionZeroInfeasible` (`θ ≤ 1`), and on all of
  `ℝ^n` whenever `b ≠ 0` (both `b > 0` and `b < 0`).
-/

public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_2511_16960

private lemma continuousOn_sum_fin {K : ℕ} {α : Type*} [TopologicalSpace α]
    {S : Set α} (f : Fin K → α → ℝ) (hf : ∀ k, ContinuousOn (f k) S) :
    ContinuousOn (fun x ↦ ∑ k : Fin K, f k x) S := by
  have hs : ∀ s : Finset (Fin K), ContinuousOn (fun x ↦ ∑ k ∈ s, f k x) S := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a s has ih =>
      simp only [Finset.sum_insert has]
      exact (hf a).add ih
  exact hs Finset.univ

private lemma continuous_sum_fin {K : ℕ} {α : Type*} [TopologicalSpace α]
    (f : Fin K → α → ℝ) (hf : ∀ k, Continuous (f k)) :
    Continuous fun x ↦ ∑ k : Fin K, f k x :=
  continuousOn_univ.mp (continuousOn_sum_fin f fun k ↦ (hf k).continuousOn)

private lemma hasFDerivAt_sum_fin {K : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Fin K → E → ℝ) (f' : Fin K → E →L[ℝ] ℝ) (x : E)
    (hf : ∀ k, HasFDerivAt (f k) (f' k) x) :
    HasFDerivAt (fun y ↦ ∑ k : Fin K, f k y) (∑ k : Fin K, f' k) x := by
  have hs : ∀ s : Finset (Fin K),
      HasFDerivAt (fun y ↦ ∑ k ∈ s, f k y) (∑ k ∈ s, f' k) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hasFDerivAt_const (0 : ℝ) x
    | insert a s has ih =>
      simp only [Finset.sum_insert has]
      exact (hf a).add ih
  exact hs Finset.univ

/-! ### 1. Standardized Score, Gradient Definitions, and Quadratic Form Bounds -/

/-- Standardized argument `g(x) = (b - ⟪μ, x⟫) / √(xᵀ S x)` of equation `(eq:G)`. -/
def compScore (b : ℝ) {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (b - ⟪μ, x⟫_ℝ) / quadStd S x

theorem compScore_def (b : ℝ) {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    compScore b μ S x = (b - ⟪μ, x⟫_ℝ) / quadStd S x := by
  rfl

theorem compScore_neg_params (b : ℝ) {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    compScore (-b) (-μ) S x = -compScore b μ S x := by
  simp only [compScore, inner_neg_left]
  ring

/-- Explicit gradient vector `∇G(x)` of `compProb b μ S` from equation `(eq:chain-rule)`, equal
to `0` at `x = 0` and `φ(g(x)) * (-(1/s) μ - ((b - ⟪μ, x⟫) / s^3) S x)` for `x ≠ 0`. -/
def compProbGrad (b : ℝ) {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  if x = 0 then 0
  else
    gaussianPDFReal 0 1 (compScore b μ S x) •
      ((-(1 / quadStd S x)) • μ -
        ((b - ⟪μ, x⟫_ℝ) / (quadStd S x) ^ 3) • S.toEuclideanLin x)

theorem compProbGrad_def (b : ℝ) {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    compProbGrad b μ S x =
      if x = 0 then 0
      else
        gaussianPDFReal 0 1 (compScore b μ S x) •
          ((-(1 / quadStd S x)) • μ -
            ((b - ⟪μ, x⟫_ℝ) / (quadStd S x) ^ 3) • S.toEuclideanLin x) := by
  rfl

@[simp]
theorem compProbGrad_zero (b : ℝ) {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) :
    compProbGrad b μ S 0 = 0 := by
  simp [compProbGrad]

@[simp]
theorem compProbGrad_of_ne_zero (b : ℝ) {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    compProbGrad b μ S x =
      gaussianPDFReal 0 1 (compScore b μ S x) •
        ((-(1 / quadStd S x)) • μ -
          ((b - ⟪μ, x⟫_ℝ) / (quadStd S x) ^ 3) • S.toEuclideanLin x) := by
  simp [compProbGrad, hx]

/-- Explicit gradient vector `∇p(x) = ∑ k, w_k • ∇p_k(x)` of `gmmProb P`. -/
def gmmProbGrad {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∑ k : Fin K, (P.weights.weights k : ℝ) • compProbGrad P.b (P.mu k) (P.Sigma k) x

theorem gmmProbGrad_def {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (x : EuclideanSpace ℝ (Fin n)) :
    gmmProbGrad P x =
      ∑ k : Fin K, (P.weights.weights k : ℝ) • compProbGrad P.b (P.mu k) (P.Sigma k) x := by
  rfl

private lemma gaussianPDFReal_zero_one_neg (t : ℝ) :
    gaussianPDFReal 0 1 (-t) = gaussianPDFReal 0 1 t := by
  simp [TauCeti.Probability.gaussianPDFReal_zero_one]

theorem compProbGrad_neg_params (b : ℝ) {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    compProbGrad b μ S x = -compProbGrad (-b) (-μ) S x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [compProbGrad_of_ne_zero _ _ _ hx, compProbGrad_of_ne_zero _ _ _ hx,
      compScore_neg_params, gaussianPDFReal_zero_one_neg]
    simp only [inner_neg_left]
    ext i
    simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

theorem compProb_eq_one_sub_neg {b : ℝ} (hb : b ≠ 0) {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    compProb b μ S x = 1 - compProb (-b) (-μ) S x := by
  by_cases hx : x = 0
  · subst hx
    rw [compProb_zero, compProb_zero]
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · have hn1 : ¬ (0 : ℝ) ≤ b := not_le.mpr hlt
      have hp2 : (0 : ℝ) ≤ -b := by linarith
      simp [hn1, hp2]
    · have hp1 : (0 : ℝ) ≤ b := hgt.le
      have hn2 : ¬ (0 : ℝ) ≤ -b := not_le.mpr (by linarith)
      simp [hp1, hn2]
  · rw [compProb_of_ne_zero _ _ _ hx, compProb_of_ne_zero _ _ _ hx]
    have harg : (-b - ⟪-μ, x⟫_ℝ) / quadStd S x = -((b - ⟪μ, x⟫_ℝ) / quadStd S x) := by
      simp only [inner_neg_left]
      ring
    rw [harg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    ring

theorem exists_pos_mul_norm_le_quadStd {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) :
    ∃ c > 0, ∀ x : EuclideanSpace ℝ (Fin n), c * ‖x‖ ≤ quadStd S x := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let hH := hS.isHermitian
    let e := hH.eigenvectorBasis
    let lamMin : ℝ := Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues
    have hlam_pos : 0 < lamMin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hS.eigenvalues_pos i
    refine ⟨Real.sqrt lamMin, Real.sqrt_pos.mpr hlam_pos, fun x ↦ ?_⟩
    let y : Fin n → ℝ := fun i ↦ ⟪e i, x⟫_ℝ
    have hred := posSemidef_quadStd_spectral_reduction hS.posSemidef x
    have hq_eq : quadForm S x = ∑ i : Fin n, hH.eigenvalues i * (y i) ^ 2 := by
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ 0 < hH.eigenvalues i) = Finset.univ := by
        ext i
        simp [hS.eigenvalues_pos i]
      have h2 := hred.2.1
      dsimp only at h2
      rw [hfilt] at h2
      exact h2
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin n, (y i) ^ 2 := by
      have hpar := e.sum_sq_norm_inner_right x
      simpa [y, Real.norm_eq_abs, sq_abs] using hpar.symm
    have hsq_le : (Real.sqrt lamMin * ‖x‖) ^ 2 ≤ quadForm S x := by
      rw [mul_pow, Real.sq_sqrt hlam_pos.le, hnorm_sq, hq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)
    rw [quadStd_def]
    exact Real.le_sqrt_of_sq_le hsq_le

theorem exists_pos_quadStd_le_mul_norm {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin n), quadStd S x ≤ C * ‖x‖ := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) S
  refine ⟨Real.sqrt (‖T‖ + 1), Real.sqrt_pos.mpr (by positivity), fun x ↦ ?_⟩
  rw [quadStd_def]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h1 : quadForm S x ≤ ‖x‖ * ‖T x‖ := by
    rw [quadForm_def, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) S x]
    exact real_inner_le_norm x (T x)
  have h2 : ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
  have h3 : quadForm S x ≤ ‖T‖ * ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  nlinarith [sq_nonneg ‖x‖]

/-! ### 2. Continuity and Uniform Compactness (Lemma 2) -/

/-- **Lemma 2(i) (`lem:uniform-compactness`)**: if `0 < θ` and `b < 0`, then `0 ∉ P(θ)`. -/
theorem zero_not_mem_feasibleSet_of_b_neg {n K : ℕ}
    (P : GmmChanceConstrainedProblem n K) {θ : ℝ} (hθ : 0 < θ) (hb : P.b < 0) :
    (0 : EuclideanSpace ℝ (Fin n)) ∉ feasibleSet P θ := by
  intro hx
  rw [mem_feasibleSet_iff] at hx
  have hn : ¬ (0 : ℝ) ≤ P.b := not_le.mpr hb
  have hz : gmmProb P 0 = 0 := by simp [gmmProb_def, compProb_zero, hn]
  linarith [hx.2]

/-- Continuity of `compProb b μ S` away from the origin under `S.PosDef`. -/
theorem continuousOn_compProb_compl_zero (b : ℝ) {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ContinuousOn (compProb b μ S) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ) := by
  have hq : Continuous (quadForm S) := by
    let T := Matrix.toEuclideanCLM (𝕜 := ℝ) S
    have hfun : quadForm S = fun x ↦ ⟪x, T x⟫_ℝ := by
      ext x; rw [quadForm_def, Matrix.toEuclideanCLM_apply]
    rw [hfun]
    exact continuous_id.inner T.continuous
  have hs : Continuous (quadStd S) := by
    rw [show quadStd S = fun x ↦ Real.sqrt (quadForm S x) from funext (quadStd_def S)]
    exact hq.sqrt
  have hscore : ContinuousOn (compScore b μ S) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ) := by
    rw [show compScore b μ S = fun x ↦ (b - ⟪μ, x⟫_ℝ) / quadStd S x from
      funext (compScore_def b μ S)]
    refine ContinuousOn.div
      (continuous_const.sub (continuous_const.inner continuous_id)).continuousOn
      hs.continuousOn fun x hx ↦ (quadStd_pos_of_posDef hS hx).ne'
  have hcdf : Continuous (cdf (gaussianReal 0 1)) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 (n := (1 : ℕ∞)) one_ne_zero).continuous
  exact (hcdf.comp_continuousOn hscore).congr fun x hx ↦ compProb_of_ne_zero b μ S hx

theorem continuousAt_compProb_of_ne_zero (b : ℝ) {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ContinuousAt (compProb b μ S) x :=
  (continuousOn_compProb_compl_zero b μ hS).continuousAt
    (isOpen_compl_singleton.mem_nhds hx)

private lemma tendsto_compScore_atTop_of_b_pos {b : ℝ} (hb : 0 < b) {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    Tendsto (compScore b μ S) (𝓝[≠] 0) atTop := by
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_quadStd_le_mul_norm S
  rw [tendsto_atTop]; intro M
  let M' := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let r : ℝ := min (b / (2 * (‖μ‖ + 1))) (b / (2 * C * M'))
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hr_pos] with x hx hne
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hne
  have hx_norm_lt : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hx1 : ‖x‖ ≤ b / (2 * (‖μ‖ + 1)) := (hx_norm_lt.le).trans (min_le_left _ _)
  have hx2 : ‖x‖ ≤ b / (2 * C * M') := (hx_norm_lt.le).trans (min_le_right _ _)
  have hinner : |⟪μ, x⟫_ℝ| ≤ b / 2 := by
    calc |⟪μ, x⟫_ℝ| ≤ ‖μ‖ * ‖x‖ := abs_real_inner_le_norm μ x
      _ ≤ (‖μ‖ + 1) * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ (‖μ‖ + 1) * (b / (2 * (‖μ‖ + 1))) := mul_le_mul_of_nonneg_left hx1 (by positivity)
      _ = b / 2 := by field_simp
  have hnum : b / 2 ≤ b - ⟪μ, x⟫_ℝ := by linarith [(abs_le.mp hinner).2]
  have hstd_pos : 0 < quadStd S x := quadStd_pos_of_posDef hS hne
  have hstd_le : quadStd S x ≤ C * ‖x‖ := hC x
  have hCnorm : C * ‖x‖ ≤ b / (2 * M') := by
    have hmul : C * ‖x‖ ≤ C * (b / (2 * C * M')) := mul_le_mul_of_nonneg_left hx2 hC_pos.le
    have heq : C * (b / (2 * C * M')) = b / (2 * M') := by field_simp
    linarith
  have hM_le : M' ≤ (b / 2) / (C * ‖x‖) := by
    rw [le_div_iff₀ (mul_pos hC_pos hx_norm_pos)]
    have hmul : M' * (C * ‖x‖) ≤ M' * (b / (2 * M')) := mul_le_mul_of_nonneg_left hCnorm hM'.le
    have heq : M' * (b / (2 * M')) = b / 2 := by field_simp
    linarith
  have hscore_ge : (b / 2) / (C * ‖x‖) ≤ compScore b μ S x := by
    rw [compScore_def]; exact div_le_div₀ (by linarith) hnum hstd_pos hstd_le
  exact (le_max_left M 1).trans (hM_le.trans hscore_ge)

private lemma continuousAt_compProb_zero_of_b_pos {b : ℝ} (hb : 0 < b) {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ContinuousAt (compProb b μ S) 0 := by
  rw [← continuousWithinAt_compl_self]
  have htend : Tendsto (fun x ↦ cdf (gaussianReal 0 1) (compScore b μ S x))
      (𝓝[≠] 0) (𝓝 1) := by
    have hcdf_top : Tendsto (cdf (gaussianReal 0 1)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun t ↦ 1 - gaussianQ t) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_gaussianQ_atTop
      rw [sub_zero] at h1
      exact h1.congr fun t ↦ by rw [gaussianQ_eq_one_sub_cdf]; ring
    exact hcdf_top.comp (tendsto_compScore_atTop_of_b_pos hb μ hS)
  have hcongr : (fun x ↦ cdf (gaussianReal 0 1) (compScore b μ S x)) =ᶠ[𝓝[≠] 0]
      compProb b μ S :=
    eventually_nhdsWithin_of_forall fun x hx ↦ (compProb_of_ne_zero b μ S hx).symm
  simpa [ContinuousWithinAt, compProb_zero, hb.le] using htend.congr' hcongr

/-- Global continuity of `compProb b μ S` on `ℝ^n` whenever `b ≠ 0` and `S.PosDef`. -/
theorem continuous_compProb_of_ne_zero {b : ℝ} (hb : b ≠ 0) {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    Continuous (compProb b μ S) := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x = 0
  · subst hx
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · rw [show compProb b μ S = fun y ↦ 1 - compProb (-b) (-μ) S y from
        funext (compProb_eq_one_sub_neg hb μ S)]
      exact continuousAt_const.sub (continuousAt_compProb_zero_of_b_pos (by linarith) (-μ) hS)
    · exact continuousAt_compProb_zero_of_b_pos hgt μ hS
  · exact continuousAt_compProb_of_ne_zero b μ hS hx

theorem continuous_gmmProb_of_b_ne_zero {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (hpos : AssumptionPosDef P) (hb : P.b ≠ 0) :
    Continuous (gmmProb P) := by
  rw [show gmmProb P = fun x ↦ ∑ k : Fin K,
      (P.weights.weights k : ℝ) * compProb P.b (P.mu k) (P.Sigma k) x from
    funext (gmmProb_def P)]
  exact continuous_sum_fin _ fun k ↦
    continuous_const.mul
      (continuous_compProb_of_ne_zero hb (P.mu k) ((assumptionPosDef_iff P).mp hpos k))

/-- Under `P.b = 0`, `θ ≤ 1`, and `AssumptionZeroInfeasible P θ`, `0 ∉ P.X`. -/
theorem zero_not_mem_X_of_assumptionZeroInfeasible {n K : ℕ}
    (P : GmmChanceConstrainedProblem n K) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hz : AssumptionZeroInfeasible P θ) (hb : P.b = 0) :
    (0 : EuclideanSpace ℝ (Fin n)) ∉ P.X := by
  intro hx0
  have hw_sum : ∑ k : Fin K, (P.weights.weights k : ℝ) = 1 := by
    exact_mod_cast P.weights.total_of_fintype
  have hp0 : gmmProb P 0 = 1 := by simp [gmmProb_def, compProb_zero, hb, hw_sum]
  have hmem : (0 : EuclideanSpace ℝ (Fin n)) ∈ feasibleSet P θ :=
    (mem_feasibleSet_iff P θ 0).mpr ⟨hx0, by linarith⟩
  obtain ⟨δ, hδ, hempty⟩ := (assumptionZeroInfeasible_iff P θ).mp hz hb
  have hmem_inter : (0 : EuclideanSpace ℝ (Fin n)) ∈
      feasibleSet P θ ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ :=
    ⟨hmem, Metric.mem_closedBall_self hδ.le⟩
  rw [hempty] at hmem_inter
  exact hmem_inter

theorem exists_pos_disjoint_closedBall_X_of_isClosed {n K : ℕ}
    (P : GmmChanceConstrainedProblem n K) (hX : IsClosed P.X) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hz : AssumptionZeroInfeasible P θ) (hb : P.b = 0) :
    ∃ δ > 0, P.X ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ = ∅ := by
  have hx0 := zero_not_mem_X_of_assumptionZeroInfeasible P hθ1 hz hb
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hX.isOpen_compl 0 hx0
  refine ⟨r / 2, half_pos hr, Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxX, hxball⟩ ↦ ?_⟩
  exact hball (Metric.closedBall_subset_ball (half_lt_self hr) hxball) hxX

theorem continuousOn_compProb_X {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (hpos : AssumptionPosDef P) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hz : AssumptionZeroInfeasible P θ) (k : Fin K) :
    ContinuousOn (compProb P.b (P.mu k) (P.Sigma k)) P.X := by
  have hSk : (P.Sigma k).PosDef := (assumptionPosDef_iff P).mp hpos k
  by_cases hb : P.b = 0
  · have hx0 := zero_not_mem_X_of_assumptionZeroInfeasible P hθ1 hz hb
    refine (continuousOn_compProb_compl_zero P.b (P.mu k) hSk).mono fun x hx ↦ ?_
    rintro rfl
    exact hx0 hx
  · exact (continuous_compProb_of_ne_zero hb (P.mu k) hSk).continuousOn

theorem continuousOn_gmmProb_X {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (hpos : AssumptionPosDef P) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hz : AssumptionZeroInfeasible P θ) :
    ContinuousOn (gmmProb P) P.X := by
  rw [show gmmProb P = fun x ↦ ∑ k : Fin K,
      (P.weights.weights k : ℝ) * compProb P.b (P.mu k) (P.Sigma k) x from
    funext (gmmProb_def P)]
  exact continuousOn_sum_fin _ fun k ↦
    continuousOn_const.mul (continuousOn_compProb_X P hpos hθ1 hz k)

/-- **Lemma 2(ii) (`lem:uniform-compactness`)**: continuity of each `compProb` component on
`feasibleSet P θ'` (and in particular on `feasibleSet P θ`). -/
theorem continuousOn_compProb_feasibleSet {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (hpos : AssumptionPosDef P) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hz : AssumptionZeroInfeasible P θ) (k : Fin K) (θ' : ℝ) :
    ContinuousOn (compProb P.b (P.mu k) (P.Sigma k)) (feasibleSet P θ') :=
  (continuousOn_compProb_X P hpos hθ1 hz k).mono fun _ hx ↦
    ((mem_feasibleSet_iff P θ' _).mp hx).1

/-- **Lemma 2(ii) (`lem:uniform-compactness`)**: continuity of `gmmProb P` on `feasibleSet P θ'`
(and in particular on `feasibleSet P θ`). -/
theorem continuousOn_gmmProb_feasibleSet {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (hpos : AssumptionPosDef P) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hz : AssumptionZeroInfeasible P θ) (θ' : ℝ) :
    ContinuousOn (gmmProb P) (feasibleSet P θ') :=
  (continuousOn_gmmProb_X P hpos hθ1 hz).mono fun _ hx ↦
    ((mem_feasibleSet_iff P θ' _).mp hx).1

theorem isClosed_feasibleSet {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (hX : IsClosed P.X) (hpos : AssumptionPosDef P) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hz : AssumptionZeroInfeasible P θ) (θ' : ℝ) :
    IsClosed (feasibleSet P θ') := by
  have hcont := continuousOn_gmmProb_X P hpos hθ1 hz
  rw [show feasibleSet P θ' = P.X ∩ gmmProb P ⁻¹' Set.Ici θ' by ext x; simp]
  exact hcont.preimage_isClosed_of_isClosed hX isClosed_Ici

theorem isCompact_feasibleSet {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (hX : IsCompact P.X) (hpos : AssumptionPosDef P) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hz : AssumptionZeroInfeasible P θ) (θ' : ℝ) :
    IsCompact (feasibleSet P θ') :=
  hX.of_isClosed_subset (isClosed_feasibleSet P hX.isClosed hpos hθ1 hz θ')
    fun _ hx ↦ ((mem_feasibleSet_iff P θ' _).mp hx).1

/-- **Lemma 2(iii) (`lem:uniform-compactness`)**: uniform compactness of `P(θ)` near `θ`. -/
theorem isUniformlyCompactNear_of_assumptions {n K : ℕ}
    (P : GmmChanceConstrainedProblem n K) (hX : IsCompact P.X)
    (hpos : AssumptionPosDef P) {θ ρ : ℝ}
    (hni : AssumptionNonemptyInterior P θ ρ)
    (hz : AssumptionZeroInfeasible P θ) (hθ1 : θ ≤ 1) :
    IsUniformlyCompactNear P θ := by
  obtain ⟨hρ, _⟩ := (assumptionNonemptyInterior_iff P θ ρ).mp hni
  rw [isUniformlyCompactNear_iff]
  refine ⟨ρ, hρ, ?_⟩
  have hunion : (⋃ θ' ∈ Set.Icc (θ - ρ) (θ + ρ), feasibleSet P θ') =
      feasibleSet P (θ - ρ) := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨θ', hθ', hx⟩
      exact feasibleSet_antitone P hθ'.1 hx
    · intro hx
      exact ⟨θ - ρ, ⟨le_rfl, by linarith⟩, hx⟩
  have hclosed : IsClosed (feasibleSet P (θ - ρ)) :=
    isClosed_feasibleSet P hX.isClosed hpos hθ1 hz (θ - ρ)
  rw [hunion, hclosed.closure_eq]
  exact isCompact_feasibleSet P hX hpos hθ1 hz (θ - ρ)

/-! ### 3. Gradient Formula and $C^1$ Regularity (Lemma 3) -/

theorem hasGradientAt_quadForm {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadForm S) ((2 : ℝ) • S.toEuclideanLin x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) S
  have hfun : quadForm S = fun y ↦ ⟪y, T y⟫_ℝ := by
    ext y; rw [quadForm_def, Matrix.toEuclideanCLM_apply]
  rw [hfun]
  have hf := (hasFDerivAt_id x).inner ℝ T.hasFDerivAt
  refine hf.congr_fderiv ?_
  ext h
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    id_eq, real_inner_smul_left]
  have hsymm : ⟪x, T h⟫_ℝ = ⟪h, T x⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left T x h, Matrix.adjoint_toEuclideanCLM,
      hS.isHermitian.eq, real_inner_comm]
  have hTx : T x = S.toEuclideanLin x := Matrix.toEuclideanCLM_apply S x
  rw [hsymm, hTx, real_inner_comm h (S.toEuclideanLin x)]
  ring

theorem hasGradientAt_quadStd_of_ne_zero {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasGradientAt (quadStd S) ((1 / quadStd S x) • S.toEuclideanLin x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hq : HasFDerivAt (quadForm S)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((2 : ℝ) • S.toEuclideanLin x)) x :=
    (hasGradientAt_quadForm hS x).hasFDerivAt
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * quadStd S x)) (quadForm S x) := by
    simpa [quadStd_def, one_div] using
      (Real.hasDerivAt_sqrt (quadForm_pos_of_posDef hS hx).ne')
  have hcomp := hsqrt.comp_hasFDerivAt x hq
  rw [show quadStd S = fun y ↦ Real.sqrt (quadForm S y) from funext (quadStd_def S)]
  refine hcomp.congr_fderiv ?_
  ext h
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply, smul_eq_mul, real_inner_smul_left]
  have hs_ne : quadStd S x ≠ 0 := (quadStd_pos_of_posDef hS hx).ne'
  rw [← quadStd_def S x]
  field_simp

theorem hasGradientAt_compScore_of_ne_zero (b : ℝ) {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasGradientAt (compScore b μ S)
      ((-(1 / quadStd S x)) • μ -
        ((b - ⟪μ, x⟫_ℝ) / (quadStd S x) ^ 3) • S.toEuclideanLin x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hnum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ b - ⟪μ, y⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (-μ)) x := by
    have hlin := (innerSL ℝ μ).hasFDerivAt (x := x)
    refine ((hasFDerivAt_const b x).sub hlin).congr_fderiv ?_
    ext h
    simp
  have hden := (hasGradientAt_quadStd_of_ne_zero hS hx).hasFDerivAt
  have hden_pos : 0 < quadStd S x := quadStd_pos_of_posDef hS hx
  have hinv := (hasDerivAt_inv hden_pos.ne').comp_hasFDerivAt x hden
  have hmul := hnum.mul hinv
  rw [show compScore b μ S = fun y ↦ (b - ⟪μ, y⟫_ℝ) * (quadStd S y)⁻¹ by
    ext y; rw [compScore_def, div_eq_mul_inv]]
  refine hmul.congr_fderiv ?_
  ext h
  simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply, smul_eq_mul,
    Function.comp_apply, inner_sub_left, real_inner_smul_left, inner_neg_left]
  have hs_ne : quadStd S x ≠ 0 := hden_pos.ne'
  field_simp
  ring

/-- **Lemma 3 (`prop:diff-Phi`, `eq:chain-rule`)** away from the origin: for any `b : ℝ`,
`S.PosDef`, and `x ≠ 0`, `compProb b μ S` has gradient `compProbGrad b μ S x` at `x`. -/
theorem hasGradientAt_compProb_of_ne_zero (b : ℝ) {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasGradientAt (compProb b μ S) (compProbGrad b μ S x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcdf : HasDerivAt (cdf (gaussianReal 0 1))
      (gaussianPDFReal 0 1 (compScore b μ S x)) (compScore b μ S x) :=
    TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero _
  have hcomp :=
    hcdf.comp_hasFDerivAt x (hasGradientAt_compScore_of_ne_zero b μ hS hx).hasFDerivAt
  have hev : (fun y ↦ cdf (gaussianReal 0 1) (compScore b μ S y)) =ᶠ[𝓝 x] compProb b μ S := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact (compProb_of_ne_zero b μ S hy).symm
  have hres := hcomp.congr_of_eventuallyEq hev.symm
  rw [compProbGrad_of_ne_zero b μ S hx]
  refine hres.congr_fderiv ?_
  ext h
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply, smul_eq_mul, real_inner_smul_left]

/-- **Lemma 3 (`prop:diff-Phi`)** on `ℝ^n \ {0}`: for any `b : ℝ` and `S.PosDef`, `compProb b μ S`
is `C^1` on `{0}ᶜ`. -/
theorem contDiffOn_compProb_compl_zero (b : ℝ) {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ContDiffOn ℝ 1 (compProb b μ S) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ) := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) S
  have hq : ContDiff ℝ 1 (quadForm S) := by
    have hfun : quadForm S = fun x ↦ ⟪x, T x⟫_ℝ := by
      ext x; rw [quadForm_def, Matrix.toEuclideanCLM_apply]
    rw [hfun]
    exact contDiff_id.inner ℝ T.contDiff
  have hs : ContDiffOn ℝ 1 (quadStd S) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ) := by
    rw [show quadStd S = fun x ↦ Real.sqrt (quadForm S x) from funext (quadStd_def S)]
    exact hq.contDiffOn.sqrt fun x hx ↦ (quadForm_pos_of_posDef hS hx).ne'
  have hnum : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ b - ⟪μ, x⟫_ℝ) :=
    contDiff_const.sub (innerSL ℝ μ).contDiff
  have hscore : ContDiffOn ℝ 1 (compScore b μ S) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ) :=
    hnum.contDiffOn.div hs fun x hx ↦ (quadStd_pos_of_posDef hS hx).ne'
  have hcdf : ContDiff ℝ 1 (cdf (gaussianReal 0 1)) :=
    TauCeti.Probability.contDiff_cdf_gaussianReal 0 (n := (1 : ℕ∞)) one_ne_zero
  refine (hcdf.comp_contDiffOn hscore).congr fun x hx ↦ ?_
  exact compProb_of_ne_zero b μ S hx

theorem contDiffAt_compProb_of_ne_zero (b : ℝ) {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (compProb b μ S) x :=
  (contDiffOn_compProb_compl_zero b μ hS).contDiffAt
    (isOpen_compl_singleton.mem_nhds hx)

private lemma continuousOn_compProbGrad_compl_zero (b : ℝ) {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ContinuousOn (compProbGrad b μ S) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ) := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) S
  have hq : Continuous (quadForm S) := by
    have hfun : quadForm S = fun x ↦ ⟪x, T x⟫_ℝ := by
      ext x; rw [quadForm_def, Matrix.toEuclideanCLM_apply]
    rw [hfun]
    exact continuous_id.inner T.continuous
  have hs : Continuous (quadStd S) := by
    rw [show quadStd S = fun x ↦ Real.sqrt (quadForm S x) from funext (quadStd_def S)]
    exact hq.sqrt
  have hscore : ContinuousOn (compScore b μ S) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ) :=
    (continuous_const.sub (continuous_const.inner continuous_id)).continuousOn.div
      hs.continuousOn fun x hx ↦ (quadStd_pos_of_posDef hS hx).ne'
  have hpdf : Continuous (gaussianPDFReal 0 1) :=
    (TauCeti.Probability.contDiff_gaussianPDFReal 0 1 (n := (1 : ℕ∞))).continuous
  have h1 : ContinuousOn (fun x ↦ gaussianPDFReal 0 1 (compScore b μ S x) •
      ((-(1 / quadStd S x)) • μ -
        ((b - ⟪μ, x⟫_ℝ) / (quadStd S x) ^ 3) • T x))
      ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ) := by
    refine (hpdf.comp_continuousOn hscore).fun_smul ?_
    refine ContinuousOn.sub ?_ ?_
    · refine ((continuousOn_const.div hs.continuousOn
        fun x hx ↦ (quadStd_pos_of_posDef hS hx).ne').neg).fun_smul continuousOn_const
    · refine ((continuous_const.sub (continuous_const.inner continuous_id)).continuousOn.div
        (hs.pow 3).continuousOn
        fun x hx ↦ pow_ne_zero 3 (quadStd_pos_of_posDef hS hx).ne').fun_smul
        T.continuous.continuousOn
  refine h1.congr fun x hx ↦ ?_
  dsimp only
  have hTx : T x = S.toEuclideanLin x := Matrix.toEuclideanCLM_apply S x
  rw [compProbGrad_of_ne_zero b μ S hx, hTx]

private lemma hasGradientAt_compProb_zero_of_b_pos {b : ℝ} (hb : 0 < b) {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    HasGradientAt (compProb b μ S) 0 0 := by
  rw [hasGradientAt_iff_hasFDerivAt, map_zero, hasFDerivAt_iff_tendsto]
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_quadStd_le_mul_norm S
  let r : ℝ := b / (2 * (‖μ‖ + 1))
  have hr_pos : 0 < r := by positivity
  let a : ℝ := b / (2 * C)
  have ha_pos : 0 < a := by positivity
  have hbound : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      ‖x - 0‖⁻¹ * ‖compProb b μ S x - compProb b μ S 0 - (0 : _ →L[ℝ] ℝ) (x - 0)‖ ≤
        ‖x‖ / a ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hr_pos] with x hx
    by_cases hne : x = 0
    · subst hne; simp
    · have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hne
      have hx_norm_lt : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hinner : |⟪μ, x⟫_ℝ| ≤ b / 2 := by
        calc |⟪μ, x⟫_ℝ| ≤ ‖μ‖ * ‖x‖ := abs_real_inner_le_norm μ x
          _ ≤ (‖μ‖ + 1) * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ ≤ (‖μ‖ + 1) * r := mul_le_mul_of_nonneg_left hx_norm_lt.le (by positivity)
          _ = b / 2 := by simp only [r]; field_simp
      have hnum : b / 2 ≤ b - ⟪μ, x⟫_ℝ := by linarith [(abs_le.mp hinner).2]
      have hstd_pos : 0 < quadStd S x := quadStd_pos_of_posDef hS hne
      have hscore_ge : a / ‖x‖ ≤ compScore b μ S x := by
        rw [compScore_def]
        calc a / ‖x‖ = (b / 2) / (C * ‖x‖) := by simp only [a]; field_simp
          _ ≤ (b - ⟪μ, x⟫_ℝ) / quadStd S x :=
            div_le_div₀ (by linarith) hnum hstd_pos (hC x)
      have hscore_pos : 0 < compScore b μ S x := lt_of_lt_of_le (by positivity) hscore_ge
      have hcomp_eq : compProb b μ S x - compProb b μ S 0 = -gaussianQ (compScore b μ S x) := by
        rw [compProb_of_ne_zero b μ S hne, compProb_zero,
          ite_eq_left_iff.mpr (fun h ↦ (h hb.le).elim), ← compScore_def,
          gaussianQ_eq_one_sub_cdf]
        ring
      have hq_lt : gaussianQ (compScore b μ S x) <
          (1 / 2) * Real.exp (-(compScore b μ S x) ^ 2 / 2) :=
        gaussianQ_lt_half_mul_exp_neg_sq_div_two hscore_pos
      have hexp_ge : (compScore b μ S x) ^ 2 / 2 ≤ Real.exp ((compScore b μ S x) ^ 2 / 2) := by
        linarith [Real.add_one_le_exp ((compScore b μ S x) ^ 2 / 2)]
      have hexp_inv : Real.exp (-(compScore b μ S x) ^ 2 / 2) ≤
          2 / (compScore b μ S x) ^ 2 := by
        rw [show -(compScore b μ S x) ^ 2 / 2 = -((compScore b μ S x) ^ 2 / 2) by ring,
          Real.exp_neg]
        have hpos_t2 : 0 < (compScore b μ S x) ^ 2 / 2 := by positivity
        rw [inv_eq_one_div, show 2 / (compScore b μ S x) ^ 2 =
          1 / ((compScore b μ S x) ^ 2 / 2) by ring]
        exact one_div_le_one_div_of_le hpos_t2 hexp_ge
      have hq_bound : gaussianQ (compScore b μ S x) ≤ 1 / (compScore b μ S x) ^ 2 :=
        hq_lt.le.trans <| (mul_le_mul_of_nonneg_left hexp_inv (by positivity)).trans_eq (by ring)
      have hsq_le : (a / ‖x‖) ^ 2 ≤ (compScore b μ S x) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hscore_ge 2
      have hinv_le : 1 / (compScore b μ S x) ^ 2 ≤ (‖x‖ / a) ^ 2 := by
        rw [show (‖x‖ / a) ^ 2 = 1 / (a / ‖x‖) ^ 2 by field_simp]
        exact one_div_le_one_div_of_le (by positivity) hsq_le
      simp only [sub_zero, zero_apply, Real.norm_eq_abs, hcomp_eq, abs_neg,
        abs_of_pos (gaussianQ_pos _)]
      calc ‖x‖⁻¹ * gaussianQ (compScore b μ S x)
          ≤ ‖x‖⁻¹ * (‖x‖ / a) ^ 2 :=
            mul_le_mul_of_nonneg_left (hq_bound.trans hinv_le) (by positivity)
        _ = ‖x‖ / a ^ 2 := by field_simp
  have htend_rhs : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ / a ^ 2) (𝓝 0) (𝓝 0) := by
    have h0 : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ / a ^ 2) =
        fun x ↦ (1 / a ^ 2) * ‖x‖ := by ext x; ring
    have h1 := (tendsto_const_nhds (x := 1 / a ^ 2)).mul
      (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin n)))
    simp only [norm_zero, mul_zero] at h1
    exact h0 ▸ h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (.of_forall fun x ↦ by positivity) hbound

private lemma tendsto_compProbGrad_zero_of_b_pos {b : ℝ} (hb : 0 < b) {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    Tendsto (compProbGrad b μ S) (𝓝 0) (𝓝 0) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_norm_le_quadStd hS
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_quadStd_le_mul_norm S
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) S
  let r : ℝ := min 1 (b / (2 * (‖μ‖ + 1)))
  have hr_pos : 0 < r := lt_min one_pos (by positivity)
  let a : ℝ := b / (2 * C)
  have ha_pos : 0 < a := by positivity
  let K0 : ℝ := ‖μ‖ / c + (3 * b / 2) * ‖T‖ / c ^ 3
  let M0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * (8 / a ^ 4) * K0
  have hM0_nn : 0 ≤ M0 := by positivity
  have hbound : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      ‖compProbGrad b μ S x‖ ≤ M0 * ‖x‖ ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hr_pos] with x hx
    by_cases hne : x = 0
    · subst hne; simp
    · have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hne
      have hx_norm_lt : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hx_le_1 : ‖x‖ ≤ 1 := (hx_norm_lt.le).trans (min_le_left _ _)
      have hx_le_b : ‖x‖ ≤ b / (2 * (‖μ‖ + 1)) := (hx_norm_lt.le).trans (min_le_right _ _)
      have hinner : |⟪μ, x⟫_ℝ| ≤ b / 2 := by
        calc |⟪μ, x⟫_ℝ| ≤ ‖μ‖ * ‖x‖ := abs_real_inner_le_norm μ x
          _ ≤ (‖μ‖ + 1) * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ ≤ (‖μ‖ + 1) * (b / (2 * (‖μ‖ + 1))) :=
            mul_le_mul_of_nonneg_left hx_le_b (by positivity)
          _ = b / 2 := by field_simp
      have hnum_ge : b / 2 ≤ b - ⟪μ, x⟫_ℝ := by linarith [(abs_le.mp hinner).2]
      have hnum_abs : |b - ⟪μ, x⟫_ℝ| ≤ 3 * b / 2 := by
        calc |b - ⟪μ, x⟫_ℝ| ≤ |b| + |⟪μ, x⟫_ℝ| := abs_sub _ _
          _ ≤ b + b / 2 := by rw [abs_of_pos hb]; linarith
          _ = 3 * b / 2 := by ring
      have hstd_ge : c * ‖x‖ ≤ quadStd S x := hc x
      have hstd_pos : 0 < quadStd S x := quadStd_pos_of_posDef hS hne
      have hscore_ge : a / ‖x‖ ≤ compScore b μ S x := by
        rw [compScore_def]
        calc a / ‖x‖ = (b / 2) / (C * ‖x‖) := by simp only [a]; field_simp
          _ ≤ (b - ⟪μ, x⟫_ℝ) / quadStd S x := div_le_div₀ (by linarith) hnum_ge hstd_pos (hC x)
      have hscore_pos : 0 < compScore b μ S x := lt_of_lt_of_le (by positivity) hscore_ge
      have hsum_exp : (compScore b μ S x) ^ 4 / 8 ≤
          Real.exp ((compScore b μ S x) ^ 2 / 2) := by
        have hnn : 0 ≤ (compScore b μ S x) ^ 2 / 2 := by positivity
        have hs := Real.sum_le_exp_of_nonneg hnn 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, Nat.factorial_one, pow_one,
          Nat.factorial_two, Nat.cast_ofNat] at hs
        have hsq : ((compScore b μ S x) ^ 2 / 2) ^ 2 / 2 = (compScore b μ S x) ^ 4 / 8 := by ring
        linarith [show 0 ≤ 1 + (compScore b μ S x) ^ 2 / 2 by positivity]
      have hexp_le : Real.exp (-(compScore b μ S x) ^ 2 / 2) ≤ 8 / (compScore b μ S x) ^ 4 := by
        rw [show -(compScore b μ S x) ^ 2 / 2 = -((compScore b μ S x) ^ 2 / 2) by ring,
          Real.exp_neg, inv_eq_one_div,
          show 8 / (compScore b μ S x) ^ 4 = 1 / ((compScore b μ S x) ^ 4 / 8) by ring]
        exact one_div_le_one_div_of_le (by positivity) hsum_exp
      have hpdf_le : gaussianPDFReal 0 1 (compScore b μ S x) ≤
          (Real.sqrt (2 * Real.pi))⁻¹ * (8 / a ^ 4) * ‖x‖ ^ 4 := by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one,
          show -((compScore b μ S x) ^ 2 / 2) = -(compScore b μ S x) ^ 2 / 2 by ring]
        have h4 : (a / ‖x‖) ^ 4 ≤ (compScore b μ S x) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hscore_ge 4
        have hinv4 : 8 / (compScore b μ S x) ^ 4 ≤ 8 * ‖x‖ ^ 4 / a ^ 4 := by
          rw [show 8 * ‖x‖ ^ 4 / a ^ 4 = 8 / (a / ‖x‖) ^ 4 by field_simp]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h4
        calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(compScore b μ S x) ^ 2 / 2)
            ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (8 * ‖x‖ ^ 4 / a ^ 4) :=
              mul_le_mul_of_nonneg_left (hexp_le.trans hinv4) (by positivity)
          _ = (Real.sqrt (2 * Real.pi))⁻¹ * (8 / a ^ 4) * ‖x‖ ^ 4 := by ring
      have hvec_le : ‖(-(1 / quadStd S x)) • μ -
          ((b - ⟪μ, x⟫_ℝ) / (quadStd S x) ^ 3) • S.toEuclideanLin x‖ ≤ K0 / ‖x‖ ^ 2 := by
        have ht1 : ‖(-(1 / quadStd S x)) • μ‖ ≤ (‖μ‖ / c) / ‖x‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
          have h1 : 1 / quadStd S x ≤ 1 / (c * ‖x‖) :=
            one_div_le_one_div_of_le (mul_pos hc_pos hx_norm_pos) hstd_ge
          have h2 : ‖x‖ ^ 2 ≤ ‖x‖ := by nlinarith [norm_nonneg x]
          have h3 : 1 / (c * ‖x‖) ≤ (1 / c) / ‖x‖ ^ 2 := by
            rw [div_le_div_iff₀ (mul_pos hc_pos hx_norm_pos) (pow_pos hx_norm_pos 2)]
            calc 1 * ‖x‖ ^ 2 = ‖x‖ ^ 2 := one_mul _
              _ ≤ ‖x‖ := h2
              _ = (1 / c) * (c * ‖x‖) := by field_simp
          calc (1 / quadStd S x) * ‖μ‖ ≤ ((1 / c) / ‖x‖ ^ 2) * ‖μ‖ :=
                mul_le_mul_of_nonneg_right (h1.trans h3) (norm_nonneg μ)
            _ = (‖μ‖ / c) / ‖x‖ ^ 2 := by ring
        have ht2 : ‖((b - ⟪μ, x⟫_ℝ) / (quadStd S x) ^ 3) • S.toEuclideanLin x‖ ≤
            ((3 * b / 2) * ‖T‖ / c ^ 3) / ‖x‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_div,
            abs_of_pos (pow_pos hstd_pos 3), ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) S x]
          have hs3 : (c * ‖x‖) ^ 3 ≤ (quadStd S x) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hstd_ge 3
          have hdiv3 : |b - ⟪μ, x⟫_ℝ| / (quadStd S x) ^ 3 ≤ (3 * b / 2) / (c * ‖x‖) ^ 3 :=
            div_le_div₀ (by positivity) hnum_abs (pow_pos (mul_pos hc_pos hx_norm_pos) 3) hs3
          calc (|b - ⟪μ, x⟫_ℝ| / (quadStd S x) ^ 3) * ‖T x‖
              ≤ ((3 * b / 2) / (c * ‖x‖) ^ 3) * (‖T‖ * ‖x‖) :=
                mul_le_mul hdiv3 (T.le_opNorm x) (norm_nonneg _) (by positivity)
            _ = ((3 * b / 2) * ‖T‖ / c ^ 3) / ‖x‖ ^ 2 := by field_simp
        calc ‖(-(1 / quadStd S x)) • μ -
              ((b - ⟪μ, x⟫_ℝ) / (quadStd S x) ^ 3) • S.toEuclideanLin x‖
            ≤ ‖(-(1 / quadStd S x)) • μ‖ +
                ‖((b - ⟪μ, x⟫_ℝ) / (quadStd S x) ^ 3) • S.toEuclideanLin x‖ := norm_sub_le _ _
          _ ≤ (‖μ‖ / c) / ‖x‖ ^ 2 + ((3 * b / 2) * ‖T‖ / c ^ 3) / ‖x‖ ^ 2 := add_le_add ht1 ht2
          _ = K0 / ‖x‖ ^ 2 := by simp only [K0]; ring
      rw [compProbGrad_of_ne_zero b μ S hne, norm_smul, Real.norm_eq_abs,
        abs_of_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero)]
      calc gaussianPDFReal 0 1 (compScore b μ S x) *
            ‖(-(1 / quadStd S x)) • μ -
              ((b - ⟪μ, x⟫_ℝ) / (quadStd S x) ^ 3) • S.toEuclideanLin x‖
          ≤ ((Real.sqrt (2 * Real.pi))⁻¹ * (8 / a ^ 4) * ‖x‖ ^ 4) * (K0 / ‖x‖ ^ 2) :=
            mul_le_mul hpdf_le hvec_le (norm_nonneg _) (by positivity)
        _ = M0 * ‖x‖ ^ 2 := by simp only [M0]; field_simp
  have htend_rhs : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ M0 * ‖x‖ ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M0)).mul
      ((continuous_norm.pow 2).tendsto (0 : EuclideanSpace ℝ (Fin n)))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (.of_forall fun _ ↦ norm_nonneg _) hbound

private lemma hasGradientAt_compProb_of_b_pos {b : ℝ} (hb : 0 < b) {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (compProb b μ S) (compProbGrad b μ S x) x := by
  by_cases hx : x = 0
  · subst hx
    simpa using hasGradientAt_compProb_zero_of_b_pos hb μ hS
  · exact hasGradientAt_compProb_of_ne_zero b μ hS hx

private lemma contDiff_compProb_of_b_pos {b : ℝ} (hb : 0 < b) {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ContDiff ℝ 1 (compProb b μ S) := by
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨fun x ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (compProbGrad b μ S x),
    ?_, fun x ↦ (hasGradientAt_compProb_of_b_pos hb μ hS x).hasFDerivAt⟩
  refine (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp ?_
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    simpa [ContinuousAt] using tendsto_compProbGrad_zero_of_b_pos hb μ hS
  · exact (continuousOn_compProbGrad_compl_zero b μ hS).continuousAt
      (isOpen_compl_singleton.mem_nhds hx)

/-- **Lemma 3 (`prop:diff-Phi`)** for `b ≠ 0`: `compProb b μ S` is `C^1` on all of `ℝ^n`. -/
theorem contDiff_compProb_of_b_ne_zero {b : ℝ} (hb : b ≠ 0) {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ContDiff ℝ 1 (compProb b μ S) := by
  rcases lt_or_gt_of_ne hb with hlt | hgt
  · have hfun : compProb b μ S = fun x ↦ 1 - compProb (-b) (-μ) S x :=
      funext (compProb_eq_one_sub_neg hb μ S)
    rw [hfun]
    exact contDiff_const.sub (contDiff_compProb_of_b_pos (neg_pos.mpr hlt) (-μ) hS)
  · exact contDiff_compProb_of_b_pos hgt μ hS

/-- **Lemma 3 (`prop:diff-Phi`, `eq:chain-rule`)** for `b ≠ 0`: `compProb b μ S` has gradient
`compProbGrad b μ S x` at every `x ∈ ℝ^n`. -/
theorem hasGradientAt_compProb_of_b_ne_zero {b : ℝ} (hb : b ≠ 0) {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (compProb b μ S) (compProbGrad b μ S x) x := by
  rcases lt_or_gt_of_ne hb with hlt | hgt
  · have hfun : compProb b μ S = fun y ↦ 1 - compProb (-b) (-μ) S y :=
      funext (compProb_eq_one_sub_neg hb μ S)
    rw [hfun, compProbGrad_neg_params b μ S x, hasGradientAt_iff_hasFDerivAt, map_neg]
    exact ((hasFDerivAt_const (1 : ℝ) x).sub
      (hasGradientAt_compProb_of_b_pos (neg_pos.mpr hlt) (-μ) hS x).hasFDerivAt).congr_fderiv
      (zero_sub _)
  · exact hasGradientAt_compProb_of_b_pos hgt μ hS x

/-- **Lemma 3 (`prop:diff-Phi`, `eq:chain-rule`)** for `gmmProb P` on `ℝ^n \ {0}`. -/
theorem hasGradientAt_gmmProb_of_ne_zero {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (hpos : AssumptionPosDef P) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasGradientAt (gmmProb P) (gmmProbGrad P x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, gmmProbGrad_def, map_sum]
  simp_rw [map_smul]
  rw [show gmmProb P = fun y ↦ ∑ k : Fin K,
      (P.weights.weights k : ℝ) * compProb P.b (P.mu k) (P.Sigma k) y from
    funext (gmmProb_def P)]
  refine hasFDerivAt_sum_fin _ _ x fun k ↦ ?_
  exact ((hasGradientAt_compProb_of_ne_zero P.b (P.mu k)
    ((assumptionPosDef_iff P).mp hpos k) hx).hasFDerivAt).const_mul (P.weights.weights k : ℝ)

theorem contDiffOn_gmmProb_compl_zero {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (hpos : AssumptionPosDef P) :
    ContDiffOn ℝ 1 (gmmProb P) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ) := by
  rw [show gmmProb P = fun y ↦ ∑ k : Fin K,
      (P.weights.weights k : ℝ) * compProb P.b (P.mu k) (P.Sigma k) y from
    funext (gmmProb_def P)]
  exact ContDiffOn.sum fun k _ ↦
    contDiffOn_const.mul
      (contDiffOn_compProb_compl_zero P.b (P.mu k) ((assumptionPosDef_iff P).mp hpos k))

theorem contDiffAt_gmmProb_of_ne_zero {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (hpos : AssumptionPosDef P) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (gmmProb P) x :=
  (contDiffOn_gmmProb_compl_zero P hpos).contDiffAt (isOpen_compl_singleton.mem_nhds hx)

theorem contDiff_gmmProb_of_b_ne_zero {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (hpos : AssumptionPosDef P) (hb : P.b ≠ 0) :
    ContDiff ℝ 1 (gmmProb P) := by
  rw [show gmmProb P = fun y ↦ ∑ k : Fin K,
      (P.weights.weights k : ℝ) * compProb P.b (P.mu k) (P.Sigma k) y from
    funext (gmmProb_def P)]
  exact ContDiff.sum fun k _ ↦
    contDiff_const.mul
      (contDiff_compProb_of_b_ne_zero hb (P.mu k) ((assumptionPosDef_iff P).mp hpos k))

theorem hasGradientAt_gmmProb_of_b_ne_zero {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (hpos : AssumptionPosDef P) (hb : P.b ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (gmmProb P) (gmmProbGrad P x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, gmmProbGrad_def, map_sum]
  simp_rw [map_smul]
  rw [show gmmProb P = fun y ↦ ∑ k : Fin K,
      (P.weights.weights k : ℝ) * compProb P.b (P.mu k) (P.Sigma k) y from
    funext (gmmProb_def P)]
  refine hasFDerivAt_sum_fin _ _ x fun k ↦ ?_
  exact ((hasGradientAt_compProb_of_b_ne_zero hb (P.mu k)
    ((assumptionPosDef_iff P).mp hpos k) x).hasFDerivAt).const_mul (P.weights.weights k : ℝ)

/-- Sharp repair of **Lemma 3 (`prop:diff-Phi`)** covering all `b : ℝ` (including `b = 0`): under
`AssumptionPosDef P`, `AssumptionZeroInfeasible P θ`, and `θ ≤ 1`, there exists an open
neighborhood `U` of `P.X` on which `gmmProb P` is `C^1` and has gradient `gmmProbGrad P x` at
every `x ∈ U`. -/
theorem exists_open_nhd_X_contDiffOn_gmmProb {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (hpos : AssumptionPosDef P) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hz : AssumptionZeroInfeasible P θ) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ P.X ⊆ U ∧ ContDiffOn ℝ 1 (gmmProb P) U ∧
        ∀ x ∈ U, HasGradientAt (gmmProb P) (gmmProbGrad P x) x := by
  by_cases hb : P.b = 0
  · have hx0 := zero_not_mem_X_of_assumptionZeroInfeasible P hθ1 hz hb
    refine ⟨{(0 : EuclideanSpace ℝ (Fin n))}ᶜ, isOpen_compl_singleton, fun x hx ↦ ?_,
      contDiffOn_gmmProb_compl_zero P hpos, fun x hx ↦ hasGradientAt_gmmProb_of_ne_zero P hpos hx⟩
    rintro rfl
    exact hx0 hx
  · exact ⟨Set.univ, isOpen_univ, Set.subset_univ _,
      (contDiff_gmmProb_of_b_ne_zero P hpos hb).contDiffOn,
      fun x _ ↦ hasGradientAt_gmmProb_of_b_ne_zero P hpos hb x⟩

/-- When `P.b = 0` and `P.X` is closed, `AssumptionZeroInfeasible` gives a positive separation
radius `δ > 0` such that `gmmProb P` is `C^1` on the open neighborhood `(closedBall 0 δ)ᶜ` of
`P.X`. -/
theorem exists_open_compl_closedBall_contDiffOn_gmmProb {n K : ℕ}
    (P : GmmChanceConstrainedProblem n K) (hX : IsClosed P.X) (hpos : AssumptionPosDef P)
    {θ : ℝ} (hθ1 : θ ≤ 1) (hz : AssumptionZeroInfeasible P θ) (hb : P.b = 0) :
    ∃ δ > 0, P.X ⊆ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ)ᶜ ∧
      ContDiffOn ℝ 1 (gmmProb P) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ)ᶜ ∧
      ∀ x ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ)ᶜ,
        HasGradientAt (gmmProb P) (gmmProbGrad P x) x := by
  obtain ⟨δ, hδ, hempty⟩ := exists_pos_disjoint_closedBall_X_of_isClosed P hX hθ1 hz hb
  have hsub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ)ᶜ ⊆
      ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) := by
    intro x hx h0
    subst h0
    exact hx (Metric.mem_closedBall_self hδ.le)
  refine ⟨δ, hδ, fun x hxX hxball ↦ ?_, (contDiffOn_gmmProb_compl_zero P hpos).mono hsub,
    fun x hx ↦ hasGradientAt_gmmProb_of_ne_zero P hpos (hsub hx)⟩
  have hmem : x ∈ P.X ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ := ⟨hxX, hxball⟩
  rw [hempty] at hmem
  exact hmem

theorem contDiffAt_gmmProb_of_mem_X {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (hpos : AssumptionPosDef P) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hz : AssumptionZeroInfeasible P θ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.X) :
    ContDiffAt ℝ 1 (gmmProb P) x := by
  obtain ⟨U, hU_open, hXU, hcd, _⟩ := exists_open_nhd_X_contDiffOn_gmmProb P hpos hθ1 hz
  exact hcd.contDiffAt (hU_open.mem_nhds (hXU hx))

theorem hasGradientAt_gmmProb_of_mem_X {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (hpos : AssumptionPosDef P) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hz : AssumptionZeroInfeasible P θ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.X) :
    HasGradientAt (gmmProb P) (gmmProbGrad P x) x := by
  obtain ⟨U, _, hXU, _, hgrad⟩ := exists_open_nhd_X_contDiffOn_gmmProb P hpos hθ1 hz
  exact hgrad x (hXU hx)

/-! ### 4. Errata Counterexample for Lemma 3 at `b = 0` -/

/-- Case-1 counterexample to Lemma 3 (`prop:diff-Phi`): when `b = 0`, all standing assumptions
(positive definiteness, nonempty interior on `[θ - ρ, θ + ρ]`, `AssumptionZeroInfeasible`,
compact `X`, and `AssumptionLICQ`) can hold simultaneously while `compProb` and `gmmProb` fail
to be continuous or differentiable at `0`. -/
theorem lemma3_b_zero_discontinuous_at_zero_counterexample :
    ∃ (P : GmmChanceConstrainedProblem 1 1) (D : PolyhedralDomain 1 0 2) (θ ρ : ℝ),
      P.b = 0 ∧ 0 < θ ∧ θ < 1 ∧ AssumptionPosDef P ∧
      AssumptionNonemptyInterior P θ ρ ∧ AssumptionZeroInfeasible P θ ∧
      IsCompact P.X ∧ AssumptionLICQ P D θ ∧
      ¬ ContinuousAt (compProb P.b (P.mu 0) (P.Sigma 0)) 0 ∧
      ¬ DifferentiableAt ℝ (compProb P.b (P.mu 0) (P.Sigma 0)) 0 ∧
      ¬ ContinuousAt (gmmProb P) 0 ∧
      ¬ DifferentiableAt ℝ (gmmProb P) 0 := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let X0 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall e0 (1 / 2)
  let w0 : StdSimplex ℝ≥0 (Fin 1) := StdSimplex.single 0
  let P : GmmChanceConstrainedProblem 1 1 :=
    { X := X0
      c := e0
      b := 0
      weights := w0
      mu := fun _ ↦ (-2 : ℝ) • e0
      Sigma := fun _ ↦ 1 }
  let D : PolyhedralDomain 1 0 2 :=
    { H := 0
      h := 0
      A := Matrix.of ![![1], ![-1]]
      d := ![1 / 2, -(3 / 2)] }
  have he0_apply : e0 0 = 1 := by
    rw [show e0 = PiLp.single 2 (0 : Fin 1) (1 : ℝ) from rfl, PiLp.single_apply]; simp
  have hnorm_fin1 : ∀ y : EuclideanSpace ℝ (Fin 1), ‖y‖ = |y 0| := fun y ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
  have he0_inner : ∀ y : EuclideanSpace ℝ (Fin 1), (innerSL ℝ e0) y = y 0 := fun y ↦ by
    rw [innerSL_apply_apply, show e0 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) from rfl,
      EuclideanSpace.inner_single_left, map_one, one_mul]
  have hAx0 : ∀ x : EuclideanSpace ℝ (Fin 1), D.A.toEuclideanLin x 0 = x 0 := fun x ↦ by
    change (D.A *ᵥ x.ofLp) 0 = x 0; simp [D, Matrix.mulVec, dotProduct]
  have hAx1 : ∀ x : EuclideanSpace ℝ (Fin 1), D.A.toEuclideanLin x 1 = -x 0 := fun x ↦ by
    change (D.A *ᵥ x.ofLp) 1 = -x 0; simp [D, Matrix.mulVec, dotProduct]
  have hXD : P.X = D.toSet := by
    ext x
    simp only [P, X0, D, PolyhedralDomain.mem_toSet_iff, PolyhedralDomain.mem_iff,
      Metric.mem_closedBall, dist_eq_norm, IsEmpty.forall_iff, true_and]
    rw [hnorm_fin1 (x - e0), show (x - e0) 0 = x 0 - 1 by rw [PiLp.sub_apply, he0_apply], abs_le]
    constructor
    · rintro ⟨hl, hu⟩ j
      fin_cases j
      · change D.d 0 ≤ D.A.toEuclideanLin x 0; rw [hAx0]; dsimp [D]; linarith
      · change D.d 1 ≤ D.A.toEuclideanLin x 1; rw [hAx1]; dsimp [D]; linarith
    · intro h
      have h0 := h 0; have h1 := h 1
      rw [hAx0] at h0; rw [hAx1] at h1; dsimp [D] at h0 h1
      constructor <;> linarith
  have hcdf_gt : (3 / 4 : ℝ) < cdf (gaussianReal 0 1) 2 := by
    rw [← sub_pos, show cdf (gaussianReal 0 1) 2 - 3 / 4 = 1 / 4 - gaussianQ 2 by
      rw [gaussianQ_eq_one_sub_cdf]; ring]
    have hq_lt := gaussianQ_lt_half_mul_exp_neg_sq_div_two (x := (2 : ℝ)) two_pos
    have hexp_ge : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hexp_le : Real.exp (-(2 : ℝ) ^ 2 / 2) ≤ 1 / 3 := by
      rw [show -(2 : ℝ) ^ 2 / 2 = -2 by norm_num, Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hexp_ge
    linarith
  have hcomp_pos : ∀ {x : EuclideanSpace ℝ (Fin 1)}, 0 < x 0 →
      compProb P.b (P.mu 0) (P.Sigma 0) x = cdf (gaussianReal 0 1) 2 := by
    intro x hxpos
    have hxne : x ≠ 0 := fun h ↦ by simp [h] at hxpos
    rw [compProb_of_ne_zero _ _ _ hxne]
    have hinner : ⟪P.mu 0, x⟫_ℝ = -2 * x 0 := by
      simp only [P, inner_smul_left]
      rw [show e0 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) from rfl,
        EuclideanSpace.inner_single_left]
      simp
    have hstd : quadStd (P.Sigma 0) x = x 0 := by
      rw [quadStd_def, quadForm_def]
      have hqf : ⟪x, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x⟫_ℝ = x 0 ^ 2 := by
        rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
          real_inner_self_eq_norm_sq, hnorm_fin1 x, sq_abs]
      simp only [P, hqf, Real.sqrt_sq hxpos.le]
    have harg : (P.b - ⟪P.mu 0, x⟫_ℝ) / quadStd (P.Sigma 0) x = 2 := by
      rw [hinner, hstd]; dsimp [P]; field_simp [hxpos.ne']; ring
    rw [harg]
  have hgmm_X : ∀ x ∈ P.X, gmmProb P x = cdf (gaussianReal 0 1) 2 := by
    intro x hx
    have hxmem : D.mem x := (PolyhedralDomain.mem_toSet_iff D x).mp (hXD ▸ hx)
    have hx0 : (1 / 2 : ℝ) ≤ x 0 := by
      have h0 := ((PolyhedralDomain.mem_iff D x).mp hxmem).2 0
      rw [hAx0] at h0; exact h0
    have hcp := hcomp_pos (by linarith)
    rw [gmmProb_def, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    have hw0 : (P.weights.weights 0 : ℝ) = 1 := by simp [P, w0]
    dsimp [P] at hw0 hcp ⊢; rw [hw0, one_mul, hcp]
  have hpos_def : AssumptionPosDef P := (assumptionPosDef_iff P).mpr fun k ↦ by
    fin_cases k; exact Matrix.PosDef.one
  have hni : AssumptionNonemptyInterior P (1 / 2) (1 / 4) := by
    rw [assumptionNonemptyInterior_iff]
    refine ⟨by norm_num, fun θ' hθ' ↦ ⟨e0, (mem_feasibleSet_iff P θ' e0).mpr ⟨?_, ?_⟩⟩⟩
    · simp [P, X0, Metric.mem_closedBall]
    · rw [hgmm_X e0 (by simp [P, X0, Metric.mem_closedBall])]; linarith [hθ'.2]
  have hz : AssumptionZeroInfeasible P (1 / 2) := by
    rw [assumptionZeroInfeasible_iff]; intro _
    refine ⟨1 / 4, by norm_num, Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxfeas, hxball⟩ ↦ ?_⟩
    have hxX : x ∈ P.X := ((mem_feasibleSet_iff P (1 / 2) x).mp hxfeas).1
    have hx0 : (1 / 2 : ℝ) ≤ x 0 := by
      have h0 := ((PolyhedralDomain.mem_iff D x).mp
        ((PolyhedralDomain.mem_toSet_iff D x).mp (hXD ▸ hxX))).2 0
      rw [hAx0] at h0; exact h0
    have hxn : ‖x‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hxball
    rw [hnorm_fin1 x, abs_of_nonneg (by linarith)] at hxn; linarith
  have hcompact : IsCompact P.X := isCompact_closedBall _ _
  have hlicq : AssumptionLICQ P D (1 / 2) := by
    rw [assumptionLICQ_def]; refine ⟨hXD, fun x hx _ ↦ ?_⟩
    have hxX : x ∈ P.X := ((mem_feasibleSet_iff P (1 / 2) x).mp hx).1
    have hgmm_gt : (1 / 2 : ℝ) < gmmProb P x := by rw [hgmm_X x hxX]; linarith
    have hsub_empty : IsEmpty {_u : Unit // gmmProb P x - (1 / 2 : ℝ) = 0} :=
      ⟨fun ⟨_, hu⟩ ↦ by linarith⟩
    have hineq_sub : Subsingleton {j : Fin 2 // D.A.toEuclideanLin x j - D.d j = 0} := by
      refine ⟨fun ⟨j1, hj1⟩ ⟨j2, hj2⟩ ↦ Subtype.ext ?_⟩
      fin_cases j1 <;> fin_cases j2
      · rfl
      · change D.A.toEuclideanLin x 0 - D.d 0 = 0 at hj1
        change D.A.toEuclideanLin x 1 - D.d 1 = 0 at hj2
        rw [hAx0] at hj1; rw [hAx1] at hj2; dsimp [D] at hj1 hj2; linarith
      · change D.A.toEuclideanLin x 1 - D.d 1 = 0 at hj1
        change D.A.toEuclideanLin x 0 - D.d 0 = 0 at hj2
        rw [hAx1] at hj1; rw [hAx0] at hj2; dsimp [D] at hj1 hj2; linarith
      · rfl
    rw [hasPolyhedralChanceLICQ_def, Fintype.linearIndependent_iff]; intro g hg i
    rcases i with i0 | (j | u)
    · exact i0.elim0
    · have hnonzero : (fderiv ℝ (fun y ↦ D.A.toEuclideanLin y j.1 - D.d j.1) x) ≠ 0 := by
        intro h0
        have hev := congr_arg (fun T : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ ↦ T e0) h0
        rcases j with ⟨j1, _⟩
        fin_cases j1
        · have hL : (fun y ↦ D.A.toEuclideanLin y 0 - D.d 0) =
              fun y ↦ (innerSL ℝ e0) y - D.d 0 := funext fun y ↦ by rw [hAx0, he0_inner]
          have hf : HasFDerivAt (fun y ↦ (innerSL ℝ e0) y - D.d 0) (innerSL ℝ e0 - 0) x :=
            ((innerSL ℝ e0).hasFDerivAt (x := x)).sub (hasFDerivAt_const (D.d 0) x)
          change fderiv ℝ (fun y ↦ D.A.toEuclideanLin y 0 - D.d 0) x e0 = 0 at hev
          rw [hL, hf.fderiv, sub_zero, he0_inner, he0_apply] at hev
          exact one_ne_zero hev
        · have hL : (fun y ↦ D.A.toEuclideanLin y 1 - D.d 1) =
              fun y ↦ (-innerSL ℝ e0) y - D.d 1 := funext fun y ↦ by
            rw [hAx1, neg_apply, he0_inner]
          have hf : HasFDerivAt (fun y ↦ (-innerSL ℝ e0) y - D.d 1) (-innerSL ℝ e0 - 0) x :=
            ((-innerSL ℝ e0).hasFDerivAt (x := x)).sub (hasFDerivAt_const (D.d 1) x)
          change fderiv ℝ (fun y ↦ D.A.toEuclideanLin y 1 - D.d 1) x e0 = 0 at hev
          rw [hL, hf.fderiv, sub_zero, neg_apply, he0_inner, he0_apply] at hev
          norm_num at hev
      have hsum_single :
          ∑ k, g k • Sum.elim
            (fun i : Fin 0 ↦ fderiv ℝ (fun y ↦ D.H.toEuclideanLin y i - D.h i) x)
            (Sum.elim
              (fun j' : {j' : Fin 2 // D.A.toEuclideanLin x j' - D.d j' = 0} ↦
                fderiv ℝ (fun y ↦ D.A.toEuclideanLin y j'.1 - D.d j'.1) x)
              (fun _ : {_u : Unit // gmmProb P x - (1 / 2 : ℝ) = 0} ↦
                fderiv ℝ (fun y ↦ gmmProb P y - (1 / 2 : ℝ)) x)) k =
            g (Sum.inr (Sum.inl j)) •
              fderiv ℝ (fun y ↦ D.A.toEuclideanLin y j.1 - D.d j.1) x := by
        refine Finset.sum_eq_single (Sum.inr (Sum.inl j)) ?_
          (fun h ↦ (h (Finset.mem_univ _)).elim)
        intro k _ hk
        rcases k with k0 | (k1 | k2)
        · exact k0.elim0
        · exfalso; exact hk (congr_arg (Sum.inr ∘ Sum.inl) (hineq_sub.elim k1 j))
        · exact hsub_empty.elim k2
      rw [hsum_single] at hg
      exact (smul_eq_zero.mp hg).resolve_right hnonzero
    · exact hsub_empty.elim u
  have hnot_cont : ¬ ContinuousAt (compProb P.b (P.mu 0) (P.Sigma 0)) 0 := by
    intro hcont
    have hsm : Continuous (fun t : ℝ ↦ t • e0) := continuous_id.smul continuous_const
    have ht0 : Tendsto (fun t : ℝ ↦ t • e0) (𝓝 (0 : ℝ))
        (𝓝 (0 : EuclideanSpace ℝ (Fin 1))) := by
      simpa using hsm.tendsto (0 : ℝ)
    have htend : Tendsto (fun t : ℝ ↦ compProb P.b (P.mu 0) (P.Sigma 0) (t • e0))
        (𝓝[>] (0 : ℝ)) (𝓝 (compProb P.b (P.mu 0) (P.Sigma 0) 0)) :=
      (hcont.tendsto.comp ht0).mono_left nhdsWithin_le_nhds
    have hconst : ∀ t ∈ Set.Ioi (0 : ℝ),
        compProb P.b (P.mu 0) (P.Sigma 0) (t • e0) = cdf (gaussianReal 0 1) 2 := fun t ht ↦ by
      apply hcomp_pos; rw [PiLp.smul_apply, smul_eq_mul, he0_apply, mul_one]; exact ht
    have hev : (fun t : ℝ ↦ compProb P.b (P.mu 0) (P.Sigma 0) (t • e0)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun _ ↦ cdf (gaussianReal 0 1) 2 := eventually_nhdsWithin_of_forall hconst
    have hlim_eq : cdf (gaussianReal 0 1) 2 = compProb P.b (P.mu 0) (P.Sigma 0) 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) htend
    have h0_eq : compProb P.b (P.mu 0) (P.Sigma 0) 0 = 1 := by rw [compProb_zero]; simp [P]
    have hlt_one := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 2
    linarith
  have hnot_diff : ¬ DifferentiableAt ℝ (compProb P.b (P.mu 0) (P.Sigma 0)) 0 :=
    fun hd ↦ hnot_cont hd.continuousAt
  have hgmm_eq : gmmProb P = compProb P.b (P.mu 0) (P.Sigma 0) := by
    ext x; rw [gmmProb_def, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    have hw0 : (P.weights.weights 0 : ℝ) = 1 := by simp [P, w0]
    dsimp [P] at hw0 ⊢; rw [hw0, one_mul]
  refine ⟨P, D, 1 / 2, 1 / 4, rfl, by norm_num, by norm_num, hpos_def, hni, hz, hcompact, hlicq,
    hnot_cont, hnot_diff, ?_, ?_⟩
  · simpa [hgmm_eq] using hnot_cont
  · simpa [hgmm_eq] using hnot_diff

end Papers.arxiv_2511_16960
