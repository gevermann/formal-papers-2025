module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natasha S. Sharma, Giordano Tierra,
   "Unconditionally Energy Stable Second-Order Numerical Scheme for a Microemulsion Model",
   arXiv:2503.23516v1, https://arxiv.org/abs/2503.23516v1, DOI: https://doi.org/10.1137/24m168060x.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23516.IterativeUniqueness

/-!
# Iterative Scheme Solvability and Non-Vacuity Witnesses

This module formalizes the finite-dimensional linear operator reduction and repaired existence and
uniqueness (`\label{lem:iterativealgorithm}` and Remark 3) for the Picard-type linear iterative
solver `SolvesIterativeStep`, together with concrete non-vacuity, `g₀ = 0` (Remark 3), and
boundary-equality witnesses on `unitBox1D`, under standard Lean axioms.

## Main declarations

All public declarations below live in `namespace Papers.«arxiv-2503.23516»`:
- **Repaired existence & uniqueness for the iterative solver**:
  `existsUnique_iterative_step`, `existsUnique_iterative_step_convex`,
  `existsUnique_iterative_step_g0_zero`.
- **Non-vacuity and separation witnesses on `unitBox1D`**:
  `iterativeDiff_zero_and_fail_witness`, `iterative_solvable_g0_zero_witness`,
  `iterative_solvable_boundary_dt_witness`.

## Source correspondence

`ME_GTCNSS.tex` (`arXiv:2503.23516`):
- **Section 3.3 (`\label{eq:iterativealgorithm}`, lines 886--917; Lemma 3.6
  `\label{lem:iterativealgorithm}`, lines 935--1077; `\label{eq:iterativealgorithmproof}`,
  lines 950--970; Remark 3, lines 1079--1081)**:
  `existsUnique_iterative_step`, `existsUnique_iterative_step_convex`,
  `existsUnique_iterative_step_g0_zero`, `iterativeDiff_zero_and_fail_witness`,
  `iterative_solvable_g0_zero_witness`, `iterative_solvable_boundary_dt_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Sobolev.PoincareQuotient TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2503_23516

/-! ### Repaired Lemma 3.6 & Remark 3: Existence and uniqueness on finite-dimensional spaces -/

section IterativeExistence

section LinearOperators

variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [OpensMeasurableSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}

section Projections

variable (Phi_h M_h Sigma_h : Type*)
  [AddCommGroup Phi_h] [Module ℝ Phi_h]
  [AddCommGroup M_h] [Module ℝ M_h]
  [AddCommGroup Sigma_h] [Module ℝ Sigma_h]

private def projPhi : WithLp 2 (Phi_h × WithLp 2 (M_h × Sigma_h)) →ₗ[ℝ] Phi_h :=
  (LinearMap.fst ℝ Phi_h (WithLp 2 (M_h × Sigma_h))).comp
    (WithLp.linearEquiv 2 ℝ (Phi_h × WithLp 2 (M_h × Sigma_h))).toLinearMap

private def projM : WithLp 2 (Phi_h × WithLp 2 (M_h × Sigma_h)) →ₗ[ℝ] M_h :=
  (LinearMap.fst ℝ M_h Sigma_h).comp
    ((WithLp.linearEquiv 2 ℝ (M_h × Sigma_h)).toLinearMap.comp
      ((LinearMap.snd ℝ Phi_h (WithLp 2 (M_h × Sigma_h))).comp
        (WithLp.linearEquiv 2 ℝ (Phi_h × WithLp 2 (M_h × Sigma_h))).toLinearMap))

private def projSigma : WithLp 2 (Phi_h × WithLp 2 (M_h × Sigma_h)) →ₗ[ℝ] Sigma_h :=
  (LinearMap.snd ℝ M_h Sigma_h).comp
    ((WithLp.linearEquiv 2 ℝ (M_h × Sigma_h)).toLinearMap.comp
      ((LinearMap.snd ℝ Phi_h (WithLp 2 (M_h × Sigma_h))).comp
        (WithLp.linearEquiv 2 ℝ (Phi_h × WithLp 2 (M_h × Sigma_h))).toLinearMap))

private lemma projPhi_apply (x : WithLp 2 (Phi_h × WithLp 2 (M_h × Sigma_h))) :
    projPhi Phi_h M_h Sigma_h x = x.fst := rfl

private lemma projM_apply (x : WithLp 2 (Phi_h × WithLp 2 (M_h × Sigma_h))) :
    projM Phi_h M_h Sigma_h x = x.snd.fst := rfl

private lemma projSigma_apply (x : WithLp 2 (Phi_h × WithLp 2 (M_h × Sigma_h))) :
    projSigma Phi_h M_h Sigma_h x = x.snd.snd := rfl

end Projections

private def iterDiffBilinForm (g2 g0 lam M dt : ℝ)
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n φ_l : Phi_h) :
    WithLp 2 (Phi_h × WithLp 2 (M_h × Sigma_h)) →ₗ[ℝ]
      WithLp 2 (Phi_h × WithLp 2 (M_h × Sigma_h)) →ₗ[ℝ] ℝ :=
  let pP := projPhi Phi_h M_h Sigma_h
  let pM := projM Phi_h M_h Sigma_h
  let pS := projSigma Phi_h M_h Sigma_h
  (1 / dt) • (l2InnerBilin Phi_h M_h).compl₁₂ pP pM +
  (M / 2) • (l2GradInnerBilin M_h M_h).compl₁₂ pM pM +
  (g2 / 4) • (iterValBilin hPhi φ_n φ_l).compl₁₂ pP pP +
  (1 / 4 : ℝ) • (iterGradBilin g2 g0 hPhi φ_n φ_l).compl₁₂ pP pP +
  (lam / 2) • (l2GradInnerBilin Sigma_h Phi_h).compl₁₂ pS pP -
  (1 / 2 : ℝ) • (l2InnerBilin M_h Phi_h).compl₁₂ pM pP +
  (l2InnerBilin Sigma_h Sigma_h).compl₁₂ pS pS -
  (l2GradInnerBilin Phi_h Sigma_h).compl₁₂ pP pS

private lemma iterDiffBilinForm_apply (g2 g0 lam M dt : ℝ)
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n φ_l : Phi_h) (x y : WithLp 2 (Phi_h × WithLp 2 (M_h × Sigma_h))) :
    iterDiffBilinForm g2 g0 lam M dt hPhi φ_n φ_l x y =
      ((1 / dt) * l2Inner (x.fst : W1p mu Omega 2) y.snd.fst +
        (M / 2) * l2GradInner (x.snd.fst : W1p mu Omega 2) y.snd.fst) +
      ((g2 / 4) * iterValPairing (φ_l : W1p mu Omega 2) φ_n x.fst y.fst +
        (1 / 4 : ℝ) * iterGradPairing g2 g0 (φ_l : W1p mu Omega 2) φ_n x.fst y.fst +
        (lam / 2) * l2GradInner (x.snd.snd : W1p mu Omega 2) y.fst -
        (1 / 2 : ℝ) * l2Inner (x.snd.fst : W1p mu Omega 2) y.fst) +
      (l2Inner (x.snd.snd : W1p mu Omega 2) y.snd.snd -
        l2GradInner (x.fst : W1p mu Omega 2) y.snd.snd) := by
  simp only [iterDiffBilinForm, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.compl₁₂_apply, smul_eq_mul,
    l2InnerBilin_apply, l2GradInnerBilin_apply, iterValBilin_apply, iterGradBilin_apply,
    projPhi_apply, projM_apply, projSigma_apply]
  ring

private lemma iterDiffBilinForm_eval_mu (g2 g0 lam M dt : ℝ)
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n φ_l : Phi_h) (x : WithLp 2 (Phi_h × WithLp 2 (M_h × Sigma_h))) (μbar : M_h) :
    iterDiffBilinForm g2 g0 lam M dt hPhi φ_n φ_l x
        (WithLp.toLp 2 (0, WithLp.toLp 2 (μbar, 0))) =
      (1 / dt) * l2Inner (x.fst : W1p mu Omega 2) μbar +
        (M / 2) * l2GradInner (x.snd.fst : W1p mu Omega 2) μbar := by
  rw [iterDiffBilinForm_apply]; simp only [WithLp.toLp_fst, WithLp.toLp_snd,
    ZeroMemClass.coe_zero, l2Inner_zero_right, l2GradInner_zero_right,
    iterValPairing_zero_right, iterGradPairing_zero_right, mul_zero, add_zero, sub_zero]

private lemma iterDiffBilinForm_eval_phi (g2 g0 lam M dt : ℝ)
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n φ_l : Phi_h) (x : WithLp 2 (Phi_h × WithLp 2 (M_h × Sigma_h))) (φbar : Phi_h) :
    iterDiffBilinForm g2 g0 lam M dt hPhi φ_n φ_l x
        (WithLp.toLp 2 (φbar, WithLp.toLp 2 (0, 0))) =
      (g2 / 4) * iterValPairing (φ_l : W1p mu Omega 2) φ_n x.fst φbar +
        (1 / 4 : ℝ) * iterGradPairing g2 g0 (φ_l : W1p mu Omega 2) φ_n x.fst φbar +
        (lam / 2) * l2GradInner (x.snd.snd : W1p mu Omega 2) φbar -
        (1 / 2 : ℝ) * l2Inner (x.snd.fst : W1p mu Omega 2) φbar := by
  rw [iterDiffBilinForm_apply]; simp only [WithLp.toLp_fst, WithLp.toLp_snd,
    ZeroMemClass.coe_zero, l2Inner_zero_right, l2GradInner_zero_right,
    mul_zero, add_zero, zero_add, sub_zero]

private lemma iterDiffBilinForm_eval_sigma (g2 g0 lam M dt : ℝ)
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n φ_l : Phi_h) (x : WithLp 2 (Phi_h × WithLp 2 (M_h × Sigma_h))) (σbar : Sigma_h) :
    iterDiffBilinForm g2 g0 lam M dt hPhi φ_n φ_l x
        (WithLp.toLp 2 (0, WithLp.toLp 2 (0, σbar))) =
      l2Inner (x.snd.snd : W1p mu Omega 2) σbar -
        l2GradInner (x.fst : W1p mu Omega 2) σbar := by
  rw [iterDiffBilinForm_apply]; simp only [WithLp.toLp_fst, WithLp.toLp_snd,
    ZeroMemClass.coe_zero, l2Inner_zero_right, l2GradInner_zero_right,
    iterValPairing_zero_right, iterGradPairing_zero_right, mul_zero, add_zero, zero_add, sub_zero]

private lemma iterDiffBilinForm_eq_zero_mp (g2 g0 lam M dt : ℝ)
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n φ_l : Phi_h) (x : WithLp 2 (Phi_h × WithLp 2 (M_h × Sigma_h)))
    (hall : ∀ y : WithLp 2 (Phi_h × WithLp 2 (M_h × Sigma_h)),
      iterDiffBilinForm g2 g0 lam M dt hPhi φ_n φ_l x y = 0) :
    SolvesIterativeDiff g2 g0 lam M dt Phi_h M_h Sigma_h
      φ_n φ_l x.fst x.snd.fst x.snd.snd :=
  (solvesIterativeDiff_iff_pairing g2 g0 lam M dt Phi_h M_h Sigma_h
    φ_n φ_l x.fst x.snd.fst x.snd.snd).mpr
    ⟨fun μbar ↦ (iterDiffBilinForm_eval_mu g2 g0 lam M dt hPhi φ_n φ_l x μbar).symm.trans
        (hall _),
      fun φbar ↦ (iterDiffBilinForm_eval_phi g2 g0 lam M dt hPhi φ_n φ_l x φbar).symm.trans
        (hall _),
      fun σbar ↦ (iterDiffBilinForm_eval_sigma g2 g0 lam M dt hPhi φ_n φ_l x σbar).symm.trans
        (hall _)⟩

private lemma iterDiffBilinForm_eq_zero_mpr (g2 g0 lam M dt : ℝ)
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n φ_l : Phi_h) (x : WithLp 2 (Phi_h × WithLp 2 (M_h × Sigma_h)))
    (hdiff : SolvesIterativeDiff g2 g0 lam M dt Phi_h M_h Sigma_h
      φ_n φ_l x.fst x.snd.fst x.snd.snd)
    (y : WithLp 2 (Phi_h × WithLp 2 (M_h × Sigma_h))) :
    iterDiffBilinForm g2 g0 lam M dt hPhi φ_n φ_l x y = 0 := by
  have hp := (solvesIterativeDiff_iff_pairing g2 g0 lam M dt Phi_h M_h Sigma_h
    φ_n φ_l x.fst x.snd.fst x.snd.snd).mp hdiff
  refine (iterDiffBilinForm_apply g2 g0 lam M dt hPhi φ_n φ_l x y).trans ?_
  rw [hp.1 y.snd.fst, hp.2.1 y.fst, hp.2.2 y.snd.snd, zero_add, zero_add]

variable [IsFiniteMeasure (mu.restrict (Omega : Set F))]

private def iterStepRhsLinear (h0 β g2 g0 lam M dt : ℝ)
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n : Phi_h) (μ_n : M_h) (σ_n : Sigma_h) (φ_l : Phi_h) :
    WithLp 2 (Phi_h × WithLp 2 (M_h × Sigma_h)) →ₗ[ℝ] ℝ :=
  let pP := projPhi Phi_h M_h Sigma_h
  let pM := projM Phi_h M_h Sigma_h
  (1 / dt) • ((l2InnerBilin Phi_h M_h φ_n).comp pM) -
  (M / 2) • ((l2GradInnerBilin M_h M_h μ_n).comp pM) -
  β • ((iterSecantLinear h0 hPhi φ_n φ_l).comp pP) -
  (g2 / 4) • ((iterValBilin hPhi φ_n φ_l φ_n).comp pP) -
  (1 / 4 : ℝ) • ((iterGradBilin g2 g0 hPhi φ_n φ_l φ_n).comp pP) -
  (lam / 2) • ((l2GradInnerBilin Sigma_h Phi_h σ_n).comp pP) +
  (1 / 2 : ℝ) • ((l2InnerBilin M_h Phi_h μ_n).comp pP)

private lemma iterStepRhsLinear_apply (h0 β g2 g0 lam M dt : ℝ)
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n : Phi_h) (μ_n : M_h) (σ_n : Sigma_h) (φ_l : Phi_h)
    (y : WithLp 2 (Phi_h × WithLp 2 (M_h × Sigma_h))) :
    iterStepRhsLinear h0 β g2 g0 lam M dt hPhi φ_n μ_n σ_n φ_l y =
      ((1 / dt) * l2Inner (φ_n : W1p mu Omega 2) y.snd.fst -
        (M / 2) * l2GradInner (μ_n : W1p mu Omega 2) y.snd.fst) +
      (-(β * iterSecantPairing h0 (φ_l : W1p mu Omega 2) φ_n y.fst) -
        (g2 / 4) * iterValPairing (φ_l : W1p mu Omega 2) φ_n φ_n y.fst -
        (1 / 4 : ℝ) * iterGradPairing g2 g0 (φ_l : W1p mu Omega 2) φ_n φ_n y.fst -
        (lam / 2) * l2GradInner (σ_n : W1p mu Omega 2) y.fst +
        (1 / 2 : ℝ) * l2Inner (μ_n : W1p mu Omega 2) y.fst) := by
  simp only [iterStepRhsLinear, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul,
    l2InnerBilin_apply, l2GradInnerBilin_apply, iterValBilin_apply, iterGradBilin_apply,
    iterSecantLinear_apply, projPhi_apply, projM_apply]
  ring

private lemma iterStepRhsLinear_eval_mu (h0 β g2 g0 lam M dt : ℝ)
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n : Phi_h) (μ_n : M_h) (σ_n : Sigma_h) (φ_l : Phi_h) (μbar : M_h) :
    iterStepRhsLinear h0 β g2 g0 lam M dt hPhi φ_n μ_n σ_n φ_l
        (WithLp.toLp 2 (0, WithLp.toLp 2 (μbar, 0))) =
      (1 / dt) * l2Inner (φ_n : W1p mu Omega 2) μbar -
        (M / 2) * l2GradInner (μ_n : W1p mu Omega 2) μbar := by
  rw [iterStepRhsLinear_apply]; simp only [WithLp.toLp_fst, WithLp.toLp_snd,
    ZeroMemClass.coe_zero, l2Inner_zero_right, l2GradInner_zero_right,
    iterValPairing_zero_right, iterGradPairing_zero_right, iterSecantPairing_zero_right,
    mul_zero, add_zero, sub_zero, neg_zero]

private lemma iterStepRhsLinear_eval_phi (h0 β g2 g0 lam M dt : ℝ)
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n : Phi_h) (μ_n : M_h) (σ_n : Sigma_h) (φ_l : Phi_h) (φbar : Phi_h) :
    iterStepRhsLinear h0 β g2 g0 lam M dt hPhi φ_n μ_n σ_n φ_l
        (WithLp.toLp 2 (φbar, WithLp.toLp 2 (0, 0))) =
      -(β * iterSecantPairing h0 (φ_l : W1p mu Omega 2) φ_n φbar) -
        (g2 / 4) * iterValPairing (φ_l : W1p mu Omega 2) φ_n φ_n φbar -
        (1 / 4 : ℝ) * iterGradPairing g2 g0 (φ_l : W1p mu Omega 2) φ_n φ_n φbar -
        (lam / 2) * l2GradInner (σ_n : W1p mu Omega 2) φbar +
        (1 / 2 : ℝ) * l2Inner (μ_n : W1p mu Omega 2) φbar := by
  rw [iterStepRhsLinear_apply]; simp only [WithLp.toLp_fst, WithLp.toLp_snd,
    ZeroMemClass.coe_zero, l2Inner_zero_right, l2GradInner_zero_right, mul_zero, zero_add,
    sub_zero]

private lemma iterStepRhsLinear_eval_sigma (h0 β g2 g0 lam M dt : ℝ)
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n : Phi_h) (μ_n : M_h) (σ_n : Sigma_h) (φ_l : Phi_h) (σbar : Sigma_h) :
    iterStepRhsLinear h0 β g2 g0 lam M dt hPhi φ_n μ_n σ_n φ_l
        (WithLp.toLp 2 (0, WithLp.toLp 2 (0, σbar))) = 0 := by
  rw [iterStepRhsLinear_apply]; simp only [WithLp.toLp_fst, WithLp.toLp_snd,
    ZeroMemClass.coe_zero, l2Inner_zero_right, l2GradInner_zero_right,
    iterValPairing_zero_right, iterGradPairing_zero_right, iterSecantPairing_zero_right,
    mul_zero, add_zero, sub_zero, neg_zero]

private lemma iterDiffBilinForm_eq_rhs_mp (h0 β g2 g0 lam M dt : ℝ)
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n : Phi_h) (μ_n : M_h) (σ_n : Sigma_h) (φ_l : Phi_h)
    (x : WithLp 2 (Phi_h × WithLp 2 (M_h × Sigma_h)))
    (hall : ∀ y : WithLp 2 (Phi_h × WithLp 2 (M_h × Sigma_h)),
      iterDiffBilinForm g2 g0 lam M dt hPhi φ_n φ_l x y =
        iterStepRhsLinear h0 β g2 g0 lam M dt hPhi φ_n μ_n σ_n φ_l y) :
    SolvesIterativeStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
      φ_n μ_n σ_n φ_l x.fst x.snd.fst x.snd.snd := by
  refine (solvesIterativeStep_def h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
    φ_n μ_n σ_n φ_l x.fst x.snd.fst x.snd.snd).mpr ⟨fun μbar ↦ ?_, fun φbar ↦ ?_, fun σbar ↦ ?_⟩
  · have h := (iterDiffBilinForm_eval_mu g2 g0 lam M dt hPhi φ_n φ_l x μbar).symm.trans
      ((hall _).trans (iterStepRhsLinear_eval_mu h0 β g2 g0 lam M dt hPhi φ_n μ_n σ_n φ_l μbar))
    rw [l2Inner_sub_left, l2GradInner_halfAvg_left]; linarith
  · exact (iterStep_eq2_pairing hPhi φ_n μ_n σ_n φ_l x.fst x.snd.fst x.snd.snd φbar).mpr
      ((iterDiffBilinForm_eval_phi g2 g0 lam M dt hPhi φ_n φ_l x φbar).symm.trans
        ((hall _).trans (iterStepRhsLinear_eval_phi h0 β g2 g0 lam M dt hPhi
          φ_n μ_n σ_n φ_l φbar)))
  · exact sub_eq_zero.mp
      ((iterDiffBilinForm_eval_sigma g2 g0 lam M dt hPhi φ_n φ_l x σbar).symm.trans
        ((hall _).trans (iterStepRhsLinear_eval_sigma h0 β g2 g0 lam M dt hPhi
          φ_n μ_n σ_n φ_l σbar)))

private lemma iterDiffBilinForm_eq_rhs_mpr (h0 β g2 g0 lam M dt : ℝ)
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n : Phi_h) (μ_n : M_h) (σ_n : Sigma_h) (φ_l : Phi_h)
    (x : WithLp 2 (Phi_h × WithLp 2 (M_h × Sigma_h)))
    (hstep : SolvesIterativeStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
      φ_n μ_n σ_n φ_l x.fst x.snd.fst x.snd.snd)
    (y : WithLp 2 (Phi_h × WithLp 2 (M_h × Sigma_h))) :
    iterDiffBilinForm g2 g0 lam M dt hPhi φ_n φ_l x y =
      iterStepRhsLinear h0 β g2 g0 lam M dt hPhi φ_n μ_n σ_n φ_l y := by
  have hp := (solvesIterativeStep_def h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
    φ_n μ_n σ_n φ_l x.fst x.snd.fst x.snd.snd).mp hstep
  have h1y := hp.1 y.snd.fst
  have h2y := (iterStep_eq2_pairing hPhi φ_n μ_n σ_n φ_l x.fst x.snd.fst x.snd.snd y.fst).mp
    (hp.2.1 y.fst)
  have h3y := hp.2.2 y.snd.snd
  rw [l2Inner_sub_left, l2GradInner_halfAvg_left] at h1y
  exact (iterDiffBilinForm_apply g2 g0 lam M dt hPhi φ_n φ_l x y).trans
    (.trans (by linarith)
      (iterStepRhsLinear_apply h0 β g2 g0 lam M dt hPhi φ_n μ_n σ_n φ_l y).symm)

end LinearOperators

variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure]
  {Omega : Opens F} [IsFiniteMeasure (mu.restrict (Omega : Set F))]

/-- **Repaired unique solvability (`\label{lem:iterativealgorithm}`)**:
on finite-dimensional subspaces `Phi_h, M_h, Sigma_h ≤ W^{1,2}(Ω, μ)` over a preconnected open
set `Ω` with `μ(Ω) < ∞` satisfying `1 ∈ Phi_h`, `Phi_h ≤ M_h`, `Phi_h ≤ Sigma_h`, and
`Phi_h ⊆ L^∞(Ω)`, for `0 ≤ g₂`, `0 < λ`, `0 < M`, `0 < Δt`, and either `0 ≤ g₀` (including
`g₀ = 0`, for all `Δt > 0`) or `Δt ≤ 3 λ² / (2 |g₀|³ M)` (including the boundary equality),
`SolvesIterativeStep` admits a unique solution
`(φ_next, μ_next, σ_next) : Phi_h × M_h × Sigma_h`. -/
theorem existsUnique_iterative_step
    {h0 β g2 g0 lam M dt : ℝ}
    (hg2 : 0 ≤ g2) (hlam : 0 < lam) (hM : 0 < M) (hdt : 0 < dt)
    (hcond : 0 ≤ g0 ∨ dt ≤ 3 * lam ^ 2 / (2 * |g0| ^ 3 * M))
    (hconn : IsPreconnected (Omega : Set F))
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    [FiniteDimensional ℝ Phi_h] [FiniteDimensional ℝ M_h] [FiniteDimensional ℝ Sigma_h]
    (hconstPhi : (W1p.const 1 : W1p mu Omega 2) ∈ Phi_h)
    (hPhiM : Phi_h ≤ M_h) (hPhiSigma : Phi_h ≤ Sigma_h)
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n : Phi_h) (μ_n : M_h) (σ_n : Sigma_h) (φ_l : Phi_h) :
    ∃! sol : Phi_h × M_h × Sigma_h,
      SolvesIterativeStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
        φ_n μ_n σ_n φ_l sol.1 sol.2.1 sol.2.2 := by
  let V := WithLp 2 (Phi_h × WithLp 2 (M_h × Sigma_h))
  have : FiniteDimensional ℝ V := inferInstance
  let B0 : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := iterDiffBilinForm g2 g0 lam M dt hPhi φ_n φ_l
  let toCLM : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ V := LinearMap.toContinuousLinearMap
  let rieszSymm := (InnerProductSpace.toDual ℝ V).symm
  let B : V →ₗ[ℝ] StrongDual ℝ V := toCLM.toLinearMap.comp B0
  let L : V →ₗ[ℝ] V := rieszSymm.toLinearMap.comp B
  let rhsLin := iterStepRhsLinear h0 β g2 g0 lam M dt hPhi φ_n μ_n σ_n φ_l
  let rhs : V := rieszSymm (toCLM rhsLin)
  have hL_eq (x : V) (f : V →ₗ[ℝ] ℝ) :
      L x = rieszSymm (toCLM f) ↔ ∀ y : V, B0 x y = f y := by
    refine ⟨fun h y ↦ ?_, fun h ↦ ?_⟩
    · have h1 : toCLM (B0 x) = toCLM f := rieszSymm.injective h
      have h2 : B0 x = f := toCLM.injective h1
      exact congrArg (fun g : V →ₗ[ℝ] ℝ ↦ g y) h2
    · exact congrArg (fun g : V →ₗ[ℝ] ℝ ↦ rieszSymm (toCLM g)) (LinearMap.ext h)
  have hL_diff (x : V) :
      L x = 0 ↔ SolvesIterativeDiff g2 g0 lam M dt Phi_h M_h Sigma_h
        φ_n φ_l x.fst x.snd.fst x.snd.snd := by
    have h0 : (0 : V) = rieszSymm (toCLM (0 : V →ₗ[ℝ] ℝ)) := by simp
    refine (iff_of_eq (congrArg (L x = ·) h0)).trans ((hL_eq x 0).trans ?_)
    simpa only [LinearMap.zero_apply] using
      ⟨iterDiffBilinForm_eq_zero_mp g2 g0 lam M dt hPhi φ_n φ_l x,
        iterDiffBilinForm_eq_zero_mpr g2 g0 lam M dt hPhi φ_n φ_l x⟩
  have hL_step (x : V) :
      L x = rhs ↔ SolvesIterativeStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
        φ_n μ_n σ_n φ_l x.fst x.snd.fst x.snd.snd :=
    (hL_eq x rhsLin).trans
      ⟨iterDiffBilinForm_eq_rhs_mp h0 β g2 g0 lam M dt hPhi φ_n μ_n σ_n φ_l x,
        iterDiffBilinForm_eq_rhs_mpr h0 β g2 g0 lam M dt hPhi φ_n μ_n σ_n φ_l x⟩
  have hker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hdiff := (hL_diff x).mp hx
    have hzero : x.fst = 0 ∧ x.snd.fst = 0 ∧ x.snd.snd = 0 := by
      rcases hcond with hg0 | hdt_le
      · exact iterative_diff_eq_zero_of_nonneg_g0 hg2 hg0 hlam hM hdt hconn
          hconstPhi hPhiM hPhiSigma hPhi hdiff
      · by_cases hg0 : g0 = 0
        · exact iterative_diff_eq_zero_of_nonneg_g0 hg2 hg0.ge hlam hM hdt hconn
            hconstPhi hPhiM hPhiSigma hPhi hdiff
        · exact iterative_diff_eq_zero_of_dt_le hg2 hg0 hlam hM hdt hdt_le hconn
            hconstPhi hPhiM hPhiSigma hPhi hdiff
    apply (WithLp.ext_iff 2).2
    ext1
    · exact hzero.1
    · apply (WithLp.ext_iff 2).2
      exact Prod.ext hzero.2.1 hzero.2.2
  have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hker
  have hsurj : Function.Surjective L := L.surjective_of_injective hinj
  obtain ⟨x, hx⟩ := hsurj rhs
  refine ⟨(x.fst, x.snd.fst, x.snd.snd), (hL_step x).mp hx, fun sol hsol ↦ ?_⟩
  let y : V := WithLp.toLp 2 (sol.1, WithLp.toLp 2 (sol.2.1, sol.2.2))
  have hyx : y = x := hinj (((hL_step y).mpr hsol).trans hx.symm)
  have h1 : y.fst = x.fst := congrArg (fun z : V ↦ z.fst) hyx
  have h2 : y.snd.fst = x.snd.fst := congrArg (fun z : V ↦ z.snd.fst) hyx
  have h3 : y.snd.snd = x.snd.snd := congrArg (fun z : V ↦ z.snd.snd) hyx
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- **Repaired iterative unique solvability on open convex domains**:
derives `IsPreconnected (Omega : Set F)` from `Convex ℝ (Omega : Set F)`, yielding unique
solvability of `SolvesIterativeStep`. -/
theorem existsUnique_iterative_step_convex
    {h0 β g2 g0 lam M dt : ℝ}
    (hg2 : 0 ≤ g2) (hlam : 0 < lam) (hM : 0 < M) (hdt : 0 < dt)
    (hcond : 0 ≤ g0 ∨ dt ≤ 3 * lam ^ 2 / (2 * |g0| ^ 3 * M))
    (hconv : Convex ℝ (Omega : Set F))
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    [FiniteDimensional ℝ Phi_h] [FiniteDimensional ℝ M_h] [FiniteDimensional ℝ Sigma_h]
    (hconstPhi : (W1p.const 1 : W1p mu Omega 2) ∈ Phi_h)
    (hPhiM : Phi_h ≤ M_h) (hPhiSigma : Phi_h ≤ Sigma_h)
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n : Phi_h) (μ_n : M_h) (σ_n : Sigma_h) (φ_l : Phi_h) :
    ∃! sol : Phi_h × M_h × Sigma_h,
      SolvesIterativeStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
        φ_n μ_n σ_n φ_l sol.1 sol.2.1 sol.2.2 :=
  existsUnique_iterative_step hg2 hlam hM hdt hcond hconv.isPreconnected
    hconstPhi hPhiM hPhiSigma hPhi φ_n μ_n σ_n φ_l

/-- **Repaired iterative unique solvability (`g₀ = 0`)**:
on finite-dimensional subspaces `Phi_h, M_h, Sigma_h ≤ W^{1,2}(Ω, μ)` over a preconnected open
set `Ω` with `μ(Ω) < ∞` satisfying `1 ∈ Phi_h`, `Phi_h ≤ M_h`, `Phi_h ≤ Sigma_h`, and
`Phi_h ⊆ L^∞(Ω)`, when `g₀ = 0`, `0 ≤ g₂`, `0 < λ`, and `0 < M`, `SolvesIterativeStep` admits a
unique solution for every `0 < Δt`. -/
theorem existsUnique_iterative_step_g0_zero
    {h0 β g2 lam M dt : ℝ}
    (hg2 : 0 ≤ g2) (hlam : 0 < lam) (hM : 0 < M) (hdt : 0 < dt)
    (hconn : IsPreconnected (Omega : Set F))
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    [FiniteDimensional ℝ Phi_h] [FiniteDimensional ℝ M_h] [FiniteDimensional ℝ Sigma_h]
    (hconstPhi : (W1p.const 1 : W1p mu Omega 2) ∈ Phi_h)
    (hPhiM : Phi_h ≤ M_h) (hPhiSigma : Phi_h ≤ Sigma_h)
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n : Phi_h) (μ_n : M_h) (σ_n : Sigma_h) (φ_l : Phi_h) :
    ∃! sol : Phi_h × M_h × Sigma_h,
      SolvesIterativeStep h0 β g2 0 lam M dt Phi_h M_h Sigma_h
        φ_n μ_n σ_n φ_l sol.1 sol.2.1 sol.2.2 :=
  existsUnique_iterative_step hg2 hlam hM hdt (Or.inl le_rfl) hconn
    hconstPhi hPhiM hPhiSigma hPhi φ_n μ_n σ_n φ_l

end IterativeExistence

/-! ### Concrete non-vacuity and separation witnesses on `unitBox1D` -/

section Witnesses

private lemma unitBox1D_convex :
    Convex ℝ (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) := by
  intro x hx y hy a b ha hb hab
  rw [unitBox1D_def, SetLike.mem_coe, mem_polyhedronBox_iff] at hx hy ⊢
  intro m
  have hxm := hx m; have hym := hy m
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases ha0 : a = 0
  · simpa [ha0, show b = 1 by linarith] using hym
  · have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    exact ⟨by nlinarith [hxm.1, hym.1], by nlinarith [hxm.2, hym.2]⟩

private lemma unitBox1D_nonempty :
    (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))).Nonempty := by
  rw [unitBox1D_def]; exact nonempty_polyhedronBox fun _ ↦ zero_lt_one

private lemma unitBox1D_pos_vol :
    0 < volume.real (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) := by
  have hlt :=
    measure_lt_top (volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1)))) Set.univ
  rw [Measure.restrict_apply_univ] at hlt
  exact ENNReal.toReal_pos (unitBox1D.isOpen.measure_pos volume unitBox1D_nonempty).ne' hlt.ne

private lemma unitBox1D_constSubmodule_finiteDimensional :
    FiniteDimensional ℝ (constSubmodule volume unitBox1D 2) := by
  rw [constSubmodule_def]; infer_instance

private lemma unitBox1D_constSubmodule_memLp_top
    (u : W1p volume unitBox1D 2) (hu : u ∈ constSubmodule volume unitBox1D 2) :
    MemLp (W1p.value u) ∞
      (volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1)))) := by
  obtain ⟨c, rfl⟩ := (mem_constSubmodule_iff u).mp hu
  rw [W1p.value_const]; exact (memLp_top_const c).ae_eq (Lp.coeFn_const 2 _ c).symm

private lemma steady_const_iterStep_general
    {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure]
    {Omega : Opens F} [IsFiniteMeasure (mu.restrict (Omega : Set F))]
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (g0 dt : ℝ) (φ1 : Phi_h)
    (hφ1 : (φ1 : W1p mu Omega 2) = W1p.const 1) :
    SolvesIterativeStep 1 1 1 g0 1 1 dt Phi_h M_h Sigma_h φ1 0 0 φ1 φ1 0 0 := by
  have h1_val :
      ∀ᵐ x ∂mu.restrict (Omega : Set F), W1p.value (φ1 : W1p mu Omega 2) x = 1 := by
    rw [hφ1, W1p.value_const]
    filter_upwards [Lp.coeFn_const 2 (mu.restrict (Omega : Set F)) (1 : ℝ)] with x hx
    rw [hx, Function.const_apply]
  have h1_grad : ∀ᵐ x ∂mu.restrict (Omega : Set F),
      W1p.gradient (φ1 : W1p mu Omega 2) x = 0 := by
    rw [hφ1, W1p.gradient_const]
    filter_upwards [Lp.coeFn_zero F 2 (mu.restrict (Omega : Set F))] with x hx
    rw [hx, Pi.zero_apply]
  have hμH : halfAvg ((0 : M_h) : W1p mu Omega 2) ((0 : M_h) : W1p mu Omega 2) = 0 := by
    rw [ZeroMemClass.coe_zero, halfAvg_self]
  have hσH : halfAvg ((0 : Sigma_h) : W1p mu Omega 2) ((0 : Sigma_h) : W1p mu Omega 2) = 0 := by
    rw [ZeroMemClass.coe_zero, halfAvg_self]
  have hφH : ∀ᵐ x ∂mu.restrict (Omega : Set F),
      W1p.gradient (halfAvg (φ1 : W1p mu Omega 2) (φ1 : W1p mu Omega 2)) x = 0 := by
    rw [halfAvg_self]; exact h1_grad
  refine ⟨fun _ ↦ by
      rw [sub_self, l2Inner_zero_left, hμH, l2GradInner_zero_left]; norm_num,
    fun φbar ↦ ?_,
    fun _ ↦ by rw [ZeroMemClass.coe_zero, hφ1, l2Inner_zero_left, l2GradInner_const_left]⟩
  have hi1 : ∫ x in (Omega : Set F), f0Secant 1 (W1p.value (φ1 : W1p mu Omega 2) x)
      (W1p.value (φ1 : W1p mu Omega 2) x) * W1p.value (φbar : W1p mu Omega 2) x ∂mu = 0 :=
    integral_eq_zero_of_ae (h1_val.mono fun x hx ↦ by
      dsimp only; rw [hx, f0Secant_self, f0Deriv_one, zero_mul]; rfl)
  have hi2 : ∫ x in (Omega : Set F), gCoeffDeriv 1 (W1p.value (halfAvg (φ1 : W1p mu Omega 2)
        (φ1 : W1p mu Omega 2)) x) * ((‖W1p.gradient (φ1 : W1p mu Omega 2) x‖ ^ 2 +
        ‖W1p.gradient (φ1 : W1p mu Omega 2) x‖ ^ 2) / 2) *
      W1p.value (φbar : W1p mu Omega 2) x ∂mu = 0 :=
    integral_eq_zero_of_ae (h1_grad.mono fun x hx ↦ by
      dsimp only; rw [hx, norm_zero, zero_pow two_ne_zero, add_zero, zero_div, mul_zero,
        zero_mul]; rfl)
  have hi3 : ∫ x in (Omega : Set F), ((gCoeff 1 g0 (W1p.value (φ1 : W1p mu Omega 2) x) +
        gCoeff 1 g0 (W1p.value (φ1 : W1p mu Omega 2) x)) / 2) *
      ⟪W1p.gradient (halfAvg (φ1 : W1p mu Omega 2) (φ1 : W1p mu Omega 2)) x,
        W1p.gradient (φbar : W1p mu Omega 2) x⟫_ℝ ∂mu = 0 :=
    integral_eq_zero_of_ae (hφH.mono fun x hx ↦ by
      dsimp only; rw [hx, inner_zero_left, mul_zero]; rfl)
  rw [hi1, hi2, hi3, hσH, hμH, l2GradInner_zero_left, l2Inner_zero_left]; norm_num

private lemma steady_zero_diff_general
    {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure]
    {Omega : Opens F} [IsFiniteMeasure (mu.restrict (Omega : Set F))]
    (Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)) (φ_n φ_l : Phi_h)
    (hOmega : 0 < mu.real (Omega : Set F)) (σ1 : Sigma_h)
    (hσ1 : (σ1 : W1p mu Omega 2) = W1p.const 1) :
    SolvesIterativeDiff 1 0 1 1 1 Phi_h M_h Sigma_h φ_n φ_l 0 0 0 ∧
      ¬ SolvesIterativeDiff 1 0 1 1 1 Phi_h M_h Sigma_h φ_n φ_l 0 0 σ1 := by
  constructor
  · rw [solvesIterativeDiff_iff_pairing]
    exact ⟨fun _ ↦ by
        simp only [ZeroMemClass.coe_zero, l2Inner_zero_left, l2GradInner_zero_left,
          mul_zero, add_zero],
      fun _ ↦ by
        simp only [ZeroMemClass.coe_zero, iterValPairing_zero_left,
          iterGradPairing_zero_left, l2GradInner_zero_left, l2Inner_zero_left, mul_zero,
          add_zero, sub_zero],
      fun _ ↦ by
        simp only [ZeroMemClass.coe_zero, l2Inner_zero_left, l2GradInner_zero_left, sub_self]⟩
  · intro hdiff
    have heq3 := ((solvesIterativeDiff_def 1 0 1 1 1 Phi_h M_h Sigma_h φ_n φ_l
      0 0 σ1).mp hdiff).2.2 σ1
    rw [ZeroMemClass.coe_zero, l2GradInner_zero_left, sub_zero, hσ1, l2Inner_const_left, one_mul,
      W1p.value_const] at heq3
    have hae : ∀ᵐ x ∂mu.restrict (Omega : Set F),
        (Lp.const 2 (mu.restrict (Omega : Set F)) (1 : ℝ)) x = (1 : ℝ) := Lp.coeFn_const 2 _ 1
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one] at heq3
    linarith

/-- Non-vacuity and separation witness for `SolvesIterativeDiff` on `unitBox1D`:
`(0, 0, 0)` satisfies `SolvesIterativeDiff`, whereas `(0, 0, W1p.const 1)` violates it. -/
theorem iterativeDiff_zero_and_fail_witness :
    let S : Submodule ℝ (W1p volume unitBox1D 2) := constSubmodule volume unitBox1D 2
    let φ1 : S := ⟨W1p.const 1, const_mem_constSubmodule 1⟩
    SolvesIterativeDiff 1 0 1 1 1 S S S φ1 φ1 0 0 0 ∧
      ¬ SolvesIterativeDiff 1 0 1 1 1 S S S φ1 φ1 0 0 φ1 :=
  steady_zero_diff_general _ _ _ ⟨W1p.const 1, const_mem_constSubmodule 1⟩
    ⟨W1p.const 1, const_mem_constSubmodule 1⟩ unitBox1D_pos_vol
    ⟨W1p.const 1, const_mem_constSubmodule 1⟩ rfl

/-- Concrete `g₀ = 0` iterative-solvability witness on `unitBox1D = (0, 1)`: when `g₀ = 0`, for
every `Δt > 0` and every `(φ_n, μ_n, σ_n, φ_l)` in `S = constSubmodule volume unitBox1D 2`,
the iterative solver admits a unique solution, and `(W1p.const 1, 0, 0)` is an active
fixed-point witness. -/
theorem iterative_solvable_g0_zero_witness :
    let S : Submodule ℝ (W1p volume unitBox1D 2) := constSubmodule volume unitBox1D 2
    let φ1 : S := ⟨W1p.const 1, const_mem_constSubmodule 1⟩
    ∀ dt : ℝ, 0 < dt →
      (∀ φ_n μ_n σ_n φ_l : S,
        ∃! sol : S × S × S,
          SolvesIterativeStep 1 1 1 0 1 1 dt S S S φ_n μ_n σ_n φ_l sol.1 sol.2.1 sol.2.2) ∧
      SolvesIterativeStep 1 1 1 0 1 1 dt S S S φ1 0 0 φ1 φ1 0 0 := by
  intro S φ1 dt hdt
  have : FiniteDimensional ℝ S := unitBox1D_constSubmodule_finiteDimensional
  refine ⟨fun φ_n μ_n σ_n φ_l ↦ ?_, steady_const_iterStep_general 0 dt φ1 rfl⟩
  exact existsUnique_iterative_step_g0_zero zero_le_one one_pos one_pos hdt
    unitBox1D_convex.isPreconnected (const_mem_constSubmodule 1) le_rfl le_rfl
    unitBox1D_constSubmodule_memLp_top φ_n μ_n σ_n φ_l

/-- Concrete boundary-equality witness on `unitBox1D = (0, 1)` for
`existsUnique_iterative_step_convex`: at `g₀ = -1`, `λ = 1`, `M = 1`, and the exact critical time
step `Δt = 3 / 2 = 3 λ² / (2 |g₀|³ M)`, every `(φ_n, μ_n, σ_n, φ_l)` in
`S = constSubmodule volume unitBox1D 2` admits a unique iterative solution, and
`(W1p.const 1, 0, 0)` is an active fixed-point witness. -/
theorem iterative_solvable_boundary_dt_witness :
    let S : Submodule ℝ (W1p volume unitBox1D 2) := constSubmodule volume unitBox1D 2
    let φ1 : S := ⟨W1p.const 1, const_mem_constSubmodule 1⟩
    (3 / 2 : ℝ) = 3 * (1 : ℝ) ^ 2 / (2 * |(-1 : ℝ)| ^ 3 * 1) ∧
    (∀ φ_n μ_n σ_n φ_l : S,
      ∃! sol : S × S × S,
        SolvesIterativeStep 1 1 1 (-1) 1 1 (3 / 2) S S S φ_n μ_n σ_n φ_l
          sol.1 sol.2.1 sol.2.2) ∧
    SolvesIterativeStep 1 1 1 (-1) 1 1 (3 / 2) S S S φ1 0 0 φ1 φ1 0 0 := by
  intro S φ1
  have : FiniteDimensional ℝ S := unitBox1D_constSubmodule_finiteDimensional
  have hdt_eq : (3 / 2 : ℝ) = 3 * (1 : ℝ) ^ 2 / (2 * |(-1 : ℝ)| ^ 3 * 1) := by norm_num
  refine ⟨hdt_eq, fun φ_n μ_n σ_n φ_l ↦ ?_, steady_const_iterStep_general (-1) (3 / 2) φ1 rfl⟩
  exact existsUnique_iterative_step_convex zero_le_one one_pos one_pos (by norm_num)
    (Or.inr hdt_eq.le) unitBox1D_convex (const_mem_constSubmodule 1)
    le_rfl le_rfl unitBox1D_constSubmodule_memLp_top φ_n μ_n σ_n φ_l

end Witnesses

end Papers.arxiv_2503_23516

end
