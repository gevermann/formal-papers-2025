module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushen Huang, Yifan Sun, "Proximal Flow
   Inspired Multi-Step Methods", arXiv:2501.08146v1, https://arxiv.org/abs/2501.08146v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Papers.arxiv_2501_08146.BDFQuadratic.MultistepApprox
public import Papers.arxiv_2501_08146.ProximalFlow.LspExample
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Quadratic Convergence Analysis and Multi-Step Applications

Formalization in Lean under standard Lean axioms of Section 4.2 (`quadratic.tex`) and Section 6
(`numerical.tex`) of Yushen Huang and Yifan Sun, *Proximal Flow Inspired Multi-Step Methods*
(`arXiv:2501.08146v1`). Re-exports `Papers.arxiv_2501_08146.BDFQuadratic.MultistepApprox`
for Sections 3 and 4.1.

## Main declarations

* `quadObj`, `quadOpOfMatrix`, `quadStepA`, `quadStepB`, `norm_quadStepA_le_optimal`,
  `quad_inner_iterate_eq`, `proxOp_quadObj_eq_iff`, `norm_quad_inner_iterate_sub_proxOp_le`,
  `isApproxProxContractive_quad_optimal`: quadratic objective, optimal inner step
  `2β / (2 + βL)`, `m`-step inner affine map, and `(1 - 2/(βL+2))^m` contractivity.
* `QuadStateSpace`, `quadState`, `quadCompanionOp`, `quadState_eq_pow_quadCompanionOp`,
  `one_le_opNorm_quadCompanionOp`, `complexifyQuadOp`,
  `tendsto_quadState_zero_of_spectralRadius_lt_one`,
  `tendsto_quad_inner_iterate_zero_of_spectralRadius_lt_one`: block companion system, norm lower
  bound `‖M‖ ≥ 1`, and Gelfand spectral-radius convergence.
* `counterexample_quad_stepSize_line64`, `counterexample_quadStepB_line77`,
  `counterexample_bdf2_spectralRadius_gt_re`: counterexamples refuting the preprint formulas on
  `EuclideanSpace ℝ (Fin 1)`.
* `proxGradMap`, `multiStepProxGradNext`, `leastSquaresObj`, `lassoPenalty`,
  `EuclideanSpace.softThreshold`, `proximalMap_lassoPenalty_eq_softThreshold`,
  `proxGradMap_lasso_eq`, `multiStepProxGradNext_lasso_eq`, `lspLoss`, `isWeaklyConvex_lspObj`,
  `proxGradMap_lsp_eq`: LASSO and log-sum-penalized proximal gradient formulations.
* `TauCeti.erealIndicator`, `proximalMap_half_norm_sq_add_erealIndicator`,
  `tendsto_proximalMap_erealIndicator_nhdsGT_zero`, `multiStepAltProjNext`,
  `matFactObj`, `altMinStep1`, `altMinStep2`, `multiStepAltMinNext`,
  `existsUnique_altMinStep1_matFactObj`, `existsUnique_altMinStep2_matFactObj`,
  `eq_altMinStep1_matFactObj_iff`, `eq_altMinStep2_matFactObj_iff`:
  multi-step alternating projections and matrix-factorization alternating minimization.

## Source correspondence

* `quadratic.tex` (Section 4.2):
  `quadStepA`, `quadStepB`, `norm_quad_inner_iterate_sub_proxOp_le`,
  `isApproxProxContractive_quad_optimal`, `quadCompanionOp`, `one_le_opNorm_quadCompanionOp`,
  `tendsto_quadState_zero_of_spectralRadius_lt_one`,
  `tendsto_quad_inner_iterate_zero_of_spectralRadius_lt_one`.
* `numerical.tex`:
  `multiStepProxGradNext`, `proximalMap_lassoPenalty_eq_softThreshold`,
  `multiStepProxGradNext_lasso_eq`, `isWeaklyConvex_lspObj`, `proxGradMap_lsp_eq`,
  `tendsto_proximalMap_erealIndicator_nhdsGT_zero`, `multiStepAltProjNext`,
  `existsUnique_altMinStep1_matFactObj`, `existsUnique_altMinStep2_matFactObj`,
  `eq_altMinStep1_matFactObj_iff`, `eq_altMinStep2_matFactObj_iff`.

## Formalization Notes

* Section 4.2 (`quadratic.tex`, lines 64–114) on `EuclideanSpace ℝ (Fin 1)`: states
  `α = β / (2 + βL)` instead of `2β / (2 + βL)` (`counterexample_quad_stepSize_line64`);
  writes `B := (β / α) ∑ A^{j-1}` instead of `(α / β) ∑ A^{j-1}`
  (`counterexample_quadStepB_line77`); and bounds iterates by `(Re λ_max(M))^k` instead of
  `ρ(M)^k` (`counterexample_bdf2_spectralRadius_gt_re`).
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2501_08146

private lemma convex_epigraph_coe_of_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {φ : E → ℝ} (hconv : ConvexOn ℝ Set.univ φ) : Convex ℝ {p : E × ℝ | (φ p.1 : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have h := hconv.2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1) ha hb hab; simp only [smul_eq_mul] at h
  nlinarith

private lemma eq_proximalMap_coe_iff_grad_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {gφ : E → E}
    (hconv : ConvexOn ℝ Set.univ φ) (hgrad : ∀ z, HasGradientAt φ (gφ z) z) {α : ℝ} (hα : 0 < α)
    (p xTilde : E) : p = TauCeti.proximalMap (fun z ↦ (φ z : EReal)) α.toNNReal xTilde ↔
    gφ p + α⁻¹ • (p - xTilde) = 0 := by
  have hα_pos : 0 < α.toNNReal := Real.toNNReal_pos.2 hα
  have hepi := convex_epigraph_coe_of_convexOn hconv
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (TauCeti.isProper_coe _) hepi
    (continuous_coe_real_ereal.comp (continuous_iff_continuousAt.2 fun z ↦
      (hgrad z).differentiableAt.continuousAt)).lowerSemicontinuous hα_pos,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (TauCeti.isProper_coe _) hepi hα_pos,
    Real.coe_toNNReal α hα.le]
  constructor
  · intro hsub
    have hmin (H : E) : ⟪α⁻¹ • (xTilde - p), H⟫ ≤ ⟪gφ p, H⟫ := by
      refine ge_of_tendsto (tendsto_slope_hasGradientAt (hgrad p) H)
        (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
      have hmem := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ _) hsub
        (EReal.coe_ne_top (φ (p + t • H)))
      simp only [EReal.toReal_coe, innerₗ_apply_apply, add_sub_cancel_left, real_inner_smul_left,
        real_inner_smul_right] at hmem
      rw [real_inner_comm (xTilde - p) H, ← mul_assoc, mul_comm α⁻¹ t, mul_assoc] at hmem
      rw [le_inv_mul_iff₀ ht, real_inner_smul_left]; linarith
    by_contra hne; set g := gφ p + α⁻¹ • (p - xTilde)
    have hpos : 0 < ⟪g, g⟫ := real_inner_self_eq_norm_sq g ▸ sq_pos_of_pos (norm_pos_iff.2 hne)
    have hle := hmin (-g); have hneg : ⟪g, -g⟫ = -⟪g, g⟫ := inner_neg_right g g
    have hsplit : ⟪g, -g⟫ = ⟪gφ p, -g⟫ - ⟪α⁻¹ • (xTilde - p), -g⟫ := by
      simp only [g, inner_add_left, inner_neg_right, real_inner_smul_left]
      rw [show p - xTilde = -(xTilde - p) by abel, inner_neg_left]; ring
    linarith
  · intro heq; rw [← show gφ p = α⁻¹ • (xTilde - p) from by
      rw [eq_neg_of_add_eq_zero_left heq, ← smul_neg, neg_sub], TauCeti.mem_subdifferential_coe_iff]
    intro Z; have h1 := inner_sub_le_of_convexOn_hasGradientAt hconv hgrad p Z
    rw [innerₗ_apply_apply, inner_sub_left, real_inner_comm (gφ p) Z, real_inner_comm (gφ p) p]
    simpa [inner_sub_right] using h1

/-! ### Section 4.2: Quadratic Convergence, Companion System, and Gelfand's Rule -/
section QuadraticConvergence
/-- Quadratic objective `(1 / 2) * ⟪x, Q x⟫`. -/
noncomputable def quadObj {n : ℕ} (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := (1 / 2 : ℝ) * ⟪x, Q x⟫
/-- Value of `quadObj Q` at the origin equals `0`. -/
@[simp] lemma quadObj_zero {n : ℕ} (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    quadObj Q 0 = 0 := by simp [quadObj]
/-- Continuous linear operator on Euclidean space induced by an `n × n` matrix. -/
noncomputable def quadOpOfMatrix {n : ℕ} (Qmat : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Qmat.toEuclideanLin.toContinuousLinearMap
/-- Symmetry of `quadOpOfMatrix` induced by a symmetric matrix. -/
lemma isSymmetric_quadOpOfMatrix {n : ℕ} {Qmat : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qmat.IsSymm) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪quadOpOfMatrix Qmat x, y⟫ = ⟪x, quadOpOfMatrix Qmat y⟫ := by
  simp only [quadOpOfMatrix, LinearMap.coe_toContinuousLinearMap', PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [hQ.apply j i]; ring
/-- Gradient of `quadObj Q` at `x` is `Q x` when `Q` is symmetric. -/
theorem hasGradientAt_quadObj {n : ℕ} {Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hQ_symm : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) (x : EuclideanSpace ℝ (Fin n)) : HasGradientAt
    (quadObj Q) (Q x) x := by
  rw [show quadObj Q = fun y ↦ (1 / 2 : ℝ) * ⟪y, Q y⟫ from rfl, hasGradientAt_iff_hasFDerivAt]
  refine (((hasFDerivAt_id x).inner ℝ Q.hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext u; simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
    ContinuousLinearMap.comp_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, id_eq]; rw [← hQ_symm x u, real_inner_comm u (Q x)]; ring
/-- Global convexity of `quadObj Q` for symmetric positive semidefinite `Q`. -/
theorem convexOn_quadObj {n : ℕ} {Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hQ_symm : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) (hQ_psd : ∀ x, 0 ≤ ⟪x, Q x⟫) :
    ConvexOn ℝ Set.univ (quadObj Q) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [quadObj, smul_eq_mul]
  have hcross : ⟪x, Q y⟫ = ⟪y, Q x⟫ := by rw [← hQ_symm x y, real_inner_comm]
  have hlin : ⟪x - y, Q (x - y)⟫ = ⟪x, Q x⟫ - 2 * ⟪x, Q y⟫ + ⟪y, Q y⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hcross]; ring
  have hcomb : ⟪a • x + b • y, Q (a • x + b • y)⟫ = a ^ 2 * ⟪x, Q x⟫ + 2 * a * b * ⟪x, Q y⟫ +
      b ^ 2 * ⟪y, Q y⟫ := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hcross]; ring
  have hsub : a * b * ⟪x - y, Q (x - y)⟫ = (a + b) * (a * ⟪x, Q x⟫ + b * ⟪y, Q y⟫) -
      ⟪a • x + b • y, Q (a • x + b • y)⟫ := by rw [hcomb, hlin]; ring
  rw [hab, one_mul] at hsub; nlinarith [hQ_psd (x - y), mul_nonneg ha hb]
/-- Operator and co-coercive bounds for symmetric PSD `Q` with `⟪x, Q x⟫ ≤ L ‖x‖^2`. -/
lemma norm_sq_le_mul_inner_of_symm_bounds {n : ℕ}
    {Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hQ_symm : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) {L : ℝ} (hQ_psd : ∀ x, 0 ≤ ⟪x, Q x⟫)
    (hQ_le : ∀ x, ⟪x, Q x⟫ ≤ L * ‖x‖ ^ 2) (x : EuclideanSpace ℝ (Fin n)) :
    ‖Q x‖ ^ 2 ≤ L * ⟪x, Q x⟫ ∧ ‖Q x‖ ≤ L * ‖x‖ := by
  by_cases hx : x = 0; · subst hx; simp
  have hL : 0 ≤ L :=
    nonneg_of_mul_nonneg_left ((hQ_psd x).trans (hQ_le x)) (sq_pos_of_pos (norm_pos_iff.2 hx))
  have hinner_sq : ‖Q x‖ ^ 2 ≤ L * ⟪x, Q x⟫ := by
    by_cases hQx : Q x = 0; · simp [hQx]
    have hb_pos : 0 < ‖Q x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hQx)
    let a : ℝ := ⟪Q x, Q (Q x)⟫; let b : ℝ := ‖Q x‖ ^ 2; let c : ℝ := ⟪x, Q x⟫
    have hpoly (t : ℝ) : 0 ≤ a + 2 * t * b + t ^ 2 * c := by
      have h0 := hQ_psd (Q x + t • x)
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right] at h0
      rw [← hQ_symm x (Q x), real_inner_self_eq_norm_sq] at h0; dsimp only [a, b, c]; linarith
    have hc_pos : 0 < c := (hQ_psd x).lt_of_ne' fun hc0 ↦ by
      have h := hpoly (-(a + 1) / (2 * b))
      rw [show c = 0 from hc0, mul_zero, add_zero] at h; have hne : b ≠ 0 := hb_pos.ne'
      have hc2 : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp [hne]
      linarith
    have hmin := hpoly (-b / c)
    rw [show a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = a - b ^ 2 / c by
      field_simp [hc_pos.ne']; ring] at hmin
    have hbc : b ^ 2 ≤ (L * b) * c := ((mul_le_mul_of_nonneg_right (sub_nonneg.1 hmin)
      hc_pos.le).trans_eq' (div_mul_cancel₀ _ hc_pos.ne')).trans
      (mul_le_mul_of_nonneg_right (hQ_le (Q x)) hc_pos.le)
    exact le_of_mul_le_mul_left (by nlinarith) hb_pos
  exact ⟨hinner_sq, (abs_le_of_sq_le_sq' (by rw [mul_pow]; nlinarith [hinner_sq, hQ_le x])
    (mul_nonneg hL (norm_nonneg x))).2⟩
/-- Inner quadratic contraction operator `A = (1 - α / β) I - α Q`. -/
noncomputable def quadStepA {n : ℕ} (α β : ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (1 - α / β) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - α • Q
/-- Accumulated history-injection operator `B = (α / β) ∑ j < m, A ^ j`. -/
noncomputable def quadStepB {n : ℕ} (m : ℕ) (α β : ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (α / β) • ∑ j ∈ Finset.range m, (quadStepA α β Q) ^ j
/-- Optimal inner step `α = 2β / (2 + βL)` achieves sharper `1 - 2/(βL + 2)` factor. -/
theorem norm_quadStepA_le_optimal {n : ℕ}
    {Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hQ_symm : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) {L β : ℝ} (hL : 0 ≤ L) (hβ : 0 < β)
    (hQ_psd : ∀ x, 0 ≤ ⟪x, Q x⟫) (hQ_le : ∀ x, ⟪x, Q x⟫ ≤ L * ‖x‖ ^ 2)
    (u : EuclideanSpace ℝ (Fin n)) : let α := 2 * β / (2 + β * L)
    ‖quadStepA α β Q u‖ ≤ (1 - 2 / (β * L + 2)) * ‖u‖ ∧
      ‖quadStepA α β Q u‖ ≤ (1 - 1 / (β * L + 1)) * ‖u‖ := by
  intro α; have hden : 0 < 2 + β * L := by positivity
  have hα : 0 < α := div_pos (by positivity) hden
  have hfac_eq : 1 - α / β = α * L / 2 := by dsimp [α]; field_simp; ring
  have hfac_val : 1 - α / β = 1 - 2 / (β * L + 2) := by dsimp [α]; field_simp; ring
  have hfac_nn : 0 ≤ 1 - 2 / (β * L + 2) := by rw [← hfac_val, hfac_eq]; positivity
  have hAu : quadStepA α β Q u = (α / 2) • (L • u - (2 : ℝ) • Q u) := by
    simp only [quadStepA, sub_apply, smul_apply, ContinuousLinearMap.id_apply, hfac_eq, smul_sub,
      smul_smul]; rw [show α / 2 * L = α * L / 2 by ring, show α / 2 * 2 = α by ring]
  have hQ_bound := (norm_sq_le_mul_inner_of_symm_bounds hQ_symm hQ_psd hQ_le u).1
  have hsq : ‖quadStepA α β Q u‖ ^ 2 ≤ ((1 - 2 / (β * L + 2)) * ‖u‖) ^ 2 := by
    rw [hAu, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, norm_sub_sq_real,
      norm_smul, norm_smul, Real.norm_of_nonneg hL, Real.norm_of_nonneg (by norm_num),
      real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, mul_pow, ← hfac_val, hfac_eq]
    nlinarith [sq_nonneg α]
  have hopt : ‖quadStepA α β Q u‖ ≤ (1 - 2 / (β * L + 2)) * ‖u‖ :=
    (abs_le_of_sq_le_sq' (by linarith) (mul_nonneg hfac_nn (norm_nonneg u))).2
  refine ⟨hopt, hopt.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))⟩
  rw [sub_le_sub_iff_left, div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith [mul_nonneg hβ.le hL]
/-- Exact closed form for `m` inner gradient steps on a quadratic proximal subproblem. -/
theorem quad_inner_iterate_eq {n : ℕ} (α β : ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (xTilde u₀ : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    (fun u ↦ u - α • (Q u + β⁻¹ • (u - xTilde)))^[m] u₀ =
      (quadStepA α β Q ^ m) u₀ + quadStepB m α β Q xTilde := by
  have hstep (u : EuclideanSpace ℝ (Fin n)) : u - α • (Q u + β⁻¹ • (u - xTilde)) =
      quadStepA α β Q u + (α / β) • xTilde := by
    simp only [quadStepA, sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_add, smul_sub,
      sub_smul, one_smul, smul_smul, div_eq_mul_inv]; abel
  induction m with
  | zero => simp [quadStepB]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, hstep, map_add, quadStepB, quadStepB,
      Finset.sum_range_succ', pow_zero]
    simp only [smul_apply, sum_apply, add_apply, one_apply_eq_self, map_smul, map_sum]
    rw [smul_add (α / β) _ xTilde, add_assoc, show (quadStepA α β Q) ((quadStepA α β Q ^ m) u₀) =
      (quadStepA α β Q ^ (m + 1)) u₀ by rw [pow_succ']; rfl]
    congr 3; exact Finset.sum_congr rfl fun i _ ↦ (by rw [pow_succ']; rfl)
/-- First-order optimality condition characterizing `proxOp (quadObj Q) β xTilde`. -/
theorem proxOp_quadObj_eq_iff {n : ℕ}
    {Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hQ_symm : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) (hQ_psd : ∀ x, 0 ≤ ⟪x, Q x⟫) {β : ℝ}
    (hβ : 0 < β) (p xTilde : EuclideanSpace ℝ (Fin n)) :
    p = proxOp (quadObj Q) β xTilde ↔ Q p + β⁻¹ • (p - xTilde) = 0 := by
  rw [proxOp_def]
  exact eq_proximalMap_coe_iff_grad_eq (convexOn_quadObj hQ_symm hQ_psd)
    (hasGradientAt_quadObj hQ_symm) hβ p xTilde
/-- Error propagation `u_m - x_* = A^m (u_0 - x_*)` for inner quadratic gradient steps. -/
lemma quad_inner_iterate_sub_proxOp_eq {n : ℕ} (α : ℝ) {β : ℝ} (hβ : 0 < β)
    {Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hQ_symm : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) (hQ_psd : ∀ x, 0 ≤ ⟪x, Q x⟫)
    (xTilde u₀ : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    (fun u ↦ u - α • (Q u + β⁻¹ • (u - xTilde)))^[m] u₀ - proxOp (quadObj Q) β xTilde =
      (quadStepA α β Q ^ m) (u₀ - proxOp (quadObj Q) β xTilde) := by
  set xStar := proxOp (quadObj Q) β xTilde
  have hxStar : Q xStar + β⁻¹ • (xStar - xTilde) = 0 :=
    (proxOp_quadObj_eq_iff hQ_symm hQ_psd hβ xStar xTilde).1 rfl
  have hstep (u : EuclideanSpace ℝ (Fin n)) :
      u - α • (Q u + β⁻¹ • (u - xTilde)) - xStar = quadStepA α β Q (u - xStar) := by
    rw [← add_zero (u - α • (Q u + β⁻¹ • (u - xTilde)) - xStar), ← smul_zero α, ← hxStar]
    simp only [quadStepA, sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_add, smul_sub,
      sub_smul, one_smul, smul_smul, map_sub, div_eq_mul_inv]
    abel
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', hstep, ih, pow_succ']; rfl
/-- Linear contraction of `m` inner gradient steps with `α = 2β / (2 + βL)` toward
`proxOp (quadObj Q) β xTilde` from any starting point `u₀`. -/
theorem norm_quad_inner_iterate_sub_proxOp_le {n : ℕ}
    {Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hQ_symm : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) {L β : ℝ} (hL : 0 ≤ L) (hβ : 0 < β)
    (hQ_psd : ∀ x, 0 ≤ ⟪x, Q x⟫) (hQ_le : ∀ x, ⟪x, Q x⟫ ≤ L * ‖x‖ ^ 2)
    (xTilde u₀ : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    let α := 2 * β / (2 + β * L)
    let xStar := proxOp (quadObj Q) β xTilde
    ‖(fun u ↦ u - α • (Q u + β⁻¹ • (u - xTilde)))^[m] u₀ - xStar‖ ≤
        (1 - 2 / (β * L + 2)) ^ m * ‖u₀ - xStar‖ ∧
      ‖(fun u ↦ u - α • (Q u + β⁻¹ • (u - xTilde)))^[m] u₀ - xStar‖ ≤
        (1 - 1 / (β * L + 1)) ^ m * ‖u₀ - xStar‖ := by
  intro α xStar
  rw [quad_inner_iterate_sub_proxOp_eq α hβ hQ_symm hQ_psd xTilde u₀ m]
  have hden : 0 < 2 + β * L := by positivity
  have hr1_nn : 0 ≤ 1 - 2 / (β * L + 2) := by
    rw [show (1 : ℝ) - 2 / (β * L + 2) = β * L / (β * L + 2) by field_simp; ring]
    positivity
  have hr12 : 1 - 2 / (β * L + 2) ≤ 1 - 1 / (β * L + 1) := by
    rw [sub_le_sub_iff_left, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hβ.le hL]
  have hpow (v : EuclideanSpace ℝ (Fin n)) :
      ‖(quadStepA α β Q ^ m) v‖ ≤ (1 - 2 / (β * L + 2)) ^ m * ‖v‖ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact ((norm_quadStepA_le_optimal hQ_symm hL hβ hQ_psd hQ_le _).1).trans
        ((mul_le_mul_of_nonneg_left ih hr1_nn).trans_eq (by rw [← mul_assoc, pow_succ']))
  refine ⟨hpow (u₀ - xStar), (hpow (u₀ - xStar)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hr1_nn hr12 m) (norm_nonneg _))⟩
/-- Optimal `m`-step inner gradient iteration from `xTilde` satisfies `IsApproxProxContractive`
with sharp factor `(1 - 2 / (βL + 2))^m` (and hence `(1 - 1 / (βL + 1))^m`). -/
theorem isApproxProxContractive_quad_optimal {n : ℕ}
    {Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hQ_symm : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) {L β : ℝ} (hL : 0 ≤ L) (hβ : 0 < β)
    (hQ_psd : ∀ x, 0 ≤ ⟪x, Q x⟫) (hQ_le : ∀ x, ⟪x, Q x⟫ ≤ L * ‖x‖ ^ 2)
    (xTilde : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    let α := 2 * β / (2 + β * L)
    let xNext := (fun u ↦ u - α • (Q u + β⁻¹ • (u - xTilde)))^[m] xTilde
    IsApproxProxContractive (quadObj Q) β ((1 - 2 / (β * L + 2)) ^ m) xTilde xNext ∧
      IsApproxProxContractive (quadObj Q) β ((1 - 1 / (β * L + 1)) ^ m) xTilde xNext := by
  intro α xNext; rw [isApproxProxContractive_iff, isApproxProxContractive_iff]
  exact norm_quad_inner_iterate_sub_proxOp_le hQ_symm hL hβ hQ_psd hQ_le xTilde xTilde m
/-- Stacked `τ`-step Euclidean state space `(EuclideanSpace ℝ (Fin n)) ^ τ`. -/
abbrev QuadStateSpace (τ n : ℕ) := PiLp 2 (fun _ : Fin τ ↦ EuclideanSpace ℝ (Fin n))
/-- Stacked `τ`-step history vector `[x(k+τ), ..., x(k+1)]`. -/
noncomputable def quadState {τ n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    QuadStateSpace τ n := WithLp.toLp 2 (fun r : Fin τ ↦ x (k + τ - r.1))
/-- Coordinate extraction of `quadState`. -/
@[simp] lemma quadState_apply {τ n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) (r : Fin τ) :
    quadState x k r = x (k + τ - r.1) := by rfl
/-- Block companion operator `M` on `QuadStateSpace τ n` for multi-step quadratic updates. -/
noncomputable def quadCompanionOp {τ n : ℕ}
    (A_pow B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (ξ : Fin τ → ℝ) :
    QuadStateSpace τ n →L[ℝ] QuadStateSpace τ n :=
  ({ toFun := fun z ↦ WithLp.toLp 2 fun r : Fin τ ↦
       if r.1 = 0 then A_pow (z r) + B (bdfMixWindow ξ (fun i ↦ z ⟨τ - 1 - i.1, by omega⟩))
       else z ⟨r.1 - 1, by omega⟩
     map_add' := fun u v ↦ PiLp.ext fun r ↦ by
       by_cases hr : r.1 = 0 <;>
         simp [hr, bdfMixWindow_apply, Finset.sum_add_distrib, smul_add, map_add, add_add_add_comm]
     map_smul' := fun c u ↦ PiLp.ext fun r ↦ by
       by_cases hr : r.1 = 0
       · simp only [hr, ↓reduceIte, PiLp.smul_apply, map_smul, bdfMixWindow_apply, smul_add,
           RingHom.id_apply]
         congr 1; rw [← map_smul B c, Finset.smul_sum]; congr 1
         exact Finset.sum_congr rfl fun i _ ↦ smul_comm (ξ i) c _
       · simp [hr] } : QuadStateSpace τ n →ₗ[ℝ] QuadStateSpace τ n).toContinuousLinearMap
/-- Top block action of `quadCompanionOp`. -/
@[simp] lemma quadCompanionOp_apply_zero {τ n : ℕ} [NeZero τ]
    (A_pow B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (ξ : Fin τ → ℝ)
    (z : QuadStateSpace τ n) : quadCompanionOp A_pow B ξ z 0 = A_pow (z 0) +
      B (bdfMixWindow ξ (fun i ↦ z ⟨τ - 1 - i.1, by omega⟩)) := by simp [quadCompanionOp]
/-- Shift block action of `quadCompanionOp` for indices `r ≥ 1`. -/
@[simp] lemma quadCompanionOp_apply_succ {τ n : ℕ}
    (A_pow B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (ξ : Fin τ → ℝ)
    (z : QuadStateSpace τ n) {r : Fin τ} (hr : r.1 ≠ 0) :
    quadCompanionOp A_pow B ξ z r = z ⟨r.1 - 1, by omega⟩ := by simp [quadCompanionOp, hr]
/-- Companion matrix evolution `z(k+1) = M z(k)` for quadratic multi-step iterates. -/
theorem quadState_succ_eq_quadCompanionOp {τ n : ℕ} (hτ : 1 ≤ τ)
    (A_pow B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (ξ : Fin τ → ℝ)
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ k, x (k + τ + 1) = A_pow (x (k + τ)) + B (multistepMix ξ x (k + τ))) (k : ℕ) :
    quadState x (k + 1) = quadCompanionOp A_pow B ξ (quadState x k) := by
  refine PiLp.ext fun r ↦ ?_; by_cases hr : r.1 = 0
  · have h0 : r = ⟨0, hτ⟩ := Fin.ext hr; subst h0; have : NeZero τ := ⟨by omega⟩
    change x (k + 1 + τ - 0) = quadCompanionOp A_pow B ξ (quadState x k) 0
    rw [quadCompanionOp_apply_zero, tsub_zero, show k + 1 + τ = k + τ + 1 by omega, hx k,
      multistepMix_add]
    congr 2; simp only [bdfMixWindow_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [quadState_apply, show k + τ - (τ - 1 - i.1) = k + 1 + i.1 by omega]
  · simp only [quadState_apply, quadCompanionOp_apply_succ _ _ _ _ hr]
    rw [show k + 1 + τ - r.1 = k + τ - (r.1 - 1) by omega]
/-- Power formula `z(k) = M ^ k z(0)` for quadratic multi-step iterates. -/
theorem quadState_eq_pow_quadCompanionOp {τ n : ℕ} (hτ : 1 ≤ τ)
    (A_pow B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (ξ : Fin τ → ℝ)
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ k, x (k + τ + 1) = A_pow (x (k + τ)) + B (multistepMix ξ x (k + τ))) (k : ℕ) :
    quadState x k = (quadCompanionOp A_pow B ξ ^ k) (quadState x 0) := by
  induction k with
  | zero => simp
  | succ k ih => rw [quadState_succ_eq_quadCompanionOp hτ A_pow B ξ hx k, ih, pow_succ']; rfl
/-- Every companion operator of order `τ ≥ 2` on `n ≥ 1` has `‖M‖ ≥ 1`. -/
theorem one_le_opNorm_quadCompanionOp {τ n : ℕ} (hτ : 2 ≤ τ) (hn : 1 ≤ n)
    (A_pow B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (ξ : Fin τ → ℝ) :
    1 ≤ ‖quadCompanionOp A_pow B ξ‖ := by
  let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j : Fin n ↦ if j.1 = 0 then 1 else 0
  have he₀ : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Finset.sum_eq_single ⟨0, hn⟩ _
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    · simp [e₀]
    · intro j _ hj; simp [e₀, show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)]
  let z : QuadStateSpace τ n := WithLp.toLp 2 fun r : Fin τ ↦ if r.1 = 0 then e₀ else 0
  have hz : ‖z‖ = 1 := by
    rw [PiLp.norm_eq_of_L2, Finset.sum_eq_single ⟨0, by omega⟩ _
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    · simp [z, he₀]
    · intro r _ hr; simp [z, show r.1 ≠ 0 from fun h ↦ hr (Fin.ext h)]
  have hle : ‖quadCompanionOp A_pow B ξ z ⟨1, hτ⟩‖ ^ 2 ≤ ‖quadCompanionOp A_pow B ξ z‖ ^ 2 := by
    conv_rhs => rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (f := fun r : Fin τ ↦ ‖quadCompanionOp A_pow B ξ z r‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨1, hτ⟩ : Fin τ))
  rw [quadCompanionOp_apply_succ A_pow B ξ z (by simp),
    show z ⟨1 - 1, by omega⟩ = e₀ by simp [z], he₀, one_pow] at hle
  have hz1 : 1 ≤ ‖quadCompanionOp A_pow B ξ z‖ :=
    (abs_le_of_sq_le_sq' (by linarith) (norm_nonneg _)).2
  exact hz1.trans (by simpa [hz] using (quadCompanionOp A_pow B ξ).le_opNorm z)
/-- Complexified `τ`-step state space for spectral radius and Gelfand analysis. -/
abbrev QuadStateSpaceℂ (τ n : ℕ) := PiLp 2 (fun _ : Fin τ ↦ EuclideanSpace ℂ (Fin n))
/-- Real part projection from `QuadStateSpaceℂ τ n` to `QuadStateSpace τ n`. -/
def realPartVec {τ n : ℕ} (w : QuadStateSpaceℂ τ n) : QuadStateSpace τ n :=
  WithLp.toLp 2 fun r ↦ WithLp.toLp 2 fun i ↦ (w r i).re
/-- Imaginary part projection from `QuadStateSpaceℂ τ n` to `QuadStateSpace τ n`. -/
def imagPartVec {τ n : ℕ} (w : QuadStateSpaceℂ τ n) : QuadStateSpace τ n :=
  WithLp.toLp 2 fun r ↦ WithLp.toLp 2 fun i ↦ (w r i).im
/-- Complex vector formed from real and imaginary `QuadStateSpace τ n` parts. -/
def complexifyVec {τ n : ℕ} (u v : QuadStateSpace τ n) : QuadStateSpaceℂ τ n :=
  WithLp.toLp 2 fun r ↦ WithLp.toLp 2 fun i ↦ (u r i : ℂ) + Complex.I * (v r i : ℂ)
private lemma norm_sq_complexifyVec {τ n : ℕ} (u v : QuadStateSpace τ n) :
    ‖complexifyVec u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have hterm (r : Fin τ) : ‖complexifyVec u v r‖ ^ 2 = ‖u r‖ ^ 2 + ‖v r‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Complex.normSq_eq_norm_sq, complexifyVec,
      PiLp.toLp_apply, PiLp.toLp_apply, mul_comm Complex.I, Complex.normSq_add_mul_I]
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp_rw [hterm]; rw [Finset.sum_add_distrib]
private lemma norm_sq_realPart_add_imagPart {τ n : ℕ} (w : QuadStateSpaceℂ τ n) :
    ‖realPartVec w‖ ^ 2 + ‖imagPartVec w‖ ^ 2 = ‖w‖ ^ 2 := by
  conv_rhs => rw [← show complexifyVec (realPartVec w) (imagPartVec w) = w from by
    ext r i; simp only [complexifyVec, realPartVec, imagPartVec, PiLp.toLp_apply]
    rw [mul_comm Complex.I]; exact Complex.re_add_im (w r i), norm_sq_complexifyVec]
/-- Complexification of a real linear operator on `QuadStateSpace τ n`. -/
noncomputable def complexifyQuadOp {τ n : ℕ} (M : QuadStateSpace τ n →L[ℝ] QuadStateSpace τ n) :
    QuadStateSpaceℂ τ n →L[ℂ] QuadStateSpaceℂ τ n :=
  ({ toFun := fun w ↦ complexifyVec (M (realPartVec w)) (M (imagPartVec w))
     map_add' := fun w₁ w₂ ↦ by
       rw [show realPartVec (w₁ + w₂) = realPartVec w₁ + realPartVec w₂ from by
         ext r i; simp [realPartVec], show imagPartVec (w₁ + w₂) = imagPartVec w₁ + imagPartVec w₂
         from by ext r i; simp [imagPartVec], map_add, map_add]
       ext r i; apply Complex.ext <;> simp [complexifyVec]
     map_smul' := fun c w ↦ by
       rw [show realPartVec (c • w) = c.re • realPartVec w - c.im • imagPartVec w from by
         ext r i; simp [realPartVec, imagPartVec, Complex.mul_re],
         show imagPartVec (c • w) = c.im • realPartVec w + c.re • imagPartVec w from by
         ext r i; simp [realPartVec, imagPartVec, Complex.mul_im]; ring,
         map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
       ext r i; apply Complex.ext <;> simp [complexifyVec, Complex.mul_re, Complex.mul_im]; ring } :
    QuadStateSpaceℂ τ n →ₗ[ℂ] QuadStateSpaceℂ τ n).toContinuousLinearMap
@[simp] private lemma complexifyQuadOp_apply {τ n : ℕ}
    (M : QuadStateSpace τ n →L[ℝ] QuadStateSpace τ n) (w : QuadStateSpaceℂ τ n) :
    complexifyQuadOp M w = complexifyVec (M (realPartVec w)) (M (imagPartVec w)) := rfl
@[simp] private lemma realPartVec_complexifyVec {τ n : ℕ} (u v : QuadStateSpace τ n) :
    realPartVec (complexifyVec u v) = u := by ext r i; simp [realPartVec, complexifyVec]
@[simp] private lemma imagPartVec_complexifyVec {τ n : ℕ} (u v : QuadStateSpace τ n) :
    imagPartVec (complexifyVec u v) = v := by ext r i; simp [imagPartVec, complexifyVec]
/-- Complexification commutes with operator powers. -/
theorem complexifyQuadOp_pow {τ n : ℕ} (M : QuadStateSpace τ n →L[ℝ] QuadStateSpace τ n)
    (k : ℕ) : (complexifyQuadOp M) ^ k = complexifyQuadOp (M ^ k) := by
  induction k with
  | zero => ext w r i; apply Complex.ext <;> simp [realPartVec, imagPartVec, complexifyVec]
  | succ k ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ih]
    ext w; simp [ContinuousLinearMap.comp_apply]
/-- Operator norm equality `‖complexifyQuadOp (M ^ k)‖ = ‖M ^ k‖`. -/
theorem opNorm_complexifyQuadOp_pow {τ n : ℕ} (M : QuadStateSpace τ n →L[ℝ] QuadStateSpace τ n)
    (k : ℕ) : ‖(complexifyQuadOp M) ^ k‖ = ‖M ^ k‖ := by
  rw [complexifyQuadOp_pow]; refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    have h1 := pow_le_pow_left₀ (norm_nonneg _) ((M ^ k).le_opNorm (realPartVec w)) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) ((M ^ k).le_opNorm (imagPartVec w)) 2
    rw [mul_pow] at h1 h2
    have hsq : ‖complexifyQuadOp (M ^ k) w‖ ^ 2 ≤ (‖M ^ k‖ * ‖w‖) ^ 2 := by
      rw [complexifyQuadOp_apply, norm_sq_complexifyVec, mul_pow,
        ← norm_sq_realPart_add_imagPart w, mul_add]; linarith
    exact (abs_le_of_sq_le_sq' (by linarith) (mul_nonneg (norm_nonneg _) (norm_nonneg w))).2
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
    have hw : ‖complexifyVec u 0‖ = ‖u‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg u)).1 (by simp [norm_sq_complexifyVec])
    have hmap : ‖complexifyQuadOp (M ^ k) (complexifyVec u 0)‖ = ‖(M ^ k) u‖ := by
      simp only [complexifyQuadOp_apply, realPartVec_complexifyVec, imagPartVec_complexifyVec,
        map_zero]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by simp [norm_sq_complexifyVec])
    rw [← hmap, ← hw]; exact (complexifyQuadOp (M ^ k)).le_opNorm (complexifyVec u 0)
/-- Gelfand spectral radius limit `‖M ^ k‖^(1/k) → ρ(Mℂ)` for companion operators. -/
theorem tendsto_opNorm_pow_one_div_spectralRadius {τ n : ℕ}
    (M : QuadStateSpace τ n →L[ℝ] QuadStateSpace τ n) : Tendsto (fun k : ℕ ↦ ‖M ^ k‖ ^ (k : ℝ)⁻¹)
    atTop (𝓝 (spectralRadius ℂ (complexifyQuadOp M)).toReal) := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.toReal_ofReal (gelfandRadius_nonneg _)]
  simpa only [opNorm_complexifyQuadOp_pow] using tendsto_gelfandRadius (complexifyQuadOp M)
/-- Geometric norm bound `‖M ^ k‖ ≤ C ρ ^ k` whenever `ρ(Mℂ) < ρ`. -/
theorem norm_quadCompanionOp_pow_le_of_spectralRadius_lt {τ n : ℕ}
    (M : QuadStateSpace τ n →L[ℝ] QuadStateSpace τ n) {ρ : ℝ}
    (hρ : (spectralRadius ℂ (complexifyQuadOp M)).toReal < ρ) :
    ∃ C > 0, ∀ (k : ℕ) (z₀ : QuadStateSpace τ n), ‖(M ^ k) z₀‖ ≤ C * ρ ^ k * ‖z₀‖ := by
  have hgr : gelfandRadius (complexifyQuadOp M) < ρ := by
    rwa [spectrum.spectralRadius_eq_gelfandRadius,
      ENNReal.toReal_ofReal (gelfandRadius_nonneg _)] at hρ
  obtain ⟨C, hC, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (complexifyQuadOp M) hgr
  exact ⟨C, hC, fun k z₀ ↦ ((M ^ k).le_opNorm z₀).trans (mul_le_mul_of_nonneg_right
    (by simpa [opNorm_complexifyQuadOp_pow] using hbound k) (norm_nonneg z₀))⟩
/-- Linear geometric convergence `z(k) → 0` when the companion spectral radius is `< 1`. -/
theorem tendsto_quadState_zero_of_spectralRadius_lt_one {τ n : ℕ} (hτ : 1 ≤ τ)
    (A_pow B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (ξ : Fin τ → ℝ)
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ k, x (k + τ + 1) = A_pow (x (k + τ)) + B (multistepMix ξ x (k + τ)))
    (hsr : spectralRadius ℂ (complexifyQuadOp (quadCompanionOp A_pow B ξ)) < 1) : ∃ C > 0, ∃ ρ : ℝ,
    0 < ρ ∧ ρ < 1 ∧ (∀ k, ‖quadState (τ := τ) x k‖ ≤ C * ρ ^ k * ‖quadState (τ := τ) x 0‖) ∧
      Tendsto (fun k ↦ quadState (τ := τ) x k) atTop (𝓝 0) := by
  let M := quadCompanionOp A_pow B ξ
  have hlt1 : (spectralRadius ℂ (complexifyQuadOp M)).toReal < 1 := by
    simpa [M] using ENNReal.toReal_strict_mono ENNReal.one_ne_top hsr
  let r := ((spectralRadius ℂ (complexifyQuadOp M)).toReal + 1) / 2
  have hnn : 0 ≤ (spectralRadius ℂ (complexifyQuadOp M)).toReal := ENNReal.toReal_nonneg
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  obtain ⟨C, hC, hbound⟩ := norm_quadCompanionOp_pow_le_of_spectralRadius_lt M
    (by dsimp [r]; linarith : (spectralRadius ℂ (complexifyQuadOp M)).toReal < r)
  have hb (k : ℕ) : ‖quadState (τ := τ) x k‖ ≤ C * r ^ k * ‖quadState (τ := τ) x 0‖ := by
    rw [quadState_eq_pow_quadCompanionOp hτ A_pow B ξ hx k]; exact hbound k (quadState x 0)
  refine ⟨C, hC, r, hr_pos, hr_lt, hb,
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hb ?_)⟩
  simpa only [mul_zero, zero_mul] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le
    hr_lt).const_mul C).mul_const ‖quadState (τ := τ) x 0‖
/-- Geometric convergence to `0` for `m`-step inner-gradient multi-step quadratic iterates
whenever the companion operator satisfies `ρ(M) < 1`. -/
theorem tendsto_quad_inner_iterate_zero_of_spectralRadius_lt_one {τ n : ℕ} (hτ : 1 ≤ τ)
    (m : ℕ) (α β : ℝ) (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ : Fin τ → ℝ) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ k, x (k + τ + 1) = (fun u ↦ u - α • (Q u + β⁻¹ •
      (u - multistepMix ξ x (k + τ))))^[m] (x (k + τ)))
    (hsr : spectralRadius ℂ (complexifyQuadOp (quadCompanionOp (quadStepA α β Q ^ m)
      (quadStepB m α β Q) ξ)) < 1) :
    ∃ C > 0, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      (∀ k, ‖quadState (τ := τ) x k‖ ≤ C * ρ ^ k * ‖quadState (τ := τ) x 0‖) ∧
      (∀ k, ‖x (k + τ)‖ ≤ C * ρ ^ k * ‖quadState (τ := τ) x 0‖) ∧
      Tendsto (fun k ↦ quadState (τ := τ) x k) atTop (𝓝 0) ∧
      Tendsto x atTop (𝓝 0) := by
  have hx' : ∀ k, x (k + τ + 1) = (quadStepA α β Q ^ m) (x (k + τ)) +
      quadStepB m α β Q (multistepMix ξ x (k + τ)) := fun k ↦
    (hx k).trans (quad_inner_iterate_eq α β Q _ _ m)
  obtain ⟨C, hC, ρ, hρ0, hρ1, hstate, htend⟩ :=
    tendsto_quadState_zero_of_spectralRadius_lt_one hτ (quadStepA α β Q ^ m)
      (quadStepB m α β Q) ξ hx' hsr
  have hx_bound (k : ℕ) : ‖x (k + τ)‖ ≤ C * ρ ^ k * ‖quadState (τ := τ) x 0‖ := by
    have h0 : x (k + τ) = quadState (τ := τ) x k ⟨0, hτ⟩ := by simp [quadState_apply]
    exact h0 ▸ (PiLp.norm_apply_le (quadState (τ := τ) x k) ⟨0, hτ⟩).trans (hstate k)
  have htend_shift : Tendsto (fun k ↦ x (k + τ)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hx_bound (by
      simpa only [mul_zero, zero_mul] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le
        hρ1).const_mul C).mul_const ‖quadState (τ := τ) x 0‖))
  exact ⟨C, hC, ρ, hρ0, hρ1, hstate, hx_bound, htend,
    (tendsto_add_atTop_iff_nat τ).1 htend_shift⟩
section Section42Counterexamples
/-- Counterexample showing step `α = β / (2 + β L)` breaks the stated `1 - 1/(βL+1)` bound. -/
theorem counterexample_quad_stepSize_line64 : ∃
    (Q : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (L β : ℝ)
    (xTilde : EuclideanSpace ℝ (Fin 1)), (∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) ∧ (∀ x, 0 ≤ ⟪x, Q x⟫) ∧
    (∀ x, ⟪x, Q x⟫ ≤ L * ‖x‖ ^ 2) ∧ 0 < β ∧ 0 ≤ L ∧ let α_typo := β / (2 + β * L);
      let xStar := proxOp (quadObj Q) β xTilde
      ‖quadStepA α_typo β Q xTilde + (α_typo / β) • xTilde - xStar‖ >
        (1 - 1 / (β * L + 1)) * ‖xTilde - xStar‖ := by
  let Q : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (1 / 10 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  refine ⟨Q, 1, 1, vec1 1, fun x y ↦ by simp [Q, real_inner_smul_left, real_inner_smul_right],
    fun x ↦ by simp [Q, real_inner_smul_right],
    fun x ↦ by simp [Q, real_inner_smul_right]; nlinarith [sq_nonneg ‖x‖],
    by norm_num, by norm_num, ?_⟩
  intro α_typo xStar
  have hα : α_typo = 1 / 3 := by dsimp [α_typo]; norm_num
  have hxStar : xStar = vec1 (10 / 11) := by
    rw [show xStar = proxOp (quadObj Q) 1 (vec1 1) from rfl, proxOp_def]
    exact proximalMap_vec1_of_sq (by norm_num) (11 / 20)
      (by norm_num) fun t ↦ by simp only [quadObj, Q, smul_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_right, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_one, vec1_apply]; nlinarith
  rw [show quadStepA α_typo 1 Q (vec1 1) + (α_typo / 1) • vec1 1 = vec1 (29 / 30) from by
    ext i; fin_cases i; simp [quadStepA, Q, hα, vec1_apply]; norm_num, hxStar, vec1_sub, vec1_sub,
    norm_vec1, norm_vec1]; norm_num
/-- Counterexample showing `B = (β / α) ∑ A ^ j` disagrees with the true inner iterate. -/
theorem counterexample_quadStepB_line77 :
    let Q := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)); let A := quadStepA (1 / 2) 1 Q
    let B_typo := (1 / (1 / 2 : ℝ)) • ∑ j ∈ Finset.range 1, A ^ j
    let xTilde : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    (A ^ 1) xTilde + B_typo xTilde ≠
      (fun u ↦ u - (1 / 2 : ℝ) • (Q u + (1 : ℝ)⁻¹ • (u - xTilde)))^[1] xTilde := by
  intro Q A B_typo xTilde h; have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
  simp [Q, A, B_typo, quadStepA, xTilde] at h1; norm_num at h1
/-- Counterexample showing `(Re λ_max(M))^k` fails while `ρ(M)^k` governs BDF2 decay. -/
theorem counterexample_bdf2_spectralRadius_gt_re :
    let Q := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let M := quadCompanionOp (quadStepA (1 / 2) 1 Q ^ 1) (quadStepB 1 (1 / 2) 1 Q) bdf2Weights
    let Mℂ := complexifyQuadOp M
    let z₀ : QuadStateSpace 2 1 := WithLp.toLp 2 ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![0]]
    (∀ μ ∈ spectrum ℂ Mℂ, μ.re = 1 / 3 ∧ ‖μ‖ ^ 2 = 1 / 6) ∧
    ((1 / 3 : ℂ) + Complex.I * ((Real.sqrt 2 / 6 : ℝ) : ℂ)) ∈ spectrum ℂ Mℂ ∧
    (1 / 3 : ℝ) < ‖(1 / 3 : ℂ) + Complex.I * ((Real.sqrt 2 / 6 : ℝ) : ℂ)‖ ∧
    (1 / 3 : ℝ) < (spectralRadius ℂ Mℂ).toReal ∧
    ¬ ∃ C : ℝ, ∀ k : ℕ, ‖(M ^ k) z₀‖ ≤ C * (1 / 3 : ℝ) ^ k * ‖z₀‖ := by
  intro Q M Mℂ z₀
  have hM0 (z : QuadStateSpace 2 1) : M z 0 0 = (2 / 3 : ℝ) * z 0 0 - (1 / 6 : ℝ) * z 1 0 := by
    simp only [M, quadCompanionOp_apply_zero, pow_one, quadStepA, quadStepB, Finset.range_one,
      Finset.sum_singleton, pow_zero, sub_apply, smul_apply, ContinuousLinearMap.id_apply, Q,
      ContinuousLinearMap.one_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      bdfMixWindow_apply, Fin.sum_univ_two, bdf2Weights_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]; norm_num; ring
  have hM1 (z : QuadStateSpace 2 1) : M z 1 0 = z 0 0 := by simp [M, quadCompanionOp_apply_succ]
  have hMℂ0 (w : QuadStateSpaceℂ 2 1) : Mℂ w 0 0 = (2 / 3 : ℂ) * w 0 0 - (1 / 6 : ℂ) * w 1 0 :=
    Complex.ext (by simp [Mℂ, complexifyVec, realPartVec, imagPartVec, hM0])
      (by simp [Mℂ, complexifyVec, realPartVec, imagPartVec, hM0])
  have hMℂ1 (w : QuadStateSpaceℂ 2 1) : Mℂ w 1 0 = w 0 0 :=
    Complex.ext (by simp [Mℂ, complexifyVec, realPartVec, imagPartVec, hM1])
      (by simp [Mℂ, complexifyVec, realPartVec, imagPartVec, hM1])
  have hspec_all : ∀ μ ∈ spectrum ℂ Mℂ, μ.re = 1 / 3 ∧ ‖μ‖ ^ 2 = 1 / 6 := fun μ hμ ↦ by
    have h0 : μ ^ 2 - (2 / 3 : ℂ) * μ + 1 / 6 = 0 := by
      by_contra hp; let d : ℂ := μ ^ 2 - (2 / 3 : ℂ) * μ + 1 / 6
      let R : QuadStateSpaceℂ 2 1 →L[ℂ] QuadStateSpaceℂ 2 1 := ({
        toFun := fun w ↦ WithLp.toLp 2 ![WithLp.toLp 2 ![d⁻¹ * (μ * w 0 0 - (1 / 6 : ℂ) * w 1 0)],
          WithLp.toLp 2 ![d⁻¹ * (w 0 0 + (μ - (2 / 3 : ℂ)) * w 1 0)]]
        map_add' := fun _ _ ↦ by ext r i; fin_cases r <;> fin_cases i <;> simp <;> ring
        map_smul' := fun _ _ ↦ by ext r i; fin_cases r <;> fin_cases i <;> simp <;> ring } :
          QuadStateSpaceℂ 2 1 →ₗ[ℂ] QuadStateSpaceℂ 2 1).toContinuousLinearMap
      have hR : (algebraMap ℂ _ μ - Mℂ) * R = 1 ∧ R * (algebraMap ℂ _ μ - Mℂ) = 1 := by
        constructor <;> ext w r i <;> fin_cases r <;> fin_cases i <;>
          simp [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self,
            Algebra.algebraMap_eq_smul_one, hMℂ0, hMℂ1, R, LinearMap.coe_toContinuousLinearMap',
            LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one] <;> field_simp [show d ≠ 0 from hp] <;> dsimp [d] <;> ring
      exact hμ ⟨⟨_, R, hR.1, hR.2⟩, rfl⟩
    have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, sq, Complex.zero_re,
      Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.zero_im] at hre him
    norm_num at hre him
    have hre_val : μ.re = 1 / 3 := by
      rcases eq_or_ne μ.im 0 with him0 | him0; · rw [him0] at hre; nlinarith
      linarith [(mul_eq_zero.1 (show μ.im * (2 * μ.re - 2 / 3) = 0 by linarith)).resolve_left him0]
    have hns : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    rw [hre_val] at hre hns; exact ⟨hre_val, by linarith⟩
  let lamPlus : ℂ := (1 / 3 : ℂ) + Complex.I * ((Real.sqrt 2 / 6 : ℝ) : ℂ)
  let lamMinus : ℂ := star lamPlus
  have hlam_norm : ‖lamPlus‖ ^ 2 = 1 / 6 := by
    rw [← Complex.normSq_eq_norm_sq, show lamPlus = ((1 / 3 : ℝ) : ℂ) +
      ((Real.sqrt 2 / 6 : ℝ) : ℂ) * Complex.I by dsimp [lamPlus]; push_cast; ring,
      Complex.normSq_add_mul_I]
    simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hlam_gt : (1 / 3 : ℝ) < ‖lamPlus‖ :=
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg lamPlus) (by rw [hlam_norm]; norm_num)
  have hsum : lamPlus + lamMinus = 2 / 3 := by
    dsimp [lamMinus]; rw [Complex.add_conj]; simp [lamPlus]; norm_num
  have hprod : lamPlus * lamMinus = 1 / 6 := by
    dsimp [lamMinus]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hlam_norm]; norm_num
  have hlam_spec : lamPlus ∈ spectrum ℂ Mℂ := by
    rintro ⟨u, hu⟩
    let v : QuadStateSpaceℂ 2 1 := WithLp.toLp 2 ![WithLp.toLp 2 ![lamPlus], WithLp.toLp 2 ![1]]
    have hv_zero : (algebraMap ℂ _ lamPlus - Mℂ) v = 0 := by
      ext r i; fin_cases r <;> fin_cases i
      · change lamPlus * v 0 0 - Mℂ v 0 0 = 0; rw [hMℂ0]
        change lamPlus * lamPlus - (2 / 3 * lamPlus - 1 / 6 * 1) = 0
        linear_combination lamPlus * hsum - hprod
      · change lamPlus * v 1 0 - Mℂ v 1 0 = 0; rw [hMℂ1]; change lamPlus * 1 - lamPlus = 0; ring
    have hv_eq := congrArg (fun S : QuadStateSpaceℂ 2 1 →L[ℂ] QuadStateSpaceℂ 2 1 ↦ S v)
      (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one] :
        ((u⁻¹ : _ˣ) : QuadStateSpaceℂ 2 1 →L[ℂ] QuadStateSpaceℂ 2 1) * u = 1)
    simp only [mul_apply_eq_comp, one_apply_eq_self, hu, hv_zero, map_zero] at hv_eq
    have hv_abs := congrArg (fun w : QuadStateSpaceℂ 2 1 ↦ w 1 0) hv_eq; simp [v] at hv_abs
  have hsr_ge : (1 / 3 : ℝ) < (spectralRadius ℂ Mℂ).toReal := by
    have hle : (‖lamPlus‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ Mℂ := by
      rw [spectralRadius_eq_of_unital]; exact le_biSup (fun k : ℂ ↦ (‖k‖₊ : ℝ≥0∞)) hlam_spec
    have hto := ENNReal.toReal_mono
      (by rw [spectrum.spectralRadius_eq_gelfandRadius]; exact ENNReal.ofReal_ne_top) hle
    simp only [ENNReal.coe_toReal, coe_nnNorm] at hto; exact hlam_gt.trans_le hto
  refine ⟨hspec_all, hlam_spec, hlam_gt, hsr_ge, ?_⟩; rintro ⟨C, hC⟩
  let lf (z : QuadStateSpace 2 1) : ℂ := (z 0 0 : ℂ) - lamMinus * (z 1 0 : ℂ)
  have hlf_step (z : QuadStateSpace 2 1) : lf (M z) = lamPlus * lf z := by
    dsimp [lf]; rw [hM0, hM1]; push_cast
    linear_combination (z 0 0 : ℂ) * (-hsum) + (z 1 0 : ℂ) * hprod
  have hlf_pow (k : ℕ) : lf ((M ^ k) z₀) = lamPlus ^ k := by
    induction k with
    | zero => simp [lf, z₀]
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, hlf_step, ih, pow_succ']
  have hz₀_norm : ‖z₀‖ = 1 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [z₀, EuclideanSpace.norm_eq]
  have hlm_le : ‖lamMinus‖ ≤ 1 := by
    rw [show ‖lamMinus‖ = ‖lamPlus‖ by simp [lamMinus]]
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) zero_le_one (by linarith [hlam_norm])
  have hlf_bound (z : QuadStateSpace 2 1) : ‖lf z‖ ≤ 2 * ‖z‖ := by
    have hz_r (r : Fin 2) : |z r 0| ≤ ‖z‖ :=
      ((PiLp.norm_apply_le (z r) 0).trans (PiLp.norm_apply_le z r)).trans_eq' (by simp)
    refine (norm_sub_le _ _).trans ?_; simp only [Complex.norm_real, norm_mul, Real.norm_eq_abs]
    linarith [hz_r 0, (mul_le_mul hlm_le (hz_r 1) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * C) (by linarith : 1 < 3 * ‖lamPlus‖)
  have h1 : ‖lamPlus‖ ^ k ≤ 2 * (C * (1 / 3 : ℝ) ^ k) :=
    (show ‖lamPlus‖ ^ k = ‖lf ((M ^ k) z₀)‖ by rw [hlf_pow, norm_pow]).symm ▸
      (hlf_bound _).trans (mul_le_mul_of_nonneg_left (by simpa [hz₀_norm] using hC k) zero_le_two)
  have hpow_le : (3 * ‖lamPlus‖) ^ k ≤ 2 * C := by
    rw [mul_pow]; exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
      (by field_simp; rw [mul_right_comm, ← mul_pow]; norm_num)
  linarith
end Section42Counterexamples
end QuadraticConvergence
/-! ### Section 6: Multi-Step Application Operators -/
section Applications
section ProxGradApps
/-- Single proximal-gradient approximation step `prox_{α h}(xTilde - α gradF xTilde)`. -/
noncomputable def proxGradMap {E : Type*} [NormedAddCommGroup E] [Module ℝ E] (α : ℝ)
    (gradF : E → E) (h : E → EReal) (xTilde : E) : E := TauCeti.proximalMap h α.toNNReal
  (xTilde - α • gradF xTilde)
/-- Multi-step proximal gradient update applied at the BDF extrapolated point. -/
noncomputable def multiStepProxGradNext {E : Type*} [NormedAddCommGroup E] [Module ℝ E] {τ : ℕ}
    (α : ℝ) (ξ : Fin τ → ℝ) (gradF : E → E) (h : E → EReal) (x : ℕ → E) (k : ℕ) : E :=
  proxGradMap α gradF h (multistepMix ξ x k)
/-- Linear least-squares data-fidelity objective `(1 / 2) * ‖A x - b‖ ^ 2`. -/
noncomputable def leastSquaresObj {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (b : EuclideanSpace ℝ
    (Fin p)) (x : EuclideanSpace ℝ (Fin q)) : ℝ := (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2
/-- Scaled `ℓ₁` sparsity penalty `λ * l1Norm x`. -/
noncomputable def lassoPenalty {q : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin q)) : ℝ :=
  lam * l1Norm x
/-- Composite LASSO objective `leastSquaresObj A b x + lassoPenalty λ x`. -/
noncomputable def lassoObj {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin q)) : ℝ := leastSquaresObj A b x + lassoPenalty lam x
private lemma inner_toEuclideanLin {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) (y : EuclideanSpace ℝ (Fin p)) :
    ⟪A.toEuclideanLin x, y⟫ = ⟪x, Aᵀ.toEuclideanLin y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
/-- Gradient of `leastSquaresObj A b` is `Aᵀ (A x - b)`. -/
theorem hasGradientAt_leastSquaresObj {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (u : EuclideanSpace ℝ (Fin q)) :
    HasGradientAt (leastSquaresObj A b) (Aᵀ.toEuclideanLin (A.toEuclideanLin u - b)) u :=
  hasGradientAt_half_norm_sq_comp A.toEuclideanLin.toContinuousLinearMap
    Aᵀ.toEuclideanLin.toContinuousLinearMap (inner_toEuclideanLin A) b u
/-- Global Lipschitz bound `‖Aᵀ‖ * ‖A‖` for the gradient of `leastSquaresObj A b`. -/
theorem lipschitz_gradient_leastSquaresObj {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (u v : EuclideanSpace ℝ (Fin q)) :
    ‖Aᵀ.toEuclideanLin (A.toEuclideanLin u - b) - Aᵀ.toEuclideanLin (A.toEuclideanLin v - b)‖ ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * ‖u - v‖ := by
  let L := A.toEuclideanLin.toContinuousLinearMap; let LT := Aᵀ.toEuclideanLin.toContinuousLinearMap
  have hAT : ‖LT‖ ≤ ‖L‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
    by_cases hy : LT y = 0; · simp [hy, mul_nonneg (norm_nonneg _) (norm_nonneg y)]
    have h1 : ‖LT y‖ ^ 2 = ⟪L (LT y), y⟫ := by
      rw [← real_inner_self_eq_norm_sq]; change ⟪Aᵀ.toEuclideanLin y, Aᵀ.toEuclideanLin y⟫ =
        ⟪A.toEuclideanLin (Aᵀ.toEuclideanLin y), y⟫; rw [real_inner_comm, ← inner_toEuclideanLin]
    have hsq := ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (L.le_opNorm _)
      (norm_nonneg y))).trans_eq' h1.symm
    rw [sq] at hsq; exact le_of_mul_le_mul_left (hsq.trans_eq (by ring)) (norm_pos_iff.2 hy)
  rw [show Aᵀ.toEuclideanLin (A.toEuclideanLin u - b) - Aᵀ.toEuclideanLin (A.toEuclideanLin v - b) =
    LT (L (u - v)) by simp [L, LT, ← map_sub]]
  exact (LT.le_opNorm _).trans ((mul_le_mul hAT (L.le_opNorm _) (norm_nonneg _)
    (norm_nonneg _)).trans_eq (by ring))
/-- Global convexity of `leastSquaresObj A b`. -/
theorem convexOn_leastSquaresObj {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (b :
    EuclideanSpace ℝ (Fin p)) : ConvexOn ℝ Set.univ (leastSquaresObj A b) :=
  convexOn_half_norm_sq_comp A.toEuclideanLin.toContinuousLinearMap b
/-- Global convexity of `lassoPenalty λ` for `λ ≥ 0`. -/
theorem convexOn_lassoPenalty {q : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (lassoPenalty (q := q) lam) :=
  convexOn_l1Norm.smul hlam
/-- Closed-form soft-thresholding identity for the `ℓ₁` proximal map. -/
theorem proximalMap_lassoPenalty_eq_softThreshold {q : ℕ} {α lam : ℝ} (hα : 0 < α)
    (hlam : 0 ≤ lam) (y : EuclideanSpace ℝ (Fin q)) : TauCeti.proximalMap
    (fun z ↦ (lassoPenalty lam z : EReal)) α.toNNReal y =
    EuclideanSpace.softThreshold (α * lam) y := by
  let κ := α * lam
  have hκ : 0 ≤ κ := mul_nonneg hα.le hlam
  let p := EuclideanSpace.softThreshold κ y
  have hk (w : EuclideanSpace ℝ (Fin q)) : lassoPenalty lam w + ‖y - w‖ ^ 2 / (2 * α) =
      ((1 / 2 : ℝ) * ‖y - w‖ ^ 2 + κ * (∑ i : Fin q, |w i|)) / α := by
    rw [lassoPenalty, l1Norm_def]; dsimp [κ]; field_simp [hα.ne']; ring
  refine proximalMap_eq_of_isMinOn_real hα (fun z ↦ ?_) (fun z hz ↦ ?_)
  · rw [hk p, hk z]
    have hg := EuclideanSpace.proximal_gap_softThreshold hκ y z
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖z - p‖ ^ 2 := by positivity
    exact div_le_div_of_nonneg_right (by linarith) hα.le
  · rw [hk z, hk p, div_le_div_iff_of_pos_right hα] at hz
    exact (EuclideanSpace.proximal_le_iff_eq_softThreshold hκ y z).1 hz
/-- Closed-form soft-thresholding realization of `proxGradMap` for the LASSO objective. -/
theorem proxGradMap_lasso_eq {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    (xTilde : EuclideanSpace ℝ (Fin q)) :
    proxGradMap α (fun u ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin u - b))
      (fun z ↦ (lassoPenalty lam z : EReal)) xTilde =
      EuclideanSpace.softThreshold (α * lam)
        (xTilde - α • Aᵀ.toEuclideanLin (A.toEuclideanLin xTilde - b)) := by
  rw [proxGradMap]; exact proximalMap_lassoPenalty_eq_softThreshold hα hlam _
/-- Multi-step LASSO proximal-gradient update reduces to soft-thresholding on `multistepMix`. -/
theorem multiStepProxGradNext_lasso_eq {p q τ : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    (ξ : Fin τ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin q)) (k : ℕ) :
    multiStepProxGradNext α ξ (fun u ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin u - b))
      (fun z ↦ (lassoPenalty lam z : EReal)) x k =
      EuclideanSpace.softThreshold (α * lam) (multistepMix ξ x k -
        α • Aᵀ.toEuclideanLin (A.toEuclideanLin (multistepMix ξ x k) - b)) := by
  rw [multiStepProxGradNext]; exact proxGradMap_lasso_eq A b hα hlam _
/-- Composite least-squares objective with nonconvex log-sum penalty `lspLoss θ`. -/
noncomputable def lspObj {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (θ : ℝ) (x : EuclideanSpace ℝ (Fin q)) : ℝ :=
  leastSquaresObj A b x + lspLoss θ x
/-- Nonnegativity of `lspLoss θ` for `θ > 0`. -/
lemma lspLoss_nonneg {q : ℕ} {θ : ℝ} (hθ : 0 < θ) (x : EuclideanSpace ℝ (Fin q)) :
    0 ≤ lspLoss θ x := by
  rw [lspLoss_def]
  exact Finset.sum_nonneg fun i _ ↦
    Real.log_nonneg (by linarith [div_nonneg (abs_nonneg (x i)) hθ.le])
/-- `θ⁻¹ ^ 2`-weak convexity of the composite log-sum penalized least-squares objective. -/
theorem isWeaklyConvex_lspObj {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) {θ : ℝ} (hθ : 0 < θ) :
    NonsmoothOptimization.IsWeaklyConvex (θ⁻¹ ^ 2) (lspObj A b θ) := by
  have hls : NonsmoothOptimization.IsWeaklyConvex 0 (leastSquaresObj A b) :=
    NonsmoothOptimization.isWeaklyConvex_iff.2 (by simpa using convexOn_leastSquaresObj A b)
  simpa [lspObj] using hls.add (lspLoss_isWeaklyConvex hθ)
/-- `proxGradMap` for LSP least squares evaluates via `proxOp (lspLoss θ)`. -/
theorem proxGradMap_lsp_eq {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (α θ : ℝ) (xTilde : EuclideanSpace ℝ (Fin q)) :
    proxGradMap α (fun u ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin u - b))
      (fun z ↦ (lspLoss θ z : EReal)) xTilde =
      proxOp (lspLoss θ) α (xTilde - α • Aᵀ.toEuclideanLin (A.toEuclideanLin xTilde - b)) := by
  rw [proxGradMap, proxOp_def]
end ProxGradApps
section AltProjApps
/-- Exact formula for the proximal map onto `C₁ ⊓ C₂` with squared distance anchor. -/
theorem proximalMap_half_norm_sq_add_erealIndicator {n : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {α : ℝ} (hα : 0 < α)
    (x₀ xTilde : EuclideanSpace ℝ (Fin n)) : TauCeti.proximalMap
    (fun z ↦ (((1 / 2 : ℝ) * ‖z - x₀‖ ^ 2 : ℝ) : EReal) +
      TauCeti.erealIndicator ((C₁ ⊓ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Set _) z)
    α.toNNReal xTilde = (C₁ ⊓ C₂).starProjection ((α + 1)⁻¹ • (α • x₀ + xTilde)) := by
  let K := C₁ ⊓ C₂; let y := (α + 1)⁻¹ • (α • x₀ + xTilde); let p := K.starProjection y
  have hα_pos : 0 < α.toNNReal := Real.toNNReal_pos.2 hα
  have hsq_id (z : EuclideanSpace ℝ (Fin n)) :
      (1 / 2 : ℝ) * ‖z - x₀‖ ^ 2 + ‖xTilde - z‖ ^ 2 / (2 * α) = ((α + 1) / (2 * α)) * ‖z - y‖ ^ 2 +
        (1 / 2 * ‖x₀‖ ^ 2 + ‖xTilde‖ ^ 2 / (2 * α) - ((α + 1) / (2 * α)) * ‖y‖ ^ 2) := by
    have hin : ((α + 1) / (2 * α)) * (2 * ⟪z, y⟫) = ⟪z, x₀⟫ + ⟪z, xTilde⟫ / α := by
      simp only [y, inner_smul_right, inner_add_right]; field_simp
    rw [norm_sub_sq_real z x₀, norm_sub_rev xTilde z, norm_sub_sq_real z xTilde,
      norm_sub_sq_real z y]
    rw [show (1 / 2 : ℝ) * (‖z‖ ^ 2 - 2 * ⟪z, x₀⟫ + ‖x₀‖ ^ 2) +
        (‖z‖ ^ 2 - 2 * ⟪z, xTilde⟫ + ‖xTilde‖ ^ 2) / (2 * α) =
      ((α + 1) / (2 * α)) * (‖z‖ ^ 2 + ‖y‖ ^ 2) - (⟪z, x₀⟫ + ⟪z, xTilde⟫ / α) +
        (1 / 2 * ‖x₀‖ ^ 2 + ‖xTilde‖ ^ 2 / (2 * α) - ((α + 1) / (2 * α)) * ‖y‖ ^ 2) by
      field_simp; ring, ← hin]; ring
  have hp_mem : p ∈ TauCeti.moreauYosidaResolvent
      (fun z ↦ (((1 / 2 : ℝ) * ‖z - x₀‖ ^ 2 : ℝ) : EReal) +
        TauCeti.erealIndicator (K : Set _) z) α.toNNReal xTilde := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hα_pos,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hα_pos, dist_eq_norm, dist_eq_norm,
      Real.coe_toNNReal α hα.le]
    by_cases hz : z ∈ K
    · simp only [p,
        TauCeti.erealIndicator_of_mem (SetLike.mem_coe.2 (K.starProjection_apply_mem y)),
        TauCeti.erealIndicator_of_mem (SetLike.mem_coe.2 hz), add_zero, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      rw [hsq_id p, hsq_id z]
      have hpy : ‖p - y‖ ≤ ‖z - y‖ := by
        rw [norm_sub_rev p y, norm_sub_rev z y, K.starProjection_minimal y]
        exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨z, hz⟩ : K)
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hpy 2,
        show (0 : ℝ) ≤ (α + 1) / (2 * α) by positivity]
    · simp only [TauCeti.erealIndicator_of_notMem (show z ∉ (K : Set _) from hz),
        EReal.coe_add_top, EReal.top_add_coe, le_top]
  exact ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
    (isProper_add_coe (TauCeti.isProper_erealIndicator_iff.2 ⟨0, K.zero_mem⟩))
    (convex_epigraph_add_coe
      (convexOn_half_norm_sq_comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x₀)
      (TauCeti.convex_epigraph_erealIndicator_iff.2 K.convex))
    (lowerSemicontinuous_add_coe (by fun_prop)
      (TauCeti.lowerSemicontinuous_erealIndicator_iff.2 K.isClosed_of_finiteDimensional))
    hα_pos).2 hp_mem).symm
/-- Vanishing-step limit `α → 0⁺` of the intersection proximal map yields `proj_{C₁ ⊓ C₂}`. -/
theorem tendsto_proximalMap_erealIndicator_nhdsGT_zero {n : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x₀ xTilde : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun α : ℝ ↦ TauCeti.proximalMap
        (fun z ↦ (((1 / 2 : ℝ) * ‖z - x₀‖ ^ 2 : ℝ) : EReal) +
          TauCeti.erealIndicator ((C₁ ⊓ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Set _) z)
        α.toNNReal xTilde) (𝓝[>] 0) (𝓝 ((C₁ ⊓ C₂).starProjection xTilde)) := by
  have hc : ContinuousAt (fun α : ℝ ↦ (α + 1)⁻¹ • (α • x₀ + xTilde)) 0 :=
    ((continuousAt_id.add continuousAt_const).inv₀ (by norm_num)).smul
      ((continuousAt_id.smul continuousAt_const).add continuousAt_const)
  have hcont : Tendsto (fun α : ℝ ↦ (C₁ ⊓ C₂).starProjection ((α + 1)⁻¹ • (α • x₀ + xTilde)))
      (𝓝[>] 0) (𝓝 ((C₁ ⊓ C₂).starProjection xTilde)) :=
    (((C₁ ⊓ C₂).starProjection.continuous.tendsto xTilde).comp
      (by simpa using hc.tendsto)).mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  exact (proximalMap_half_norm_sq_add_erealIndicator C₁ C₂ hα x₀ xTilde).symm
/-- Multi-step alternating projection update `proj_{C₂} (proj_{C₁} (multistepMix ξ x k))`. -/
noncomputable def multiStepAltProjNext {n τ : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ
    (Fin n))) (ξ : Fin τ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) := C₂.starProjection (C₁.starProjection (multistepMix ξ x k))
/-- Constant sequences in `C₁ ⊓ C₂` are fixed points of `multiStepAltProjNext`. -/
lemma multiStepAltProjNext_fixed_of_mem_inf {n τ : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {ξ : Fin τ → ℝ} (hξ : ∑ i : Fin τ, ξ i = 1)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {k : ℕ} {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ C₁ ⊓ C₂)
    (hx : ∀ i : Fin τ, x (k + 1 - τ + i.1) = p) : multiStepAltProjNext C₁ C₂ ξ x k = p := by
  rw [multiStepAltProjNext, multistepMix_eq_bdfMixWindow, show (fun i : Fin τ ↦ x (k + 1 - τ + i.1))
    = fun _ ↦ p from funext hx, bdfMixWindow_const hξ p,
    Submodule.starProjection_eq_self_iff.2 hp.1, Submodule.starProjection_eq_self_iff.2 hp.2]
end AltProjApps
section AltMinApps
/-- First proximal alternating minimization block update over `E₁`. -/
noncomputable def altMinStep1 {E₁ E₂ : Type*} [NormedAddCommGroup E₁] (α : ℝ) (f : E₁ → E₂ →
    ℝ) (x₁Tilde : E₁) (x₂Tilde : E₂) : E₁ := TauCeti.proximalMap (fun u ↦ (f u x₂Tilde : EReal))
  α.toNNReal x₁Tilde
/-- Second proximal alternating minimization block update over `E₂`. -/
noncomputable def altMinStep2 {E₁ E₂ : Type*} [NormedAddCommGroup E₂] (α : ℝ) (f : E₁ → E₂ →
    ℝ) (x₁Next : E₁) (x₂Tilde : E₂) : E₂ := TauCeti.proximalMap (fun v ↦ (f x₁Next v : EReal))
  α.toNNReal x₂Tilde
/-- Multi-step alternating minimization step from the BDF extrapolated pair. -/
noncomputable def multiStepAltMinNext {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] [Module ℝ E₁] [Module ℝ E₂] {τ : ℕ} (α : ℝ)
    (ξ : Fin τ → ℝ) (f : E₁ → E₂ → ℝ) (x : ℕ → E₁ × E₂) (k : ℕ) : E₁ × E₂ :=
  let xTilde := multistepMix ξ x k; let x₁Next := altMinStep1 α f xTilde.1 xTilde.2
  (x₁Next, altMinStep2 α f x₁Next xTilde.2)
/-- Hilbert space `EuclideanSpace ℝ (Fin p × Fin r)` of matrices with Frobenius norm. -/
abbrev EuclideanMatrix (p r : ℕ) := EuclideanSpace ℝ (Fin p × Fin r)
/-- Linear identification from `EuclideanMatrix p r` to `Matrix (Fin p) (Fin r) ℝ`. -/
def toMatrix {p r : ℕ} : EuclideanMatrix p r →ₗ[ℝ] Matrix (Fin p) (Fin r) ℝ where
  toFun U i j := U (i, j); map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Linear identification from `Matrix (Fin p) (Fin r) ℝ` to `EuclideanMatrix p r`. -/
def ofMatrix {p r : ℕ} : Matrix (Fin p) (Fin r) ℝ →ₗ[ℝ] EuclideanMatrix p r where
  toFun A := WithLp.toLp 2 fun ij : Fin p × Fin r ↦ A ij.1 ij.2
  map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Left inverse identity `toMatrix (ofMatrix A) = A`. -/
@[simp] lemma toMatrix_ofMatrix {p r : ℕ} (A : Matrix (Fin p) (Fin r) ℝ) : toMatrix
    (ofMatrix A) = A := by rfl
/-- Right inverse identity `ofMatrix (toMatrix U) = U`. -/
@[simp] lemma ofMatrix_toMatrix {p r : ℕ} (U : EuclideanMatrix p r) : ofMatrix
    (toMatrix U) = U := by rfl
/-- Frobenius inner product formula for `ofMatrix`. -/
lemma inner_ofMatrix {p r : ℕ} (A B : Matrix (Fin p) (Fin r) ℝ) :
    ⟪ofMatrix A, ofMatrix B⟫ = ∑ i : Fin p, ∑ j : Fin r, A i j * B i j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ofMatrix, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Squared Frobenius norm formula for `ofMatrix`. -/
lemma norm_sq_ofMatrix {p r : ℕ} (A : Matrix (Fin p) (Fin r) ℝ) :
    ‖ofMatrix A‖ ^ 2 = ∑ i : Fin p, ∑ j : Fin r, (A i j) ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, ofMatrix, Fintype.sum_prod_type]; rfl
/-- Nonconvex matrix factorization objective `(1 / 2) * ‖U Vᵀ - R‖_F ^ 2`. -/
noncomputable def matFactObj {p q r : ℕ} (R : Matrix (Fin p) (Fin q) ℝ) (U : EuclideanMatrix p r)
    (V : EuclideanMatrix q r) : ℝ := (1 / 2 : ℝ) * ‖ofMatrix (toMatrix U * (toMatrix V)ᵀ - R)‖ ^ 2
private lemma inner_mul_transpose_right {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin p) (Fin r) ℝ) (V : Matrix (Fin q) (Fin r) ℝ) :
    ⟪ofMatrix A, ofMatrix (B * Vᵀ)⟫ = ⟪ofMatrix (A * V), ofMatrix B⟫ := by
  simp only [inner_ofMatrix, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
private lemma inner_left_mul_transpose {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (U : Matrix (Fin p) (Fin r) ℝ) (B : Matrix (Fin q) (Fin r) ℝ) :
    ⟪ofMatrix A, ofMatrix (U * Bᵀ)⟫ = ⟪ofMatrix (Aᵀ * U), ofMatrix B⟫ := by
  simp only [inner_ofMatrix, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
private noncomputable def matCLM {a b c d : ℕ} (f : Matrix (Fin a) (Fin b) ℝ → Matrix (Fin c)
    (Fin d) ℝ) (ha : ∀ A B, f (A + B) = f A + f B) (hs : ∀ (k : ℝ) A, f (k • A) = k • f A) :
    EuclideanMatrix a b →L[ℝ] EuclideanMatrix c d :=
  ({ toFun := fun U ↦ ofMatrix (f (toMatrix U)), map_add' := fun A B ↦ by simp [map_add, ha]
     map_smul' := fun k A ↦ by simp [map_smul, hs] } :
    EuclideanMatrix a b →ₗ[ℝ] EuclideanMatrix c d).toContinuousLinearMap
private noncomputable def matRightMulCLM {p q r : ℕ} (V : EuclideanMatrix q r) :
    EuclideanMatrix p r →L[ℝ] EuclideanMatrix p q :=
  matCLM (· * (toMatrix V)ᵀ) (fun _ _ ↦ Matrix.add_mul _ _ _) (fun _ _ ↦ Matrix.smul_mul _ _ _)
private noncomputable def matLeftMulCLM {p q r : ℕ} (U : EuclideanMatrix p r) :
    EuclideanMatrix q r →L[ℝ] EuclideanMatrix p q :=
  matCLM (toMatrix U * ·ᵀ) (fun _ _ ↦ by rw [Matrix.transpose_add, Matrix.mul_add])
    (fun _ _ ↦ by rw [Matrix.transpose_smul, Matrix.mul_smul])
/-- Partial gradient `(U Vᵀ - R) V` of `matFactObj` with respect to `U`. -/
theorem hasGradientAt_matFactObj_left {p q r : ℕ} (R : Matrix (Fin p) (Fin q) ℝ)
    (U : EuclideanMatrix p r) (V : EuclideanMatrix q r) : HasGradientAt (fun U' ↦
    matFactObj R U' V) (ofMatrix ((toMatrix U * (toMatrix V)ᵀ - R) * toMatrix V)) U := by
  let Ladj : EuclideanMatrix p q →L[ℝ] EuclideanMatrix p r := matCLM (· * toMatrix V)
    (fun _ _ ↦ Matrix.add_mul _ _ _) (fun _ _ ↦ Matrix.smul_mul _ _ _)
  simpa [matFactObj, matRightMulCLM, Ladj, matCLM, ← map_sub] using hasGradientAt_half_norm_sq_comp
    (matRightMulCLM V) Ladj (fun A B ↦ by
      simpa [matRightMulCLM, Ladj, matCLM, real_inner_comm] using
        inner_mul_transpose_right (toMatrix B) (toMatrix A) (toMatrix V)) (ofMatrix R) U
/-- Partial gradient `(U Vᵀ - R)ᵀ U` of `matFactObj` with respect to `V`. -/
theorem hasGradientAt_matFactObj_right {p q r : ℕ} (R : Matrix (Fin p) (Fin q) ℝ)
    (U : EuclideanMatrix p r) (V : EuclideanMatrix q r) : HasGradientAt (fun V' ↦
    matFactObj R U V') (ofMatrix ((toMatrix U * (toMatrix V)ᵀ - R)ᵀ * toMatrix U)) V := by
  let Ladj : EuclideanMatrix p q →L[ℝ] EuclideanMatrix q r := matCLM (fun W ↦ Wᵀ * toMatrix U)
    (fun _ _ ↦ by rw [Matrix.transpose_add, Matrix.add_mul])
    (fun _ _ ↦ by rw [Matrix.transpose_smul, Matrix.smul_mul])
  simpa [matFactObj, matLeftMulCLM, Ladj, matCLM, ← map_sub] using hasGradientAt_half_norm_sq_comp
    (matLeftMulCLM U) Ladj (fun A B ↦ by
      simpa [matLeftMulCLM, Ladj, matCLM, real_inner_comm] using
        inner_left_mul_transpose (toMatrix B) (toMatrix U) (toMatrix A)) (ofMatrix R) V
/-- Convexity of `matFactObj R · V` in the left factor `U`. -/
theorem convexOn_matFactObj_left {p q r : ℕ} (R : Matrix (Fin p) (Fin q) ℝ)
    (V : EuclideanMatrix q r) : ConvexOn ℝ Set.univ (fun U ↦ matFactObj R U V) := by
  simpa [matFactObj, matRightMulCLM, matCLM] using
    convexOn_half_norm_sq_comp (matRightMulCLM V) (ofMatrix R)
/-- Convexity of `matFactObj R U ·` in the right factor `V`. -/
theorem convexOn_matFactObj_right {p q r : ℕ} (R : Matrix (Fin p) (Fin q) ℝ)
    (U : EuclideanMatrix p r) : ConvexOn ℝ Set.univ (fun V ↦ matFactObj R U V) := by
  simpa [matFactObj, matLeftMulCLM, matCLM] using
    convexOn_half_norm_sq_comp (matLeftMulCLM U) (ofMatrix R)
/-- Existence and uniqueness of the left-factor proximal subproblem for `matFactObj`. -/
theorem existsUnique_altMinStep1_matFactObj {p q r : ℕ} (R : Matrix (Fin p) (Fin q) ℝ) {α : ℝ}
    (hα : 0 < α) (UTilde : EuclideanMatrix p r) (VTilde : EuclideanMatrix q r) : ∃! U :
    EuclideanMatrix p r, U ∈ TauCeti.moreauYosidaResolvent (fun U' ↦ (matFactObj R U' VTilde :
    EReal)) α.toNNReal UTilde :=
  TauCeti.existsUnique_mem_moreauYosidaResolvent (TauCeti.isProper_coe _)
    (convex_epigraph_coe_of_convexOn (convexOn_matFactObj_left R VTilde))
    (continuous_coe_real_ereal.comp (continuous_iff_continuousAt.2 fun U' ↦
      (hasGradientAt_matFactObj_left R U' VTilde).differentiableAt.continuousAt
      )).lowerSemicontinuous
    (Real.toNNReal_pos.2 hα) UTilde
/-- Existence and uniqueness of the right-factor proximal subproblem for `matFactObj`. -/
theorem existsUnique_altMinStep2_matFactObj {p q r : ℕ} (R : Matrix (Fin p) (Fin q) ℝ) {α : ℝ}
    (hα : 0 < α) (UNext : EuclideanMatrix p r) (VTilde : EuclideanMatrix q r) : ∃! V :
    EuclideanMatrix q r, V ∈ TauCeti.moreauYosidaResolvent (fun V' ↦ (matFactObj R UNext V' :
    EReal)) α.toNNReal VTilde :=
  TauCeti.existsUnique_mem_moreauYosidaResolvent (TauCeti.isProper_coe _)
    (convex_epigraph_coe_of_convexOn (convexOn_matFactObj_right R UNext))
    (continuous_coe_real_ereal.comp (continuous_iff_continuousAt.2 fun V' ↦
      (hasGradientAt_matFactObj_right R UNext V').differentiableAt.continuousAt
      )).lowerSemicontinuous
    (Real.toNNReal_pos.2 hα) VTilde
/-- First-order normal equation characterizing `altMinStep1` on `matFactObj`. -/
theorem eq_altMinStep1_matFactObj_iff {p q r : ℕ} (R : Matrix (Fin p) (Fin q) ℝ) {α : ℝ}
    (hα : 0 < α) (U UTilde : EuclideanMatrix p r) (VTilde : EuclideanMatrix q r) : U = altMinStep1
    α (matFactObj R) UTilde VTilde ↔ (toMatrix U * (toMatrix VTilde)ᵀ - R) * toMatrix VTilde +
    α⁻¹ • (toMatrix U - toMatrix UTilde) = 0 := by
  rw [altMinStep1, eq_proximalMap_coe_iff_grad_eq (convexOn_matFactObj_left R VTilde)
    (fun U' ↦ hasGradientAt_matFactObj_left R U' VTilde) hα]
  exact ⟨fun h ↦ by simpa [map_add, map_smul, map_sub] using congrArg toMatrix h,
    fun h ↦ by simpa [map_add, map_smul, map_sub] using congrArg ofMatrix h⟩
/-- First-order normal equation characterizing `altMinStep2` on `matFactObj`. -/
theorem eq_altMinStep2_matFactObj_iff {p q r : ℕ} (R : Matrix (Fin p) (Fin q) ℝ) {α : ℝ}
    (hα : 0 < α) (UNext : EuclideanMatrix p r) (V VTilde : EuclideanMatrix q r) : V = altMinStep2 α
    (matFactObj R) UNext VTilde ↔ (toMatrix UNext * (toMatrix V)ᵀ - R)ᵀ * toMatrix UNext + α⁻¹ •
    (toMatrix V - toMatrix VTilde) = 0 := by
  rw [altMinStep2, eq_proximalMap_coe_iff_grad_eq (convexOn_matFactObj_right R UNext)
    (fun V' ↦ hasGradientAt_matFactObj_right R UNext V') hα]
  exact ⟨fun h ↦ by simpa [map_add, map_smul, map_sub] using congrArg toMatrix h,
    fun h ↦ by simpa [map_add, map_smul, map_sub] using congrArg ofMatrix h⟩
end AltMinApps
end Applications
end Papers.arxiv_2501_08146
