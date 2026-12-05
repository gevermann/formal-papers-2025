/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni S. Alberti, Damiana Lazzaro,
   Serena Morigi, Luca Ratti, Matteo Santacesaria, "Deep Unfolding Network for Nonlinear
   Multi-Frequency Electrical Impedance Tomography", arXiv:2507.16678,
   https://arxiv.org/abs/2507.16678, DOI: https://doi.org/10.1016/j.jcp.2026.115293. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16678.VariationalObjective

/-!
# Proximal Regularized Gauss–Newton Algorithm with EMDA Sub-Iterations (FR-PRGN)

Formalization of Section 3.1 (scaled proximal subproblem convexity and unique minimizer
`\eqref{eq:PRGN_2}` / `\eqref{eq:md1}`, EMDA inner loop `\eqref{eq:EDA}`–`\eqref{eq:itn}`,
and Algorithm 1 `FR-PRGN`, lines 396–499) of Alberti, Lazzaro, Morigi, Ratti, and Santacesaria,
*Deep Unfolding Network for Nonlinear Multi-Frequency Electrical Impedance Tomography*
(`arXiv:2507.16678`, `arxiv_submission.tex`) under standard Lean
axioms.

## Main declarations

* `tikhonovReg`, `convexOn_tikhonovReg`, `continuous_tikhonovReg`, `hasFDerivAt_tikhonovReg`,
  `isStronglyConvexWrt_prgnSubproblemObj`, `strictConvexOn_prgnSubproblemObj`,
  `existsUnique_isMinOn_prgnSubproblemObj`, `prgnScaledProx`, `prgnSubproblemGrad`,
  `hasFDerivAt_prgnSubproblemObj`: Tikhonov regularizer, strong/strict convexity of the
  scaled proximal subproblem, unique proximal minimizer, and subproblem gradient.
* `emdaStepSize`, `emdaLoop`, `emdaExplicitLoop`, `emdaLoop_eq_emdaExplicitLoop`,
  `emdaLoop_mem_fracSetInterior`, `bgInitFrac`, `emdaExplicitLoop_bgInitFrac_eq_self`,
  `frPrgnOuterStep`, `frPrgnIter`, `frPrgnIter_mem_fracSetInterior`: EMDA inner loop, boundary
  absorption of pure-background initialization, and FR-PRGN outer iterates.
* `diskPrgnHessian`, `posDef_and_isUnit_diskPrgnHessian`, `hasFDerivAt_diskCemPrgnSmoothTerm`,
  `diskFrPrgnIter_mem_fracSetInterior`: concrete 2D unit-disk FR-PRGN instantiations.

## Source correspondence

Formalization of `arxiv_submission.tex` (`arXiv:2507.16678`),
Section 3.1 (`\eqref{eq:PRGN_2}`, `\eqref{eq:md1}`, `\eqref{eq:EDA}`, `\eqref{eq:itn}`,
Algorithm 1, lines 396–499).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2507_16678

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace Matrix

/-- Quadratic Tikhonov regularizer `R(F) = (1 / 2) * α_emda * ‖F‖_F²`. -/
def tikhonovReg {N T : ℕ} (α_emda : ℝ) (F : Matrix (Fin N) (Fin T) ℝ) : ℝ :=
  (1 / 2 : ℝ) * α_emda * matInner F F

lemma tikhonovReg_def {N T : ℕ} (α_emda : ℝ) (F : Matrix (Fin N) (Fin T) ℝ) :
    tikhonovReg α_emda F = (1 / 2 : ℝ) * α_emda * matInner F F := rfl

@[simp, grind =]
lemma tikhonovReg_apply {N T : ℕ} (α_emda : ℝ) (F : Matrix (Fin N) (Fin T) ℝ) :
    tikhonovReg α_emda F = (1 / 2 : ℝ) * α_emda * matInner F F := rfl

/-- Convexity of `tikhonovReg α_emda` on `fracSet N T` whenever `0 ≤ α_emda`. -/
theorem convexOn_tikhonovReg {N T : ℕ} {α_emda : ℝ} (hα : 0 ≤ α_emda) :
    ConvexOn ℝ (fracSet N T) (tikhonovReg α_emda) := by
  refine ⟨convex_fracSet N T, fun F _ G _ a b ha hb hab ↦ ?_⟩
  simp only [tikhonovReg_apply, smul_eq_mul]
  have hquad : matInner (a • F + b • G) (a • F + b • G) ≤
      a * matInner F F + b * matInner G G := by
    have hfg : 2 * matInner F G ≤ matInner F F + matInner G G := by
      have hsq : 0 ≤ matInner (F - G) (F - G) :=
        Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
      have hexp : matInner (F - G) (F - G) = matInner F F - 2 * matInner F G + matInner G G := by
        simp only [matInner_sub_left, matInner_sub_right, matInner_comm G F]
        ring
      linarith
    have hexp2 : matInner (a • F + b • G) (a • F + b • G) =
        a ^ 2 * matInner F F + 2 * a * b * matInner F G + b ^ 2 * matInner G G := by
      simp only [matInner_add_left, matInner_add_right, matInner_smul_left, matInner_smul_right,
        matInner_comm G F]
      ring
    have hfg_mul : 2 * a * b * matInner F G ≤ a * b * (matInner F F + matInner G G) := by
      calc 2 * a * b * matInner F G = (a * b) * (2 * matInner F G) := by ring
        _ ≤ (a * b) * (matInner F F + matInner G G) :=
          mul_le_mul_of_nonneg_left hfg (mul_nonneg ha hb)
    have ha_id : a ^ 2 + a * b = a := by linear_combination a * hab
    have hb_id : b ^ 2 + a * b = b := by linear_combination b * hab
    calc matInner (a • F + b • G) (a • F + b • G)
        = a ^ 2 * matInner F F + 2 * a * b * matInner F G + b ^ 2 * matInner G G := hexp2
      _ ≤ a ^ 2 * matInner F F + a * b * (matInner F F + matInner G G) + b ^ 2 * matInner G G := by
          linarith
      _ = (a ^ 2 + a * b) * matInner F F + (b ^ 2 + a * b) * matInner G G := by ring
      _ = a * matInner F F + b * matInner G G := by rw [ha_id, hb_id]
  nlinarith

/-- Continuity of `tikhonovReg α_emda` on `Matrix (Fin N) (Fin T) ℝ`. -/
@[fun_prop]
theorem continuous_tikhonovReg {N T : ℕ} (α_emda : ℝ) :
    Continuous (tikhonovReg (N := N) (T := T) α_emda) := by
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun n _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ ?_)
  exact (continuous_id.matrix_elem n j).mul (continuous_id.matrix_elem n j)

section FDerivTikhonov
open scoped Matrix.Norms.Elementwise

/-- Fréchet derivative of `tikhonovReg α_emda` at `F` is `dG ↦ matInner (α_emda • F) dG`. -/
theorem hasFDerivAt_tikhonovReg {N T : ℕ} (α_emda : ℝ) (F : Matrix (Fin N) (Fin T) ℝ) :
    HasFDerivAt (tikhonovReg α_emda) (matInnerCLM (α_emda • F)) F := by
  have hd := (hasFDerivAt_half_matInner_sub (0 : Matrix (Fin N) (Fin T) ℝ) F).const_mul α_emda
  have hfun :
      (fun G : Matrix (Fin N) (Fin T) ℝ ↦
        α_emda * ((1 / 2 : ℝ) * matInner (G - 0) (G - 0))) = tikhonovReg α_emda := by
    ext G
    simp only [sub_zero, tikhonovReg_apply]
    ring
  have hclm : α_emda • matInnerCLM (F - 0) = matInnerCLM (α_emda • F) := by
    ext dG
    simp only [sub_zero, smul_apply, matInnerCLM_apply, matInner_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rwa [hfun, hclm] at hd

end FDerivTikhonov

private lemma quadNormSq_convex_combo {M_dim : ℕ} {H : Matrix (Fin M_dim) (Fin M_dim) ℝ}
    (hH : H.IsSymm) (u w : Fin M_dim → ℝ) {a b : ℝ} (hab : a + b = 1) :
    a * quadNormSq H u + b * quadNormSq H w - quadNormSq H (a • u + b • w) =
      a * b * quadNormSq H (u - w) := by
  have hsym : dotProduct w (H *ᵥ u) = dotProduct u (H *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH.eq, dotProduct_comm]
  have hexp1 : quadNormSq H (a • u + b • w) =
      a ^ 2 * quadNormSq H u + 2 * a * b * dotProduct u (H *ᵥ w) + b ^ 2 * quadNormSq H w := by
    simp only [quadNormSq_apply, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym]
    ring
  have hexp2 : quadNormSq H (u - w) =
      quadNormSq H u - 2 * dotProduct u (H *ᵥ w) + quadNormSq H w := by
    simp only [quadNormSq_apply, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hsym]
    ring
  rw [hexp1, hexp2]
  have ha2 : a - a ^ 2 = a * b := by
    calc a - a ^ 2 = a * (a + b) - a ^ 2 := by rw [hab, mul_one]
      _ = a * b := by ring
  have hb2 : b - b ^ 2 = a * b := by
    calc b - b ^ 2 = b * (a + b) - b ^ 2 := by rw [hab, mul_one]
      _ = a * b := by ring
  calc a * quadNormSq H u + b * quadNormSq H w -
        (a ^ 2 * quadNormSq H u + 2 * a * b * dotProduct u (H *ᵥ w) + b ^ 2 * quadNormSq H w)
      = (a - a ^ 2) * quadNormSq H u - 2 * a * b * dotProduct u (H *ᵥ w) +
          (b - b ^ 2) * quadNormSq H w := by ring
    _ = a * b * (quadNormSq H u - 2 * dotProduct u (H *ᵥ w) + quadNormSq H w) := by
          rw [ha2, hb2]
          ring

/-- Strong convexity of `prgnSubproblemObj H z R` on `fracSet N T` with respect to the
`H`-norm `A ↦ √(quadNormSq H (vec(A)))` whenever `H.PosDef` and `R` is convex on `fracSet N T`. -/
theorem isStronglyConvexWrt_prgnSubproblemObj {N T : ℕ}
    {H : Matrix (Fin (T * N)) (Fin (T * N)) ℝ} (hH : H.PosDef)
    (z : Matrix (Fin N) (Fin T) ℝ) {R : Matrix (Fin N) (Fin T) ℝ → ℝ}
    (hR : ConvexOn ℝ (fracSet N T) R) :
    TauCeti.IsStronglyConvexWrt (fracSet N T)
      (fun A ↦ Real.sqrt (quadNormSq H (vecFracEquiv N T A))) 1
      (prgnSubproblemObj H z R) := by
  refine ⟨convex_fracSet N T, fun F hF G hG a b ha hb hab ↦ ?_⟩
  have hcomb : vecFracEquiv N T (a • F + b • G - z) =
      a • vecFracEquiv N T (F - z) + b • vecFracEquiv N T (G - z) := by
    have hmat : a • F + b • G - z = a • (F - z) + b • (G - z) := by
      ext n j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      calc a * F n j + b * G n j - z n j
          = a * F n j + b * G n j - (a + b) * z n j := by rw [hab, one_mul]
        _ = a * (F n j - z n j) + b * (G n j - z n j) := by ring
    rw [hmat, map_add, map_smul, map_smul]
  have hH_symm : H.IsSymm := by
    ext p q
    simpa using congrFun (congrFun hH.isHermitian.eq p) q
  have hq := quadNormSq_convex_combo hH_symm (vecFracEquiv N T (F - z))
    (vecFracEquiv N T (G - z)) hab
  have hdiff_vec : vecFracEquiv N T (F - z) - vecFracEquiv N T (G - z) =
      vecFracEquiv N T (F - G) := by
    rw [← map_sub]
    congr 1
    ext n j
    simp only [Matrix.sub_apply]
    ring
  rw [hdiff_vec] at hq
  have hR_le : R (a • F + b • G) ≤ a * R F + b * R G := by
    simpa [smul_eq_mul] using hR.2 hF hG ha hb hab
  have hsq : Real.sqrt (quadNormSq H (vecFracEquiv N T (F - G))) ^ 2 =
      quadNormSq H (vecFracEquiv N T (F - G)) :=
    Real.sq_sqrt (quadNormSq_nonneg_of_posSemidef hH.posSemidef _)
  simp only [prgnSubproblemObj_apply, hcomb, hsq]
  linarith

/-- Explicit `α`-strong convexity of `prgnSubproblemObj (prgnHessian J α) z R` on `fracSet N T`
with respect to the Frobenius norm `A ↦ √(matInner A A)` when `0 < α`. -/
theorem isStronglyConvexWrt_prgnSubproblemObj_prgnHessian {N T K_m : ℕ}
    (J : Matrix (Fin K_m) (Fin (T * N)) ℝ) {α : ℝ} (hα : 0 < α)
    (z : Matrix (Fin N) (Fin T) ℝ) {R : Matrix (Fin N) (Fin T) ℝ → ℝ}
    (hR : ConvexOn ℝ (fracSet N T) R) :
    TauCeti.IsStronglyConvexWrt (fracSet N T) (fun A ↦ Real.sqrt (matInner A A)) α
      (prgnSubproblemObj (prgnHessian J α) z R) := by
  have hsc := isStronglyConvexWrt_prgnSubproblemObj (posDef_prgnHessian J hα) z hR
  refine ⟨convex_fracSet N T, fun F hF G hG a b ha hb hab ↦ ?_⟩
  have hline := hsc.2 hF hG ha hb hab
  have hsq1 : Real.sqrt (quadNormSq (prgnHessian J α) (vecFracEquiv N T (F - G))) ^ 2 =
      quadNormSq (prgnHessian J α) (vecFracEquiv N T (F - G)) :=
    Real.sq_sqrt (quadNormSq_nonneg_of_posSemidef (posDef_prgnHessian J hα).posSemidef _)
  have hsq2 : Real.sqrt (matInner (F - G) (F - G)) ^ 2 = matInner (F - G) (F - G) :=
    Real.sq_sqrt (Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
  have hcoerc : α * matInner (F - G) (F - G) ≤
      quadNormSq (prgnHessian J α) (vecFracEquiv N T (F - G)) := by
    rw [← dotProduct_vecFracEquiv]
    exact alpha_mul_dotProduct_le_quadNormSq_prgnHessian J hα.le (vecFracEquiv N T (F - G))
  have hab_nn : 0 ≤ a * b := mul_nonneg ha hb
  rw [hsq1] at hline
  rw [hsq2]
  nlinarith

/-- Strict convexity of `prgnSubproblemObj H z R` on `fracSet N T` whenever `H.PosDef` and `R` is
convex on `fracSet N T`. -/
theorem strictConvexOn_prgnSubproblemObj {N T : ℕ}
    {H : Matrix (Fin (T * N)) (Fin (T * N)) ℝ} (hH : H.PosDef)
    (z : Matrix (Fin N) (Fin T) ℝ) {R : Matrix (Fin N) (Fin T) ℝ → ℝ}
    (hR : ConvexOn ℝ (fracSet N T) R) :
    StrictConvexOn ℝ (fracSet N T) (prgnSubproblemObj H z R) := by
  have hsc := isStronglyConvexWrt_prgnSubproblemObj hH z hR
  refine ⟨convex_fracSet N T, fun F hF G hG hne a b ha hb hab ↦ ?_⟩
  have hline := hsc.2 hF hG ha.le hb.le hab
  have hv_ne : vecFracEquiv N T (F - G) ≠ 0 := by
    rw [ne_eq, vecFracEquiv_eq_zero_iff, sub_eq_zero]
    exact hne
  have hq_pos : 0 < quadNormSq H (vecFracEquiv N T (F - G)) := quadNormSq_pos_of_posDef hH hv_ne
  have hsq : Real.sqrt (quadNormSq H (vecFracEquiv N T (F - G))) ^ 2 =
      quadNormSq H (vecFracEquiv N T (F - G)) :=
    Real.sq_sqrt hq_pos.le
  rw [hsq] at hline
  have hpen_pos : 0 < a * b * (1 / 2 * quadNormSq H (vecFracEquiv N T (F - G))) := by
    positivity
  simp only [smul_eq_mul]
  linarith

/-- **Existence and uniqueness of the scaled proximal minimizer**: for `H.PosDef`, `0 < T`, and
convex continuous `R` on `fracSet N T`, `prgnSubproblemObj H z R` admits a unique minimizer
in `fracSet N T`. -/
theorem existsUnique_isMinOn_prgnSubproblemObj {N T : ℕ} (hT : 0 < T)
    {H : Matrix (Fin (T * N)) (Fin (T * N)) ℝ} (hH : H.PosDef)
    (z : Matrix (Fin N) (Fin T) ℝ) {R : Matrix (Fin N) (Fin T) ℝ → ℝ}
    (hR_conv : ConvexOn ℝ (fracSet N T) R) (hR_cont : ContinuousOn R (fracSet N T)) :
    ∃! FStar ∈ fracSet N T, IsMinOn (prgnSubproblemObj H z R) (fracSet N T) FStar := by
  have hquad_cont : Continuous
      (fun F : Matrix (Fin N) (Fin T) ℝ ↦
        (1 / 2 : ℝ) * quadNormSq H (vecFracEquiv N T (F - z))) := by
    have heq : (fun F : Matrix (Fin N) (Fin T) ℝ ↦
        (1 / 2 : ℝ) * quadNormSq H (vecFracEquiv N T (F - z))) =
        fun F ↦ (1 / 2 : ℝ) * ∑ p : Fin (T * N),
          vecFracEquiv N T (F - z) p * ∑ q : Fin (T * N), H p q * vecFracEquiv N T (F - z) q :=
      funext fun F ↦ by simp only [quadNormSq_apply, dotProduct, Matrix.mulVec]
    rw [heq]
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦ ?_)
    have hv_cont : ∀ q : Fin (T * N),
        Continuous (fun F : Matrix (Fin N) (Fin T) ℝ ↦ vecFracEquiv N T (F - z) q) := fun q ↦ by
      simp only [vecFracEquiv_apply, Matrix.sub_apply]
      exact (continuous_id.matrix_elem _ _).sub continuous_const
    exact (hv_cont p).mul (continuous_finsetSum Finset.univ fun q _ ↦
      continuous_const.mul (hv_cont q))
  have hcont : ContinuousOn (prgnSubproblemObj H z R) (fracSet N T) := by
    have heq : prgnSubproblemObj H z R =
        fun F ↦ (1 / 2 : ℝ) * quadNormSq H (vecFracEquiv N T (F - z)) + R F :=
      funext fun F ↦ prgnSubproblemObj_apply ..
    rw [heq]
    exact hquad_cont.continuousOn.add hR_cont
  obtain ⟨FStar, hFStar, hmin⟩ :=
    (isCompact_fracSet N T).exists_isMinOn (fracSet_nonempty N hT) hcont
  refine ⟨FStar, ⟨hFStar, hmin⟩, fun G ⟨hG, hminG⟩ ↦ ?_⟩
  by_contra hne
  have hstrict := strictConvexOn_prgnSubproblemObj hH z hR_conv
  have hmid_mem : (1 / 2 : ℝ) • G + (1 / 2 : ℝ) • FStar ∈ fracSet N T :=
    (convex_fracSet N T) hG hFStar (by norm_num) (by norm_num) (by norm_num)
  have hlt : prgnSubproblemObj H z R ((1 / 2 : ℝ) • G + (1 / 2 : ℝ) • FStar) <
      (1 / 2 : ℝ) • prgnSubproblemObj H z R G + (1 / 2 : ℝ) • prgnSubproblemObj H z R FStar :=
    hstrict.2 hG hFStar hne (by norm_num) (by norm_num) (by norm_num)
  have hle1 : prgnSubproblemObj H z R FStar ≤
      prgnSubproblemObj H z R ((1 / 2 : ℝ) • G + (1 / 2 : ℝ) • FStar) := hmin hmid_mem
  have hle2 : prgnSubproblemObj H z R G ≤ prgnSubproblemObj H z R FStar := hminG hFStar
  simp only [smul_eq_mul] at hlt
  linarith

/-- Scaled proximal operator `prox_g^H(z) = argmin_{F ∈ Γ} {(1 / 2) ‖F - z‖_H² + R(F)}`. -/
def prgnScaledProx {N T : ℕ} (H : Matrix (Fin (T * N)) (Fin (T * N)) ℝ)
    (z : Matrix (Fin N) (Fin T) ℝ) (R : Matrix (Fin N) (Fin T) ℝ → ℝ) :
    Matrix (Fin N) (Fin T) ℝ := by
  classical
  exact if h : ∃ FStar ∈ fracSet N T, IsMinOn (prgnSubproblemObj H z R) (fracSet N T) FStar then
    Classical.choose h
  else
    uniformFrac N T

/-- Feasibility `prgnScaledProx H z R ∈ fracSet N T` when `H.PosDef`, `0 < T`, and `R` is convex
and continuous on `fracSet N T`. -/
theorem prgnScaledProx_mem_fracSet {N T : ℕ} (hT : 0 < T)
    {H : Matrix (Fin (T * N)) (Fin (T * N)) ℝ} (hH : H.PosDef)
    (z : Matrix (Fin N) (Fin T) ℝ) {R : Matrix (Fin N) (Fin T) ℝ → ℝ}
    (hR_conv : ConvexOn ℝ (fracSet N T) R) (hR_cont : ContinuousOn R (fracSet N T)) :
    prgnScaledProx H z R ∈ fracSet N T := by
  classical
  obtain ⟨FStar, ⟨hFStar, hmin⟩, -⟩ :=
    existsUnique_isMinOn_prgnSubproblemObj hT hH z hR_conv hR_cont
  rw [prgnScaledProx]
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact (h ⟨FStar, hFStar, hmin⟩).elim

/-- Constrained optimality of `prgnScaledProx H z R` on `fracSet N T`. -/
theorem prgnScaledProx_isMinOn {N T : ℕ} (hT : 0 < T)
    {H : Matrix (Fin (T * N)) (Fin (T * N)) ℝ} (hH : H.PosDef)
    (z : Matrix (Fin N) (Fin T) ℝ) {R : Matrix (Fin N) (Fin T) ℝ → ℝ}
    (hR_conv : ConvexOn ℝ (fracSet N T) R) (hR_cont : ContinuousOn R (fracSet N T)) :
    IsMinOn (prgnSubproblemObj H z R) (fracSet N T) (prgnScaledProx H z R) := by
  classical
  obtain ⟨FStar, ⟨hFStar, hmin⟩, -⟩ :=
    existsUnique_isMinOn_prgnSubproblemObj hT hH z hR_conv hR_cont
  rw [prgnScaledProx]
  split_ifs with h
  · exact (Classical.choose_spec h).2
  · exact (h ⟨FStar, hFStar, hmin⟩).elim

/-- Unconstrained extended-real optimality of `prgnScaledProx H z R` for `prgnProxUnconstrainedObj`.
-/
theorem prgnScaledProx_isMinOn_unconstrained {N T : ℕ} (hT : 0 < T)
    {H : Matrix (Fin (T * N)) (Fin (T * N)) ℝ} (hH : H.PosDef)
    (z : Matrix (Fin N) (Fin T) ℝ) {R : Matrix (Fin N) (Fin T) ℝ → ℝ}
    (hR_conv : ConvexOn ℝ (fracSet N T) R) (hR_cont : ContinuousOn R (fracSet N T)) :
    IsMinOn (prgnProxUnconstrainedObj H z R) Set.univ (prgnScaledProx H z R) :=
  (isMinOn_prgnObjective_iff_isMinOn_prgnUnconstrainedObj hT _ R _).mp
    ⟨prgnScaledProx_mem_fracSet hT hH z hR_conv hR_cont,
      prgnScaledProx_isMinOn hT hH z hR_conv hR_cont⟩

/-- Uniqueness characterization: any constrained minimizer of `prgnSubproblemObj H z R` equals
`prgnScaledProx H z R`. -/
theorem eq_prgnScaledProx_of_isMinOn {N T : ℕ} (hT : 0 < T)
    {H : Matrix (Fin (T * N)) (Fin (T * N)) ℝ} (hH : H.PosDef)
    (z : Matrix (Fin N) (Fin T) ℝ) {R : Matrix (Fin N) (Fin T) ℝ → ℝ}
    (hR_conv : ConvexOn ℝ (fracSet N T) R) (hR_cont : ContinuousOn R (fracSet N T))
    {F : Matrix (Fin N) (Fin T) ℝ} (hF : F ∈ fracSet N T)
    (hmin : IsMinOn (prgnSubproblemObj H z R) (fracSet N T) F) :
    F = prgnScaledProx H z R := by
  obtain ⟨_, _, huniq⟩ := existsUnique_isMinOn_prgnSubproblemObj hT hH z hR_conv hR_cont
  exact (huniq F ⟨hF, hmin⟩).trans
    (huniq _ ⟨prgnScaledProx_mem_fracSet hT hH z hR_conv hR_cont,
      prgnScaledProx_isMinOn hT hH z hR_conv hR_cont⟩).symm

/-- Subproblem gradient matrix `∇𝒥̃(F) = H (F - z) + gradR`. -/
def prgnSubproblemGrad {N T : ℕ} (H : Matrix (Fin (T * N)) (Fin (T * N)) ℝ)
    (z : Matrix (Fin N) (Fin T) ℝ) (gradR : Matrix (Fin N) (Fin T) ℝ)
    (F : Matrix (Fin N) (Fin T) ℝ) : Matrix (Fin N) (Fin T) ℝ :=
  (vecFracEquiv N T).symm (H *ᵥ vecFracEquiv N T (F - z)) + gradR

lemma prgnSubproblemGrad_def {N T : ℕ} (H : Matrix (Fin (T * N)) (Fin (T * N)) ℝ)
    (z : Matrix (Fin N) (Fin T) ℝ) (gradR : Matrix (Fin N) (Fin T) ℝ)
    (F : Matrix (Fin N) (Fin T) ℝ) :
    prgnSubproblemGrad H z gradR F =
      (vecFracEquiv N T).symm (H *ᵥ vecFracEquiv N T (F - z)) + gradR := rfl

@[simp, grind =]
lemma prgnSubproblemGrad_apply {N T : ℕ} (H : Matrix (Fin (T * N)) (Fin (T * N)) ℝ)
    (z : Matrix (Fin N) (Fin T) ℝ) (gradR : Matrix (Fin N) (Fin T) ℝ)
    (F : Matrix (Fin N) (Fin T) ℝ) :
    prgnSubproblemGrad H z gradR F =
      (vecFracEquiv N T).symm (H *ᵥ vecFracEquiv N T (F - z)) + gradR := rfl

section FDerivSubproblem
open scoped Matrix.Norms.Elementwise

private lemma hasFDerivAt_half_quadNormSq_sub {N T : ℕ}
    {H : Matrix (Fin (T * N)) (Fin (T * N)) ℝ} (hH : H.IsSymm)
    (z F : Matrix (Fin N) (Fin T) ℝ) :
    HasFDerivAt
      (fun G : Matrix (Fin N) (Fin T) ℝ ↦
        (1 / 2 : ℝ) * quadNormSq H (vecFracEquiv N T (G - z)))
      (matInnerCLM ((vecFracEquiv N T).symm (H *ᵥ vecFracEquiv N T (F - z)))) F := by
  let projP : Fin (T * N) → Matrix (Fin N) (Fin T) ℝ →L[ℝ] ℝ := fun p ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (T * N) ↦ ℝ) p).comp (vecFracCLM N T)
  have hproj_apply : ∀ (p : Fin (T * N)) (dG : Matrix (Fin N) (Fin T) ℝ),
      projP p dG = vecFracEquiv N T dG p := fun _ _ ↦ rfl
  have hproj_fderiv : ∀ p : Fin (T * N),
      HasFDerivAt (fun G : Matrix (Fin N) (Fin T) ℝ ↦ vecFracEquiv N T (G - z) p)
        (projP p) F := fun p ↦ by
    have heq : (fun G : Matrix (Fin N) (Fin T) ℝ ↦ vecFracEquiv N T (G - z) p) =
        fun G ↦ vecFracEquiv N T G p - vecFracEquiv N T z p :=
      funext fun G ↦ by rw [map_sub, Pi.sub_apply]
    rw [heq]
    exact (projP p).hasFDerivAt.sub_const _
  have hterm : ∀ p q : Fin (T * N),
      HasFDerivAt
        (fun G : Matrix (Fin N) (Fin T) ℝ ↦
          H p q * (vecFracEquiv N T (G - z) p * vecFracEquiv N T (G - z) q))
        ((H p q * vecFracEquiv N T (F - z) p) • projP q +
          (H p q * vecFracEquiv N T (F - z) q) • projP p) F := fun p q ↦ by
    have hm := ((hproj_fderiv p).mul (hproj_fderiv q)).const_mul (H p q)
    have hsmul : H p q • (vecFracEquiv N T (F - z) p • projP q +
        vecFracEquiv N T (F - z) q • projP p) =
      (H p q * vecFracEquiv N T (F - z) p) • projP q +
        (H p q * vecFracEquiv N T (F - z) q) • projP p := by
      rw [smul_add, mul_smul, mul_smul]
    exact hm.congr_fderiv hsmul
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun p _ ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun q _ ↦ hterm p q).const_mul (1 / 2 : ℝ)
  have hclm :
      (1 / 2 : ℝ) • ∑ p : Fin (T * N), ∑ q : Fin (T * N),
        ((H p q * vecFracEquiv N T (F - z) p) • projP q +
          (H p q * vecFracEquiv N T (F - z) q) • projP p) =
      matInnerCLM ((vecFracEquiv N T).symm (H *ᵥ vecFracEquiv N T (F - z))) := by
    ext dG
    conv_lhs => rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply]
    have hinner : ∀ p : Fin (T * N),
        (∑ q : Fin (T * N),
          ((H p q * vecFracEquiv N T (F - z) p) • projP q +
            (H p q * vecFracEquiv N T (F - z) q) • projP p)) dG =
        ∑ q : Fin (T * N),
          (H p q * vecFracEquiv N T (F - z) p * vecFracEquiv N T dG q +
            H p q * vecFracEquiv N T (F - z) q * vecFracEquiv N T dG p) := fun p ↦ by
      rw [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [add_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply,
        hproj_apply, hproj_apply, smul_eq_mul, smul_eq_mul]
    simp_rw [hinner]
    change (1 / 2 : ℝ) * ∑ p : Fin (T * N), ∑ q : Fin (T * N),
        (H p q * vecFracEquiv N T (F - z) p * vecFracEquiv N T dG q +
          H p q * vecFracEquiv N T (F - z) q * vecFracEquiv N T dG p) =
      matInner ((vecFracEquiv N T).symm (H *ᵥ vecFracEquiv N T (F - z))) dG
    rw [matInner_vecFracEquiv_symm_left, dotProduct]
    simp_rw [Finset.sum_add_distrib]
    have hswap :
        (∑ p : Fin (T * N), ∑ q : Fin (T * N),
          H p q * vecFracEquiv N T (F - z) p * vecFracEquiv N T dG q) =
        ∑ p : Fin (T * N), ∑ q : Fin (T * N),
          H p q * vecFracEquiv N T (F - z) q * vecFracEquiv N T dG p := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have hpq : H q p = H p q := congrFun (congrFun hH.eq p) q
      rw [hpq]
    rw [hswap, ← two_mul, ← mul_assoc]
    norm_num
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Pi.sub_apply]
    exact Finset.sum_congr rfl fun q _ ↦ rfl
  refine (hsum.congr_fderiv hclm).congr_of_eventuallyEq (Filter.Eventually.of_forall fun G ↦ ?_)
  simp only [quadNormSq_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- **Fréchet derivative and gradient formula for `𝒥̃`**: when `H` is symmetric and `R` has
Fréchet derivative `matInnerCLM gradR` at `F`, `prgnSubproblemObj H z R` has Fréchet derivative
`matInnerCLM (prgnSubproblemGrad H z gradR F)`. -/
theorem hasFDerivAt_prgnSubproblemObj {N T : ℕ} {H : Matrix (Fin (T * N)) (Fin (T * N)) ℝ}
    (hH : H.IsSymm) (z : Matrix (Fin N) (Fin T) ℝ) {R : Matrix (Fin N) (Fin T) ℝ → ℝ}
    {gradR F : Matrix (Fin N) (Fin T) ℝ}
    (hR : HasFDerivAt R (matInnerCLM gradR) F) :
    HasFDerivAt (prgnSubproblemObj H z R)
      (matInnerCLM (prgnSubproblemGrad H z gradR F)) F := by
  have htot := (hasFDerivAt_half_quadNormSq_sub hH z F).add hR
  have hclm :
      matInnerCLM ((vecFracEquiv N T).symm (H *ᵥ vecFracEquiv N T (F - z))) +
        matInnerCLM gradR =
      matInnerCLM (prgnSubproblemGrad H z gradR F) := by
    ext dG
    simp only [add_apply, matInnerCLM_apply, prgnSubproblemGrad_apply, matInner_add_left]
  exact (htot.congr_fderiv hclm).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun G ↦ (prgnSubproblemObj_apply H z R G).symm)

/-- Specialization of `hasFDerivAt_prgnSubproblemObj` to `R = tikhonovReg α_emda` with
`∇R(F) = α_emda • F`. -/
theorem hasFDerivAt_prgnSubproblemObj_tikhonov {N T : ℕ}
    {H : Matrix (Fin (T * N)) (Fin (T * N)) ℝ} (hH : H.IsSymm)
    (z : Matrix (Fin N) (Fin T) ℝ) (α_emda : ℝ) (F : Matrix (Fin N) (Fin T) ℝ) :
    HasFDerivAt (prgnSubproblemObj H z (tikhonovReg α_emda))
      (matInnerCLM (prgnSubproblemGrad H z (α_emda • F) F)) F :=
  hasFDerivAt_prgnSubproblemObj hH z (hasFDerivAt_tikhonovReg α_emda F)

end FDerivSubproblem

/-! ### 3. EMDA Sub-Loop, Background Initialization, and FR-PRGN Algorithm -/

section AlgorithmOne

/-- Diminishing EMDA step size `t_ℓ = (√(2 ln T) / L_J) / √ℓ`. -/
def emdaStepSize (T : ℕ) (L_J : ℝ) (ℓ : ℕ) : ℝ :=
  (Real.sqrt (2 * Real.log T) / L_J) / Real.sqrt ℓ

lemma emdaStepSize_def (T : ℕ) (L_J : ℝ) (ℓ : ℕ) :
    emdaStepSize T L_J ℓ = (Real.sqrt (2 * Real.log T) / L_J) / Real.sqrt ℓ := rfl

@[simp, grind =]
lemma emdaStepSize_apply (T : ℕ) (L_J : ℝ) (ℓ : ℕ) :
    emdaStepSize T L_J ℓ = (Real.sqrt (2 * Real.log T) / L_J) / Real.sqrt ℓ := rfl

/-- Strict positivity `0 < emdaStepSize T L_J ℓ` whenever `2 ≤ T`, `0 < L_J`, and `1 ≤ ℓ`. -/
theorem emdaStepSize_pos {T : ℕ} (hT : 2 ≤ T) {L_J : ℝ} (hL : 0 < L_J) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    0 < emdaStepSize T L_J ℓ := by
  have hT_gt : (1 : ℝ) < T := by
    have : (2 : ℝ) ≤ T := Nat.cast_le.mpr hT
    linarith
  have hlog_pos : 0 < Real.log T := Real.log_pos hT_gt
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  rw [emdaStepSize_apply]
  exact div_pos (div_pos (Real.sqrt_pos.mpr (mul_pos zero_lt_two hlog_pos)) hL)
    (Real.sqrt_pos.mpr hℓ_pos)

/-- Dual-space EMDA inner loop computing `F^{(k, ℓ)}` for `ℓ = 1, ..., L` via
`rowSoftmax (matLog F - t_ℓ • grad F)`. -/
def emdaLoop {N T : ℕ} (T_dim : ℕ) (L_J : ℝ)
    (grad : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin N) (Fin T) ℝ)
    (F_init : Matrix (Fin N) (Fin T) ℝ) : ℕ → Matrix (Fin N) (Fin T) ℝ
  | 0 => F_init
  | ℓ + 1 =>
    let F_prev := emdaLoop T_dim L_J grad F_init ℓ
    rowSoftmax (matLog F_prev - emdaStepSize T_dim L_J (ℓ + 1) • grad F_prev)

@[simp, grind =]
lemma emdaLoop_zero {N T : ℕ} (T_dim : ℕ) (L_J : ℝ)
    (grad : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin N) (Fin T) ℝ)
    (F_init : Matrix (Fin N) (Fin T) ℝ) :
    emdaLoop T_dim L_J grad F_init 0 = F_init := rfl

@[simp, grind =]
lemma emdaLoop_succ {N T : ℕ} (T_dim : ℕ) (L_J : ℝ)
    (grad : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin N) (Fin T) ℝ)
    (F_init : Matrix (Fin N) (Fin T) ℝ) (ℓ : ℕ) :
    emdaLoop T_dim L_J grad F_init (ℓ + 1) =
      rowSoftmax
        (matLog (emdaLoop T_dim L_J grad F_init ℓ) -
          emdaStepSize T_dim L_J (ℓ + 1) • grad (emdaLoop T_dim L_J grad F_init ℓ)) := rfl

/-- Explicit multiplicative-weights EMDA inner loop using `emdaExplicitStep`. -/
def emdaExplicitLoop {N T : ℕ} (T_dim : ℕ) (L_J : ℝ)
    (grad : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin N) (Fin T) ℝ)
    (F_init : Matrix (Fin N) (Fin T) ℝ) : ℕ → Matrix (Fin N) (Fin T) ℝ
  | 0 => F_init
  | ℓ + 1 =>
    let F_prev := emdaExplicitLoop T_dim L_J grad F_init ℓ
    emdaExplicitStep F_prev (emdaStepSize T_dim L_J (ℓ + 1)) (grad F_prev)

@[simp, grind =]
lemma emdaExplicitLoop_zero {N T : ℕ} (T_dim : ℕ) (L_J : ℝ)
    (grad : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin N) (Fin T) ℝ)
    (F_init : Matrix (Fin N) (Fin T) ℝ) :
    emdaExplicitLoop T_dim L_J grad F_init 0 = F_init := rfl

@[simp, grind =]
lemma emdaExplicitLoop_succ {N T : ℕ} (T_dim : ℕ) (L_J : ℝ)
    (grad : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin N) (Fin T) ℝ)
    (F_init : Matrix (Fin N) (Fin T) ℝ) (ℓ : ℕ) :
    emdaExplicitLoop T_dim L_J grad F_init (ℓ + 1) =
      emdaExplicitStep (emdaExplicitLoop T_dim L_J grad F_init ℓ)
        (emdaStepSize T_dim L_J (ℓ + 1)) (grad (emdaExplicitLoop T_dim L_J grad F_init ℓ)) := rfl

/-- `emdaExplicitLoop` preserves the feasible constraint set `fracSet N T` for all `L : ℕ`. -/
theorem emdaExplicitLoop_mem_fracSet {N T : ℕ} (T_dim : ℕ) (L_J : ℝ)
    (grad : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin N) (Fin T) ℝ)
    {F_init : Matrix (Fin N) (Fin T) ℝ} (hF : F_init ∈ fracSet N T) (L : ℕ) :
    emdaExplicitLoop T_dim L_J grad F_init L ∈ fracSet N T := by
  induction L with
  | zero => exact hF
  | succ ℓ ih => exact emdaExplicitStep_mem_fracSet ih _ _

/-- `emdaExplicitLoop` preserves the relative interior `fracSetInterior N T` for all `L : ℕ`. -/
theorem emdaExplicitLoop_mem_fracSetInterior {N T : ℕ} (T_dim : ℕ) (L_J : ℝ)
    (grad : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin N) (Fin T) ℝ)
    {F_init : Matrix (Fin N) (Fin T) ℝ} (hF : F_init ∈ fracSetInterior N T) (L : ℕ) :
    emdaExplicitLoop T_dim L_J grad F_init L ∈ fracSetInterior N T := by
  induction L with
  | zero => exact hF
  | succ ℓ ih => exact emdaExplicitStep_mem_fracSetInterior ih _ _

/-- On any interior initialization `F_init ∈ fracSetInterior N T`, the softmax-log EMDA loop
`emdaLoop` and explicit multiplicative-weights loop `emdaExplicitLoop` coincide at every step. -/
theorem emdaLoop_eq_emdaExplicitLoop {N T : ℕ} (T_dim : ℕ) (L_J : ℝ)
    (grad : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin N) (Fin T) ℝ)
    {F_init : Matrix (Fin N) (Fin T) ℝ} (hF : F_init ∈ fracSetInterior N T) (L : ℕ) :
    emdaLoop T_dim L_J grad F_init L = emdaExplicitLoop T_dim L_J grad F_init L := by
  induction L with
  | zero => rfl
  | succ ℓ ih =>
    rw [emdaLoop_succ, emdaExplicitLoop_succ, ih]
    have hmem := emdaExplicitLoop_mem_fracSetInterior T_dim L_J grad hF ℓ
    exact (emdaDualStep_eq_rowSoftmax_matLog _ _ _).symm.trans
      (emdaDualStep_eq_emdaExplicitStep hmem _ _)

/-- For `1 ≤ L` and `0 < T`, `emdaLoop` lands in `fracSetInterior N T` for every initial matrix. -/
theorem emdaLoop_mem_fracSetInterior {N T : ℕ} (hT : 0 < T) (T_dim : ℕ) (L_J : ℝ)
    (grad : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin N) (Fin T) ℝ)
    (F_init : Matrix (Fin N) (Fin T) ℝ) {L : ℕ} (hL : 1 ≤ L) :
    emdaLoop T_dim L_J grad F_init L ∈ fracSetInterior N T := by
  obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  rw [emdaLoop_succ]
  exact rowSoftmax_mem_fracSetInterior hT _

/-- Background-tissue initialization `F^{(0)} = [1_N, 0, ..., 0]`. -/
def bgInitFrac (N T : ℕ) : Matrix (Fin N) (Fin T) ℝ :=
  Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 0

lemma bgInitFrac_def (N T : ℕ) :
    bgInitFrac N T = Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 0 := rfl

@[simp, grind =]
lemma bgInitFrac_apply (N T : ℕ) (n : Fin N) (j : Fin T) :
    bgInitFrac N T n j = if j.1 = 0 then 1 else 0 := rfl

/-- For `0 < T`, `bgInitFrac N T` equals the corner matrix `cornerFrac N T (fun _ ↦ ⟨0, hT⟩)`. -/
theorem bgInitFrac_eq_cornerFrac (N : ℕ) {T : ℕ} (hT : 0 < T) :
    bgInitFrac N T = cornerFrac N T (fun _ ↦ ⟨0, hT⟩) := by
  ext n j
  simp [bgInitFrac_apply, cornerFrac_apply, Fin.ext_iff]

/-- For `0 < T`, `bgInitFrac N T` belongs to `fracSet N T`. -/
theorem bgInitFrac_mem_fracSet (N : ℕ) {T : ℕ} (hT : 0 < T) :
    bgInitFrac N T ∈ fracSet N T := by
  rw [bgInitFrac_eq_cornerFrac N hT]
  exact cornerFrac_mem_fracSet N T _

/-- For `0 < N` and `2 ≤ T`, `bgInitFrac N T` lies on the boundary of `fracSet N T`, not in
`fracSetInterior N T`. -/
theorem bgInitFrac_notMem_fracSetInterior {N T : ℕ} (hN : 0 < N) (hT : 2 ≤ T) :
    bgInitFrac N T ∉ fracSetInterior N T := by
  intro hmem
  have hpos := hmem.1 ⟨0, hN⟩ ⟨1, by omega⟩
  simp [bgInitFrac_apply] at hpos

/-- **Boundary-face invariance of pure-background initialization**: under `emdaExplicitLoop`,
starting at `bgInitFrac N T` leaves every iterate equal to `bgInitFrac N T` because columns
`j ≥ 1` are zero-absorbed. -/
theorem emdaExplicitLoop_bgInitFrac_eq_self {N T : ℕ} (hT : 0 < T) (T_dim : ℕ) (L_J : ℝ)
    (grad : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin N) (Fin T) ℝ) (L : ℕ) :
    emdaExplicitLoop T_dim L_J grad (bgInitFrac N T) L = bgInitFrac N T := by
  induction L with
  | zero => rfl
  | succ ℓ ih =>
    rw [emdaExplicitLoop_succ, ih]
    ext n j
    by_cases hj : j.1 = 0
    · have hj0 : j = ⟨0, hT⟩ := Fin.ext hj
      subst hj0
      simp only [emdaExplicitStep_apply, bgInitFrac_apply, ↓reduceIte, one_mul]
      rw [Finset.sum_eq_single ⟨0, hT⟩]
      · simp
      · intro k _ hk
        have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
        simp [hk0]
      · intro hm
        exact (hm (Finset.mem_univ _)).elim
    · simp [emdaExplicitStep_apply, bgInitFrac_apply, hj]

/-- One outer FR-PRGN iteration combining the Gauss–Newton metric update `H`, inexact Newton step
`z`, and `L` inner EMDA steps. -/
def frPrgnOuterStep {N T K_m : ℕ}
    (resMap : Matrix (Fin N) (Fin T) ℝ → Fin K_m → ℝ)
    (jacMap : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin K_m) (Fin (T * N)) ℝ)
    (gradR : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin N) (Fin T) ℝ)
    (α β L_J : ℝ) (F_hat : Matrix (Fin N) (Fin T) ℝ) (L : ℕ)
    (F_prev : Matrix (Fin N) (Fin T) ℝ) : Matrix (Fin N) (Fin T) ℝ :=
  let J := jacMap F_prev
  let r_vec := resMap F_prev
  let H := prgnHessian J α
  let z := prgnGradStep J r_vec α β F_hat F_prev
  emdaLoop T L_J (fun F ↦ prgnSubproblemGrad H z (gradR F) F) F_prev L

/-- Explicit multiplicative-weights outer FR-PRGN step using `emdaExplicitLoop`. -/
def frPrgnExplicitOuterStep {N T K_m : ℕ}
    (resMap : Matrix (Fin N) (Fin T) ℝ → Fin K_m → ℝ)
    (jacMap : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin K_m) (Fin (T * N)) ℝ)
    (gradR : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin N) (Fin T) ℝ)
    (α β L_J : ℝ) (F_hat : Matrix (Fin N) (Fin T) ℝ) (L : ℕ)
    (F_prev : Matrix (Fin N) (Fin T) ℝ) : Matrix (Fin N) (Fin T) ℝ :=
  let J := jacMap F_prev
  let r_vec := resMap F_prev
  let H := prgnHessian J α
  let z := prgnGradStep J r_vec α β F_hat F_prev
  emdaExplicitLoop T L_J (fun F ↦ prgnSubproblemGrad H z (gradR F) F) F_prev L

/-- Equivalence of `frPrgnOuterStep` and `frPrgnExplicitOuterStep` from any interior state
`F_prev ∈ fracSetInterior N T`. -/
theorem frPrgnOuterStep_eq_explicit {N T K_m : ℕ}
    (resMap : Matrix (Fin N) (Fin T) ℝ → Fin K_m → ℝ)
    (jacMap : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin K_m) (Fin (T * N)) ℝ)
    (gradR : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin N) (Fin T) ℝ)
    (α β L_J : ℝ) (F_hat : Matrix (Fin N) (Fin T) ℝ) (L : ℕ)
    {F_prev : Matrix (Fin N) (Fin T) ℝ} (hF : F_prev ∈ fracSetInterior N T) :
    frPrgnOuterStep resMap jacMap gradR α β L_J F_hat L F_prev =
      frPrgnExplicitOuterStep resMap jacMap gradR α β L_J F_hat L F_prev :=
  emdaLoop_eq_emdaExplicitLoop T L_J _ hF L

/-- For `1 ≤ L` and `0 < T`, `frPrgnOuterStep` always maps into `fracSetInterior N T`. -/
theorem frPrgnOuterStep_mem_fracSetInterior {N T K_m : ℕ} (hT : 0 < T)
    (resMap : Matrix (Fin N) (Fin T) ℝ → Fin K_m → ℝ)
    (jacMap : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin K_m) (Fin (T * N)) ℝ)
    (gradR : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin N) (Fin T) ℝ)
    (α β L_J : ℝ) (F_hat : Matrix (Fin N) (Fin T) ℝ) {L : ℕ} (hL : 1 ≤ L)
    (F_prev : Matrix (Fin N) (Fin T) ℝ) :
    frPrgnOuterStep resMap jacMap gradR α β L_J F_hat L F_prev ∈ fracSetInterior N T :=
  emdaLoop_mem_fracSetInterior hT T L_J _ F_prev hL

/-- `K`-step FR-PRGN outer rollout starting from `F₀`. -/
def frPrgnIter {N T K_m : ℕ}
    (resMap : Matrix (Fin N) (Fin T) ℝ → Fin K_m → ℝ)
    (jacMap : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin K_m) (Fin (T * N)) ℝ)
    (gradR : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin N) (Fin T) ℝ)
    (α β L_J : ℝ) (F_hat : Matrix (Fin N) (Fin T) ℝ) (L : ℕ)
    (F₀ : Matrix (Fin N) (Fin T) ℝ) : ℕ → Matrix (Fin N) (Fin T) ℝ
  | 0 => F₀
  | k + 1 =>
    frPrgnOuterStep resMap jacMap gradR α β L_J F_hat L
      (frPrgnIter resMap jacMap gradR α β L_J F_hat L F₀ k)

@[simp, grind =]
lemma frPrgnIter_zero {N T K_m : ℕ}
    (resMap : Matrix (Fin N) (Fin T) ℝ → Fin K_m → ℝ)
    (jacMap : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin K_m) (Fin (T * N)) ℝ)
    (gradR : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin N) (Fin T) ℝ)
    (α β L_J : ℝ) (F_hat : Matrix (Fin N) (Fin T) ℝ) (L : ℕ)
    (F₀ : Matrix (Fin N) (Fin T) ℝ) :
    frPrgnIter resMap jacMap gradR α β L_J F_hat L F₀ 0 = F₀ := rfl

@[simp, grind =]
lemma frPrgnIter_succ {N T K_m : ℕ}
    (resMap : Matrix (Fin N) (Fin T) ℝ → Fin K_m → ℝ)
    (jacMap : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin K_m) (Fin (T * N)) ℝ)
    (gradR : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin N) (Fin T) ℝ)
    (α β L_J : ℝ) (F_hat : Matrix (Fin N) (Fin T) ℝ) (L : ℕ)
    (F₀ : Matrix (Fin N) (Fin T) ℝ) (k : ℕ) :
    frPrgnIter resMap jacMap gradR α β L_J F_hat L F₀ (k + 1) =
      frPrgnOuterStep resMap jacMap gradR α β L_J F_hat L
        (frPrgnIter resMap jacMap gradR α β L_J F_hat L F₀ k) := rfl

/-- For `1 ≤ L`, `0 < T`, and `1 ≤ K`, every FR-PRGN iterate `frPrgnIter ... F₀ K` belongs to
`fracSetInterior N T` (and hence to `fracSet N T`), even when initialized at `bgInitFrac N T`. -/
theorem frPrgnIter_mem_fracSetInterior {N T K_m : ℕ} (hT : 0 < T)
    (resMap : Matrix (Fin N) (Fin T) ℝ → Fin K_m → ℝ)
    (jacMap : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin K_m) (Fin (T * N)) ℝ)
    (gradR : Matrix (Fin N) (Fin T) ℝ → Matrix (Fin N) (Fin T) ℝ)
    (α β L_J : ℝ) (F_hat : Matrix (Fin N) (Fin T) ℝ) {L : ℕ} (hL : 1 ≤ L)
    (F₀ : Matrix (Fin N) (Fin T) ℝ) {K : ℕ} (hK : 1 ≤ K) :
    frPrgnIter resMap jacMap gradR α β L_J F_hat L F₀ K ∈ fracSetInterior N T := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hK)
  rw [frPrgnIter_succ]
  exact frPrgnOuterStep_mem_fracSetInterior hT resMap jacMap gradR α β L_J F_hat hL _

end AlgorithmOne

/-! ### 5. Concrete 2D Unit-Disk and Overlap-Spectra Instantiations -/

section ConcreteVariationalWitness

/-- Gauss–Newton Hessian `H₀` on the 2D unit-disk CEM model with `overlapSpectraMatrix` at the
half-disk volume-fraction matrix `volumeFractionMat halfDiskPart halfDiskSubpart`. -/
def diskPrgnHessian (z : Fin 2 → ℝ) {α : ℝ} : Matrix (Fin (3 * 2)) (Fin (3 * 2)) ℝ :=
  prgnHessian
    (cemFullJacobianMatrix zero_lt_two isBoundedLipschitzDomain_unitDisk2D diskElectrodes2
      isMeasurablePartition_halfDiskPart diskFEM2 isClosed_diskFEM2 z diskCurrent0
      overlapSpectraMatrix overlapRefSpectrum (by omega)
      (matrixEquivCols 2 3 (volumeFractionMat halfDiskPart halfDiskSubpart))) α

/-- Strict positive definiteness and invertibility of `diskPrgnHessian z` for every `α > 0`. -/
theorem posDef_and_isUnit_diskPrgnHessian (z : Fin 2 → ℝ) {α : ℝ} (hα : 0 < α) :
    (diskPrgnHessian z (α := α)).PosDef ∧ IsUnit (diskPrgnHessian z (α := α)) :=
  ⟨posDef_prgnHessian _ hα, isUnit_prgnHessian _ hα⟩

section FDerivConcrete
open scoped Matrix.Norms.Elementwise

/-- **Joint unit-disk FR-PRGN differentiability and gradient witness**: at
`F₀ = volumeFractionMat halfDiskPart halfDiskSubpart`, the regularized CEM smooth objective
`cemPrgnSmoothTerm` has exact Fréchet derivative `matInnerCLM (prgnGrad ...)`. -/
theorem hasFDerivAt_diskCemPrgnSmoothTerm {z : Fin 2 → ℝ} (hz : ∀ p, 0 < z p)
    (y : Fin 2 → Fin 1 → Fin (2 - 1) → ℝ) (α : ℝ) (F_hat : Matrix (Fin 2) (Fin 3) ℝ) :
    HasFDerivAt
      (cemPrgnSmoothTerm zero_lt_two isBoundedLipschitzDomain_unitDisk2D diskElectrodes2
        isMeasurablePartition_halfDiskPart diskFEM2 isClosed_diskFEM2 z diskCurrent0
        overlapSpectraMatrix overlapRefSpectrum (by omega) y α F_hat)
      (matInnerCLM
        (prgnGrad
          (cemFullJacobianMatrix zero_lt_two isBoundedLipschitzDomain_unitDisk2D diskElectrodes2
            isMeasurablePartition_halfDiskPart diskFEM2 isClosed_diskFEM2 z diskCurrent0
            overlapSpectraMatrix overlapRefSpectrum (by omega)
            (matrixEquivCols 2 3 (volumeFractionMat halfDiskPart halfDiskSubpart)))
          (cemVecForwardMap zero_lt_two isBoundedLipschitzDomain_unitDisk2D diskElectrodes2
            isMeasurablePartition_halfDiskPart diskFEM2 isClosed_diskFEM2 z diskCurrent0
            overlapSpectraMatrix overlapRefSpectrum (by omega)
            (vecFracEquiv 2 3 (volumeFractionMat halfDiskPart halfDiskSubpart)) -
              vecMeasEquiv 2 1 2 y)
          α F_hat (volumeFractionMat halfDiskPart halfDiskSubpart)))
      (volumeFractionMat halfDiskPart halfDiskSubpart) :=
  hasFDerivAt_prgnSmoothTerm (vecMeasEquiv 2 1 2 y) α F_hat
    (volumeFractionMat halfDiskPart halfDiskSubpart) _
    (hasFDerivAt_cemVecForwardMap zero_lt_two isBoundedLipschitzDomain_unitDisk2D diskElectrodes2
      isMeasurablePartition_halfDiskPart diskFEM2 isClosed_diskFEM2 z diskCurrent0
      overlapSpectraMatrix overlapRefSpectrum (by omega) isPreconnected_unitDisk2D hz
      (mem_posConductivityCone_of_mem_fracSet (by omega) overlapSpectraMatrix_pos
        overlapRefSpectrum_pos volumeFractionMat_halfDisk_mem_fracSet))

end FDerivConcrete

/-- Starting from `bgInitFrac 2 3`, every outer iterate `K ≥ 1` of `frPrgnIter` with `L ≥ 1` inner
EMDA steps lies in the strict relative interior `fracSetInterior 2 3`. -/
theorem diskFrPrgnIter_mem_fracSetInterior (z : Fin 2 → ℝ)
    (y : Fin 2 → Fin 1 → Fin (2 - 1) → ℝ) (α β α_emda L_J : ℝ)
    (F_hat : Matrix (Fin 2) (Fin 3) ℝ) {L K : ℕ} (hL : 1 ≤ L) (hK : 1 ≤ K) :
    frPrgnIter
        (fun F ↦
          cemVecForwardMap zero_lt_two isBoundedLipschitzDomain_unitDisk2D diskElectrodes2
            isMeasurablePartition_halfDiskPart diskFEM2 isClosed_diskFEM2 z diskCurrent0
            overlapSpectraMatrix overlapRefSpectrum (by omega) (vecFracEquiv 2 3 F) -
          vecMeasEquiv 2 1 2 y)
        (fun F ↦
          cemFullJacobianMatrix zero_lt_two isBoundedLipschitzDomain_unitDisk2D diskElectrodes2
            isMeasurablePartition_halfDiskPart diskFEM2 isClosed_diskFEM2 z diskCurrent0
            overlapSpectraMatrix overlapRefSpectrum (by omega) (matrixEquivCols 2 3 F))
        (fun F ↦ α_emda • F) α β L_J F_hat L (bgInitFrac 2 3) K ∈
      fracSetInterior 2 3 :=
  frPrgnIter_mem_fracSetInterior (by omega) _ _ _ α β L_J F_hat hL (bgInitFrac 2 3) hK


end ConcreteVariationalWitness

end Papers.arxiv_2507_16678
end
