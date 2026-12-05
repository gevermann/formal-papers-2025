module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nishant Jain, Tong Zhang, "A Sharp
   KL-Convergence Analysis for Diffusion Models under Minimal Assumptions", arXiv:2508.16306
   (v1), https://arxiv.org/abs/2508.16306v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16306.KLDecomposition
public import Papers.arxiv_2508_16306.ProbabilityFlowGrowth
public import Papers.arxiv_2508_16306.ScheduleCalculus
public import Papers.arxiv_2508_16306.ScoreRegularity

import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Probability Flow ODE Marginal Invariance and Discretization Error (`arXiv:2508.16306v1`)

This module establishes pushforward invariance of the rescaled and forward Ornstein–Uhlenbeck
marginal distributions under the Probability Flow ODE (via Liouville's determinant formula and
Jacobian change of variables) and proves Lemma A.4 together with its original-coordinate
discretization error bound under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_16306.rescaledMarginal_map_rescaledPFFlow_eq`,
  `Papers.arxiv_2508_16306.ouMarginal_map_pfFlow_eq`,
  `Papers.arxiv_2508_16306.ouMarginal_map_trueMidpoint_eq`,
  `Papers.arxiv_2508_16306.rescaledPFFlow_marginal_invariance_grid`: marginal invariance of
  `rescaledMarginal` and `ouMarginal` under the rescaled and forward OU Probability Flow ODEs.
* `Papers.arxiv_2508_16306.rescaledTrueMidpoint_sub_rescaledDiscretizedMidpoint_eq`,
  `Papers.arxiv_2508_16306.norm_rescaledTrueMidpoint_sub_rescaledDiscretizedMidpoint_sq_le`,
  `integrable_norm_rescaledTrueMidpoint_sub_rescaledDiscretizedMidpoint_sq`,
  `integral_norm_rescaledTrueMidpoint_sub_rescaledDiscretizedMidpoint_sq_le`:
  exact integral remainder, pointwise Cauchy–Schwarz bound, square-integrability, and expectation
  discretization bound (`Lemma A.4`).
* `Papers.arxiv_2508_16306.integrable_norm_trueMidpoint_sub_discretizedTrueMidpoint_sq`,
  `Papers.arxiv_2508_16306.integral_norm_trueMidpoint_sub_discretizedTrueMidpoint_sq_le`:
  square-integrability and discretization error bound in original Ornstein–Uhlenbeck coordinates.

## Source correspondence

* `main.tex`, Section 2 (lines 94–97), Section A.1 (lines 395–405),
  and Section A.2 (lines 480–545), Lemma A.4.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology ContDiff
open scoped ENNReal Interval RealInnerProductSpace

namespace Papers.arxiv_2508_16306

/-! ### Private Matrix, Grid, and Calculus Helpers -/

private lemma grid_t_pos {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T) :
    ∀ j, j ≤ K + 1 → 0 < t j
  | 0, _ => by rw [hg.t_zero]; exact hg.delta_pos
  | j + 1, hj => (grid_t_pos hg j (by omega)).trans (hg.strict_mono j (by omega))

private lemma grid_t_sub_two_lt {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    t (k - 2) < t k := by
  have h1 : t (k - 2) < t (k - 1) := by
    have heq : k - 2 + 1 = k - 1 := by omega
    rw [← heq]
    exact hg.strict_mono (k - 2) (by omega)
  have h2 : t (k - 1) < t k := by
    have heq : k - 1 + 1 = k := by omega
    rw [← heq]
    exact hg.strict_mono (k - 1) (by omega)
  exact h1.trans h2

private lemma twoStepSize_eq_sub (t : ℕ → ℝ) (k : ℕ) :
    twoStepSize t k = t k - t (k - 2) := by
  simp only [twoStepSize_apply, stepSize_apply, Nat.sub_sub]
  ring

private def toMatrixEquiv (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) ≃L[ℝ]
      Matrix (Fin d) (Fin d) ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin d)) (F' := EuclideanSpace ℝ (Fin d))).symm.trans
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis))

private def toMatrixCLM (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ]
      Matrix (Fin d) (Fin d) ℝ :=
  (toMatrixEquiv d).toContinuousLinearMap

private lemma toMatrixCLM_apply {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    toMatrixCLM d L =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis L.toLinearMap := by
  rfl

private lemma toMatrixCLM_entry {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    toMatrixCLM d L i j = L (EuclideanSpace.single j 1) i := by
  rw [toMatrixCLM_apply, LinearMap.toMatrix_apply]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

private lemma toMatrixCLM_id (d : ℕ) :
    toMatrixCLM d (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) = 1 := by
  ext i j
  rw [toMatrixCLM_entry]
  simp [Matrix.one_apply, EuclideanSpace.single]

private lemma toMatrixCLM_comp {d : ℕ}
    (L₁ L₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    toMatrixCLM d (L₁.comp L₂) = toMatrixCLM d L₁ * toMatrixCLM d L₂ := by
  rw [toMatrixCLM_apply, toMatrixCLM_apply, toMatrixCLM_apply]
  exact LinearMap.toMatrix_comp _ _ _ L₁.toLinearMap L₂.toLinearMap

private lemma det_toMatrixCLM {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (toMatrixCLM d L).det = L.det := by
  rw [toMatrixCLM_apply, LinearMap.det_toMatrix]

private lemma toMatrixCLM_fderiv_rescaledPFODEField {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {u : ℝ} (hu : 0 < u) (w : EuclideanSpace ℝ (Fin d)) :
    toMatrixCLM d (fderiv ℝ (rescaledPFODEField pData u) w) =
      -Real.exp (2 * u) • rescaledScoreJacobian pData u w := by
  have hfn : rescaledPFODEField pData u =
      fun x ↦ (-Real.exp (2 * u)) • rescaledScore pData u x :=
    funext (rescaledPFODEField_apply pData u)
  have hfd : fderiv ℝ (rescaledPFODEField pData u) w =
      (-Real.exp (2 * u)) • fderiv ℝ (rescaledScore pData u) w := by
    rw [hfn]
    exact (((contDiff_rescaledScore pData hu).differentiable (by simp) w).hasFDerivAt.const_smul
      (-Real.exp (2 * u))).fderiv
  ext i j
  rw [hfd, toMatrixCLM_entry, smul_apply, PiLp.smul_apply,
    fderiv_rescaledScore_apply pData hu w, toEuclideanLin_apply_eq]
  simp [EuclideanSpace.single, Matrix.smul_apply]

/-! ### Section 1: Variational Equation, Liouville Formula, and Marginal Invariance -/

private lemma continuousOn_fderiv_cutoffFlow {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d)))
    {a b R K t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hF_cont : ContinuousOn (Function.uncurry (cutoffPFODEField pData R)) (Icc a b ×ˢ univ))
    (hF_smooth : ∀ t ∈ Icc a b, ContDiff ℝ (∞ : ℕ∞ω) (cutoffPFODEField pData R t))
    (hF_iter : ∀ k : ℕ, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      iteratedFDeriv ℝ k (cutoffPFODEField pData R p.1) p.2) (Icc a b ×ˢ univ))
    (hF_lip : ∀ t ∈ Icc a b, ∀ x y,
      ‖cutoffPFODEField pData R t x - cutoffPFODEField pData R t y‖ ≤ K * ‖x - y‖)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun s ↦ fderiv ℝ (fun z ↦
      ODE.nonautFlow (cutoffPFODEField pData R) a b t₀ z s) z₀) (Icc a b) := by
  let F := cutoffPFODEField pData R
  let Φ : EuclideanSpace ℝ (Fin d) → C(Icc a b, EuclideanSpace ℝ (Fin d)) := fun x ↦
    ⟨fun t : Icc a b ↦ ODE.nonautFlow F a b t₀ x t,
      (ODE.continuousOn_nonautFlow ht₀ hF_cont hF_lip x).comp_continuous continuous_subtype_val
        fun t ↦ t.2⟩
  have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = (∞ : ℕ∞ω) := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
  have hΦ_diff : DifferentiableAt ℝ Φ z₀ :=
    (ODE.contDiff_nonautFlow_path (n := (⊤ : ℕ∞)) ht₀ hF_cont
      (by simpa [htop] using hF_smooth) (fun k _ ↦ hF_iter k) hF_lip).differentiable
      (by simp) z₀
  have hmat_cont : ContinuousOn (fun s ↦ toMatrixCLM d (fderiv ℝ (fun z ↦
      ODE.nonautFlow F a b t₀ z s) z₀)) (Icc a b) := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    have heq : ∀ s (hs : s ∈ Icc a b),
        toMatrixCLM d (fderiv ℝ (fun z ↦ ODE.nonautFlow F a b t₀ z s) z₀) i j =
          ((fderiv ℝ Φ z₀ (EuclideanSpace.single j 1)) ⟨s, hs⟩) i := fun s hs ↦ by
      have hfn : (fun z ↦ ODE.nonautFlow F a b t₀ z s) =
          (ContinuousMap.evalCLM (R := ℝ) (⟨s, hs⟩ : Icc a b)) ∘ Φ := rfl
      have hfd : fderiv ℝ (fun z ↦ ODE.nonautFlow F a b t₀ z s) z₀ =
          (ContinuousMap.evalCLM (R := ℝ) (⟨s, hs⟩ : Icc a b)).comp (fderiv ℝ Φ z₀) := by
        rw [hfn]
        exact ((ContinuousMap.evalCLM (R := ℝ) (⟨s, hs⟩ : Icc a b)).hasFDerivAt.comp z₀
          hΦ_diff.hasFDerivAt).fderiv
      rw [toMatrixCLM_entry, hfd, ContinuousLinearMap.comp_apply]
      rfl
    have hab : a ≤ b := ht₀.1.trans ht₀.2
    have hc : Continuous (fun s : ℝ ↦
        ((fderiv ℝ Φ z₀ (EuclideanSpace.single j 1)) (projIcc a b hab s)) i) :=
      (EuclideanSpace.proj i).continuous.comp
        ((fderiv ℝ Φ z₀ (EuclideanSpace.single j 1)).continuous.comp
          (continuous_projIcc (h := hab)))
    refine hc.continuousOn.congr fun s hs ↦ ?_
    dsimp only
    rw [heq s hs, projIcc_of_mem hab hs]
  have hinv : (fun s ↦ fderiv ℝ (fun z ↦ ODE.nonautFlow F a b t₀ z s) z₀) =
      (toMatrixEquiv d).symm ∘ fun s ↦
        toMatrixCLM d (fderiv ℝ (fun z ↦ ODE.nonautFlow F a b t₀ z s) z₀) := by
    ext s v i
    change _ = ((toMatrixEquiv d).symm ((toMatrixEquiv d)
      (fderiv ℝ (fun z ↦ ODE.nonautFlow F a b t₀ z s) z₀))) v i
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [hinv]
  exact (toMatrixEquiv d).symm.continuous.comp_continuousOn hmat_cont

private lemma hasDerivWithinAt_toMatrixCLM_rescaledPFFlow {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (z₀ : EuclideanSpace ℝ (Fin d)) :
    t₀ ∈ Icc (min t₀ t₁ / 2) (max t₀ t₁ + 1) ∧
    t₁ ∈ Icc (min t₀ t₁ / 2) (max t₀ t₁ + 1) ∧
    ContinuousOn (fun u ↦ -Real.exp (2 * u) •
        rescaledScoreJacobian pData u (rescaledPFFlow pData t₀ u z₀))
      (Icc (min t₀ t₁ / 2) (max t₀ t₁ + 1)) ∧
    (∀ u ∈ Icc (min t₀ t₁ / 2) (max t₀ t₁ + 1),
      HasDerivWithinAt (fun s ↦ toMatrixCLM d (fderiv ℝ (rescaledPFFlow pData t₀ s) z₀))
        ((-Real.exp (2 * u) • rescaledScoreJacobian pData u (rescaledPFFlow pData t₀ u z₀)) *
          toMatrixCLM d (fderiv ℝ (rescaledPFFlow pData t₀ u) z₀))
        (Icc (min t₀ t₁ / 2) (max t₀ t₁ + 1)) u) := by
  let a := min t₀ t₁ / 2
  let b := max t₀ t₁ + 1
  have hm : 0 < min t₀ t₁ := lt_min ht₀ ht₁
  have ha : 0 < a := by dsimp only [a]; positivity
  have hab : a ≤ b := by dsimp only [a, b]; linarith [min_le_max (a := t₀) (b := t₁)]
  have h0 : t₀ ∈ Icc a b := by
    dsimp only [a, b]; exact ⟨by linarith [min_le_left t₀ t₁], by linarith [le_max_left t₀ t₁]⟩
  have h1 : t₁ ∈ Icc a b := by
    dsimp only [a, b]; exact ⟨by linarith [min_le_right t₀ t₁], by linarith [le_max_right t₀ t₁]⟩
  obtain ⟨R, K, _, hK, hF_cont, hF_smooth, hF_iter, hF_deriv_le, hF_lip, hflow⟩ :=
    rescaledPFFlow_eq_cutoffFlow pData ha hab (by positivity : 0 ≤ ‖z₀‖ + 1)
  let F := cutoffPFODEField pData R
  let φ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun u z ↦ ODE.nonautFlow F a b t₀ z u
  let L : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun u ↦ fderiv ℝ (rescaledPFFlow pData t₀ u) z₀
  let B : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun u ↦ fderiv ℝ (F u) (φ u z₀)
  have hφ_eq : ∀ u ∈ Icc a b, rescaledPFFlow pData t₀ u =ᶠ[𝓝 z₀] φ u := fun u hu ↦ by
    filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
    have hdz : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
    exact (hflow t₀ h0 u hu z (by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_sub_norm_le z z₀])).2
  have hfd_eq : ∀ u ∈ Icc a b, L u = fderiv ℝ (φ u) z₀ :=
    fun u hu ↦ (hφ_eq u hu).fderiv_eq
  have hA_eq : ∀ u ∈ Icc a b,
      -Real.exp (2 * u) • rescaledScoreJacobian pData u (rescaledPFFlow pData t₀ u z₀) =
        toMatrixCLM d (B u) := fun u hu ↦ by
    have hz₀_mem : z₀ ∈ Metric.closedBall 0 (‖z₀‖ + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    obtain ⟨hlt, heq⟩ := hflow t₀ h0 u hu z₀ hz₀_mem
    have hF_ev : F u =ᶠ[𝓝 (φ u z₀)] rescaledPFODEField pData u := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (show φ u z₀ ∈ Metric.ball 0 R by simpa [Metric.mem_ball, dist_zero_right] using hlt)]
        with w hw
      have hwn : ‖w‖ ≤ R := (by simpa [Metric.mem_ball, dist_zero_right] using hw : ‖w‖ < R).le
      exact cutoffPFODEField_eq_of_norm_le pData u hwn
    dsimp only [B]
    rw [hF_ev.fderiv_eq, toMatrixCLM_fderiv_rescaledPFODEField pData (ha.trans_le hu.1)]
    change -Real.exp (2 * u) • rescaledScoreJacobian pData u (rescaledPFFlow pData t₀ u z₀) =
      -Real.exp (2 * u) • rescaledScoreJacobian pData u (ODE.nonautFlow F a b t₀ z₀ u)
    rw [heq]
  have hB_cont : ContinuousOn B (Icc a b) := by
    have hcur : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (F p.1) p.2) (Icc a b ×ˢ univ) := by
      have hfn : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (F p.1) p.2) =
          (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin d))
            (EuclideanSpace ℝ (Fin d))) ∘
            fun p ↦ iteratedFDeriv ℝ 1 (F p.1) p.2 := by
        ext ⟨s, w⟩ v i
        simp [continuousMultilinearCurryFin1_apply]
      rw [hfn]
      exact (continuousMultilinearCurryFin1 ℝ _ _).continuous.comp_continuousOn (hF_iter 1)
    exact hcur.comp (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow h0 hF_cont hF_lip z₀))
      fun s hs ↦ ⟨hs, mem_univ _⟩
  have hA_cont : ContinuousOn (fun u ↦ -Real.exp (2 * u) •
      rescaledScoreJacobian pData u (rescaledPFFlow pData t₀ u z₀)) (Icc a b) :=
    ((toMatrixCLM d).continuous.comp_continuousOn hB_cont).congr fun s hs ↦ hA_eq s hs
  have hLφ_cont : ContinuousOn (fun s ↦ fderiv ℝ (φ s) z₀) (Icc a b) :=
    continuousOn_fderiv_cutoffFlow pData h0 hF_cont hF_smooth hF_iter hF_lip z₀
  have hL_cont : ContinuousOn L (Icc a b) := hLφ_cont.congr fun s hs ↦ hfd_eq s hs
  have hprod_cont : ContinuousOn (fun s ↦ (B s).comp (L s)) (Icc a b) :=
    hB_cont.clm_comp hL_cont
  have hL_int : ∀ u ∈ Icc a b,
      L u = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        ∫ s in t₀..u, (B s).comp (L s) := fun u hu ↦ by
    have hφ_int : ∀ z, φ u z = z + ∫ s in t₀..u, F s (φ s z) :=
      fun z ↦ ODE.nonautFlow_eq_integral h0 hF_cont hF_lip z hu
    have hdiff_int : HasFDerivAt (fun z ↦ ∫ s in t₀..u, F s (φ s z))
        (∫ s in t₀..u, (fderiv ℝ (F s) (φ s z₀)).comp (fderiv ℝ (φ s) z₀)) z₀ := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
        (F := fun z s ↦ F s (φ s z))
        (F' := fun z s ↦ (fderiv ℝ (F s) (φ s z)).comp (fderiv ℝ (φ s) z))
        (s := univ) (bound := fun _ ↦ K * Real.exp (K * (b - a)))
        Filter.univ_mem ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
      · exact Filter.Eventually.of_forall fun z ↦
          ((hF_cont.comp (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow h0 hF_cont hF_lip z))
            fun s hs ↦ ⟨hs, mem_univ _⟩).mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc h0 hu)))
            |>.aestronglyMeasurable measurableSet_uIoc
      · exact ((hF_cont.comp (continuousOn_id.prodMk
          (ODE.continuousOn_nonautFlow h0 hF_cont hF_lip z₀))
            fun s hs ↦ ⟨hs, mem_univ _⟩).mono (uIcc_subset_Icc h0 hu)).intervalIntegrable
      · exact ((hB_cont.clm_comp hLφ_cont).mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc h0 hu)))
          |>.aestronglyMeasurable measurableSet_uIoc
      · refine (ae_restrict_iff' measurableSet_uIoc).mpr
          (Filter.Eventually.of_forall fun s hs z _ ↦ ?_)
        have hs_ab : s ∈ Icc a b := uIcc_subset_Icc h0 hu (uIoc_subset_uIcc hs)
        have h1_le := hF_deriv_le s hs_ab (φ s z)
        have h2_le := ODE.norm_fderiv_nonautFlow_le h0 hs_ab hF_cont hF_lip z
        have habs : |s - t₀| ≤ b - a :=
          abs_le.mpr ⟨by linarith [hs_ab.1, h0.2], by linarith [hs_ab.2, h0.1]⟩
        calc ‖(fderiv ℝ (F s) (φ s z)).comp (fderiv ℝ (φ s) z)‖
            ≤ ‖fderiv ℝ (F s) (φ s z)‖ * ‖fderiv ℝ (φ s) z‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ K * Real.exp (K * |s - t₀|) :=
              mul_le_mul h1_le h2_le (norm_nonneg _) hK
          _ ≤ K * Real.exp (K * (b - a)) :=
              mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hK)) hK
      · refine (ae_restrict_iff' measurableSet_uIoc).mpr
          (Filter.Eventually.of_forall fun s hs z _ ↦ ?_)
        have hs_ab : s ∈ Icc a b := uIcc_subset_Icc h0 hu (uIoc_subset_uIcc hs)
        have hFs := (hF_smooth s hs_ab).differentiable (by simp) (φ s z)
        have hφs := (ODE.contDiff_infty_nonautFlow h0 hs_ab hF_smooth hF_iter
          hF_deriv_le).differentiable (by simp) z
        exact hFs.hasFDerivAt.comp z hφs.hasFDerivAt
    have hfd_u : fderiv ℝ (φ u) z₀ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        ∫ s in t₀..u, (fderiv ℝ (F s) (φ s z₀)).comp (fderiv ℝ (φ s) z₀) := by
      have hfn : φ u = fun z ↦ z + ∫ s in t₀..u, F s (φ s z) := funext hφ_int
      rw [hfn]
      exact ((hasFDerivAt_id z₀).add hdiff_int).fderiv
    rw [hfd_eq u hu, hfd_u]
    refine congrArg (ContinuousLinearMap.id ℝ _ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
    rw [← hfd_eq s (uIcc_subset_Icc h0 hu hs)]
  refine ⟨h0, h1, hA_cont, fun u hu ↦ ?_⟩
  have hab : a ≤ b := h0.1.trans h0.2
  have hg_cont : Continuous fun s ↦ (B (projIcc a b hab s)).comp (L (projIcc a b hab s)) :=
    hprod_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
      fun s ↦ (projIcc a b hab s).2
  have hL_deriv : HasDerivWithinAt L ((B u).comp (L u)) (Icc a b) u := by
    have hprim := ((hg_cont.integral_hasStrictDerivAt t₀ u).hasDerivAt.const_add
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))).hasDerivWithinAt (s := Icc a b)
    simp only [projIcc_of_mem hab hu] at hprim
    refine hprim.congr (fun v hv ↦ ?_) ?_
    · rw [hL_int v hv]
      exact congrArg (ContinuousLinearMap.id ℝ _ + ·) (intervalIntegral.integral_congr fun s hs ↦ by
        simp only [projIcc_of_mem hab (uIcc_subset_Icc h0 hv hs)])
    · rw [hL_int u hu]
      exact congrArg (ContinuousLinearMap.id ℝ _ + ·) (intervalIntegral.integral_congr fun s hs ↦ by
        simp only [projIcc_of_mem hab (uIcc_subset_Icc h0 hu hs)])
  have hX_deriv : HasDerivWithinAt (fun s ↦ toMatrixCLM d (L s))
      (toMatrixCLM d ((B u).comp (L u))) (Icc a b) u := by
    simpa [Function.comp_def] using (((toMatrixCLM d).hasFDerivAt (x := L u)).comp_hasFDerivWithinAt
      u hL_deriv.hasFDerivWithinAt).hasDerivWithinAt
  have hder : toMatrixCLM d ((B u).comp (L u)) =
      (-Real.exp (2 * u) • rescaledScoreJacobian pData u (rescaledPFFlow pData t₀ u z₀)) *
        toMatrixCLM d (L u) := by
    rw [toMatrixCLM_comp, ← hA_eq u hu]
  rw [← hder]
  exact hX_deriv

private lemma hasDerivAt_rescaledDensity_comp_rescaledPFFlow {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t₀ u : ℝ} (ht₀ : 0 < t₀) (hu : 0 < u) (z₀ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ rescaledDensity pData s (rescaledPFFlow pData t₀ s z₀))
      (Real.exp (2 * u) *
        (rescaledScoreJacobian pData u (rescaledPFFlow pData t₀ u z₀)).trace *
        rescaledDensity pData u (rescaledPFFlow pData t₀ u z₀)) u := by
  let Q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ rescaledDensity pData p.1 p.2
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ rescaledPFFlow pData t₀ s z₀
  have hopen : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin d) | 0 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have hQ_diff : DifferentiableAt ℝ Q (u, γ u) :=
    ((contDiffOn_rescaledDensity pData).contDiffAt (hopen.mem_nhds hu)).differentiableAt (by simp)
  have hpair : HasDerivAt (fun s ↦ (s, γ s)) (1, rescaledPFODEField pData u (γ u)) u := by
    simpa using ((hasDerivAt_id u).hasFDerivAt.prodMk
      (hasDerivAt_rescaledPFFlow pData ht₀ hu z₀).hasFDerivAt).hasDerivAt
  have hcomp : HasDerivAt (fun s ↦ Q (s, γ s))
      (fderiv ℝ Q (u, γ u) (1, rescaledPFODEField pData u (γ u))) u := by
    simpa [Function.comp_def] using (hQ_diff.hasFDerivAt.comp u hpair.hasFDerivAt).hasDerivAt
  refine hcomp.congr_deriv ?_
  have hsplit : (1, rescaledPFODEField pData u (γ u)) =
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) +
        ((0 : ℝ), rescaledPFODEField pData u (γ u)) := by
    ext <;> simp
  rw [hsplit, map_add]
  have hdt : fderiv ℝ Q (u, γ u) (1, 0) = deriv (fun τ ↦ rescaledDensity pData τ (γ u)) u := by
    have hp : HasDerivAt (fun τ ↦ (τ, γ u)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) u := by
      simpa using ((hasDerivAt_id u).hasFDerivAt.prodMk
        (hasDerivAt_const u (γ u)).hasFDerivAt).hasDerivAt
    have h1 : HasDerivAt (fun τ ↦ Q (τ, γ u)) (fderiv ℝ Q (u, γ u) (1, 0)) u := by
      simpa [Function.comp_def] using (hQ_diff.hasFDerivAt.comp u hp.hasFDerivAt).hasDerivAt
    exact h1.deriv.symm
  have hdz : fderiv ℝ Q (u, γ u) (0, rescaledPFODEField pData u (γ u)) =
      fderiv ℝ (rescaledDensity pData u) (γ u) (rescaledPFODEField pData u (γ u)) := by
    have h1 : HasFDerivAt (fun w ↦ Q (u, w))
        ((fderiv ℝ Q (u, γ u)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))
        (γ u) :=
      hQ_diff.hasFDerivAt.comp (γ u) (hasFDerivAt_prodMk_right u (γ u))
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
        L (rescaledPFODEField pData u (γ u))) h1.fderiv.symm
  rw [hdt, hdz, deriv_rescaledDensity_eq_exp_mul_scalarLaplacian pData hu (γ u)]
  have hq_pos : 0 < rescaledDensity pData u (γ u) := rescaledDensity_pos pData hu (γ u)
  have hlap : scalarLaplacian (rescaledDensity pData u) (γ u) =
      ((rescaledScoreJacobian pData u (γ u)).trace + ‖rescaledScore pData u (γ u)‖ ^ 2) *
        rescaledDensity pData u (γ u) := by
    have hdiv := scalarLaplacian_rescaledDensity_div_eq_div_add_norm_sq pData hu (γ u)
    simpa only [Matrix.trace, Matrix.diag] using (div_eq_iff hq_pos.ne').mp hdiv
  have hvec : rescaledPFODEField pData u (γ u) =
      ∑ i : Fin d, (-Real.exp (2 * u) * rescaledScore pData u (γ u) i) •
        EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [rescaledPFODEField_apply, Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  have hnorm_sq : ‖rescaledScore pData u (γ u)‖ ^ 2 =
      ∑ i : Fin d, (rescaledScore pData u (γ u) i) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hgrad : fderiv ℝ (rescaledDensity pData u) (γ u) (rescaledPFODEField pData u (γ u)) =
      -Real.exp (2 * u) * ‖rescaledScore pData u (γ u)‖ ^ 2 * rescaledDensity pData u (γ u) := by
    rw [hvec, map_sum]
    simp_rw [map_smul, smul_eq_mul, ← coordDeriv_def,
      coordDeriv_rescaledDensity pData hu _ (γ u)]
    rw [hnorm_sq, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hlap, hgrad]
  ring

private lemma rescaledDensity_mul_abs_det_fderiv_rescaledPFFlow {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (z₀ : EuclideanSpace ℝ (Fin d)) :
    rescaledDensity pData t₁ (rescaledPFFlow pData t₀ t₁ z₀) *
        |(fderiv ℝ (rescaledPFFlow pData t₀ t₁) z₀).det| =
      rescaledDensity pData t₀ z₀ := by
  let a := min t₀ t₁ / 2
  let b := max t₀ t₁ + 1
  have hm : 0 < min t₀ t₁ := lt_min ht₀ ht₁
  have ha : 0 < a := by dsimp only [a]; positivity
  have hab_lt : a < b := by dsimp only [a, b]; linarith [min_le_max (a := t₀) (b := t₁)]
  let X : ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun u ↦ toMatrixCLM d (fderiv ℝ (rescaledPFFlow pData t₀ u) z₀)
  let A : ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun u ↦ -Real.exp (2 * u) •
      rescaledScoreJacobian pData u (rescaledPFFlow pData t₀ u z₀)
  obtain ⟨h0, h1, hA_cont, hX_deriv⟩ :=
    hasDerivWithinAt_toMatrixCLM_rescaledPFFlow pData ht₀ ht₁ z₀
  have h0' : t₀ ∈ Icc a b := h0
  have h1' : t₁ ∈ Icc a b := h1
  have hA_cont' : ContinuousOn A (Icc a b) := hA_cont
  have hX_deriv' : ∀ u ∈ Icc a b, HasDerivWithinAt X (A u * X u) (Icc a b) u := hX_deriv
  have hX0 : X t₀ = 1 := by
    have hfn : rescaledPFFlow pData t₀ t₀ = id := funext (rescaledPFFlow_self pData t₀)
    simp only [X, hfn, fderiv_id, toMatrixCLM_id]
  have hdet_pos : 0 < (X t₁).det := by
    have hliouv := Matrix.det_eq_exp_integral_trace_mul ordConnected_Icc hA_cont' hX_deriv' h0' h1'
    rw [hX0, Matrix.det_one, mul_one] at hliouv
    rw [hliouv]
    exact Real.exp_pos _
  let P : ℝ → ℝ := fun u ↦ rescaledDensity pData u (rescaledPFFlow pData t₀ u z₀) * (X u).det
  have hP_deriv : ∀ u ∈ Icc a b, HasDerivWithinAt P 0 (Icc a b) u := fun u hu ↦ by
    have hu_pos : 0 < u := ha.trans_le hu.1
    have hq_d :=
      (hasDerivAt_rescaledDensity_comp_rescaledPFFlow pData ht₀ hu_pos z₀).hasDerivWithinAt
        (s := Icc a b)
    have hdet_d := Matrix.hasDerivWithinAt_det_of_mul_left (A := A) (X := X) (hX_deriv' u hu)
    refine (hq_d.mul hdet_d).congr_deriv ?_
    simp only [A, Matrix.trace_smul, smul_eq_mul]
    ring
  have hP_const : P t₁ = P t₀ :=
    (convex_Icc a b).is_const_of_fderivWithin_eq_zero
      (fun u hu ↦ (hP_deriv u hu).differentiableWithinAt)
      (fun u hu ↦ by
        have hfd : HasFDerivWithinAt P (0 : ℝ →L[ℝ] ℝ) (Icc a b) u := by
          simpa only [ContinuousLinearMap.toSpanSingleton_zero] using
            (hP_deriv u hu).hasFDerivWithinAt
        exact hfd.fderivWithin (uniqueDiffOn_Icc hab_lt u hu)) h1' h0'
  have hP0 : P t₀ = rescaledDensity pData t₀ z₀ := by
    simp only [P, rescaledPFFlow_self, hX0, Matrix.det_one, mul_one]
  rw [← det_toMatrixCLM, abs_of_pos hdet_pos]
  exact hP_const.trans hP0

/-- Marginal invariance under the rescaled Probability Flow ODE: pushing
`rescaledMarginal pData t₀` forward by `rescaledPFFlow pData t₀ t₁` yields
`rescaledMarginal pData t₁` for all `t₀, t₁ > 0`. -/
theorem rescaledMarginal_map_rescaledPFFlow_eq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    (rescaledMarginal pData t₀).map (rescaledPFFlow pData t₀ t₁) = rescaledMarginal pData t₁ := by
  let f := rescaledPFFlow pData t₀ t₁
  have hf_meas : Measurable f := measurable_rescaledPFFlow pData ht₀ ht₁
  have hf_bij : Function.Bijective f := rescaledPFFlow_bijective pData ht₀ ht₁
  have hf_diff : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin d))),
      HasFDerivWithinAt f (fderiv ℝ f z) univ z :=
    fun z _ ↦ (differentiable_rescaledPFFlow pData ht₀ ht₁ z).hasFDerivAt.hasFDerivWithinAt
  ext s hs
  rw [Measure.map_apply hf_meas hs, rescaledMarginal_eq_withDensity pData ht₀,
    rescaledMarginal_eq_withDensity pData ht₁, withDensity_apply _ (hf_meas hs),
    withDensity_apply _ hs, ← lintegral_indicator (hf_meas hs), ← lintegral_indicator hs]
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    s.indicator fun w ↦ ENNReal.ofReal (rescaledDensity pData t₁ w)
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ
    hf_diff hf_bij.1.injOn g
  rw [Set.image_univ, hf_bij.2.range_eq, Measure.restrict_univ] at hcov
  rw [hcov]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : f z ∈ s
  · have hz' : z ∈ f ⁻¹' s := hz
    simp only [g, indicator_of_mem hz', indicator_of_mem hz]
    rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm,
      rescaledDensity_mul_abs_det_fderiv_rescaledPFFlow pData ht₀ ht₁ z]
  · have hz' : z ∉ f ⁻¹' s := hz
    simp only [g, indicator_of_notMem hz', indicator_of_notMem hz, mul_zero]

/-- Marginal invariance under the forward Ornstein–Uhlenbeck Probability Flow ODE: pushing
`ouMarginal pData t₀` forward by `pfFlow pData t₀ t₁` yields `ouMarginal pData t₁` for all
`t₀, t₁ > 0`. -/
theorem ouMarginal_map_pfFlow_eq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    (ouMarginal pData t₀).map (pfFlow pData t₀ t₁) = ouMarginal pData t₁ := by
  have hm0 : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-t₀) • z) :=
    ((continuous_const (y := Real.exp (-t₀))).smul continuous_id).measurable
  have hm1 : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-t₁) • w) :=
    ((continuous_const (y := Real.exp (-t₁))).smul continuous_id).measurable
  have hcomp : pfFlow pData t₀ t₁ ∘ (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-t₀) • z) =
      (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-t₁) • w) ∘ rescaledPFFlow pData t₀ t₁ := by
    ext z i
    simp only [Function.comp_apply, pfFlow_eq_exp_neg_smul_rescaledPFFlow pData ht₀ ht₁,
      smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  rw [ouMarginal_eq_map_rescaledMarginal pData ht₀.le,
    Measure.map_map (measurable_pfFlow pData ht₀ ht₁) hm0, hcomp,
    ← Measure.map_map hm1 (measurable_rescaledPFFlow pData ht₀ ht₁),
    rescaledMarginal_map_rescaledPFFlow_eq pData ht₀ ht₁,
    ← ouMarginal_eq_map_rescaledMarginal pData ht₁.le]

/-- Pushforward invariance of `ouMarginal` under the exact two-step reverse Probability Flow ODE
midpoint `trueMidpoint pData t k` on a valid discretization grid. -/
theorem ouMarginal_map_trueMidpoint_eq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    (ouMarginal pData (t k)).map (trueMidpoint pData t k) = ouMarginal pData (t (k - 2)) := by
  rw [show trueMidpoint pData t k = pfFlow pData (t k) (t (k - 2)) from
    funext (trueMidpoint_def pData t k)]
  exact ouMarginal_map_pfFlow_eq pData (grid_t_pos hg k hkK) (grid_t_pos hg (k - 2) (by omega))

/-- Grid-level Probability Flow ODE measurability and marginal-invariance package matching the
`h_flow` hypothesis of `KLDecomposition.toReal_klDiv_ouMarginal_algMarginal_le_sum_midpoint_sq`. -/
theorem rescaledPFFlow_marginal_invariance_grid {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T) :
    ∀ k, 2 ≤ k → k ≤ K + 1 →
      Measurable (trueMidpoint pData t k) ∧
        (ouMarginal pData (t k)).map (trueMidpoint pData t k) = ouMarginal pData (t (k - 2)) :=
  fun _ hk2 hkK ↦ ⟨measurable_trueMidpoint pData hg hk2 hkK,
    ouMarginal_map_trueMidpoint_eq pData hg hk2 hkK⟩

/-! ### Section 2: Lemma A.4 — Rescaled Discretization Error Bound -/

private lemma hasDerivAt_rescaledScore_comp_rescaledPFFlow {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t₀ u : ℝ} (ht₀ : 0 < t₀) (hu : 0 < u) (z₀ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ rescaledScore pData s (rescaledPFFlow pData t₀ s z₀))
      (rescaledScoreMaterialDeriv pData u (rescaledPFFlow pData t₀ u z₀)) u := by
  let S : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ rescaledScore pData p.1 p.2
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ rescaledPFFlow pData t₀ s z₀
  have hopen : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin d) | 0 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have hS_diff : DifferentiableAt ℝ S (u, γ u) :=
    ((contDiffOn_rescaledScore pData).contDiffAt (hopen.mem_nhds hu)).differentiableAt (by simp)
  have hpair : HasDerivAt (fun s ↦ (s, γ s)) (1, rescaledPFODEField pData u (γ u)) u := by
    simpa using ((hasDerivAt_id u).hasFDerivAt.prodMk
      (hasDerivAt_rescaledPFFlow pData ht₀ hu z₀).hasFDerivAt).hasDerivAt
  have hcomp : HasDerivAt (fun s ↦ S (s, γ s))
      (fderiv ℝ S (u, γ u) (1, rescaledPFODEField pData u (γ u))) u := by
    simpa [Function.comp_def] using (hS_diff.hasFDerivAt.comp u hpair.hasFDerivAt).hasDerivAt
  refine hcomp.congr_deriv ?_
  have hsplit : (1, rescaledPFODEField pData u (γ u)) =
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) +
        ((0 : ℝ), rescaledPFODEField pData u (γ u)) := by
    ext <;> simp
  rw [hsplit, map_add, rescaledScoreMaterialDeriv_def]
  have hdt : fderiv ℝ S (u, γ u) (1, 0) = deriv (fun τ ↦ rescaledScore pData τ (γ u)) u := by
    have hp : HasDerivAt (fun τ ↦ (τ, γ u)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) u := by
      simpa using ((hasDerivAt_id u).hasFDerivAt.prodMk
        (hasDerivAt_const u (γ u)).hasFDerivAt).hasDerivAt
    have h1 : HasDerivAt (fun τ ↦ S (τ, γ u)) (fderiv ℝ S (u, γ u) (1, 0)) u := by
      simpa [Function.comp_def] using (hS_diff.hasFDerivAt.comp u hp.hasFDerivAt).hasDerivAt
    exact h1.deriv.symm
  have hdz : fderiv ℝ S (u, γ u) (0, rescaledPFODEField pData u (γ u)) =
      fderiv ℝ (rescaledScore pData u) (γ u) (rescaledPFODEField pData u (γ u)) := by
    have h1 : HasFDerivAt (fun w ↦ S (u, w))
        ((fderiv ℝ S (u, γ u)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))
        (γ u) :=
      hS_diff.hasFDerivAt.comp (γ u) (hasFDerivAt_prodMk_right u (γ u))
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
        L (rescaledPFODEField pData u (γ u))) h1.fderiv.symm
  rw [hdt, hdz]

private lemma continuousOn_rescaledScoreMaterialDeriv {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData] :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      rescaledScoreMaterialDeriv pData p.1 p.2) {p | 0 < p.1} := by
  let S : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ rescaledScore pData p.1 p.2
  have hopen : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin d) | 0 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have hfd_cont : ContinuousOn (fun p ↦ fderiv ℝ S p) {p | 0 < p.1} :=
    (contDiffOn_rescaledScore pData).continuousOn_fderiv_of_isOpen hopen (by simp)
  have hvf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ((1 : ℝ), rescaledPFODEField pData p.1 p.2)) {p | 0 < p.1} := by
    refine continuousOn_const.prodMk ?_
    rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ rescaledPFODEField pData p.1 p.2) =
        fun p ↦ -Real.exp (2 * p.1) • rescaledScore pData p.1 p.2 from
      funext fun p ↦ rescaledPFODEField_apply pData p.1 p.2]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).neg.continuousOn.smul
      (contDiffOn_rescaledScore pData).continuousOn
  have heval : ContinuousOn (fun p ↦ fderiv ℝ S p (1, rescaledPFODEField pData p.1 p.2))
      {p | 0 < p.1} := hfd_cont.clm_apply hvf_cont
  refine heval.congr fun p hp ↦ ?_
  rcases p with ⟨u, w⟩
  have hu : 0 < u := hp
  dsimp only
  have hS_diff : DifferentiableAt ℝ S (u, w) :=
    ((contDiffOn_rescaledScore pData).contDiffAt (hopen.mem_nhds hu)).differentiableAt (by simp)
  have hsplit : (1, rescaledPFODEField pData u w) =
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) +
        ((0 : ℝ), rescaledPFODEField pData u w) := by
    ext <;> simp
  rw [rescaledScoreMaterialDeriv_def, hsplit, map_add]
  have hdt : fderiv ℝ S (u, w) (1, 0) = deriv (fun τ ↦ rescaledScore pData τ w) u := by
    have hp' : HasDerivAt (fun τ ↦ (τ, w)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) u := by
      simpa using ((hasDerivAt_id u).hasFDerivAt.prodMk
        (hasDerivAt_const u w).hasFDerivAt).hasDerivAt
    have h1 : HasDerivAt (fun τ ↦ S (τ, w)) (fderiv ℝ S (u, w) (1, 0)) u := by
      simpa [Function.comp_def] using (hS_diff.hasFDerivAt.comp u hp'.hasFDerivAt).hasDerivAt
    exact h1.deriv.symm
  have hdz : fderiv ℝ S (u, w) (0, rescaledPFODEField pData u w) =
      fderiv ℝ (rescaledScore pData u) w (rescaledPFODEField pData u w) := by
    have h1 : HasFDerivAt (fun x ↦ S (u, x))
        ((fderiv ℝ S (u, w)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) w :=
      hS_diff.hasFDerivAt.comp w (hasFDerivAt_prodMk_right u w)
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
        L (rescaledPFODEField pData u w)) h1.fderiv.symm
  rw [hdt, hdz]

private lemma continuousOn_rescaledPFFlow_joint {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {a b t₀ : ℝ} (ha : 0 < a) (ht₀ : t₀ ∈ Icc a b) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      rescaledPFFlow pData t₀ p.1 p.2) (Icc a b ×ˢ univ) := by
  intro ⟨u₀, z₀⟩ ⟨hu₀, _⟩
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  obtain ⟨R, K, _, _, hF_cont, hF_smooth, hF_iter, _, hF_lip, hflow⟩ :=
    rescaledPFFlow_eq_cutoffFlow pData ha hab (by positivity : 0 ≤ ‖z₀‖ + 1)
  let F := cutoffPFODEField pData R
  let Φ : EuclideanSpace ℝ (Fin d) → C(Icc a b, EuclideanSpace ℝ (Fin d)) := fun x ↦
    ⟨fun t : Icc a b ↦ ODE.nonautFlow F a b t₀ x t,
      (ODE.continuousOn_nonautFlow ht₀ hF_cont hF_lip x).comp_continuous continuous_subtype_val
        fun t ↦ t.2⟩
  have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = (∞ : ℕ∞ω) := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
  have hΦ_cont : Continuous Φ :=
    (ODE.contDiff_nonautFlow_path (n := (⊤ : ℕ∞)) ht₀ hF_cont
      (by simpa [htop] using hF_smooth) (fun k _ ↦ hF_iter k) hF_lip).continuous
  have hjoint : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Φ p.2 (projIcc a b hab p.1)) :=
    continuous_eval.comp ((hΦ_cont.comp continuous_snd).prodMk
      ((continuous_projIcc (h := hab)).comp continuous_fst))
  refine hjoint.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · have hmem : Icc a b ×ˢ Metric.ball z₀ 1 ∈ 𝓝[Icc a b ×ˢ univ] (u₀, z₀) := by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact prod_mem_prod self_mem_nhdsWithin (Metric.ball_mem_nhds z₀ zero_lt_one)
    filter_upwards [hmem] with ⟨u, z⟩ ⟨hu, hz⟩
    have hdz : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
    have hzb : z ∈ Metric.closedBall 0 (‖z₀‖ + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_sub_norm_le z z₀]
    simpa only [Φ, ContinuousMap.coe_mk, projIcc_of_mem hab hu] using
      (hflow t₀ ht₀ u hu z hzb).2
  · have hzb : z₀ ∈ Metric.closedBall 0 (‖z₀‖ + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    simpa only [Φ, ContinuousMap.coe_mk, projIcc_of_mem hab hu₀] using
      (hflow t₀ ht₀ u₀ hu₀ z₀ hzb).2

/-- Exact double-integral representation of the rescaled two-step midpoint discretization error:
`z̃_{k-0.5} - z_{k-0.5} = ∫_{t_{k-2}}^{t_k} e^{2τ} ∫_τ^{t_k} s'_r(u, Ψ_{t_k → u}(z)) du dτ`. -/
theorem rescaledTrueMidpoint_sub_rescaledDiscretizedMidpoint_eq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) (z : EuclideanSpace ℝ (Fin d)) :
    rescaledDiscretizedMidpoint pData t k z - rescaledTrueMidpoint pData t k z =
      ∫ τ in t (k - 2)..t k, Real.exp (2 * τ) •
        ∫ u in τ..t k, rescaledScoreMaterialDeriv pData u (rescaledPFFlow pData (t k) u z) := by
  have ht_a : 0 < t (k - 2) := grid_t_pos hg (k - 2) (by omega)
  have ht_b : 0 < t k := grid_t_pos hg k hkK
  have hlt : t (k - 2) < t k := grid_t_sub_two_lt hg hk2 hkK
  have hexp_int : ∫ τ in t (k - 2)..t k, Real.exp (2 * τ) =
      2⁻¹ * Real.exp (2 * t (k - 2)) *
        (Real.exp (2 * (stepSize t k + stepSize t (k - 1))) - 1) := by
    have hderiv : ∀ τ ∈ uIcc (t (k - 2)) (t k),
        HasDerivAt (fun s ↦ 2⁻¹ * Real.exp (2 * s)) (Real.exp (2 * τ)) τ := fun τ _ ↦ by
      have hd := ((hasDerivAt_id τ).const_mul (2 : ℝ)).exp.const_mul (2⁻¹ : ℝ)
      refine hd.congr_deriv ?_
      dsimp only [id]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have hstep : stepSize t k + stepSize t (k - 1) = t k - t (k - 2) := by
      rw [← twoStepSize_apply, twoStepSize_eq_sub]
    rw [hstep, mul_sub, mul_one, mul_assoc, ← Real.exp_add]
    have hexp_eq : 2 * t (k - 2) + 2 * (t k - t (k - 2)) = 2 * t k := by ring
    rw [hexp_eq]
  have hdisc : rescaledDiscretizedMidpoint pData t k z =
      z + ∫ τ in t (k - 2)..t k, Real.exp (2 * τ) • rescaledScore pData (t k) z := by
    rw [rescaledDiscretizedMidpoint_def, intervalIntegral.integral_smul_const, hexp_int]
  have htrue : rescaledTrueMidpoint pData t k z =
      z + ∫ τ in t (k - 2)..t k,
        Real.exp (2 * τ) • rescaledScore pData τ (rescaledPFFlow pData (t k) τ z) := by
    rw [rescaledTrueMidpoint_def, rescaledPFFlow_eq_integral pData ht_b ht_a z,
      intervalIntegral.integral_symm (t (k - 2)) (t k), ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [rescaledPFODEField_apply, neg_smul, neg_neg]
  have hint1 : IntervalIntegrable (fun τ ↦ Real.exp (2 * τ) • rescaledScore pData (t k) z)
      volume (t (k - 2)) (t k) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      continuous_const).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun τ ↦ Real.exp (2 * τ) • rescaledScore pData τ (rescaledPFFlow pData (t k) τ z))
      volume (t (k - 2)) (t k) := by
    have hflow_c : ContinuousOn (fun τ ↦ rescaledPFFlow pData (t k) τ z)
        (Icc (t (k - 2)) (t k)) :=
      (continuousOn_rescaledPFFlow_time pData ht_b z).mono fun τ hτ ↦ ht_a.trans_le hτ.1
    have hc : ContinuousOn
        (fun τ ↦ Real.exp (2 * τ) • rescaledScore pData τ (rescaledPFFlow pData (t k) τ z))
        (Icc (t (k - 2)) (t k)) := by
      refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul ?_
      exact (contDiffOn_rescaledScore pData).continuousOn.comp
        (continuousOn_id.prodMk hflow_c) fun τ hτ ↦ ht_a.trans_le hτ.1
    rw [← uIcc_of_le hlt.le] at hc
    exact hc.intervalIntegrable
  rw [hdisc, htrue, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hint1 hint2]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hlt.le] at hτ
  rw [← smul_sub]
  congr 1
  have hflow_c : ContinuousOn (fun u ↦ rescaledPFFlow pData (t k) u z) (Icc τ (t k)) :=
    (continuousOn_rescaledPFFlow_time pData ht_b z).mono fun u hu ↦
      (ht_a.trans_le hτ.1).trans_le hu.1
  have hmat_cont : ContinuousOn
      (fun u ↦ rescaledScoreMaterialDeriv pData u (rescaledPFFlow pData (t k) u z))
      (Icc τ (t k)) :=
    (continuousOn_rescaledScoreMaterialDeriv pData).comp
      (continuousOn_id.prodMk hflow_c) fun u hu ↦ (ht_a.trans_le hτ.1).trans_le hu.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ by
      rw [uIcc_of_le hτ.2] at hu
      exact hasDerivAt_rescaledScore_comp_rescaledPFFlow pData ht_b
        ((ht_a.trans_le hτ.1).trans_le hu.1) z)
    (by rw [← uIcc_of_le hτ.2] at hmat_cont; exact hmat_cont.intervalIntegrable)
  rw [rescaledPFFlow_self] at hftc
  exact hftc.symm

private lemma sq_intervalIntegral_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, (f x) ^ 2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let I := ∫ x in a..b, f x
  have hf_int : IntervalIntegrable f volume a b := by
    rw [← uIcc_of_le hab] at hf; exact hf.intervalIntegrable
  have hf2_int : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume a b := by
    have h2 : ContinuousOn (fun x ↦ (f x) ^ 2) (Icc a b) := hf.pow 2
    rw [← uIcc_of_le hab] at h2; exact h2.intervalIntegrable
  have hnn : 0 ≤ ∫ x in a..b, ((b - a) * f x - I) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hexp : ∫ x in a..b, ((b - a) * f x - I) ^ 2 =
      (b - a) * ((b - a) * (∫ x in a..b, (f x) ^ 2) - I ^ 2) := by
    have hfn : (fun x ↦ ((b - a) * f x - I) ^ 2) =
        fun x ↦ (b - a) ^ 2 * (f x) ^ 2 - 2 * (b - a) * I * f x + I ^ 2 := by
      ext x; ring
    rw [hfn, intervalIntegral.integral_add
        ((hf2_int.const_mul _).sub (hf_int.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub (hf2_int.const_mul _) (hf_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [I]
    ring
  rw [hexp] at hnn
  have hsub : 0 ≤ (b - a) * (∫ x in a..b, (f x) ^ 2) - I ^ 2 :=
    nonneg_of_mul_nonneg_right hnn (sub_pos.mpr hlt)
  linarith

private lemma continuousOn_intervalIntegral_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun τ ↦ ∫ u in τ..b, f u) (Icc a b) := by
  have hf_int : IntervalIntegrable f volume a b := by
    have hf' := hf; rw [← uIcc_of_le hab] at hf'; exact hf'.intervalIntegrable
  have hprim : ContinuousOn (fun τ ↦ ∫ u in a..τ, f u) (Icc a b) := by
    rw [← uIcc_of_le hab]
    exact intervalIntegral.continuousOn_primitive_interval' hf_int left_mem_uIcc
  refine ((continuousOn_const (c := ∫ u in a..b, f u)).sub hprim).congr fun τ hτ ↦ ?_
  have h1 : IntervalIntegrable f volume a τ :=
    (hf.mono (by rw [uIcc_of_le hτ.1]; exact Icc_subset_Icc_right hτ.2)).intervalIntegrable
  have h2 : IntervalIntegrable f volume τ b :=
    (hf.mono (by rw [uIcc_of_le hτ.2]; exact Icc_subset_Icc_left hτ.1)).intervalIntegrable
  dsimp only [Pi.sub_apply]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]

/-- Pointwise Cauchy–Schwarz discretization error bound:
`‖z_{k-0.5} - z̃_{k-0.5}‖^2 ≤ (h_k + h_{k-1}) ∫_{t_{k-2}}^{t_k} (t_k - τ)
∫_τ^{t_k} e^{4u} ‖s'_r‖^2 du dτ`. -/
theorem norm_rescaledTrueMidpoint_sub_rescaledDiscretizedMidpoint_sq_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) (z : EuclideanSpace ℝ (Fin d)) :
    ‖rescaledTrueMidpoint pData t k z - rescaledDiscretizedMidpoint pData t k z‖ ^ 2 ≤
      twoStepSize t k * ∫ τ in t (k - 2)..t k, (t k - τ) *
        ∫ u in τ..t k, Real.exp (4 * u) *
          ‖rescaledScoreMaterialDeriv pData u (rescaledPFFlow pData (t k) u z)‖ ^ 2 := by
  have ht_a : 0 < t (k - 2) := grid_t_pos hg (k - 2) (by omega)
  have ht_b : 0 < t k := grid_t_pos hg k hkK
  have hlt : t (k - 2) < t k := grid_t_sub_two_lt hg hk2 hkK
  let s' : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ rescaledScoreMaterialDeriv pData u (rescaledPFFlow pData (t k) u z)
  have hflow_c : ContinuousOn (fun u ↦ rescaledPFFlow pData (t k) u z) (Icc (t (k - 2)) (t k)) :=
    (continuousOn_rescaledPFFlow_time pData ht_b z).mono fun u hu ↦ ht_a.trans_le hu.1
  have hs'_cont : ContinuousOn s' (Icc (t (k - 2)) (t k)) :=
    (continuousOn_rescaledScoreMaterialDeriv pData).comp
      (continuousOn_id.prodMk hflow_c) fun u hu ↦ ht_a.trans_le hu.1
  let F : ℝ → ℝ := fun τ ↦ ‖Real.exp (2 * τ) • ∫ u in τ..t k, s' u‖
  let G : ℝ → ℝ := fun τ ↦ (t k - τ) * ∫ u in τ..t k, Real.exp (4 * u) * ‖s' u‖ ^ 2
  have hF_cont : ContinuousOn F (Icc (t (k - 2)) (t k)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      (continuousOn_intervalIntegral_right hlt.le hs'_cont)).norm
  have hG_cont : ContinuousOn G (Icc (t (k - 2)) (t k)) :=
    (continuousOn_const.sub continuousOn_id).mul
      (continuousOn_intervalIntegral_right hlt.le
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (hs'_cont.norm.pow 2)))
  have hpt : ∀ τ ∈ Icc (t (k - 2)) (t k), (F τ) ^ 2 ≤ G τ := fun τ hτ ↦ by
    have hsub : Icc τ (t k) ⊆ Icc (t (k - 2)) (t k) := Icc_subset_Icc_left hτ.1
    have h1 : F τ ≤ ∫ u in τ..t k, Real.exp (2 * u) * ‖s' u‖ := by
      have hnorm : F τ ≤ Real.exp (2 * τ) * ∫ u in τ..t k, ‖s' u‖ := by
        dsimp only [F]
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left
          (intervalIntegral.norm_integral_le_integral_norm hτ.2) (Real.exp_pos _).le
      rw [← intervalIntegral.integral_const_mul] at hnorm
      refine hnorm.trans (intervalIntegral.integral_mono_on hτ.2 ?_ ?_ fun u hu ↦ ?_)
      · exact ((continuousOn_const.mul (hs'_cont.mono hsub).norm).mono
          (by rw [uIcc_of_le hτ.2])).intervalIntegrable
      · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (hs'_cont.mono hsub).norm).mono (by rw [uIcc_of_le hτ.2])).intervalIntegrable
      · exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by linarith [hu.1])) (norm_nonneg _)
    have h2 : (∫ u in τ..t k, Real.exp (2 * u) * ‖s' u‖) ^ 2 ≤ G τ := by
      have hcs := sq_intervalIntegral_le hτ.2
        ((Real.continuous_exp.comp
          ((continuous_const (y := (2 : ℝ))).mul continuous_id)).continuousOn.mul
          (hs'_cont.mono hsub).norm)
      refine hcs.trans_eq (congrArg ((t k - τ) * ·) (intervalIntegral.integral_congr fun u _ ↦ ?_))
      dsimp only [Function.comp_apply, Pi.mul_apply, id]
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      ring
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hnorm_le : ‖rescaledTrueMidpoint pData t k z - rescaledDiscretizedMidpoint pData t k z‖ ≤
      ∫ τ in t (k - 2)..t k, F τ := by
    rw [norm_sub_rev, rescaledTrueMidpoint_sub_rescaledDiscretizedMidpoint_eq pData hg hk2 hkK z]
    exact intervalIntegral.norm_integral_le_integral_norm hlt.le
  calc ‖rescaledTrueMidpoint pData t k z - rescaledDiscretizedMidpoint pData t k z‖ ^ 2
      ≤ (∫ τ in t (k - 2)..t k, F τ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ ≤ (t k - t (k - 2)) * ∫ τ in t (k - 2)..t k, (F τ) ^ 2 :=
        sq_intervalIntegral_le hlt.le hF_cont
    _ ≤ (t k - t (k - 2)) * ∫ τ in t (k - 2)..t k, G τ :=
        mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_on hlt.le
            (by have h := hF_cont.pow 2; rw [← uIcc_of_le hlt.le] at h; exact h.intervalIntegrable)
            (by rw [← uIcc_of_le hlt.le] at hG_cont; exact hG_cont.intervalIntegrable) hpt)
          (sub_nonneg.mpr hlt.le)
    _ = twoStepSize t k * ∫ τ in t (k - 2)..t k, G τ := by rw [twoStepSize_eq_sub]

private lemma intervalIntegrable_expected_norm_rescaledScoreMaterialDeriv_sq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun u ↦ Real.exp (4 * u) *
      ∫ z, ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2 ∂rescaledMarginal pData u) volume a b := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨C, hC0, hC⟩ := pointwise_bounds_posteriorCubeMoment pData ha hab
  obtain ⟨M, hM0, hM⟩ := rescaledDensity_mul_posterior_pow_le pData ha hab 3 6
  let B : ℝ := Real.exp (8 * b) * (C + C ^ 2) ^ 2 * M
  have hB0 : 0 ≤ B := by positivity
  have hpt_bd : ∀ u ∈ Icc a b,
      0 ≤ Real.exp (4 * u) *
        ∫ z, ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2 ∂rescaledMarginal pData u ∧
      Real.exp (4 * u) *
        ∫ z, ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2 ∂rescaledMarginal pData u ≤ B := by
    intro u hu
    have hu_pos : 0 < u := ha.trans_le hu.1
    refine ⟨mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _), ?_⟩
    have hq_meas : Measurable (fun z ↦ ENNReal.ofReal (rescaledDensity pData u z)) :=
      ENNReal.measurable_ofReal.comp (contDiff_rescaledDensity pData hu_pos).continuous.measurable
    rw [rescaledMarginal_eq_withDensity pData hu_pos,
      integral_withDensity_eq_integral_toReal_smul hq_meas
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    have hdom_int : Integrable
        (fun z ↦ B * convGaussPDF pData (2 * rescaledVariance b) z) volume :=
      (integrable_convGaussPDF pData
        (mul_pos two_pos (rescaledVariance_pos (ha.trans_le hab)))).const_mul B
    have hlhs_int : Integrable (fun z ↦ Real.exp (4 * u) *
        ((ENNReal.ofReal (rescaledDensity pData u z)).toReal •
          ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2)) volume := by
      have hint := (integrable_rescaledScoreMaterialDeriv_terms pData hu_pos).2.2.2
      rw [rescaledMarginal_eq_withDensity pData hu_pos,
        integrable_withDensity_iff_integrable_smul₀' hq_meas.aemeasurable
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint
      exact hint.const_mul _
    have hmono : ∫ z, Real.exp (4 * u) *
        ((ENNReal.ofReal (rescaledDensity pData u z)).toReal •
          ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2) ∂volume ≤
        ∫ z, B * convGaussPDF pData (2 * rescaledVariance b) z ∂volume := by
      refine integral_mono hlhs_int hdom_int fun z ↦ ?_
      rw [ENNReal.toReal_ofReal (rescaledDensity_nonneg pData u z), smul_eq_mul]
      open scoped Matrix.Norms.Frobenius in
      obtain ⟨hs, hj, _, hlap, _, _⟩ := hC u hu z
      have hpc1 : 1 ≤ posteriorCubeMoment pData u z := one_le_posteriorCubeMoment pData hu_pos z
      have hpc0 : 0 ≤ posteriorCubeMoment pData u z := by linarith
      have hjs : ‖(rescaledScoreJacobian pData u z).toEuclideanLin (rescaledScore pData u z)‖ ≤
          C ^ 2 * (posteriorCubeMoment pData u z) ^ 3 := by
        open scoped Matrix.Norms.Frobenius in
        calc _ ≤ ‖rescaledScoreJacobian pData u z‖ * ‖rescaledScore pData u z‖ :=
              norm_jacobian_mul_score_le pData u z
          _ ≤ (C * (posteriorCubeMoment pData u z) ^ 2) * (C * posteriorCubeMoment pData u z) :=
              mul_le_mul hj hs (norm_nonneg _) (by positivity)
          _ = C ^ 2 * (posteriorCubeMoment pData u z) ^ 3 := by ring
      have hmat : ‖rescaledScoreMaterialDeriv pData u z‖ ≤
          Real.exp (2 * b) * (C + C ^ 2) * (posteriorCubeMoment pData u z) ^ 3 := by
        rw [rescaledScoreMaterialDeriv_eq pData hu_pos z, norm_smul,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have htri := (norm_add_le _ _).trans (add_le_add hlap hjs)
        calc Real.exp (2 * u) *
              ‖vecLaplacian (rescaledScore pData u) z +
                (rescaledScoreJacobian pData u z).toEuclideanLin (rescaledScore pData u z)‖
            ≤ Real.exp (2 * b) *
                ((C + C ^ 2) * (posteriorCubeMoment pData u z) ^ 3) :=
              mul_le_mul (Real.exp_le_exp.mpr (by linarith [hu.2]))
                (htri.trans_eq (by ring)) (norm_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (2 * b) * (C + C ^ 2) * (posteriorCubeMoment pData u z) ^ 3 := by ring
      have hsq : ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2 ≤
          Real.exp (4 * b) * (C + C ^ 2) ^ 2 * (posteriorCubeMoment pData u z) ^ 6 := by
        calc ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2
            ≤ (Real.exp (2 * b) * (C + C ^ 2) * (posteriorCubeMoment pData u z) ^ 3) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hmat 2
          _ = (Real.exp (2 * b)) ^ 2 * (C + C ^ 2) ^ 2 * (posteriorCubeMoment pData u z) ^ 6 := by
              ring
          _ = Real.exp (4 * b) * (C + C ^ 2) ^ 2 * (posteriorCubeMoment pData u z) ^ 6 := by
              rw [← Real.exp_nat_mul]; congr 3; ring
      have hMz : rescaledDensity pData u z * (posteriorCubeMoment pData u z) ^ 6 ≤
          M * convGaussPDF pData (2 * rescaledVariance b) z := by
        simpa [posteriorCubeMoment_def] using hM u hu z
      have hexp8 : Real.exp (4 * b) * Real.exp (4 * b) = Real.exp (8 * b) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (4 * u) *
            (rescaledDensity pData u z * ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2)
          ≤ Real.exp (4 * b) *
              (rescaledDensity pData u z *
                (Real.exp (4 * b) * (C + C ^ 2) ^ 2 * (posteriorCubeMoment pData u z) ^ 6)) :=
            mul_le_mul (Real.exp_le_exp.mpr (by linarith [hu.2]))
              (mul_le_mul_of_nonneg_left hsq (rescaledDensity_nonneg pData u z))
              (mul_nonneg (rescaledDensity_nonneg pData u z) (sq_nonneg _)) (Real.exp_pos _).le
        _ = Real.exp (8 * b) * (C + C ^ 2) ^ 2 *
              (rescaledDensity pData u z * (posteriorCubeMoment pData u z) ^ 6) := by
            linear_combination (C + C ^ 2) ^ 2 * rescaledDensity pData u z *
              (posteriorCubeMoment pData u z) ^ 6 * hexp8
        _ ≤ Real.exp (8 * b) * (C + C ^ 2) ^ 2 *
              (M * convGaussPDF pData (2 * rescaledVariance b) z) :=
            mul_le_mul_of_nonneg_left hMz (by positivity)
        _ = B * convGaussPDF pData (2 * rescaledVariance b) z := by dsimp only [B]; ring
    refine hmono.trans_eq ?_
    rw [integral_const_mul, integral_convGaussPDF pData
      (mul_pos two_pos (rescaledVariance_pos (ha.trans_le hab))), mul_one]
  have hmeas_fn : AEStronglyMeasurable
      (fun u ↦ Real.exp (4 * u) *
        ∫ z, ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2 ∂rescaledMarginal pData u)
      (volume.restrict (Ioc a b)) := by
    have hsub : Icc a b ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) ⊆ {p | 0 < p.1} :=
      fun _ hp ↦ ha.trans_le hp.1.1
    have hcont_joint : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (4 * p.1) * (rescaledDensity pData p.1 p.2 *
          ‖rescaledScoreMaterialDeriv pData p.1 p.2‖ ^ 2)) (Icc a b ×ˢ univ) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
        (((contDiffOn_rescaledDensity pData).continuousOn.mono hsub).mul
          (((continuousOn_rescaledScoreMaterialDeriv pData).mono hsub).norm.pow 2))
    have haesm : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (4 * p.1) * (rescaledDensity pData p.1 p.2 *
          ‖rescaledScoreMaterialDeriv pData p.1 p.2‖ ^ 2))
        ((volume.restrict (Ioc a b)).prod volume) := by
      rw [Measure.restrict_prod_eq_prod_univ]
      exact (hcont_joint.mono (prod_mono_left Ioc_subset_Icc_self)).aestronglyMeasurable
        (measurableSet_Ioc.prod MeasurableSet.univ)
    refine haesm.integral_prod_right'.congr ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
    dsimp only
    have hu_pos : 0 < u := ha.trans hu.1
    have hq_meas : Measurable (fun z ↦ ENNReal.ofReal (rescaledDensity pData u z)) :=
      ENNReal.measurable_ofReal.comp (contDiff_rescaledDensity pData hu_pos).continuous.measurable
    rw [rescaledMarginal_eq_withDensity pData hu_pos,
      integral_withDensity_eq_integral_toReal_smul hq_meas
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (rescaledDensity_nonneg pData u z), smul_eq_mul]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Integrable.of_bound hmeas_fn B ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
  have h := hpt_bd u (Ioc_subset_Icc_self hu)
  rw [Real.norm_of_nonneg h.1]
  exact h.2

private lemma lintegral_norm_rescaledTrueMidpoint_sub_rescaledDiscretizedMidpoint_sq_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    ∫⁻ z, ENNReal.ofReal
        (‖rescaledTrueMidpoint pData t k z - rescaledDiscretizedMidpoint pData t k z‖ ^ 2)
        ∂rescaledMarginal pData (t k) ≤
      ENNReal.ofReal (2⁻¹ * twoStepSize t k ^ 3 *
        ∫ u in t (k - 2)..t k, Real.exp (4 * u) *
          ∫ z, ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2 ∂rescaledMarginal pData u) := by
  let t_a := t (k - 2)
  let t_b := t k
  have ht_a : 0 < t_a := grid_t_pos hg (k - 2) (by omega)
  have ht_b : 0 < t_b := grid_t_pos hg k hkK
  have hlt : t_a < t_b := grid_t_sub_two_lt hg hk2 hkK
  have h2s_pos : 0 < twoStepSize t k := by rw [twoStepSize_eq_sub]; linarith
  let μ := rescaledMarginal pData t_b
  let ν := volume.restrict (Ioc t_a t_b)
  let g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u w ↦ Real.exp (4 * u) * ‖rescaledScoreMaterialDeriv pData u w‖ ^ 2
  let h : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u z ↦ g u (rescaledPFFlow pData t_b u z)
  let Kker : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun τ u z ↦ if τ < u then ENNReal.ofReal (t_b - τ) * ENNReal.ofReal (h u z) else 0
  let I : ℝ → ℝ :=
    fun u ↦ Real.exp (4 * u) *
      ∫ w, ‖rescaledScoreMaterialDeriv pData u w‖ ^ 2 ∂rescaledMarginal pData u
  have hh_cont : ContinuousOn (Function.uncurry h) (Icc t_a t_b ×ˢ univ) := by
    have hflow_cont := continuousOn_rescaledPFFlow_joint pData ht_a (right_mem_Icc.mpr hlt.le)
    have hmat_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        rescaledScoreMaterialDeriv pData p.1 (rescaledPFFlow pData t_b p.1 p.2))
        (Icc t_a t_b ×ˢ univ) :=
      (continuousOn_rescaledScoreMaterialDeriv pData).comp
        (continuousOn_fst.prodMk hflow_cont) fun _ hp ↦ ht_a.trans_le hp.1.1
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
      (hmat_cont.norm.pow 2)
  have hstep1 : ∫⁻ z, ENNReal.ofReal
      (‖rescaledTrueMidpoint pData t k z - rescaledDiscretizedMidpoint pData t k z‖ ^ 2) ∂μ ≤
      ∫⁻ z, ENNReal.ofReal (twoStepSize t k * ∫ τ in t_a..t_b, (t_b - τ) *
        ∫ u in τ..t_b, h u z) ∂μ :=
    lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal
      (norm_rescaledTrueMidpoint_sub_rescaledDiscretizedMidpoint_sq_le pData hg hk2 hkK z)
  have hrewrite : ∀ z, ENNReal.ofReal (twoStepSize t k * ∫ τ in t_a..t_b, (t_b - τ) *
        ∫ u in τ..t_b, h u z) =
      ENNReal.ofReal (twoStepSize t k) * ∫⁻ τ, ∫⁻ u, Kker τ u z ∂ν ∂ν := by
    intro z
    have hh_z : ContinuousOn (fun u ↦ h u z) (Icc t_a t_b) :=
      hh_cont.comp (continuousOn_id.prodMk continuousOn_const) fun u hu ↦ ⟨hu, mem_univ _⟩
    have hinner : ∀ τ ∈ Ioc t_a t_b,
        ENNReal.ofReal ((t_b - τ) * ∫ u in τ..t_b, h u z) = ∫⁻ u, Kker τ u z ∂ν := by
      intro τ hτ
      have hint_u : IntegrableOn (fun u ↦ h u z) (Ioc τ t_b) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.2).mp
          (by
            have hm := hh_z.mono (Icc_subset_Icc_left hτ.1.le)
            rw [← uIcc_of_le hτ.2] at hm
            exact hm.intervalIntegrable)
      rw [ENNReal.ofReal_mul (sub_nonneg.mpr hτ.2), intervalIntegral.integral_of_le hτ.2,
        ofReal_integral_eq_lintegral_ofReal hint_u
          (Filter.Eventually.of_forall fun u ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hset : Ioc τ t_b = {u | τ < u} ∩ Ioc t_a t_b := by
        ext u; simp only [mem_Ioc, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hτ.1.trans h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
      have hopen_u : MeasurableSet {u : ℝ | τ < u} :=
        (isOpen_lt (f := fun _ : ℝ ↦ τ) (g := fun u : ℝ ↦ u)
          continuous_const continuous_id).measurableSet
      rw [hset, ← Measure.restrict_restrict hopen_u, ← lintegral_indicator hopen_u]
      refine lintegral_congr fun u ↦ ?_
      dsimp only [Kker]
      by_cases htu : τ < u <;> simp [htu]
    have houter_cont : ContinuousOn (fun τ ↦ (t_b - τ) * ∫ u in τ..t_b, h u z) (Icc t_a t_b) :=
      (continuousOn_const.sub continuousOn_id).mul (continuousOn_intervalIntegral_right hlt.le hh_z)
    have houter_int :
        IntegrableOn (fun τ ↦ (t_b - τ) * ∫ u in τ..t_b, h u z) (Ioc t_a t_b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mp
        (by rw [← uIcc_of_le hlt.le] at houter_cont; exact houter_cont.intervalIntegrable)
    rw [ENNReal.ofReal_mul h2s_pos.le, intervalIntegral.integral_of_le hlt.le,
      ofReal_integral_eq_lintegral_ofReal houter_int
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun τ hτ ↦
          mul_nonneg (sub_nonneg.mpr hτ.2)
            (intervalIntegral.integral_nonneg hτ.2 fun u _ ↦
              mul_nonneg (Real.exp_pos _).le (sq_nonneg _))))]
    congr 1
    exact setLIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ hinner τ hτ
  have hh_aem_zu : AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ENNReal.ofReal (h p.2 p.1))
      (μ.prod ν) := by
    have hprod : μ.prod ν = (μ.prod volume).restrict (univ ×ˢ Ioc t_a t_b) := by
      simpa only [Measure.restrict_univ] using
        Measure.prod_restrict (μ := μ) (ν := volume) univ (Ioc t_a t_b)
    rw [hprod]
    have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ h p.2 p.1)
        (univ ×ˢ Icc t_a t_b) :=
      hh_cont.comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hp ↦ ⟨hp.2, mem_univ _⟩
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((hcont.mono (prod_mono_right Ioc_subset_Icc_self)).aemeasurable
        (MeasurableSet.univ.prod measurableSet_Ioc))
  have hK_aem3 : AEMeasurable (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦ Kker q.1.2 q.2 q.1.1)
      ((μ.prod ν).prod ν) := by
    have hprod : (μ.prod ν).prod ν =
        ((μ.prod volume).prod volume).restrict ((univ ×ˢ Ioc t_a t_b) ×ˢ Ioc t_a t_b) := by
      have h1 : μ.prod ν = (μ.prod volume).restrict (univ ×ˢ Ioc t_a t_b) := by
        simpa only [Measure.restrict_univ] using
          Measure.prod_restrict (μ := μ) (ν := volume) univ (Ioc t_a t_b)
      rw [h1, Measure.prod_restrict]
    rw [hprod]
    have h1_aem : AEMeasurable (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
        ENNReal.ofReal (t_b - q.1.2))
        (((μ.prod volume).prod volume).restrict ((univ ×ˢ Ioc t_a t_b) ×ˢ Ioc t_a t_b)) :=
      (ENNReal.measurable_ofReal.comp
        (measurable_const.sub (measurable_snd.comp measurable_fst))).aemeasurable
    have h2_cont : ContinuousOn (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦ h q.2 q.1.1)
        ((univ ×ˢ Icc t_a t_b) ×ˢ Icc t_a t_b) :=
      hh_cont.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst)).continuousOn
        fun _ hq ↦ ⟨hq.2, mem_univ _⟩
    have h2_aem : AEMeasurable (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
        ENNReal.ofReal (h q.2 q.1.1))
        (((μ.prod volume).prod volume).restrict ((univ ×ˢ Ioc t_a t_b) ×ˢ Ioc t_a t_b)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((h2_cont.mono (prod_mono (prod_mono_right Ioc_subset_Icc_self) Ioc_subset_Icc_self))
          |>.aemeasurable ((MeasurableSet.univ.prod measurableSet_Ioc).prod measurableSet_Ioc))
    have hset_m : MeasurableSet {q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ | q.1.2 < q.2} :=
      (isOpen_lt (continuous_snd.comp continuous_fst) continuous_snd).measurableSet
    refine ((h1_aem.mul h2_aem).indicator hset_m).congr (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only [Kker]
    by_cases hltq : q.1.2 < q.2 <;> simp [hltq]
  have hswap1 : ∫⁻ z, ∫⁻ τ, ∫⁻ u, Kker τ u z ∂ν ∂ν ∂μ =
      ∫⁻ τ, ∫⁻ z, ∫⁻ u, Kker τ u z ∂ν ∂μ ∂ν :=
    lintegral_lintegral_swap hK_aem3.lintegral_prod_right'
  have hswap2 : ∀ τ : ℝ, ∫⁻ z, ∫⁻ u, Kker τ u z ∂ν ∂μ = ∫⁻ u, ∫⁻ z, Kker τ u z ∂μ ∂ν := by
    intro τ
    have haem_τ : AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ Kker τ p.2 p.1)
        (μ.prod ν) := by
      have hset_m : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × ℝ | τ < p.2} :=
        (isOpen_lt continuous_const continuous_snd).measurableSet
      refine (((aemeasurable_const (b := ENNReal.ofReal (t_b - τ))).mul hh_aem_zu).indicator
        hset_m).congr (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only [Kker]
      by_cases hltp : τ < p.2 <;> simp [hltp]
    exact lintegral_lintegral_swap haem_τ
  have hpush : ∀ τ : ℝ, ∀ u ∈ Ioc t_a t_b,
      ∫⁻ z, Kker τ u z ∂μ =
        if τ < u then ENNReal.ofReal (t_b - τ) * ENNReal.ofReal (I u) else 0 := by
    intro τ u hu
    by_cases htu : τ < u
    · simp only [Kker, htu, ↓reduceIte]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      have hu_pos : 0 < u := ht_a.trans hu.1
      have hg_meas : Measurable (fun w ↦ ENNReal.ofReal (g u w)) := by
        have hgc : Continuous (g u) := by
          have hc : Continuous (fun w ↦ rescaledScoreMaterialDeriv pData u w) :=
            (continuousOn_rescaledScoreMaterialDeriv pData).comp_continuous
              (continuous_const.prodMk continuous_id) fun _ ↦ hu_pos
          exact continuous_const.mul (hc.norm.pow 2)
        exact ENNReal.measurable_ofReal.comp hgc.measurable
      have hmap_eq : ∫⁻ z, ENNReal.ofReal (h u z) ∂μ =
          ∫⁻ w, ENNReal.ofReal (g u w) ∂rescaledMarginal pData u := by
        rw [← rescaledMarginal_map_rescaledPFFlow_eq pData ht_b hu_pos,
          lintegral_map hg_meas (measurable_rescaledPFFlow pData ht_b hu_pos)]
      rw [hmap_eq]
      have hint_g : Integrable (g u) (rescaledMarginal pData u) :=
        (integrable_rescaledScoreMaterialDeriv_terms pData hu_pos).2.2.2.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_g
        (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      dsimp only [I, g]
      rw [integral_const_mul]
    · simp only [Kker, htu, ↓reduceIte, lintegral_zero]
  have hI_int : IntervalIntegrable I volume t_a t_b :=
    intervalIntegrable_expected_norm_rescaledScoreMaterialDeriv_sq pData ht_a hlt.le
  have hI_intOn : IntegrableOn I (Ioc t_a t_b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mp hI_int
  have hswap3 : ∫⁻ τ, ∫⁻ u, (if τ < u then ENNReal.ofReal (t_b - τ) * ENNReal.ofReal (I u) else 0)
        ∂ν ∂ν =
      ∫⁻ u, ∫⁻ τ, (if τ < u then ENNReal.ofReal (t_b - τ) * ENNReal.ofReal (I u) else 0) ∂ν ∂ν := by
    have haem_I : AEMeasurable (fun p : ℝ × ℝ ↦
        if p.1 < p.2 then ENNReal.ofReal (t_b - p.1) * ENNReal.ofReal (I p.2) else 0)
        (ν.prod ν) := by
      have h1 : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (t_b - p.1)) (ν.prod ν) :=
        (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_fst)).aemeasurable
      have h2 : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (I p.2)) (ν.prod ν) :=
        ENNReal.measurable_ofReal.comp_aemeasurable hI_intOn.aemeasurable.comp_snd
      have hset_m : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
        (isOpen_lt continuous_fst continuous_snd).measurableSet
      refine ((h1.mul h2).indicator hset_m).congr (Filter.Eventually.of_forall fun p ↦ ?_)
      by_cases hltp : p.1 < p.2 <;> simp [hltp]
    exact lintegral_lintegral_swap haem_I
  have htau_int :
      ∫⁻ τ, ENNReal.ofReal (t_b - τ) ∂ν = ENNReal.ofReal (2⁻¹ * twoStepSize t k ^ 2) := by
    have hcont : ContinuousOn (fun τ : ℝ ↦ t_b - τ) (Icc t_a t_b) :=
      continuousOn_const.sub continuousOn_id
    have hint : IntegrableOn (fun τ : ℝ ↦ t_b - τ) (Ioc t_a t_b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mp
        (by rw [← uIcc_of_le hlt.le] at hcont; exact hcont.intervalIntegrable)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun τ hτ ↦
          sub_nonneg.mpr hτ.2)),
      ← intervalIntegral.integral_of_le hlt.le]
    congr 1
    have hderiv : ∀ τ ∈ uIcc t_a t_b,
        HasDerivAt (fun s ↦ -(2⁻¹ * (t_b - s) ^ 2)) (t_b - τ) τ := fun τ _ ↦ by
      have hd := ((((hasDerivAt_const τ t_b).sub (hasDerivAt_id τ)).pow 2).const_mul (2⁻¹ : ℝ)).neg
      refine hd.congr_deriv ?_
      dsimp only [Pi.sub_apply, id]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    rw [twoStepSize_eq_sub]
    dsimp only [t_a, t_b]
    ring
  have hI_lint : ∫⁻ u, ENNReal.ofReal (I u) ∂ν = ENNReal.ofReal (∫ u in t_a..t_b, I u) := by
    rw [intervalIntegral.integral_of_le hlt.le,
      ofReal_integral_eq_lintegral_ofReal hI_intOn
        (Filter.Eventually.of_forall fun _ ↦
          mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _))]
  calc ∫⁻ z, ENNReal.ofReal
          (‖rescaledTrueMidpoint pData t k z - rescaledDiscretizedMidpoint pData t k z‖ ^ 2) ∂μ
      ≤ ∫⁻ z, ENNReal.ofReal (twoStepSize t k) * ∫⁻ τ, ∫⁻ u, Kker τ u z ∂ν ∂ν ∂μ := by
        refine hstep1.trans_eq (lintegral_congr hrewrite)
    _ = ENNReal.ofReal (twoStepSize t k) * ∫⁻ z, ∫⁻ τ, ∫⁻ u, Kker τ u z ∂ν ∂ν ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (twoStepSize t k) * ∫⁻ τ, ∫⁻ u, ∫⁻ z, Kker τ u z ∂μ ∂ν ∂ν := by
        rw [hswap1]
        congr 1
        exact lintegral_congr hswap2
    _ = ENNReal.ofReal (twoStepSize t k) *
          ∫⁻ τ, ∫⁻ u, (if τ < u then ENNReal.ofReal (t_b - τ) * ENNReal.ofReal (I u) else 0)
            ∂ν ∂ν := by
        congr 1
        refine lintegral_congr fun τ ↦ setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦
          hpush τ u hu
    _ = ENNReal.ofReal (twoStepSize t k) *
          ∫⁻ u, ∫⁻ τ, (if τ < u then ENNReal.ofReal (t_b - τ) * ENNReal.ofReal (I u) else 0)
            ∂ν ∂ν := by
        rw [hswap3]
    _ ≤ ENNReal.ofReal (twoStepSize t k) *
          ∫⁻ u, ∫⁻ τ, ENNReal.ofReal (t_b - τ) * ENNReal.ofReal (I u) ∂ν ∂ν := by
        refine mul_le_mul' le_rfl (lintegral_mono fun u ↦ lintegral_mono fun τ ↦ ?_)
        by_cases htu : τ < u <;> simp [htu]
    _ = ENNReal.ofReal (twoStepSize t k) *
          (ENNReal.ofReal (2⁻¹ * twoStepSize t k ^ 2) * ENNReal.ofReal (∫ u in t_a..t_b, I u)) := by
        congr 1
        simp_rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, htau_int]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hI_lint]
    _ = ENNReal.ofReal (2⁻¹ * twoStepSize t k ^ 3 * ∫ u in t_a..t_b, I u) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul h2s_pos.le]
        congr 1
        ring

/-- Square-integrability of the rescaled midpoint discretization error
`‖rescaledTrueMidpoint pData t k z - rescaledDiscretizedMidpoint pData t k z‖^2` under
`rescaledMarginal pData (t k)`. -/
theorem integrable_norm_rescaledTrueMidpoint_sub_rescaledDiscretizedMidpoint_sq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    Integrable (fun z ↦
      ‖rescaledTrueMidpoint pData t k z - rescaledDiscretizedMidpoint pData t k z‖ ^ 2)
      (rescaledMarginal pData (t k)) := by
  have ht_a : 0 < t (k - 2) := grid_t_pos hg (k - 2) (by omega)
  have ht_b : 0 < t k := grid_t_pos hg k hkK
  have hcont : Continuous (fun z ↦
      ‖rescaledTrueMidpoint pData t k z - rescaledDiscretizedMidpoint pData t k z‖ ^ 2) := by
    have hc1 : Continuous (rescaledTrueMidpoint pData t k) := by
      rw [show rescaledTrueMidpoint pData t k = rescaledPFFlow pData (t k) (t (k - 2)) from
        funext (rescaledTrueMidpoint_def pData t k)]
      exact (contDiff_rescaledPFFlow pData ht_b ht_a).continuous
    have hc2 : Continuous (rescaledDiscretizedMidpoint pData t k) := by
      rw [show rescaledDiscretizedMidpoint pData t k = fun z ↦
          z + (2⁻¹ * Real.exp (2 * t (k - 2)) *
            (Real.exp (2 * (stepSize t k + stepSize t (k - 1))) - 1)) •
            rescaledScore pData (t k) z from funext (rescaledDiscretizedMidpoint_def pData t k)]
      exact continuous_id.add
        ((continuous_const (y := 2⁻¹ * Real.exp (2 * t (k - 2)) *
          (Real.exp (2 * (stepSize t k + stepSize t (k - 1))) - 1))).smul
          (contDiff_rescaledScore pData ht_b).continuous)
    exact (hc1.sub hc2).norm.pow 2
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact (lintegral_norm_rescaledTrueMidpoint_sub_rescaledDiscretizedMidpoint_sq_le
    pData hg hk2 hkK).trans_lt ENNReal.ofReal_lt_top

/-- Expectation bound on the squared rescaled two-step Exponential Integrator discretization
error: `E_{q_{t_k}}[‖z_{k-0.5} - z̃_{k-0.5}‖^2] ≤ (1/2) (h_k + h_{k-1})^3 ∫_{t_{k-2}}^{t_k} e^{4u}
E_{q_u}[‖s'_r(u, z)‖^2] du`. -/
theorem integral_norm_rescaledTrueMidpoint_sub_rescaledDiscretizedMidpoint_sq_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    ∫ z, ‖rescaledTrueMidpoint pData t k z - rescaledDiscretizedMidpoint pData t k z‖ ^ 2
        ∂rescaledMarginal pData (t k) ≤
      2⁻¹ * twoStepSize t k ^ 3 *
        ∫ u in t (k - 2)..t k, Real.exp (4 * u) *
          ∫ z, ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2 ∂rescaledMarginal pData u := by
  have hlt : t (k - 2) < t k := grid_t_sub_two_lt hg hk2 hkK
  have h2s : 0 ≤ twoStepSize t k := by rw [twoStepSize_eq_sub]; linarith
  have hrhs_nn : 0 ≤ 2⁻¹ * twoStepSize t k ^ 3 *
      ∫ u in t (k - 2)..t k, Real.exp (4 * u) *
        ∫ z, ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2 ∂rescaledMarginal pData u :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hlt.le fun _ _ ↦
        mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _))
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn,
    ofReal_integral_eq_lintegral_ofReal
      (integrable_norm_rescaledTrueMidpoint_sub_rescaledDiscretizedMidpoint_sq pData hg hk2 hkK)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact lintegral_norm_rescaledTrueMidpoint_sub_rescaledDiscretizedMidpoint_sq_le pData hg hk2 hkK

/-! ### Section 3: Original-Coordinate Discretization Error Bound -/

private lemma continuous_norm_trueMidpoint_sub_discretizedTrueMidpoint_sq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    Continuous (fun x ↦
      ‖trueMidpoint pData t k x - discretizedTrueMidpoint pData t k x‖ ^ 2) := by
  have ht_a : 0 < t (k - 2) := grid_t_pos hg (k - 2) (by omega)
  have ht_b : 0 < t k := grid_t_pos hg k hkK
  have hc1 : Continuous (trueMidpoint pData t k) := by
    rw [show trueMidpoint pData t k = pfFlow pData (t k) (t (k - 2)) from
      funext (trueMidpoint_def pData t k)]
    exact (contDiff_pfFlow pData ht_b ht_a).continuous
  have hc2 : Continuous (discretizedTrueMidpoint pData t k) := by
    rw [show discretizedTrueMidpoint pData t k = fun x ↦
        Real.exp (stepSize t k + stepSize t (k - 1)) • x +
          (Real.exp (stepSize t k + stepSize t (k - 1)) - 1) • score pData (t k) x from
      funext (discretizedTrueMidpoint_def pData t k)]
    exact ((continuous_const (y := Real.exp (stepSize t k + stepSize t (k - 1)))).smul
      continuous_id).add
      ((continuous_const (y := Real.exp (stepSize t k + stepSize t (k - 1)) - 1)).smul
        (contDiff_score pData ht_b).continuous)
  exact (hc1.sub hc2).norm.pow 2

/-- Square-integrability of the original-coordinate two-step discretization error
`‖trueMidpoint pData t k x - discretizedTrueMidpoint pData t k x‖^2` under
`ouMarginal pData (t k)`. -/
theorem integrable_norm_trueMidpoint_sub_discretizedTrueMidpoint_sq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    Integrable (fun x ↦
      ‖trueMidpoint pData t k x - discretizedTrueMidpoint pData t k x‖ ^ 2)
      (ouMarginal pData (t k)) := by
  have ht_a : 0 < t (k - 2) := grid_t_pos hg (k - 2) (by omega)
  have ht_b : 0 < t k := grid_t_pos hg k hkK
  have hcont := continuous_norm_trueMidpoint_sub_discretizedTrueMidpoint_sq pData hg hk2 hkK
  have hm_scale : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-t k) • z) :=
    ((continuous_const (y := Real.exp (-t k))).smul continuous_id).measurable
  rw [ouMarginal_eq_map_rescaledMarginal pData ht_b.le,
    integrable_map_measure hcont.aestronglyMeasurable hm_scale.aemeasurable]
  have hint_res :=
    integrable_norm_rescaledTrueMidpoint_sub_rescaledDiscretizedMidpoint_sq pData hg hk2 hkK
  have hint_sc : Integrable (fun z ↦ ‖rescaledScore pData (t k) z‖ ^ 2)
      (rescaledMarginal pData (t k)) := by
    simpa only [Real.rpow_two] using
      integrable_norm_rescaledScore_rpow pData ht_b (p := 2) (by norm_num)
  have hdom : Integrable (fun z ↦
      2 * Real.exp (-2 * t (k - 2)) *
        ‖rescaledTrueMidpoint pData t k z - rescaledDiscretizedMidpoint pData t k z‖ ^ 2 +
      2⁻¹ * Real.exp (2 * t (k - 2)) * (Real.exp (twoStepSize t k) - 1) ^ 4 *
        ‖rescaledScore pData (t k) z‖ ^ 2) (rescaledMarginal pData (t k)) :=
    (hint_res.const_mul _).add (hint_sc.const_mul _)
  refine hdom.mono' (hcont.comp ((continuous_const (y := Real.exp (-t k))).smul
    continuous_id)).aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hz_eq : z = Real.exp (t k) • (Real.exp (-t k) • z) := by
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have hsc : score pData (t k) (Real.exp (-t k) • z) =
      Real.exp (t k) • rescaledScore pData (t k) z := by
    rw [score_eq_exp_smul_rescaledScore pData ht_b, ← hz_eq]
  have htrue_eq : Real.exp (t (k - 2)) • trueMidpoint pData t k (Real.exp (-t k) • z) =
      rescaledTrueMidpoint pData t k z := by
    rw [trueMidpoint_def, rescaledTrueMidpoint_def,
      pfFlow_eq_exp_neg_smul_rescaledPFFlow pData ht_b ht_a, ← hz_eq, smul_smul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_smul]
  simpa only [htrue_eq, twoStepSize_apply] using
    norm_trueMidpoint_sub_discretizedTrueMidpoint_sq_le pData t k hz_eq hsc

/-- Original-coordinate discretization error bound combining the midpoint coordinate-change
inequality, exponential flow conjugation, and the rescaled two-step discretization error bound. -/
theorem integral_norm_trueMidpoint_sub_discretizedTrueMidpoint_sq_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    ∫ x, ‖trueMidpoint pData t k x - discretizedTrueMidpoint pData t k x‖ ^ 2
        ∂ouMarginal pData (t k) ≤
      Real.exp (-2 * t (k - 2)) * twoStepSize t k ^ 3 *
        (∫ u in t (k - 2)..t k, Real.exp (4 * u) *
          ∫ z, ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2 ∂rescaledMarginal pData u) +
        2⁻¹ * Real.exp (2 * t (k - 2)) * (Real.exp (twoStepSize t k) - 1) ^ 4 *
          ∫ z, ‖rescaledScore pData (t k) z‖ ^ 2 ∂rescaledMarginal pData (t k) := by
  have ht_a : 0 < t (k - 2) := grid_t_pos hg (k - 2) (by omega)
  have ht_b : 0 < t k := grid_t_pos hg k hkK
  have hcont := continuous_norm_trueMidpoint_sub_discretizedTrueMidpoint_sq pData hg hk2 hkK
  have hm_scale : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-t k) • z) :=
    ((continuous_const (y := Real.exp (-t k))).smul continuous_id).measurable
  have hint_lhs : Integrable (fun z ↦
      ‖trueMidpoint pData t k (Real.exp (-t k) • z) -
        discretizedTrueMidpoint pData t k (Real.exp (-t k) • z)‖ ^ 2)
      (rescaledMarginal pData (t k)) := by
    have h := integrable_norm_trueMidpoint_sub_discretizedTrueMidpoint_sq pData hg hk2 hkK
    rwa [ouMarginal_eq_map_rescaledMarginal pData ht_b.le,
      integrable_map_measure hcont.aestronglyMeasurable hm_scale.aemeasurable] at h
  have hint_res :=
    integrable_norm_rescaledTrueMidpoint_sub_rescaledDiscretizedMidpoint_sq pData hg hk2 hkK
  have hint_sc : Integrable (fun z ↦ ‖rescaledScore pData (t k) z‖ ^ 2)
      (rescaledMarginal pData (t k)) := by
    simpa only [Real.rpow_two] using
      integrable_norm_rescaledScore_rpow pData ht_b (p := 2) (by norm_num)
  rw [ouMarginal_eq_map_rescaledMarginal pData ht_b.le,
    integral_map hm_scale.aemeasurable hcont.aestronglyMeasurable]
  have hmono : ∫ z, ‖trueMidpoint pData t k (Real.exp (-t k) • z) -
        discretizedTrueMidpoint pData t k (Real.exp (-t k) • z)‖ ^ 2
        ∂rescaledMarginal pData (t k) ≤
      ∫ z, (2 * Real.exp (-2 * t (k - 2)) *
          ‖rescaledTrueMidpoint pData t k z - rescaledDiscretizedMidpoint pData t k z‖ ^ 2 +
        2⁻¹ * Real.exp (2 * t (k - 2)) * (Real.exp (twoStepSize t k) - 1) ^ 4 *
          ‖rescaledScore pData (t k) z‖ ^ 2) ∂rescaledMarginal pData (t k) := by
    refine integral_mono hint_lhs ((hint_res.const_mul _).add (hint_sc.const_mul _)) fun z ↦ ?_
    have hz_eq : z = Real.exp (t k) • (Real.exp (-t k) • z) := by
      rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    have hsc : score pData (t k) (Real.exp (-t k) • z) =
        Real.exp (t k) • rescaledScore pData (t k) z := by
      rw [score_eq_exp_smul_rescaledScore pData ht_b, ← hz_eq]
    have htrue_eq : Real.exp (t (k - 2)) • trueMidpoint pData t k (Real.exp (-t k) • z) =
        rescaledTrueMidpoint pData t k z := by
      rw [trueMidpoint_def, rescaledTrueMidpoint_def,
        pfFlow_eq_exp_neg_smul_rescaledPFFlow pData ht_b ht_a, ← hz_eq, smul_smul, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_smul]
    simpa only [htrue_eq, twoStepSize_apply] using
      norm_trueMidpoint_sub_discretizedTrueMidpoint_sq_le pData t k hz_eq hsc
  refine hmono.trans ?_
  rw [integral_add (hint_res.const_mul _) (hint_sc.const_mul _),
    integral_const_mul, integral_const_mul]
  have ha4 :=
    integral_norm_rescaledTrueMidpoint_sub_rescaledDiscretizedMidpoint_sq_le pData hg hk2 hkK
  have h1 : 2 * Real.exp (-2 * t (k - 2)) *
      ∫ z, ‖rescaledTrueMidpoint pData t k z - rescaledDiscretizedMidpoint pData t k z‖ ^ 2
        ∂rescaledMarginal pData (t k) ≤
      Real.exp (-2 * t (k - 2)) * twoStepSize t k ^ 3 *
        ∫ u in t (k - 2)..t k, Real.exp (4 * u) *
          ∫ z, ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2 ∂rescaledMarginal pData u :=
    (mul_le_mul_of_nonneg_left ha4
      (by positivity : 0 ≤ 2 * Real.exp (-2 * t (k - 2)))).trans_eq (by ring)
  linarith

end Papers.arxiv_2508_16306
