module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Welker, Lorenz Kuger, Tim Roith,
   Berthy Feng, Martin Burger, Timo Gerkmann, Henry Chapman, "Position-Blind Ptychography:
   Viability of image reconstruction via data-driven variational inference", arXiv:2509.25269
   (v1), https://arxiv.org/abs/2509.25269v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Papers.arxiv_2509_25269.ForwardModel
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Analysis.Convex.EffectiveDomain
public import TauCeti.Analysis.Convex.LogConcave
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Position-Blind Ptychography: Priors, Likelihoods, and Evaluation Metrics

Formalization (under standard Lean axioms) of the Huber regularizer (via canonical
`VariationalAnalysis.huberLoss`), complex isotropic Huber-TV image prior, repaired position
log-barrier prior with position clipping, Gaussian/masked-beamstop/clamped-Poisson measurement
NLLs, evaluation metrics (`aPSNR`, `aSSIM`, repaired `cRMS`, `posCorrect`), greedy shift
registration, and counterexamples to `arXiv:2509.25269v1` (`4experiments.tex` L57--66,
L107--168, L186--210; `3_01_cvg_analysis.tex` L94--103):
* `4experiments.tex` (L158): `B_lit(s)` uses `ι_{ℝ² \ (-1, 1)²}`, yielding `⊤` at `(0, 0)`
  (`logBarrier_indicator_erratum_witness`); repaired via `logBarrier2D`.
* `4experiments.tex` (L164--167): `posTransformLit` sets `r_min = H - l`, mapping `(128, 128)` to
  `(-3.2, -3.2) ∉ (-1, 1)²` (`posTransform_typo_erratum_witness`); repaired via `posTransform`.
* `4experiments.tex` (L195--199): `cRMSPaperLit` omits the square and outer square root
  (`cRMS_paper_erratum_witness`); repaired via `cRMS`.
-/

public section

namespace Papers.arxiv_2509_25269

open Filter Set Topology
open scoped BigOperators ENNReal Matrix RealInnerProductSpace

/-! ### 1D Huber Regularizer and Hilbert Norm Smoothing -/
section Huber
private lemma huberLoss_nonneg {α : ℝ} (hα : 0 < α) (t : ℝ) :
    0 ≤ VariationalAnalysis.huberLoss α t := by
  by_cases ht : |t| ≤ α
  · rw [VariationalAnalysis.huberLoss_of_abs_le ht]; positivity
  · rw [VariationalAnalysis.huberLoss_of_lt_abs (lt_of_not_ge ht)]; linarith [not_le.mp ht]
private lemma huberLoss_le_abs {α : ℝ} (hα : 0 < α) (t : ℝ) :
    VariationalAnalysis.huberLoss α t ≤ |t| := by
  by_cases ht : |t| ≤ α
  · rw [VariationalAnalysis.huberLoss_of_abs_le ht, ← sq_abs, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg t]
  · rw [VariationalAnalysis.huberLoss_of_lt_abs (lt_of_not_ge ht)]; linarith
private lemma abs_sub_huberLoss_le {α : ℝ} (hα : 0 < α) (t : ℝ) :
    0 ≤ |t| - VariationalAnalysis.huberLoss α t ∧
      |t| - VariationalAnalysis.huberLoss α t ≤ α / 2 := by
  refine ⟨sub_nonneg.mpr (huberLoss_le_abs hα t), ?_⟩
  by_cases ht : |t| ≤ α
  · rw [VariationalAnalysis.huberLoss_of_abs_le ht]
    have h : (α - |t|) ^ 2 / (2 * α) = α / 2 - (|t| - |t| ^ 2 / (2 * α)) := by field_simp; ring
    rw [← sq_abs t]; linarith [h, show 0 ≤ (α - |t|) ^ 2 / (2 * α) by positivity]
  · rw [VariationalAnalysis.huberLoss_of_lt_abs (lt_of_not_ge ht)]; linarith
private lemma projClosedBall_real_eq {α t : ℝ} (hα : 0 < α) :
    (1 / α) * TauCeti.projClosedBall (0 : ℝ) α t =
      if |t| ≤ α then t / α else if 0 ≤ t then 1 else -1 := by
  rw [TauCeti.projClosedBall_def, sub_zero, Real.norm_eq_abs, zero_add]
  split_ifs with ht hnn
  · ring
  · rw [abs_of_nonneg hnn, smul_eq_mul]
    field_simp [hα.ne', show t ≠ 0 from fun h0 ↦ ht (by simpa [h0] using hα.le)]
  · rw [abs_of_neg (not_le.mp hnn), smul_eq_mul]; field_simp [hα.ne', (not_le.mp hnn).ne]
private lemma hasDerivAt_huberLoss {α : ℝ} (hα : 0 < α) (t : ℝ) :
    HasDerivAt (VariationalAnalysis.huberLoss α)
      ((1 / α) * TauCeti.projClosedBall (0 : ℝ) α t) t := by
  wlog ht : 0 ≤ t generalizing t with H
  · have htn := (not_le.mp ht).le
    have hc := (H (-t) (neg_nonneg.mpr htn)).comp t (hasDerivAt_neg t)
    rw [show VariationalAnalysis.huberLoss α ∘ Neg.neg = VariationalAnalysis.huberLoss α from
      funext (VariationalAnalysis.huberLoss_neg α)] at hc
    refine hc.congr_deriv ?_; rw [projClosedBall_real_eq hα, projClosedBall_real_eq hα]
    rw [abs_neg, ite_eq_left_iff.mpr fun h ↦ absurd (neg_nonneg.mpr htn) h,
      ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    split_ifs <;> ring
  rw [projClosedBall_real_eq hα]
  have hsq {s : ℝ} (h : |s| ≤ α) : VariationalAnalysis.huberLoss α s = s ^ 2 / (2 * α) :=
    VariationalAnalysis.huberLoss_of_abs_le h
  have hrg {s : ℝ} (h : α ≤ s) : VariationalAnalysis.huberLoss α s = s - α / 2 := by
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [VariationalAnalysis.huberLoss_of_abs_le (by simp [abs_of_pos hα])]
      field_simp [hα.ne']; ring
    · have habs : α < |s| := by rwa [abs_of_nonneg (hα.le.trans hlt.le)]
      rw [VariationalAnalysis.huberLoss_of_lt_abs habs, abs_of_nonneg (hα.le.trans hlt.le)]
  have hq (s : ℝ) := ((hasDerivAt_pow 2 s).div_const (2 * α)).congr_deriv
    (show (2 : ℝ) * s ^ (2 - 1) / (2 * α) = s / α by field_simp [hα.ne']; ring)
  rcases lt_trichotomy t α with htα | htα | htα
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (abs_le.mpr ⟨by linarith, htα.le⟩) h]
    exact (hq t).congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds (by linarith) htα)
      fun _ hs ↦ hsq (abs_le.mpr ⟨hs.1.le, hs.2.le⟩))
  · subst t; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simp [abs_of_pos hα]) h, div_self hα.ne']
    have hL : HasDerivWithinAt (VariationalAnalysis.huberLoss α) 1 (Iic α) α :=
      ((hq α).congr_deriv (div_self hα.ne')).hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_of_mem (inter_mem_nhdsWithin _ (Ioi_mem_nhds (by linarith : -α < α)))
          fun _ hs ↦ hsq (abs_le.mpr ⟨hs.2.le, hs.1⟩)) (hsq (by simp [abs_of_pos hα]))
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hL.union
      ((((hasDerivAt_id α).sub_const (α / 2)).hasDerivWithinAt (s := Ici α)).congr
        (fun _ hs ↦ hrg hs) (hrg le_rfl))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by rw [abs_of_nonneg ht]; exact htα)),
      ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    exact ((hasDerivAt_id t).sub_const (α / 2)).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds htα) fun _ hs ↦ hrg hs.le)
private lemma monotone_projClosedBall_div {α : ℝ} (hα : 0 < α) :
    Monotone (fun t : ℝ ↦ (1 / α) * TauCeti.projClosedBall (0 : ℝ) α t) := by
  have heq (t : ℝ) : (1 / α) * TauCeti.projClosedBall (0 : ℝ) α t = max (-1) (min 1 (t / α)) := by
    rw [projClosedBall_real_eq hα]; split_ifs with ht h0
    · rw [min_eq_right ((div_le_iff₀ hα).mpr (by linarith [(abs_le.mp ht).2])),
        max_eq_right ((le_div_iff₀ hα).mpr (by linarith [(abs_le.mp ht).1]))]
    · rw [min_eq_left ((one_lt_div hα).mpr (by linarith [not_le.mp ht, abs_of_nonneg h0])).le]
      norm_num
    · have hlt : t / α < -1 :=
        (div_lt_iff₀ hα).mpr (by linarith [not_le.mp ht, abs_of_neg (not_le.mp h0)])
      rw [min_eq_right (by linarith : t / α ≤ 1), max_eq_left hlt.le]
  intro x y hxy
  simpa only [heq] using
    max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right hxy hα.le))
private lemma convexOn_huberLoss {α : ℝ} (hα : 0 < α) :
    ConvexOn ℝ univ (VariationalAnalysis.huberLoss α) :=
  Monotone.convexOn_univ_of_deriv (fun t ↦ (hasDerivAt_huberLoss hα t).differentiableAt)
    ((funext fun t ↦ (hasDerivAt_huberLoss hα t).deriv) ▸ monotone_projClosedBall_div hα)
private lemma monotoneOn_huberLoss_nonneg {α : ℝ} (hα : 0 < α) :
    MonotoneOn (VariationalAnalysis.huberLoss α) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_huberLoss hα t).differentiableAt.continuousAt).continuousOn
    (fun t _ ↦ (hasDerivAt_huberLoss hα t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [interior_Ici, mem_Ioi] at ht
  rw [(hasDerivAt_huberLoss hα t).deriv, projClosedBall_real_eq hα]
  split_ifs with h1 h2 <;> [exact div_nonneg ht.le hα.le; exact zero_le_one; exact absurd ht.le h2]
private lemma hasFDerivAt_norm_of_ne_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {v : V} (hv : v ≠ 0) :
    HasFDerivAt (fun w : V ↦ ‖w‖) (innerSL ℝ (‖v‖⁻¹ • v)) v := by
  have hsq := (Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))).comp_hasFDerivAt v
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  rw [show ((fun x ↦ Real.sqrt x) ∘ fun w : V ↦ ‖w‖ ^ 2) = fun w ↦ ‖w‖ from
    funext fun w ↦ Real.sqrt_sq (norm_nonneg w), Real.sqrt_sq (norm_nonneg v)] at hsq
  refine hsq.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
    real_inner_smul_left]
  rw [nsmul_eq_mul, Nat.cast_ofNat]; field_simp [norm_ne_zero_iff.mpr hv]
private lemma hasLipschitzGrad_huber_norm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {α : ℝ} (hα : 0 < α) :
    TauCeti.HasLipschitzGrad (1 / α) (fun v : V ↦ VariationalAnalysis.huberLoss α ‖v‖)
      (fun v : V ↦ (1 / α) • TauCeti.projClosedBall (0 : V) α v) := by
  refine ⟨by positivity, fun v ↦ ?_, fun x y ↦ ?_⟩
  · by_cases hlt : ‖v‖ < α
    · have hev : (fun w : V ↦ VariationalAnalysis.huberLoss α ‖w‖) =ᶠ[𝓝 v]
          fun w : V ↦ (1 / (2 * α)) * ‖w‖ ^ 2 :=
        eventually_of_mem (Metric.ball_mem_nhds v (sub_pos.mpr hlt)) fun w hw ↦ by
          have habs : |‖w‖| ≤ α := by
            rw [abs_of_nonneg (norm_nonneg w)]
            linarith [norm_sub_norm_le w v, Metric.mem_ball.mp hw, dist_eq_norm w v]
          dsimp only; rw [VariationalAnalysis.huberLoss_of_abs_le habs]; ring
      refine (((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_smul
        (1 / (2 * α))).congr_of_eventuallyEq hev).congr_fderiv ?_
      ext u; dsimp only
      rw [TauCeti.projClosedBall_of_norm_sub_le (c := (0 : V)) (by simpa using hlt.le)]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
        real_inner_smul_left]
      rw [nsmul_eq_mul, Nat.cast_ofNat]; ring
    · have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (hα.trans_le (not_lt.mp hlt)).ne'
      refine ((hasDerivAt_huberLoss hα ‖v‖).comp_hasFDerivAt v
        (hasFDerivAt_norm_of_ne_zero hv0)).congr_fderiv ?_
      ext u; dsimp only
      simp only [TauCeti.projClosedBall_def, sub_zero, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg v), zero_add, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        innerSL_apply_apply, real_inner_smul_left]
      split_ifs <;> [skip; rw [real_inner_smul_left]] <;>
        field_simp [hα.ne', norm_ne_zero_iff.mpr hv0]
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (TauCeti.norm_projClosedBall_sub_projClosedBall_le (0 : V) hα.le x y) (by positivity)
private def piLpCoordCLM {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (i : ι) : PiLp 2 (fun _ : ι ↦ V) →L[ℝ] V where
  toFun u := u i; map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 (fun _ : ι ↦ V) i
private lemma hasLipschitzGrad_sum_piLp {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {L : ℝ} (hL : 0 ≤ L) {f : ι → V → ℝ} {g : ι → V → V}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f i) (g i)) :
    TauCeti.HasLipschitzGrad L (fun u : PiLp 2 (fun _ : ι ↦ V) ↦ ∑ i : ι, f i (u i))
      (fun u ↦ WithLp.toLp 2 fun i ↦ g i (u i)) := by
  refine ⟨hL, fun u ↦ ?_, fun u v ↦ ?_⟩
  · have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
      ((hf i).hasFDerivAt (u i)).comp u (piLpCoordCLM i).hasFDerivAt
    rw [show (fun w : PiLp 2 (fun _ : ι ↦ V) ↦ ∑ i : ι, f i (w i)) =
        ∑ i : ι, fun w : PiLp 2 (fun _ : ι ↦ V) ↦ f i (w i) by ext w; simp]
    exact hsum.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
      simp [innerSL_apply_apply, PiLp.inner_apply]; rfl)
  · rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _)), mul_pow,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) ((hf i).lipschitz (u i) (v i)) 2
private lemma hasLipschitzGrad_comp_clm {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {L C : ℝ} {f : F → ℝ} {g : F → F}
    (hf : TauCeti.HasLipschitzGrad L f g) (A : E →L[ℝ] F) (hA : ‖A‖ ≤ C) :
    TauCeti.HasLipschitzGrad (C ^ 2 * L) (f ∘ A) (fun x ↦ A.adjoint (g (A x))) := by
  have hL := hf.nonneg
  refine ⟨mul_nonneg (sq_nonneg C) hL, fun x ↦ ((hf.hasFDerivAt (A x)).comp x
    A.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp [innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left]), fun x y ↦ ?_⟩
  have h1 : ‖g (A x) - g (A y)‖ ≤ L * (‖A‖ * ‖x - y‖) := (hf.lipschitz _ _).trans
    (by rw [← map_sub]; exact mul_le_mul_of_nonneg_left (A.le_opNorm _) hL)
  have h2 : ‖A.adjoint (g (A x)) - A.adjoint (g (A y))‖ ≤ ‖A‖ * (L * (‖A‖ * ‖x - y‖)) := by
    rw [← map_sub]; refine (A.adjoint.le_opNorm _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]; exact mul_le_mul_of_nonneg_left h1 (norm_nonneg A)
  nlinarith [norm_nonneg A, pow_le_pow_left₀ (norm_nonneg A) hA 2,
    mul_nonneg hL (norm_nonneg (x - y))]
end Huber

/-! ### Complex Isotropic Total Variation and Huber-TV Image Prior -/
section ComplexHuberTV
/-- Discrete horizontal forward difference with Neumann boundary. -/
@[expose] def imgDiffH {H W : ℕ} (x : Matrix (Fin H) (Fin W) ℂ) (h : Fin H) (w : Fin W) : ℂ :=
  x h w - if hw : w.val + 1 < W then x h ⟨w.val + 1, hw⟩ else x h w
theorem imgDiffH_def {H W : ℕ} (x : Matrix (Fin H) (Fin W) ℂ) (h : Fin H) (w : Fin W) :
    imgDiffH x h w = x h w - if hw : w.val + 1 < W then x h ⟨w.val + 1, hw⟩ else x h w := rfl
/-- Discrete vertical forward difference with Neumann boundary. -/
@[expose] def imgDiffV {H W : ℕ} (x : Matrix (Fin H) (Fin W) ℂ) (h : Fin H) (w : Fin W) : ℂ :=
  x h w - if hh : h.val + 1 < H then x ⟨h.val + 1, hh⟩ w else x h w
theorem imgDiffV_def {H W : ℕ} (x : Matrix (Fin H) (Fin W) ℂ) (h : Fin H) (w : Fin W) :
    imgDiffV x h w = x h w - if hh : h.val + 1 < H then x ⟨h.val + 1, hh⟩ w else x h w := rfl
/-- Isotropic finite-difference magnitude $\sqrt{|D_h x|^2 + |D_v x|^2}$ at pixel `(h, w)`. -/
@[expose] noncomputable def imgDiffNorm {H W : ℕ} (x : Matrix (Fin H) (Fin W) ℂ) (h : Fin H)
    (w : Fin W) : ℝ := Real.sqrt (‖imgDiffH x h w‖ ^ 2 + ‖imgDiffV x h w‖ ^ 2)
theorem imgDiffNorm_def {H W : ℕ} (x : Matrix (Fin H) (Fin W) ℂ) (h : Fin H) (w : Fin W) :
    imgDiffNorm x h w = Real.sqrt (‖imgDiffH x h w‖ ^ 2 + ‖imgDiffV x h w‖ ^ 2) := rfl
/-- Complex isotropic total variation $\mathrm{TV}(x)$. -/
@[expose] noncomputable def complexTV {H W : ℕ} (x : Matrix (Fin H) (Fin W) ℂ) : ℝ :=
  ∑ h : Fin H, ∑ w : Fin W, imgDiffNorm x h w
theorem complexTV_def {H W : ℕ} (x : Matrix (Fin H) (Fin W) ℂ) :
    complexTV x = ∑ h : Fin H, ∑ w : Fin W, imgDiffNorm x h w := rfl
/-- Smoothed complex isotropic Huber-TV prior $\mathrm{TV}_\alpha(x)$ (`eq:huber-tv`). -/
@[expose] noncomputable def complexHuberTV {H W : ℕ} (α : ℝ)
    (x : Matrix (Fin H) (Fin W) ℂ) : ℝ :=
  ∑ h : Fin H, ∑ w : Fin W, VariationalAnalysis.huberLoss α (imgDiffNorm x h w)
theorem complexHuberTV_def {H W : ℕ} (α : ℝ) (x : Matrix (Fin H) (Fin W) ℂ) :
    complexHuberTV α x =
      ∑ h : Fin H, ∑ w : Fin W, VariationalAnalysis.huberLoss α (imgDiffNorm x h w) :=
  rfl
theorem imgDiffNorm_nonneg {H W : ℕ} (x : Matrix (Fin H) (Fin W) ℂ) (h : Fin H) (w : Fin W) :
    0 ≤ imgDiffNorm x h w := Real.sqrt_nonneg _
theorem complexHuberTV_nonneg {H W : ℕ} {α : ℝ} (hα : 0 < α) (x : Matrix (Fin H) (Fin W) ℂ) :
    0 ≤ complexHuberTV α x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ huberLoss_nonneg hα _
theorem complexTV_sub_complexHuberTV_le {H W : ℕ} {α : ℝ} (hα : 0 < α)
    (x : Matrix (Fin H) (Fin W) ℂ) :
    0 ≤ complexTV x - complexHuberTV α x ∧
      complexTV x - complexHuberTV α x ≤ (H * W : ℝ) * (α / 2) := by
  rw [complexTV, complexHuberTV, ← Finset.sum_sub_distrib]; simp_rw [← Finset.sum_sub_distrib]
  have hpx (h : Fin H) (w : Fin W) :
      0 ≤ imgDiffNorm x h w - VariationalAnalysis.huberLoss α (imgDiffNorm x h w) ∧
        imgDiffNorm x h w - VariationalAnalysis.huberLoss α (imgDiffNorm x h w) ≤ α / 2 := by
    simpa [abs_of_nonneg (imgDiffNorm_nonneg x h w)] using
      abs_sub_huberLoss_le hα (imgDiffNorm x h w)
  exact ⟨Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun w _ ↦ (hpx h w).1,
    (Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun w _ ↦ (hpx h w).2).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul]; ring)⟩
theorem complexHuberTV_phase_invariant {H W : ℕ} (α : ℝ) {c : ℂ} (hc : ‖c‖ = 1)
    (x : Matrix (Fin H) (Fin W) ℂ) : complexHuberTV α (c • x) = complexHuberTV α x := by
  have hH (h : Fin H) (w : Fin W) : imgDiffH (c • x) h w = c * imgDiffH x h w := by
    simp only [imgDiffH, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring
  have hV (h : Fin H) (w : Fin W) : imgDiffV (c • x) h w = c * imgDiffV x h w := by
    simp only [imgDiffV, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring
  simp only [complexHuberTV, imgDiffNorm, hH, hV, norm_mul, hc, one_mul]
private noncomputable def imgDiffPixLM (H W : ℕ) (h : Fin H) (w : Fin W) :
    Matrix (Fin H) (Fin W) ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun x := !₂[(imgDiffH x h w).re, (imgDiffH x h w).im, (imgDiffV x h w).re, (imgDiffV x h w).im]
  map_add' x y := by
    ext i; fin_cases i <;> simp [imgDiffH, imgDiffV] <;> split_ifs <;> simp <;> ring
  map_smul' r x := by
    ext i; fin_cases i <;> simp [imgDiffH, imgDiffV] <;> split_ifs <;> simp <;> ring
private lemma norm_imgDiffPixLM {H W : ℕ} (h : Fin H) (w : Fin W)
    (x : Matrix (Fin H) (Fin W) ℂ) : ‖imgDiffPixLM H W h w x‖ = imgDiffNorm x h w := by
  rw [EuclideanSpace.norm_eq, imgDiffNorm]; congr 1
  simp only [imgDiffPixLM, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]; ring
theorem convexOn_complexHuberTV {H W : ℕ} {α : ℝ} (hα : 0 < α) :
    ConvexOn ℝ univ (complexHuberTV (H := H) (W := W) α) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [complexHuberTV, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun w _ ↦ ?_
  have hnorm : imgDiffNorm (a • x + b • y) h w ≤ a * imgDiffNorm x h w + b * imgDiffNorm y h w := by
    rw [← norm_imgDiffPixLM, map_add, map_smul, map_smul]
    exact (norm_add_le _ _).trans_eq (by
      simp [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, norm_imgDiffPixLM])
  exact (monotoneOn_huberLoss_nonneg hα (imgDiffNorm_nonneg _ h w) (add_nonneg
    (mul_nonneg ha (imgDiffNorm_nonneg _ h w)) (mul_nonneg hb (imgDiffNorm_nonneg _ h w)))
    hnorm).trans ((convexOn_huberLoss hα).2 (mem_univ _) (mem_univ _) ha hb hab)
/-- Frobenius real Euclidean space $\mathbb{R}^{(H \times W) \oplus (H \times W)}$. -/
abbrev ImgEuclidean (H W : ℕ) : Type := EuclideanSpace ℝ ((Fin H × Fin W) ⊕ (Fin H × Fin W))
/-- Real-linear topological equivalence between `Matrix (Fin H) (Fin W) ℂ` and
`ImgEuclidean H W`. -/
@[expose] noncomputable def imgRealEquiv (H W : ℕ) :
    Matrix (Fin H) (Fin W) ℂ ≃L[ℝ] ImgEuclidean H W :=
  (LinearEquiv.toContinuousLinearEquiv
    ({ toFun := Function.uncurry, invFun := Function.curry, left_inv := fun _ ↦ rfl,
       right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : Matrix (Fin H) (Fin W) ℂ ≃ₗ[ℝ] (Fin H × Fin W → ℂ))).trans
    (TauCeti.complexToRealEuclidean (Fin H × Fin W))
theorem imgRealEquiv_symm_apply {H W : ℕ} (u : ImgEuclidean H W) (h : Fin H) (w : Fin W) :
    (imgRealEquiv H W).symm u h w =
      (u (Sum.inl (h, w)) : ℂ) + (u (Sum.inr (h, w)) : ℂ) * Complex.I := by
  simp only [imgRealEquiv]; exact TauCeti.complexToRealEuclidean_symm_apply _ u (h, w)
private lemma norm_sq_imgRealEquiv {H W : ℕ} (x : Matrix (Fin H) (Fin W) ℂ) :
    ‖imgRealEquiv H W x‖ ^ 2 = ∑ h : Fin H, ∑ w : Fin W, ‖x h w‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  simp only [imgRealEquiv, ContinuousLinearEquiv.trans_apply, TauCeti.complexToRealEuclidean_apply,
    Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  change (x h w).re ^ 2 + (x h w).im ^ 2 = ‖x h w‖ ^ 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
private lemma sum_forwardDiff_sq_le {N : ℕ} (f : Fin N → ℂ) :
    ∑ i : Fin N, ‖f i - if hi : i.val + 1 < N then f ⟨i.val + 1, hi⟩ else f i‖ ^ 2 ≤
      4 * ∑ i : Fin N, ‖f i‖ ^ 2 := by
  cases N with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc,
      dite_eq_right_iff.mpr (fun h ↦ absurd h (by simp : ¬((Fin.last n).val + 1 < n + 1))),
      sub_self, norm_zero, zero_pow two_ne_zero, add_zero]
    have hsub : ∑ i : Fin n, ‖f i.castSucc - if hi : i.castSucc.val + 1 < n + 1 then
          f ⟨i.castSucc.val + 1, hi⟩ else f i.castSucc‖ ^ 2 ≤
        2 * ∑ i : Fin n, ‖f i.castSucc‖ ^ 2 + 2 * ∑ i : Fin n, ‖f i.succ‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        split_ifs with hi'
        · have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f i.castSucc) (f i.succ)) 2
          change ‖f i.castSucc - f i.succ‖ ^ 2 ≤ 2 * ‖f i.castSucc‖ ^ 2 + 2 * ‖f i.succ‖ ^ 2
          nlinarith [sq_nonneg (‖f i.castSucc‖ - ‖f i.succ‖)]
        · exact absurd (Nat.succ_lt_succ i.isLt) hi'
    linarith [hsub,
      (Fin.sum_univ_castSucc (fun i ↦ ‖f i‖ ^ 2)).symm ▸
        le_add_of_nonneg_right (sq_nonneg ‖f (Fin.last n)‖),
      (Fin.sum_univ_succ (fun i ↦ ‖f i‖ ^ 2)).symm ▸ le_add_of_nonneg_left (sq_nonneg ‖f 0‖)]
private noncomputable def discreteGradCLM (H W : ℕ) :
    ImgEuclidean H W →L[ℝ] PiLp 2 (fun _ : Fin H × Fin W ↦ EuclideanSpace ℝ (Fin 4)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun p : Fin H × Fin W ↦
        imgDiffPixLM H W p.1 p.2 ((imgRealEquiv H W).symm u)
      map_add' := fun u v ↦ by ext ⟨h, w⟩ i; simp [PiLp.add_apply]
      map_smul' := fun r u ↦ by ext ⟨h, w⟩ i; simp [PiLp.smul_apply] }
private lemma opNorm_discreteGradCLM_le (H W : ℕ) : ‖discreteGradCLM H W‖ ≤ Real.sqrt 8 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 8) fun u ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 8) (norm_nonneg u)), mul_pow,
    Real.sq_sqrt (by positivity), PiLp.norm_sq_eq_of_L2]
  set x := (imgRealEquiv H W).symm u
  rw [show u = imgRealEquiv H W x from ((imgRealEquiv H W).apply_symm_apply u).symm,
    norm_sq_imgRealEquiv, Fintype.sum_prod_type]
  have hsum : ∑ h : Fin H, ∑ w : Fin W, ‖discreteGradCLM H W (imgRealEquiv H W x) (h, w)‖ ^ 2 =
      ∑ h : Fin H, ∑ w : Fin W, ‖imgDiffH x h w‖ ^ 2 +
        ∑ w : Fin W, ∑ h : Fin H, ‖imgDiffV x h w‖ ^ 2 := by
    rw [Finset.sum_comm (f := fun w h ↦ ‖imgDiffV x h w‖ ^ 2), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun w _ ↦ by
      change ‖imgDiffPixLM H W h w ((imgRealEquiv H W).symm (imgRealEquiv H W x))‖ ^ 2 = _
      rw [(imgRealEquiv H W).symm_apply_apply, norm_imgDiffPixLM, imgDiffNorm,
        Real.sq_sqrt (by positivity)]
  have hH : ∑ h : Fin H, ∑ w : Fin W, ‖imgDiffH x h w‖ ^ 2 ≤
      4 * ∑ h : Fin H, ∑ w : Fin W, ‖x h w‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun h _ ↦ sum_forwardDiff_sq_le (x h)
  have hV : ∑ w : Fin W, ∑ h : Fin H, ‖imgDiffV x h w‖ ^ 2 ≤
      4 * ∑ h : Fin H, ∑ w : Fin W, ‖x h w‖ ^ 2 := by
    rw [Finset.sum_comm (f := fun h w ↦ ‖x h w‖ ^ 2), Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ ↦ sum_forwardDiff_sq_le (fun h ↦ x h w)
  linarith
/-- Explicit gradient field, `(8 / α)`-Lipschitz gradient, and log-concave Huber-TV prior. -/
noncomputable def complexHuberTVGrad {H W : ℕ} (α : ℝ) (u : ImgEuclidean H W) :
    ImgEuclidean H W :=
  (discreteGradCLM H W).adjoint (WithLp.toLp 2 fun p : Fin H × Fin W ↦
    (1 / α) • TauCeti.projClosedBall (0 : EuclideanSpace ℝ (Fin 4)) α (discreteGradCLM H W u p))
theorem hasLipschitzGrad_complexHuberTV {H W : ℕ} {α : ℝ} (hα : 0 < α) :
    TauCeti.HasLipschitzGrad (8 / α)
      (fun u : ImgEuclidean H W ↦ complexHuberTV α ((imgRealEquiv H W).symm u))
      (complexHuberTVGrad α) := by
  have hcomp := hasLipschitzGrad_comp_clm (hasLipschitzGrad_sum_piLp (ι := Fin H × Fin W)
    (by positivity) fun _ ↦ hasLipschitzGrad_huber_norm hα) (discreteGradCLM H W)
    (opNorm_discreteGradCLM_le H W)
  rw [show (Real.sqrt 8) ^ 2 * (1 / α) = 8 / α by rw [Real.sq_sqrt (by positivity)]; ring] at hcomp
  have heq : (fun u : ImgEuclidean H W ↦ complexHuberTV α ((imgRealEquiv H W).symm u)) =
      (fun z ↦ ∑ p : Fin H × Fin W, VariationalAnalysis.huberLoss α ‖z p‖) ∘
        discreteGradCLM H W := funext fun u ↦ by
    simp only [Function.comp_apply, complexHuberTV, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun w _ ↦
      congrArg (VariationalAnalysis.huberLoss α)
        (norm_imgDiffPixLM h w ((imgRealEquiv H W).symm u)).symm
  rwa [heq]
theorem logConcave_huberTV_prior {H W : ℕ} {lam α : ℝ} (hlam : 0 ≤ lam) (hα : 0 < α) :
    TauCeti.LogConcave fun x : Matrix (Fin H) (Fin W) ℂ ↦
      ENNReal.ofReal (Real.exp (-lam * complexHuberTV α x)) := by
  rw [TauCeti.logConcave_ofReal_exp_iff]
  convert ((convexOn_complexHuberTV (H := H) (W := W) hα).neg).smul hlam using 2 with x
  simp [smul_eq_mul]
end ComplexHuberTV

/-! ### Position Log-Barrier Prior and Compiled Erratum Disproofs -/
section LogBarrier
/-- Smooth real log-barrier $-\log(1 - s_1) - \log(1 + s_1) - \log(1 - s_2) - \log(1 + s_2)$
on $(-1, 1)^2$. -/
@[expose] noncomputable def logBarrier2DReal (s : ℝ × ℝ) : ℝ :=
  (-Real.log (1 - s.1) - Real.log (1 + s.1)) + (-Real.log (1 - s.2) - Real.log (1 + s.2))
theorem logBarrier2DReal_def (s : ℝ × ℝ) :
    logBarrier2DReal s =
      (-Real.log (1 - s.1) - Real.log (1 + s.1)) +
        (-Real.log (1 - s.2) - Real.log (1 + s.2)) :=
  rfl
/-- Extended-real 1D log-barrier equal to $-\log(1 - t) - \log(1 + t)$ on $(-1, 1)$ and $+\infty$
outside. -/
@[expose] noncomputable def logBarrier1D (t : ℝ) : EReal :=
  if |t| < 1 then ((-Real.log (1 - t) - Real.log (1 + t) : ℝ) : EReal) else ⊤
theorem logBarrier1D_def (t : ℝ) :
    logBarrier1D t =
      if |t| < 1 then ((-Real.log (1 - t) - Real.log (1 + t) : ℝ) : EReal) else ⊤ :=
  rfl
/-- Extended-real 2D separable log-barrier on $(-1, 1)^2$. -/
@[expose] noncomputable def logBarrier2D (s : ℝ × ℝ) : EReal := logBarrier1D s.1 + logBarrier1D s.2
theorem logBarrier2D_def (s : ℝ × ℝ) :
    logBarrier2D s = logBarrier1D s.1 + logBarrier1D s.2 :=
  rfl

private lemma neg_log_sub_neg_log_add_eq {t : ℝ} (ht : |t| < 1) :
    -Real.log (1 - t) - Real.log (1 + t) = -Real.log (1 - t ^ 2) := by
  have ⟨h1, h2⟩ := abs_lt.mp ht
  rw [show (1 - t ^ 2 : ℝ) = (1 - t) * (1 + t) by ring,
    Real.log_mul (sub_pos.mpr h2).ne' (by linarith : 0 < 1 + t).ne']; ring
theorem logBarrier1D_nonneg (t : ℝ) : 0 ≤ logBarrier1D t := by
  rw [logBarrier1D]; split_ifs with ht
  · rw [EReal.coe_nonneg, neg_log_sub_neg_log_add_eq ht, neg_nonneg]
    exact Real.log_nonpos (by nlinarith [sq_abs t, abs_lt.mp ht]) (by linarith [sq_nonneg t])
  · exact le_top
theorem logBarrier2D_nonneg (s : ℝ × ℝ) : 0 ≤ logBarrier2D s :=
  add_nonneg (logBarrier1D_nonneg s.1) (logBarrier1D_nonneg s.2)
theorem logBarrier1D_ne_bot (t : ℝ) : logBarrier1D t ≠ ⊥ := fun hb ↦
  absurd (hb ▸ logBarrier1D_nonneg t) (by decide)
theorem logBarrier2D_ne_bot (s : ℝ × ℝ) : logBarrier2D s ≠ ⊥ := fun hb ↦
  absurd (hb ▸ logBarrier2D_nonneg s) (by decide)
theorem logBarrier1D_lt_top_iff {t : ℝ} : logBarrier1D t < ⊤ ↔ |t| < 1 := by
  rw [logBarrier1D]; split_ifs with ht <;> [exact iff_of_true (EReal.coe_lt_top _) ht; simp [ht]]
theorem logBarrier2D_lt_top_iff {s : ℝ × ℝ} :
    logBarrier2D s < ⊤ ↔ s.1 ∈ Ioo (-1 : ℝ) 1 ∧ s.2 ∈ Ioo (-1 : ℝ) 1 := by
  rw [logBarrier2D, mem_Ioo, mem_Ioo, ← abs_lt, ← abs_lt, ← logBarrier1D_lt_top_iff,
    ← logBarrier1D_lt_top_iff, lt_top_iff_ne_top, lt_top_iff_ne_top, lt_top_iff_ne_top, ne_eq,
    EReal.add_eq_top_iff]
  simp [logBarrier1D_ne_bot, not_or]
private lemma logBarrier2D_eq_ite (s : ℝ × ℝ) :
    logBarrier2D s = if s ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 then
      (logBarrier2DReal s : EReal) else ⊤ := by
  split_ifs with hs
  · rw [logBarrier2D, logBarrier1D, logBarrier1D,
      ite_eq_left_iff.mpr fun h ↦ absurd (abs_lt.mpr hs.1) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (abs_lt.mpr hs.2) h, ← EReal.coe_add, logBarrier2DReal]
  · exact le_antisymm le_top (not_lt.mp fun hlt ↦ hs (logBarrier2D_lt_top_iff.mp hlt))
@[simp] theorem logBarrier1D_zero : logBarrier1D 0 = 0 := by simp [logBarrier1D]
@[simp] theorem logBarrier2D_zero : logBarrier2D (0, 0) = 0 := by simp [logBarrier2D]
theorem logBarrier2D_isProper : TauCeti.IsProper logBarrier2D :=
  TauCeti.isProper_iff.mpr ⟨logBarrier2D_ne_bot, (0, 0), by simp⟩

private lemma eq_empty_of_nonneg_le_bot {α : Type*} {f : α → EReal} (hf : ∀ x, 0 ≤ f x) :
    {x | f x ≤ ⊥} = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx ↦ absurd ((hf x).trans hx) (by decide)
private lemma logBarrier2D_le_coe_iff {s : ℝ × ℝ} {r : ℝ} :
    logBarrier2D s ≤ (r : EReal) ↔ Real.exp (-r) ≤ (1 - s.1 ^ 2) * (1 - s.2 ^ 2) ∧
      s.1 ∈ Icc (-1 : ℝ) 1 ∧ s.2 ∈ Icc (-1 : ℝ) 1 := by
  have hof {h1 : s.1 ∈ Ioo (-1 : ℝ) 1} {h2 : s.2 ∈ Ioo (-1 : ℝ) 1} :
      logBarrier2D s = ((-Real.log (1 - s.1 ^ 2) - Real.log (1 - s.2 ^ 2) : ℝ) : EReal) := by
    rw [logBarrier2D_eq_ite, ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h, logBarrier2DReal,
      neg_log_sub_neg_log_add_eq (abs_lt.mpr h1), neg_log_sub_neg_log_add_eq (abs_lt.mpr h2),
      ← sub_eq_add_neg]
  constructor
  · intro hs
    obtain ⟨h1, h2⟩ := logBarrier2D_lt_top_iff.mp (lt_of_le_of_lt hs (EReal.coe_lt_top r))
    have h1p : 0 < 1 - s.1 ^ 2 := by nlinarith [h1.1, h1.2]
    have h2p : 0 < 1 - s.2 ^ 2 := by nlinarith [h2.1, h2.2]
    rw [hof (h1 := h1) (h2 := h2), EReal.coe_le_coe_iff] at hs
    rw [← Real.le_log_iff_exp_le (mul_pos h1p h2p), Real.log_mul h1p.ne' h2p.ne']
    exact ⟨by linarith, ⟨h1.1.le, h1.2.le⟩, ⟨h2.1.le, h2.2.le⟩⟩
  · rintro ⟨hprod, hs1, hs2⟩
    have hpos : 0 < (1 - s.1 ^ 2) * (1 - s.2 ^ 2) := (Real.exp_pos (-r)).trans_le hprod
    have h1p : 0 < 1 - s.1 ^ 2 := pos_of_mul_pos_left hpos (by nlinarith [hs2.1, hs2.2])
    have h2p : 0 < 1 - s.2 ^ 2 := pos_of_mul_pos_right hpos (by nlinarith [hs1.1, hs1.2])
    rw [hof (h1 := ⟨by nlinarith, by nlinarith⟩) (h2 := ⟨by nlinarith, by nlinarith⟩),
      EReal.coe_le_coe_iff]
    linarith [(Real.le_log_iff_exp_le hpos).mpr hprod, Real.log_mul h1p.ne' h2p.ne']
private lemma isClosed_sublevel_logBarrier2D (a : EReal) :
    IsClosed {s : ℝ × ℝ | logBarrier2D s ≤ a} := by
  induction a using EReal.rec with
  | bot => rw [eq_empty_of_nonneg_le_bot logBarrier2D_nonneg]; exact isClosed_empty
  | top => simp
  | coe r =>
    rw [show {s : ℝ × ℝ | logBarrier2D s ≤ (r : EReal)} = {s : ℝ × ℝ | Real.exp (-r) ≤
        (1 - s.1 ^ 2) * (1 - s.2 ^ 2)} ∩ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) from
      by ext s; simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, logBarrier2D_le_coe_iff]]
    exact (isClosed_Ici.preimage ((continuous_const.sub (continuous_fst.pow 2)).mul
      (continuous_const.sub (continuous_snd.pow 2)))).inter (isClosed_Icc.prod isClosed_Icc)
theorem lowerSemicontinuous_logBarrier2D : LowerSemicontinuous logBarrier2D :=
  lowerSemicontinuous_iff_isClosed_preimage.mpr isClosed_sublevel_logBarrier2D
theorem isCompact_sublevel_logBarrier2D (α : EReal) (hα : α < ⊤) :
    IsCompact {s : ℝ × ℝ | logBarrier2D s ≤ α} := by
  induction α using EReal.rec with
  | bot => rw [eq_empty_of_nonneg_le_bot logBarrier2D_nonneg]; exact isCompact_empty
  | top => exact absurd hα (lt_irrefl _)
  | coe r =>
    exact ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod isCompact_Icc).of_isClosed_subset
      (isClosed_sublevel_logBarrier2D (r : EReal)) fun s hs ↦ (logBarrier2D_le_coe_iff.mp hs).2
private lemma convexOn_logBarrier2DReal :
    ConvexOn ℝ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) logBarrier2DReal := by
  have hnl := _root_.strictConcaveOn_log_Ioi.concaveOn.neg
  have h1 {x y a b : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hy : y ∈ Ioo (-1 : ℝ) 1)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      -Real.log (1 - (a * x + b * y)) - Real.log (1 + (a * x + b * y)) ≤
        a * (-Real.log (1 - x) - Real.log (1 + x)) +
          b * (-Real.log (1 - y) - Real.log (1 + y)) := by
    have hm := hnl.2 (sub_pos.mpr hx.2) (sub_pos.mpr hy.2) ha hb hab
    have hp := hnl.2 (by linarith [hx.1] : 0 < 1 + x) (by linarith [hy.1] : 0 < 1 + y) ha hb hab
    simp only [Pi.neg_apply, smul_eq_mul,
      show a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) by linear_combination hab,
      show a * (1 + x) + b * (1 + y) = 1 + (a * x + b * y) by linear_combination hab] at hm hp
    linarith
  refine ⟨(convex_Ioo (-1 : ℝ) 1).prod (convex_Ioo (-1 : ℝ) 1), fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [logBarrier2DReal, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  linarith [h1 hx.1 hy.1 ha hb hab, h1 hx.2 hy.2 ha hb hab]
theorem convex_epigraph_logBarrier2D : Convex ℝ {p : (ℝ × ℝ) × ℝ | logBarrier2D p.1 ≤ p.2} := by
  classical
  convert TauCeti.convexOn_iff_convex_epigraph_ite.mp convexOn_logBarrier2DReal using 3
  simp only [logBarrier2D_eq_ite]
/-- Repaired affine position rescaling $T(r) = \left(\frac{r_1 - H/2}{H + 2l},
\frac{r_2 - W/2}{W + 2l}\right)$ mapping `[-l, H + l] × [-l, W + l]` into `[-1/2, 1/2]²`. -/
@[expose] noncomputable def posTransform (H W : ℕ) (l : ℝ) (r : ℝ × ℝ) : ℝ × ℝ :=
  ((r.1 - (H : ℝ) / 2) / ((H : ℝ) + 2 * l), (r.2 - (W : ℝ) / 2) / ((W : ℝ) + 2 * l))
theorem posTransform_def (H W : ℕ) (l : ℝ) (r : ℝ × ℝ) :
    posTransform H W l r =
      ((r.1 - (H : ℝ) / 2) / ((H : ℝ) + 2 * l), (r.2 - (W : ℝ) / 2) / ((W : ℝ) + 2 * l)) :=
  rfl
@[simp, grind =] theorem posTransform_fst (H W : ℕ) (l : ℝ) (r : ℝ × ℝ) :
    (posTransform H W l r).1 = (r.1 - (H : ℝ) / 2) / ((H : ℝ) + 2 * l) := by rfl
@[simp, grind =] theorem posTransform_snd (H W : ℕ) (l : ℝ) (r : ℝ × ℝ) :
    (posTransform H W l r).2 = (r.2 - (W : ℝ) / 2) / ((W : ℝ) + 2 * l) := by rfl
theorem posTransform_mem_half_box {H W : ℕ} {l : ℝ} (hl : 0 < l) {r : ℝ × ℝ}
    (hr : r ∈ Icc (-l) ((H : ℝ) + l) ×ˢ Icc (-l) ((W : ℝ) + l)) :
    posTransform H W l r ∈ Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2) := by
  have h1 : 0 < (H : ℝ) + 2 * l := by positivity
  have h2 : 0 < (W : ℝ) + 2 * l := by positivity
  exact ⟨⟨(le_div_iff₀ h1).mpr (by linarith [hr.1.1]), (div_le_iff₀ h1).mpr (by linarith [hr.1.2])⟩,
    ⟨(le_div_iff₀ h2).mpr (by linarith [hr.2.1]), (div_le_iff₀ h2).mpr (by linarith [hr.2.2])⟩⟩
theorem posTransform_mem_half_box_of_mem_shiftDomain {H W : ℕ} {l : ℝ} (hl : 0 < l)
    {r : ℝ × ℝ} (hr : r ∈ shiftDomain H W) :
    posTransform H W l r ∈ Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2) ∧
      posTransform H W l r ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
  rw [mem_shiftDomain_iff] at hr
  have hb := posTransform_mem_half_box (H := H) (W := W) hl
    ⟨⟨by linarith [hr.1], by linarith [hr.2.1]⟩, ⟨by linarith [hr.2.2.1], by linarith [hr.2.2.2]⟩⟩
  exact ⟨hb, ⟨⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩,
    ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩⟩
private lemma posTransform_affineCombo (H W : ℕ) (l : ℝ) {r₁ r₂ : ℝ × ℝ} {a b : ℝ}
    (hab : a + b = 1) : posTransform H W l (a • r₁ + b • r₂) =
      a • posTransform H W l r₁ + b • posTransform H W l r₂ := by
  ext <;> simp only [posTransform_fst, posTransform_snd, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination ((H : ℝ) / 2 / ((H : ℝ) + 2 * l)) * hab
  · linear_combination ((W : ℝ) / 2 / ((W : ℝ) + 2 * l)) * hab
/-- Open domain `posTransform H W l ⁻¹' ((-1, 1) × (-1, 1))` of the position log-barrier. -/
@[expose] noncomputable def posBox (H W : ℕ) (l : ℝ) : Set (ℝ × ℝ) :=
  posTransform H W l ⁻¹' (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)
private lemma convex_posBox (H W : ℕ) (l : ℝ) : Convex ℝ (posBox H W l) := fun _ hr₁ _ hr₂ _ _
    ha hb hab ↦ by
  change posTransform H W l (_ • _ + _ • _) ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  rw [posTransform_affineCombo H W l hab]
  exact ((convex_Ioo (-1 : ℝ) 1).prod (convex_Ioo (-1 : ℝ) 1)) hr₁ hr₂ ha hb hab
/-- Scaled single-position log-barrier prior $\lambda_{\mathrm{pos}} B(T(r))$. -/
@[expose] noncomputable def posLogBarrierPrior (H W : ℕ) (l lamPos : ℝ) (r : ℝ × ℝ) : EReal :=
  (lamPos : EReal) * logBarrier2D (posTransform H W l r)
theorem posLogBarrierPrior_def (H W : ℕ) (l lamPos : ℝ) (r : ℝ × ℝ) :
    posLogBarrierPrior H W l lamPos r = (lamPos : EReal) * logBarrier2D (posTransform H W l r) :=
  rfl
/-- Sum of `posLogBarrierPrior` over all $K$ scan positions. -/
@[expose] noncomputable def posLogBarrierPriorVec {K : ℕ} (H W : ℕ) (l lamPos : ℝ)
    (rs : Fin K → ℝ × ℝ) : EReal :=
  ∑ k : Fin K, posLogBarrierPrior H W l lamPos (rs k)
theorem posLogBarrierPriorVec_def {K : ℕ} (H W : ℕ) (l lamPos : ℝ) (rs : Fin K → ℝ × ℝ) :
    posLogBarrierPriorVec H W l lamPos rs =
      ∑ k : Fin K, posLogBarrierPrior H W l lamPos (rs k) :=
  rfl
theorem posLogBarrierPrior_nonneg {H W : ℕ} (l : ℝ) {lamPos : ℝ} (hlam : 0 ≤ lamPos)
    (r : ℝ × ℝ) : 0 ≤ posLogBarrierPrior H W l lamPos r :=
  mul_nonneg (EReal.coe_nonneg.mpr hlam) (logBarrier2D_nonneg _)
theorem posLogBarrierPrior_ne_bot {H W : ℕ} (l : ℝ) {lamPos : ℝ} (hlam : 0 ≤ lamPos)
    (r : ℝ × ℝ) : posLogBarrierPrior H W l lamPos r ≠ ⊥ := fun hb ↦
  absurd (hb ▸ posLogBarrierPrior_nonneg (H := H) (W := W) l hlam r) (by decide)
theorem posLogBarrierPrior_isProper (H W : ℕ) (l : ℝ) {lamPos : ℝ} (hlam : 0 ≤ lamPos) :
    TauCeti.IsProper (posLogBarrierPrior H W l lamPos) :=
  TauCeti.isProper_iff.mpr ⟨posLogBarrierPrior_ne_bot l hlam, ((H : ℝ) / 2, (W : ℝ) / 2),
    by simp [posLogBarrierPrior, posTransform]⟩
private lemma coe_mul_le_coe_iff {c t : ℝ} (hc : 0 < c) (y : EReal) :
    (c : EReal) * y ≤ (t : EReal) ↔ y ≤ ((t / c : ℝ) : EReal) := by
  induction y using EReal.rec <;> simp [EReal.coe_mul_bot_of_pos hc,
    EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul, le_div_iff₀' hc]
private lemma isClosed_sublevel_posLogBarrierPrior (H W : ℕ) (l : ℝ) {lamPos : ℝ}
    (hlam : 0 ≤ lamPos) (a : EReal) :
    IsClosed {r : ℝ × ℝ | posLogBarrierPrior H W l lamPos r ≤ a} := by
  rcases hlam.eq_or_lt with rfl | hpos
  · by_cases h0 : (0 : EReal) ≤ a <;> simp [posLogBarrierPrior, h0]
  · induction a using EReal.rec with
    | bot => rw [eq_empty_of_nonneg_le_bot (posLogBarrierPrior_nonneg l hlam)]; exact isClosed_empty
    | top => simp
    | coe t =>
      rw [show {r : ℝ × ℝ | posLogBarrierPrior H W l lamPos r ≤ (t : EReal)} =
          posTransform H W l ⁻¹' {s : ℝ × ℝ | logBarrier2D s ≤ ((t / lamPos : ℝ) : EReal)} from
        by ext r; exact coe_mul_le_coe_iff hpos _]
      exact (isClosed_sublevel_logBarrier2D _).preimage
        (((continuous_fst.sub continuous_const).div_const _).prodMk
          ((continuous_snd.sub continuous_const).div_const _))
theorem lowerSemicontinuous_posLogBarrierPrior (H W : ℕ) (l : ℝ) {lamPos : ℝ}
    (hlam : 0 ≤ lamPos) : LowerSemicontinuous (posLogBarrierPrior H W l lamPos) :=
  lowerSemicontinuous_iff_isClosed_preimage.mpr (isClosed_sublevel_posLogBarrierPrior H W l hlam)
theorem convex_epigraph_posLogBarrierPrior (H W : ℕ) (l : ℝ) {lamPos : ℝ} (hlam : 0 ≤ lamPos) :
    Convex ℝ {p : (ℝ × ℝ) × ℝ | posLogBarrierPrior H W l lamPos p.1 ≤ p.2} := by
  rcases hlam.eq_or_lt with rfl | hpos
  · exact (show {p : (ℝ × ℝ) × ℝ | posLogBarrierPrior H W l 0 p.1 ≤ p.2} = univ ×ˢ Ici (0 : ℝ)
      from by ext ⟨r, t⟩; simp [posLogBarrierPrior]) ▸ convex_univ.prod (convex_Ici 0)
  · simp_rw [posLogBarrierPrior]
    rw [TauCeti.convex_epigraph_coe_mul_iff hpos (fun r ↦ logBarrier2D (posTransform H W l r))]
    rintro ⟨r₁, t₁⟩ h₁ ⟨r₂, t₂⟩ h₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at h₁ h₂ ⊢
    rw [posTransform_affineCombo H W l hab]
    exact convex_epigraph_logBarrier2D (x := (_, t₁)) (y := (_, t₂)) h₁ h₂ ha hb hab
theorem isCompact_sublevel_posLogBarrierPrior (H W : ℕ) {l lamPos : ℝ} (hl : 0 < l)
    (hpos : 0 < lamPos) (α : EReal) (hα : α < ⊤) :
    IsCompact {r : ℝ × ℝ | posLogBarrierPrior H W l lamPos r ≤ α} := by
  induction α using EReal.rec with
  | bot =>
    rw [eq_empty_of_nonneg_le_bot (posLogBarrierPrior_nonneg l hpos.le)]; exact isCompact_empty
  | top => exact absurd hα (lt_irrefl _)
  | coe t =>
    refine ((isCompact_Icc (a := (H : ℝ) / 2 - ((H : ℝ) + 2 * l))
        (b := (H : ℝ) / 2 + ((H : ℝ) + 2 * l))).prod
      (isCompact_Icc (a := (W : ℝ) / 2 - ((W : ℝ) + 2 * l))
        (b := (W : ℝ) / 2 + ((W : ℝ) + 2 * l)))).of_isClosed_subset
      (isClosed_sublevel_posLogBarrierPrior H W l hpos.le (t : EReal)) fun r hr ↦ ?_
    have hb := logBarrier2D_le_coe_iff.mp ((coe_mul_le_coe_iff hpos _).mp hr)
    exact ⟨⟨by linarith [(le_div_iff₀ (by positivity)).mp hb.2.1.1],
        by linarith [(div_le_iff₀ (by positivity)).mp hb.2.1.2]⟩,
      ⟨by linarith [(le_div_iff₀ (by positivity)).mp hb.2.2.1],
        by linarith [(div_le_iff₀ (by positivity)).mp hb.2.2.2]⟩⟩
theorem posLogBarrierPriorVec_nonneg {K : ℕ} (H W : ℕ) (l : ℝ) {lamPos : ℝ} (hlam : 0 ≤ lamPos)
    (rs : Fin K → ℝ × ℝ) : 0 ≤ posLogBarrierPriorVec H W l lamPos rs :=
  Finset.sum_nonneg fun _ _ ↦ posLogBarrierPrior_nonneg l hlam _
theorem posLogBarrierPriorVec_ne_bot {K : ℕ} (H W : ℕ) (l : ℝ) {lamPos : ℝ} (hlam : 0 ≤ lamPos)
    (rs : Fin K → ℝ × ℝ) : posLogBarrierPriorVec H W l lamPos rs ≠ ⊥ := fun hb ↦
  absurd (hb ▸ posLogBarrierPriorVec_nonneg (K := K) H W l hlam rs) (by decide)
theorem posLogBarrierPriorVec_isProper {K : ℕ} (H W : ℕ) (l : ℝ) {lamPos : ℝ}
    (hlam : 0 ≤ lamPos) : TauCeti.IsProper (posLogBarrierPriorVec (K := K) H W l lamPos) :=
  TauCeti.isProper_iff.mpr ⟨posLogBarrierPriorVec_ne_bot H W l hlam,
    (fun _ ↦ ((H : ℝ) / 2, (W : ℝ) / 2)),
    by simp [posLogBarrierPriorVec, posLogBarrierPrior, posTransform]⟩
theorem lowerSemicontinuous_posLogBarrierPriorVec {K : ℕ} (H W : ℕ) (l : ℝ) {lamPos : ℝ}
    (hlam : 0 ≤ lamPos) : LowerSemicontinuous (posLogBarrierPriorVec (K := K) H W l lamPos) := by
  classical
  have hsum (s : Finset (Fin K)) : LowerSemicontinuous
      (fun rs : Fin K → ℝ × ℝ ↦ ∑ k ∈ s, posLogBarrierPrior H W l lamPos (rs k)) := by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const.lowerSemicontinuous
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      refine ((lowerSemicontinuous_posLogBarrierPrior H W l hlam).comp
        (continuous_apply a)).add' ih fun rs ↦
          EReal.continuousAt_add ?_ (Or.inl (posLogBarrierPrior_ne_bot l hlam _))
      right; exact (lt_of_lt_of_le (by decide)
        (Finset.sum_nonneg fun _ _ ↦ posLogBarrierPrior_nonneg l hlam _)).ne'
  exact hsum Finset.univ
theorem convex_epigraph_posLogBarrierPriorVec {K : ℕ} (H W : ℕ) (l : ℝ) {lamPos : ℝ}
    (hlam : 0 ≤ lamPos) :
    Convex ℝ {p : (Fin K → ℝ × ℝ) × ℝ | posLogBarrierPriorVec H W l lamPos p.1 ≤ p.2} := by
  rintro ⟨rs₁, t₁⟩ h₁ ⟨rs₂, t₂⟩ h₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, posLogBarrierPriorVec] at h₁ h₂ ⊢
  have hcoe (g : Fin K → ℝ) : ((∑ k : Fin K, g k : ℝ) : EReal) = ∑ k, (g k : EReal) := by
    simpa only [Real.coe_toERealAddHom] using map_sum Real.toERealAddHom g Finset.univ
  have hfin {rs : Fin K → ℝ × ℝ} {t : ℝ} (h : (∑ k, posLogBarrierPrior H W l lamPos (rs k)) ≤ t)
      (k : Fin K) : posLogBarrierPrior H W l lamPos (rs k) ≠ ⊤ :=
    ((Finset.single_le_sum (fun _ _ ↦ posLogBarrierPrior_nonneg l hlam _)
      (Finset.mem_univ k)).trans_lt (lt_of_le_of_lt h (EReal.coe_lt_top t))).ne
  have hs {rs : Fin K → ℝ × ℝ} {t : ℝ} (h : (∑ k, posLogBarrierPrior H W l lamPos (rs k)) ≤ t) :
      ∑ k : Fin K, (posLogBarrierPrior H W l lamPos (rs k)).toReal ≤ t :=
    EReal.coe_le_coe_iff.mp (hcoe _ ▸ (Finset.sum_congr rfl fun k _ ↦
      EReal.coe_toReal (hfin h k) (posLogBarrierPrior_ne_bot l hlam _)).le.trans h)
  refine (Finset.sum_le_sum fun k _ ↦ TauCeti.le_coe_of_convex_epigraph
    (convex_epigraph_posLogBarrierPrior H W l hlam) (hfin h₁ k) (hfin h₂ k) ha hb hab).trans ?_
  rw [← hcoe]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact EReal.coe_le_coe_iff.mpr (by nlinarith [hs h₁, hs h₂])
theorem isCompact_sublevel_posLogBarrierPriorVec {K : ℕ} (H W : ℕ) {l lamPos : ℝ}
    (hl : 0 < l) (hpos : 0 < lamPos) (α : EReal) (hα : α < ⊤) :
    IsCompact {rs : Fin K → ℝ × ℝ | posLogBarrierPriorVec H W l lamPos rs ≤ α} :=
  (isCompact_univ_pi fun _ ↦ isCompact_sublevel_posLogBarrierPrior H W hl hpos α hα
    ).of_isClosed_subset (lowerSemicontinuous_iff_isClosed_preimage.mp
      (lowerSemicontinuous_posLogBarrierPriorVec H W l hpos.le) α) fun rs hrs k _ ↦
    (Finset.single_le_sum (f := fun j ↦ posLogBarrierPrior H W l lamPos (rs j)) (fun _ _ ↦
      posLogBarrierPrior_nonneg l hpos.le _) (Finset.mem_univ k)).trans hrs
/-- Single-position log-barrier prior density supported on `posBox H W l`. -/
@[expose] noncomputable def posPriorDensity (H W : ℕ) (l lamPos : ℝ) (r : ℝ × ℝ) : ℝ≥0∞ :=
  (posBox H W l).indicator
    (fun r ↦ ENNReal.ofReal (Real.exp (-lamPos * logBarrier2DReal (posTransform H W l r)))) r
theorem posPriorDensity_def (H W : ℕ) (l lamPos : ℝ) (r : ℝ × ℝ) :
    posPriorDensity H W l lamPos r = (posBox H W l).indicator
      (fun r ↦ ENNReal.ofReal (Real.exp (-lamPos * logBarrier2DReal (posTransform H W l r)))) r :=
  rfl
/-- Joint $K$-position log-barrier prior density (`sections/3_01_cvg_analysis.tex` L96--102). -/
@[expose] noncomputable def posPriorDensityVec {K : ℕ} (H W : ℕ) (l lamPos : ℝ)
    (rs : Fin K → ℝ × ℝ) : ℝ≥0∞ :=
  (Set.pi univ fun _ : Fin K ↦ posBox H W l).indicator
    (fun rs ↦ ENNReal.ofReal
      (Real.exp (-lamPos * ∑ k : Fin K, logBarrier2DReal (posTransform H W l (rs k))))) rs
theorem posPriorDensityVec_def {K : ℕ} (H W : ℕ) (l lamPos : ℝ) (rs : Fin K → ℝ × ℝ) :
    posPriorDensityVec H W l lamPos rs = (Set.pi univ fun _ : Fin K ↦ posBox H W l).indicator
      (fun rs ↦ ENNReal.ofReal
        (Real.exp (-lamPos * ∑ k : Fin K, logBarrier2DReal (posTransform H W l (rs k))))) rs :=
  rfl
theorem posPriorDensityVec_eq_prod {K : ℕ} (H W : ℕ) (l lamPos : ℝ) (rs : Fin K → ℝ × ℝ) :
    posPriorDensityVec H W l lamPos rs = ∏ k : Fin K, posPriorDensity H W l lamPos (rs k) := by
  by_cases hrs : rs ∈ Set.pi univ fun _ : Fin K ↦ posBox H W l
  · rw [posPriorDensityVec, indicator_of_mem hrs, Finset.prod_congr rfl fun k _ ↦
        by rw [posPriorDensity, indicator_of_mem (hrs k (mem_univ k))],
      ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← Real.exp_sum,
      Finset.mul_sum]
  · obtain ⟨k₀, hk₀⟩ : ∃ k₀, rs k₀ ∉ posBox H W l := by simpa using hrs
    rw [posPriorDensityVec, indicator_of_notMem (by simpa using ⟨k₀, hk₀⟩),
      Finset.prod_eq_zero (Finset.mem_univ k₀) (by rw [posPriorDensity, indicator_of_notMem hk₀])]
theorem logConcave_posPriorDensity (H W : ℕ) (l : ℝ) {lamPos : ℝ} (hlam : 0 ≤ lamPos) :
    TauCeti.LogConcave (posPriorDensity H W l lamPos) := by
  rw [TauCeti.logConcave_def]; intro x y a b ha hb hab; simp_rw [posPriorDensity]
  by_cases hx : x ∈ posBox H W l
  · by_cases hy : y ∈ posBox H W l
    · rw [indicator_of_mem hx, indicator_of_mem hy,
        indicator_of_mem (convex_posBox H W l hx hy ha hb hab),
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ha,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hb, ← Real.exp_mul, ← Real.exp_mul,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      have hineq := convexOn_logBarrier2DReal.2 hx hy ha hb hab
      rw [← posTransform_affineCombo H W l hab] at hineq
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (by dsimp only [smul_eq_mul] at hineq; nlinarith))
    · rcases hb.eq_or_lt with rfl | hbpos <;> [simp_all; simp [hy, ENNReal.zero_rpow_of_pos hbpos]]
  · rcases ha.eq_or_lt with rfl | hapos <;> [simp_all; simp [hx, ENNReal.zero_rpow_of_pos hapos]]
theorem logConcave_posPriorDensityVec {K : ℕ} (H W : ℕ) (l : ℝ) {lamPos : ℝ} (hlam : 0 ≤ lamPos) :
    TauCeti.LogConcave (posPriorDensityVec (K := K) H W l lamPos) := by
  classical
  have hprod (s : Finset (Fin K)) : TauCeti.LogConcave fun rs : Fin K → ℝ × ℝ ↦
      ∏ k ∈ s, posPriorDensity H W l lamPos (rs k) := by
    induction s using Finset.induction_on with
    | empty => simpa using TauCeti.logConcave_const (E := Fin K → ℝ × ℝ) 1
    | insert k s hk ih =>
      convert ((logConcave_posPriorDensity H W l hlam).comp_linearMap
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ × ℝ) k)).mul ih using 1
      ext rs; simp [Finset.prod_insert hk]
  simpa only [← posPriorDensityVec_eq_prod] using hprod Finset.univ
/-- Literal log-barrier expression from `sections/4experiments.tex` (L158) using
$\iota_{\mathbb{R}^2 \setminus (-1, 1)^2}$. -/
@[expose] noncomputable def logBarrierLit (s : ℝ × ℝ) : EReal :=
  (logBarrier2DReal s : EReal) +
    if s ∈ (univ \ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)) then 0 else ⊤
theorem logBarrierLit_def (s : ℝ × ℝ) :
    logBarrierLit s = (logBarrier2DReal s : EReal) +
      if s ∈ (univ \ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)) then 0 else ⊤ :=
  rfl
theorem logBarrier_indicator_erratum_witness : logBarrierLit (0, 0) = ⊤ := by
  rw [logBarrierLit, ite_eq_right_iff.mpr fun h ↦ absurd h (by simp)]; simp [logBarrier2DReal]
/-- Literal affine transform expression from `sections/4experiments.tex` (L164--167) with
`r_min = H - l`. -/
@[expose] noncomputable def posTransformLit (H W : ℕ) (l : ℝ) (r : ℝ × ℝ) : ℝ × ℝ :=
  ((r.1 - (((H : ℝ) + l) + ((H : ℝ) - l)) / 2) / (((H : ℝ) + l) - ((H : ℝ) - l)),
    (r.2 - (((W : ℝ) + l) + ((W : ℝ) - l)) / 2) / (((W : ℝ) + l) - ((W : ℝ) - l)))
theorem posTransformLit_def (H W : ℕ) (l : ℝ) (r : ℝ × ℝ) :
    posTransformLit H W l r =
      ((r.1 - (((H : ℝ) + l) + ((H : ℝ) - l)) / 2) / (((H : ℝ) + l) - ((H : ℝ) - l)),
        (r.2 - (((W : ℝ) + l) + ((W : ℝ) - l)) / 2) / (((W : ℝ) + l) - ((W : ℝ) - l))) :=
  rfl
theorem posTransform_typo_erratum_witness :
    (128, 128) ∈ shiftDomain 256 256 ∧
      posTransformLit 256 256 20 (128, 128) = (-3.2, -3.2) ∧
      posTransformLit 256 256 20 (128, 128) ∉ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
  refine ⟨by norm_num [mem_shiftDomain_iff], ?_, ?_⟩ <;> simp [posTransformLit] <;> norm_num
end LogBarrier

/-! ### Position Clipping Into Barrier Domain (`4experiments.tex` L167) -/
section PositionClipping
/-- Scalar clamping `max a (min b t)` onto `[a, b]` (`sections/4experiments.tex`, L167). -/
@[expose] def clipInterval (a b t : ℝ) : ℝ := max a (min b t)
theorem clipInterval_def (a b t : ℝ) : clipInterval a b t = max a (min b t) := rfl
theorem clipInterval_mem_Icc {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    clipInterval a b t ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
/-- Clipping box mapping via `posTransform H W l` onto `[-1 + δ, 1 - δ]² ⊂ (-1, 1)²`. -/
@[expose] noncomputable def clipBox (H W : ℕ) (l δ : ℝ) : Set (ℝ × ℝ) :=
  Icc ((H : ℝ) / 2 - (1 - δ) * ((H : ℝ) + 2 * l)) ((H : ℝ) / 2 + (1 - δ) * ((H : ℝ) + 2 * l)) ×ˢ
    Icc ((W : ℝ) / 2 - (1 - δ) * ((W : ℝ) + 2 * l)) ((W : ℝ) / 2 + (1 - δ) * ((W : ℝ) + 2 * l))
/-- Coordinatewise position clipping into `clipBox H W l δ` before evaluating the log-barrier
(`sections/4experiments.tex`, L167). -/
@[expose] noncomputable def clipPosTransform (H W : ℕ) (l δ : ℝ) (r : ℝ × ℝ) : ℝ × ℝ :=
  (clipInterval ((H : ℝ) / 2 - (1 - δ) * ((H : ℝ) + 2 * l))
      ((H : ℝ) / 2 + (1 - δ) * ((H : ℝ) + 2 * l)) r.1,
    clipInterval ((W : ℝ) / 2 - (1 - δ) * ((W : ℝ) + 2 * l))
      ((W : ℝ) / 2 + (1 - δ) * ((W : ℝ) + 2 * l)) r.2)
theorem clipPosTransform_def (H W : ℕ) (l δ : ℝ) (r : ℝ × ℝ) :
    clipPosTransform H W l δ r =
      (clipInterval ((H : ℝ) / 2 - (1 - δ) * ((H : ℝ) + 2 * l))
          ((H : ℝ) / 2 + (1 - δ) * ((H : ℝ) + 2 * l)) r.1,
        clipInterval ((W : ℝ) / 2 - (1 - δ) * ((W : ℝ) + 2 * l))
          ((W : ℝ) / 2 + (1 - δ) * ((W : ℝ) + 2 * l)) r.2) :=
  rfl
theorem clipPosTransform_mem_clipBox (H W : ℕ) {l δ : ℝ} (hl : 0 < l) (hδ1 : δ ≤ 1)
    (r : ℝ × ℝ) : clipPosTransform H W l δ r ∈ clipBox H W l δ := by
  have h1 : 0 ≤ (1 - δ) * ((H : ℝ) + 2 * l) := mul_nonneg (sub_nonneg.mpr hδ1) (by positivity)
  have h2 : 0 ≤ (1 - δ) * ((W : ℝ) + 2 * l) := mul_nonneg (sub_nonneg.mpr hδ1) (by positivity)
  exact ⟨clipInterval_mem_Icc (by linarith) r.1, clipInterval_mem_Icc (by linarith) r.2⟩
theorem posTransform_clipPosTransform_mem (H W : ℕ) {l δ : ℝ} (hl : 0 < l) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (r : ℝ × ℝ) :
    posTransform H W l (clipPosTransform H W l δ r) ∈
        Icc (-1 + δ) (1 - δ) ×ˢ Icc (-1 + δ) (1 - δ) ∧
      posTransform H W l (clipPosTransform H W l δ r) ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
  have hmem := clipPosTransform_mem_clipBox H W hl hδ1 r
  have hH : 0 < (H : ℝ) + 2 * l := by positivity
  have hW : 0 < (W : ℝ) + 2 * l := by positivity
  have hc1 : (posTransform H W l (clipPosTransform H W l δ r)).1 ∈ Icc (-1 + δ) (1 - δ) := by
    rw [posTransform_fst, mem_Icc, le_div_iff₀ hH, div_le_iff₀ hH]
    exact ⟨by nlinarith [hmem.1.1], by nlinarith [hmem.1.2]⟩
  have hc2 : (posTransform H W l (clipPosTransform H W l δ r)).2 ∈ Icc (-1 + δ) (1 - δ) := by
    rw [posTransform_snd, mem_Icc, le_div_iff₀ hW, div_le_iff₀ hW]
    exact ⟨by nlinarith [hmem.2.1], by nlinarith [hmem.2.2]⟩
  exact ⟨⟨hc1, hc2⟩, ⟨⟨by linarith [hc1.1], by linarith [hc1.2]⟩,
    ⟨by linarith [hc2.1], by linarith [hc2.2]⟩⟩⟩
theorem posLogBarrierPrior_clipPosTransform_ne_top (H W : ℕ) {l δ lamPos : ℝ}
    (hl : 0 < l) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hlam : 0 ≤ lamPos) (r : ℝ × ℝ) :
    posLogBarrierPrior H W l lamPos (clipPosTransform H W l δ r) ≠ ⊤ := by
  rw [posLogBarrierPrior_def]
  rcases hlam.eq_or_lt with rfl | _
  · simp
  · have hlt := logBarrier2D_lt_top_iff.mpr (posTransform_clipPosTransform_mem H W hl hδ0 hδ1 r).2
    lift logBarrier2D (posTransform H W l (clipPosTransform H W l δ r)) to ℝ using
      ⟨hlt.ne, logBarrier2D_ne_bot _⟩ with x
    rw [← EReal.coe_mul]
    exact EReal.coe_ne_top _
end PositionClipping

/-! ### Gaussian, Beamstop-Masked, and Clamped Poisson Measurement NLLs -/
section MeasurementNLL
open scoped Matrix.Norms.Frobenius
/-- Gaussian measurement negative log-likelihood (`sections/4experiments.tex`, eq. (4.2)), guarded
at `0 < σ`. -/
@[expose] noncomputable def gaussianMeasNLL {H W Hp Wp K : ℕ} (σ : ℝ)
    (probe : Matrix (Fin Hp) (Fin Wp) ℂ) (y : Fin K → Matrix (Fin Hp) (Fin Wp) ℝ)
    (rs : Fin K → ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) : ℝ :=
  if 0 < σ then (1 / (2 * σ ^ 2)) * ∑ k : Fin K, ∑ h : Fin Hp, ∑ w : Fin Wp,
    (y k h w - forwardOp probe (rs k) x h w) ^ 2
  else 0
theorem gaussianMeasNLL_def {H W Hp Wp K : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (probe : Matrix (Fin Hp) (Fin Wp) ℂ) (y : Fin K → Matrix (Fin Hp) (Fin Wp) ℝ)
    (rs : Fin K → ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) :
    gaussianMeasNLL σ probe y rs x = (1 / (2 * σ ^ 2)) *
      ∑ k : Fin K, ∑ h : Fin Hp, ∑ w : Fin Wp, (y k h w - forwardOp probe (rs k) x h w) ^ 2 := by
  rw [gaussianMeasNLL, ite_eq_left_iff]
  exact fun hn ↦ absurd hσ hn
theorem gaussianMeasNLL_nonneg {H W Hp Wp K : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (probe : Matrix (Fin Hp) (Fin Wp) ℂ) (y : Fin K → Matrix (Fin Hp) (Fin Wp) ℝ)
    (rs : Fin K → ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) :
    0 ≤ gaussianMeasNLL σ probe y rs x := by
  rw [gaussianMeasNLL_def hσ]; positivity
theorem gaussianMeasNLL_eq_zero_iff {H W Hp Wp K : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (probe : Matrix (Fin Hp) (Fin Wp) ℂ) (y : Fin K → Matrix (Fin Hp) (Fin Wp) ℝ)
    (rs : Fin K → ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) :
    gaussianMeasNLL σ probe y rs x = 0 ↔ fullForwardOp probe rs x = y := by
  rw [gaussianMeasNLL_def hσ, mul_eq_zero,
    or_iff_right (one_div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hσ.ne'))),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left]
  constructor
  · intro h
    ext k h' w'
    have hw := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp (h k) h' (Finset.mem_univ h')
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hw w'
      (Finset.mem_univ w')
    rw [fullForwardOp_apply]
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)).symm
  · intro h k
    rw [← h]
    simp [fullForwardOp_apply]
/-- Clamped inverse-variance weight $1 / (2 \max(y, 1))$ for the Gaussian-approximated Poisson
NLL. -/
@[expose] noncomputable def clampedPoissonWeight (yval : ℝ) : ℝ := 1 / (2 * max yval 1)
theorem clampedPoissonWeight_def (yval : ℝ) :
    clampedPoissonWeight yval = 1 / (2 * max yval 1) :=
  rfl
theorem one_le_max_one (yval : ℝ) : 1 ≤ max yval 1 := le_max_right _ _
theorem clampedPoissonWeight_pos (yval : ℝ) : 0 < clampedPoissonWeight yval := by
  rw [clampedPoissonWeight]; have := zero_lt_one.trans_le (one_le_max_one yval); positivity
theorem clampedPoissonWeight_le_half (yval : ℝ) : clampedPoissonWeight yval ≤ 1 / 2 := by
  rw [clampedPoissonWeight, div_le_div_iff₀ (by linarith [one_le_max_one yval]) zero_lt_two]
  linarith [one_le_max_one yval]
/-- Clamped Poisson measurement NLL (`sections/4experiments.tex`, eq. (4.3), L65). -/
@[expose] noncomputable def clampedPoissonMeasNLL {H W Hp Wp K : ℕ}
    (probe : Matrix (Fin Hp) (Fin Wp) ℂ) (y : Fin K → Matrix (Fin Hp) (Fin Wp) ℝ)
    (rs : Fin K → ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) : ℝ :=
  ∑ k : Fin K, ∑ h : Fin Hp, ∑ w : Fin Wp,
    clampedPoissonWeight (y k h w) * (y k h w - forwardOp probe (rs k) x h w) ^ 2
theorem clampedPoissonMeasNLL_def {H W Hp Wp K : ℕ} (probe : Matrix (Fin Hp) (Fin Wp) ℂ)
    (y : Fin K → Matrix (Fin Hp) (Fin Wp) ℝ) (rs : Fin K → ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) :
    clampedPoissonMeasNLL probe y rs x = ∑ k : Fin K, ∑ h : Fin Hp, ∑ w : Fin Wp,
      clampedPoissonWeight (y k h w) * (y k h w - forwardOp probe (rs k) x h w) ^ 2 :=
  rfl
theorem clampedPoissonMeasNLL_nonneg {H W Hp Wp K : ℕ} (probe : Matrix (Fin Hp) (Fin Wp) ℂ)
    (y : Fin K → Matrix (Fin Hp) (Fin Wp) ℝ) (rs : Fin K → ℝ × ℝ)
    (x : Matrix (Fin H) (Fin W) ℂ) : 0 ≤ clampedPoissonMeasNLL probe y rs x :=
  Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun w _ ↦
    mul_nonneg (clampedPoissonWeight_pos (y k h w)).le (sq_nonneg _)
private lemma contDiff_forwardOp_joint_coord {H W Hp Wp K : ℕ}
    (probe : Matrix (Fin Hp) (Fin Wp) ℂ) (k : Fin K) (h : Fin Hp) (w : Fin Wp) :
    ContDiff ℝ ⊤ (fun p : (Fin K → ℝ × ℝ) × Matrix (Fin H) (Fin W) ℂ ↦
      forwardOp probe (p.1 k) p.2 h w) := by
  have hg : ContDiff ℝ ⊤ (fun p : (Fin K → ℝ × ℝ) × Matrix (Fin H) (Fin W) ℂ ↦ (p.1 k, p.2)) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ × ℝ) k).contDiff.comp
      contDiff_fst).prodMk contDiff_snd
  simpa only [Function.comp_def] using
    (contDiff_forwardOp_joint (H := H) (W := W) probe h w).comp hg
theorem contDiff_gaussianMeasNLL_joint {H W Hp Wp K : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (probe : Matrix (Fin Hp) (Fin Wp) ℂ) (y : Fin K → Matrix (Fin Hp) (Fin Wp) ℝ) :
    ContDiff ℝ ⊤ (fun p : (Fin K → ℝ × ℝ) × Matrix (Fin H) (Fin W) ℂ ↦
      gaussianMeasNLL σ probe y p.1 p.2) := by
  have heq : (fun p : (Fin K → ℝ × ℝ) × Matrix (Fin H) (Fin W) ℂ ↦
        gaussianMeasNLL σ probe y p.1 p.2) =
      fun p ↦ (1 / (2 * σ ^ 2)) * ∑ k : Fin K, ∑ h : Fin Hp, ∑ w : Fin Wp,
        (y k h w - forwardOp probe (p.1 k) p.2 h w) ^ 2 :=
    funext fun p ↦ gaussianMeasNLL_def hσ probe y p.1 p.2
  rw [heq]
  exact contDiff_const.mul (ContDiff.sum fun k _ ↦ ContDiff.sum fun h _ ↦ ContDiff.sum fun w _ ↦
    (contDiff_const.sub (contDiff_forwardOp_joint_coord probe k h w)).pow 2)
theorem contDiff_clampedPoissonMeasNLL_joint {H W Hp Wp K : ℕ}
    (probe : Matrix (Fin Hp) (Fin Wp) ℂ) (y : Fin K → Matrix (Fin Hp) (Fin Wp) ℝ) :
    ContDiff ℝ ⊤ (fun p : (Fin K → ℝ × ℝ) × Matrix (Fin H) (Fin W) ℂ ↦
      clampedPoissonMeasNLL probe y p.1 p.2) :=
  ContDiff.sum fun k _ ↦ ContDiff.sum fun h _ ↦ ContDiff.sum fun w _ ↦
    contDiff_const.mul ((contDiff_const.sub (contDiff_forwardOp_joint_coord probe k h w)).pow 2)
theorem contDiff_gaussianMeasNLL_pos {H W Hp Wp K : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (probe : Matrix (Fin Hp) (Fin Wp) ℂ) (y : Fin K → Matrix (Fin Hp) (Fin Wp) ℝ)
    (x : Matrix (Fin H) (Fin W) ℂ) :
    ContDiff ℝ ⊤ (fun rs : Fin K → ℝ × ℝ ↦ gaussianMeasNLL σ probe y rs x) := by
  have hg : ContDiff ℝ ⊤ (fun rs : Fin K → ℝ × ℝ ↦ (rs, x)) := contDiff_id.prodMk contDiff_const
  simpa only [Function.comp_def] using (contDiff_gaussianMeasNLL_joint hσ probe y).comp hg
theorem contDiff_clampedPoissonMeasNLL_pos {H W Hp Wp K : ℕ}
    (probe : Matrix (Fin Hp) (Fin Wp) ℂ) (y : Fin K → Matrix (Fin Hp) (Fin Wp) ℝ)
    (x : Matrix (Fin H) (Fin W) ℂ) :
    ContDiff ℝ ⊤ (fun rs : Fin K → ℝ × ℝ ↦ clampedPoissonMeasNLL probe y rs x) := by
  have hg : ContDiff ℝ ⊤ (fun rs : Fin K → ℝ × ℝ ↦ (rs, x)) := contDiff_id.prodMk contDiff_const
  simpa only [Function.comp_def] using (contDiff_clampedPoissonMeasNLL_joint probe y).comp hg
theorem contDiff_gaussianMeasNLL_img {H W Hp Wp K : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (probe : Matrix (Fin Hp) (Fin Wp) ℂ) (y : Fin K → Matrix (Fin Hp) (Fin Wp) ℝ)
    (rs : Fin K → ℝ × ℝ) :
    ContDiff ℝ ⊤ (fun x : Matrix (Fin H) (Fin W) ℂ ↦ gaussianMeasNLL σ probe y rs x) := by
  have hg : ContDiff ℝ ⊤ (fun x : Matrix (Fin H) (Fin W) ℂ ↦ (rs, x)) :=
    contDiff_const.prodMk contDiff_id
  simpa only [Function.comp_def] using (contDiff_gaussianMeasNLL_joint hσ probe y).comp hg
theorem contDiff_clampedPoissonMeasNLL_img {H W Hp Wp K : ℕ}
    (probe : Matrix (Fin Hp) (Fin Wp) ℂ) (y : Fin K → Matrix (Fin Hp) (Fin Wp) ℝ)
    (rs : Fin K → ℝ × ℝ) :
    ContDiff ℝ ⊤ (fun x : Matrix (Fin H) (Fin W) ℂ ↦ clampedPoissonMeasNLL probe y rs x) := by
  have hg : ContDiff ℝ ⊤ (fun x : Matrix (Fin H) (Fin W) ℂ ↦ (rs, x)) :=
    contDiff_const.prodMk contDiff_id
  simpa only [Function.comp_def] using (contDiff_clampedPoissonMeasNLL_joint probe y).comp hg
theorem gaussianMeasNLL_add_period {H W Hp Wp K : ℕ} (hH : 0 < H + Hp) (hW : 0 < W + Wp)
    {σ : ℝ} (hσ : 0 < σ) (probe : Matrix (Fin Hp) (Fin Wp) ℂ)
    (y : Fin K → Matrix (Fin Hp) (Fin Wp) ℝ) (rs : Fin K → ℝ × ℝ) (a b : Fin K → ℤ)
    (x : Matrix (Fin H) (Fin W) ℂ) :
    gaussianMeasNLL σ probe y (fun k ↦ ((rs k).1 + a k * (H + Hp : ℕ),
      (rs k).2 + b k * (W + Wp : ℕ))) x = gaussianMeasNLL σ probe y rs x := by
  simp only [gaussianMeasNLL_def hσ, forwardOp_add_period hH hW]
theorem clampedPoissonMeasNLL_add_period {H W Hp Wp K : ℕ} (hH : 0 < H + Hp) (hW : 0 < W + Wp)
    (probe : Matrix (Fin Hp) (Fin Wp) ℂ) (y : Fin K → Matrix (Fin Hp) (Fin Wp) ℝ)
    (rs : Fin K → ℝ × ℝ) (a b : Fin K → ℤ) (x : Matrix (Fin H) (Fin W) ℂ) :
    clampedPoissonMeasNLL probe y (fun k ↦ ((rs k).1 + a k * (H + Hp : ℕ),
      (rs k).2 + b k * (W + Wp : ℕ))) x = clampedPoissonMeasNLL probe y rs x := by
  simp only [clampedPoissonMeasNLL, forwardOp_add_period hH hW]

/-- Central detector beamstop radius `1 + (d / 2) * min Hp Wp` (`sections/5results.tex`, L352). -/
@[expose] noncomputable def beamstopRadius (Hp Wp : ℕ) (d : ℝ) : ℝ :=
  1 + (d / 2) * min (Hp : ℝ) (Wp : ℝ)
theorem beamstopRadius_def (Hp Wp : ℕ) (d : ℝ) :
    beamstopRadius Hp Wp d = 1 + (d / 2) * min (Hp : ℝ) (Wp : ℝ) :=
  rfl
/-- Boolean detector mask keeping pixels outside the central beamstop circle
(`sections/5results.tex`, L352). -/
@[expose] noncomputable def beamstopMask {Hp Wp : ℕ} (d : ℝ) (h : Fin Hp) (w : Fin Wp) : Bool :=
  by classical exact if ((h.val : ℝ) - ((Hp : ℝ) - 1) / 2) ^ 2 +
      ((w.val : ℝ) - ((Wp : ℝ) - 1) / 2) ^ 2 ≤ (beamstopRadius Hp Wp d) ^ 2 then false else true
theorem beamstopMask_eq_false_iff {Hp Wp : ℕ} (d : ℝ) (h : Fin Hp) (w : Fin Wp) :
    beamstopMask d h w = false ↔
      ((h.val : ℝ) - ((Hp : ℝ) - 1) / 2) ^ 2 +
        ((w.val : ℝ) - ((Wp : ℝ) - 1) / 2) ^ 2 ≤ (beamstopRadius Hp Wp d) ^ 2 := by
  classical rw [beamstopMask]; split_ifs with hc <;> simp [hc]
/-- Beamstop-masked Gaussian measurement NLL ignoring masked central pixels
(`sections/5results.tex`, L352), guarded at `0 < σ`. -/
@[expose] noncomputable def maskedGaussianMeasNLL {H W Hp Wp K : ℕ} (σ d : ℝ)
    (probe : Matrix (Fin Hp) (Fin Wp) ℂ) (y : Fin K → Matrix (Fin Hp) (Fin Wp) ℝ)
    (rs : Fin K → ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) : ℝ :=
  if 0 < σ then (1 / (2 * σ ^ 2)) * ∑ k : Fin K, ∑ h : Fin Hp, ∑ w : Fin Wp,
    if beamstopMask d h w then (y k h w - forwardOp probe (rs k) x h w) ^ 2 else 0
  else 0
theorem maskedGaussianMeasNLL_def {H W Hp Wp K : ℕ} {σ : ℝ} (hσ : 0 < σ) (d : ℝ)
    (probe : Matrix (Fin Hp) (Fin Wp) ℂ) (y : Fin K → Matrix (Fin Hp) (Fin Wp) ℝ)
    (rs : Fin K → ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) :
    maskedGaussianMeasNLL σ d probe y rs x = (1 / (2 * σ ^ 2)) *
      ∑ k : Fin K, ∑ h : Fin Hp, ∑ w : Fin Wp,
        if beamstopMask d h w then (y k h w - forwardOp probe (rs k) x h w) ^ 2 else 0 := by
  rw [maskedGaussianMeasNLL, ite_eq_left_iff]
  exact fun hn ↦ absurd hσ hn
theorem maskedGaussianMeasNLL_nonneg {H W Hp Wp K : ℕ} {σ : ℝ} (hσ : 0 < σ) (d : ℝ)
    (probe : Matrix (Fin Hp) (Fin Wp) ℂ) (y : Fin K → Matrix (Fin Hp) (Fin Wp) ℝ)
    (rs : Fin K → ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) :
    0 ≤ maskedGaussianMeasNLL σ d probe y rs x := by
  rw [maskedGaussianMeasNLL_def hσ]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
theorem maskedGaussianMeasNLL_le_gaussianMeasNLL {H W Hp Wp K : ℕ} {σ : ℝ} (hσ : 0 < σ) (d : ℝ)
    (probe : Matrix (Fin Hp) (Fin Wp) ℂ) (y : Fin K → Matrix (Fin Hp) (Fin Wp) ℝ)
    (rs : Fin K → ℝ × ℝ) (x : Matrix (Fin H) (Fin W) ℂ) :
    maskedGaussianMeasNLL σ d probe y rs x ≤ gaussianMeasNLL σ probe y rs x := by
  rw [maskedGaussianMeasNLL_def hσ, gaussianMeasNLL_def hσ]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
    Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun w _ ↦ ?_) (by positivity)
  split_ifs <;> [exact le_rfl; exact sq_nonneg _]
theorem contDiff_maskedGaussianMeasNLL_joint {H W Hp Wp K : ℕ} {σ : ℝ} (hσ : 0 < σ) (d : ℝ)
    (probe : Matrix (Fin Hp) (Fin Wp) ℂ) (y : Fin K → Matrix (Fin Hp) (Fin Wp) ℝ) :
    ContDiff ℝ ⊤ (fun p : (Fin K → ℝ × ℝ) × Matrix (Fin H) (Fin W) ℂ ↦
      maskedGaussianMeasNLL σ d probe y p.1 p.2) := by
  have heq : (fun p : (Fin K → ℝ × ℝ) × Matrix (Fin H) (Fin W) ℂ ↦
        maskedGaussianMeasNLL σ d probe y p.1 p.2) =
      fun p ↦ (1 / (2 * σ ^ 2)) * ∑ k : Fin K, ∑ h : Fin Hp, ∑ w : Fin Wp,
        if beamstopMask d h w then (y k h w - forwardOp probe (p.1 k) p.2 h w) ^ 2 else 0 :=
    funext fun p ↦ maskedGaussianMeasNLL_def hσ d probe y p.1 p.2
  rw [heq]
  refine contDiff_const.mul (ContDiff.sum fun k _ ↦ ContDiff.sum fun h _ ↦
    ContDiff.sum fun w _ ↦ ?_)
  by_cases hm : beamstopMask d h w
  · simp only [hm, ↓reduceIte]
    exact (contDiff_const.sub (contDiff_forwardOp_joint_coord probe k h w)).pow 2
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]; exact contDiff_const
end MeasurementNLL

/-! ### Evaluation Metrics, `cRMS` Repair & Erratum, and Greedy Shift Registration -/
section Metrics
/-- Magnitude clipping $\min(\|x[h, w]\|, 1)$ into $[0, 1]$ (`4experiments.tex` L189--193). -/
@[expose] noncomputable def clipMag {H W : ℕ} (x : Matrix (Fin H) (Fin W) ℂ) :
    Matrix (Fin H) (Fin W) ℝ := Matrix.of fun h w ↦ min ‖x h w‖ 1
@[simp, grind =] theorem clipMag_apply {H W : ℕ} (x : Matrix (Fin H) (Fin W) ℂ)
    (h : Fin H) (w : Fin W) : clipMag x h w = min ‖x h w‖ 1 := by rfl
theorem clipMag_nonneg {H W : ℕ} (x : Matrix (Fin H) (Fin W) ℂ) (h : Fin H) (w : Fin W) :
    0 ≤ clipMag x h w := le_min (norm_nonneg _) zero_le_one
theorem clipMag_le_one {H W : ℕ} (x : Matrix (Fin H) (Fin W) ℂ) (h : Fin H) (w : Fin W) :
    clipMag x h w ≤ 1 := min_le_right _ _
theorem clipMag_phase_invariant {H W : ℕ} {c : ℂ} (hc : ‖c‖ = 1)
    (x : Matrix (Fin H) (Fin W) ℂ) : clipMag (c • x) = clipMag x := by ext h w; simp [hc]
/-- Pixelwise mean squared error between two real images, guarded at `0 < H ∧ 0 < W`. -/
@[expose] noncomputable def imgMSE {H W : ℕ} (u v : Matrix (Fin H) (Fin W) ℝ) : ℝ :=
  if 0 < H ∧ 0 < W then
    (∑ h : Fin H, ∑ w : Fin W, (u h w - v h w) ^ 2) / ((H * W : ℕ) : ℝ)
  else 0
theorem imgMSE_def {H W : ℕ} (hH : 0 < H) (hW : 0 < W) (u v : Matrix (Fin H) (Fin W) ℝ) :
    imgMSE u v = (∑ h : Fin H, ∑ w : Fin W, (u h w - v h w) ^ 2) / ((H * W : ℕ) : ℝ) := by
  rw [imgMSE, ite_eq_left_iff]; exact fun hn ↦ absurd ⟨hH, hW⟩ hn
theorem imgMSE_nonneg {H W : ℕ} (hH : 0 < H) (hW : 0 < W)
    (u v : Matrix (Fin H) (Fin W) ℝ) : 0 ≤ imgMSE u v := by
  rw [imgMSE_def hH hW]; positivity
/-- Peak signal-to-noise ratio in decibels with dynamic range `L`, guarded at
`0 < H ∧ 0 < W ∧ 0 < L`. -/
@[expose] noncomputable def psnr {H W : ℕ} (L : ℝ) (u v : Matrix (Fin H) (Fin W) ℝ) : ℝ :=
  if 0 < H ∧ 0 < W ∧ 0 < L then 10 * Real.logb 10 (L ^ 2 / imgMSE u v) else 0
theorem psnr_def {H W : ℕ} (hH : 0 < H) (hW : 0 < W) {L : ℝ} (hL : 0 < L)
    (u v : Matrix (Fin H) (Fin W) ℝ) :
    psnr L u v = 10 * Real.logb 10 (L ^ 2 / imgMSE u v) := by
  rw [psnr, ite_eq_left_iff]; exact fun hn ↦ absurd ⟨hH, hW, hL⟩ hn
/-- Amplitude PSNR between clipped estimate magnitude and ground-truth magnitude (`4experiments.tex`
L189--193). -/
@[expose] noncomputable def aPSNR {H W : ℕ} (L : ℝ) (xHat x : Matrix (Fin H) (Fin W) ℂ) : ℝ :=
  psnr L (clipMag xHat) (Matrix.of fun h w ↦ ‖x h w‖)
theorem aPSNR_def {H W : ℕ} (hH : 0 < H) (hW : 0 < W) {L : ℝ} (hL : 0 < L)
    (xHat x : Matrix (Fin H) (Fin W) ℂ) : aPSNR L xHat x =
      10 * Real.logb 10 (L ^ 2 / imgMSE (clipMag xHat) (Matrix.of fun h w ↦ ‖x h w‖)) :=
  psnr_def hH hW hL (clipMag xHat) (Matrix.of fun h w ↦ ‖x h w‖)
theorem psnr_nonneg {H W : ℕ} (hH : 0 < H) (hW : 0 < W) {L : ℝ} (hL : 0 < L)
    {u v : Matrix (Fin H) (Fin W) ℝ}
    (hmse_pos : 0 < imgMSE u v) (hmse_le : imgMSE u v ≤ L ^ 2) : 0 ≤ psnr L u v := by
  rw [psnr_def hH hW hL]; exact mul_nonneg (by norm_num)
    (Real.logb_nonneg (by norm_num) ((one_le_div hmse_pos).mpr hmse_le))
theorem aPSNR_nonneg {H W : ℕ} (hH : 0 < H) (hW : 0 < W) {L : ℝ} (hL : 0 < L)
    {xHat x : Matrix (Fin H) (Fin W) ℂ}
    (hmse_pos : 0 < imgMSE (clipMag xHat) (Matrix.of fun h w ↦ ‖x h w‖))
    (hmse_le : imgMSE (clipMag xHat) (Matrix.of fun h w ↦ ‖x h w‖) ≤ L ^ 2) :
    0 ≤ aPSNR L xHat x := psnr_nonneg hH hW hL hmse_pos hmse_le
theorem aPSNR_phase_invariant {H W : ℕ} (hH : 0 < H) (hW : 0 < W) {L : ℝ} (hL : 0 < L)
    {c d : ℂ} (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (xHat x : Matrix (Fin H) (Fin W) ℂ) :
    aPSNR L (c • xHat) (d • x) = aPSNR L xHat x := by
  have hmx : (Matrix.of fun h w ↦ ‖(d • x) h w‖) = Matrix.of fun h w ↦ ‖x h w‖ := by
    ext h w; simp [hd]
  rw [aPSNR_def hH hW hL, aPSNR_def hH hW hL, clipMag_phase_invariant hc, hmx]
/-- Empirical pixel mean of a real image, guarded at `0 < H ∧ 0 < W`. -/
@[expose] noncomputable def imgMean {H W : ℕ} (u : Matrix (Fin H) (Fin W) ℝ) : ℝ :=
  if 0 < H ∧ 0 < W then (∑ h : Fin H, ∑ w : Fin W, u h w) / ((H * W : ℕ) : ℝ) else 0
theorem imgMean_def {H W : ℕ} (hH : 0 < H) (hW : 0 < W) (u : Matrix (Fin H) (Fin W) ℝ) :
    imgMean u = (∑ h : Fin H, ∑ w : Fin W, u h w) / ((H * W : ℕ) : ℝ) := by
  rw [imgMean, ite_eq_left_iff]; exact fun hn ↦ absurd ⟨hH, hW⟩ hn
/-- Empirical pixel variance of a real image, guarded at `0 < H ∧ 0 < W`. -/
@[expose] noncomputable def imgVar {H W : ℕ} (u : Matrix (Fin H) (Fin W) ℝ) : ℝ :=
  if 0 < H ∧ 0 < W then
    (∑ h : Fin H, ∑ w : Fin W, (u h w - imgMean u) ^ 2) / ((H * W : ℕ) : ℝ)
  else 0
theorem imgVar_def {H W : ℕ} (hH : 0 < H) (hW : 0 < W) (u : Matrix (Fin H) (Fin W) ℝ) :
    imgVar u = (∑ h : Fin H, ∑ w : Fin W, (u h w - imgMean u) ^ 2) / ((H * W : ℕ) : ℝ) := by
  rw [imgVar, ite_eq_left_iff]; exact fun hn ↦ absurd ⟨hH, hW⟩ hn
/-- Empirical pixel covariance between two real images, guarded at `0 < H ∧ 0 < W`. -/
@[expose] noncomputable def imgCov {H W : ℕ} (u v : Matrix (Fin H) (Fin W) ℝ) : ℝ :=
  if 0 < H ∧ 0 < W then
    (∑ h : Fin H, ∑ w : Fin W, (u h w - imgMean u) * (v h w - imgMean v)) / ((H * W : ℕ) : ℝ)
  else 0
theorem imgCov_def {H W : ℕ} (hH : 0 < H) (hW : 0 < W) (u v : Matrix (Fin H) (Fin W) ℝ) :
    imgCov u v = (∑ h : Fin H, ∑ w : Fin W,
      (u h w - imgMean u) * (v h w - imgMean v)) / ((H * W : ℕ) : ℝ) := by
  rw [imgCov, ite_eq_left_iff]; exact fun hn ↦ absurd ⟨hH, hW⟩ hn
/-- Global 1-window `SSIM`, guarded at `0 < H ∧ 0 < W ∧ 0 < c₁ ∧ 0 < c₂`. -/
@[expose] noncomputable def ssim {H W : ℕ} (c₁ c₂ : ℝ) (u v : Matrix (Fin H) (Fin W) ℝ) : ℝ :=
  if 0 < H ∧ 0 < W ∧ 0 < c₁ ∧ 0 < c₂ then
    ((2 * imgMean u * imgMean v + c₁) * (2 * imgCov u v + c₂)) /
      ((imgMean u ^ 2 + imgMean v ^ 2 + c₁) * (imgVar u + imgVar v + c₂))
  else 0
theorem ssim_def {H W : ℕ} (hH : 0 < H) (hW : 0 < W) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (u v : Matrix (Fin H) (Fin W) ℝ) :
    ssim c₁ c₂ u v = ((2 * imgMean u * imgMean v + c₁) * (2 * imgCov u v + c₂)) /
      ((imgMean u ^ 2 + imgMean v ^ 2 + c₁) * (imgVar u + imgVar v + c₂)) := by
  rw [ssim, ite_eq_left_iff]; exact fun hn ↦ absurd ⟨hH, hW, hc₁, hc₂⟩ hn
/-- Global 1-window amplitude SSIM between clipped estimate magnitude and ground-truth magnitude. -/
@[expose] noncomputable def aSSIM {H W : ℕ} (c₁ c₂ : ℝ) (xHat x : Matrix (Fin H) (Fin W) ℂ) : ℝ :=
  ssim c₁ c₂ (clipMag xHat) (Matrix.of fun h w ↦ ‖x h w‖)
theorem aSSIM_def {H W : ℕ} (hH : 0 < H) (hW : 0 < W) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (xHat x : Matrix (Fin H) (Fin W) ℂ) :
    aSSIM c₁ c₂ xHat x =
      ((2 * imgMean (clipMag xHat) * imgMean (Matrix.of fun h w ↦ ‖x h w‖) + c₁) *
          (2 * imgCov (clipMag xHat) (Matrix.of fun h w ↦ ‖x h w‖) + c₂)) /
        ((imgMean (clipMag xHat) ^ 2 + imgMean (Matrix.of fun h w ↦ ‖x h w‖) ^ 2 + c₁) *
          (imgVar (clipMag xHat) + imgVar (Matrix.of fun h w ↦ ‖x h w‖) + c₂)) :=
  ssim_def hH hW hc₁ hc₂ (clipMag xHat) (Matrix.of fun h w ↦ ‖x h w‖)
private lemma imgVar_nonneg {H W : ℕ} (hH : 0 < H) (hW : 0 < W) (u : Matrix (Fin H) (Fin W) ℝ) :
    0 ≤ imgVar u := by
  rw [imgVar_def hH hW]; positivity
private lemma two_mul_abs_imgCov_le {H W : ℕ} (hH : 0 < H) (hW : 0 < W)
    (u v : Matrix (Fin H) (Fin W) ℝ) : |2 * imgCov u v| ≤ imgVar u + imgVar v := by
  rw [imgCov_def hH hW, imgVar_def hH hW, imgVar_def hH hW, mul_div_assoc', abs_div,
    abs_of_nonneg (Nat.cast_nonneg (H * W) : 0 ≤ ((H * W : ℕ) : ℝ)), ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ abs_le.mpr
      ⟨by nlinarith [sq_nonneg ((u h w - imgMean u) + (v h w - imgMean v))],
       by nlinarith [sq_nonneg ((u h w - imgMean u) - (v h w - imgMean v))]⟩))
theorem abs_ssim_le_one {H W : ℕ} (hH : 0 < H) (hW : 0 < W) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (u v : Matrix (Fin H) (Fin W) ℝ) : |ssim c₁ c₂ u v| ≤ 1 := by
  rw [ssim_def hH hW hc₁ hc₂]
  have hd1 : 0 < imgMean u ^ 2 + imgMean v ^ 2 + c₁ := by positivity
  have hd2 : 0 < imgVar u + imgVar v + c₂ := by
    linarith [imgVar_nonneg hH hW u, imgVar_nonneg hH hW v]
  have h1 : |2 * imgMean u * imgMean v + c₁| ≤ imgMean u ^ 2 + imgMean v ^ 2 + c₁ :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (imgMean u + imgMean v)],
      by nlinarith [sq_nonneg (imgMean u - imgMean v)]⟩
  rw [abs_div, abs_of_pos (mul_pos hd1 hd2), div_le_one (mul_pos hd1 hd2), abs_mul]
  exact mul_le_mul h1 (abs_le.mpr ⟨by linarith [(abs_le.mp (two_mul_abs_imgCov_le hH hW u v)).1],
    by linarith [(abs_le.mp (two_mul_abs_imgCov_le hH hW u v)).2]⟩) (abs_nonneg _) hd1.le
theorem abs_aSSIM_le_one {H W : ℕ} (hH : 0 < H) (hW : 0 < W) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (xHat x : Matrix (Fin H) (Fin W) ℂ) : |aSSIM c₁ c₂ xHat x| ≤ 1 :=
  abs_ssim_le_one hH hW hc₁ hc₂ _ _
theorem aSSIM_le_one {H W : ℕ} (hH : 0 < H) (hW : 0 < W) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (xHat x : Matrix (Fin H) (Fin W) ℂ) : aSSIM c₁ c₂ xHat x ≤ 1 :=
  (abs_le.mp (abs_aSSIM_le_one hH hW hc₁ hc₂ xHat x)).2
theorem aSSIM_nonneg_of_cov_nonneg {H W : ℕ} (hH : 0 < H) (hW : 0 < W) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) {xHat x : Matrix (Fin H) (Fin W) ℂ}
    (hcov : 0 ≤ imgCov (clipMag xHat) (Matrix.of fun h w ↦ ‖x h w‖)) :
    0 ≤ aSSIM c₁ c₂ xHat x := by
  rw [aSSIM_def hH hW hc₁ hc₂]
  have hm {u : Matrix (Fin H) (Fin W) ℝ} (hu : ∀ h w, 0 ≤ u h w) : 0 ≤ imgMean u := by
    rw [imgMean_def hH hW]; exact div_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hu _ _) (by positivity)
  have hm1 := hm (clipMag_nonneg xHat)
  have hm2 := hm (u := Matrix.of fun h w ↦ ‖x h w‖) fun _ _ ↦ by simp
  have hv1 := imgVar_nonneg hH hW (clipMag xHat)
  have hv2 := imgVar_nonneg hH hW (Matrix.of fun h w ↦ ‖x h w‖)
  exact div_nonneg (mul_nonneg (by nlinarith) (by linarith))
    (mul_pos (by positivity) (by linarith)).le
theorem ssim_self {H W : ℕ} (hH : 0 < H) (hW : 0 < W) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (u : Matrix (Fin H) (Fin W) ℝ) : ssim c₁ c₂ u u = 1 := by
  rw [ssim_def hH hW hc₁ hc₂,
    show imgCov u u = imgVar u by simp only [imgCov_def hH hW, imgVar_def hH hW, sq],
    div_eq_one_iff_eq (mul_pos (by positivity) (by linarith [imgVar_nonneg hH hW u])).ne']
  ring
theorem aSSIM_self {H W : ℕ} (hH : 0 < H) (hW : 0 < W) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {x : Matrix (Fin H) (Fin W) ℂ} (hx : ∀ h w, ‖x h w‖ ≤ 1) : aSSIM c₁ c₂ x x = 1 := by
  have heq : clipMag x = Matrix.of fun h w ↦ ‖x h w‖ := by ext h w; simp [min_eq_left (hx h w)]
  simpa only [aSSIM, heq] using ssim_self hH hW hc₁ hc₂ (Matrix.of fun h w ↦ ‖x h w‖)
theorem aSSIM_phase_invariant {H W : ℕ} (hH : 0 < H) (hW : 0 < W) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) {c d : ℂ} (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (xHat x : Matrix (Fin H) (Fin W) ℂ) :
    aSSIM c₁ c₂ (c • xHat) (d • x) = aSSIM c₁ c₂ xHat x := by
  have hmx : (Matrix.of fun h w ↦ ‖(d • x) h w‖) = Matrix.of fun h w ↦ ‖x h w‖ := by
    ext h w; simp [hd]
  rw [aSSIM_def hH hW hc₁ hc₂, aSSIM_def hH hW hc₁ hc₂, clipMag_phase_invariant hc, hmx]
/-- Optimal complex empirical scaling factor $\gamma$ minimizing $\|x - \gamma \hat{x}\|_F^2$. -/
@[expose] noncomputable def cRMSOptFactor {H W : ℕ} (xHat x : Matrix (Fin H) (Fin W) ℂ) : ℂ :=
  (∑ h : Fin H, ∑ w : Fin W, x h w * star (xHat h w)) /
    ((∑ h : Fin H, ∑ w : Fin W, ‖xHat h w‖ ^ 2 : ℝ) : ℂ)
theorem cRMSOptFactor_def {H W : ℕ} (xHat x : Matrix (Fin H) (Fin W) ℂ) :
    cRMSOptFactor xHat x = (∑ h : Fin H, ∑ w : Fin W, x h w * star (xHat h w)) /
      ((∑ h : Fin H, ∑ w : Fin W, ‖xHat h w‖ ^ 2 : ℝ) : ℂ) :=
  rfl
private lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [← Complex.normSq_eq_norm_sq]; exact (Complex.mul_conj z).symm
private lemma sum_norm_sq_pos_of_ne_zero {H W : ℕ} {m : Matrix (Fin H) (Fin W) ℂ} (hm : m ≠ 0) :
    0 < ∑ h : Fin H, ∑ w : Fin W, ‖m h w‖ ^ 2 := by
  obtain ⟨h₀, w₀, hw₀⟩ : ∃ h w, m h w ≠ 0 := by
    by_contra h0; push Not at h0; exact hm (Matrix.ext h0)
  exact lt_of_lt_of_le (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hw₀))
    ((Finset.single_le_sum (f := fun w ↦ ‖m h₀ w‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ w₀)).trans (Finset.single_le_sum (f := fun h ↦ ∑ w : Fin W, ‖m h w‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ h₀)))
theorem sum_normSq_sub_smul_eq {H W : ℕ} (xHat x : Matrix (Fin H) (Fin W) ℂ) (γ' : ℂ) :
    ∑ h : Fin H, ∑ w : Fin W, ‖x h w - γ' * xHat h w‖ ^ 2 =
      (∑ h : Fin H, ∑ w : Fin W, ‖x h w - cRMSOptFactor xHat x * xHat h w‖ ^ 2) +
        ‖cRMSOptFactor xHat x - γ'‖ ^ 2 * ∑ h : Fin H, ∑ w : Fin W, ‖xHat h w‖ ^ 2 := by
  by_cases hx : xHat = 0
  · subst hx; simp [cRMSOptFactor]
  have hShat_ne : ((∑ h : Fin H, ∑ w : Fin W, ‖xHat h w‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sum_norm_sq_pos_of_ne_zero hx).ne'
  set γ := cRMSOptFactor xHat x
  have horth : ∑ h : Fin H, ∑ w : Fin W, (x h w - γ * xHat h w) * star (xHat h w) = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ← ofReal_norm_sq,
      ← Complex.ofReal_sum]
    dsimp only [γ]; rw [cRMSOptFactor, div_mul_cancel₀ _ hShat_ne, sub_self]
  have horth_conj : ∑ h : Fin H, ∑ w : Fin W, star (x h w - γ * xHat h w) * xHat h w = 0 := by
    simpa [star_sum, star_mul', mul_comm] using congrArg star horth
  rw [← Complex.ofReal_inj]
  simp_rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum, ofReal_norm_sq,
    show ∀ h w, (x h w - γ' * xHat h w) * star (x h w - γ' * xHat h w) =
      (x h w - γ * xHat h w) * star (x h w - γ * xHat h w) +
        (γ - γ') * (star (x h w - γ * xHat h w) * xHat h w) +
        star (γ - γ') * ((x h w - γ * xHat h w) * star (xHat h w)) +
        ((γ - γ') * star (γ - γ')) * (xHat h w * star (xHat h w)) by
      intro h w
      rw [show x h w - γ' * xHat h w = (x h w - γ * xHat h w) + (γ - γ') * xHat h w by ring,
        star_add, star_mul']; ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, horth, horth_conj, mul_zero, add_zero]
theorem cRMSOptFactor_isMinOn {H W : ℕ} (xHat x : Matrix (Fin H) (Fin W) ℂ) :
    IsMinOn (fun γ' : ℂ ↦ ∑ h : Fin H, ∑ w : Fin W, ‖x h w - γ' * xHat h w‖ ^ 2)
      univ (cRMSOptFactor xHat x) := fun γ' _ ↦
  show _ ≤ ∑ h : Fin H, ∑ w : Fin W, ‖x h w - γ' * xHat h w‖ ^ 2 from by
    rw [sum_normSq_sub_smul_eq xHat x γ']; exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
theorem sum_normSq_sub_cRMSOptFactor {H W : ℕ} (xHat x : Matrix (Fin H) (Fin W) ℂ) :
    ∑ h : Fin H, ∑ w : Fin W, ‖x h w - cRMSOptFactor xHat x * xHat h w‖ ^ 2 ≤
      ∑ h : Fin H, ∑ w : Fin W, ‖x h w‖ ^ 2 := by
  simpa using cRMSOptFactor_isMinOn xHat x (mem_univ 0)
/-- Repaired complex root-mean-square error metric $E_0(\hat{x}, x)$ of Maiden & Rodenburg
(2009), invariant to global scale and phase. -/
@[expose] noncomputable def cRMS {H W : ℕ} (xHat x : Matrix (Fin H) (Fin W) ℂ) : ℝ :=
  Real.sqrt ((∑ h : Fin H, ∑ w : Fin W, ‖x h w - cRMSOptFactor xHat x * xHat h w‖ ^ 2) /
    (∑ h : Fin H, ∑ w : Fin W, ‖x h w‖ ^ 2))
theorem cRMS_def {H W : ℕ} (xHat x : Matrix (Fin H) (Fin W) ℂ) :
    cRMS xHat x = Real.sqrt ((∑ h : Fin H, ∑ w : Fin W,
      ‖x h w - cRMSOptFactor xHat x * xHat h w‖ ^ 2) / (∑ h : Fin H, ∑ w : Fin W, ‖x h w‖ ^ 2)) :=
  rfl
theorem cRMS_nonneg {H W : ℕ} (xHat x : Matrix (Fin H) (Fin W) ℂ) : 0 ≤ cRMS xHat x :=
  Real.sqrt_nonneg _
theorem cRMS_le_one {H W : ℕ} {xHat x : Matrix (Fin H) (Fin W) ℂ} (hx : x ≠ 0) :
    cRMS xHat x ≤ 1 := by
  rw [cRMS, Real.sqrt_le_one]
  exact (div_le_one (sum_norm_sq_pos_of_ne_zero hx)).mpr (sum_normSq_sub_cRMSOptFactor xHat x)
theorem cRMS_eq_zero_iff {H W : ℕ} {xHat x : Matrix (Fin H) (Fin W) ℂ} (hx : x ≠ 0) :
    cRMS xHat x = 0 ↔ ∃ c : ℂ, x = c • xHat := by
  have hden := sum_norm_sq_pos_of_ne_zero hx
  constructor
  · intro hz
    rw [cRMS, Real.sqrt_eq_zero (div_nonneg (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hden.le), div_eq_zero_iff,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _] at hz
    refine ⟨cRMSOptFactor xHat x, Matrix.ext fun h w ↦ sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        ((hz.resolve_right hden.ne') h (Finset.mem_univ h)) w (Finset.mem_univ w))))⟩
  · rintro ⟨c, rfl⟩
    have hmin : ∑ h : Fin H, ∑ w : Fin W,
        ‖(c • xHat) h w - cRMSOptFactor xHat (c • xHat) * xHat h w‖ ^ 2 ≤ 0 :=
      (cRMSOptFactor_isMinOn xHat (c • xHat) (mem_univ c)).trans_eq (by simp)
    rw [cRMS, le_antisymm hmin (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _), zero_div, Real.sqrt_zero]
theorem cRMS_smul {H W : ℕ} {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0)
    {xHat x : Matrix (Fin H) (Fin W) ℂ} (hx : x ≠ 0) : cRMS (c • xHat) (d • x) = cRMS xHat x := by
  have hopt : cRMSOptFactor (c • xHat) (d • x) * c = d * cRMSOptFactor xHat x := by
    have hnum : ∑ h : Fin H, ∑ w : Fin W, (d • x) h w * star ((c • xHat) h w) =
        d * star c * ∑ h : Fin H, ∑ w : Fin W, x h w * star (xHat h w) := by
      simp_rw [Matrix.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hden : ((∑ h : Fin H, ∑ w : Fin W, ‖(c • xHat) h w‖ ^ 2 : ℝ) : ℂ) =
        (c * star c) * ((∑ h : Fin H, ∑ w : Fin W, ‖xHat h w‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum,
        Complex.ofReal_mul, ofReal_norm_sq]
    rw [cRMSOptFactor, hnum, hden, cRMSOptFactor]
    by_cases hS : ((∑ h : Fin H, ∑ w : Fin W, ‖xHat h w‖ ^ 2 : ℝ) : ℂ) = 0
    · simp [hS]
    · field_simp [hc, star_ne_zero.mpr hc, hS]
  have hnum : ∑ h : Fin H, ∑ w : Fin W,
      ‖(d • x) h w - cRMSOptFactor (c • xHat) (d • x) * (c • xHat) h w‖ ^ 2 =
      ‖d‖ ^ 2 * ∑ h : Fin H, ∑ w : Fin W, ‖x h w - cRMSOptFactor xHat x * xHat h w‖ ^ 2 := by
    simp_rw [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hopt, mul_assoc d,
      ← mul_sub, norm_mul, mul_pow]
  have hden : ∑ h : Fin H, ∑ w : Fin W, ‖(d • x) h w‖ ^ 2 =
      ‖d‖ ^ 2 * ∑ h : Fin H, ∑ w : Fin W, ‖x h w‖ ^ 2 := by
    simp_rw [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  have hx_pos := sum_norm_sq_pos_of_ne_zero hx
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hd)
  rw [cRMS, cRMS, hnum, hden]
  congr 1
  rw [div_eq_div_iff (mul_pos hd_pos hx_pos).ne' hx_pos.ne']
  ring
/-- Literal `cRMS` formula from `sections/4experiments.tex` (L195--199) omitting the square and
outer square root. -/
@[expose] noncomputable def cRMSPaperLit {H W : ℕ} (xHat x : Matrix (Fin H) (Fin W) ℂ) : ℝ :=
  (∑ h : Fin H, ∑ w : Fin W, ‖x h w - cRMSOptFactor xHat x * xHat h w‖) /
    (∑ h : Fin H, ∑ w : Fin W, ‖x h w‖ ^ 2)
theorem cRMSPaperLit_def {H W : ℕ} (xHat x : Matrix (Fin H) (Fin W) ℂ) :
    cRMSPaperLit xHat x = (∑ h : Fin H, ∑ w : Fin W, ‖x h w - cRMSOptFactor xHat x * xHat h w‖) /
      (∑ h : Fin H, ∑ w : Fin W, ‖x h w‖ ^ 2) :=
  rfl
theorem cRMS_paper_erratum_witness :
    let xHat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 1 else 0
    let x : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    xHat ≠ 0 ∧ x ≠ 0 ∧
      cRMSPaperLit ((2 : ℂ) • xHat) ((2 : ℂ) • x) ≠ cRMSPaperLit xHat x ∧
      1 < cRMSPaperLit ((1 / 4 : ℂ) • xHat) ((1 / 4 : ℂ) • x) := by
  intro xHat x
  have hval (c : ℝ) (hc : 0 < c) : cRMSPaperLit ((c : ℂ) • xHat) ((c : ℂ) • x) = 1 / c := by
    have hopt : cRMSOptFactor ((c : ℂ) • xHat) ((c : ℂ) • x) = 1 / 2 := by
      simp [cRMSOptFactor, Fin.sum_univ_two, xHat, x, Complex.conj_ofReal, sq_abs]
      field_simp [hc.ne']; ring
    have h2 : ((c : ℂ) - 2⁻¹ * (c : ℂ) = ((c / 2 : ℝ) : ℂ)) ∧
        (-(2⁻¹ * (c : ℂ)) = ((-c / 2 : ℝ) : ℂ)) := by constructor <;> (push_cast; ring)
    rw [cRMSPaperLit, hopt]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      xHat, x, mul_one, mul_zero, sub_zero, zero_sub, norm_zero, zero_add, add_zero,
      zero_pow two_ne_zero, one_div, h2.1, h2.2, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_neg, abs_two, abs_of_pos hc, ↓reduceIte, zero_ne_one, one_ne_zero]
    field_simp [hc.ne']; ring
  have hv1 := hval 1 one_pos; simp only [Complex.ofReal_one, one_smul] at hv1
  have hv2 := hval 2 two_pos; norm_num at hv2
  have hv4 := hval (1 / 4) (by norm_num); norm_num at hv4
  exact ⟨fun h ↦ by simpa [xHat] using congr_fun (congr_fun h 0) 0,
    fun h ↦ by simpa [x] using congr_fun (congr_fun h 0) 0,
    by rw [hv1, hv2]; norm_num, by rw [hv4]; norm_num⟩
/-- Membership in the `3 × 3` pixel box centered at `r` (`4experiments.tex` L207). -/
@[expose] def inPosBox (rHat r : ℝ × ℝ) : Prop := |rHat.1 - r.1| ≤ 3 / 2 ∧ |rHat.2 - r.2| ≤ 3 / 2
theorem inPosBox_def (rHat r : ℝ × ℝ) :
    inPosBox rHat r = (|rHat.1 - r.1| ≤ 3 / 2 ∧ |rHat.2 - r.2| ≤ 3 / 2) :=
  rfl
/-- Count of recovered scan positions within the `3 × 3` pixel box (`4experiments.tex` L207). -/
@[expose] noncomputable def posCorrect {K : ℕ} (rHat r : Fin K → ℝ × ℝ) : ℕ :=
  @Finset.card (Fin K) (@Finset.filter (Fin K) (fun k ↦ inPosBox (rHat k) (r k))
    (Classical.decPred _) Finset.univ)
theorem posCorrect_def {K : ℕ} (rHat r : Fin K → ℝ × ℝ) :
    posCorrect rHat r = @Finset.card (Fin K)
      (@Finset.filter (Fin K) (fun k ↦ inPosBox (rHat k) (r k))
        (Classical.decPred _) Finset.univ) :=
  rfl
theorem posCorrect_le {K : ℕ} (rHat r : Fin K → ℝ × ℝ) : posCorrect rHat r ≤ K :=
  (@Finset.card_filter_le (Fin K) Finset.univ _ (Classical.decPred _)).trans_eq (Finset.card_fin K)
theorem posCorrect_add_const {K : ℕ} (rHat r : Fin K → ℝ × ℝ) (δ : ℝ × ℝ) :
    posCorrect (fun k ↦ ((rHat k).1 + δ.1, (rHat k).2 + δ.2))
      (fun k ↦ ((r k).1 + δ.1, (r k).2 + δ.2)) = posCorrect rHat r := by
  classical
  rw [posCorrect, posCorrect]; congr 1; ext k
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, inPosBox, add_sub_add_right_eq_sub]
theorem posCorrect_self {K : ℕ} (r : Fin K → ℝ × ℝ) : posCorrect r r = K := by
  classical
  rw [posCorrect, Finset.filter_true_of_mem fun _ _ ↦ (by simp [inPosBox]; norm_num),
    Finset.card_fin]
/-- Circular integer pixel shift on `Matrix (Fin H) (Fin W) ℂ` (`4experiments.tex` L209). -/
@[expose] def circShiftImg {H W : ℕ} (s : ℤ × ℤ) (x : Matrix (Fin H) (Fin W) ℂ) :
    Matrix (Fin H) (Fin W) ℂ := Matrix.of fun h w ↦
  x ⟨Int.natMod ((h.val : ℤ) + s.1) H, Int.natMod_lt (Fin.pos h).ne'⟩
    ⟨Int.natMod ((w.val : ℤ) + s.2) W, Int.natMod_lt (Fin.pos w).ne'⟩
theorem circShiftImg_def {H W : ℕ} (s : ℤ × ℤ) (x : Matrix (Fin H) (Fin W) ℂ) :
    circShiftImg s x = Matrix.of fun h w ↦
      x ⟨Int.natMod ((h.val : ℤ) + s.1) H, Int.natMod_lt (Fin.pos h).ne'⟩
        ⟨Int.natMod ((w.val : ℤ) + s.2) W, Int.natMod_lt (Fin.pos w).ne'⟩ :=
  rfl
/-- Candidate integer shift grid `[-20, 20] × [-20, 20]` for greedy registration. -/
@[expose] def shiftSearchGrid : Finset (ℤ × ℤ) :=
  Finset.Icc (-20 : ℤ) 20 ×ˢ Finset.Icc (-20 : ℤ) 20
theorem shiftSearchGrid_def :
    shiftSearchGrid = Finset.Icc (-20 : ℤ) 20 ×ˢ Finset.Icc (-20 : ℤ) 20 :=
  rfl
private lemma zero_mem_shiftSearchGrid : (0, 0) ∈ shiftSearchGrid := by simp [shiftSearchGrid]
theorem shiftSearchGrid_nonempty : shiftSearchGrid.Nonempty := ⟨(0, 0), zero_mem_shiftSearchGrid⟩
/-- Squared amplitude error between circularly shifted estimate `xHat` and reference `x`. -/
@[expose] noncomputable def magShiftError {H W : ℕ} (xHat x : Matrix (Fin H) (Fin W) ℂ)
    (s : ℤ × ℤ) : ℝ := ∑ h : Fin H, ∑ w : Fin W, (‖circShiftImg s xHat h w‖ - ‖x h w‖) ^ 2
theorem magShiftError_def {H W : ℕ} (xHat x : Matrix (Fin H) (Fin W) ℂ) (s : ℤ × ℤ) :
    magShiftError xHat x s =
      ∑ h : Fin H, ∑ w : Fin W, (‖circShiftImg s xHat h w‖ - ‖x h w‖) ^ 2 :=
  rfl
theorem magShiftError_nonneg {H W : ℕ} (xHat x : Matrix (Fin H) (Fin W) ℂ) (s : ℤ × ℤ) :
    0 ≤ magShiftError xHat x s := by rw [magShiftError]; positivity
theorem magShiftError_phase_invariant {H W : ℕ} {c d : ℂ} (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (xHat x : Matrix (Fin H) (Fin W) ℂ) (s : ℤ × ℤ) :
    magShiftError (c • xHat) (d • x) s = magShiftError xHat x s := by
  simp [magShiftError, circShiftImg, hc, hd]
/-- Optimal integer shift on `[-20, 20]²` minimizing `magShiftError` (`4experiments.tex` L209). -/
@[expose] noncomputable def greedyShiftReg {H W : ℕ} (xHat x : Matrix (Fin H) (Fin W) ℂ) : ℤ × ℤ :=
  (Finset.exists_min_image shiftSearchGrid (magShiftError xHat x) shiftSearchGrid_nonempty).choose
theorem greedyShiftReg_def {H W : ℕ} (xHat x : Matrix (Fin H) (Fin W) ℂ) :
    greedyShiftReg xHat x = (Finset.exists_min_image shiftSearchGrid (magShiftError xHat x)
      shiftSearchGrid_nonempty).choose :=
  rfl
theorem greedyShiftReg_mem {H W : ℕ} (xHat x : Matrix (Fin H) (Fin W) ℂ) :
    greedyShiftReg xHat x ∈ shiftSearchGrid :=
  (Finset.exists_min_image shiftSearchGrid _ shiftSearchGrid_nonempty).choose_spec.1
theorem greedyShiftReg_isMin {H W : ℕ} (xHat x : Matrix (Fin H) (Fin W) ℂ)
    {s : ℤ × ℤ} (hs : s ∈ shiftSearchGrid) :
    magShiftError xHat x (greedyShiftReg xHat x) ≤ magShiftError xHat x s :=
  (Finset.exists_min_image shiftSearchGrid _ shiftSearchGrid_nonempty).choose_spec.2 s hs
/-- Circularly registered reconstructed image `circShiftImg (greedyShiftReg xHat x) xHat`. -/
@[expose] noncomputable def registerImg {H W : ℕ} (xHat x : Matrix (Fin H) (Fin W) ℂ) :
    Matrix (Fin H) (Fin W) ℂ := circShiftImg (greedyShiftReg xHat x) xHat
theorem registerImg_def {H W : ℕ} (xHat x : Matrix (Fin H) (Fin W) ℂ) :
    registerImg xHat x = circShiftImg (greedyShiftReg xHat x) xHat :=
  rfl
/-- Translated scan positions compensating for `greedyShiftReg xHat x`. -/
@[expose] noncomputable def registerPos {H W K : ℕ} (xHat x : Matrix (Fin H) (Fin W) ℂ)
    (rHat : Fin K → ℝ × ℝ) : Fin K → ℝ × ℝ :=
  fun k ↦ ((rHat k).1 - (greedyShiftReg xHat x).1, (rHat k).2 - (greedyShiftReg xHat x).2)
theorem registerPos_def {H W K : ℕ} (xHat x : Matrix (Fin H) (Fin W) ℂ) (rHat : Fin K → ℝ × ℝ) :
    registerPos xHat x rHat = fun k ↦
      ((rHat k).1 - (greedyShiftReg xHat x).1, (rHat k).2 - (greedyShiftReg xHat x).2) :=
  rfl
theorem magShiftError_registerImg_le_zero {H W : ℕ} (xHat x : Matrix (Fin H) (Fin W) ℂ) :
    magShiftError xHat x (greedyShiftReg xHat x) ≤ magShiftError xHat x (0, 0) :=
  greedyShiftReg_isMin xHat x zero_mem_shiftSearchGrid
end Metrics

end Papers.arxiv_2509_25269
