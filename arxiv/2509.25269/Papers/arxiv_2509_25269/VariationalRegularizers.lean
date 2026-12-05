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
public import Papers.arxiv_2509_25269.PriorsAndMetrics
public import Papers.arxiv_2509_25269.VariationalBayes
public import TauCeti.Analysis.Convex.EffectiveDomain

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Position-Blind Ptychography: Hilbert Carriers and Variational Regularizers

Canonical Hilbert carriers and extended-real regularizers supporting the Section 3.3
(`sections/3_01_cvg_analysis.tex`) convergence analysis of `arXiv:2509.25269v1`:

1. **Canonical Hilbert carriers**: `PosEuclidean`, `posRealEquiv`, `ImgVarHilbert`,
   `PosVarHilbert`, `imgVarMean`, `imgVarStd`, `posVarMean`, `posVarStd`.
2. **Huber-TV regularizers**: linear growth (`complexHuberTV_linear_growth`), integrability
   and continuity of expected variational Huber-TV (`integrable_complexHuberTV_imgGaussian`,
   `expectedHuberTV`, `continuous_expectedHuberTV`), extended-real variational Huber-TV
   (`imgHuberTVVarReg`, `_ne_bot`, `_isProper`, `lowerSemicontinuous_imgHuberTVVarReg`,
   `convex_epigraph_imgHuberTVVarReg`), and Hilbert-space Huber-TV (`imgHuberTVHilbertReg`,
   `convexOn_imgHuberTVHilbertReg`, `hasLipschitzGrad_imgHuberTVHilbertReg`).
3. **Position log-barrier and general Gaussian variational regularizers**: Hilbert-space position
   log-barrier (`posLogBarrierHilbertReg`, `_isProper`, `lowerSemicontinuous_`, `convex_epigraph_`,
   `isCompact_sublevel_`), extended-real Gaussian variational image and position regularizers
   (`imgVarErealReg`, `posVarErealReg`, `_isProper`, `lowerSemicontinuous_and_convex_*`), and
   `posLogBarrier_gaussian_lintegral_eq_top` proving improperness (`⊤`) of compactly supported
   log-concave priors under Gaussian variational families.
-/

@[expose] public section

namespace Papers.arxiv_2509_25269

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Canonical Hilbert Carriers for Variational and Position Blocks -/

section HilbertCarriers

/-- Real Euclidean space $\mathbb{R}^{K \times 2}$ for $K$ scan positions. -/
abbrev PosEuclidean (K : ℕ) : Type := EuclideanSpace ℝ (Fin K × Fin 2)

/-- Real-linear topological equivalence identifying `Fin K → ℝ × ℝ` with `PosEuclidean K`. -/
noncomputable def posRealEquiv (K : ℕ) : (Fin K → ℝ × ℝ) ≃L[ℝ] PosEuclidean K :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun rs ↦ WithLp.toLp 2 fun p : Fin K × Fin 2 ↦
        if p.2 = 0 then (rs p.1).1 else (rs p.1).2
      invFun := fun v k ↦ (v (k, 0), v (k, 1))
      left_inv := fun rs ↦ by ext k <;> rfl
      right_inv := fun v ↦ by
        apply PiLp.ext
        rintro ⟨k, j⟩
        fin_cases j <;> rfl
      map_add' := fun rs₁ rs₂ ↦ by
        apply PiLp.ext
        rintro ⟨k, j⟩
        fin_cases j <;> simp
      map_smul' := fun c rs ↦ by
        apply PiLp.ext
        rintro ⟨k, j⟩
        fin_cases j <;> simp }

@[simp] theorem posRealEquiv_apply {K : ℕ} (rs : Fin K → ℝ × ℝ) (k : Fin K) :
    posRealEquiv K rs (k, 0) = (rs k).1 ∧ posRealEquiv K rs (k, 1) = (rs k).2 :=
  ⟨rfl, rfl⟩

@[simp] theorem posRealEquiv_symm_apply {K : ℕ} (v : PosEuclidean K) (k : Fin K) :
    (posRealEquiv K).symm v k = (v (k, 0), v (k, 1)) :=
  rfl

/-- Real Hilbert space encoding the image Gaussian variational parameters $(\mu_\chi, \sigma_\chi)$.
-/
abbrev ImgVarHilbert (H W : ℕ) : Type :=
  WithLp 2 (ImgEuclidean H W × EuclideanSpace ℝ (Fin H × Fin W))

/-- Real Hilbert space encoding position Gaussian variational parameters $(\mu_\rho, \sigma_\rho)$.
-/
abbrev PosVarHilbert (K : ℕ) : Type :=
  WithLp 2 (PosEuclidean K × EuclideanSpace ℝ (Fin K))

/-- Decoded complex object mean matrix $\mu_\chi \in \mathbb{C}^{H \times W}$. -/
noncomputable def imgVarMean {H W : ℕ} (χ : ImgVarHilbert H W) : Matrix (Fin H) (Fin W) ℂ :=
  (imgRealEquiv H W).symm χ.ofLp.1

/-- Decoded pixelwise isotropic image standard deviation $\sigma_\chi \in \mathbb{R}^{H \times W}$.
-/
def imgVarStd {H W : ℕ} (χ : ImgVarHilbert H W) : Fin H × Fin W → ℝ :=
  fun hw ↦ χ.ofLp.2 hw

/-- Decoded scan-position mean array $\mu_\rho \in \mathbb{R}^{K \times 2}$. -/
def posVarMean {K : ℕ} (ρ : PosVarHilbert K) : Fin K → Fin 2 → ℝ :=
  fun k j ↦ ρ.ofLp.1 (k, j)

/-- Decoded per-position isotropic standard deviation $\sigma_\rho \in \mathbb{R}^K$. -/
def posVarStd {K : ℕ} (ρ : PosVarHilbert K) : Fin K → ℝ :=
  fun k ↦ ρ.ofLp.2 k

end HilbertCarriers

/-! ### 2. Huber-TV Growth, Continuity, and Variational/Hilbert Regularizers -/

section HuberTVRegularizer

private lemma sum_diff_next_norm_le {N : ℕ} (f : Fin N → ℂ) :
    ∑ i : Fin N, (if hi : i.val + 1 < N then ‖f i - f ⟨i.val + 1, hi⟩‖ else (0 : ℝ)) ≤
      2 * ∑ i : Fin N, ‖f i‖ := by
  cases N with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc]
    have hlast : (if hi : (Fin.last n).val + 1 < n + 1 then
        ‖f (Fin.last n) - f ⟨(Fin.last n).val + 1, hi⟩‖ else (0 : ℝ)) = 0 := by
      split_ifs with hl
      · exact absurd hl (by simp)
      · rfl
    rw [hlast, add_zero]
    calc ∑ i : Fin n, (if hi : i.castSucc.val + 1 < n + 1 then
            ‖f i.castSucc - f ⟨i.castSucc.val + 1, hi⟩‖ else (0 : ℝ))
        ≤ ∑ i : Fin n, (‖f i.castSucc‖ + ‖f i.succ‖) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs with hi
          · exact norm_sub_le (f i.castSucc) (f i.succ)
          · exact absurd (Nat.succ_lt_succ i.isLt) hi
      _ = ∑ i : Fin n, ‖f i.castSucc‖ + ∑ i : Fin n, ‖f i.succ‖ := Finset.sum_add_distrib
      _ ≤ ∑ i : Fin (n + 1), ‖f i‖ + ∑ i : Fin (n + 1), ‖f i‖ := by
          gcongr
          · rw [Fin.sum_univ_castSucc]; exact le_add_of_nonneg_right (norm_nonneg _)
          · rw [Fin.sum_univ_succ]; exact le_add_of_nonneg_left (norm_nonneg _)
      _ = 2 * ∑ i : Fin (n + 1), ‖f i‖ := (two_mul _).symm

theorem complexHuberTV_linear_growth {H W : ℕ} {α : ℝ} (hα : 0 < α)
    (x : Matrix (Fin H) (Fin W) ℂ) :
    0 ≤ complexHuberTV α x ∧
      complexHuberTV α x ≤ 4 * ∑ h : Fin H, ∑ w : Fin W, ‖x h w‖ := by
  refine ⟨complexHuberTV_nonneg hα x, ?_⟩
  have hsub := (complexTV_sub_complexHuberTV_le hα x).1
  have htv_le : complexTV x ≤
      ∑ h : Fin H, ∑ w : Fin W, (‖imgDiffH x h w‖ + ‖imgDiffV x h w‖) := by
    refine Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun w _ ↦ ?_
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by
      nlinarith [norm_nonneg (imgDiffH x h w), norm_nonneg (imgDiffV x h w)]⟩
  have hdiffH : ∑ h : Fin H, ∑ w : Fin W, ‖imgDiffH x h w‖ ≤
      2 * ∑ h : Fin H, ∑ w : Fin W, ‖x h w‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    calc ∑ w : Fin W, ‖imgDiffH x h w‖
        = ∑ w : Fin W,
            (if hw : w.val + 1 < W then ‖x h w - x h ⟨w.val + 1, hw⟩‖ else (0 : ℝ)) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [imgDiffH_def]
          split_ifs <;> simp
      _ ≤ 2 * ∑ w : Fin W, ‖x h w‖ := sum_diff_next_norm_le (fun w ↦ x h w)
  have hdiffV : ∑ h : Fin H, ∑ w : Fin W, ‖imgDiffV x h w‖ ≤
      2 * ∑ h : Fin H, ∑ w : Fin W, ‖x h w‖ := by
    rw [Finset.sum_comm]
    have hle : ∑ w : Fin W, ∑ h : Fin H, ‖imgDiffV x h w‖ ≤
        ∑ w : Fin W, 2 * ∑ h : Fin H, ‖x h w‖ := by
      refine Finset.sum_le_sum fun w _ ↦ ?_
      calc ∑ h : Fin H, ‖imgDiffV x h w‖
          = ∑ h : Fin H,
              (if hh : h.val + 1 < H then ‖x h w - x ⟨h.val + 1, hh⟩ w‖ else (0 : ℝ)) := by
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            rw [imgDiffV_def]
            split_ifs <;> simp
        _ ≤ 2 * ∑ h : Fin H, ‖x h w‖ := sum_diff_next_norm_le (fun h ↦ x h w)
    calc ∑ w : Fin W, ∑ h : Fin H, ‖imgDiffV x h w‖
        ≤ ∑ w : Fin W, 2 * ∑ h : Fin H, ‖x h w‖ := hle
      _ = 2 * ∑ w : Fin W, ∑ h : Fin H, ‖x h w‖ := (Finset.mul_sum ..).symm
      _ = 2 * ∑ h : Fin H, ∑ w : Fin W, ‖x h w‖ := by rw [Finset.sum_comm]
  have hsum : ∑ h : Fin H, ∑ w : Fin W, (‖imgDiffH x h w‖ + ‖imgDiffV x h w‖) =
      (∑ h : Fin H, ∑ w : Fin W, ‖imgDiffH x h w‖) +
        (∑ h : Fin H, ∑ w : Fin W, ‖imgDiffV x h w‖) := by
    simp_rw [Finset.sum_add_distrib]
  linarith

private lemma continuous_complexHuberTV {H W : ℕ} {α : ℝ} (hα : 0 < α) :
    Continuous (complexHuberTV (H := H) (W := W) α) := by
  have hc := (hasLipschitzGrad_complexHuberTV (H := H) (W := W) hα).continuous.comp
    (imgRealEquiv H W).continuous
  exact hc.congr fun x ↦ by simp

private lemma integrable_norm_imgGaussian {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Integrable (fun z : ι → ℂ ↦ ‖z‖) (imgGaussianMeasure (ι := ι) 0 1) := by
  rw [imgGaussianMeasure_def]
  exact (IsGaussian.memLp_two_id.integrable one_le_two).norm

theorem integrable_complexHuberTV_imgGaussian {H W : ℕ} {α : ℝ} (hα : 0 < α)
    (μ : Fin H × Fin W → ℂ) (σ : Fin H × Fin W → ℝ) :
    Integrable (fun z : Fin H × Fin W → ℂ ↦
        complexHuberTV α (Matrix.of fun h w ↦ μ (h, w) + (σ (h, w) : ℂ) * z (h, w)))
      (imgGaussianMeasure (ι := Fin H × Fin W) 0 1) := by
  let f : (Fin H × Fin W → ℂ) → ℝ := fun z ↦
    complexHuberTV α (Matrix.of fun h w ↦ μ (h, w) + (σ (h, w) : ℂ) * z (h, w))
  have hcont : Continuous f :=
    (continuous_complexHuberTV hα).comp (continuous_matrix fun h w ↦ by fun_prop)
  have hid : Integrable (fun z : Fin H × Fin W → ℂ ↦ 4 * ∑ p : Fin H × Fin W,
      (‖μ p‖ + |σ p| * ‖z‖)) (imgGaussianMeasure (ι := Fin H × Fin W) 0 1) :=
    ((integrable_finsetSum Finset.univ fun p _ ↦
      (integrable_const _).add (integrable_norm_imgGaussian.const_mul _))).const_mul 4
  refine hid.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  have hg := complexHuberTV_linear_growth hα
    (Matrix.of fun h w ↦ μ (h, w) + (σ (h, w) : ℂ) * z (h, w))
  rw [Real.norm_of_nonneg hg.1]
  refine hg.2.trans ?_
  rw [← Fintype.sum_prod_type']
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (by positivity)
  have hzp : ‖z p‖ ≤ ‖z‖ := norm_le_pi_norm z p
  calc ‖μ p + (σ p : ℂ) * z p‖
      ≤ ‖μ p‖ + ‖(σ p : ℂ) * z p‖ := norm_add_le _ _
    _ = ‖μ p‖ + |σ p| * ‖z p‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖μ p‖ + |σ p| * ‖z‖ := by gcongr

/-- Scaled expected Huber-TV functional over the image Gaussian variational family. -/
noncomputable def expectedHuberTV {H W : ℕ} (α lamImg : ℝ) (χ : ImgVarHilbert H W) : ℝ :=
  lamImg * ∫ z : Fin H × Fin W → ℂ,
    complexHuberTV α (Matrix.of fun h w ↦
      imgVarMean χ h w + (imgVarStd χ (h, w) : ℂ) * z (h, w))
    ∂(imgGaussianMeasure (ι := Fin H × Fin W) 0 1)

theorem continuous_expectedHuberTV {H W : ℕ} {α : ℝ} (hα : 0 < α) (lamImg : ℝ) :
    Continuous (expectedHuberTV (H := H) (W := W) α lamImg) := by
  refine continuous_const.mul ?_
  rw [continuous_iff_continuousAt]
  intro χ₀
  let F : ImgVarHilbert H W → (Fin H × Fin W → ℂ) → ℝ := fun χ z ↦
    complexHuberTV α (Matrix.of fun h w ↦
      imgVarMean χ h w + (imgVarStd χ (h, w) : ℂ) * z (h, w))
  let R₀ : ℝ := ‖χ₀‖ + 1
  let bound : (Fin H × Fin W → ℂ) → ℝ := fun z ↦
    4 * ∑ _p : Fin H × Fin W, (2 * R₀ + R₀ * ‖z‖)
  have hF_meas : ∀ᶠ χ in 𝓝 χ₀,
      AEStronglyMeasurable (F χ) (imgGaussianMeasure (ι := Fin H × Fin W) 0 1) :=
    Eventually.of_forall fun χ ↦ ((continuous_complexHuberTV hα).comp
      (continuous_matrix fun h w ↦ by fun_prop)).aestronglyMeasurable
  have h_bound : ∀ᶠ χ in 𝓝 χ₀, ∀ᵐ z ∂(imgGaussianMeasure (ι := Fin H × Fin W) 0 1),
      ‖F χ z‖ ≤ bound z := by
    filter_upwards [Metric.ball_mem_nhds χ₀ one_pos] with χ hχ
    have hχ_norm : ‖χ‖ ≤ R₀ := by
      have htri : ‖χ‖ ≤ ‖χ - χ₀‖ + ‖χ₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (χ - χ₀) χ₀
      linarith [Metric.mem_ball.mp hχ, dist_eq_norm χ χ₀]
    have h1_norm : ‖χ.ofLp.1‖ ≤ R₀ := by
      have hsq : ‖χ.ofLp.1‖ ^ 2 ≤ ‖χ‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _)
      exact (by nlinarith [norm_nonneg χ.ofLp.1, norm_nonneg χ] : ‖χ.ofLp.1‖ ≤ ‖χ‖).trans hχ_norm
    have h2_norm : ‖χ.ofLp.2‖ ≤ R₀ := by
      have hsq : ‖χ.ofLp.2‖ ^ 2 ≤ ‖χ‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _)
      exact (by nlinarith [norm_nonneg χ.ofLp.2, norm_nonneg χ] : ‖χ.ofLp.2‖ ≤ ‖χ‖).trans hχ_norm
    refine ae_of_all _ fun z ↦ ?_
    have hg := complexHuberTV_linear_growth hα
      (Matrix.of fun h w ↦ imgVarMean χ h w + (imgVarStd χ (h, w) : ℂ) * z (h, w))
    rw [Real.norm_of_nonneg hg.1]
    refine hg.2.trans ?_
    rw [← Fintype.sum_prod_type']
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun hw _ ↦ ?_) (by positivity)
    have hre : |χ.ofLp.1 (Sum.inl hw)| ≤ R₀ := by
      simpa using (PiLp.norm_apply_le χ.ofLp.1 (Sum.inl hw)).trans h1_norm
    have him : |χ.ofLp.1 (Sum.inr hw)| ≤ R₀ := by
      simpa using (PiLp.norm_apply_le χ.ofLp.1 (Sum.inr hw)).trans h1_norm
    have hmu : ‖imgVarMean χ hw.1 hw.2‖ ≤ 2 * R₀ := by
      rw [imgVarMean, imgRealEquiv_symm_apply]
      calc ‖(χ.ofLp.1 (Sum.inl hw) : ℂ) + (χ.ofLp.1 (Sum.inr hw) : ℂ) * Complex.I‖
          ≤ ‖(χ.ofLp.1 (Sum.inl hw) : ℂ)‖ + ‖(χ.ofLp.1 (Sum.inr hw) : ℂ) * Complex.I‖ :=
            norm_add_le _ _
        _ = |χ.ofLp.1 (Sum.inl hw)| + |χ.ofLp.1 (Sum.inr hw)| := by simp [Complex.norm_real]
        _ ≤ 2 * R₀ := by linarith
    have hsig : |imgVarStd χ hw| ≤ R₀ := by
      simpa [imgVarStd] using (PiLp.norm_apply_le χ.ofLp.2 hw).trans h2_norm
    have hz : ‖z hw‖ ≤ ‖z‖ := norm_le_pi_norm z hw
    calc ‖imgVarMean χ hw.1 hw.2 + (imgVarStd χ hw : ℂ) * z hw‖
        ≤ ‖imgVarMean χ hw.1 hw.2‖ + ‖(imgVarStd χ hw : ℂ) * z hw‖ := norm_add_le _ _
      _ = ‖imgVarMean χ hw.1 hw.2‖ + |imgVarStd χ hw| * ‖z hw‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * R₀ + R₀ * ‖z‖ := by gcongr
  have hbound_int : Integrable bound (imgGaussianMeasure (ι := Fin H × Fin W) 0 1) :=
    ((integrable_finsetSum Finset.univ fun _ _ ↦
      (integrable_const _).add (integrable_norm_imgGaussian.const_mul _))).const_mul 4
  have hF_cont : ∀ᵐ z ∂(imgGaussianMeasure (ι := Fin H × Fin W) 0 1),
      ContinuousAt (fun χ ↦ F χ z) χ₀ := by
    have hfst : Continuous (fun χ : ImgVarHilbert H W ↦ χ.ofLp.1) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (ImgEuclidean H W)
        (EuclideanSpace ℝ (Fin H × Fin W))).continuous.fst
    have hsnd : Continuous (fun χ : ImgVarHilbert H W ↦ χ.ofLp.2) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (ImgEuclidean H W)
        (EuclideanSpace ℝ (Fin H × Fin W))).continuous.snd
    have hmean : ∀ h w, Continuous (fun χ : ImgVarHilbert H W ↦ imgVarMean χ h w) := fun h w ↦
      (continuous_apply w).comp ((continuous_apply h).comp ((imgRealEquiv H W).symm.continuous.comp
        hfst))
    have hstd : ∀ hw, Continuous (fun χ : ImgVarHilbert H W ↦ imgVarStd χ hw) := fun hw ↦
      (PiLp.continuous_apply 2 (fun _ : Fin H × Fin W ↦ ℝ) hw).comp hsnd
    refine ae_of_all _ fun z ↦ ((continuous_complexHuberTV hα).comp
      (continuous_matrix fun h w ↦ (hmean h w).add ((Complex.continuous_ofReal.comp
        (hstd (h, w))).mul continuous_const))).continuousAt
  exact continuousAt_of_dominated hF_meas h_bound hbound_int hF_cont

private noncomputable def negTwoLogEreal (t : ℝ) : EReal :=
  if 0 < t then ((-2 * Real.log t : ℝ) : EReal) else ⊤

private lemma negTwoLogEreal_ne_bot (t : ℝ) : negTwoLogEreal t ≠ ⊥ := by
  rw [negTwoLogEreal]
  split_ifs
  · exact EReal.coe_ne_bot _
  · exact top_ne_bot

private lemma sum_negTwoLogEreal_ne_bot {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ a ∈ s, negTwoLogEreal (f a)) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b t hb iht =>
    rw [Finset.sum_insert hb, ne_eq, EReal.add_eq_bot_iff, not_or]
    exact ⟨negTwoLogEreal_ne_bot _, iht⟩

private lemma lowerSemicontinuous_negTwoLogEreal : LowerSemicontinuous negTwoLogEreal := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  induction a using EReal.rec with
  | bot =>
    have hemp : negTwoLogEreal ⁻¹' Set.Iic ⊥ = ∅ := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff]
      exact ⟨fun h ↦ negTwoLogEreal_ne_bot t h, False.elim⟩
    rw [hemp]
    exact isClosed_empty
  | top => simp
  | coe r =>
    have hpre : negTwoLogEreal ⁻¹' Set.Iic (r : EReal) = Set.Ici (Real.exp (-r / 2)) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici, negTwoLogEreal]
      split_ifs with ht
      · rw [EReal.coe_le_coe_iff,
          show -2 * Real.log t ≤ r ↔ -r / 2 ≤ Real.log t from
            ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
          Real.le_log_iff_exp_le ht]
      · simp only [top_le_iff, EReal.coe_ne_top, false_iff, not_le]
        exact lt_of_le_of_lt (not_lt.mp ht) (Real.exp_pos _)
    rw [hpre]
    exact isClosed_Ici

private lemma lowerSemicontinuous_sum_negTwoLogEreal {H σIdx : Type*} [TopologicalSpace H]
    (f : H → σIdx → ℝ) (hf : ∀ i, Continuous (fun x ↦ f x i)) (s : Finset σIdx) :
    LowerSemicontinuous (fun x ↦ ∑ i ∈ s, negTwoLogEreal (f x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const.lowerSemicontinuous
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (lowerSemicontinuous_negTwoLogEreal.comp (hf a)).add' ih fun x ↦
      EReal.continuousAt_add (Or.inr (sum_negTwoLogEreal_ne_bot t (f x)))
        (Or.inl (negTwoLogEreal_ne_bot _))

/-- Extended-real variational Huber-TV image regularizer $\mathcal{F}_2(\chi)$ on
`ImgVarHilbert H W`, taking $+\infty$ outside the positive-variance orthant $\{\sigma_\chi > 0\}$.
-/
noncomputable def imgHuberTVVarReg (H W : ℕ) (α lamImg : ℝ) (χ : ImgVarHilbert H W) : EReal :=
  if ∀ hw, 0 < imgVarStd χ hw then
    ((imgF2 (fun x : Fin H × Fin W → ℂ ↦ lamImg * complexHuberTV α (Matrix.of (Function.curry x)))
      (Function.uncurry (imgVarMean χ)) (imgVarStd χ) : ℝ) : EReal)
  else ⊤

theorem imgHuberTVVarReg_def (H W : ℕ) (α lamImg : ℝ) (χ : ImgVarHilbert H W) :
    imgHuberTVVarReg H W α lamImg χ =
      if ∀ hw, 0 < imgVarStd χ hw then
        ((imgF2 (fun x : Fin H × Fin W → ℂ ↦
            lamImg * complexHuberTV α (Matrix.of (Function.curry x)))
          (Function.uncurry (imgVarMean χ)) (imgVarStd χ) : ℝ) : EReal)
      else ⊤ :=
  rfl

theorem imgHuberTVVarReg_ne_bot (H W : ℕ) (α lamImg : ℝ) (χ : ImgVarHilbert H W) :
    imgHuberTVVarReg H W α lamImg χ ≠ ⊥ := by
  rw [imgHuberTVVarReg]
  split_ifs
  · exact EReal.coe_ne_bot _
  · exact top_ne_bot

theorem imgHuberTVVarReg_isProper (H W : ℕ) (α lamImg : ℝ) :
    TauCeti.IsProper (imgHuberTVVarReg H W α lamImg) := by
  refine TauCeti.isProper_iff.mpr ⟨imgHuberTVVarReg_ne_bot H W α lamImg,
    WithLp.toLp 2 (0, WithLp.toLp 2 fun _ ↦ 1), ?_⟩
  have hpos : ∀ hw, 0 < imgVarStd (WithLp.toLp 2 ((0 : ImgEuclidean H W),
      WithLp.toLp 2 fun _ : Fin H × Fin W ↦ (1 : ℝ))) hw := fun _ ↦ one_pos
  simp [imgHuberTVVarReg, hpos]

theorem lowerSemicontinuous_imgHuberTVVarReg (H W : ℕ) {α : ℝ} (hα : 0 < α) (lamImg : ℝ) :
    LowerSemicontinuous (imgHuberTVVarReg H W α lamImg) := by
  classical
  let c : ℝ := -((H * W : ℕ) : ℝ) * Real.log (Real.pi * Real.exp 1)
  have hsnd : Continuous (fun χ : ImgVarHilbert H W ↦ χ.ofLp.2) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (ImgEuclidean H W)
      (EuclideanSpace ℝ (Fin H × Fin W))).continuous.snd
  have hsum_lsc := lowerSemicontinuous_sum_negTwoLogEreal (imgVarStd (H := H) (W := W))
    (fun hw ↦ (PiLp.continuous_apply 2 (fun _ : Fin H × Fin W ↦ ℝ) hw).comp hsnd) Finset.univ
  have htot : imgHuberTVVarReg H W α lamImg = fun χ ↦
      ((expectedHuberTV α lamImg χ + c : ℝ) : EReal) +
        ∑ hw : Fin H × Fin W, negTwoLogEreal (imgVarStd χ hw) := by
    ext χ
    by_cases hpos : ∀ hw, 0 < imgVarStd χ hw
    · have hsum_coe : (∑ hw : Fin H × Fin W, negTwoLogEreal (imgVarStd χ hw)) =
          ((-2 * ∑ hw : Fin H × Fin W, Real.log (imgVarStd χ hw) : ℝ) : EReal) := by
        have hterm (hw : Fin H × Fin W) : negTwoLogEreal (imgVarStd χ hw) =
            ((-2 * Real.log (imgVarStd χ hw) : ℝ) : EReal) := by
          rw [negTwoLogEreal]
          exact ite_eq_left_iff.mpr fun h ↦ absurd (hpos hw) h
        simp_rw [hterm]
        rw [Finset.mul_sum, ← Real.coe_toERealAddHom]
        simpa [Real.coe_toERealAddHom] using
          (map_sum Real.toERealAddHom (fun hw ↦ -2 * Real.log (imgVarStd χ hw)) Finset.univ).symm
      rw [imgHuberTVVarReg, ite_eq_left_iff.mpr fun h ↦ absurd hpos h, hsum_coe, ← EReal.coe_add]
      congr 1
      simp only [imgF2_def, imgGaussEntropy_def, expectedHuberTV, c, Fintype.card_prod,
        Fintype.card_fin, Real.log_pow, Nat.cast_ofNat, Finset.mul_sum]
      have hmap : Continuous (fun z : Fin H × Fin W → ℂ ↦
          fun i ↦ Function.uncurry (imgVarMean χ) i + (imgVarStd χ i : ℂ) * z i) :=
        continuous_pi fun i ↦ continuous_const.add (continuous_const.mul (continuous_apply i))
      have hint_meas : AEStronglyMeasurable
          (fun x : Fin H × Fin W → ℂ ↦
            lamImg * complexHuberTV α (Matrix.of (Function.curry x)))
          (imgGaussianMeasure (Function.uncurry (imgVarMean χ)) (imgVarStd χ)) :=
        (((continuous_complexHuberTV hα).comp
          (continuous_matrix fun h w ↦ continuous_apply (h, w))).const_mul
            lamImg).aestronglyMeasurable
      have hint_eq : (∫ x, lamImg * complexHuberTV α (Matrix.of (Function.curry x))
          ∂imgGaussianMeasure (Function.uncurry (imgVarMean χ)) (imgVarStd χ)) =
          lamImg * ∫ z : Fin H × Fin W → ℂ, complexHuberTV α (Matrix.of fun h w ↦
            imgVarMean χ h w + (imgVarStd χ (h, w) : ℂ) * z (h, w))
          ∂(imgGaussianMeasure (ι := Fin H × Fin W) 0 1) := by
        rw [← map_add_mul_imgGaussianMeasure_zero_one (Function.uncurry (imgVarMean χ))
          (imgVarStd χ), integral_map hmap.aemeasurable
          (by rw [map_add_mul_imgGaussianMeasure_zero_one]; exact hint_meas)]
        rw [integral_const_mul]
        rfl
      simp_rw [show ∀ i : Fin H × Fin W, -2 * Real.log (imgVarStd χ i) =
        -(2 * Real.log (imgVarStd χ i)) from fun _ ↦ by ring]
      rw [hint_eq, Finset.sum_neg_distrib]
      ring
    · obtain ⟨hw₀, hle⟩ := not_forall.mp hpos
      have hterm_top : negTwoLogEreal (imgVarStd χ hw₀) = ⊤ := by
        rw [negTwoLogEreal]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hle
      have hsum_top : (∑ hw : Fin H × Fin W, negTwoLogEreal (imgVarStd χ hw)) = ⊤ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ hw₀), hterm_top,
          EReal.top_add_of_ne_bot (sum_negTwoLogEreal_ne_bot _ _)]
      rw [imgHuberTVVarReg, ite_eq_right_iff.mpr fun h ↦ absurd h hpos, hsum_top, EReal.coe_add_top]
  rw [htot]
  exact ((continuous_coe_real_ereal.comp
    ((continuous_expectedHuberTV hα lamImg).add continuous_const)).lowerSemicontinuous).add'
    hsum_lsc (fun _ ↦ EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _))
      (Or.inl (EReal.coe_ne_bot _)))

theorem convex_epigraph_imgHuberTVVarReg (H W : ℕ) {α lamImg : ℝ} (hα : 0 < α)
    (hlam : 0 ≤ lamImg) :
    Convex ℝ { p : ImgVarHilbert H W × ℝ | imgHuberTVVarReg H W α lamImg p.1 ≤ p.2 } := by
  classical
  let e : ImgVarHilbert H W ≃ₗ[ℝ] ((Fin H × Fin W → ℂ) × (Fin H × Fin W → ℝ)) :=
    { toFun := fun χ ↦ (Function.uncurry (imgVarMean χ), imgVarStd χ)
      invFun := fun p ↦ WithLp.toLp 2 (imgRealEquiv H W (Matrix.of (Function.curry p.1)),
        WithLp.toLp 2 p.2)
      left_inv := fun χ ↦ by
        apply WithLp.ofLp_injective (p := 2)
        apply Prod.ext
        · dsimp only
          have hm : Matrix.of (Function.curry (Function.uncurry (imgVarMean χ))) =
              (imgRealEquiv H W).symm χ.ofLp.1 := by
            ext h w; rfl
          rw [hm, ContinuousLinearEquiv.apply_symm_apply]
        · rfl
      right_inv := fun p ↦ by
        apply Prod.ext
        · ext ⟨h, w⟩
          change ((imgRealEquiv H W).symm (imgRealEquiv H W (Matrix.of (Function.curry p.1)))) h w =
            p.1 (h, w)
          rw [ContinuousLinearEquiv.symm_apply_apply]; rfl
        · rfl
      map_add' := fun χ₁ χ₂ ↦ by
        apply Prod.ext
        · ext ⟨h, w⟩
          change ((imgRealEquiv H W).symm (χ₁ + χ₂).ofLp.1) h w =
            ((imgRealEquiv H W).symm χ₁.ofLp.1) h w + ((imgRealEquiv H W).symm χ₂.ofLp.1) h w
          rw [WithLp.ofLp_add, Prod.fst_add, map_add]; rfl
        · rfl
      map_smul' := fun c χ ↦ by
        apply Prod.ext
        · ext ⟨h, w⟩
          change ((imgRealEquiv H W).symm (c • χ).ofLp.1) h w =
            c • ((imgRealEquiv H W).symm χ.ofLp.1) h w
          rw [WithLp.ofLp_smul, Prod.smul_fst, map_smul]; rfl
        · rfl }
  let U : (Fin H × Fin W → ℂ) → ℝ :=
    fun x ↦ lamImg * complexHuberTV α (Matrix.of (Function.curry x))
  have hU_conv : ConvexOn ℝ Set.univ U := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hc := (convexOn_complexHuberTV (H := H) (W := W) hα).2
      (Set.mem_univ (Matrix.of (Function.curry x)))
      (Set.mem_univ (Matrix.of (Function.curry y))) ha hb hab
    have hsmul : Matrix.of (Function.curry (a • x + b • y)) =
        a • Matrix.of (Function.curry x) + b • Matrix.of (Function.curry y) := by
      ext h w; simp [Complex.real_smul]
    dsimp only [U]
    rw [hsmul]
    dsimp only [smul_eq_mul] at hc ⊢
    nlinarith
  have hU_meas : Measurable U :=
    ((continuous_complexHuberTV hα).comp
      (continuous_matrix fun _ _ ↦ continuous_apply _)).measurable.const_mul _
  have hU_int : ∀ (μ : Fin H × Fin W → ℂ) (σ : Fin H × Fin W → ℝ),
      Integrable (fun z ↦ U (fun i ↦ μ i + (σ i : ℂ) * z i))
        (imgGaussianMeasure (ι := Fin H × Fin W) 0 1) :=
    fun μ σ ↦ (integrable_complexHuberTV_imgGaussian hα μ σ).const_mul lamImg
  have hF2 := (F2_convexOn hU_conv hU_meas hU_int).comp_linearMap e.toLinearMap
  change ConvexOn ℝ { χ : ImgVarHilbert H W | ∀ hw, 0 < imgVarStd χ hw }
    ((fun p ↦ imgF2 U p.1 p.2) ∘ e) at hF2
  convert TauCeti.convexOn_iff_convex_epigraph_ite.1 hF2 using 3
  simp [imgHuberTVVarReg, e, U]

/-- Hilbert-space Huber-TV regularizer `lamImg * complexHuberTV α` on `ImgEuclidean H W`. -/
noncomputable def imgHuberTVHilbertReg (H W : ℕ) (α lamImg : ℝ) (u : ImgEuclidean H W) : ℝ :=
  lamImg * complexHuberTV α ((imgRealEquiv H W).symm u)

theorem imgHuberTVHilbertReg_def (H W : ℕ) (α lamImg : ℝ) (u : ImgEuclidean H W) :
    imgHuberTVHilbertReg H W α lamImg u = lamImg * complexHuberTV α ((imgRealEquiv H W).symm u) :=
  rfl

theorem convexOn_imgHuberTVHilbertReg (H W : ℕ) {α lamImg : ℝ} (hα : 0 < α)
    (hlam : 0 ≤ lamImg) : ConvexOn ℝ Set.univ (imgHuberTVHilbertReg H W α lamImg) := by
  have hc := (convexOn_complexHuberTV (H := H) (W := W) hα).comp_linearMap
    (imgRealEquiv H W).symm.toLinearMap
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hxy := hc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [imgHuberTVHilbertReg, Function.comp_apply, LinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_toLinearEquiv, smul_eq_mul] at hxy ⊢
  nlinarith

theorem hasLipschitzGrad_imgHuberTVHilbertReg (H W : ℕ) {α lamImg : ℝ} (hα : 0 < α)
    (hlam : 0 ≤ lamImg) :
    TauCeti.HasLipschitzGrad (lamImg * (8 / α)) (imgHuberTVHilbertReg H W α lamImg)
      (fun u ↦ lamImg • complexHuberTVGrad α u) := by
  have hbase := hasLipschitzGrad_complexHuberTV (H := H) (W := W) hα
  refine ⟨mul_nonneg hlam hbase.nonneg, fun u ↦ ?_, fun u v ↦ ?_⟩
  · have hd := (hbase.hasFDerivAt u).const_smul lamImg
    refine hd.congr_fderiv ?_
    ext w
    simp [innerSL_apply_apply]
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hlam]
    calc lamImg * ‖complexHuberTVGrad α u - complexHuberTVGrad α v‖
        ≤ lamImg * (8 / α * ‖u - v‖) := mul_le_mul_of_nonneg_left (hbase.lipschitz u v) hlam
      _ = (lamImg * (8 / α)) * ‖u - v‖ := by ring

end HuberTVRegularizer

/-! ### 3. Position Log-Barrier and Variational Position Regularizers -/

section PositionRegularizers

/-- Hilbert-space position log-barrier regularizer on `PosEuclidean K` via `posRealEquiv K`. -/
noncomputable def posLogBarrierHilbertReg {K : ℕ} (H W : ℕ) (l lamPos : ℝ)
    (v : PosEuclidean K) : EReal :=
  posLogBarrierPriorVec H W l lamPos ((posRealEquiv K).symm v)

theorem posLogBarrierHilbertReg_def {K : ℕ} (H W : ℕ) (l lamPos : ℝ) (v : PosEuclidean K) :
    posLogBarrierHilbertReg H W l lamPos v =
      posLogBarrierPriorVec H W l lamPos ((posRealEquiv K).symm v) :=
  rfl

private lemma sum_ereal_ne_top {α : Type*} (s : Finset α) (f : α → EReal)
    (hf : ∀ a ∈ s, f a ≠ ⊤) : (∑ a ∈ s, f a) ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b t hb iht =>
    rw [Finset.sum_insert hb]
    exact EReal.add_ne_top (hf b (Finset.mem_insert_self b t))
      (iht fun a ha ↦ hf a (Finset.mem_insert_of_mem ha))

theorem posLogBarrierHilbertReg_ne_top_of_mem {K : ℕ} (H W : ℕ) (l : ℝ) {lamPos : ℝ}
    (hlam : 0 ≤ lamPos) {v : PosEuclidean K}
    (hv : ∀ k, posTransform H W l ((posRealEquiv K).symm v k) ∈
      Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) :
    posLogBarrierHilbertReg H W l lamPos v ≠ ⊤ := by
  rw [posLogBarrierHilbertReg, posLogBarrierPriorVec_def]
  refine sum_ereal_ne_top Finset.univ _ fun k _ ↦ ?_
  rw [posLogBarrierPrior_def]
  rcases hlam.eq_or_lt with rfl | _
  · simp
  · have h2d : logBarrier2D (posTransform H W l ((posRealEquiv K).symm v k)) < ⊤ :=
      logBarrier2D_lt_top_iff.mpr (hv k)
    lift logBarrier2D (posTransform H W l ((posRealEquiv K).symm v k)) to ℝ using
      ⟨h2d.ne, logBarrier2D_ne_bot _⟩ with r
    rw [← EReal.coe_mul]
    exact EReal.coe_ne_top _

theorem posLogBarrierHilbertReg_isProper {K : ℕ} (H W : ℕ) (l : ℝ) {lamPos : ℝ}
    (hlam : 0 ≤ lamPos) : TauCeti.IsProper (posLogBarrierHilbertReg (K := K) H W l lamPos) := by
  have hp := posLogBarrierPriorVec_isProper (K := K) H W l hlam
  refine TauCeti.isProper_iff.mpr ⟨fun v ↦ hp.ne_bot _,
    posRealEquiv K (fun _ ↦ ((H : ℝ) / 2, (W : ℝ) / 2)), ?_⟩
  rw [posLogBarrierHilbertReg, ContinuousLinearEquiv.symm_apply_apply]
  simp [posLogBarrierPriorVec_def, posLogBarrierPrior_def, posTransform_def]

theorem lowerSemicontinuous_posLogBarrierHilbertReg {K : ℕ} (H W : ℕ) (l : ℝ) {lamPos : ℝ}
    (hlam : 0 ≤ lamPos) :
    LowerSemicontinuous (posLogBarrierHilbertReg (K := K) H W l lamPos) :=
  (lowerSemicontinuous_posLogBarrierPriorVec H W l hlam).comp (posRealEquiv K).symm.continuous

theorem convex_epigraph_posLogBarrierHilbertReg {K : ℕ} (H W : ℕ) (l : ℝ) {lamPos : ℝ}
    (hlam : 0 ≤ lamPos) :
    Convex ℝ { p : PosEuclidean K × ℝ | posLogBarrierHilbertReg H W l lamPos p.1 ≤ p.2 } := by
  have hpre : { p : PosEuclidean K × ℝ | posLogBarrierHilbertReg H W l lamPos p.1 ≤ p.2 } =
      ((posRealEquiv K).symm.toLinearMap.prodMap LinearMap.id) ⁻¹'
        { q : (Fin K → ℝ × ℝ) × ℝ | posLogBarrierPriorVec H W l lamPos q.1 ≤ q.2 } := by
    ext ⟨v, t⟩
    rfl
  rw [hpre]
  exact (convex_epigraph_posLogBarrierPriorVec H W l hlam).linear_preimage _

theorem isCompact_sublevel_posLogBarrierHilbertReg {K : ℕ} (H W : ℕ) {l lamPos : ℝ}
    (hl : 0 < l) (hpos : 0 < lamPos) (α : EReal) (hα : α < ⊤) :
    IsCompact { v : PosEuclidean K | posLogBarrierHilbertReg H W l lamPos v ≤ α } := by
  have hc := isCompact_sublevel_posLogBarrierPriorVec (K := K) H W hl hpos α hα
  have him : { v : PosEuclidean K | posLogBarrierHilbertReg H W l lamPos v ≤ α } =
      (posRealEquiv K) '' { rs : Fin K → ℝ × ℝ | posLogBarrierPriorVec H W l lamPos rs ≤ α } := by
    ext v
    refine ⟨fun hv ↦ ⟨(posRealEquiv K).symm v, hv, (posRealEquiv K).apply_symm_apply v⟩, ?_⟩
    rintro ⟨rs, hrs, rfl⟩
    simpa [posLogBarrierHilbertReg] using hrs
  rw [him]
  exact hc.image (posRealEquiv K).continuous

private lemma integrable_sq_eval_posGaussian {K : ℕ} (p : Fin K × Fin 2) :
    Integrable (fun z : Fin K × Fin 2 → ℝ ↦ |z p| ^ 2) (posGaussianMeasure (K := K) 0 1) := by
  have hmp := measurePreserving_eval (fun _ : Fin K × Fin 2 ↦ (gaussianReal (0 : ℝ) 1 : Measure ℝ))
    p
  have hm2 : MemLp id 2 (gaussianReal (0 : ℝ) 1) := memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hi : Integrable (fun t : ℝ ↦ |t| ^ 2) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs] using hm2.integrable_sq
  have heq_m : posGaussianMeasure (K := K) 0 1 =
      Measure.pi fun _ : Fin K × Fin 2 ↦ (gaussianReal (0 : ℝ) 1 : Measure ℝ) := by
    rw [posGaussianMeasure_def]; congr 1; ext q; simp
  rw [heq_m]
  exact hmp.integrable_comp_of_integrable hi

/-- Extended-real variational position regularizer $\mathcal{F}_3(\rho)$ on `PosVarHilbert K`,
taking $+\infty$ outside the positive-variance orthant $\{\sigma_\rho > 0\}$. -/
noncomputable def posVarErealReg {K : ℕ} (U_r : (Fin K × Fin 2 → ℝ) → ℝ)
    (ρ : PosVarHilbert K) : EReal :=
  if ∀ k, 0 < posVarStd ρ k then
    ((posF3 U_r (posVarMean ρ) (posVarStd ρ) : ℝ) : EReal)
  else ⊤

theorem posVarErealReg_def {K : ℕ} (U_r : (Fin K × Fin 2 → ℝ) → ℝ) (ρ : PosVarHilbert K) :
    posVarErealReg U_r ρ =
      if ∀ k, 0 < posVarStd ρ k then
        ((posF3 U_r (posVarMean ρ) (posVarStd ρ) : ℝ) : EReal)
      else ⊤ :=
  rfl

theorem posVarErealReg_isProper {K : ℕ} (U_r : (Fin K × Fin 2 → ℝ) → ℝ) :
    TauCeti.IsProper (posVarErealReg (K := K) U_r) := by
  refine TauCeti.isProper_iff.mpr ⟨fun ρ ↦ ?_,
    WithLp.toLp 2 (0, WithLp.toLp 2 fun _ ↦ 1), ?_⟩
  · rw [posVarErealReg]
    split_ifs
    · exact EReal.coe_ne_bot _
    · exact top_ne_bot
  · have hpos : ∀ k, 0 < posVarStd (WithLp.toLp 2 ((0 : PosEuclidean K),
        WithLp.toLp 2 fun _ : Fin K ↦ (1 : ℝ))) k := fun _ ↦ one_pos
    simp [posVarErealReg, hpos]

theorem lowerSemicontinuous_and_convex_posVarErealReg {K : ℕ}
    {U_r : (Fin K × Fin 2 → ℝ) → ℝ} (hconv : ConvexOn ℝ Set.univ U_r)
    {C : ℝ} (hgrowth : ∀ r, |U_r r| ≤ C * (1 + ∑ p : Fin K × Fin 2, |r p| ^ 2)) :
    LowerSemicontinuous (posVarErealReg (K := K) U_r) ∧
      Convex ℝ { p : PosVarHilbert K × ℝ | posVarErealReg U_r p.1 ≤ p.2 } := by
  classical
  have hcont : Continuous U_r := hconv.locallyLipschitz.continuous
  have hC : 0 ≤ C := by
    have h0 := abs_nonneg (U_r 0)
    have h1 := hgrowth 0
    simp only [Pi.zero_apply, abs_zero, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero,
      mul_one] at h1
    linarith
  have hU_int : ∀ (μ : Fin K → Fin 2 → ℝ) (σ : Fin K → ℝ),
      Integrable (fun z ↦ U_r (fun p ↦ μ p.1 p.2 + σ p.1 * z p))
        (posGaussianMeasure (K := K) 0 1) := by
    intro μ σ
    have hc : Continuous (fun z : Fin K × Fin 2 → ℝ ↦ U_r (fun p ↦ μ p.1 p.2 + σ p.1 * z p)) :=
      hcont.comp (continuous_pi fun p ↦ continuous_const.add
        (continuous_const.mul (continuous_apply p)))
    have hbd : Integrable (fun z : Fin K × Fin 2 → ℝ ↦
        C * (1 + ∑ p : Fin K × Fin 2, (2 * |μ p.1 p.2| ^ 2 + 2 * |σ p.1| ^ 2 * |z p| ^ 2)))
        (posGaussianMeasure (K := K) 0 1) :=
      ((integrable_const 1).add (integrable_finsetSum Finset.univ fun p _ ↦
        (integrable_const _).add ((integrable_sq_eval_posGaussian p).const_mul _))).const_mul C
    refine hbd.mono' hc.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (hgrowth _).trans ?_
    have hsum : ∑ p : Fin K × Fin 2, |μ p.1 p.2 + σ p.1 * z p| ^ 2 ≤
        ∑ p : Fin K × Fin 2, (2 * |μ p.1 p.2| ^ 2 + 2 * |σ p.1| ^ 2 * |z p| ^ 2) := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have h1 : |μ p.1 p.2 + σ p.1 * z p| ≤ |μ p.1 p.2| + |σ p.1| * |z p| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul])
      nlinarith [abs_nonneg (μ p.1 p.2 + σ p.1 * z p), abs_nonneg (μ p.1 p.2),
        abs_nonneg (σ p.1), abs_nonneg (z p), sq_nonneg (|μ p.1 p.2| - |σ p.1| * |z p|)]
    gcongr
  have hExp_cont : Continuous (fun ρ : PosVarHilbert K ↦
      ∫ z : Fin K × Fin 2 → ℝ, U_r (fun p ↦ posVarMean ρ p.1 p.2 + posVarStd ρ p.1 * z p)
        ∂(posGaussianMeasure (K := K) 0 1)) := by
    rw [continuous_iff_continuousAt]
    intro ρ₀
    let F : PosVarHilbert K → (Fin K × Fin 2 → ℝ) → ℝ := fun ρ z ↦
      U_r (fun p ↦ posVarMean ρ p.1 p.2 + posVarStd ρ p.1 * z p)
    let R₀ : ℝ := ‖ρ₀‖ + 1
    let bound : (Fin K × Fin 2 → ℝ) → ℝ := fun z ↦
      C * (1 + ∑ p : Fin K × Fin 2, (2 * R₀ ^ 2 + 2 * R₀ ^ 2 * |z p| ^ 2))
    have hF_meas : ∀ᶠ ρ in 𝓝 ρ₀, AEStronglyMeasurable (F ρ) (posGaussianMeasure (K := K) 0 1) :=
      Eventually.of_forall fun ρ ↦ (hcont.comp (continuous_pi fun p ↦
        continuous_const.add (continuous_const.mul (continuous_apply p)))).aestronglyMeasurable
    have h_bound : ∀ᶠ ρ in 𝓝 ρ₀, ∀ᵐ z ∂(posGaussianMeasure (K := K) 0 1), ‖F ρ z‖ ≤ bound z := by
      filter_upwards [Metric.ball_mem_nhds ρ₀ one_pos] with ρ hρ
      have hρ_norm : ‖ρ‖ ≤ R₀ := by
        have htri : ‖ρ‖ ≤ ‖ρ - ρ₀‖ + ‖ρ₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (ρ - ρ₀) ρ₀
        linarith [Metric.mem_ball.mp hρ, dist_eq_norm ρ ρ₀]
      have h1_norm : ‖ρ.ofLp.1‖ ≤ R₀ := by
        have hsq : ‖ρ.ofLp.1‖ ^ 2 ≤ ‖ρ‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _)
        exact (by nlinarith [norm_nonneg ρ.ofLp.1, norm_nonneg ρ] : ‖ρ.ofLp.1‖ ≤ ‖ρ‖).trans hρ_norm
      have h2_norm : ‖ρ.ofLp.2‖ ≤ R₀ := by
        have hsq : ‖ρ.ofLp.2‖ ^ 2 ≤ ‖ρ‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _)
        exact (by nlinarith [norm_nonneg ρ.ofLp.2, norm_nonneg ρ] : ‖ρ.ofLp.2‖ ≤ ‖ρ‖).trans hρ_norm
      refine ae_of_all _ fun z ↦ ?_
      rw [Real.norm_eq_abs]
      refine (hgrowth _).trans ?_
      have hsum : ∑ p : Fin K × Fin 2, |posVarMean ρ p.1 p.2 + posVarStd ρ p.1 * z p| ^ 2 ≤
          ∑ p : Fin K × Fin 2, (2 * R₀ ^ 2 + 2 * R₀ ^ 2 * |z p| ^ 2) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hmu : |posVarMean ρ p.1 p.2| ≤ R₀ := by
          simpa [posVarMean] using (PiLp.norm_apply_le ρ.ofLp.1 p).trans h1_norm
        have hsig : |posVarStd ρ p.1| ≤ R₀ := by
          simpa [posVarStd] using (PiLp.norm_apply_le ρ.ofLp.2 p.1).trans h2_norm
        have h1 : |posVarMean ρ p.1 p.2 + posVarStd ρ p.1 * z p| ≤ R₀ + R₀ * |z p| := by
          calc |posVarMean ρ p.1 p.2 + posVarStd ρ p.1 * z p|
              ≤ |posVarMean ρ p.1 p.2| + |posVarStd ρ p.1| * |z p| := by
                rw [← abs_mul]; exact abs_add_le _ _
            _ ≤ R₀ + R₀ * |z p| := by gcongr
        have hR0 : 0 ≤ R₀ := by positivity
        nlinarith [abs_nonneg (posVarMean ρ p.1 p.2 + posVarStd ρ p.1 * z p),
          abs_nonneg (z p), sq_nonneg (R₀ - R₀ * |z p|)]
      dsimp only [bound]
      gcongr
    have hbd_int : Integrable bound (posGaussianMeasure (K := K) 0 1) :=
      ((integrable_const 1).add (integrable_finsetSum Finset.univ fun p _ ↦
        (integrable_const _).add ((integrable_sq_eval_posGaussian p).const_mul _))).const_mul C
    have hfst : Continuous (fun ρ : PosVarHilbert K ↦ ρ.ofLp.1) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (PosEuclidean K)
        (EuclideanSpace ℝ (Fin K))).continuous.fst
    have hsnd : Continuous (fun ρ : PosVarHilbert K ↦ ρ.ofLp.2) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (PosEuclidean K)
        (EuclideanSpace ℝ (Fin K))).continuous.snd
    have hF_cont : ∀ᵐ z ∂(posGaussianMeasure (K := K) 0 1), ContinuousAt (fun ρ ↦ F ρ z) ρ₀ :=
      ae_of_all _ fun z ↦ (hcont.comp (continuous_pi fun p ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin K × Fin 2 ↦ ℝ) p).comp hfst).add
          (((PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) p.1).comp hsnd).mul
            continuous_const))).continuousAt
    exact continuousAt_of_dominated hF_meas h_bound hbd_int hF_cont
  have hsnd : Continuous (fun ρ : PosVarHilbert K ↦ ρ.ofLp.2) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PosEuclidean K)
      (EuclideanSpace ℝ (Fin K))).continuous.snd
  have hsum_lsc := lowerSemicontinuous_sum_negTwoLogEreal (posVarStd (K := K))
    (fun k ↦ (PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) k).comp hsnd) Finset.univ
  have hlsc : LowerSemicontinuous (posVarErealReg (K := K) U_r) := by
    let c : ℝ := -((K : ℝ) * Real.log (2 * Real.pi * Real.exp 1))
    have htot : posVarErealReg (K := K) U_r = fun ρ ↦
        ((∫ z : Fin K × Fin 2 → ℝ,
            U_r (fun p ↦ posVarMean ρ p.1 p.2 + posVarStd ρ p.1 * z p)
            ∂(posGaussianMeasure (K := K) 0 1) + c : ℝ) : EReal) +
          ∑ k : Fin K, negTwoLogEreal (posVarStd ρ k) := by
      ext ρ
      by_cases hpos : ∀ k, 0 < posVarStd ρ k
      · have hsum_coe : (∑ k : Fin K, negTwoLogEreal (posVarStd ρ k)) =
            ((-2 * ∑ k : Fin K, Real.log (posVarStd ρ k) : ℝ) : EReal) := by
          have hterm (k : Fin K) : negTwoLogEreal (posVarStd ρ k) =
              ((-2 * Real.log (posVarStd ρ k) : ℝ) : EReal) := by
            rw [negTwoLogEreal]
            exact ite_eq_left_iff.mpr fun h ↦ absurd (hpos k) h
          simp_rw [hterm]
          rw [Finset.mul_sum, ← Real.coe_toERealAddHom]
          simpa [Real.coe_toERealAddHom] using
            (map_sum Real.toERealAddHom (fun k ↦ -2 * Real.log (posVarStd ρ k)) Finset.univ).symm
        rw [posVarErealReg, ite_eq_left_iff.mpr fun h ↦ absurd hpos h, hsum_coe, ← EReal.coe_add]
        congr 1
        have hmap : Continuous (fun z : Fin K × Fin 2 → ℝ ↦
            fun p ↦ posVarMean ρ p.1 p.2 + posVarStd ρ p.1 * z p) :=
          continuous_pi fun p ↦ continuous_const.add (continuous_const.mul (continuous_apply p))
        have hint : (∫ r, U_r r ∂posGaussianMeasure (posVarMean ρ) (posVarStd ρ)) =
            ∫ z : Fin K × Fin 2 → ℝ,
              U_r (fun p ↦ posVarMean ρ p.1 p.2 + posVarStd ρ p.1 * z p)
              ∂(posGaussianMeasure (K := K) 0 1) := by
          rw [← map_add_mul_posGaussianMeasure_zero_one (posVarMean ρ) (posVarStd ρ),
            integral_map hmap.aemeasurable hcont.aestronglyMeasurable]
        simp only [posF3_def, posGaussEntropy_def, c, hint]
        ring
      · obtain ⟨k₀, hle⟩ := not_forall.mp hpos
        have hterm_top : negTwoLogEreal (posVarStd ρ k₀) = ⊤ := by
          rw [negTwoLogEreal]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hle
        have hsum_top : (∑ k : Fin K, negTwoLogEreal (posVarStd ρ k)) = ⊤ := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), hterm_top,
            EReal.top_add_of_ne_bot (sum_negTwoLogEreal_ne_bot _ _)]
        rw [posVarErealReg, ite_eq_right_iff.mpr fun h ↦ absurd h hpos, hsum_top, EReal.coe_add_top]
    rw [htot]
    exact ((continuous_coe_real_ereal.comp
      (hExp_cont.add continuous_const)).lowerSemicontinuous).add'
      hsum_lsc (fun _ ↦ EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _))
        (Or.inl (EReal.coe_ne_bot _)))
  let e : PosVarHilbert K ≃ₗ[ℝ] ((Fin K → Fin 2 → ℝ) × (Fin K → ℝ)) :=
    { toFun := fun ρ ↦ (posVarMean ρ, posVarStd ρ)
      invFun := fun p ↦ WithLp.toLp 2 (WithLp.toLp 2 (fun q : Fin K × Fin 2 ↦ p.1 q.1 q.2),
        WithLp.toLp 2 p.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hF3 := (F3_convexOn hconv hcont.measurable hU_int).comp_linearMap e.toLinearMap
  change ConvexOn ℝ { ρ : PosVarHilbert K | ∀ k, 0 < posVarStd ρ k }
    ((fun p ↦ posF3 U_r p.1 p.2) ∘ e) at hF3
  refine ⟨hlsc, ?_⟩
  convert TauCeti.convexOn_iff_convex_epigraph_ite.1 hF3 using 3
  simp only [posVarErealReg]; rfl

private lemma integrable_sq_norm_imgGaussian {H W : ℕ} (p : Fin H × Fin W) :
    Integrable (fun z : Fin H × Fin W → ℂ ↦ ‖z p‖ ^ 2)
      (imgGaussianMeasure (ι := Fin H × Fin W) 0 1) := by
  have hm2 : MemLp id 2 (imgGaussianMeasure (ι := Fin H × Fin W) 0 1) := by
    rw [imgGaussianMeasure_def]; exact IsGaussian.memLp_two_id
  have hi : Integrable (fun z : Fin H × Fin W → ℂ ↦ ‖z‖ ^ 2)
      (imgGaussianMeasure (ι := Fin H × Fin W) 0 1) := hm2.norm.integrable_sq
  exact hi.mono' ((continuous_apply p).norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z p) 2)

/-- Extended-real variational image regularizer $\mathcal{F}_2(\chi)$ on `ImgVarHilbert H W`
for an arbitrary potential `U_x : (Fin H × Fin W → ℂ) → ℝ`, taking $+\infty$ outside the
positive-variance orthant $\{\sigma_\chi > 0\}$. -/
noncomputable def imgVarErealReg {H W : ℕ} (U_x : (Fin H × Fin W → ℂ) → ℝ)
    (χ : ImgVarHilbert H W) : EReal :=
  if ∀ hw, 0 < imgVarStd χ hw then
    ((imgF2 U_x (Function.uncurry (imgVarMean χ)) (imgVarStd χ) : ℝ) : EReal)
  else ⊤

theorem imgVarErealReg_def {H W : ℕ} (U_x : (Fin H × Fin W → ℂ) → ℝ)
    (χ : ImgVarHilbert H W) :
    imgVarErealReg U_x χ =
      if ∀ hw, 0 < imgVarStd χ hw then
        ((imgF2 U_x (Function.uncurry (imgVarMean χ)) (imgVarStd χ) : ℝ) : EReal)
      else ⊤ :=
  rfl

theorem imgVarErealReg_isProper {H W : ℕ} (U_x : (Fin H × Fin W → ℂ) → ℝ) :
    TauCeti.IsProper (imgVarErealReg (H := H) (W := W) U_x) := by
  refine TauCeti.isProper_iff.mpr ⟨fun χ ↦ ?_,
    WithLp.toLp 2 (0, WithLp.toLp 2 fun _ ↦ 1), ?_⟩
  · rw [imgVarErealReg]; split_ifs <;> [exact EReal.coe_ne_bot _; exact top_ne_bot]
  · have hpos : ∀ hw, 0 < imgVarStd (WithLp.toLp 2 ((0 : ImgEuclidean H W),
        WithLp.toLp 2 fun _ : Fin H × Fin W ↦ (1 : ℝ))) hw := fun _ ↦ one_pos
    simp [imgVarErealReg, hpos]

theorem lowerSemicontinuous_and_convex_imgVarErealReg {H W : ℕ}
    {U_x : (Fin H × Fin W → ℂ) → ℝ} (hconv : ConvexOn ℝ Set.univ U_x)
    {C : ℝ} (hgrowth : ∀ x, |U_x x| ≤ C * (1 + ∑ p : Fin H × Fin W, ‖x p‖ ^ 2)) :
    LowerSemicontinuous (imgVarErealReg (H := H) (W := W) U_x) ∧
      Convex ℝ { p : ImgVarHilbert H W × ℝ | imgVarErealReg U_x p.1 ≤ p.2 } := by
  classical
  have hcont : Continuous U_x := hconv.locallyLipschitz.continuous
  have hC : 0 ≤ C := by
    have h0 := abs_nonneg (U_x 0)
    have h1 := hgrowth 0
    simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero,
      mul_one] at h1
    linarith
  have hU_int : ∀ (μ : Fin H × Fin W → ℂ) (σ : Fin H × Fin W → ℝ),
      Integrable (fun z ↦ U_x (fun i ↦ μ i + (σ i : ℂ) * z i))
        (imgGaussianMeasure (ι := Fin H × Fin W) 0 1) := by
    intro μ σ
    have hc : Continuous (fun z : Fin H × Fin W → ℂ ↦
        U_x (fun i ↦ μ i + (σ i : ℂ) * z i)) :=
      hcont.comp (continuous_pi fun i ↦ continuous_const.add
        (continuous_const.mul (continuous_apply i)))
    have hbd : Integrable (fun z : Fin H × Fin W → ℂ ↦
        C * (1 + ∑ p : Fin H × Fin W, (2 * ‖μ p‖ ^ 2 + 2 * |σ p| ^ 2 * ‖z p‖ ^ 2)))
        (imgGaussianMeasure (ι := Fin H × Fin W) 0 1) :=
      ((integrable_const 1).add (integrable_finsetSum Finset.univ fun p _ ↦
        (integrable_const _).add ((integrable_sq_norm_imgGaussian p).const_mul _))).const_mul C
    refine hbd.mono' hc.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (hgrowth _).trans ?_
    have hsum : ∑ p : Fin H × Fin W, ‖μ p + (σ p : ℂ) * z p‖ ^ 2 ≤
        ∑ p : Fin H × Fin W, (2 * ‖μ p‖ ^ 2 + 2 * |σ p| ^ 2 * ‖z p‖ ^ 2) := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have h1 : ‖μ p + (σ p : ℂ) * z p‖ ≤ ‖μ p‖ + |σ p| * ‖z p‖ := by
        calc ‖μ p + (σ p : ℂ) * z p‖
            ≤ ‖μ p‖ + ‖(σ p : ℂ) * z p‖ := norm_add_le _ _
          _ = ‖μ p‖ + |σ p| * ‖z p‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [norm_nonneg (μ p + (σ p : ℂ) * z p), norm_nonneg (μ p), abs_nonneg (σ p),
        norm_nonneg (z p), sq_nonneg (‖μ p‖ - |σ p| * ‖z p‖)]
    gcongr
  have hExp_cont : Continuous (fun χ : ImgVarHilbert H W ↦
      ∫ z : Fin H × Fin W → ℂ, U_x (fun hw ↦ imgVarMean χ hw.1 hw.2 +
          (imgVarStd χ hw : ℂ) * z hw) ∂(imgGaussianMeasure (ι := Fin H × Fin W) 0 1)) := by
    rw [continuous_iff_continuousAt]
    intro χ₀
    let F : ImgVarHilbert H W → (Fin H × Fin W → ℂ) → ℝ := fun χ z ↦
      U_x (fun hw ↦ imgVarMean χ hw.1 hw.2 + (imgVarStd χ hw : ℂ) * z hw)
    let R₀ : ℝ := ‖χ₀‖ + 1
    let bound : (Fin H × Fin W → ℂ) → ℝ := fun z ↦
      C * (1 + ∑ hw : Fin H × Fin W, (2 * (2 * R₀) ^ 2 + 2 * R₀ ^ 2 * ‖z hw‖ ^ 2))
    have hF_meas : ∀ᶠ χ in 𝓝 χ₀, AEStronglyMeasurable (F χ)
        (imgGaussianMeasure (ι := Fin H × Fin W) 0 1) :=
      Eventually.of_forall fun χ ↦ (hcont.comp (continuous_pi fun hw ↦
        continuous_const.add (continuous_const.mul (continuous_apply hw)))).aestronglyMeasurable
    have h_bound : ∀ᶠ χ in 𝓝 χ₀, ∀ᵐ z ∂(imgGaussianMeasure (ι := Fin H × Fin W) 0 1),
        ‖F χ z‖ ≤ bound z := by
      filter_upwards [Metric.ball_mem_nhds χ₀ one_pos] with χ hχ
      have hχ_norm : ‖χ‖ ≤ R₀ := by
        have htri : ‖χ‖ ≤ ‖χ - χ₀‖ + ‖χ₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (χ - χ₀) χ₀
        linarith [Metric.mem_ball.mp hχ, dist_eq_norm χ χ₀]
      have h1_norm : ‖χ.ofLp.1‖ ≤ R₀ := by
        have hsq : ‖χ.ofLp.1‖ ^ 2 ≤ ‖χ‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _)
        exact (by nlinarith [norm_nonneg χ.ofLp.1, norm_nonneg χ] : ‖χ.ofLp.1‖ ≤ ‖χ‖).trans hχ_norm
      have h2_norm : ‖χ.ofLp.2‖ ≤ R₀ := by
        have hsq : ‖χ.ofLp.2‖ ^ 2 ≤ ‖χ‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _)
        exact (by nlinarith [norm_nonneg χ.ofLp.2, norm_nonneg χ] : ‖χ.ofLp.2‖ ≤ ‖χ‖).trans hχ_norm
      refine ae_of_all _ fun z ↦ ?_
      rw [Real.norm_eq_abs]
      refine (hgrowth _).trans ?_
      have hsum : ∑ hw : Fin H × Fin W,
            ‖imgVarMean χ hw.1 hw.2 + (imgVarStd χ hw : ℂ) * z hw‖ ^ 2 ≤
          ∑ hw : Fin H × Fin W, (2 * (2 * R₀) ^ 2 + 2 * R₀ ^ 2 * ‖z hw‖ ^ 2) := by
        refine Finset.sum_le_sum fun hw _ ↦ ?_
        have hre : |χ.ofLp.1 (Sum.inl hw)| ≤ R₀ := by
          simpa using (PiLp.norm_apply_le χ.ofLp.1 (Sum.inl hw)).trans h1_norm
        have him : |χ.ofLp.1 (Sum.inr hw)| ≤ R₀ := by
          simpa using (PiLp.norm_apply_le χ.ofLp.1 (Sum.inr hw)).trans h1_norm
        have hmu : ‖imgVarMean χ hw.1 hw.2‖ ≤ 2 * R₀ := by
          rw [imgVarMean, imgRealEquiv_symm_apply]
          calc ‖(χ.ofLp.1 (Sum.inl hw) : ℂ) + (χ.ofLp.1 (Sum.inr hw) : ℂ) * Complex.I‖
              ≤ ‖(χ.ofLp.1 (Sum.inl hw) : ℂ)‖ +
                  ‖(χ.ofLp.1 (Sum.inr hw) : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |χ.ofLp.1 (Sum.inl hw)| + |χ.ofLp.1 (Sum.inr hw)| := by simp [Complex.norm_real]
            _ ≤ 2 * R₀ := by linarith
        have hsig : |imgVarStd χ hw| ≤ R₀ := by
          simpa [imgVarStd] using (PiLp.norm_apply_le χ.ofLp.2 hw).trans h2_norm
        have h1 : ‖imgVarMean χ hw.1 hw.2 + (imgVarStd χ hw : ℂ) * z hw‖ ≤
            2 * R₀ + R₀ * ‖z hw‖ := by
          calc ‖imgVarMean χ hw.1 hw.2 + (imgVarStd χ hw : ℂ) * z hw‖
              ≤ ‖imgVarMean χ hw.1 hw.2‖ + ‖(imgVarStd χ hw : ℂ) * z hw‖ := norm_add_le _ _
            _ = ‖imgVarMean χ hw.1 hw.2‖ + |imgVarStd χ hw| * ‖z hw‖ := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ 2 * R₀ + R₀ * ‖z hw‖ := by gcongr
        have hR0 : 0 ≤ R₀ := by positivity
        nlinarith [norm_nonneg (imgVarMean χ hw.1 hw.2 + (imgVarStd χ hw : ℂ) * z hw),
          norm_nonneg (z hw), sq_nonneg (2 * R₀ - R₀ * ‖z hw‖)]
      dsimp only [bound]
      gcongr
    have hbd_int : Integrable bound (imgGaussianMeasure (ι := Fin H × Fin W) 0 1) :=
      ((integrable_const 1).add (integrable_finsetSum Finset.univ fun hw _ ↦
        (integrable_const _).add ((integrable_sq_norm_imgGaussian hw).const_mul _))).const_mul C
    have hfst : Continuous (fun χ : ImgVarHilbert H W ↦ χ.ofLp.1) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (ImgEuclidean H W)
        (EuclideanSpace ℝ (Fin H × Fin W))).continuous.fst
    have hsnd : Continuous (fun χ : ImgVarHilbert H W ↦ χ.ofLp.2) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (ImgEuclidean H W)
        (EuclideanSpace ℝ (Fin H × Fin W))).continuous.snd
    have hmean (h : Fin H) (w : Fin W) :
        Continuous (fun χ : ImgVarHilbert H W ↦ imgVarMean χ h w) :=
      (continuous_apply w).comp ((continuous_apply h).comp ((imgRealEquiv H W).symm.continuous.comp
        hfst))
    have hstd (hw : Fin H × Fin W) :
        Continuous (fun χ : ImgVarHilbert H W ↦ imgVarStd χ hw) :=
      (PiLp.continuous_apply 2 (fun _ : Fin H × Fin W ↦ ℝ) hw).comp hsnd
    have hF_cont : ∀ᵐ z ∂(imgGaussianMeasure (ι := Fin H × Fin W) 0 1),
        ContinuousAt (fun χ ↦ F χ z) χ₀ :=
      ae_of_all _ fun z ↦ (hcont.comp (continuous_pi fun hw ↦
        (hmean hw.1 hw.2).add ((Complex.continuous_ofReal.comp (hstd hw)).mul
          continuous_const))).continuousAt
    exact continuousAt_of_dominated hF_meas h_bound hbd_int hF_cont
  have hsnd : Continuous (fun χ : ImgVarHilbert H W ↦ χ.ofLp.2) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (ImgEuclidean H W)
      (EuclideanSpace ℝ (Fin H × Fin W))).continuous.snd
  have hsum_lsc := lowerSemicontinuous_sum_negTwoLogEreal (imgVarStd (H := H) (W := W))
    (fun hw ↦ (PiLp.continuous_apply 2 (fun _ : Fin H × Fin W ↦ ℝ) hw).comp hsnd) Finset.univ
  have hlsc : LowerSemicontinuous (imgVarErealReg (H := H) (W := W) U_x) := by
    let c : ℝ := -((H * W : ℕ) : ℝ) * Real.log (Real.pi * Real.exp 1)
    have htot : imgVarErealReg (H := H) (W := W) U_x = fun χ ↦
        ((∫ z : Fin H × Fin W → ℂ, U_x (fun hw ↦ imgVarMean χ hw.1 hw.2 +
            (imgVarStd χ hw : ℂ) * z hw)
            ∂(imgGaussianMeasure (ι := Fin H × Fin W) 0 1) + c : ℝ) : EReal) +
          ∑ hw : Fin H × Fin W, negTwoLogEreal (imgVarStd χ hw) := by
      ext χ
      by_cases hpos : ∀ hw, 0 < imgVarStd χ hw
      · have hsum_coe : (∑ hw : Fin H × Fin W, negTwoLogEreal (imgVarStd χ hw)) =
            ((-2 * ∑ hw : Fin H × Fin W, Real.log (imgVarStd χ hw) : ℝ) : EReal) := by
          have hterm (hw : Fin H × Fin W) : negTwoLogEreal (imgVarStd χ hw) =
              ((-2 * Real.log (imgVarStd χ hw) : ℝ) : EReal) := by
            rw [negTwoLogEreal]
            exact ite_eq_left_iff.mpr fun h ↦ absurd (hpos hw) h
          simp_rw [hterm]
          rw [Finset.mul_sum, ← Real.coe_toERealAddHom]
          simpa [Real.coe_toERealAddHom] using
            (map_sum Real.toERealAddHom (fun hw ↦ -2 * Real.log (imgVarStd χ hw)) Finset.univ).symm
        rw [imgVarErealReg, ite_eq_left_iff.mpr fun h ↦ absurd hpos h, hsum_coe, ← EReal.coe_add]
        congr 1
        have hmap : Continuous (fun z : Fin H × Fin W → ℂ ↦
            fun hw ↦ Function.uncurry (imgVarMean χ) hw + (imgVarStd χ hw : ℂ) * z hw) :=
          continuous_pi fun hw ↦ continuous_const.add (continuous_const.mul (continuous_apply hw))
        have hint : (∫ x, U_x x ∂imgGaussianMeasure (Function.uncurry (imgVarMean χ))
            (imgVarStd χ)) =
            ∫ z : Fin H × Fin W → ℂ, U_x (fun hw ↦ imgVarMean χ hw.1 hw.2 +
                (imgVarStd χ hw : ℂ) * z hw) ∂(imgGaussianMeasure (ι := Fin H × Fin W) 0 1) := by
          rw [← map_add_mul_imgGaussianMeasure_zero_one (Function.uncurry (imgVarMean χ))
            (imgVarStd χ), integral_map hmap.aemeasurable hcont.aestronglyMeasurable]; rfl
        simp only [imgF2_def, imgGaussEntropy_def, c, hint, Fintype.card_prod, Fintype.card_fin,
          Real.log_pow, Nat.cast_ofNat, Finset.mul_sum]
        simp_rw [show ∀ hw : Fin H × Fin W, -2 * Real.log (imgVarStd χ hw) =
          -(2 * Real.log (imgVarStd χ hw)) from fun _ ↦ by ring]
        rw [Finset.sum_neg_distrib]
        ring
      · obtain ⟨hw₀, hle⟩ := not_forall.mp hpos
        have hterm_top : negTwoLogEreal (imgVarStd χ hw₀) = ⊤ := by
          rw [negTwoLogEreal]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hle
        have hsum_top : (∑ hw : Fin H × Fin W, negTwoLogEreal (imgVarStd χ hw)) = ⊤ := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ hw₀), hterm_top,
            EReal.top_add_of_ne_bot (sum_negTwoLogEreal_ne_bot _ _)]
        rw [imgVarErealReg, ite_eq_right_iff.mpr fun h ↦ absurd h hpos, hsum_top, EReal.coe_add_top]
    rw [htot]
    exact ((continuous_coe_real_ereal.comp
      (hExp_cont.add continuous_const)).lowerSemicontinuous).add'
      hsum_lsc (fun _ ↦ EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _))
        (Or.inl (EReal.coe_ne_bot _)))
  let e : ImgVarHilbert H W ≃ₗ[ℝ] ((Fin H × Fin W → ℂ) × (Fin H × Fin W → ℝ)) :=
    { toFun := fun χ ↦ (Function.uncurry (imgVarMean χ), imgVarStd χ)
      invFun := fun p ↦ WithLp.toLp 2 (imgRealEquiv H W (Matrix.of (Function.curry p.1)),
        WithLp.toLp 2 p.2)
      left_inv := fun χ ↦ by
        apply WithLp.ofLp_injective (p := 2)
        apply Prod.ext
        · dsimp only
          have hm : Matrix.of (Function.curry (Function.uncurry (imgVarMean χ))) =
              (imgRealEquiv H W).symm χ.ofLp.1 := by ext h w; rfl
          rw [hm, ContinuousLinearEquiv.apply_symm_apply]
        · rfl
      right_inv := fun p ↦ by
        apply Prod.ext
        · ext ⟨h, w⟩
          change ((imgRealEquiv H W).symm (imgRealEquiv H W (Matrix.of (Function.curry p.1)))) h w =
            p.1 (h, w)
          rw [ContinuousLinearEquiv.symm_apply_apply]; rfl
        · rfl
      map_add' := fun χ₁ χ₂ ↦ by
        apply Prod.ext
        · ext ⟨h, w⟩
          change ((imgRealEquiv H W).symm (χ₁ + χ₂).ofLp.1) h w =
            ((imgRealEquiv H W).symm χ₁.ofLp.1) h w + ((imgRealEquiv H W).symm χ₂.ofLp.1) h w
          rw [WithLp.ofLp_add, Prod.fst_add, map_add]; rfl
        · rfl
      map_smul' := fun c χ ↦ by
        apply Prod.ext
        · ext ⟨h, w⟩
          change ((imgRealEquiv H W).symm (c • χ).ofLp.1) h w =
            c • ((imgRealEquiv H W).symm χ.ofLp.1) h w
          rw [WithLp.ofLp_smul, Prod.smul_fst, map_smul]; rfl
        · rfl }
  have hF2 := (F2_convexOn hconv hcont.measurable hU_int).comp_linearMap e.toLinearMap
  change ConvexOn ℝ { χ : ImgVarHilbert H W | ∀ hw, 0 < imgVarStd χ hw }
    ((fun p ↦ imgF2 U_x p.1 p.2) ∘ e) at hF2
  refine ⟨hlsc, ?_⟩
  convert TauCeti.convexOn_iff_convex_epigraph_ite.1 hF2 using 3
  simp only [imgVarErealReg]; rfl

/-- **Counterexample to bare log-concave Gaussian variational properness (Erratum #8)**:
Even though the position log-barrier prior density `posPriorDensityVec (K := 1) H W l lamPos`
is `TauCeti.LogConcave` (with `0 < l, 0 < lamPos`), it vanishes outside the bounded box
`posBox H W l`, so for every Gaussian variational parameter `(μ, σ)` with `0 < σ 0`, the
expected potential `-log p(r) = posLogBarrierPrior H W l lamPos` under `posGaussianMeasure μ σ`
evaluates to `⊤` (`+∞`) identically, violating properness of `F₃` under Gaussian families. -/
theorem posLogBarrier_gaussian_lintegral_eq_top (H W : ℕ) {l lamPos : ℝ}
    (hl : 0 < l) (hpos : 0 < lamPos)
    (μ : Fin 1 → Fin 2 → ℝ) {σ : Fin 1 → ℝ} (hσ : 0 < σ 0) :
    (∫⁻ r : Fin 1 × Fin 2 → ℝ,
        (posLogBarrierPrior H W l lamPos (r (0, 0), r (0, 1))).toENNReal
      ∂(posGaussianMeasure μ σ)) = ⊤ := by
  let R : ℝ := ((H : ℝ) / 2 + ((H : ℝ) + 2 * l)) + 1
  let B : Set (Fin 1 × Fin 2 → ℝ) := { r | R < r (0, 0) }
  have hB_meas : MeasurableSet B := measurableSet_lt measurable_const (measurable_pi_apply (0, 0))
  have hB_val : ∀ r ∈ B,
      (posLogBarrierPrior H W l lamPos (r (0, 0), r (0, 1))).toENNReal = ⊤ := by
    intro r hr
    have hnot : posTransform H W l (r (0, 0), r (0, 1)) ∉
        Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
      rintro ⟨h1, _⟩
      have hH : 0 < (H : ℝ) + 2 * l := by positivity
      have hbd : r (0, 0) < (H : ℝ) / 2 + ((H : ℝ) + 2 * l) := by
        linarith [(div_lt_one hH).mp h1.2]
      change R < r (0, 0) at hr
      dsimp only [R] at hr
      linarith
    have h2d : logBarrier2D (posTransform H W l (r (0, 0), r (0, 1))) = ⊤ := by
      by_contra hne
      exact hnot (logBarrier2D_lt_top_iff.mp (lt_top_iff_ne_top.mpr hne))
    have htop : posLogBarrierPrior H W l lamPos (r (0, 0), r (0, 1)) = ⊤ := by
      rw [posLogBarrierPrior_def, h2d, EReal.coe_mul_top_of_pos hpos]
    rw [htop, EReal.toENNReal_top]
  have hB_pos : 0 < posGaussianMeasure μ σ B := by
    have hmp := measurePreserving_eval (fun p : Fin 1 × Fin 2 ↦
      (gaussianReal (μ p.1 p.2) (NNReal.mk ((σ p.1) ^ 2) (sq_nonneg _)) : Measure ℝ)) (0, 0)
    have hpre : B = (fun r : Fin 1 × Fin 2 → ℝ ↦ r (0, 0)) ⁻¹' Set.Ioi R := rfl
    rw [posGaussianMeasure_def, hpre, ← Measure.map_apply hmp.measurable measurableSet_Ioi,
      hmp.map_eq]
    have hv_ne : NNReal.mk ((σ (0 : Fin 1)) ^ 2) (sq_nonneg _) ≠ 0 := fun hv ↦
      (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal hv)
    have hac : (volume : Measure ℝ) ≪
        gaussianReal (μ 0 0) (NNReal.mk ((σ 0) ^ 2) (sq_nonneg _)) :=
      gaussianReal_absolutelyContinuous' _ hv_ne
    by_contra h0
    have hzero : gaussianReal (μ 0 0) (NNReal.mk ((σ 0) ^ 2) (sq_nonneg _)) (Set.Ioi R) = 0 :=
      le_antisymm (not_lt.mp h0) zero_le
    have hvol : (volume : Measure ℝ) (Set.Ioi R) = 0 := hac hzero
    rw [Real.volume_Ioi] at hvol
    exact ENNReal.top_ne_zero hvol
  have hle : (∫⁻ r in B, (⊤ : ℝ≥0∞) ∂(posGaussianMeasure μ σ)) ≤
      ∫⁻ r, (posLogBarrierPrior H W l lamPos (r (0, 0), r (0, 1))).toENNReal
        ∂(posGaussianMeasure μ σ) := by
    calc (∫⁻ r in B, (⊤ : ℝ≥0∞) ∂(posGaussianMeasure μ σ))
        = ∫⁻ r in B, (posLogBarrierPrior H W l lamPos (r (0, 0), r (0, 1))).toENNReal
            ∂(posGaussianMeasure μ σ) :=
          setLIntegral_congr_fun hB_meas (fun r hr ↦ (hB_val r hr).symm)
      _ ≤ ∫⁻ r, (posLogBarrierPrior H W l lamPos (r (0, 0), r (0, 1))).toENNReal
            ∂(posGaussianMeasure μ σ) := setLIntegral_le_lintegral B _
  rw [setLIntegral_const, ENNReal.top_mul hB_pos.ne'] at hle
  exact top_le_iff.mp hle

end PositionRegularizers

end Papers.arxiv_2509_25269
