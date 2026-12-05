module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sombuddha Bhattacharyya, Tuhin Mondal,
   Suman Kumar Sahoo, "The Momentum Light Ray Transform", arXiv:2510.18450v1,
   https://arxiv.org/abs/2510.18450v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18450.Defs
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Light-Ray Support, Smoothness, and Lower-Moment Determination

This module establishes foundational analytic properties of the Momentum Light Ray Transform
(`mlrt`) on smooth compactly supported symmetric tensor fields:

- Preservation of `IsSmoothCompactSymTensor` under `contractLast` and `tensorSlice`.
- Uniform compact support along light rays, integrability, `C^∞` smoothness, differentiation under
  the integral sign in spacetime and spatial direction variables, and compact support on
  orthogonal hyperplanes and time slices.
- Lower-moment determination via iterated directional differentiation along the light ray.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18450

open MeasureTheory Set
open scoped InnerProductSpace Topology

section TensorSliceHelpers

private def contractLastCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (w : E) : (E [×(m + 1)]→L[ℝ] ℂ) →L[ℝ] (E [×m]→L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ contractLast T w
      map_add' := fun _ _ ↦ by ext v; simp
      map_smul' := fun _ _ ↦ by ext v; simp } ‖w‖ fun T ↦ by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [contractLast_apply]
    refine (T.le_opNorm (Fin.snoc v w)).trans_eq ?_
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    ring

private lemma contractLastCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (w : E) (T : E [×(m + 1)]→L[ℝ] ℂ) :
    contractLastCLM w T = contractLast T w := rfl

/-- Contracting the last slot of a smooth compactly supported symmetric `(m + 1)`-tensor field
with a fixed vector preserves smoothness, compact support, and symmetry. -/
theorem IsSmoothCompactSymTensor.contractLast {n m : ℕ}
    {f : Spacetime n → (Spacetime n) [×(m + 1)]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n (m + 1) f) (w : Spacetime n) :
    IsSmoothCompactSymTensor n m (fun y ↦ Papers.arxiv_2510_18450.contractLast (f y) w) := by
  have hfun : (fun y ↦ Papers.arxiv_2510_18450.contractLast (f y) w) =
      (contractLastCLM w) ∘ f := by
    ext y v; simp [contractLastCLM_apply]
  refine ⟨?_, ?_, fun tx ↦ ?_⟩
  · rw [hfun]; exact (contractLastCLM w).contDiff.comp hf.contDiff
  · rw [hfun]; exact hf.hasCompactSupport.comp_left (contractLastCLM w).map_zero
  · rw [mem_symmetricTensorSpace_iff]
    intro σ v
    rw [contractLast_apply, contractLast_apply]
    let σ' : Equiv.Perm (Fin (m + 1)) :=
      { toFun := Fin.lastCases (Fin.last m) (fun j ↦ (σ j).castSucc)
        invFun := Fin.lastCases (Fin.last m) (fun j ↦ (σ⁻¹ j).castSucc)
        left_inv := fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
        right_inv := fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i }
    have hvec : Fin.snoc (v ∘ σ) w = (Fin.snoc v w) ∘ σ' := by
      ext i; refine Fin.lastCases ?_ ?_ i <;> simp [σ', Function.comp_apply]
    rw [hvec]
    exact ((mem_symmetricTensorSpace_iff).mp (hf.sym tx)) σ' (Fin.snoc v w)

/-- Every coordinate slice `tensorSlice (f ·) p` of a smooth compactly supported symmetric
`(m + 1)`-tensor field is a smooth compactly supported symmetric `m`-tensor field. -/
theorem IsSmoothCompactSymTensor.tensorSlice {n m : ℕ}
    {f : Spacetime n → (Spacetime n) [×(m + 1)]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n (m + 1) f) (p : Fin (n + 1)) :
    IsSmoothCompactSymTensor n m (fun y ↦ Papers.arxiv_2510_18450.tensorSlice (f y) p) := by
  simpa only [tensorSlice_def] using hf.contractLast (EuclideanSpace.single p (1 : ℝ))

private lemma lightDir_eq_add_smul_single {n : ℕ} (t : ℝ) (x : SpaceVec n) :
    lightDir t x = t • EuclideanSpace.single 0 (1 : ℝ) + lightDir 0 x := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp

private lemma abs_gt_of_notMem_Icc {S s : ℝ} (hs : s ∉ Icc (-S) S) : S < |s| := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hs
  rcases hs with h | h
  · exact lt_abs.mpr (Or.inr (by linarith))
  · exact lt_abs.mpr (Or.inl h)

private lemma norm_le_add_of_mem_ball {E : Type*} [NormedAddCommGroup E]
    {x y : E} (hy : y ∈ Metric.ball x 1) : ‖y‖ ≤ ‖x‖ + 1 := by
  rw [Metric.mem_ball, dist_eq_norm] at hy
  calc ‖y‖ = ‖(y - x) + x‖ := by simp
    _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
    _ ≤ ‖x‖ + 1 := by linarith

end TensorSliceHelpers

section SupportAndSmoothness

private lemma norm_ge_of_lightDir {n : ℕ} {c : ℝ} (hc : 0 < c) (ω : SpaceVec n) :
    c ≤ ‖lightDir c ω‖ := by
  have hsq : c ^ 2 ≤ ‖lightDir c ω‖ ^ 2 := by
    rw [norm_sq_lightDir]; linarith [sq_nonneg ‖ω‖]
  nlinarith [norm_nonneg (lightDir c ω)]

/-- Uniform compact support along light rays over bounded spacetime sets `‖tx‖ ≤ M` and all
directions `ω : SpaceVec n`. -/
theorem exists_bound_lightRay_vanish {n : ℕ} {F : Type*} [NormedAddCommGroup F] {c : ℝ}
    (hc : 0 < c) {f : Spacetime n → F} (hf : HasCompactSupport f) (M : ℝ) :
    ∃ S > 0, ∀ (tx : Spacetime n) (ω : SpaceVec n) (s : ℝ),
      ‖tx‖ ≤ M → S < |s| → f (tx + s • lightDir c ω) = 0 := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall (0 : Spacetime n)
  let R₀ := max R 0
  let M₀ := max M 0
  refine ⟨(R₀ + M₀) / c + 1, by positivity, fun tx ω s htx hs ↦ ?_⟩
  have hle : R < ‖tx + s • lightDir c ω‖ := by
    have hmul : R₀ + M₀ + c < |s| * c := by
      have := mul_lt_mul_of_pos_right hs hc
      rwa [add_mul, div_mul_cancel₀ _ hc.ne', one_mul] at this
    have hsc : |s| * c ≤ ‖s • lightDir c ω‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_ge_of_lightDir hc ω) (abs_nonneg s)
    have htri : ‖s • lightDir c ω‖ ≤ ‖tx + s • lightDir c ω‖ + ‖tx‖ := by
      calc ‖s • lightDir c ω‖ = ‖(tx + s • lightDir c ω) - tx‖ := by simp
        _ ≤ ‖tx + s • lightDir c ω‖ + ‖tx‖ := norm_sub_le _ _
    have hR₀ : R ≤ R₀ := le_max_left _ _
    have hM₀ : M ≤ M₀ := le_max_left _ _
    linarith
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
  have hball := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right] at hball
  linarith

/-- Existence of a light-ray support cutoff for a fixed `(tx, ω)` and compactly supported `f`. -/
theorem mlrt_integrand_vanish_outside {n m : ℕ} {c : ℝ} (hc : 0 < c)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) (tx : Spacetime n) (ω : SpaceVec n) :
    ∃ S > 0, ∀ s : ℝ, S < |s| → f (tx + s • lightDir c ω) = 0 := by
  obtain ⟨S, hS, hvan⟩ := exists_bound_lightRay_vanish hc hf.hasCompactSupport ‖tx‖
  exact ⟨S, hS, fun s hs ↦ hvan tx ω s le_rfl hs⟩

/-- Compact support of the `s`-integrand defining `mlrt c m k f tx ω`. -/
theorem mlrt_integrand_compactSupport {n m : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) (tx : Spacetime n) (ω : SpaceVec n) :
    HasCompactSupport (fun s : ℝ ↦
      (s : ℂ) ^ k * f (tx + s • lightDir c ω) (fun _ ↦ lightDir c ω)) := by
  obtain ⟨S, _, hvan⟩ := mlrt_integrand_vanish_outside hc hf tx ω
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -S) (b := S)) ?_
  intro s hs
  rw [Function.mem_support] at hs
  by_contra hnot
  simp [hvan s (abs_gt_of_notMem_Icc hnot)] at hs

private lemma continuous_fderiv_ray {n m : ℕ} (c : ℝ)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (tx : Spacetime n) (ω : SpaceVec n) :
    Continuous (fun s : ℝ ↦ fderiv ℝ f (tx + s • lightDir c ω)) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  exact (hf1.continuous_fderiv (by simp)).comp
    (continuous_const.add (continuous_id.smul continuous_const))

/-- Integrability of the `s`-integrand defining `mlrt c m k f tx ω`. -/
theorem integrable_mlrt_integrand {n m : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) (tx : Spacetime n) (ω : SpaceVec n) :
    Integrable (fun s : ℝ ↦ (s : ℂ) ^ k * f (tx + s • lightDir c ω) (fun _ ↦ lightDir c ω)) := by
  have hcont : Continuous (fun s : ℝ ↦
      (s : ℂ) ^ k * f (tx + s • lightDir c ω) (fun _ ↦ lightDir c ω)) :=
    (Complex.continuous_ofReal.pow k).mul
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Spacetime n) ℂ
        (fun _ ↦ lightDir c ω)).continuous.comp
        (hf.contDiff.continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))))
  exact hcont.integrable_of_hasCompactSupport (mlrt_integrand_compactSupport hc k hf tx ω)

/-- Expressing `mlrt c m k f tx ω` as an interval integral on `(-S)..S` whenever `f` vanishes on
the ray outside `[-S, S]`. -/
theorem mlrt_eq_intervalIntegral {n m : ℕ} (c : ℝ) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (tx : Spacetime n) (ω : SpaceVec n) {S : ℝ} (hS : 0 ≤ S)
    (hvan : ∀ s : ℝ, S < |s| → f (tx + s • lightDir c ω) = 0) :
    mlrt c m k f tx ω =
      ∫ s in (-S)..S, (s : ℂ) ^ k * f (tx + s • lightDir c ω) (fun _ ↦ lightDir c ω) := by
  rw [mlrt_apply]
  have hcompl : ∀ s ∉ Icc (-S) S,
      (s : ℂ) ^ k * f (tx + s • lightDir c ω) (fun _ ↦ lightDir c ω) = 0 :=
    fun s hs ↦ by simp [hvan s (abs_gt_of_notMem_Icc hs)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]

private lemma contDiff_eval_cmm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (E [×m]→L[ℝ] ℂ) × (Fin m → E) ↦ p.1 p.2) :=
  let B := (ContinuousLinearMap.id ℝ (E [×m]→L[ℝ] ℂ)).continuousMultilinearMapOption
  B.contDiff.comp (contDiff_pi' fun _ ↦ contDiff_id)

private lemma contDiff_mlrt_integrand {n m : ℕ} (c : ℝ) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (Spacetime n × SpaceVec n) × ℝ ↦
      (p.2 : ℂ) ^ k * f (p.1.1 + p.2 • lightDir c p.1.2) (fun _ ↦ lightDir c p.1.2)) := by
  have hpow : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Spacetime n × SpaceVec n) × ℝ ↦ (p.2 : ℂ) ^ k) :=
    ((Complex.ofRealCLM.contDiff).comp contDiff_snd).pow k
  have hdir : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Spacetime n × SpaceVec n) × ℝ ↦ lightDir c p.1.2) :=
    (contDiff_lightDir c).comp (contDiff_snd.comp contDiff_fst)
  have harg : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Spacetime n × SpaceVec n) × ℝ ↦ p.1.1 + p.2 • lightDir c p.1.2) :=
    (contDiff_fst.comp contDiff_fst).add (contDiff_snd.smul hdir)
  exact hpow.mul ((contDiff_eval_cmm m).comp ((hf.comp harg).prodMk (contDiff_pi' fun _ ↦ hdir)))

/-- Smoothness (`C^∞`) of `mlrt c m k f` jointly in `(tx, ω) : Spacetime n × SpaceVec n`. -/
theorem contDiff_mlrt {n m : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Spacetime n × SpaceVec n ↦ mlrt c m k f p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨tx₀, ω₀⟩
  obtain ⟨S, _, hvan⟩ := exists_bound_lightRay_vanish hc hf.hasCompactSupport (‖tx₀‖ + 1)
  let F : (Spacetime n × SpaceVec n) → ℝ → ℂ := fun p s ↦
    (s : ℂ) ^ k * f (p.1 + s • lightDir c p.2) (fun _ ↦ lightDir c p.2)
  have hparam : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Spacetime n × SpaceVec n ↦ ∫ s in Icc (-S) S, F p s)
      (Metric.ball (tx₀, ω₀) 1) :=
    (contDiff_mlrt_integrand c k hf.contDiff).contDiffOn.parametric_integral
      Metric.isOpen_ball isCompact_Icc Subset.rfl (measure_Icc_lt_top (μ := volume)).ne
  have hcongr : (fun p : Spacetime n × SpaceVec n ↦ mlrt c m k f p.1 p.2) =ᶠ[𝓝 (tx₀, ω₀)]
      (fun p : Spacetime n × SpaceVec n ↦ ∫ s in Icc (-S) S, F p s) := by
    filter_upwards [Metric.ball_mem_nhds (tx₀, ω₀) zero_lt_one] with p hp
    rw [Metric.mem_ball, dist_eq_norm] at hp
    have htx : ‖p.1‖ ≤ ‖tx₀‖ + 1 := by
      have h1 : ‖p.1 - tx₀‖ < 1 := (norm_fst_le (p - (tx₀, ω₀))).trans_lt hp
      calc ‖p.1‖ = ‖(p.1 - tx₀) + tx₀‖ := by simp
        _ ≤ ‖p.1 - tx₀‖ + ‖tx₀‖ := norm_add_le _ _
        _ ≤ ‖tx₀‖ + 1 := by linarith
    have hcompl : ∀ s ∉ Icc (-S) S, F p s = 0 :=
      fun s hs ↦ by simp [F, hvan p.1 p.2 s htx (abs_gt_of_notMem_Icc hs)]
    rw [mlrt_apply, ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  exact (hparam.contDiffAt (Metric.ball_mem_nhds (tx₀, ω₀) zero_lt_one)).congr_of_eventuallyEq
    hcongr

/-- Joint differentiability of `mlrt c m k f` in `(tx, ω)`. -/
theorem differentiable_mlrt {n m : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) :
    Differentiable ℝ (fun p : Spacetime n × SpaceVec n ↦ mlrt c m k f p.1 p.2) :=
  (contDiff_mlrt hc k hf).differentiable (by simp)

/-- Smoothness of `tx ↦ mlrt c m k f tx ω` for fixed `ω`. -/
theorem contDiff_mlrt_spacetime {n m : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) (ω : SpaceVec n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun tx : Spacetime n ↦ mlrt c m k f tx ω) :=
  (contDiff_mlrt hc k hf).comp (contDiff_id.prodMk contDiff_const)

/-- Differentiability of `tx ↦ mlrt c m k f tx ω` for fixed `ω`. -/
theorem differentiable_mlrt_spacetime {n m : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) (ω : SpaceVec n) :
    Differentiable ℝ (fun tx : Spacetime n ↦ mlrt c m k f tx ω) :=
  (contDiff_mlrt_spacetime hc k hf ω).differentiable (by simp)

/-- Smoothness of `ω ↦ mlrt c m k f tx ω` for fixed `tx`. -/
theorem contDiff_mlrt_dir {n m : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) (tx : Spacetime n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ω : SpaceVec n ↦ mlrt c m k f tx ω) :=
  (contDiff_mlrt hc k hf).comp (contDiff_const.prodMk contDiff_id)

/-- Differentiability of `ω ↦ mlrt c m k f tx ω` for fixed `tx`. -/
theorem differentiable_mlrt_dir {n m : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) (tx : Spacetime n) :
    Differentiable ℝ (fun ω : SpaceVec n ↦ mlrt c m k f tx ω) :=
  (contDiff_mlrt_dir hc k hf tx).differentiable (by simp)

private lemma fderiv_integral_of_ball_Icc {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → ℝ → ℂ} {p₀ v : P} {S : ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F))
    (hvan : ∀ p ∈ Metric.ball p₀ 1, ∀ s ∉ Icc (-S) S, F p s = 0)
    (g : ℝ → P →L[ℝ] ℂ) (hg : ∀ s : ℝ, HasFDerivAt (fun p ↦ F p s) (g s) p₀)
    (hgc : Continuous g) :
    fderiv ℝ (fun p ↦ ∫ s : ℝ, F p s) p₀ v = ∫ s : ℝ, g s v := by
  have hparam := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (k := Icc (-S) S) (s := Icc (-S) S)
    (Metric.ball_mem_nhds p₀ zero_lt_one) isCompact_Icc (measure_Icc_lt_top (μ := volume)).ne
    Subset.rfl (hF.contDiffOn.of_le (by simp))
  have hcongr : (fun p ↦ ∫ s : ℝ, F p s) =ᶠ[𝓝 p₀] (fun p ↦ ∫ s in Icc (-S) S, F p s) := by
    filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (hvan p hp)).symm
  have hfd_eq : (fun s : ℝ ↦ fderiv ℝ (fun p ↦ F p s) p₀) = g :=
    funext fun s ↦ (hg s).fderiv
  rw [(hparam.congr_of_eventuallyEq hcongr).fderiv, hfd_eq,
    ContinuousLinearMap.integral_apply hgc.continuousOn.integrableOn_Icc v]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
  have hev : (fun p ↦ F p s) =ᶠ[𝓝 p₀] 0 := by
    filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
    exact hvan p hp s hs
  have h0 : g s = 0 := by rw [← (hg s).fderiv, hev.fderiv_eq]; simp
  simp [h0]

private lemma continuous_lsmul_pow (k : ℕ) :
    Continuous (fun s : ℝ ↦
      ((ContinuousLinearMap.lsmul ℂ ℂ ((s : ℂ) ^ k)).restrictScalars ℝ : ℂ →L[ℝ] ℂ)) :=
  continuous_clm_apply.mpr fun _ ↦ by
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.lsmul_apply,
      smul_eq_mul]
    exact (Complex.continuous_ofReal.pow k).mul continuous_const

/-- Differentiation under the integral sign for `tx ↦ mlrt c m k f tx ω`. -/
theorem fderiv_mlrt_spacetime_apply {n m : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) (tx v : Spacetime n) (ω : SpaceVec n) :
    fderiv ℝ (fun y ↦ mlrt c m k f y ω) tx v =
      ∫ s : ℝ, (s : ℂ) ^ k * fderiv ℝ f (tx + s • lightDir c ω) v (fun _ ↦ lightDir c ω) := by
  obtain ⟨S, _, hvan⟩ := exists_bound_lightRay_vanish hc hf.hasCompactSupport (‖tx‖ + 1)
  let F : Spacetime n → ℝ → ℂ := fun y s ↦
    (s : ℂ) ^ k * f (y + s • lightDir c ω) (fun _ ↦ lightDir c ω)
  let g : ℝ → Spacetime n →L[ℝ] ℂ := fun s ↦
    (((ContinuousLinearMap.lsmul ℂ ℂ ((s : ℂ) ^ k)).restrictScalars ℝ).comp
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Spacetime n) ℂ
        (fun _ ↦ lightDir c ω))).comp (fderiv ℝ f (tx + s • lightDir c ω))
  have hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) :=
    (contDiff_mlrt_integrand c k hf.contDiff).comp
      ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
  have hvanF : ∀ y ∈ Metric.ball tx 1, ∀ s ∉ Icc (-S) S, F y s = 0 := fun y hy s hs ↦ by
    simp [F, hvan y ω s (norm_le_add_of_mem_ball hy) (abs_gt_of_notMem_Icc hs)]
  have hg : ∀ s : ℝ, HasFDerivAt (fun y ↦ F y s) (g s) tx := fun s ↦ by
    have hcomp := ((hf.contDiff.differentiable (by simp) _).hasFDerivAt).comp tx
      ((hasFDerivAt_id tx).add_const (s • lightDir c ω))
    have hderiv := (((ContinuousLinearMap.lsmul ℂ ℂ ((s : ℂ) ^ k)).restrictScalars ℝ).comp
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Spacetime n) ℂ
        (fun _ ↦ lightDir c ω))).hasFDerivAt.comp tx hcomp
    exact hderiv.congr_fderiv (by ext u; simp [g])
  have hgc : Continuous g := by
    refine (ContinuousLinearMap.compL ℝ (Spacetime n)
      ((Spacetime n) [×m]→L[ℝ] ℂ) ℂ).continuous₂.comp₂ ?_
        (continuous_fderiv_ray c hf.contDiff tx ω)
    exact (ContinuousLinearMap.compL ℝ ((Spacetime n) [×m]→L[ℝ] ℂ) ℂ ℂ).continuous₂.comp₂
      (continuous_lsmul_pow k) continuous_const
  simpa [mlrt_apply, F, g] using fderiv_integral_of_ball_Icc hF hvanF g hg hgc

/-- Integrability of the spacetime directional-derivative integrand of `mlrt c m k f`. -/
theorem integrable_mlrt_fderiv_integrand {n m : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) (tx v : Spacetime n) (ω : SpaceVec n) :
    Integrable (fun s : ℝ ↦
      (s : ℂ) ^ k * fderiv ℝ f (tx + s • lightDir c ω) v (fun _ ↦ lightDir c ω)) := by
  obtain ⟨S, _, hvan⟩ := exists_bound_lightRay_vanish hc hf.hasCompactSupport (‖tx‖ + 1)
  have hcont : Continuous (fun s : ℝ ↦
      (s : ℂ) ^ k * fderiv ℝ f (tx + s • lightDir c ω) v (fun _ ↦ lightDir c ω)) := by
    have hdf := (ContinuousLinearMap.apply ℝ ((Spacetime n) [×m]→L[ℝ] ℂ) v).continuous.comp
      (continuous_fderiv_ray c hf.contDiff tx ω)
    exact (Complex.continuous_ofReal.pow k).mul
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Spacetime n) ℂ
        (fun _ ↦ lightDir c ω)).continuous.comp hdf)
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -S) (b := S)) ?_)
  intro s hs
  rw [Function.mem_support] at hs
  by_contra hnot
  have hev : (fun y ↦ f (y + s • lightDir c ω)) =ᶠ[𝓝 tx] 0 := by
    filter_upwards [Metric.ball_mem_nhds tx zero_lt_one] with y hy
    exact hvan y ω s (norm_le_add_of_mem_ball hy) (abs_gt_of_notMem_Icc hnot)
  have hdf0 : fderiv ℝ f (tx + s • lightDir c ω) = 0 := by
    have hcomp := ((hf.contDiff.differentiable (by simp) _).hasFDerivAt).comp tx
      ((hasFDerivAt_id tx).add_const (s • lightDir c ω))
    have hcf : fderiv ℝ (fun y ↦ f (y + s • lightDir c ω)) tx =
        fderiv ℝ f (tx + s • lightDir c ω) := by
      simpa [Function.comp_def, ContinuousLinearMap.comp_id] using hcomp.fderiv
    have h1 : fderiv ℝ (fun y ↦ f (y + s • lightDir c ω)) tx = 0 := by simpa using hev.fderiv_eq
    rwa [hcf] at h1
  simp [hdf0] at hs

/-- Differentiation under the integral sign for `ω ↦ mlrt c m k f tx ω`. -/
theorem fderiv_mlrt_dir_apply {n m : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) (tx : Spacetime n) (ω v : SpaceVec n) :
    fderiv ℝ (fun ω' ↦ mlrt c m k f tx ω') ω v =
      ∫ s : ℝ, (s : ℂ) ^ k *
        ((s • fderiv ℝ f (tx + s • lightDir c ω) (lightDirLinearCLM n v)) (fun _ ↦ lightDir c ω) +
          ∑ j : Fin m, f (tx + s • lightDir c ω)
            (Function.update (fun _ ↦ lightDir c ω) j (lightDirLinearCLM n v))) := by
  obtain ⟨S, _, hvan⟩ := exists_bound_lightRay_vanish hc hf.hasCompactSupport ‖tx‖
  let F : SpaceVec n → ℝ → ℂ := fun ω' s ↦
    (s : ℂ) ^ k * f (tx + s • lightDir c ω') (fun _ ↦ lightDir c ω')
  let g : ℝ → SpaceVec n →L[ℝ] ℂ := fun s ↦
    ((ContinuousLinearMap.lsmul ℂ ℂ ((s : ℂ) ^ k)).restrictScalars ℝ).comp
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Spacetime n) ℂ
        (fun _ ↦ lightDir c ω) ∘L
        (fderiv ℝ f (tx + s • lightDir c ω) ∘L (s • lightDirLinearCLM n)) +
        ∑ j : Fin m, (f (tx + s • lightDir c ω)).toContinuousLinearMap
          (fun _ ↦ lightDir c ω) j ∘L lightDirLinearCLM n)
  have hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) :=
    (contDiff_mlrt_integrand c k hf.contDiff).comp
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have hvanF : ∀ ω' ∈ Metric.ball ω 1, ∀ s ∉ Icc (-S) S, F ω' s = 0 := fun ω' _ s hs ↦ by
    simp [F, hvan tx ω' s le_rfl (abs_gt_of_notMem_Icc hs)]
  have hg : ∀ s : ℝ, HasFDerivAt (fun ω' ↦ F ω' s) (g s) ω := fun s ↦ by
    have hlight : HasFDerivAt (fun ω' : SpaceVec n ↦ lightDir c ω') (lightDirLinearCLM n) ω := by
      have h1 := (hasFDerivAt_const (lightDir c 0) ω).add (lightDirLinearCLM n).hasFDerivAt
      rw [zero_add] at h1
      exact h1.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun ω' ↦ lightDir_eq_const_add c ω')
    have harg : HasFDerivAt (fun ω' : SpaceVec n ↦ tx + s • lightDir c ω')
        (s • lightDirLinearCLM n) ω := by
      have h1 := (hasFDerivAt_const tx ω).add (hlight.const_smul s)
      rwa [zero_add] at h1
    have hf_at := (hf.contDiff.differentiable (by simp) (tx + s • lightDir c ω)).hasFDerivAt
    have heval := (hf_at.comp ω harg).continuousMultilinearMap_apply (fun _ : Fin m ↦ hlight)
    have hderiv :=
      ((ContinuousLinearMap.lsmul ℂ ℂ ((s : ℂ) ^ k)).restrictScalars ℝ).hasFDerivAt.comp ω heval
    exact hderiv.congr_fderiv (by ext u; simp [g])
  have hgc : Continuous g := by
    have hcont_f : Continuous (fun s : ℝ ↦ f (tx + s • lightDir c ω)) :=
      hf.contDiff.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    have h1 : Continuous (fun s : ℝ ↦
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Spacetime n) ℂ
          (fun _ ↦ lightDir c ω) ∘L
          (fderiv ℝ f (tx + s • lightDir c ω) ∘L (s • lightDirLinearCLM n)))) :=
      (ContinuousLinearMap.compL ℝ (SpaceVec n) ((Spacetime n) [×m]→L[ℝ] ℂ) ℂ).continuous₂.comp₂
        continuous_const
        ((ContinuousLinearMap.compL ℝ (SpaceVec n) (Spacetime n)
          ((Spacetime n) [×m]→L[ℝ] ℂ)).continuous₂.comp₂
          (continuous_fderiv_ray c hf.contDiff tx ω) (continuous_id.smul continuous_const))
    have h2 : Continuous (fun s : ℝ ↦
        ∑ j : Fin m, (f (tx + s • lightDir c ω)).toContinuousLinearMap
          (fun _ ↦ lightDir c ω) j ∘L lightDirLinearCLM n) :=
      continuous_finsetSum _ fun j _ ↦
        (ContinuousLinearMap.compL ℝ (SpaceVec n) (Spacetime n) ℂ).continuous₂.comp₂
          (continuous_clm_apply.mpr fun w ↦
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Spacetime n) ℂ
              (Function.update (fun _ ↦ lightDir c ω) j w)).continuous.comp hcont_f)
          continuous_const
    exact (ContinuousLinearMap.compL ℝ (SpaceVec n) ℂ ℂ).continuous₂.comp₂
      (continuous_lsmul_pow k) (h1.add h2)
  have hmlrt : (fun ω' ↦ mlrt c m k f tx ω') = fun ω' ↦ ∫ s : ℝ, F ω' s :=
    funext fun ω' ↦ mlrt_apply c m k f tx ω'
  rw [hmlrt]
  refine (fderiv_integral_of_ball_Icc (v := v) hF hvanF g hg hgc).trans
    (integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_))
  simp only [g, ContinuousLinearMap.comp_apply, add_apply, sum_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.lsmul_apply, smul_eq_mul,
    smul_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply,
    ContinuousMultilinearMap.apply_apply, map_smul]

/-- Continuity of `l ↦ mlrt c m k f l.1 ω` on `↥(orthogonalHyperplane (lightDir c ω))`. -/
theorem continuous_mlrt_hyperplane {n m : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) (ω : SpaceVec n) :
    Continuous (fun l : ↥(orthogonalHyperplane (lightDir c ω)) ↦ mlrt c m k f l.1 ω) :=
  ((contDiff_mlrt_spacetime hc k hf ω).continuous).comp continuous_subtype_val

/-- Compact support of `l ↦ mlrt c m k f l.1 ω` on `↥(orthogonalHyperplane (lightDir c ω))`. -/
theorem hasCompactSupport_mlrt_hyperplane {n m : ℕ} (c : ℝ) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) (ω : SpaceVec n) :
    HasCompactSupport (fun l : ↥(orthogonalHyperplane (lightDir c ω)) ↦ mlrt c m k f l.1 ω) := by
  obtain ⟨R, hR⟩ := hf.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Spacetime n)
  let R₀ := max R 0
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ↥(orthogonalHyperplane (lightDir c ω))) R₀) fun l hl ↦ ?_
  rw [Function.mem_support] at hl
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  rw [not_le] at hgt
  apply hl
  rw [mlrt_apply]
  have hint_zero : ∀ s : ℝ, f (l.1 + s • lightDir c ω) = 0 := fun s ↦ by
    have hperp : ⟪l.1, s • lightDir c ω⟫_ℝ = 0 := by
      rw [inner_smul_right, (mem_orthogonalHyperplane_iff _ _).mp l.2, mul_zero]
    have hnorm : ‖l.1‖ ≤ ‖l.1 + s • lightDir c ω‖ := by
      have hsq : ‖l.1‖ ^ 2 ≤ ‖l.1 + s • lightDir c ω‖ ^ 2 := by
        rw [norm_add_sq_real, hperp]; linarith [sq_nonneg ‖s • lightDir c ω‖]
      nlinarith [norm_nonneg l.1, norm_nonneg (l.1 + s • lightDir c ω)]
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have hball := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hR₀ : R ≤ R₀ := le_max_left _ _
    have hl1 : ‖l.1‖ = ‖l‖ := rfl
    linarith
  simp [hint_zero]

/-- Smoothness of `t ↦ mlrt c m k f (lightDir t x) ω`. -/
theorem contDiff_mlrt_time {n m : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) (x ω : SpaceVec n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ mlrt c m k f (lightDir t x) ω) := by
  have hfun : (fun t : ℝ ↦ lightDir t x) =
      fun t ↦ t • EuclideanSpace.single 0 (1 : ℝ) + lightDir 0 x :=
    funext fun t ↦ lightDir_eq_add_smul_single t x
  refine (contDiff_mlrt_spacetime hc k hf ω).comp ?_
  rw [hfun]
  exact (contDiff_id.smul contDiff_const).add contDiff_const

/-- Compact support of `t ↦ mlrt c m k f (lightDir t x) ω` when `‖ω‖ = 1`. -/
theorem hasCompactSupport_mlrt_time {n m : ℕ} (c : ℝ) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) (x : SpaceVec n) {ω : SpaceVec n}
    (hω : ‖ω‖ = 1) :
    HasCompactSupport (fun t : ℝ ↦ mlrt c m k f (lightDir t x) ω) := by
  obtain ⟨R, hR⟩ := hf.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Spacetime n)
  let R₀ := max R 0
  let T := R₀ + |c| * (R₀ + ‖x‖)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T)) ?_
  intro t ht
  rw [Function.mem_support] at ht
  by_contra hnot
  have hgt := abs_gt_of_notMem_Icc hnot
  apply ht
  rw [mlrt_apply]
  have hint_zero : ∀ s : ℝ, f (lightDir t x + s • lightDir c ω) = 0 := fun s ↦ by
    have hRlt : R < ‖lightDir t x + s • lightDir c ω‖ := by
      have hR₀ : R ≤ R₀ := le_max_left _ _
      by_cases hs : R₀ + ‖x‖ < |s|
      · have hsp : R₀ < ‖x + s • ω‖ := by
          have h1 : |s| = ‖s • ω‖ := by rw [norm_smul, Real.norm_eq_abs, hω, mul_one]
          have h2 : ‖s • ω‖ ≤ ‖x + s • ω‖ + ‖x‖ := by
            calc ‖s • ω‖ = ‖(x + s • ω) - x‖ := by simp
              _ ≤ ‖x + s • ω‖ + ‖x‖ := norm_sub_le _ _
          linarith
        have hsp_le : ‖x + s • ω‖ ≤ ‖lightDir t x + s • lightDir c ω‖ := by
          have hsp_eq : spatialPart (lightDir t x + s • lightDir c ω) = x + s • ω := by
            ext i; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hsq : ‖x + s • ω‖ ^ 2 ≤ ‖lightDir t x + s • lightDir c ω‖ ^ 2 := by
            rw [norm_sq_spacetime, hsp_eq]
            linarith [sq_nonneg ((lightDir t x + s • lightDir c ω) 0)]
          nlinarith [norm_nonneg (x + s • ω), norm_nonneg (lightDir t x + s • lightDir c ω)]
        linarith
      · rw [not_lt] at hs
        have htime : R₀ < |t + s * c| := by
          have hsc : |s * c| ≤ |c| * (R₀ + ‖x‖) := by
            rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg c)
          have htri : |t| ≤ |t + s * c| + |s * c| := by
            calc |t| = |(t + s * c) - s * c| := by ring_nf
              _ ≤ |t + s * c| + |s * c| := abs_sub _ _
          linarith
        have htime_eq : (lightDir t x + s • lightDir c ω) 0 = t + s * c := by
          simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have htime_le : |t + s * c| ≤ ‖lightDir t x + s • lightDir c ω‖ := by
          have hsq : |t + s * c| ^ 2 ≤ ‖lightDir t x + s • lightDir c ω‖ ^ 2 := by
            rw [norm_sq_spacetime, htime_eq, sq_abs]
            linarith [sq_nonneg ‖spatialPart (lightDir t x + s • lightDir c ω)‖]
          nlinarith [abs_nonneg (t + s * c), norm_nonneg (lightDir t x + s • lightDir c ω)]
        linarith
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have hball := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    linarith
  simp [hint_zero]

end SupportAndSmoothness

section LowerMomentDetermination

/-- Directional derivative `D_v F x := fderiv ℝ F x v` for a complex-valued function `F` on a real
normed space `E`. -/
def dirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (F : E → ℂ) (x : E) : ℂ :=
  fderiv ℝ F x v

/-- Function-level unfolding of `dirDeriv`. -/
lemma dirDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    dirDeriv v = fun F x ↦ fderiv ℝ F x v := by rfl

@[simp]
theorem dirDeriv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (F : E → ℂ) (x : E) :
    dirDeriv v F x = fderiv ℝ F x v := by rfl

/-- Linearity of `dirDeriv` under complex scalar multiplication. -/
theorem dirDeriv_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (a : ℂ) (F : E → ℂ) (x : E) (hF : DifferentiableAt ℝ F x) :
    dirDeriv v (fun y ↦ a * F y) x = a * dirDeriv v F x := by
  have hcomp : HasFDerivAt (fun y ↦ a * F y)
      (((ContinuousLinearMap.lsmul ℂ ℂ a).restrictScalars ℝ).comp (fderiv ℝ F x)) x :=
    ((ContinuousLinearMap.lsmul ℂ ℂ a).restrictScalars ℝ).hasFDerivAt.comp x hF.hasFDerivAt
  rw [dirDeriv_apply, hcomp.fderiv]
  simp

private lemma hasDerivAt_ray_eval {n m : ℕ} {c : ℝ}
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (tx : Spacetime n) (ω : SpaceVec n) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ f (tx + r • lightDir c ω) (fun _ ↦ lightDir c ω))
      ((fderiv ℝ f (tx + s • lightDir c ω) (lightDir c ω)) (fun _ ↦ lightDir c ω)) s := by
  have hline : HasDerivAt (fun r : ℝ ↦ tx + r • lightDir c ω) (lightDir c ω) s := by
    simpa using ((hasDerivAt_id s).smul_const (lightDir c ω)).const_add tx
  have hf_at := (hf.differentiable (by simp) (tx + s • lightDir c ω)).hasFDerivAt
  have hev := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Spacetime n) ℂ
    (fun _ ↦ lightDir c ω)).hasFDerivAt.comp (tx + s • lightDir c ω) hf_at
  exact hev.comp_hasDerivAt s hline

private lemma ray_eval_deriv_vanish {n m : ℕ} (c : ℝ)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (tx : Spacetime n) (ω : SpaceVec n) {S : ℝ}
    (hvan : ∀ s : ℝ, S < |s| → f (tx + s • lightDir c ω) = 0) :
    (∀ s ∉ Icc (-(S + 1)) (S + 1),
      (fderiv ℝ f (tx + s • lightDir c ω) (lightDir c ω)) (fun _ ↦ lightDir c ω) = 0) ∧
      IntervalIntegrable
        (fun s ↦ (fderiv ℝ f (tx + s • lightDir c ω) (lightDir c ω)) (fun _ ↦ lightDir c ω))
        volume (-(S + 1)) (S + 1) ∧
      f (tx + (S + 1) • lightDir c ω) (fun _ ↦ lightDir c ω) = 0 ∧
      f (tx + -(S + 1) • lightDir c ω) (fun _ ↦ lightDir c ω) = 0 := by
  refine ⟨fun s hs ↦ ?_, ?_, ?_, ?_⟩
  · have hS' : S + 1 < |s| := abs_gt_of_notMem_Icc hs
    have hev : (fun r ↦ f (tx + r • lightDir c ω) (fun _ ↦ lightDir c ω)) =ᶠ[𝓝 s] 0 := by
      filter_upwards [Metric.ball_mem_nhds s zero_lt_one] with r hr
      rw [Metric.mem_ball, Real.dist_eq] at hr
      have habs : S < |r| := by
        have h1 : |s| - |r| ≤ |s - r| := abs_sub_abs_le_abs_sub s r
        have h2 : |r - s| = |s - r| := abs_sub_comm r s
        linarith
      simp [hvan r habs]
    have h0 : deriv (fun r ↦ f (tx + r • lightDir c ω) (fun _ ↦ lightDir c ω)) s = 0 := by
      rw [hev.deriv_eq]
      change deriv (fun _ : ℝ ↦ (0 : ℂ)) s = 0
      exact deriv_const s 0
    rw [← (hasDerivAt_ray_eval hf tx ω s).deriv, h0]
  · have hdir : Continuous (fun s : ℝ ↦ fderiv ℝ f (tx + s • lightDir c ω) (lightDir c ω)) :=
      (ContinuousLinearMap.apply ℝ ((Spacetime n) [×m]→L[ℝ] ℂ) (lightDir c ω)).continuous.comp
        (continuous_fderiv_ray c hf tx ω)
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Spacetime n) ℂ
      (fun _ ↦ lightDir c ω)).continuous.comp hdir).intervalIntegrable _ _
  · rw [hvan (S + 1) (lt_abs.mpr (Or.inl (by linarith))), zero_apply]
  · rw [hvan (-(S + 1)) (lt_abs.mpr (Or.inr (by linarith))), zero_apply]

/-- Directional derivative along `lightDir c ω` of the zeroth moment `mlrt c m 0 f · ω` vanishes
identically. -/
theorem directionalDeriv_mlrt_zero {n m : ℕ} {c : ℝ} (hc : 0 < c)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) (tx : Spacetime n) (ω : SpaceVec n) :
    fderiv ℝ (fun y ↦ mlrt c m 0 f y ω) tx (lightDir c ω) = 0 := by
  rw [fderiv_mlrt_spacetime_apply hc 0 hf tx (lightDir c ω) ω]
  obtain ⟨S, hS, hvan⟩ := mlrt_integrand_vanish_outside hc hf tx ω
  obtain ⟨hcompl, hint, hg_pos, hg_neg⟩ := ray_eval_deriv_vanish c hf.contDiff tx ω hvan
  let S' := S + 1
  let g' : ℝ → ℂ := fun s ↦
    (fderiv ℝ f (tx + s • lightDir c ω) (lightDir c ω)) (fun _ ↦ lightDir c ω)
  have h0 : (∫ s : ℝ, (s : ℂ) ^ 0 * g' s) = ∫ s in (-S')..S', g' s := by
    simp_rw [pow_zero, one_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
  change (∫ s : ℝ, (s : ℂ) ^ 0 * g' s) = 0
  rw [h0, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_ray_eval hf.contDiff tx ω s) hint, hg_pos, hg_neg, sub_self]

/-- Differentiating `mlrt c m (k + 1) f · ω` along `lightDir c ω` lowers the moment order by
one with factor `-(k + 1)`. -/
theorem directionalDeriv_mlrt_succ {n m : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) (tx : Spacetime n) (ω : SpaceVec n) :
    fderiv ℝ (fun y ↦ mlrt c m (k + 1) f y ω) tx (lightDir c ω) =
      -((k + 1 : ℂ)) * mlrt c m k f tx ω := by
  rw [fderiv_mlrt_spacetime_apply hc (k + 1) hf tx (lightDir c ω) ω]
  obtain ⟨S, hS, hvan⟩ := mlrt_integrand_vanish_outside hc hf tx ω
  obtain ⟨hcompl0, hg'_int, hg_pos, hg_neg⟩ := ray_eval_deriv_vanish c hf.contDiff tx ω hvan
  let S' := S + 1
  let g : ℝ → ℂ := fun s ↦ f (tx + s • lightDir c ω) (fun _ ↦ lightDir c ω)
  let g' : ℝ → ℂ := fun s ↦
    (fderiv ℝ f (tx + s • lightDir c ω) (lightDir c ω)) (fun _ ↦ lightDir c ω)
  have hcompl : ∀ s ∉ Icc (-S') S', (s : ℂ) ^ (k + 1) * g' s = 0 :=
    fun s hs ↦ by dsimp only [g']; rw [hcompl0 s hs, mul_zero]
  have hint_eq : (∫ s : ℝ, (s : ℂ) ^ (k + 1) * g' s) =
      ∫ s in (-S')..S', (s : ℂ) ^ (k + 1) * g' s := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
  let u : ℝ → ℂ := fun s ↦ (s : ℂ) ^ (k + 1)
  let u' : ℝ → ℂ := fun s ↦ (k + 1 : ℂ) * (s : ℂ) ^ k
  have hu : ∀ s, HasDerivAt u (u' s) s := fun s ↦ by
    have hpow := (Complex.ofRealCLM.hasDerivAt (x := s)).pow (k + 1)
    convert hpow using 1
    · ext x; simp [u]
    · simp [u']
  have hu'_int : IntervalIntegrable u' volume (-S') S' :=
    (continuous_const.mul (Complex.continuous_ofReal.pow k)).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun s _ ↦ hu s) (fun s _ ↦ hasDerivAt_ray_eval hf.contDiff tx ω s) hu'_int hg'_int
  change (∫ s : ℝ, (s : ℂ) ^ (k + 1) * g' s) = -((k + 1 : ℂ)) * mlrt c m k f tx ω
  rw [hint_eq]
  change ∫ s in (-S')..S', u s * g' s = _
  rw [hibp, hg_pos, hg_neg, mul_zero, mul_zero, sub_self, zero_sub]
  have hmlrt_int : mlrt c m k f tx ω = ∫ s in (-S')..S', (s : ℂ) ^ k * g s :=
    mlrt_eq_intervalIntegral c k tx ω (by linarith) (fun s hs ↦ hvan s (by linarith))
  rw [hmlrt_int, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  dsimp only [u']
  ring

/-- Iterated directional differentiation formula along `lightDir c ω` for `p ≤ k`. -/
theorem iteratedDirectionalDeriv_mlrt {n m : ℕ} {c : ℝ} (hc : 0 < c) {p k : ℕ}
    (hp : p ≤ k) {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) (tx : Spacetime n) (ω : SpaceVec n) :
    (dirDeriv (lightDir c ω))^[p] (fun y ↦ mlrt c m k f y ω) tx =
      (-1 : ℂ) ^ p * (Nat.descFactorial k p : ℂ) * mlrt c m (k - p) f tx ω := by
  induction p generalizing tx with
  | zero => simp
  | succ p ih =>
    have hp0 : p ≤ k := Nat.le_of_succ_le hp
    have hfun : (dirDeriv (lightDir c ω))^[p] (fun y ↦ mlrt c m k f y ω) =
        fun y ↦ (-1 : ℂ) ^ p * (Nat.descFactorial k p : ℂ) * mlrt c m (k - p) f y ω :=
      funext fun y ↦ ih hp0 y
    rw [Function.iterate_succ_apply', hfun,
      dirDeriv_const_mul _ _ _ tx (differentiable_mlrt_spacetime hc (k - p) hf ω tx)]
    have hk_eq : k - p = (k - (p + 1)) + 1 := by omega
    rw [dirDeriv_apply, hk_eq, directionalDeriv_mlrt_succ hc (k - (p + 1)) hf tx ω]
    have hdesc : (Nat.descFactorial k (p + 1) : ℂ) =
        (Nat.descFactorial k p : ℂ) * ((k - (p + 1) : ℕ) + 1 : ℂ) := by
      rw [Nat.descFactorial_succ, mul_comm]
      push_cast
      have hcast : ((k - p : ℕ) : ℂ) = ((k - (p + 1) : ℕ) : ℂ) + 1 := by exact_mod_cast hk_eq
      rw [hcast]
    rw [hdesc, pow_succ]
    ring

/-- If the `k`-th moment `mlrt c m k f · ω` vanishes on `Spacetime n`, then all lower moments
`j ≤ k` vanish as well. -/
theorem mlrt_eq_zero_of_top_moment_eq_zero {n m : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) (ω : SpaceVec n)
    (hk : ∀ tx : Spacetime n, mlrt c m k f tx ω = 0) :
    ∀ j ≤ k, ∀ tx : Spacetime n, mlrt c m j f tx ω = 0 := by
  intro j hj tx
  have hfun : (fun y ↦ mlrt c m k f y ω) = 0 := funext hk
  have hiter0 : ∀ r : ℕ, (dirDeriv (lightDir c ω))^[r] (0 : Spacetime n → ℂ) = 0 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ihr =>
      rw [Function.iterate_succ_apply', ihr]
      ext y; simp [dirDeriv_apply]
  have hdesc := iteratedDirectionalDeriv_mlrt hc (p := k - j) (Nat.sub_le k j) hf tx ω
  rw [hfun, hiter0 (k - j), Pi.zero_apply, Nat.sub_sub_self hj] at hdesc
  have hne : (-1 : ℂ) ^ (k - j) * (Nat.descFactorial k (k - j) : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num))
      (by exact_mod_cast (Nat.descFactorial_pos.mpr (Nat.sub_le k j)).ne')
  exact (mul_eq_zero.mp hdesc.symm).resolve_left hne

end LowerMomentDetermination

end Papers.arxiv_2510_18450
