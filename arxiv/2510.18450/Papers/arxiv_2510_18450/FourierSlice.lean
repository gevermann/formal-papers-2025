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
public import Papers.arxiv_2510_18450.FourierSlice.Analytic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier Slice Theorems, Spacelike Cone Openness, and Partial-Sphere Scalar Injectivity

This module establishes the repaired scalar Fourier Slice Theorem (`fourier_slice_thm`) together
with a counterexample (`fst_literal_false`) to the literal `√2` prefactor for general `c > 0`,
openness and nonemptiness of the spacelike reconstruction cone `spacelikeSliceCone` (`H_n`), scalar
MLRT partial-sphere injectivity (`scalar_mlrt_partial_sphere_inj`), the vector Fourier slice
identities (`fourier_slice_vec_eq1` and repaired `fourier_slice_vec_eq2` with literal
counterexample `eq2_literal_false`), and the general higher-rank tensor moment identity
(`fourier_slice_tensor_moment`). All results use only standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18450

open MeasureTheory Set
open scoped InnerProductSpace Topology

section ScalarFourierSlice

private lemma norm_exp_neg_I_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x ζ : E) :
    ‖Complex.exp (-Complex.I * (⟪x, ζ⟫_ℝ : ℂ))‖ = 1 := by
  have h : -Complex.I * (⟪x, ζ⟫_ℝ : ℂ) = (-⟪x, ζ⟫_ℝ : ℝ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Embed a complex-valued function `f : E → ℂ` as a $0$-tensor field `E → E [×0]→L[ℝ] ℂ`. -/
def scalarTensor0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℂ) :
    E → E [×0]→L[ℝ] ℂ :=
  fun x ↦ ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 ↦ E) (f x)

/-- Function-level unfolding of `scalarTensor0`. -/
lemma scalarTensor0_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℂ) :
    scalarTensor0 f =
      fun x ↦ ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 ↦ E) (f x) := by rfl

/-- Pointwise evaluation of `scalarTensor0`. -/
@[simp]
theorem scalarTensor0_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℂ) (x : E) (v : Fin 0 → E) :
    scalarTensor0 f x v = f x := by rfl

/-- The `(0, 0)`-MLRT of `scalarTensor0 f` reduces to the line integral of `f` along
`tx + s • lightDir c ω`. -/
theorem mlrt_zero_scalarTensor0 {n : ℕ} (c : ℝ) (f : Spacetime n → ℂ) (tx : Spacetime n)
    (ω : SpaceVec n) :
    mlrt c 0 0 (scalarTensor0 f) tx ω = ∫ s : ℝ, f (tx + s • lightDir c ω) := by
  simp [mlrt_apply]

private noncomputable def orthogonalHyperplaneEquivOfPosSmul {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (v : Spacetime n) :
    ↥(orthogonalHyperplane (κ⁻¹ • v)) ≃ₗᵢ[ℝ] ↥(orthogonalHyperplane v) where
  toFun y := ⟨y.1, by
    have hy := y.2
    rw [mem_orthogonalHyperplane_iff] at hy ⊢
    have h0 : κ⁻¹ * ⟪y.1, v⟫_ℝ = 0 := by simpa [inner_smul_right] using hy
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hκ.ne')⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨y.1, by
    rw [mem_orthogonalHyperplane_iff, inner_smul_right,
      (mem_orthogonalHyperplane_iff v y.1).mp y.2, mul_zero]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

private lemma integral_exp_mul_eq_hyperplane {n : ℕ} {c : ℝ} (_hc : 0 < c)
    {ω : SpaceVec n} (hω : ‖ω‖ = 1) {ζ : Spacetime n} (hζ : ⟪ζ, lightDir c ω⟫_ℝ = 0)
    {h : Spacetime n → ℂ} (hh : Integrable h volume) :
    ∫ tx : Spacetime n, Complex.exp (-Complex.I * (⟪tx, ζ⟫_ℝ : ℂ)) * h tx =
      (Real.sqrt (c ^ 2 + 1) : ℂ) *
        hyperplaneFourier c ω (fun tx ↦ ∫ s : ℝ, h (tx + s • lightDir c ω)) ζ := by
  let v := lightDir c ω
  let κ := Real.sqrt (c ^ 2 + 1)
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (by positivity)
  let u : Spacetime n := κ⁻¹ • v
  have hv_norm : ‖v‖ = κ := norm_lightDir_of_mem_sphere c (by simpa using hω)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hκ_pos), hv_norm,
      inv_mul_cancel₀ hκ_pos.ne']
  have huζ : ⟪u, ζ⟫_ℝ = 0 := by
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm, hζ, mul_zero]
  let G : Spacetime n → ℂ := fun tx ↦ Complex.exp (-Complex.I * (⟪tx, ζ⟫_ℝ : ℂ)) * h tx
  have hG_int : Integrable G volume :=
    hh.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun tx ↦ (norm_exp_neg_I_inner tx ζ).le)
  have hG_prod : Integrable (fun sy : ℝ × ↥(orthogonalHyperplane u) ↦ G (sy.1 • u + sy.2.1))
      (volume.prod volume) :=
    ((measurePreserving_orthogonalSliceMeasurableEquiv u hu_norm).integrable_comp_emb
      (orthogonalSliceMeasurableEquiv u hu_norm).measurableEmbedding).mpr hG_int
  rw [integral_comp_orthogonalSlice u hu_norm hG_int, integral_integral_swap hG_prod]
  have h_inner : ∀ l : ↥(orthogonalHyperplane u),
      (∫ r : ℝ, G (r • u + l.1)) =
        (κ : ℂ) * (∫ s : ℝ, h (l.1 + s • v)) * Complex.exp (-Complex.I * (⟪l.1, ζ⟫_ℝ : ℂ)) := by
    intro l
    have hG_eq : (fun r : ℝ ↦ G (r • u + l.1)) =
        fun r ↦ Complex.exp (-Complex.I * (⟪l.1, ζ⟫_ℝ : ℂ)) * h (r • u + l.1) := by
      ext r
      dsimp only [G]
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, huζ, mul_zero, zero_add]
    rw [hG_eq, integral_const_mul]
    have hcomp := Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun r : ℝ ↦ h (r • u + l.1)) κ (hR := hκ_pos.le)
    simp only [Module.finrank_self, pow_one, smul_eq_mul] at hcomp
    have hsmul : (fun s : ℝ ↦ h ((κ * s) • u + l.1)) = fun s : ℝ ↦ h (l.1 + s • v) := by
      ext s
      have heq : (κ * s) • u = s • v := by
        dsimp only [u]
        rw [smul_smul, mul_assoc, mul_comm s κ⁻¹, ← mul_assoc, mul_inv_cancel₀ hκ_pos.ne',
          one_mul]
      rw [heq, add_comm]
    rw [hsmul] at hcomp
    have h_line : ∫ r : ℝ, h (r • u + l.1) = (κ : ℂ) * ∫ s : ℝ, h (l.1 + s • v) := by
      rw [hcomp, Complex.real_smul, ← mul_assoc]
      have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ_pos.ne'
      rw [Complex.ofReal_inv, mul_inv_cancel₀ hκc, one_mul]
    rw [h_line]
    ring
  simp_rw [h_inner, mul_assoc, integral_const_mul]
  let e := orthogonalHyperplaneEquivOfPosSmul hκ_pos v
  have hmp : MeasurePreserving (e.toHomeomorph.toMeasurableEquiv) volume volume :=
    e.measurePreserving
  rw [hyperplaneFourier_apply, ← hmp.integral_comp'
    (fun l : ↥(orthogonalHyperplane v) ↦
      (∫ s : ℝ, h (l.1 + s • v)) * Complex.exp (-Complex.I * (⟪l.1, ζ⟫_ℝ : ℂ)))]
  congr 1 with l

/-- Repaired Fourier Slice Theorem (`FST`): for `0 < c`, `f ∈ L^1(ℝ^{1+n})`, `‖ω‖ = 1`, and
`ζ ⊥ (c, ω)`, `unnormFourier f ζ` equals `√(c^2 + 1) * hyperplaneFourier c ω (L^{0,0} f (·, ω)) ζ`.
The literal paper prefactor `√2` holds only when `c = 1`. -/
theorem fourier_slice_thm {n : ℕ} {c : ℝ} (hc : 0 < c) {f : Spacetime n → ℂ}
    (hf : Integrable f volume) {ω : SpaceVec n} (hω : ‖ω‖ = 1)
    {ζ : Spacetime n} (hζ : ⟪ζ, lightDir c ω⟫_ℝ = 0) :
    unnormFourier f ζ = (Real.sqrt (c ^ 2 + 1) : ℂ) *
      hyperplaneFourier c ω (fun tx ↦ mlrt c 0 0 (scalarTensor0 f) tx ω) ζ := by
  simpa [unnormFourier_apply, mlrt_zero_scalarTensor0] using
    integral_exp_mul_eq_hyperplane hc hω hζ hf

/-- Counterexample showing the literal `√2` prefactor in the paper's `FST` fails when `c ≠ 1`
(specifically at `n = 2, c = 2, ω = e₀, ζ = 0`). -/
theorem fst_literal_false :
    ∃ (f : Spacetime 2 → ℂ) (ω : SpaceVec 2),
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ Integrable f volume ∧ ‖ω‖ = 1 ∧
      ⟪(0 : Spacetime 2), lightDir 2 ω⟫_ℝ = 0 ∧
      unnormFourier f 0 ≠ (Real.sqrt 2 : ℂ) *
        hyperplaneFourier 2 ω (fun tx ↦ mlrt 2 0 0 (scalarTensor0 f) tx ω) 0 := by
  let b : ContDiffBump (0 : Spacetime 2) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f : Spacetime 2 → ℂ := fun tx ↦ ((b tx : ℝ) : ℂ)
  let ω : SpaceVec 2 := EuclideanSpace.single 0 (1 : ℝ)
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hf_cpt : HasCompactSupport f := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hf_int : Integrable f volume := hf_cd.continuous.integrable_of_hasCompactSupport hf_cpt
  have hω : ‖ω‖ = 1 := by simp [ω]
  have hζ : ⟪(0 : Spacetime 2), lightDir 2 ω⟫_ℝ = 0 := inner_zero_left _
  have hb_int : Integrable (fun tx : Spacetime 2 ↦ b tx) volume :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hpos : 0 < ∫ tx : Spacetime 2, b tx := by
    rw [integral_pos_iff_support_of_nonneg (fun tx ↦ b.nonneg) hb_int]
    have hopen : IsOpen (Function.support (b : Spacetime 2 → ℝ)) :=
      isOpen_ne_fun b.continuous continuous_const
    have h0 : (0 : Spacetime 2) ∈ Function.support (b : Spacetime 2 → ℝ) := by
      rw [Function.mem_support, b.one_of_mem_closedBall (by simp [b])]
      exact one_ne_zero
    exact hopen.measure_pos volume ⟨0, h0⟩
  have hf0 : unnormFourier f 0 = ((∫ tx : Spacetime 2, b tx : ℝ) : ℂ) := by
    rw [unnormFourier_apply]
    have heq : (fun tx : Spacetime 2 ↦
        Complex.exp (-Complex.I * (⟪tx, (0 : Spacetime 2)⟫_ℝ : ℂ)) • f tx) = f := by
      ext tx; simp
    rw [heq]
    exact integral_ofReal
  have hf0_ne : unnormFourier f 0 ≠ 0 := by
    rw [hf0]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  refine ⟨f, ω, hf_cd, hf_cpt, hf_int, hω, hζ, ?_⟩
  intro heq
  have hrep := fourier_slice_thm (by norm_num : (0 : ℝ) < 2) hf_int hω hζ
  have hcomb : (Real.sqrt (2 ^ 2 + 1) : ℂ) *
      hyperplaneFourier 2 ω (fun tx ↦ mlrt 2 0 0 (scalarTensor0 f) tx ω) 0 =
      (Real.sqrt 2 : ℂ) *
        hyperplaneFourier 2 ω (fun tx ↦ mlrt 2 0 0 (scalarTensor0 f) tx ω) 0 := hrep.symm.trans heq
  have hh_ne : hyperplaneFourier 2 ω (fun tx ↦ mlrt 2 0 0 (scalarTensor0 f) tx ω) 0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hrep
    exact hf0_ne hrep
  have hsqrt_c : (Real.sqrt (2 ^ 2 + 1) : ℂ) = (Real.sqrt 2 : ℂ) := mul_right_cancel₀ hh_ne hcomb
  have hsqrt_r : Real.sqrt (2 ^ 2 + 1) = Real.sqrt 2 := Complex.ofReal_injective hsqrt_c
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hsqrt_r
  norm_num at hsq

end ScalarFourierSlice

section OpenConeAndVectorSlice

/-- The open spacelike reconstruction cone for parameter `c > 0`:
`{ ζ | c * |ζ 0| < ‖spatialPart ζ‖ ∧ ∃ ω ∈ sphereBall ω₀ δ, ⟪ζ, lightDir c ω⟫_ℝ = 0 }`. -/
def spacelikeSliceConeC {n : ℕ} (c : ℝ) (ω₀ : SpaceVec n) (δ : ℝ) : Set (Spacetime n) :=
  { ζ | c * |ζ 0| < ‖spatialPart ζ‖ ∧ ∃ ω ∈ sphereBall ω₀ δ, ⟪ζ, lightDir c ω⟫_ℝ = 0 }

/-- Function-level unfolding of `spacelikeSliceConeC`. -/
lemma spacelikeSliceConeC_def {n : ℕ} (c : ℝ) (ω₀ : SpaceVec n) (δ : ℝ) :
    spacelikeSliceConeC c ω₀ δ =
      { ζ | c * |ζ 0| < ‖spatialPart ζ‖ ∧ ∃ ω ∈ sphereBall ω₀ δ, ⟪ζ, lightDir c ω⟫_ℝ = 0 } :=
  by rfl

/-- Membership characterization for `spacelikeSliceConeC`. -/
@[simp]
theorem mem_spacelikeSliceConeC_iff {n : ℕ} (c : ℝ) (ω₀ : SpaceVec n) (δ : ℝ) (ζ : Spacetime n) :
    ζ ∈ spacelikeSliceConeC c ω₀ δ ↔
      c * |ζ 0| < ‖spatialPart ζ‖ ∧ ∃ ω ∈ sphereBall ω₀ δ, ⟪ζ, lightDir c ω⟫_ℝ = 0 := by rfl

/-- For `c = 1`, `spacelikeSliceConeC 1` coincides with `spacelikeSliceCone`. -/
theorem spacelikeSliceConeC_one_eq {n : ℕ} (ω₀ : SpaceVec n) (δ : ℝ) :
    spacelikeSliceConeC 1 ω₀ δ = spacelikeSliceCone ω₀ δ := by
  ext ζ
  simp

/-- For `0 < c`, the spacelike reconstruction cone `spacelikeSliceConeC c ω₀ δ` is open in
`Spacetime n`. -/
theorem isOpen_spacelikeSliceCone_c {n : ℕ} {c : ℝ} (hc : 0 < c) (ω₀ : SpaceVec n) (δ : ℝ) :
    IsOpen (spacelikeSliceConeC c ω₀ δ) := by
  rw [isOpen_iff_mem_nhds]
  intro ζ₀ hζ₀
  obtain ⟨hstrict, ω₁, hω₁_mem, hζ₀_orth⟩ := hζ₀
  obtain ⟨hω₁_norm, hω₁_dist⟩ := (mem_sphereBall_iff ω₀ δ ω₁).mp hω₁_mem
  let z : Spacetime n → SpaceVec n := spatialPart
  have hz₀_pos : 0 < ‖z ζ₀‖ := lt_of_le_of_lt (mul_nonneg hc.le (abs_nonneg _)) hstrict
  let u : Spacetime n → SpaceVec n := fun ζ ↦ ‖z ζ‖⁻¹ • z ζ
  let v : Spacetime n → SpaceVec n := fun ζ ↦ ω₁ - ⟪ω₁, u ζ⟫_ℝ • u ζ
  let w : Spacetime n → SpaceVec n := fun ζ ↦ ‖v ζ‖⁻¹ • v ζ
  let α : Spacetime n → ℝ := fun ζ ↦ -c * ζ 0 / ‖z ζ‖
  let ωfun : Spacetime n → SpaceVec n := fun ζ ↦ α ζ • u ζ + Real.sqrt (1 - α ζ ^ 2) • w ζ
  have hu₀_norm : ‖u ζ₀‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz₀_pos.ne']
  have hinner₀ : ⟪ω₁, z ζ₀⟫_ℝ = -c * ζ₀ 0 := by
    dsimp only [z]
    rw [real_inner_comm, inner_lightDir_eq_spatial] at hζ₀_orth
    linarith
  have hα₀ : α ζ₀ = ⟪ω₁, u ζ₀⟫_ℝ := by
    dsimp only [α, u]
    rw [inner_smul_right, hinner₀, div_eq_mul_inv, mul_comm]
  have hv₀_sq : ‖v ζ₀‖ ^ 2 = 1 - α ζ₀ ^ 2 := by
    dsimp only [v]
    rw [norm_sub_sq_real, inner_smul_right, hω₁_norm, one_pow, norm_smul, Real.norm_eq_abs,
      hu₀_norm, mul_one, sq_abs, hα₀]
    ring
  have hα₀_sq_lt : α ζ₀ ^ 2 < 1 := by
    dsimp only [α]
    rw [div_pow, div_lt_one (pow_pos hz₀_pos 2), mul_pow, neg_sq, ← sq_abs (ζ₀ 0), ← mul_pow]
    exact sq_lt_sq' (by linarith [mul_nonneg hc.le (abs_nonneg (ζ₀ 0))]) hstrict
  have hv₀_pos : 0 < ‖v ζ₀‖ := by
    have hsq : 0 < ‖v ζ₀‖ ^ 2 := by rw [hv₀_sq]; linarith
    exact lt_of_le_of_ne (norm_nonneg _) (fun h ↦ by rw [← h] at hsq; norm_num at hsq)
  have hv₀_ne : v ζ₀ ≠ 0 := norm_ne_zero_iff.mp hv₀_pos.ne'
  have hω_at_0 : ωfun ζ₀ = ω₁ := by
    have hvw : ‖v ζ₀‖ • w ζ₀ = v ζ₀ := by
      dsimp only [w]
      rw [smul_smul, mul_inv_cancel₀ hv₀_pos.ne', one_smul]
    dsimp only [ωfun]
    rw [← hv₀_sq, Real.sqrt_sq (norm_nonneg _), hvw, hα₀]
    dsimp only [v]
    abel
  have hcont_z : Continuous z := by
    have hz : z = spatialPartCLM n := funext fun ζ ↦ (spatialPartCLM_apply ζ).symm
    rw [hz]
    exact (spatialPartCLM n).continuous
  have hcont_u : ContinuousAt u ζ₀ :=
    ((hcont_z.continuousAt.norm.inv₀ hz₀_pos.ne').smul hcont_z.continuousAt)
  have hcont_v : ContinuousAt v ζ₀ :=
    continuousAt_const.sub
      (((continuousAt_const.inner hcont_u : ContinuousAt (fun ζ ↦ ⟪ω₁, u ζ⟫_ℝ) ζ₀)).smul
        hcont_u)
  have hcont_w : ContinuousAt w ζ₀ :=
    ((hcont_v.norm.inv₀ hv₀_pos.ne').smul hcont_v)
  have hcont_α : ContinuousAt α ζ₀ :=
    (continuousAt_const.mul ((PiLp.continuous_apply 2 _ 0).continuousAt)).div
      hcont_z.continuousAt.norm hz₀_pos.ne'
  have hcont_ω : ContinuousAt ωfun ζ₀ :=
    (hcont_α.smul hcont_u).add
      (((continuousAt_const.sub (hcont_α.pow 2)).sqrt).smul hcont_w)
  have h1 : ∀ᶠ ζ in 𝓝 ζ₀, c * |ζ 0| < ‖z ζ‖ := by
    have hcont : Continuous fun ζ : Spacetime n ↦ ‖z ζ‖ - c * |ζ 0| :=
      hcont_z.norm.sub (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).abs))
    have hpos : 0 < ‖z ζ₀‖ - c * |ζ₀ 0| := sub_pos.mpr hstrict
    filter_upwards [(isOpen_Ioi.preimage hcont).mem_nhds hpos] with ζ hζ
    exact sub_pos.mp hζ
  have h2 : ∀ᶠ ζ in 𝓝 ζ₀, v ζ ≠ 0 := hcont_v.eventually_ne hv₀_ne
  have h3 : ∀ᶠ ζ in 𝓝 ζ₀, ‖ωfun ζ - ω₀‖ < δ := by
    have hlt : ‖ωfun ζ₀ - ω₀‖ < δ := by rwa [hω_at_0]
    exact (hcont_ω.sub continuousAt_const).norm.eventually_lt continuousAt_const hlt
  filter_upwards [h1, h2, h3] with ζ hζ_strict hvζ hζ_dist
  have hzζ_pos : 0 < ‖z ζ‖ := lt_of_le_of_lt (mul_nonneg hc.le (abs_nonneg _)) hζ_strict
  have hu_norm : ‖u ζ‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzζ_pos.ne']
  have hw_norm : ‖w ζ‖ = 1 := by
    dsimp only [w]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvζ)]
  have huv_orth : ⟪u ζ, v ζ⟫_ℝ = 0 := by
    dsimp only [v]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one,
      real_inner_comm (u ζ) ω₁, sub_self]
  have huw_orth : ⟪u ζ, w ζ⟫_ℝ = 0 := by
    dsimp only [w]
    rw [inner_smul_right, huv_orth, mul_zero]
  have hα_sq_le : α ζ ^ 2 ≤ 1 := by
    dsimp only [α]
    rw [div_pow, div_le_one (pow_pos hzζ_pos 2), mul_pow, neg_sq, ← sq_abs (ζ 0), ← mul_pow]
    exact sq_le_sq' (by linarith [mul_nonneg hc.le (abs_nonneg (ζ 0))]) hζ_strict.le
  have hω_norm : ‖ωfun ζ‖ = 1 := by
    have hsq : ‖ωfun ζ‖ ^ 2 = 1 := by
      dsimp only [ωfun]
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, huw_orth,
        norm_smul (α ζ) (u ζ), norm_smul (Real.sqrt (1 - α ζ ^ 2)) (w ζ),
        hu_norm, hw_norm, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        Real.sq_sqrt (sub_nonneg.mpr hα_sq_le)]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])
  have hwu_orth : ⟪w ζ, u ζ⟫_ℝ = 0 := by rw [real_inner_comm, huw_orth]
  have hωz : ⟪ωfun ζ, z ζ⟫_ℝ = -c * ζ 0 := by
    have hz_eq : z ζ = ‖z ζ‖ • u ζ := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ hzζ_pos.ne', one_smul]
    conv_lhs => rw [hz_eq]
    dsimp only [ωfun]
    rw [inner_smul_right, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, inner_smul_left,
      RCLike.conj_to_real, hwu_orth, mul_zero, add_zero]
    dsimp only [α]
    field_simp [hzζ_pos.ne']
  refine ⟨hζ_strict, ωfun ζ, (mem_sphereBall_iff ω₀ δ _).mpr ⟨hω_norm, hζ_dist⟩, ?_⟩
  rw [real_inner_comm, inner_lightDir_eq_spatial, hωz]
  ring

/-- The spacelike reconstruction cone `H_n = spacelikeSliceCone ω₀ δ` is open in `Spacetime n`. -/
theorem isOpen_spacelikeSliceCone {n : ℕ} (ω₀ : SpaceVec n) (δ : ℝ) :
    IsOpen (spacelikeSliceCone ω₀ δ) := by
  rw [← spacelikeSliceConeC_one_eq]
  exact isOpen_spacelikeSliceCone_c zero_lt_one ω₀ δ

/-- For `2 ≤ n`, `0 < δ`, and `‖ω₀‖ = 1`, `spacelikeSliceConeC c ω₀ δ` is nonempty. -/
theorem nonempty_spacelikeSliceCone_c {n : ℕ} (hn : 2 ≤ n) {c δ : ℝ} (hδ : 0 < δ)
    {ω₀ : SpaceVec n} (hω₀ : ‖ω₀‖ = 1) :
    (spacelikeSliceConeC c ω₀ δ).Nonempty := by
  have hω₀_ne : ω₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hω₀]; exact one_ne_zero)
  have hsp : Module.finrank ℝ (ℝ ∙ ω₀) = 1 := finrank_span_singleton hω₀_ne
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ω₀)
  rw [hsp, finrank_euclideanSpace_fin] at hsum
  have hpos : 0 < Module.finrank ℝ ↥(ℝ ∙ ω₀)ᗮ := by omega
  have hnt : Nontrivial ↥(ℝ ∙ ω₀)ᗮ := Module.finrank_pos_iff.mp hpos
  obtain ⟨y, hy_ne⟩ := exists_ne (0 : ↥(ℝ ∙ ω₀)ᗮ)
  have hy_val : y.1 ≠ 0 := fun h ↦ hy_ne (Subtype.ext h)
  let u : SpaceVec n := ‖y.1‖⁻¹ • y.1
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy_val)]
  have hu_orth : ⟪u, ω₀⟫_ℝ = 0 := by
    have hy_orth : ⟪y.1, ω₀⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
    rw [inner_smul_left, RCLike.conj_to_real, hy_orth, mul_zero]
  refine ⟨lightDir 0 u, ?_⟩
  rw [mem_spacelikeSliceConeC_iff]
  refine ⟨?_, ω₀, (mem_sphereBall_iff ω₀ δ ω₀).mpr ⟨hω₀, by simpa using hδ⟩, ?_⟩
  · simp [hu_norm]
  · rw [real_inner_comm, inner_lightDir_eq_spatial, lightDir_apply_zero, spatialPart_lightDir,
      mul_zero, zero_add, real_inner_comm, hu_orth]

/-- For `2 ≤ n`, `0 < δ`, and `‖ω₀‖ = 1`, `spacelikeSliceCone ω₀ δ` (`H_n`) is nonempty. -/
theorem nonempty_spacelikeSliceCone {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    {ω₀ : SpaceVec n} (hω₀ : ‖ω₀‖ = 1) :
    (spacelikeSliceCone ω₀ δ).Nonempty := by
  rw [← spacelikeSliceConeC_one_eq]
  exact nonempty_spacelikeSliceCone_c hn hδ hω₀

/-- Partial-sphere injectivity of the scalar light ray transform (`m = 0, k = 0`): if
`2 ≤ n`, `0 < c`, `0 < δ`, `‖ω₀‖ = 1`, `f` is continuous and compactly supported, and
`mlrt c 0 0 (scalarTensor0 f) tx ω = 0` for all `tx` and all `ω ∈ sphereBall ω₀ δ`, then
`f = 0`. -/
theorem scalar_mlrt_partial_sphere_inj {n : ℕ} (hn : 2 ≤ n) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    {ω₀ : SpaceVec n} (hω₀ : ‖ω₀‖ = 1) {f : Spacetime n → ℂ} (hf_cont : Continuous f)
    (hf_cpt : HasCompactSupport f)
    (hzero : ∀ (tx : Spacetime n), ∀ ω ∈ sphereBall ω₀ δ, mlrt c 0 0 (scalarTensor0 f) tx ω = 0)
    (tx : Spacetime n) :
    f tx = 0 := by
  have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hf_cpt
  refine eq_zero_of_continuous_of_unnormFourier_eqOn_open hf_cont hf_cpt
    (isOpen_spacelikeSliceCone_c hc ω₀ δ) (nonempty_spacelikeSliceCone_c hn hδ hω₀)
    (fun ζ hζ ↦ ?_) tx
  obtain ⟨_, ω, hω_mem, hζ_orth⟩ := (mem_spacelikeSliceConeC_iff c ω₀ δ ζ).mp hζ
  have hω_norm : ‖ω‖ = 1 := ((mem_sphereBall_iff ω₀ δ ω).mp hω_mem).1
  rw [fourier_slice_thm hc hf_int hω_norm hζ_orth]
  simp only [hyperplaneFourier_apply, hzero _ _ hω_mem, integral_zero, zero_mul, mul_zero]

/-- Vector-field slice functional `Φ₁(ω, ζ) = √2 * F_{(1,ω)^⊥}(L̃^{1,0} f^{(1)}(·, ω))(ζ)`. -/
def vecPhi1 {n : ℕ} (f : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ)
    (ω : SpaceVec n) (ζ : Spacetime n) : ℂ :=
  (Real.sqrt 2 : ℂ) * hyperplaneFourier 1 ω (fun tx ↦ mlrt 1 1 0 f tx ω) ζ

/-- Function-level unfolding of `vecPhi1`. -/
lemma vecPhi1_def {n : ℕ} (f : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ) :
    vecPhi1 f = fun ω ζ ↦
      (Real.sqrt 2 : ℂ) * hyperplaneFourier 1 ω (fun tx ↦ mlrt 1 1 0 f tx ω) ζ := by rfl

/-- Pointwise evaluation of `vecPhi1`. -/
@[simp]
theorem vecPhi1_apply {n : ℕ} (f : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ)
    (ω : SpaceVec n) (ζ : Spacetime n) :
    vecPhi1 f ω ζ =
      (Real.sqrt 2 : ℂ) * hyperplaneFourier 1 ω (fun tx ↦ mlrt 1 1 0 f tx ω) ζ := by rfl

/-- Vector-field slice functional `Φ₂(ω, ζ) = 2√2 * F_{(1,ω)^⊥}(L̃^{1,1} f^{(1)}(·, ω))(ζ)`. -/
def vecPhi2 {n : ℕ} (f : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ)
    (ω : SpaceVec n) (ζ : Spacetime n) : ℂ :=
  (2 * Real.sqrt 2 : ℂ) * hyperplaneFourier 1 ω (fun tx ↦ mlrt 1 1 1 f tx ω) ζ

/-- Function-level unfolding of `vecPhi2`. -/
lemma vecPhi2_def {n : ℕ} (f : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ) :
    vecPhi2 f = fun ω ζ ↦
      (2 * Real.sqrt 2 : ℂ) * hyperplaneFourier 1 ω (fun tx ↦ mlrt 1 1 1 f tx ω) ζ := by rfl

/-- Pointwise evaluation of `vecPhi2`. -/
@[simp]
theorem vecPhi2_apply {n : ℕ} (f : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ)
    (ω : SpaceVec n) (ζ : Spacetime n) :
    vecPhi2 f ω ζ =
      (2 * Real.sqrt 2 : ℂ) * hyperplaneFourier 1 ω (fun tx ↦ mlrt 1 1 1 f tx ω) ζ := by rfl

/-- Directional iterated derivative of `unnormFourier f` along `lightDir c ω` expressed as a
constant multiple of `hyperplaneFourier c ω (mlrt c m k f (·, ω)) ζ` when `ζ ⊥ (c, ω)`. -/
theorem iteratedFDeriv_unnormFourier_slice {n m : ℕ} {c : ℝ} (hc : 0 < c)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor n m f)
    {ω : SpaceVec n} (hω : ‖ω‖ = 1) {ζ : Spacetime n} (hζ : ⟪ζ, lightDir c ω⟫_ℝ = 0)
    (k : ℕ) :
    iteratedFDeriv ℝ k (fun η ↦ unnormFourier f η (fun _ ↦ lightDir c ω)) ζ
        (fun _ ↦ lightDir c ω) =
      (Real.sqrt (c ^ 2 + 1) : ℂ) * (-Complex.I * ((c ^ 2 + 1 : ℝ) : ℂ)) ^ k *
        hyperplaneFourier c ω (fun tx ↦ mlrt c m k f tx ω) ζ := by
  let v := lightDir c ω
  let L : (Spacetime n [×m]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Spacetime n) ℂ (fun _ ↦ v)
  let g : Spacetime n → ℂ := fun tx ↦ f tx (fun _ ↦ v)
  have hg_cont : Continuous g := L.continuous.comp hf.contDiff.continuous
  have hg_cpt : HasCompactSupport g := hf.hasCompactSupport.comp_left L.map_zero
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_cpt
  have hf_int : Integrable f volume := hf.contDiff.continuous.integrable_of_hasCompactSupport
    hf.hasCompactSupport
  have hfun : (fun η ↦ unnormFourier f η (fun _ ↦ v)) = unnormFourier g :=
    funext fun η ↦ unnormFourier_eval_const hf_int η v
  rw [hfun, iteratedFDeriv_unnormFourier hg_int hg_cpt k ζ (fun _ ↦ v)]
  let h : Spacetime n → ℂ := fun tx ↦ (-Complex.I * (⟪tx, v⟫_ℝ : ℂ)) ^ k * g tx
  have hh_cont : Continuous h := by fun_prop
  have hh_cpt : HasCompactSupport h := hg_cpt.mul_left
  have hh_int : Integrable h volume := hh_cont.integrable_of_hasCompactSupport hh_cpt
  have hint_eq : (∫ tx : Spacetime n, ((-Complex.I) ^ k * ∏ _ : Fin k, (⟪tx, v⟫_ℝ : ℂ)) •
        Complex.exp (-Complex.I * (⟪tx, ζ⟫_ℝ : ℂ)) • g tx) =
      ∫ tx : Spacetime n, Complex.exp (-Complex.I * (⟪tx, ζ⟫_ℝ : ℂ)) * h tx := by
    congr 1 with tx
    dsimp only [h]
    rw [smul_eq_mul, smul_eq_mul, Finset.prod_const, Finset.card_fin, mul_pow]
    ring
  rw [hint_eq, integral_exp_mul_eq_hyperplane hc hω hζ hh_int]
  have hv_sq : ‖v‖ ^ 2 = c ^ 2 + 1 := by
    rw [norm_sq_lightDir, hω, one_pow]
  have hhy_eq : hyperplaneFourier c ω (fun tx ↦ ∫ s : ℝ, h (tx + s • v)) ζ =
      (-Complex.I * ((c ^ 2 + 1 : ℝ) : ℂ)) ^ k *
        hyperplaneFourier c ω (fun tx ↦ mlrt c m k f tx ω) ζ := by
    rw [hyperplaneFourier_apply, hyperplaneFourier_apply, ← integral_const_mul]
    congr 1 with l
    have hl_orth : ⟪l.1, v⟫_ℝ = 0 := (mem_orthogonalHyperplane_iff v l.1).mp l.2
    have hs_eq : (fun s : ℝ ↦ h (l.1 + s • v)) = fun s : ℝ ↦
        (-Complex.I * ((c ^ 2 + 1 : ℝ) : ℂ)) ^ k * ((s : ℂ) ^ k * g (l.1 + s • v)) := by
      ext s
      dsimp only [h]
      have hinner : ⟪l.1 + s • v, v⟫_ℝ = s * (c ^ 2 + 1) := by
        rw [inner_add_left, hl_orth, zero_add, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, hv_sq]
      rw [hinner]
      have hpow : (-Complex.I * ((s * (c ^ 2 + 1) : ℝ) : ℂ)) ^ k =
          (-Complex.I * ((c ^ 2 + 1 : ℝ) : ℂ)) ^ k * (s : ℂ) ^ k := by
        push_cast
        rw [← mul_pow]
        congr 1
        ring
      rw [hpow]
      ring
    rw [hs_eq, integral_const_mul, mlrt_apply]
    ring
  rw [hhy_eq]
  ring

/-- General higher-rank Fourier slice moment identity expressing
`hyperplaneFourier c ω (L^{m,k} f (·, ω)) ζ` as a nonzero scalar multiple of the `k`-th
directional derivative of `η ↦ unnormFourier f η (v, …, v)` along `v = lightDir c ω` for
`ζ ⊥ (c, ω)`. -/
theorem fourier_slice_tensor_moment {n m : ℕ} {c : ℝ} (hc : 0 < c)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor n m f)
    {ω : SpaceVec n} (hω : ‖ω‖ = 1) {ζ : Spacetime n} (hζ : ⟪ζ, lightDir c ω⟫_ℝ = 0)
    (k : ℕ) :
    hyperplaneFourier c ω (fun tx ↦ mlrt c m k f tx ω) ζ =
      ((Real.sqrt (c ^ 2 + 1) : ℂ)⁻¹ * (Complex.I / ((c ^ 2 + 1 : ℝ) : ℂ)) ^ k) *
        iteratedFDeriv ℝ k (fun η ↦ unnormFourier f η (fun _ ↦ lightDir c ω)) ζ
          (fun _ ↦ lightDir c ω) := by
  rw [iteratedFDeriv_unnormFourier_slice hc hf hω hζ k]
  have hsqrt : (Real.sqrt (c ^ 2 + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hc2 : ((c ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hpow : (-Complex.I * ((c ^ 2 + 1 : ℝ) : ℂ)) ^ k *
      (Complex.I / ((c ^ 2 + 1 : ℝ) : ℂ)) ^ k = 1 := by
    rw [← mul_pow]
    have hbase : (-Complex.I * ((c ^ 2 + 1 : ℝ) : ℂ)) * (Complex.I / ((c ^ 2 + 1 : ℝ) : ℂ)) =
        1 := by
      have h1 : (-Complex.I * ((c ^ 2 + 1 : ℝ) : ℂ)) * (Complex.I / ((c ^ 2 + 1 : ℝ) : ℂ)) =
          -(Complex.I ^ 2) := by
        field_simp [hc2]
      rw [h1, Complex.I_sq, neg_neg]
    rw [hbase, one_pow]
  calc hyperplaneFourier c ω (fun tx ↦ mlrt c m k f tx ω) ζ
      = ((Real.sqrt (c ^ 2 + 1) : ℂ)⁻¹ * (Real.sqrt (c ^ 2 + 1) : ℂ)) *
          ((-Complex.I * ((c ^ 2 + 1 : ℝ) : ℂ)) ^ k * (Complex.I / ((c ^ 2 + 1 : ℝ) : ℂ)) ^ k) *
          hyperplaneFourier c ω (fun tx ↦ mlrt c m k f tx ω) ζ := by
        rw [inv_mul_cancel₀ hsqrt, hpow, one_mul, one_mul]
    _ = ((Real.sqrt (c ^ 2 + 1) : ℂ)⁻¹ * (Complex.I / ((c ^ 2 + 1 : ℝ) : ℂ)) ^ k) *
          ((Real.sqrt (c ^ 2 + 1) : ℂ) * (-Complex.I * ((c ^ 2 + 1 : ℝ) : ℂ)) ^ k *
            hyperplaneFourier c ω (fun tx ↦ mlrt c m k f tx ω) ζ) := by ring

/-- Vector Fourier slice identity (`eq_1`): `(1, ω) ⋅ f̂(ζ) = Φ₁(ω, ζ)` whenever `ζ ⊥ (1, ω)`. -/
theorem fourier_slice_vec_eq1 {n : ℕ} {f : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n 1 f) {ω : SpaceVec n} (hω : ‖ω‖ = 1)
    {ζ : Spacetime n} (hζ : ⟪ζ, lightDir 1 ω⟫_ℝ = 0) :
    unnormFourier f ζ (fun _ ↦ lightDir 1 ω) = vecPhi1 f ω ζ := by
  have h := iteratedFDeriv_unnormFourier_slice zero_lt_one hf hω hζ 0
  rw [iteratedFDeriv_zero_apply, pow_zero, mul_one] at h
  norm_num at h
  simpa [vecPhi1_apply] using h

/-- Repaired vector Fourier slice identity (`eq_2`): the directional derivative along `(1, ω)`
satisfies `((1, ω) ⋅ ∇_ζ) ((1, ω) ⋅ f̂(ζ)) = -i * Φ₂(ω, ζ)` whenever `ζ ⊥ (1, ω)`.
The paper's literal statement omitted the `-i` factor from differentiating `e^{-i ⟨tx, ζ⟩}`. -/
theorem fourier_slice_vec_eq2 {n : ℕ} {f : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n 1 f) {ω : SpaceVec n} (hω : ‖ω‖ = 1)
    {ζ : Spacetime n} (hζ : ⟪ζ, lightDir 1 ω⟫_ℝ = 0) :
    fderiv ℝ (fun η ↦ unnormFourier f η (fun _ ↦ lightDir 1 ω)) ζ (lightDir 1 ω) =
      -Complex.I * vecPhi2 f ω ζ := by
  have h := iteratedFDeriv_unnormFourier_slice zero_lt_one hf hω hζ 1
  rw [iteratedFDeriv_one_apply, pow_one] at h
  rw [h, vecPhi2_apply]
  have h2 : ((1 : ℝ) ^ 2 + 1) = 2 := by norm_num
  rw [h2]
  push_cast
  ring

/-- Counterexample showing the paper's literal `eq_2` (missing `-i`) fails for a concrete smooth
compactly supported $1$-tensor field on `Spacetime 2`, `ω = e₀`, `ζ = 0`. -/
theorem eq2_literal_false :
    ∃ (f₁ : Spacetime 2 → (Spacetime 2) [×1]→L[ℝ] ℂ) (ω : SpaceVec 2),
      IsSmoothCompactSymTensor 2 1 f₁ ∧ ‖ω‖ = 1 ∧ ⟪(0 : Spacetime 2), lightDir 1 ω⟫_ℝ = 0 ∧
      fderiv ℝ (fun η ↦ unnormFourier f₁ η (fun _ ↦ lightDir 1 ω)) 0 (lightDir 1 ω) ≠
        vecPhi2 f₁ ω 0 := by
  let ω : SpaceVec 2 := EuclideanSpace.single 0 (1 : ℝ)
  let v : Spacetime 2 := lightDir 1 ω
  let b : ContDiffBump (0 : Spacetime 2) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let T₀ : (Spacetime 2) [×1]→L[ℝ] ℂ :=
    ContinuousMultilinearMap.ofSubsingleton ℝ (Spacetime 2) ℂ (0 : Fin 1)
      (Complex.ofRealCLM ∘L innerSL ℝ v)
  let f₁ : Spacetime 2 → (Spacetime 2) [×1]→L[ℝ] ℂ :=
    fun tx ↦ (⟪tx, v⟫_ℝ * b tx) • T₀
  have hω : ‖ω‖ = 1 := by simp [ω]
  have hζ : ⟪(0 : Spacetime 2), v⟫_ℝ = 0 := inner_zero_left _
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f₁ := by
    have hinner_fn : (fun tx : Spacetime 2 ↦ ⟪tx, v⟫_ℝ) = ⇑(innerSL ℝ v) :=
      funext fun tx ↦ by rw [innerSL_apply_apply, real_inner_comm]
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun tx : Spacetime 2 ↦ ⟪tx, v⟫_ℝ) := by
      rw [hinner_fn]
      exact (innerSL ℝ v).contDiff
    exact (h1.mul b.contDiff).smul contDiff_const
  have hf_cpt : HasCompactSupport f₁ := by
    refine HasCompactSupport.of_support_subset_isCompact b.hasCompactSupport.isCompact ?_
    intro tx htx
    rw [Function.mem_support] at htx
    refine subset_tsupport _ (Function.mem_support.mpr fun hb0 ↦ htx ?_)
    simp [f₁, hb0]
  have hf_sym : ∀ tx, f₁ tx ∈ SymmetricTensorSpace (Spacetime 2) 1 := by
    intro tx
    rw [mem_symmetricTensorSpace_iff]
    intro σ w
    have hσ : σ = 1 := Subsingleton.elim σ 1
    simp [hσ]
  have hf₁ : IsSmoothCompactSymTensor 2 1 f₁ := ⟨hf_cd, hf_cpt, hf_sym⟩
  have heval : ∀ tx : Spacetime 2, f₁ tx (fun _ ↦ v) = ((2 * ⟪tx, v⟫_ℝ * b tx : ℝ) : ℂ) := by
    intro tx
    have hv_sq : ⟪v, v⟫_ℝ = 2 := by
      rw [real_inner_self_eq_norm_sq, norm_sq_lightDir, hω]; norm_num
    dsimp only [f₁, T₀]
    rw [smul_apply, ContinuousMultilinearMap.ofSubsingleton_apply_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply, hv_sq,
      Complex.real_smul]
    push_cast
    ring
  let g : Spacetime 2 → ℝ := fun tx ↦ 2 * ⟪tx, v⟫_ℝ ^ 2 * b tx
  have hb_cont : Continuous (b : Spacetime 2 → ℝ) := b.continuous
  have hinner_cont : Continuous (fun tx : Spacetime 2 ↦ ⟪tx, v⟫_ℝ) :=
    continuous_id.inner continuous_const
  have hg_cont : Continuous g :=
    (continuous_const.mul (hinner_cont.pow 2)).mul hb_cont
  have hg_cpt : HasCompactSupport g := b.hasCompactSupport.mul_left
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_cpt
  have hg_nonneg : 0 ≤ g := fun tx ↦
    mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) b.nonneg
  have hg_pos : 0 < ∫ tx : Spacetime 2, g tx := by
    rw [integral_pos_iff_support_of_nonneg hg_nonneg hg_int]
    have hopen : IsOpen (Function.support g) := isOpen_ne_fun hg_cont continuous_const
    let x₀ : Spacetime 2 := (1 / 2 : ℝ) • v
    have hv_norm : ‖v‖ = Real.sqrt 2 := by
      dsimp only [v]
      rw [norm_lightDir_of_mem_sphere 1 (by simpa using hω)]
      norm_num
    have hx₀_ball : x₀ ∈ Metric.closedBall (0 : Spacetime 2) b.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num),
        hv_norm]
      have h2 : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      change 1 / 2 * Real.sqrt 2 ≤ 1
      linarith
    have hx₀_supp : x₀ ∈ Function.support g := by
      rw [Function.mem_support]
      dsimp only [g]
      rw [b.one_of_mem_closedBall hx₀_ball]
      have hinner : ⟪x₀, v⟫_ℝ = 1 := by
        dsimp only [x₀]
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_sq_lightDir,
          hω]
        norm_num
      rw [hinner]
      norm_num
    exact hopen.measure_pos volume ⟨x₀, hx₀_supp⟩
  have hf_fderiv :
      fderiv ℝ (fun η ↦ unnormFourier f₁ η (fun _ ↦ v)) 0 v =
        -Complex.I * ((∫ tx : Spacetime 2, g tx : ℝ) : ℂ) := by
    have hf_int : Integrable f₁ volume := hf_cd.continuous.integrable_of_hasCompactSupport hf_cpt
    have hfun : (fun η ↦ unnormFourier f₁ η (fun _ ↦ v)) =
        unnormFourier (fun tx ↦ f₁ tx (fun _ ↦ v)) :=
      funext fun η ↦ unnormFourier_eval_const hf_int η v
    have hsc_cont : Continuous (fun tx : Spacetime 2 ↦ f₁ tx (fun _ ↦ v)) := by
      simp_rw [heval]
      exact Complex.continuous_ofReal.comp ((continuous_const.mul hinner_cont).mul hb_cont)
    let L : ((Spacetime 2) [×1]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ Spacetime 2) ℂ (fun _ ↦ v)
    have hsc_cpt : HasCompactSupport (fun tx : Spacetime 2 ↦ f₁ tx (fun _ ↦ v)) :=
      hf_cpt.comp_left L.map_zero
    rw [hfun, fderiv_unnormFourier (hsc_cont.integrable_of_hasCompactSupport hsc_cpt) hsc_cpt 0 v]
    have hint : (∫ tx : Spacetime 2, (-Complex.I * (⟪tx, v⟫_ℝ : ℂ)) •
          Complex.exp (-Complex.I * (⟪tx, (0 : Spacetime 2)⟫_ℝ : ℂ)) • f₁ tx (fun _ ↦ v)) =
        ∫ tx : Spacetime 2, -Complex.I * (g tx : ℂ) := by
      congr 1 with tx
      rw [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
        smul_eq_mul, heval]
      dsimp only [g]
      push_cast
      ring
    rw [hint, integral_const_mul]
    exact congrArg (-Complex.I * ·) integral_ofReal
  refine ⟨f₁, ω, hf₁, hω, hζ, ?_⟩
  intro heq
  have h2 := fourier_slice_vec_eq2 hf₁ hω hζ
  rw [hf_fderiv] at h2 heq
  have hphi : vecPhi2 f₁ ω 0 = ((∫ tx : Spacetime 2, g tx : ℝ) : ℂ) := by
    have hI : (-Complex.I) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    exact mul_left_cancel₀ hI h2.symm
  rw [hphi] at heq
  have him := congrArg Complex.im heq
  simp only [Complex.mul_im, Complex.neg_re, Complex.I_re, neg_zero, Complex.neg_im,
    Complex.I_im, Complex.ofReal_im, mul_zero, Complex.ofReal_re, zero_add] at him
  linarith

end OpenConeAndVectorSlice

end Papers.arxiv_2510_18450
