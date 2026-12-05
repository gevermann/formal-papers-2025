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

public import Papers.arxiv_2510_18450.FourierSlice
public import Papers.arxiv_2510_18450.TransformCalculus
public import Papers.arxiv_2510_18450.ReconstructionVec.Frame

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Vector-Field Reconstruction from Partial-Sphere MLRT Data

This module formalizes the vector-field reconstruction algorithm on `Spacetime n` (`n ≥ 3`) from
partial-sphere data `(mlrt 1 1 0 f)` and `(mlrt 1 1 1 f)` restricted to `sphereBall ω₀ δ`:

- Vector-covector bridge (`spacetimeToTensor1`, `tensor1ToVec`, `vecToTensor1`,
  `complexVecToTensor1`) and orthogonal projection `orthoProjTensor1` onto `(ℝ ∙ ζ)ᗮ`.
- Basis-change matrix `basisChangeMat`, slice reconstruction `vecPhi3` / `reconVecOrthoData`,
  repaired `vecPhi4`, repaired cone formulas `rec_roof_f3` and `rec_roof_fn`, constructive
  global recovery `reconstructVec` (`vec_mlrt_reconstruction`), and three counterexamples for the
  literal paper bugs (`rec_roof_fn_literal_sign_false`, `rec_roof_fn_literal_phi2_false`,
  `rec_roof_fn_literal_phi4_range_false`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18450

open MeasureTheory Set
open scoped InnerProductSpace Topology Matrix

section VectorCovectorBridge

private lemma spacetime_eq_sum_single {n : ℕ} (x : Spacetime n) :
    x = ∑ i : Fin (n + 1), x i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [Pi.single_apply]

/-- Embed a real spacetime vector `v : Spacetime n` as a `1`-tensor via inner product. -/
def spacetimeToTensor1 {n : ℕ} (v : Spacetime n) : (Spacetime n) [×1]→L[ℝ] ℂ :=
  ContinuousMultilinearMap.ofSubsingleton ℝ (Spacetime n) ℂ (0 : Fin 1)
    (Complex.ofRealCLM ∘L innerSL ℝ v)

/-- Function-level unfolding of `spacetimeToTensor1`. -/
lemma spacetimeToTensor1_def {n : ℕ} :
    (spacetimeToTensor1 (n := n)) = fun v ↦
      ContinuousMultilinearMap.ofSubsingleton ℝ (Spacetime n) ℂ (0 : Fin 1)
        (Complex.ofRealCLM ∘L innerSL ℝ v) := by rfl

@[simp]
theorem spacetimeToTensor1_apply {n : ℕ} (v : Spacetime n) (x : Fin 1 → Spacetime n) :
    spacetimeToTensor1 v x = (⟪v, x 0⟫_ℝ : ℂ) := by rfl

/-- Extract the `ℂ^(n+1)` coordinate vector `i ↦ T ![e_i]` of a `1`-tensor. -/
def tensor1ToVec {n : ℕ} (T : (Spacetime n) [×1]→L[ℝ] ℂ) : Fin (n + 1) → ℂ :=
  fun i ↦ T ![EuclideanSpace.single i (1 : ℝ)]

/-- Function-level unfolding of `tensor1ToVec`. -/
lemma tensor1ToVec_def {n : ℕ} (T : (Spacetime n) [×1]→L[ℝ] ℂ) :
    tensor1ToVec T = fun i ↦ T ![EuclideanSpace.single i (1 : ℝ)] := by rfl

@[simp]
theorem tensor1ToVec_apply {n : ℕ} (T : (Spacetime n) [×1]→L[ℝ] ℂ) (i : Fin (n + 1)) :
    tensor1ToVec T i = T ![EuclideanSpace.single i (1 : ℝ)] := by rfl

/-- Convert a complex coordinate vector `v : Fin (n + 1) → ℂ` into a `1`-tensor. -/
def vecToTensor1 {n : ℕ} (v : Fin (n + 1) → ℂ) : (Spacetime n) [×1]→L[ℝ] ℂ :=
  let L : Spacetime n →L[ℝ] ℂ :=
    { toFun := fun x ↦ ∑ i : Fin (n + 1), (x i : ℂ) * v i
      map_add' := fun x y ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by simp [Complex.real_smul, mul_assoc, ← Finset.mul_sum]
      cont := by fun_prop }
  ContinuousMultilinearMap.ofSubsingleton ℝ (Spacetime n) ℂ (0 : Fin 1) L

/-- Function-level unfolding of `vecToTensor1`. -/
lemma vecToTensor1_def {n : ℕ} (v : Fin (n + 1) → ℂ) (x : Fin 1 → Spacetime n) :
    vecToTensor1 v x = ∑ i : Fin (n + 1), (x 0 i : ℂ) * v i := by rfl

@[simp]
theorem vecToTensor1_apply {n : ℕ} (v : Fin (n + 1) → ℂ) (x : Fin 1 → Spacetime n) :
    vecToTensor1 v x = ∑ i : Fin (n + 1), (x 0 i : ℂ) * v i := by rfl

@[simp]
theorem tensor1ToVec_vecToTensor1 {n : ℕ} (v : Fin (n + 1) → ℂ) :
    tensor1ToVec (vecToTensor1 v) = v := by
  ext i; rw [tensor1ToVec_apply, vecToTensor1_apply,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji ↦ by simp [Ne.symm hji]]; simp

@[simp]
theorem vecToTensor1_tensor1ToVec {n : ℕ} (T : (Spacetime n) [×1]→L[ℝ] ℂ) :
    vecToTensor1 (tensor1ToVec T) = T := by
  ext x
  have hx : x = ![x 0] := by ext j; rw [Fin.eq_zero j]; rfl
  let e := ContinuousMultilinearMap.ofSubsingleton ℝ (Spacetime n) ℂ (0 : Fin 1)
  let L : Spacetime n →L[ℝ] ℂ := e.symm T
  have hL : ∀ y : Spacetime n, T ![y] = L y := fun y ↦ by
    rw [← e.apply_symm_apply T, ContinuousMultilinearMap.ofSubsingleton_apply_apply]; rfl
  rw [hx, hL, vecToTensor1_apply]; conv_rhs => rw [spacetime_eq_sum_single (x 0)]
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Complex.real_smul, ← hL, tensor1ToVec_apply]; rfl

theorem tensor1_apply_lightDir {n : ℕ} (T : (Spacetime n) [×1]→L[ℝ] ℂ) (c : ℝ) (ω : SpaceVec n) :
    T ![lightDir c ω] = ∑ i : Fin (n + 1), (lightDir c ω i : ℂ) * tensor1ToVec T i := by
  conv_lhs => rw [← vecToTensor1_tensor1ToVec T]
  exact vecToTensor1_apply (tensor1ToVec T) ![lightDir c ω]

/-- `ℂ`-linear equivalence between `Fin (n + 1) → ℂ` and `(Spacetime n) [×1]→L[ℝ] ℂ`. -/
def complexVecToTensor1 (n : ℕ) : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] ((Spacetime n) [×1]→L[ℝ] ℂ) where
  toFun := vecToTensor1
  map_add' u v := by ext x; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext x; simp only [vecToTensor1_apply, RingHom.id_apply, smul_apply, smul_eq_mul,
      Pi.smul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  invFun := tensor1ToVec
  left_inv := tensor1ToVec_vecToTensor1
  right_inv := vecToTensor1_tensor1ToVec

@[simp]
theorem complexVecToTensor1_apply (n : ℕ) (v : Fin (n + 1) → ℂ) :
    complexVecToTensor1 n v = vecToTensor1 v := by rfl

@[simp]
theorem complexVecToTensor1_symm_apply (n : ℕ) (T : (Spacetime n) [×1]→L[ℝ] ℂ) :
    (complexVecToTensor1 n).symm T = tensor1ToVec T := by rfl

/-- Complex bilinear dot product `∑ i, u i * v i` on `Fin (n + 1) → ℂ`. -/
def cdot {n : ℕ} (u v : Fin (n + 1) → ℂ) : ℂ := ∑ i : Fin (n + 1), u i * v i

/-- Function-level unfolding of `cdot`. -/
lemma cdot_def {n : ℕ} (u v : Fin (n + 1) → ℂ) :
    cdot u v = ∑ i : Fin (n + 1), u i * v i := by rfl

@[simp]
theorem cdot_apply {n : ℕ} (u v : Fin (n + 1) → ℂ) :
    cdot u v = ∑ i : Fin (n + 1), u i * v i := by rfl

/-- Canonical real-to-complex coordinate embedding of `Spacetime n` into `Fin (n + 1) → ℂ`. -/
def rvec {n : ℕ} (x : Spacetime n) : Fin (n + 1) → ℂ := fun i ↦ (x i : ℂ)

/-- Function-level unfolding of `rvec`. -/
lemma rvec_def {n : ℕ} : (rvec (n := n)) = fun x i ↦ (x i : ℂ) := by rfl

@[simp]
theorem rvec_apply {n : ℕ} (x : Spacetime n) (i : Fin (n + 1)) :
    rvec x i = (x i : ℂ) := by rfl

theorem cdot_rvec {n : ℕ} (x y : Spacetime n) :
    cdot (rvec x) (rvec y) = (⟪x, y⟫_ℝ : ℂ) := by
  rw [cdot_apply, PiLp.inner_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, conj_trivial, mul_comm]

theorem vecToTensor1_rvec {n : ℕ} (x : Spacetime n) :
    vecToTensor1 (rvec x) = spacetimeToTensor1 x := by
  ext v
  rw [vecToTensor1_apply, spacetimeToTensor1_apply, PiLp.inner_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, conj_trivial]

theorem vecToTensor1_rvec_apply {n : ℕ} (x y : Spacetime n) :
    vecToTensor1 (rvec x) ![y] = (⟪x, y⟫_ℝ : ℂ) := by
  rw [vecToTensor1_rvec, spacetimeToTensor1_apply]; rfl

/-- Radial coefficient `u ![ζ] / ‖ζ‖^2` along `ζ`. -/
def radialCoeff {n : ℕ} (u : (Spacetime n) [×1]→L[ℝ] ℂ) (ζ : Spacetime n) : ℂ :=
  u ![ζ] / (‖ζ‖ ^ 2 : ℂ)

/-- Function-level unfolding of `radialCoeff`. -/
lemma radialCoeff_def {n : ℕ} (u : (Spacetime n) [×1]→L[ℝ] ℂ) (ζ : Spacetime n) :
    radialCoeff u ζ = u ![ζ] / (‖ζ‖ ^ 2 : ℂ) := by rfl

@[simp]
theorem radialCoeff_apply {n : ℕ} (u : (Spacetime n) [×1]→L[ℝ] ℂ) (ζ : Spacetime n) :
    radialCoeff u ζ = u ![ζ] / (‖ζ‖ ^ 2 : ℂ) := by rfl

/-- Orthogonal projection of a `1`-tensor `u` onto the hyperplane `ζ^⊥`. -/
def orthoProjTensor1 {n : ℕ} (u : (Spacetime n) [×1]→L[ℝ] ℂ) (ζ : Spacetime n) :
    (Spacetime n) [×1]→L[ℝ] ℂ :=
  u - radialCoeff u ζ • vecToTensor1 (rvec ζ)

/-- Function-level unfolding of `orthoProjTensor1`. -/
lemma orthoProjTensor1_def {n : ℕ} (u : (Spacetime n) [×1]→L[ℝ] ℂ) (ζ : Spacetime n) :
    orthoProjTensor1 u ζ = u - radialCoeff u ζ • vecToTensor1 (rvec ζ) := by rfl

@[simp]
theorem orthoProjTensor1_apply {n : ℕ} (u : (Spacetime n) [×1]→L[ℝ] ℂ) (ζ : Spacetime n)
    (v : Fin 1 → Spacetime n) :
    orthoProjTensor1 u ζ v =
      u v - radialCoeff u ζ * vecToTensor1 (rvec ζ) v := by simp [orthoProjTensor1]

theorem orthoProjTensor1_apply_self {n : ℕ} (u : (Spacetime n) [×1]→L[ℝ] ℂ) {ζ : Spacetime n}
    (hζ : ζ ≠ 0) : orthoProjTensor1 u ζ ![ζ] = 0 := by
  rw [orthoProjTensor1_apply, radialCoeff_apply, vecToTensor1_rvec_apply,
    real_inner_self_eq_norm_sq]
  have hnorm : (‖ζ‖ ^ 2 : ℂ) ≠ 0 := by
    norm_cast; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hζ)
  push_cast; rw [div_mul_cancel₀ _ hnorm, sub_self]

theorem orthoProjTensor1_apply_of_orth {n : ℕ} (u : (Spacetime n) [×1]→L[ℝ] ℂ) (ζ : Spacetime n)
    {x : Spacetime n} (hx : ⟪x, ζ⟫_ℝ = 0) : orthoProjTensor1 u ζ ![x] = u ![x] := by
  rw [orthoProjTensor1_apply, vecToTensor1_rvec_apply, real_inner_comm, hx]; simp

/-- Pull back a `1`-tensor along a spacetime linear isometry equivalence `M`. -/
def pullback1 {n : ℕ} (M : Spacetime n ≃ₗᵢ[ℝ] Spacetime n)
    (T : (Spacetime n) [×1]→L[ℝ] ℂ) : (Spacetime n) [×1]→L[ℝ] ℂ :=
  T.compContinuousLinearMap (fun _ ↦ M.toContinuousLinearMap)

/-- Function-level unfolding of `pullback1`. -/
lemma pullback1_def {n : ℕ} (M : Spacetime n ≃ₗᵢ[ℝ] Spacetime n)
    (T : (Spacetime n) [×1]→L[ℝ] ℂ) :
    pullback1 M T = T.compContinuousLinearMap (fun _ ↦ M.toContinuousLinearMap) := by rfl

@[simp]
theorem pullback1_apply {n : ℕ} (M : Spacetime n ≃ₗᵢ[ℝ] Spacetime n)
    (T : (Spacetime n) [×1]→L[ℝ] ℂ) (v : Fin 1 → Spacetime n) :
    pullback1 M T v = T (fun j ↦ M (v j)) := by rfl

@[simp]
theorem pullback1_symm_self {n : ℕ} (M : Spacetime n ≃ₗᵢ[ℝ] Spacetime n)
    (T : (Spacetime n) [×1]→L[ℝ] ℂ) : pullback1 M (pullback1 M.symm T) = T := by ext v; simp

@[simp]
theorem pullback1_self_symm {n : ℕ} (M : Spacetime n ≃ₗᵢ[ℝ] Spacetime n)
    (T : (Spacetime n) [×1]→L[ℝ] ℂ) : pullback1 M.symm (pullback1 M T) = T := by ext v; simp

theorem pullback1_sub {n : ℕ} (M : Spacetime n ≃ₗᵢ[ℝ] Spacetime n)
    (T₁ T₂ : (Spacetime n) [×1]→L[ℝ] ℂ) :
    pullback1 M (T₁ - T₂) = pullback1 M T₁ - pullback1 M T₂ := by ext v; simp

theorem pullback1_smul {n : ℕ} (M : Spacetime n ≃ₗᵢ[ℝ] Spacetime n)
    (c : ℂ) (T : (Spacetime n) [×1]→L[ℝ] ℂ) :
    pullback1 M (c • T) = c • pullback1 M T := by ext v; simp

theorem orthoProjTensor1_pullback_isometry {n : ℕ} (M : Spacetime n ≃ₗᵢ[ℝ] Spacetime n)
    (u : (Spacetime n) [×1]→L[ℝ] ℂ) (ζ : Spacetime n) :
    pullback1 M (orthoProjTensor1 (pullback1 M.symm u) (M ζ)) = orthoProjTensor1 u ζ := by
  rw [orthoProjTensor1_def, pullback1_sub, pullback1_symm_self, pullback1_smul]
  have hrc : radialCoeff (pullback1 M.symm u) (M ζ) = radialCoeff u ζ := by
    have harg : (fun j : Fin 1 ↦ M.symm ((![M ζ] : Fin 1 → Spacetime n) j)) = ![ζ] :=
      funext fun j ↦ by rw [Fin.eq_zero j]; simp
    rw [radialCoeff_apply, radialCoeff_apply, pullback1_apply, harg, M.norm_map]
  have hvec : pullback1 M (vecToTensor1 (rvec (M ζ))) = vecToTensor1 (rvec ζ) := by
    ext v
    have hv : v = ![v 0] := funext fun j ↦ by rw [Fin.eq_zero j]; rfl
    have harg : (fun j : Fin 1 ↦ M ((![v 0] : Fin 1 → Spacetime n) j)) = ![M (v 0)] :=
      funext fun j ↦ by rw [Fin.eq_zero j]; rfl
    rw [hv, pullback1_apply, harg, vecToTensor1_rvec_apply, vecToTensor1_rvec_apply,
      M.inner_map_map]
  rw [hrc, hvec, orthoProjTensor1_def]

end VectorCovectorBridge

section ConeAndGlobalReconstruction

/-- Data-only `vecPhi1` functional evaluated on observed `(mlrt 1 1 0 f)` data `M0`. -/
def vecPhi1Data {n : ℕ} (M0 : Spacetime n → SpaceVec n → ℂ)
    (ω : SpaceVec n) (ζ : Spacetime n) : ℂ :=
  (Real.sqrt 2 : ℂ) * hyperplaneFourier 1 ω (fun tx ↦ M0 tx ω) ζ

/-- Function-level unfolding of `vecPhi1Data`. -/
lemma vecPhi1Data_def {n : ℕ} (M0 : Spacetime n → SpaceVec n → ℂ) :
    vecPhi1Data M0 = fun ω ζ ↦
      (Real.sqrt 2 : ℂ) * hyperplaneFourier 1 ω (fun tx ↦ M0 tx ω) ζ := by rfl

@[simp]
theorem vecPhi1Data_apply {n : ℕ} (M0 : Spacetime n → SpaceVec n → ℂ)
    (ω : SpaceVec n) (ζ : Spacetime n) :
    vecPhi1Data M0 ω ζ =
      (Real.sqrt 2 : ℂ) * hyperplaneFourier 1 ω (fun tx ↦ M0 tx ω) ζ := by rfl

@[simp]
theorem vecPhi1Data_mlrt {n : ℕ} (f : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ) :
    vecPhi1Data (mlrt 1 1 0 f) = vecPhi1 f := by
  ext ω ζ; rw [vecPhi1Data_apply, vecPhi1_apply]

theorem vecPhi1Data_eq_of_eqOn_sphereBall {n : ℕ} {ω₀ : SpaceVec n} {δ : ℝ}
    {M0 M0' : Spacetime n → SpaceVec n → ℂ} {ω : SpaceVec n} (hω : ω ∈ sphereBall ω₀ δ)
    (heq : ∀ tx, ∀ ω' ∈ sphereBall ω₀ δ, M0 tx ω' = M0' tx ω') (ζ : Spacetime n) :
    vecPhi1Data M0 ω ζ = vecPhi1Data M0' ω ζ := by
  simp only [vecPhi1Data_apply, hyperplaneFourier_apply]; congr 2 with l; rw [heq l.1 ω hω]

/-- Data-only `vecPhi2` functional evaluated on observed `(mlrt 1 1 1 f)` data `M1`. -/
def vecPhi2Data {n : ℕ} (M1 : Spacetime n → SpaceVec n → ℂ)
    (ω : SpaceVec n) (ζ : Spacetime n) : ℂ :=
  (2 * Real.sqrt 2 : ℂ) * hyperplaneFourier 1 ω (fun tx ↦ M1 tx ω) ζ

/-- Function-level unfolding of `vecPhi2Data`. -/
lemma vecPhi2Data_def {n : ℕ} (M1 : Spacetime n → SpaceVec n → ℂ) :
    vecPhi2Data M1 = fun ω ζ ↦
      (2 * Real.sqrt 2 : ℂ) * hyperplaneFourier 1 ω (fun tx ↦ M1 tx ω) ζ := by rfl

@[simp]
theorem vecPhi2Data_apply {n : ℕ} (M1 : Spacetime n → SpaceVec n → ℂ)
    (ω : SpaceVec n) (ζ : Spacetime n) :
    vecPhi2Data M1 ω ζ =
      (2 * Real.sqrt 2 : ℂ) * hyperplaneFourier 1 ω (fun tx ↦ M1 tx ω) ζ := by rfl

@[simp]
theorem vecPhi2Data_mlrt {n : ℕ} (f : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ) :
    vecPhi2Data (mlrt 1 1 1 f) = vecPhi2 f := by
  ext ω ζ; rw [vecPhi2Data_apply, vecPhi2_apply]

theorem vecPhi2Data_eq_of_eqOn_sphereBall {n : ℕ} {ω₀ : SpaceVec n} {δ : ℝ}
    {M1 M1' : Spacetime n → SpaceVec n → ℂ} {ω : SpaceVec n} (hω : ω ∈ sphereBall ω₀ δ)
    (heq : ∀ tx, ∀ ω' ∈ sphereBall ω₀ δ, M1 tx ω' = M1' tx ω') (ζ : Spacetime n) :
    vecPhi2Data M1 ω ζ = vecPhi2Data M1' ω ζ := by
  simp only [vecPhi2Data_apply, hyperplaneFourier_apply]; congr 2 with l; rw [heq l.1 ω hω]

private lemma ne_zero_of_abs_lt_spatialPart {n : ℕ} {ζ : Spacetime n}
    (hstrict : |ζ 0| < ‖spatialPart ζ‖) : ζ ≠ 0 := fun h0 ↦ by
  have hsp0 : spatialPart ζ = 0 := by ext i; rw [spatialPart_apply, h0]; rfl
  rw [hsp0, norm_zero] at hstrict; linarith [abs_nonneg (ζ 0)]

private lemma finrank_orth_singleton {n : ℕ} {ζM : Spacetime n} (hζM : ζM ≠ 0) :
    Module.finrank ℝ ↥(ℝ ∙ ζM)ᗮ = n := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ζM)
  rw [finrank_span_singleton hζM, finrank_euclideanSpace_fin] at hsum; omega

private noncomputable def frameHyperplaneBasis {n : ℕ} (hn0 : 0 < n) {ζM : Spacetime n}
    (hζM : ζM ≠ 0) {vVec : Fin n → Spacetime n} (hv_orth : ∀ i, ⟪ζM, vVec i⟫_ℝ = 0)
    (hv_li : LinearIndependent ℝ vVec) : Module.Basis (Fin n) ℝ ↥(ℝ ∙ ζM)ᗮ :=
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  let vFun : Fin n → ↥(ℝ ∙ ζM)ᗮ := fun i ↦
    ⟨vVec i, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hv_orth i)⟩
  have hvFun_li : LinearIndependent ℝ vFun :=
    Fintype.linearIndependent_iff.mpr fun c hc ↦ Fintype.linearIndependent_iff.mp hv_li c <| by
      simpa [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hc
  basisOfLinearIndependentOfCardEqFinrank hvFun_li (by simp [finrank_orth_singleton hζM])

private noncomputable def frameOrthonormalBasis {n : ℕ} {ζM : Spacetime n} (hζM : ζM ≠ 0) :
    OrthonormalBasis (Fin n) ℝ ↥(ℝ ∙ ζM)ᗮ :=
  (stdOrthonormalBasis ℝ ↥(ℝ ∙ ζM)ᗮ).reindex (finCongr (finrank_orth_singleton hζM))

/-- Basis-change matrix `A_{ij}` expanding the orthonormal basis `μ_i` of `(ℝ ∙ ζM)ᗮ` in the
frame basis `v_j`, so `μ_i = ∑ j, A_{ij} • v_j`. -/
def basisChangeMat {n : ℕ} (hn0 : 0 < n) (ζM : Spacetime n) (hζM : ζM ≠ 0)
    (vVec : Fin n → Spacetime n) (hv_orth : ∀ i, ⟪ζM, vVec i⟫_ℝ = 0)
    (hv_li : LinearIndependent ℝ vVec) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ (frameHyperplaneBasis hn0 hζM hv_orth hv_li).repr (frameOrthonormalBasis hζM i) j

private lemma orthoProjTensor1_eq_basisChange_sum {n : ℕ} (hn0 : 0 < n)
    (T : (Spacetime n) [×1]→L[ℝ] ℂ) {ζM : Spacetime n} (hζM : ζM ≠ 0)
    {vVec : Fin n → Spacetime n} (hv_orth : ∀ i, ⟪ζM, vVec i⟫_ℝ = 0)
    (hv_li : LinearIndependent ℝ vVec) :
    let A := basisChangeMat hn0 ζM hζM vVec hv_orth hv_li
    orthoProjTensor1 T ζM =
      ∑ j : Fin n, ∑ k : Fin n,
        (T ![vVec j] * ((Aᵀ * A) k j : ℂ)) • vecToTensor1 (rvec (vVec k)) := by
  intro A
  let V := ↥(ℝ ∙ ζM)ᗮ
  let vBasis := frameHyperplaneBasis hn0 hζM hv_orth hv_li
  let μBasis := frameOrthonormalBasis hζM
  have hμ_exp : ∀ i : Fin n, (μBasis i : Spacetime n) = ∑ j : Fin n, A i j • vVec j := fun i ↦ by
    simpa [A, basisChangeMat, vBasis, frameHyperplaneBasis,
      coe_basisOfLinearIndependentOfCardEqFinrank, Submodule.coe_sum, SetLike.val_smul] using
      congrArg Subtype.val (vBasis.sum_repr (μBasis i)).symm
  have hμ_orth : ∀ i : Fin n, ⟪(μBasis i : Spacetime n), ζM⟫_ℝ = 0 := fun i ↦
    real_inner_comm ζM _ ▸ Submodule.mem_orthogonal_singleton_iff_inner_right.mp (μBasis i).2
  ext x
  have hx0 : x = ![x 0] := by ext r; rw [Fin.eq_zero r]; rfl
  rw [hx0]; set y := x 0
  have hζ_sq : ‖ζM‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hζM)
  let c : ℝ := ⟪y, ζM⟫_ℝ / ‖ζM‖ ^ 2
  let y_perp : Spacetime n := y - c • ζM
  have hy_orth : ⟪y_perp, ζM⟫_ℝ = 0 := by
    dsimp only [y_perp, c]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hζ_sq, sub_self]
  let y_V : V := ⟨y_perp,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (real_inner_comm ζM y_perp ▸ hy_orth)⟩
  have hyV_exp :
      y_perp = ∑ i : Fin n, ⟪(μBasis i : Spacetime n), y⟫_ℝ • (μBasis i : Spacetime n) := by
    have h1 := μBasis.sum_repr_symm (μBasis.repr y_V); rw [μBasis.repr.symm_apply_apply] at h1
    have hval := congrArg Subtype.val h1; simp only [Submodule.coe_sum, SetLike.val_smul] at hval
    dsimp only [y_V] at hval; rw [← hval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [OrthonormalBasis.repr_apply_apply]; change ⟪(μBasis i : Spacetime n), y - c • ζM⟫_ℝ • _ = _
    rw [inner_sub_right, inner_smul_right, hμ_orth i, mul_zero, sub_zero]
  have hy_vec : y_perp =
      ∑ j : Fin n, ∑ k : Fin n, (((Aᵀ * A) k j) * ⟪vVec j, y⟫_ℝ) • vVec k := by
    rw [hyV_exp]
    have hstep1 : (∑ i : Fin n, ⟪(μBasis i : Spacetime n), y⟫_ℝ • (μBasis i : Spacetime n)) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (A i k * A i j * ⟪vVec j, y⟫_ℝ) • vVec k := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hμ_exp i, sum_inner, Finset.sum_smul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]; congr 1; ring
    rw [hstep1, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_smul, Matrix.mul_apply]; simp_rw [Matrix.transpose_apply, ← Finset.sum_mul]
  let e := ContinuousMultilinearMap.ofSubsingleton ℝ (Spacetime n) ℂ (0 : Fin 1)
  let L : Spacetime n →L[ℝ] ℂ := e.symm T
  have hL : ∀ w : Spacetime n, T ![w] = L w := fun w ↦ by
    rw [← e.apply_symm_apply T, ContinuousMultilinearMap.ofSubsingleton_apply_apply]; rfl
  have hlhs : orthoProjTensor1 T ζM ![y] = L y_perp := by
    rw [orthoProjTensor1_apply, radialCoeff_apply, vecToTensor1_rvec_apply]
    dsimp only [y_perp, c]
    rw [map_sub, map_smul, Complex.real_smul, ← hL y, ← hL ζM, real_inner_comm ζM y]
    push_cast; ring
  have hrhs : (∑ j : Fin n, ∑ k : Fin n,
      (T ![vVec j] * ((Aᵀ * A) k j : ℂ)) • vecToTensor1 (rvec (vVec k))) ![y] = L y_perp := by
    rw [hy_vec, map_sum]; simp_rw [map_sum, map_smul, Complex.real_smul, ← hL]; rw [Finset.sum_comm]
    simp only [sum_apply, smul_apply, smul_eq_mul, vecToTensor1_rvec_apply]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym : (Aᵀ * A) j k = (Aᵀ * A) k j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hsym]; push_cast; ring
  exact hlhs.trans hrhs.symm

/-- Data-only hyperplane tangential reconstruction `vecPhi3Data` evaluated from `M0`. -/
def vecPhi3Data {n : ℕ} (hn : 3 ≤ n) (ω₀ : SpaceVec n) (δ : ℝ)
    (M0 : Spacetime n → SpaceVec n → ℂ) (ζ : Spacetime n)
    (hstrict : |ζ 0| < ‖spatialPart ζ‖) (ω : SpaceVec n) (hω_mem : ω ∈ sphereBall ω₀ δ)
    (horth : ⟪ζ, lightDir 1 ω⟫_ℝ = 0) : (Spacetime n) [×1]→L[ℝ] ℂ :=
  let hω_norm := ((mem_sphereBall_iff ω₀ δ ω).mp hω_mem).1
  let hω_dist := ((mem_sphereBall_iff ω₀ δ ω).mp hω_mem).2
  let R := vecRecRotation hn ζ ω hstrict hω_norm horth
  let M := spacetimeBlockIso R
  let b₁ := -(ζ 0) / ‖spatialPart ζ‖
  let b₀ := Real.sqrt (1 - b₁ ^ 2)
  let δ' := δ - ‖ω - ω₀‖
  let w := vecRecFrame hn b₀ b₁ δ'
  let vVec : Fin n → Spacetime n := fun i ↦ lightDir 1 (w i)
  have hb₀ : 0 < b₀ := (vecRec_coeffs_pos_and_sq_sum hstrict).1
  have hζ_ne : ζ ≠ 0 := ne_zero_of_abs_lt_spatialPart hstrict
  have hζM_ne : M ζ ≠ 0 := fun h0 ↦ hζ_ne (M.injective (h0.trans (map_zero M).symm))
  have hv_orth : ∀ i, ⟪M ζ, vVec i⟫_ℝ = 0 :=
    fun i ↦ vecRecFrame_orth hn hstrict hω_norm horth δ' i
  have hv_li : LinearIndependent ℝ vVec :=
    linearIndependent_vecRecFrame hn hb₀.ne' (sub_pos.mpr hω_dist)
  let A := basisChangeMat (by omega) (M ζ) hζM_ne vVec hv_orth hv_li
  ∑ j : Fin n, ∑ k : Fin n,
    (vecPhi1Data M0 (R.symm (w j)) ζ * ((Aᵀ * A) k j : ℂ)) • vecToTensor1 (rvec (vVec k))

/-- Reconstructed tangential component `Φ₃` on `V = (M ζ)^⊥`. -/
def vecPhi3 {n : ℕ} (hn : 3 ≤ n) (ω₀ : SpaceVec n) (δ : ℝ)
    (f : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ) (ζ : Spacetime n)
    (hstrict : |ζ 0| < ‖spatialPart ζ‖) (ω : SpaceVec n) (hω_mem : ω ∈ sphereBall ω₀ δ)
    (horth : ⟪ζ, lightDir 1 ω⟫_ℝ = 0) : (Spacetime n) [×1]→L[ℝ] ℂ :=
  vecPhi3Data hn ω₀ δ (mlrt 1 1 0 f) ζ hstrict ω hω_mem horth

theorem pullback_M_inv_vecPhi3_eq_orthoProj {n : ℕ} (hn : 3 ≤ n) (ω₀ : SpaceVec n) (δ : ℝ)
    {f : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor n 1 f)
    {ζ : Spacetime n} (hstrict : |ζ 0| < ‖spatialPart ζ‖) {ω : SpaceVec n}
    (hω_mem : ω ∈ sphereBall ω₀ δ) (horth : ⟪ζ, lightDir 1 ω⟫_ℝ = 0) :
    let hω_norm := ((mem_sphereBall_iff ω₀ δ ω).mp hω_mem).1
    let M := spacetimeBlockIso (vecRecRotation hn ζ ω hstrict hω_norm horth)
    pullback1 M (vecPhi3 hn ω₀ δ f ζ hstrict ω hω_mem horth) =
      orthoProjTensor1 (unnormFourier f ζ) ζ := by
  intro hω_norm M
  let hω_dist := ((mem_sphereBall_iff ω₀ δ ω).mp hω_mem).2
  let R := vecRecRotation hn ζ ω hstrict hω_norm horth
  let b₁ := -(ζ 0) / ‖spatialPart ζ‖
  let b₀ := Real.sqrt (1 - b₁ ^ 2)
  let δ' := δ - ‖ω - ω₀‖
  let w := vecRecFrame hn b₀ b₁ δ'
  let vVec : Fin n → Spacetime n := fun i ↦ lightDir 1 (w i)
  have hb₀ : 0 < b₀ := (vecRec_coeffs_pos_and_sq_sum hstrict).1
  have hζ_ne : ζ ≠ 0 := ne_zero_of_abs_lt_spatialPart hstrict
  have hζM_ne : M ζ ≠ 0 := fun h0 ↦ hζ_ne (M.injective (h0.trans (map_zero M).symm))
  have hv_orth : ∀ i, ⟪M ζ, vVec i⟫_ℝ = 0 :=
    fun i ↦ vecRecFrame_orth hn hstrict hω_norm horth δ' i
  have hv_li : LinearIndependent ℝ vVec :=
    linearIndependent_vecRecFrame hn hb₀.ne' (sub_pos.mpr hω_dist)
  let T := pullback1 M.symm (unnormFourier f ζ)
  have hT_eq : ∀ j : Fin n, T ![vVec j] = vecPhi1 f (R.symm (w j)) ζ := fun j ↦ by
    have harg : (fun k : Fin 1 ↦ M.symm ((![vVec j] : Fin 1 → Spacetime n) k)) =
        fun _ ↦ lightDir 1 (R.symm (w j)) := funext fun k ↦ by
      rw [Fin.eq_zero k, Matrix.cons_val_zero]; dsimp only [M, vVec]
      rw [spacetimeBlockIso_symm, spacetimeBlockIso_lightDir]
    have hw_mem := vecRecFrame_mem_sphereBall hn hstrict hω_mem horth j
    have hw_orth : ⟪ζ, lightDir 1 (R.symm (w j))⟫_ℝ = 0 := by
      calc ⟪ζ, lightDir 1 (R.symm (w j))⟫_ℝ
          = ⟪M ζ, M (lightDir 1 (R.symm (w j)))⟫_ℝ := (M.inner_map_map _ _).symm
        _ = ⟪M ζ, vVec j⟫_ℝ := by
          congr 1; dsimp only [M, vVec]; rw [spacetimeBlockIso_lightDir, R.apply_symm_apply]
        _ = 0 := hv_orth j
    dsimp only [T]; rw [pullback1_apply, harg]
    exact fourier_slice_vec_eq1 hf ((mem_sphereBall_iff ω₀ δ _).mp hw_mem).1 hw_orth
  have hproj := orthoProjTensor1_eq_basisChange_sum (by omega : 0 < n) T hζM_ne hv_orth hv_li
  have hphi3 : vecPhi3 hn ω₀ δ f ζ hstrict ω hω_mem horth = orthoProjTensor1 T (M ζ) := by
    dsimp only [vecPhi3, vecPhi3Data]; rw [hproj]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [vecPhi1Data_mlrt, hT_eq j]
  rw [hphi3]; exact orthoProjTensor1_pullback_isometry M (unnormFourier f ζ) ζ

/-- Data-only reconstructed orthogonal projection `P_data(ζ)` on `spacelikeSliceCone ω₀ δ`, using
only `(mlrt 1 1 0 f)` values on `sphereBall ω₀ δ`. -/
def reconVecOrthoData (n : ℕ) (ω₀ : SpaceVec n) (δ : ℝ)
    (M0 : Spacetime n → SpaceVec n → ℂ) (ζ : Spacetime n) : (Spacetime n) [×1]→L[ℝ] ℂ := by
  classical
  exact if h : 3 ≤ n ∧ ζ ∈ spacelikeSliceCone ω₀ δ then
    let hcone := (mem_spacelikeSliceCone_iff ω₀ δ ζ).mp h.2
    let ω := hcone.2.choose
    let hω_mem := hcone.2.choose_spec.1
    let horth := hcone.2.choose_spec.2
    let hω_norm := ((mem_sphereBall_iff ω₀ δ ω).mp hω_mem).1
    let M := spacetimeBlockIso (vecRecRotation h.1 ζ ω hcone.1 hω_norm horth)
    pullback1 M (vecPhi3Data h.1 ω₀ δ M0 ζ hcone.1 ω hω_mem horth)
  else 0

theorem reconVecOrthoData_eq_orthoProj {n : ℕ} (hn : 3 ≤ n) (ω₀ : SpaceVec n) (δ : ℝ)
    {f : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor n 1 f)
    {ζ : Spacetime n} (hζ : ζ ∈ spacelikeSliceCone ω₀ δ) :
    reconVecOrthoData n ω₀ δ (mlrt 1 1 0 f) ζ = orthoProjTensor1 (unnormFourier f ζ) ζ := by
  classical
  have h : 3 ≤ n ∧ ζ ∈ spacelikeSliceCone ω₀ δ := ⟨hn, hζ⟩
  rw [reconVecOrthoData, dite_eq_left h]
  exact pullback_M_inv_vecPhi3_eq_orthoProj hn ω₀ δ hf _ _ _

theorem reconVecOrthoData_eq_of_eqOn_sphereBall {n : ℕ} (ω₀ : SpaceVec n) (δ : ℝ)
    {M0 M0' : Spacetime n → SpaceVec n → ℂ}
    (heq : ∀ tx, ∀ ω' ∈ sphereBall ω₀ δ, M0 tx ω' = M0' tx ω') :
    reconVecOrthoData n ω₀ δ M0 = reconVecOrthoData n ω₀ δ M0' := by
  classical
  funext ζ
  by_cases h : 3 ≤ n ∧ ζ ∈ spacelikeSliceCone ω₀ δ
  · rw [reconVecOrthoData, dite_eq_left h, reconVecOrthoData, dite_eq_left h]; dsimp only; congr 1
    dsimp only [vecPhi3Data]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    let hcone := (mem_spacelikeSliceCone_iff ω₀ δ ζ).mp h.2
    have hmem := vecRecFrame_mem_sphereBall h.1 hcone.1 hcone.2.choose_spec.1
      hcone.2.choose_spec.2 j
    rw [vecPhi1Data_eq_of_eqOn_sphereBall hmem heq ζ]
  · rw [reconVecOrthoData, dite_eq_right h, reconVecOrthoData, dite_eq_right h]

/-- Repaired directional-derivative functional `vecPhi4`: `((1, ω) ⋅ ∇_ζ)((1, ω) ⋅ P(ζ))`
summing over all `n + 1` spacetime coordinates `Fin (n + 1)`. -/
def vecPhi4 {n : ℕ} (P : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ)
    (ω : SpaceVec n) (ζ : Spacetime n) : ℂ :=
  ∑ p : Fin (n + 1), ∑ i : Fin (n + 1),
    (lightDir 1 ω p : ℂ) * (lightDir 1 ω i : ℂ) *
      fderiv ℝ (fun η ↦ P η ![EuclideanSpace.single i (1 : ℝ)]) ζ
        (EuclideanSpace.single p (1 : ℝ))

/-- Function-level unfolding of `vecPhi4`. -/
lemma vecPhi4_def {n : ℕ} (P : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ) :
    vecPhi4 P = fun ω ζ ↦ ∑ p : Fin (n + 1), ∑ i : Fin (n + 1),
      (lightDir 1 ω p : ℂ) * (lightDir 1 ω i : ℂ) *
        fderiv ℝ (fun η ↦ P η ![EuclideanSpace.single i (1 : ℝ)]) ζ
          (EuclideanSpace.single p (1 : ℝ)) := by rfl

@[simp]
theorem vecPhi4_apply {n : ℕ} (P : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ)
    (ω : SpaceVec n) (ζ : Spacetime n) :
    vecPhi4 P ω ζ = ∑ p : Fin (n + 1), ∑ i : Fin (n + 1),
      (lightDir 1 ω p : ℂ) * (lightDir 1 ω i : ℂ) *
        fderiv ℝ (fun η ↦ P η ![EuclideanSpace.single i (1 : ℝ)]) ζ
          (EuclideanSpace.single p (1 : ℝ)) := by rfl

/-- Restricted spatial-index directional-derivative functional `vecPhi4Spatial` (summing only
spatial indices `Fin.succ`, omitting coordinate `0`), for the literal-range counterexample. -/
def vecPhi4Spatial {n : ℕ} (P : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ)
    (ω : SpaceVec n) (ζ : Spacetime n) : ℂ :=
  ∑ p : Fin n, ∑ i : Fin n,
    (lightDir 1 ω (Fin.succ p) : ℂ) * (lightDir 1 ω (Fin.succ i) : ℂ) *
      fderiv ℝ (fun η ↦ P η ![EuclideanSpace.single (Fin.succ i) (1 : ℝ)]) ζ
        (EuclideanSpace.single (Fin.succ p) (1 : ℝ))

/-- Function-level unfolding of `vecPhi4Spatial`. -/
lemma vecPhi4Spatial_def {n : ℕ} (P : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ) :
    vecPhi4Spatial P = fun ω ζ ↦ ∑ p : Fin n, ∑ i : Fin n,
      (lightDir 1 ω (Fin.succ p) : ℂ) * (lightDir 1 ω (Fin.succ i) : ℂ) *
        fderiv ℝ (fun η ↦ P η ![EuclideanSpace.single (Fin.succ i) (1 : ℝ)]) ζ
          (EuclideanSpace.single (Fin.succ p) (1 : ℝ)) := by rfl

@[simp]
theorem vecPhi4Spatial_apply {n : ℕ} (P : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ)
    (ω : SpaceVec n) (ζ : Spacetime n) :
    vecPhi4Spatial P ω ζ = ∑ p : Fin n, ∑ i : Fin n,
      (lightDir 1 ω (Fin.succ p) : ℂ) * (lightDir 1 ω (Fin.succ i) : ℂ) *
        fderiv ℝ (fun η ↦ P η ![EuclideanSpace.single (Fin.succ i) (1 : ℝ)]) ζ
          (EuclideanSpace.single (Fin.succ p) (1 : ℝ)) := by rfl

private lemma differentiableAt_unnormFourier_tensor {n : ℕ}
    {f : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor n 1 f)
    (ζ : Spacetime n) : DifferentiableAt ℝ (unnormFourier f) ζ :=
  (analyticOnNhd_unnormFourier
    (hf.contDiff.continuous.integrable_of_hasCompactSupport hf.hasCompactSupport)
    hf.hasCompactSupport ζ (Set.mem_univ _)).differentiableAt

private lemma differentiableAt_norm_sq_complex {n : ℕ} (ζ : Spacetime n) :
    DifferentiableAt ℝ (fun η : Spacetime n ↦ (‖η‖ ^ 2 : ℂ)) ζ := by
  rw [show (fun η : Spacetime n ↦ (‖η‖ ^ 2 : ℂ)) = fun η ↦ ∑ i : Fin (n + 1), (η i : ℂ) ^ 2 by
    ext η; rw [← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq, Complex.ofReal_sum]
    simp only [Complex.ofReal_pow]]
  exact DifferentiableAt.fun_sum fun i _ ↦
    ((Complex.ofRealCLM ∘L EuclideanSpace.proj i).differentiableAt).pow 2

private lemma differentiableAt_radialCoeff_unnormFourier {n : ℕ}
    {f : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor n 1 f)
    {ζ : Spacetime n} (hζ : ζ ≠ 0) :
    DifferentiableAt ℝ (fun η ↦ radialCoeff (unnormFourier f η) η) ζ := by
  have hnum_eq : (fun η : Spacetime n ↦ unnormFourier f η ![η]) =
      fun η ↦ ∑ i : Fin (n + 1), (η i : ℂ) *
        unnormFourier f η ![EuclideanSpace.single i (1 : ℝ)] := by
    ext η; conv_lhs => rw [← vecToTensor1_tensor1ToVec (unnormFourier f η), vecToTensor1_apply]
    simp only [Matrix.cons_val_zero, tensor1ToVec_apply]
  have hnum_diff : DifferentiableAt ℝ (fun η : Spacetime n ↦ unnormFourier f η ![η]) ζ := by
    rw [hnum_eq]; refine DifferentiableAt.fun_sum fun i _ ↦ ?_
    exact ((Complex.ofRealCLM ∘L EuclideanSpace.proj i).differentiableAt).mul
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ Spacetime n) ℂ
        ![EuclideanSpace.single i (1 : ℝ)]).differentiableAt.comp ζ
        (differentiableAt_unnormFourier_tensor hf ζ))
  have hden_ne : (‖ζ‖ ^ 2 : ℂ) ≠ 0 := by
    norm_cast; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hζ)
  rw [show (fun η ↦ radialCoeff (unnormFourier f η) η) =
      fun η ↦ unnormFourier f η ![η] * ((‖η‖ ^ 2 : ℂ))⁻¹ from
    funext fun η ↦ by rw [radialCoeff_apply, div_eq_mul_inv]]
  exact hnum_diff.fun_mul ((differentiableAt_norm_sq_complex ζ).inv hden_ne)

private lemma differentiableAt_orthoProj_eval {n : ℕ}
    {f : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor n 1 f)
    {ζ : Spacetime n} (hζ : ζ ≠ 0) (w : Spacetime n) :
    DifferentiableAt ℝ (fun η ↦ orthoProjTensor1 (unnormFourier f η) η ![w]) ζ := by
  have h1 : DifferentiableAt ℝ (fun η ↦ unnormFourier f η ![w]) ζ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ Spacetime n) ℂ ![w]).differentiableAt.comp
      ζ (differentiableAt_unnormFourier_tensor hf ζ)
  have h3 : DifferentiableAt ℝ (fun η : Spacetime n ↦ (⟪η, w⟫_ℝ : ℂ)) ζ := by
    rw [show (fun η : Spacetime n ↦ (⟪η, w⟫_ℝ : ℂ)) =
        fun η ↦ (Complex.ofRealCLM ∘L innerSL ℝ w) η from
      funext fun η ↦ by simp [real_inner_comm]]
    exact (Complex.ofRealCLM ∘L innerSL ℝ w).differentiableAt
  rw [show (fun η ↦ orthoProjTensor1 (unnormFourier f η) η ![w]) =
      fun η ↦ unnormFourier f η ![w] - radialCoeff (unnormFourier f η) η * (⟪η, w⟫_ℝ : ℂ) from
    funext fun η ↦ by rw [orthoProjTensor1_apply, vecToTensor1_rvec_apply]]
  exact h1.sub ((differentiableAt_radialCoeff_unnormFourier hf hζ).mul h3)

private lemma vecPhi4_orthoProj_eq_fderiv {n : ℕ}
    {f : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor n 1 f)
    (ω : SpaceVec n) {ζ : Spacetime n} (hζ : ζ ≠ 0) :
    vecPhi4 (fun η ↦ orthoProjTensor1 (unnormFourier f η) η) ω ζ =
      fderiv ℝ (fun η ↦ orthoProjTensor1 (unnormFourier f η) η ![lightDir 1 ω]) ζ
        (lightDir 1 ω) := by
  let v := lightDir 1 ω
  let O : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ := fun η ↦ orthoProjTensor1 (unnormFourier f η) η
  have hsum_fn : (fun η ↦ O η ![v]) = fun η ↦ ∑ i : Fin (n + 1),
      (v i : ℂ) * O η ![EuclideanSpace.single i (1 : ℝ)] := funext fun η ↦
    tensor1_apply_lightDir (O η) 1 ω
  have hf_sum : HasFDerivAt
      (fun η ↦ ∑ i : Fin (n + 1), (v i : ℂ) * O η ![EuclideanSpace.single i (1 : ℝ)])
      (∑ i : Fin (n + 1), (v i : ℂ) •
        fderiv ℝ (fun η ↦ O η ![EuclideanSpace.single i (1 : ℝ)]) ζ) ζ :=
    HasFDerivAt.fun_sum fun i _ ↦
      ((differentiableAt_orthoProj_eval hf hζ
        (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt).const_mul (v i : ℂ)
  rw [hsum_fn, hf_sum.fderiv, sum_apply]
  have hterm : ∀ i : Fin (n + 1),
      ((v i : ℂ) • fderiv ℝ (fun η ↦ O η ![EuclideanSpace.single i (1 : ℝ)]) ζ) (lightDir 1 ω) =
        ∑ p : Fin (n + 1), (v p : ℂ) * (v i : ℂ) *
          fderiv ℝ (fun η ↦ O η ![EuclideanSpace.single i (1 : ℝ)]) ζ
            (EuclideanSpace.single p (1 : ℝ)) := fun i ↦ by
    rw [smul_apply, smul_eq_mul, show lightDir 1 ω = v from rfl]
    conv_lhs => arg 2; arg 2; rw [spacetime_eq_sum_single v]
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, Complex.real_smul]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_comm]; rfl

/-- Repaired vector-field reconstruction identity on the spacelike reconstruction cone
`spacelikeSliceCone ω₀ δ` for spatial dimension `3 ≤ n`. -/
theorem rec_roof_fn {n : ℕ} (hn : 3 ≤ n) (ω₀ : SpaceVec n) (δ : ℝ)
    {f : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor n 1 f)
    {ζ : Spacetime n} (hζ : ζ ∈ spacelikeSliceCone ω₀ δ) {ω : SpaceVec n}
    (hω_mem : ω ∈ sphereBall ω₀ δ) (horth : ⟪ζ, lightDir 1 ω⟫_ℝ = 0) :
    let P := reconVecOrthoData n ω₀ δ (mlrt 1 1 0 f)
    unnormFourier f ζ =
      ((1 / 2 : ℂ) * (-Complex.I * vecPhi2 f ω ζ - vecPhi4 P ω ζ)) •
        vecToTensor1 (rvec ζ) + P ζ := by
  intro P
  have hω_norm : ‖ω‖ = 1 := ((mem_sphereBall_iff ω₀ δ ω).mp hω_mem).1
  have hζ_ne : ζ ≠ 0 := ne_zero_of_abs_lt_spatialPart ((mem_spacelikeSliceCone_iff ω₀ δ ζ).mp hζ).1
  let O : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ := fun η ↦ orthoProjTensor1 (unnormFourier f η) η
  have hev : P =ᶠ[𝓝 ζ] O := by
    filter_upwards [(isOpen_spacelikeSliceCone ω₀ δ).mem_nhds hζ] with η hη
    exact reconVecOrthoData_eq_orthoProj hn ω₀ δ hf hη
  have hPζ : P ζ = O ζ := hev.eq_of_nhds
  have hphi4_eq : vecPhi4 P ω ζ = vecPhi4 O ω ζ := by
    dsimp only [vecPhi4]; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Filter.EventuallyEq.fderiv_eq
      (hev.mono fun _ hη ↦ congrArg (fun T ↦ T ![EuclideanSpace.single i (1 : ℝ)]) hη)]
  rw [hphi4_eq, vecPhi4_orthoProj_eq_fderiv hf ω hζ_ne]
  let v := lightDir 1 ω
  have hdecomp : (fun η ↦ O η ![v]) = fun η ↦
      unnormFourier f η ![v] - radialCoeff (unnormFourier f η) η * (⟪η, v⟫_ℝ : ℂ) := by
    ext η; dsimp only [O]; rw [orthoProjTensor1_apply, vecToTensor1_rvec_apply]
  let L : ((Spacetime n) [×1]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ Spacetime n) ℂ ![v]
  have hdiff_u : DifferentiableAt ℝ (fun η ↦ unnormFourier f η ![v]) ζ :=
    L.differentiableAt.comp ζ (differentiableAt_unnormFourier_tensor hf ζ)
  have hdiff_rc := differentiableAt_radialCoeff_unnormFourier hf hζ_ne
  let γL : Spacetime n →L[ℝ] ℂ := Complex.ofRealCLM ∘L innerSL ℝ v
  have hγ_eq : (fun η : Spacetime n ↦ (⟪η, v⟫_ℝ : ℂ)) = γL := by
    ext η; simp [γL, real_inner_comm]
  have hdiff_γ : DifferentiableAt ℝ (fun η : Spacetime n ↦ (⟪η, v⟫_ℝ : ℂ)) ζ :=
    hγ_eq ▸ γL.differentiableAt
  have hfd_prod : fderiv ℝ (fun η ↦ radialCoeff (unnormFourier f η) η * (⟪η, v⟫_ℝ : ℂ)) ζ v =
      2 * radialCoeff (unnormFourier f ζ) ζ := by
    rw [fderiv_fun_mul hdiff_rc hdiff_γ, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul]
    have hγζ : (⟪ζ, v⟫_ℝ : ℂ) = 0 := by rw [horth]; simp
    have hγv : fderiv ℝ (fun η : Spacetime n ↦ (⟪η, v⟫_ℝ : ℂ)) ζ v = (2 : ℂ) := by
      rw [hγ_eq, γL.fderiv]; change (⟪v, v⟫_ℝ : ℂ) = 2
      rw [real_inner_self_eq_norm_sq, norm_sq_lightDir, hω_norm]; norm_num
    rw [hγζ, zero_mul, add_zero, hγv, mul_comm]
  have hfd_O : fderiv ℝ (fun η ↦ O η ![v]) ζ v =
      fderiv ℝ (fun η ↦ unnormFourier f η ![v]) ζ v -
        2 * radialCoeff (unnormFourier f ζ) ζ := by
    rw [hdecomp, fderiv_fun_sub hdiff_u (hdiff_rc.fun_mul hdiff_γ), sub_apply, hfd_prod]
  have hvec2 : fderiv ℝ (fun η ↦ unnormFourier f η ![v]) ζ v = -Complex.I * vecPhi2 f ω ζ := by
    have harg : (![v] : Fin 1 → Spacetime n) = fun _ ↦ v :=
      funext fun j ↦ by rw [Fin.eq_zero j]; rfl
    rw [show (fun η ↦ unnormFourier f η ![v]) = fun η ↦ unnormFourier f η (fun _ ↦ v) by
      simp only [harg]]
    exact fourier_slice_vec_eq2 hf hω_norm horth
  rw [hfd_O, hvec2]
  have hrc_eq : (1 / 2 : ℂ) * (-Complex.I * vecPhi2 f ω ζ -
      (-Complex.I * vecPhi2 f ω ζ - 2 * radialCoeff (unnormFourier f ζ) ζ)) =
      radialCoeff (unnormFourier f ζ) ζ := by ring
  rw [hrc_eq, hPζ]; dsimp only [O, orthoProjTensor1]; abel

/-- Repaired vector-field reconstruction identity on `spacelikeSliceCone ω₀ δ` for spatial
dimension `n = 3`. -/
theorem rec_roof_f3 (ω₀ : SpaceVec 3) (δ : ℝ)
    {f : Spacetime 3 → (Spacetime 3) [×1]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor 3 1 f)
    {ζ : Spacetime 3} (hζ : ζ ∈ spacelikeSliceCone ω₀ δ) {ω : SpaceVec 3}
    (hω_mem : ω ∈ sphereBall ω₀ δ) (horth : ⟪ζ, lightDir 1 ω⟫_ℝ = 0) :
    let P := reconVecOrthoData 3 ω₀ δ (mlrt 1 1 0 f)
    unnormFourier f ζ =
      ((1 / 2 : ℂ) * (-Complex.I * vecPhi2 f ω ζ - vecPhi4 P ω ζ)) •
        vecToTensor1 (rvec ζ) + P ζ :=
  rec_roof_fn (by decide : 3 ≤ 3) ω₀ δ hf hζ hω_mem horth

/-- Constructive cone reconstruction of `unnormFourier f` on `spacelikeSliceCone ω₀ δ` using only
partial-sphere data `M0 := mlrt 1 1 0 f` and `M1 := mlrt 1 1 1 f` on `sphereBall ω₀ δ`. -/
def reconstructVecOnCone (n : ℕ) (ω₀ : SpaceVec n) (δ : ℝ)
    (M0 M1 : Spacetime n → SpaceVec n → ℂ) (ζ : Spacetime n) : (Spacetime n) [×1]→L[ℝ] ℂ := by
  classical
  exact if h : 3 ≤ n ∧ ζ ∈ spacelikeSliceCone ω₀ δ then
    let ω := ((mem_spacelikeSliceCone_iff ω₀ δ ζ).mp h.2).2.choose
    let P := reconVecOrthoData n ω₀ δ M0
    ((1 / 2 : ℂ) * (-Complex.I * vecPhi2Data M1 ω ζ - vecPhi4 P ω ζ)) •
      vecToTensor1 (rvec ζ) + P ζ
  else 0

theorem reconstructVecOnCone_eq_unnormFourier {n : ℕ} (hn : 3 ≤ n) (ω₀ : SpaceVec n) (δ : ℝ)
    {f : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor n 1 f)
    {ζ : Spacetime n} (hζ : ζ ∈ spacelikeSliceCone ω₀ δ) :
    reconstructVecOnCone n ω₀ δ (mlrt 1 1 0 f) (mlrt 1 1 1 f) ζ = unnormFourier f ζ := by
  classical
  rw [reconstructVecOnCone, dite_eq_left ⟨hn, hζ⟩]
  have hspec := ((mem_spacelikeSliceCone_iff ω₀ δ ζ).mp hζ).2.choose_spec
  rw [vecPhi2Data_mlrt]; exact (rec_roof_fn hn ω₀ δ hf hζ hspec.1 hspec.2).symm

theorem reconstructVecOnCone_eq_of_eqOn_sphereBall {n : ℕ} (ω₀ : SpaceVec n) (δ : ℝ)
    {M0 M0' M1 M1' : Spacetime n → SpaceVec n → ℂ}
    (heq0 : ∀ tx, ∀ ω' ∈ sphereBall ω₀ δ, M0 tx ω' = M0' tx ω')
    (heq1 : ∀ tx, ∀ ω' ∈ sphereBall ω₀ δ, M1 tx ω' = M1' tx ω') :
    reconstructVecOnCone n ω₀ δ M0 M1 = reconstructVecOnCone n ω₀ δ M0' M1' := by
  classical
  funext ζ
  by_cases h : 3 ≤ n ∧ ζ ∈ spacelikeSliceCone ω₀ δ
  · simp only [reconstructVecOnCone, dite_eq_left h]
    have hspec := ((mem_spacelikeSliceCone_iff ω₀ δ ζ).mp h.2).2.choose_spec
    rw [reconVecOrthoData_eq_of_eqOn_sphereBall ω₀ δ heq0,
      vecPhi2Data_eq_of_eqOn_sphereBall hspec.1 heq1 ζ]
  · simp only [reconstructVecOnCone, dite_eq_right h]

/-- Global analytic continuation of `reconstructVecOnCone` to all of `Spacetime n` via Taylor
series at a base point `ζ₀ ∈ spacelikeSliceCone ω₀ δ`. -/
def reconstructFourierVec (n : ℕ) (ω₀ : SpaceVec n) (δ : ℝ)
    (M0 M1 : Spacetime n → SpaceVec n → ℂ) (η : Spacetime n) : (Spacetime n) [×1]→L[ℝ] ℂ := by
  classical
  exact if hne : (spacelikeSliceCone ω₀ δ).Nonempty then
    let ζ₀ := hne.some
    ∑' k : ℕ, (k.factorial : ℂ)⁻¹ •
      iteratedFDeriv ℝ k (reconstructVecOnCone n ω₀ δ M0 M1) ζ₀ (fun _ ↦ η - ζ₀)
  else 0

private lemma iteratedFDeriv_eq_of_eventuallyEq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f₁ f₂ : E → F} {x : E}
    (h : f₁ =ᶠ[𝓝 x] f₂) (k : ℕ) :
    iteratedFDeriv ℝ k f₁ x = iteratedFDeriv ℝ k f₂ x := by
  have h' : f₁ =ᶠ[𝓝[Set.univ] x] f₂ := by simpa only [nhdsWithin_univ] using h
  rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
  exact h'.iteratedFDerivWithin_eq h.eq_of_nhds k

theorem reconstructFourierVec_eq_unnormFourier {n : ℕ} (hn : 3 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    {ω₀ : SpaceVec n} (hω₀ : ‖ω₀‖ = 1) {f : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n 1 f) (η : Spacetime n) :
    reconstructFourierVec n ω₀ δ (mlrt 1 1 0 f) (mlrt 1 1 1 f) η = unnormFourier f η := by
  classical
  have hne : (spacelikeSliceCone ω₀ δ).Nonempty := nonempty_spacelikeSliceCone (by omega) hδ hω₀
  rw [reconstructFourierVec, dite_eq_left hne]; dsimp only
  have hev : reconstructVecOnCone n ω₀ δ (mlrt 1 1 0 f) (mlrt 1 1 1 f) =ᶠ[𝓝 hne.some]
      unnormFourier f := by
    filter_upwards [(isOpen_spacelikeSliceCone ω₀ δ).mem_nhds hne.some_mem] with ζ hζ
    exact reconstructVecOnCone_eq_unnormFourier hn ω₀ δ hf hζ
  simp_rw [iteratedFDeriv_eq_of_eventuallyEq hev]
  exact (unnormFourier_eq_tsum_iteratedFDeriv
    (hf.contDiff.continuous.integrable_of_hasCompactSupport hf.hasCompactSupport)
    hf.hasCompactSupport hne.some η).symm

/-- Constructive partial-sphere vector-field reconstruction operator from `(mlrt 1 1 0 f)` and
`(mlrt 1 1 1 f)` restricted to `sphereBall ω₀ δ` (`3 ≤ n`). -/
def reconstructVec (n : ℕ) (ω₀ : SpaceVec n) (δ : ℝ)
    (M0 M1 : Spacetime n → SpaceVec n → ℂ) (tx : Spacetime n) : (Spacetime n) [×1]→L[ℝ] ℂ :=
  ((2 * Real.pi) ^ (Module.finrank ℝ (Spacetime n)) : ℝ)⁻¹ •
    ∫ η : Spacetime n, Complex.exp (Complex.I * (⟪tx, η⟫_ℝ : ℂ)) •
      reconstructFourierVec n ω₀ δ M0 M1 η

/-- Full constructive recovery: for `3 ≤ n`, `0 < δ`, `‖ω₀‖ = 1`, and
`f ∈ C_c^∞(ℝ^{1+n}; S^1)`, `reconstructVec` recovers `f` everywhere from `(mlrt 1 1 0 f)` and
`(mlrt 1 1 1 f)` on `sphereBall ω₀ δ`. -/
theorem vec_mlrt_reconstruction {n : ℕ} (hn : 3 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    {ω₀ : SpaceVec n} (hω₀ : ‖ω₀‖ = 1) {f : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n 1 f) (tx : Spacetime n) :
    reconstructVec n ω₀ δ (mlrt 1 1 0 f) (mlrt 1 1 1 f) tx = f tx := by
  dsimp only [reconstructVec]
  simp_rw [reconstructFourierVec_eq_unnormFourier hn hδ hω₀ hf]
  exact fourierInv_unnormFourier_eq hf.contDiff.continuous
    (hf.contDiff.continuous.integrable_of_hasCompactSupport hf.hasCompactSupport)
    (integrable_unnormFourier hf.contDiff hf.hasCompactSupport) tx

/-- `reconstructVec` depends only on the values of `M0` and `M1` on `sphereBall ω₀ δ`. -/
theorem reconstructVec_eq_of_eqOn_sphereBall {n : ℕ} (ω₀ : SpaceVec n) (δ : ℝ)
    {M0 M0' M1 M1' : Spacetime n → SpaceVec n → ℂ}
    (heq0 : ∀ tx, ∀ ω' ∈ sphereBall ω₀ δ, M0 tx ω' = M0' tx ω')
    (heq1 : ∀ tx, ∀ ω' ∈ sphereBall ω₀ δ, M1 tx ω' = M1' tx ω') (tx : Spacetime n) :
    reconstructVec n ω₀ δ M0 M1 tx = reconstructVec n ω₀ δ M0' M1' tx := by
  have hc := reconstructVecOnCone_eq_of_eqOn_sphereBall ω₀ δ heq0 heq1
  simp only [reconstructVec, reconstructFourierVec, hc]

end ConeAndGlobalReconstruction

section Counterexamples

private lemma sym_rank1 {n : ℕ} (f : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ) (tx : Spacetime n) :
    f tx ∈ SymmetricTensorSpace (Spacetime n) 1 := by
  rw [mem_symmetricTensorSpace_iff]; intro σ _; simp [Subsingleton.elim σ 1]

private lemma bump_support_props {c₀ : Spacetime 3} (b : ContDiffBump c₀) {M : Type*} [Zero M]
    (ψ : Spacetime 3 → M) (hψ : ∀ tx, (b : Spacetime 3 → ℝ) tx = 0 → ψ tx = 0) :
    HasCompactSupport ψ ∧ tsupport ψ ⊆ Metric.closedBall c₀ b.rOut := by
  have hsub : Function.support ψ ⊆ Metric.closedBall c₀ b.rOut := fun tx htx ↦ by
    by_contra hmem
    exact htx (hψ tx (image_eq_zero_of_notMem_tsupport (by rwa [b.tsupport_eq])))
  exact ⟨HasCompactSupport.of_support_subset_isCompact
      (b.tsupport_eq ▸ b.hasCompactSupport.isCompact) hsub,
    closure_minimal hsub Metric.isClosed_closedBall⟩

private lemma isSmoothCompactSymTensor_smul_const {n : ℕ} {g : Spacetime n → ℝ}
    (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g) (hg_cpt : HasCompactSupport g)
    (T₀ : (Spacetime n) [×1]→L[ℝ] ℂ) : IsSmoothCompactSymTensor n 1 (fun tx ↦ g tx • T₀) :=
  ⟨hg_cd.smul contDiff_const, HasCompactSupport.of_support_subset_isCompact hg_cpt.isCompact
    fun _ htx ↦ subset_tsupport _ (Function.mem_support.mpr fun h0 ↦ htx (by simp [h0])),
    sym_rank1 _⟩

private lemma unnormFourier_bump_smul {c₀ : Spacetime 3} (b : ContDiffBump c₀)
    (v₀ η x : Spacetime 3) :
    unnormFourier (fun tx ↦ (b tx : ℝ) • spacetimeToTensor1 v₀) η ![x] =
      (∫ tx : Spacetime 3, Complex.exp (-Complex.I * (⟪tx, η⟫_ℝ : ℂ)) * (b tx : ℂ)) *
        (⟪v₀, x⟫_ℝ : ℂ) := by
  have hf₁ := isSmoothCompactSymTensor_smul_const b.contDiff b.hasCompactSupport
    (spacetimeToTensor1 v₀)
  have hf_int : Integrable _ volume :=
    hf₁.contDiff.continuous.integrable_of_hasCompactSupport hf₁.hasCompactSupport
  rw [show (![x] : Fin 1 → Spacetime 3) = fun _ ↦ x from funext fun j ↦ by
    rw [Fin.eq_zero j]; rfl, unnormFourier_eval_const hf_int η x, unnormFourier_apply,
    ← integral_mul_const]
  congr 1 with tx
  rw [smul_apply, spacetimeToTensor1_apply, Complex.real_smul, smul_eq_mul]; ring

private lemma re_integral_exp_mul_pos {c₀ ζ : Spacetime 3} {g : Spacetime 3 → ℝ}
    (hg_cont : Continuous g) (hg_cpt : HasCompactSupport g) (hg_nonneg : 0 ≤ g)
    (hsupp : tsupport g ⊆ Metric.closedBall c₀ (1 / 2))
    (hangle : ∀ tx ∈ Metric.closedBall c₀ (1 / 2), |⟪tx, ζ⟫_ℝ| ≤ 1 / 2)
    {x₀ : Spacetime 3} (hx₀ : 0 < g x₀) :
    (∫ tx : Spacetime 3, Complex.exp (-Complex.I * (⟪tx, ζ⟫_ℝ : ℂ)) * (g tx : ℂ)) ≠ 0 := by
  let F : Spacetime 3 → ℂ :=
    fun tx ↦ Complex.exp (-Complex.I * (⟪tx, ζ⟫_ℝ : ℂ)) * (g tx : ℂ)
  have hint : Integrable F volume :=
    (by fun_prop : Continuous F).integrable_of_hasCompactSupport
      (hg_cpt.comp_left Complex.ofReal_zero).mul_left
  let h : Spacetime 3 → ℝ := fun tx ↦ Real.cos (⟪tx, ζ⟫_ℝ) * g tx
  have hh_cont : Continuous h :=
    (Real.continuous_cos.comp (continuous_id.inner continuous_const)).mul hg_cont
  have hcos_pos : ∀ tx ∈ Metric.closedBall c₀ (1 / 2), 0 < Real.cos (⟪tx, ζ⟫_ℝ) := fun tx htx ↦
    Real.cos_pos_of_mem_Ioo (abs_lt.mp (lt_of_le_of_lt (hangle tx htx)
      (by linarith [Real.two_le_pi])))
  have hh_nonneg : 0 ≤ h := fun tx ↦ by
    dsimp only [h]; by_cases hmem : tx ∈ tsupport g
    · exact mul_nonneg (hcos_pos tx (hsupp hmem)).le (hg_nonneg tx)
    · simp [image_eq_zero_of_notMem_tsupport hmem]
  have hh_pos : 0 < ∫ tx : Spacetime 3, h tx := by
    rw [integral_pos_iff_support_of_nonneg hh_nonneg
      (hh_cont.integrable_of_hasCompactSupport hg_cpt.mul_left)]
    exact (isOpen_ne_fun hh_cont continuous_const).measure_pos volume ⟨x₀,
      Function.mem_support.mpr (mul_pos (hcos_pos x₀
        (hsupp (subset_tsupport g (Function.mem_support.mpr hx₀.ne')))) hx₀).ne'⟩
  have hre : (∫ tx : Spacetime 3, F tx).re = ∫ tx : Spacetime 3, h tx := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
    congr 1 with tx; dsimp only [F, h]
    rw [show -Complex.I * (⟪tx, ζ⟫_ℝ : ℂ) = ((-⟪tx, ζ⟫_ℝ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  intro h0; exact hh_pos.ne' (by rw [← hre, h0]; rfl)

private lemma counterexample_geom (k : Fin 3) (hk : k ≠ 0) :
    let ω₀ : SpaceVec 3 := EuclideanSpace.single 0 (1 : ℝ)
    let ζ : Spacetime 3 := (1 / 4 : ℝ) • lightDir 0 (EuclideanSpace.single k (1 : ℝ))
    ‖ω₀‖ = 1 ∧ ζ ≠ 0 ∧ ζ 0 = 0 ∧ ζ ∈ spacelikeSliceCone ω₀ 2 ∧
      ω₀ ∈ sphereBall ω₀ 2 ∧ ⟪ζ, lightDir 1 ω₀⟫_ℝ = 0 ∧ ‖ζ‖ = 1 / 4 := by
  intro ω₀ ζ
  have hω₀ : ‖ω₀‖ = 1 := by simp [ω₀]
  have hζ_0 : ζ 0 = 0 := by simp [ζ]
  have hζ_sp : spatialPart ζ = (1 / 4 : ℝ) • EuclideanSpace.single k (1 : ℝ) := by
    ext i; simp [ζ, spatialPart_apply]
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by
    have hk0 : ζ (Fin.succ k) = 0 := by rw [h0]; rfl
    simp [ζ, lightDir_apply_succ] at hk0
  have horth : ⟪ζ, lightDir 1 ω₀⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_lightDir_eq_spatial, hζ_0, mul_zero, zero_add, hζ_sp,
      inner_smul_right, EuclideanSpace.inner_single_right]
    simp [ω₀, hk.symm]
  have hω_mem : ω₀ ∈ sphereBall ω₀ 2 := (mem_sphereBall_iff ω₀ 2 ω₀).mpr ⟨hω₀, by norm_num⟩
  have hζ_mem : ζ ∈ spacelikeSliceCone ω₀ 2 := by
    rw [mem_spacelikeSliceCone_iff]; refine ⟨?_, ω₀, hω_mem, horth⟩
    rw [hζ_0, hζ_sp, abs_zero, norm_smul, Real.norm_of_nonneg (by norm_num)]; simp
  refine ⟨hω₀, hζ_ne, hζ_0, hζ_mem, hω_mem, horth, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_lightDir_of_mem_sphere 0 (by simp)]
  norm_num

private lemma abs_inner_le_half_of_norm_quarter {ζ : Spacetime 3} (hζ : ‖ζ‖ = 1 / 4)
    {tx : Spacetime 3} (htx : tx ∈ Metric.closedBall (0 : Spacetime 3) (1 / 2)) :
    |⟪tx, ζ⟫_ℝ| ≤ 1 / 2 :=
  (abs_real_inner_le_norm tx ζ).trans
    (by have htx_n : ‖tx‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using htx
        rw [hζ]; linarith)

private lemma radial_coeff_eq_of_add_eq {ζ : Spacetime 3} (hζ : ζ ≠ 0)
    {c₁ c₂ : ℂ} {P : (Spacetime 3) [×1]→L[ℝ] ℂ}
    (h : c₁ • vecToTensor1 (rvec ζ) + P = c₂ • vecToTensor1 (rvec ζ) + P) : c₁ = c₂ := by
  have hcoeff := congrArg (fun T : (Spacetime 3) [×1]→L[ℝ] ℂ ↦ T ![ζ]) h
  simp only [add_apply, smul_apply, smul_eq_mul, vecToTensor1_rvec_apply,
    real_inner_self_eq_norm_sq] at hcoeff
  have hnorm : ((‖ζ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    norm_cast; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hζ)
  exact mul_right_cancel₀ hnorm (add_right_cancel hcoeff)

/-- Counterexample showing that a literal minus sign `- P ζ` in the tangential reconstruction term
fails for a concrete `f₁ ∈ C_c^∞(ℝ^{1+3}; S^1)` on `spacelikeSliceCone ω₀ δ`. -/
theorem rec_roof_fn_literal_sign_false :
    ∃ (ω₀ : SpaceVec 3) (δ : ℝ) (f₁ : Spacetime 3 → (Spacetime 3) [×1]→L[ℝ] ℂ)
      (ζ : Spacetime 3) (ω : SpaceVec 3),
      0 < δ ∧ ‖ω₀‖ = 1 ∧ IsSmoothCompactSymTensor 3 1 f₁ ∧
      ζ ∈ spacelikeSliceCone ω₀ δ ∧ ω ∈ sphereBall ω₀ δ ∧ ⟪ζ, lightDir 1 ω⟫_ℝ = 0 ∧
      let P := reconVecOrthoData 3 ω₀ δ (mlrt 1 1 0 f₁)
      unnormFourier f₁ ζ ≠
        ((1 / 2 : ℂ) * (-Complex.I * vecPhi2 f₁ ω ζ - vecPhi4 P ω ζ)) •
          vecToTensor1 (rvec ζ) - P ζ := by
  let ω₀ : SpaceVec 3 := EuclideanSpace.single 0 (1 : ℝ)
  let ζ : Spacetime 3 := (1 / 4 : ℝ) • lightDir 0 (EuclideanSpace.single 2 (1 : ℝ))
  let v₀ : Spacetime 3 := EuclideanSpace.single 2 (1 : ℝ)
  let b : ContDiffBump (0 : Spacetime 3) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f₁ : Spacetime 3 → (Spacetime 3) [×1]→L[ℝ] ℂ := fun tx ↦ (b tx : ℝ) • spacetimeToTensor1 v₀
  obtain ⟨hω₀, _, _, hζ_mem, hω_mem, horth, hζ_norm⟩ := counterexample_geom 2 (by decide)
  have hf₁ := isSmoothCompactSymTensor_smul_const b.contDiff b.hasCompactSupport
    (spacetimeToTensor1 v₀)
  refine ⟨ω₀, 2, f₁, ζ, ω₀, by norm_num, hω₀, hf₁, hζ_mem, hω_mem, horth, ?_⟩
  intro P heq
  have hv₀_orth : ⟪ζ, v₀⟫_ℝ = 0 := by
    dsimp only [ζ, v₀]
    rw [inner_smul_left, RCLike.conj_to_real, show (2 : Fin 4) = Fin.succ 1 from rfl,
      EuclideanSpace.inner_single_right, conj_trivial, lightDir_apply_succ]; simp
  have heval_P : P ζ ![v₀] = unnormFourier f₁ ζ ![v₀] := by
    rw [show P = reconVecOrthoData 3 ω₀ 2 (mlrt 1 1 0 f₁) from rfl,
      reconVecOrthoData_eq_orthoProj (by decide : 3 ≤ 3) ω₀ 2 hf₁ hζ_mem]
    exact orthoProjTensor1_apply_of_orth (unnormFourier f₁ ζ) ζ (real_inner_comm v₀ ζ ▸ hv₀_orth)
  have heval := congrArg (fun T : (Spacetime 3) [×1]→L[ℝ] ℂ ↦ T ![v₀]) heq
  simp only [sub_apply, smul_apply, smul_eq_mul, vecToTensor1_rvec_apply, hv₀_orth,
    Complex.ofReal_zero, mul_zero, zero_sub, heval_P] at heval
  have hzero : unnormFourier f₁ ζ ![v₀] = 0 :=
    (mul_eq_zero.mp (by linear_combination heval :
      (2 : ℂ) * unnormFourier f₁ ζ ![v₀] = 0)).resolve_left (by norm_num)
  rw [show f₁ = fun tx ↦ (b tx : ℝ) • spacetimeToTensor1 v₀ from rfl,
    unnormFourier_bump_smul b v₀ ζ v₀, real_inner_self_eq_norm_sq,
    show ‖v₀‖ = 1 from by simp [v₀]] at hzero
  simp only [one_pow, Complex.ofReal_one, mul_one] at hzero
  exact re_integral_exp_mul_pos b.continuous b.hasCompactSupport (fun _ ↦ b.nonneg)
    b.tsupport_eq.subset (fun _ ↦ abs_inner_le_half_of_norm_quarter hζ_norm)
    (by rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]; exact one_pos)
    hzero

/-- Counterexample showing that omitting `-i` in front of `vecPhi2` in the radial reconstruction
formula fails for a concrete `f₁ ∈ C_c^∞(ℝ^{1+3}; S^1)` on `spacelikeSliceCone ω₀ δ`. -/
theorem rec_roof_fn_literal_phi2_false :
    ∃ (ω₀ : SpaceVec 3) (δ : ℝ) (f₁ : Spacetime 3 → (Spacetime 3) [×1]→L[ℝ] ℂ)
      (ζ : Spacetime 3) (ω : SpaceVec 3),
      0 < δ ∧ ‖ω₀‖ = 1 ∧ IsSmoothCompactSymTensor 3 1 f₁ ∧
      ζ ∈ spacelikeSliceCone ω₀ δ ∧ ω ∈ sphereBall ω₀ δ ∧ ⟪ζ, lightDir 1 ω⟫_ℝ = 0 ∧
      let P := reconVecOrthoData 3 ω₀ δ (mlrt 1 1 0 f₁)
      unnormFourier f₁ ζ ≠
        ((1 / 2 : ℂ) * (vecPhi2 f₁ ω ζ - vecPhi4 P ω ζ)) •
          vecToTensor1 (rvec ζ) + P ζ := by
  let ω₀ : SpaceVec 3 := EuclideanSpace.single 0 (1 : ℝ)
  let v := lightDir 1 ω₀
  let ζ : Spacetime 3 := (1 / 4 : ℝ) • lightDir 0 (EuclideanSpace.single 2 (1 : ℝ))
  let b : ContDiffBump (0 : Spacetime 3) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f₁ : Spacetime 3 → (Spacetime 3) [×1]→L[ℝ] ℂ :=
    fun tx ↦ (⟪tx, v⟫_ℝ * b tx) • spacetimeToTensor1 v
  obtain ⟨hω₀, hζ_ne, _, hζ_mem, hω_mem, horth, hζ_norm⟩ := counterexample_geom 2 (by decide)
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f₁ :=
    (((show (fun tx : Spacetime 3 ↦ ⟪tx, v⟫_ℝ) = ⇑(innerSL ℝ v) from
      funext fun tx ↦ by rw [innerSL_apply_apply, real_inner_comm]) ▸
        (innerSL ℝ v).contDiff).mul b.contDiff).smul contDiff_const
  have hf_cpt : HasCompactSupport f₁ := (bump_support_props b f₁ fun tx hb0 ↦ by simp [f₁, hb0]).1
  have hf₁ : IsSmoothCompactSymTensor 3 1 f₁ := ⟨hf_cd, hf_cpt, sym_rank1 f₁⟩
  refine ⟨ω₀, 2, f₁, ζ, ω₀, by norm_num, hω₀, hf₁, hζ_mem, hω_mem, horth, ?_⟩
  intro P heq
  have hadd := radial_coeff_eq_of_add_eq hζ_ne
    ((rec_roof_fn (by decide : 3 ≤ 3) ω₀ 2 hf₁ hζ_mem hω_mem horth).symm.trans heq)
  change (1 / 2 : ℂ) * (-Complex.I * vecPhi2 f₁ ω₀ ζ - vecPhi4 P ω₀ ζ) =
    (1 / 2 : ℂ) * (vecPhi2 f₁ ω₀ ζ - vecPhi4 P ω₀ ζ) at hadd
  have hphi2_zero : vecPhi2 f₁ ω₀ ζ = 0 :=
    (mul_eq_zero.mp (by linear_combination -2 * hadd :
      (1 + Complex.I) * vecPhi2 f₁ ω₀ ζ = 0)).resolve_left fun h1 ↦ by
        have hre := congrArg Complex.re h1; norm_num at hre
  have hderiv_zero : fderiv ℝ (fun η ↦ unnormFourier f₁ η (fun _ ↦ v)) ζ v = 0 := by
    rw [fourier_slice_vec_eq2 hf₁ hω₀ horth, hphi2_zero, mul_zero]
  have hfun : (fun η ↦ unnormFourier f₁ η (fun _ ↦ v)) =
      unnormFourier (fun tx ↦ f₁ tx (fun _ ↦ v)) := funext fun η ↦
    unnormFourier_eval_const (hf_cd.continuous.integrable_of_hasCompactSupport hf_cpt) η v
  have hv_sq : ‖v‖ ^ 2 = 2 := by rw [norm_sq_lightDir, hω₀]; norm_num
  have heval_tx : ∀ tx : Spacetime 3, f₁ tx (fun _ ↦ v) = ((2 * ⟪tx, v⟫_ℝ * b tx : ℝ) : ℂ) :=
    fun tx ↦ by
      dsimp only [f₁]; rw [smul_apply, spacetimeToTensor1_apply, real_inner_self_eq_norm_sq,
        hv_sq, Complex.real_smul]; push_cast; ring
  have hsc_cont : Continuous (fun tx : Spacetime 3 ↦ f₁ tx (fun _ ↦ v)) := by
    simp_rw [heval_tx]; exact Complex.continuous_ofReal.comp
      ((continuous_const.mul (continuous_id.inner continuous_const)).mul b.continuous)
  have hsc_cpt : HasCompactSupport (fun tx : Spacetime 3 ↦ f₁ tx (fun _ ↦ v)) :=
    (bump_support_props b _ fun tx hb0 ↦ by simp [f₁, hb0]).1
  rw [hfun, fderiv_unnormFourier (hsc_cont.integrable_of_hasCompactSupport hsc_cpt) hsc_cpt ζ v]
    at hderiv_zero
  let g : Spacetime 3 → ℝ := fun tx ↦ 2 * ⟪tx, v⟫_ℝ ^ 2 * b tx
  have hint_eq : (∫ tx : Spacetime 3, (-Complex.I * (⟪tx, v⟫_ℝ : ℂ)) •
        Complex.exp (-Complex.I * (⟪tx, ζ⟫_ℝ : ℂ)) • f₁ tx (fun _ ↦ v)) =
      (-Complex.I) * ∫ tx : Spacetime 3,
        Complex.exp (-Complex.I * (⟪tx, ζ⟫_ℝ : ℂ)) * (g tx : ℂ) := by
    rw [← integral_const_mul]; congr 1 with tx
    rw [smul_eq_mul, smul_eq_mul, heval_tx]; simp only [g]; push_cast; ring
  rw [hint_eq] at hderiv_zero
  have hint0 := (mul_eq_zero.mp hderiv_zero).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  have hg_prop := bump_support_props b g (fun tx hb0 ↦ by dsimp only [g]; rw [hb0, mul_zero])
  let x₀ : Spacetime 3 := (1 / 8 : ℝ) • v
  have hx₀_mem : x₀ ∈ Metric.closedBall (0 : Spacetime 3) (1 / 4) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
    nlinarith [norm_nonneg v, hv_sq]
  have hx₀_pos : 0 < g x₀ := by
    dsimp only [g]; rw [b.one_of_mem_closedBall hx₀_mem, show ⟪x₀, v⟫_ℝ = 1 / 4 from by
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hv_sq]; norm_num]
    norm_num
  exact re_integral_exp_mul_pos
    ((continuous_const.mul ((continuous_id.inner continuous_const).pow 2)).mul b.continuous)
    hg_prop.1 (fun tx ↦ mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) b.nonneg)
    hg_prop.2 (fun _ ↦ abs_inner_le_half_of_norm_quarter hζ_norm) hx₀_pos hint0

/-- Counterexample showing that summing `Φ_4` over spatial indices `1..n` (`vecPhi4Spatial`)
instead of all spacetime indices `0..n` (`vecPhi4`) fails for a concrete
`f₁ ∈ C_c^∞(ℝ^{1+3}; S^1)`. -/
theorem rec_roof_fn_literal_phi4_range_false :
    ∃ (ω₀ : SpaceVec 3) (δ : ℝ) (f₁ : Spacetime 3 → (Spacetime 3) [×1]→L[ℝ] ℂ)
      (ζ : Spacetime 3) (ω : SpaceVec 3),
      0 < δ ∧ ‖ω₀‖ = 1 ∧ IsSmoothCompactSymTensor 3 1 f₁ ∧
      ζ ∈ spacelikeSliceCone ω₀ δ ∧ ω ∈ sphereBall ω₀ δ ∧ ⟪ζ, lightDir 1 ω⟫_ℝ = 0 ∧
      let P := reconVecOrthoData 3 ω₀ δ (mlrt 1 1 0 f₁)
      unnormFourier f₁ ζ ≠
        ((1 / 2 : ℂ) * (-Complex.I * vecPhi2 f₁ ω ζ - vecPhi4Spatial P ω ζ)) •
          vecToTensor1 (rvec ζ) + P ζ := by
  let ω₀ : SpaceVec 3 := EuclideanSpace.single 0 (1 : ℝ)
  let ζ : Spacetime 3 := (1 / 4 : ℝ) • lightDir 0 (EuclideanSpace.single 1 (1 : ℝ))
  let c₀ : Spacetime 3 := EuclideanSpace.single 0 (2 : ℝ)
  let b : ContDiffBump c₀ := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let e₀ : Spacetime 3 := EuclideanSpace.single 0 (1 : ℝ)
  let f₁ : Spacetime 3 → (Spacetime 3) [×1]→L[ℝ] ℂ := fun tx ↦ (b tx : ℝ) • spacetimeToTensor1 e₀
  obtain ⟨hω₀, hζ_ne, _, hζ_mem, hω_mem, horth, _⟩ := counterexample_geom 1 (by decide)
  have hf₁ := isSmoothCompactSymTensor_smul_const b.contDiff b.hasCompactSupport
    (spacetimeToTensor1 e₀)
  have hζ_0 : ζ 0 = 0 := by simp [ζ]
  have hζ_1 : ζ (1 : Fin 4) = 0 := by
    dsimp only [ζ]; rw [PiLp.smul_apply, smul_eq_mul, show (1 : Fin 4) = Fin.succ 0 from rfl,
      lightDir_apply_succ]; simp
  refine ⟨ω₀, 2, f₁, ζ, ω₀, by norm_num, hω₀, hf₁, hζ_mem, hω_mem, horth, ?_⟩
  intro P heq
  have hadd := radial_coeff_eq_of_add_eq hζ_ne
    ((rec_roof_fn (by decide : 3 ≤ 3) ω₀ 2 hf₁ hζ_mem hω_mem horth).symm.trans heq)
  change (1 / 2 : ℂ) * (-Complex.I * vecPhi2 f₁ ω₀ ζ - vecPhi4 P ω₀ ζ) =
    (1 / 2 : ℂ) * (-Complex.I * vecPhi2 f₁ ω₀ ζ - vecPhi4Spatial P ω₀ ζ) at hadd
  have hphi4_eq : vecPhi4 P ω₀ ζ = vecPhi4Spatial P ω₀ ζ := by linear_combination -2 * hadd
  let O : Spacetime 3 → (Spacetime 3) [×1]→L[ℝ] ℂ := fun η ↦ orthoProjTensor1 (unnormFourier f₁ η) η
  have hev : P =ᶠ[𝓝 ζ] O := by
    filter_upwards [(isOpen_spacelikeSliceCone ω₀ 2).mem_nhds hζ_mem] with η hη
    exact reconVecOrthoData_eq_orthoProj (by decide : 3 ≤ 3) ω₀ 2 hf₁ hη
  have hfd_eq : ∀ q : Fin 4, fderiv ℝ (fun η ↦ P η ![EuclideanSpace.single q (1 : ℝ)]) ζ =
      fderiv ℝ (fun η ↦ O η ![EuclideanSpace.single q (1 : ℝ)]) ζ := fun q ↦
    Filter.EventuallyEq.fderiv_eq
      (hev.mono fun _ hη ↦ congrArg (fun T ↦ T ![EuclideanSpace.single q (1 : ℝ)]) hη)
  let g_u : Spacetime 3 → ℂ := fun η ↦
    ∫ tx : Spacetime 3, Complex.exp (-Complex.I * (⟪tx, η⟫_ℝ : ℂ)) * (b tx : ℂ)
  have hu_eval : ∀ η x : Spacetime 3, unnormFourier f₁ η ![x] = g_u η * (x 0 : ℂ) := fun η x ↦ by
    dsimp only [f₁, e₀, g_u]
    rw [unnormFourier_bump_smul b (EuclideanSpace.single 0 1) η x, EuclideanSpace.inner_single_left]
    simp
  have hgu_diff : DifferentiableAt ℝ g_u ζ := by
    rw [show g_u = fun η ↦ unnormFourier f₁ η ![e₀] from funext fun η ↦ by rw [hu_eval]; simp [e₀]]
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ Spacetime 3) ℂ
      ![e₀]).differentiableAt.comp ζ (differentiableAt_unnormFourier_tensor hf₁ ζ)
  have hnorm : (‖ζ‖ ^ 2 : ℂ) ≠ 0 := by
    norm_cast; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hζ_ne)
  have hden_diff : DifferentiableAt ℝ (fun η : Spacetime 3 ↦ ((‖η‖ ^ 2 : ℂ))⁻¹) ζ :=
    (differentiableAt_norm_sq_complex ζ).inv hnorm
  have hη0_diff : DifferentiableAt ℝ (fun η : Spacetime 3 ↦ (η 0 : ℂ)) ζ :=
    (Complex.ofRealCLM ∘L EuclideanSpace.proj 0).differentiableAt
  have hη1_diff : DifferentiableAt ℝ (fun η : Spacetime 3 ↦ (η (1 : Fin 4) : ℂ)) ζ :=
    (Complex.ofRealCLM ∘L EuclideanSpace.proj (1 : Fin 4)).differentiableAt
  have hOe0_fd : ∀ p : Fin 4,
      fderiv ℝ (fun η ↦ O η ![EuclideanSpace.single (0 : Fin 4) (1 : ℝ)]) ζ
        (EuclideanSpace.single p (1 : ℝ)) =
        fderiv ℝ g_u ζ (EuclideanSpace.single p (1 : ℝ)) := fun p ↦ by
    have hO0 : (fun η ↦ O η ![EuclideanSpace.single (0 : Fin 4) (1 : ℝ)]) =
        fun η ↦ g_u η * (1 - (η 0 : ℂ) ^ 2 * ((‖η‖ ^ 2 : ℂ))⁻¹) := by
      ext η; dsimp only [O]
      rw [orthoProjTensor1_apply, radialCoeff_apply, vecToTensor1_rvec_apply, hu_eval, hu_eval,
        div_eq_mul_inv, EuclideanSpace.inner_single_right, conj_trivial]; simp; ring
    have hmul_deriv :
        fderiv ℝ (fun η : Spacetime 3 ↦ (η 0 : ℂ) ^ 2 * ((‖η‖ ^ 2 : ℂ))⁻¹) ζ = 0 := by
      rw [fderiv_fun_mul (hη0_diff.fun_pow 2) hden_diff, (hη0_diff.hasFDerivAt.pow 2).fderiv,
        hζ_0]; simp
    have hq0_diff : DifferentiableAt ℝ
        (fun η : Spacetime 3 ↦ 1 - (η 0 : ℂ) ^ 2 * ((‖η‖ ^ 2 : ℂ))⁻¹) ζ :=
      (differentiableAt_const (1 : ℂ)).fun_sub ((hη0_diff.fun_pow 2).fun_mul hden_diff)
    have hq0_deriv :
        fderiv ℝ (fun η : Spacetime 3 ↦ 1 - (η 0 : ℂ) ^ 2 * ((‖η‖ ^ 2 : ℂ))⁻¹) ζ = 0 := by
      rw [fderiv_fun_sub (differentiableAt_const 1) ((hη0_diff.fun_pow 2).fun_mul hden_diff),
        hmul_deriv]; simp
    rw [hO0, fderiv_fun_mul hgu_diff hq0_diff, add_apply, smul_apply, smul_apply, hq0_deriv,
      hζ_0]; simp
  have hOe1_fd : ∀ p : Fin 4,
      fderiv ℝ (fun η ↦ O η ![EuclideanSpace.single (1 : Fin 4) (1 : ℝ)]) ζ
        (EuclideanSpace.single p (1 : ℝ)) = 0 := fun p ↦ by
    have hO1 : (fun η ↦ O η ![EuclideanSpace.single (1 : Fin 4) (1 : ℝ)]) =
        fun η ↦ -(g_u η * ((‖η‖ ^ 2 : ℂ))⁻¹) * ((η 0 : ℂ) * (η (1 : Fin 4) : ℂ)) := by
      ext η; dsimp only [O]
      rw [orthoProjTensor1_apply, radialCoeff_apply, vecToTensor1_rvec_apply, hu_eval, hu_eval,
        div_eq_mul_inv, EuclideanSpace.inner_single_right, conj_trivial,
        show EuclideanSpace.single (1 : Fin 4) (1 : ℝ) 0 = 0 from by simp]; simp; ring
    have hprod_deriv : fderiv ℝ (fun η : Spacetime 3 ↦ (η 0 : ℂ) * (η (1 : Fin 4) : ℂ)) ζ = 0 := by
      rw [fderiv_fun_mul hη0_diff hη1_diff, hζ_0, hζ_1]; simp
    rw [hO1, fderiv_fun_mul (hgu_diff.fun_mul hden_diff).fun_neg (hη0_diff.fun_mul hη1_diff),
      add_apply, smul_apply, smul_apply, hprod_deriv]; simp [hζ_0]
  have hv_coords : lightDir 1 ω₀ 0 = 1 ∧ lightDir 1 ω₀ 1 = 1 ∧
      lightDir 1 ω₀ 2 = 0 ∧ lightDir 1 ω₀ 3 = 0 :=
    ⟨lightDir_apply_zero 1 ω₀,
      by rw [show (1 : Fin 4) = Fin.succ 0 from rfl, lightDir_apply_succ]; simp [ω₀],
      by rw [show (2 : Fin 4) = Fin.succ 1 from rfl, lightDir_apply_succ]; simp [ω₀],
      by rw [show (3 : Fin 4) = Fin.succ 2 from rfl, lightDir_apply_succ]; simp [ω₀]⟩
  have hphi4_val : vecPhi4 P ω₀ ζ =
      fderiv ℝ g_u ζ (EuclideanSpace.single 0 (1 : ℝ)) +
        fderiv ℝ g_u ζ (EuclideanSpace.single 1 (1 : ℝ)) := by
    rw [vecPhi4_apply]; simp_rw [hfd_eq]
    change ∑ p : Fin 4, ∑ i : Fin 4, (lightDir 1 ω₀ p : ℂ) * (lightDir 1 ω₀ i : ℂ) *
      fderiv ℝ (fun η ↦ O η ![EuclideanSpace.single i (1 : ℝ)]) ζ
        (EuclideanSpace.single p (1 : ℝ)) = _
    simp [Fin.sum_univ_four, hv_coords.1, hv_coords.2.1, hv_coords.2.2.1, hv_coords.2.2.2,
      hOe0_fd, hOe1_fd]
  have hphi4_sp_val : vecPhi4Spatial P ω₀ ζ = 0 := by
    rw [vecPhi4Spatial_apply]; simp_rw [Fin.sum_univ_three, lightDir_apply_succ]
    simp [ω₀, hfd_eq, hOe1_fd]
  rw [hphi4_val, hphi4_sp_val] at hphi4_eq
  have hgu_eq : g_u = unnormFourier (fun tx : Spacetime 3 ↦ (b tx : ℂ)) :=
    funext fun η ↦ by rw [unnormFourier_apply]; simp [g_u]
  have hb_cpt : HasCompactSupport (fun tx : Spacetime 3 ↦ (b tx : ℂ)) :=
    (bump_support_props b (fun tx ↦ (b tx : ℂ)) fun tx hb0 ↦ by simp [hb0]).1
  have hb_c : Continuous (fun tx : Spacetime 3 ↦ (b tx : ℂ)) :=
    Complex.continuous_ofReal.comp b.continuous
  have hb_int : Integrable (fun tx : Spacetime 3 ↦ (b tx : ℂ)) volume :=
    hb_c.integrable_of_hasCompactSupport hb_cpt
  rw [hgu_eq, fderiv_unnormFourier hb_int hb_cpt ζ (EuclideanSpace.single 0 (1 : ℝ)),
    fderiv_unnormFourier hb_int hb_cpt ζ (EuclideanSpace.single 1 (1 : ℝ))] at hphi4_eq
  let g : Spacetime 3 → ℝ := fun tx ↦ (tx 0 + tx 1) * b tx
  have hsum_int :
      (∫ tx : Spacetime 3, (-Complex.I * (⟪tx, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ : ℂ)) •
          Complex.exp (-Complex.I * (⟪tx, ζ⟫_ℝ : ℂ)) • (b tx : ℂ)) +
        (∫ tx : Spacetime 3, (-Complex.I * (⟪tx, EuclideanSpace.single 1 (1 : ℝ)⟫_ℝ : ℂ)) •
          Complex.exp (-Complex.I * (⟪tx, ζ⟫_ℝ : ℂ)) • (b tx : ℂ)) =
      (-Complex.I) * ∫ tx : Spacetime 3,
        Complex.exp (-Complex.I * (⟪tx, ζ⟫_ℝ : ℂ)) * (g tx : ℂ) := by
    have hi : ∀ j : Fin 4, Integrable (fun tx : Spacetime 3 ↦
        (-Complex.I * (⟪tx, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℂ)) •
          Complex.exp (-Complex.I * (⟪tx, ζ⟫_ℝ : ℂ)) • (b tx : ℂ)) volume := fun j ↦
      (by fun_prop : Continuous fun tx : Spacetime 3 ↦ _).integrable_of_hasCompactSupport
        (bump_support_props b _ fun tx hb0 ↦ by simp [hb0]).1
    rw [← integral_add (hi 0) (hi 1), ← integral_const_mul]; congr 1 with tx
    simp only [EuclideanSpace.inner_single_right, conj_trivial, smul_eq_mul, g]; push_cast; ring
  rw [hsum_int] at hphi4_eq
  have hint0 := (mul_eq_zero.mp hphi4_eq).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  have hg_prop := bump_support_props b g (fun tx hb0 ↦ by dsimp only [g]; rw [hb0, mul_zero])
  have hcoord : ∀ tx ∈ Metric.closedBall c₀ (1 / 2), ∀ k : Fin 4, |tx k - c₀ k| ≤ 1 / 2 :=
    fun tx htx k ↦ (PiLp.norm_apply_le (tx - c₀) k).trans
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using htx)
  have hsum_pos : ∀ tx ∈ Metric.closedBall c₀ (1 / 2), 1 ≤ tx 0 + tx 1 := fun tx htx ↦ by
    linarith [abs_le.mp (by simpa [c₀] using hcoord tx htx 0 : |tx 0 - 2| ≤ 1 / 2),
      abs_le.mp (by simpa [c₀] using hcoord tx htx 1 : |tx 1| ≤ 1 / 2)]
  have hζ_vec : ζ = (1 / 4 : ℝ) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) := by
    ext i; refine Fin.cases (by simp [ζ]) (fun j ↦ ?_) i
    dsimp only [ζ]; rw [PiLp.smul_apply, smul_eq_mul, lightDir_apply_succ]; fin_cases j <;> simp
  have hangle : ∀ tx ∈ Metric.closedBall c₀ (1 / 2), |⟪tx, ζ⟫_ℝ| ≤ 1 / 2 := fun tx htx ↦ by
    rw [hζ_vec, inner_smul_right, EuclideanSpace.inner_single_right, conj_trivial]
    simp only [one_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    linarith [show |tx 2| ≤ 1 / 2 by simpa [c₀] using hcoord tx htx 2]
  have hg_nonneg : 0 ≤ g := fun tx ↦ by
    dsimp only [g]; by_cases hmem : tx ∈ tsupport (b : Spacetime 3 → ℝ)
    · exact mul_nonneg (by linarith [hsum_pos tx (b.tsupport_eq.subset hmem)]) b.nonneg
    · simp [image_eq_zero_of_notMem_tsupport hmem]
  have hx₀ : 0 < g c₀ := by
    dsimp only [g]; rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
    simp [c₀]
  exact re_integral_exp_mul_pos (((PiLp.continuous_apply 2 _ 0).add
    (PiLp.continuous_apply 2 _ 1)).mul b.continuous)
    hg_prop.1 hg_nonneg hg_prop.2 hangle hx₀ hint0

end Counterexamples

end Papers.arxiv_2510_18450
