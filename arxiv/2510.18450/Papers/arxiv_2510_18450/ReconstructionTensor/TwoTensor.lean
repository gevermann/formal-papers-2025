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

public import Papers.arxiv_2510_18450.ReconstructionVec
public import Papers.arxiv_2510_18450.TensorAlgebra

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Trace-Free Symmetric 2-Tensor Reconstruction from Partial-Sphere MLRT Data

This module formalizes `Proposition \ref{rec_2t}` of `arXiv:2510.18450` (`3 ≤ n`, `c = 1`,
`JOpSub n 1 le_rfl (f tx) = 0`) together with its Fourier-cone and global reconstruction
algorithms and a counterexample for the literal sign bug in `\Psi_1^{(0),(i)}` (`\eqref{rec_1}`,
`main_mlrt_final.tex:1007-1009`):

- `sphereTangDeriv` / `sphereTangGrad`: intrinsic great-circle tangential derivative depending
  unconditionally only on values in `sphereBall ω₀ δ` without requiring global differentiability.
- `reconTwoSlice`: constructive recovery of `mlrt 1 1 0 (slice p f)` on `sphereBall ω₀ δ` for
  all `p : Fin (n + 1)` from `(mlrt 1 2 k f)` (`k = 0, 1, 2`), bypassing the unavailable
  `k = 1` vector moment.
- `reconTwoOnCone`: algebraic recovery of `unnormFourier f ζ` on `spacelikeSliceCone ω₀ δ` via
  `reconVecOrthoData`, tensor symmetry, and `JOpSub n 1 le_rfl (unnormFourier f ζ) = 0`
  (dividing by `‖spatialPart ζ‖^2 - (ζ 0)^2 > 0`).
- `reconstructTwo`: global Paley–Wiener + Fourier-inversion reconstruction of `f`, with
  `reconstructTwo_eq_of_eqOn_sphereBall` and `rec_1_literal_false`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18450

open MeasureTheory Set
open scoped InnerProductSpace Topology

section SphereTangentialCalculus

private noncomputable def sphereGeodesic {n : ℕ} (ω v : SpaceVec n) (t : ℝ) : SpaceVec n :=
  (Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2))⁻¹ • (ω + t • v)

private lemma sphereGeodesic_zero {n : ℕ} (ω v : SpaceVec n) :
    sphereGeodesic ω v 0 = ω := by
  simp [sphereGeodesic]

private lemma norm_sphereGeodesic {n : ℕ} {ω v : SpaceVec n} (hω : ‖ω‖ = 1)
    (hv : ⟪ω, v⟫_ℝ = 0) (t : ℝ) : ‖sphereGeodesic ω v t‖ = 1 := by
  let u := 1 + t ^ 2 * ‖v‖ ^ 2
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hsq : ‖ω + t • v‖ ^ 2 = u := by
    rw [norm_add_sq_real, inner_smul_right, hv, mul_zero, mul_zero, add_zero, hω, one_pow,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnorm : ‖ω + t • v‖ = Real.sqrt u := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  dsimp only [sphereGeodesic]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, hnorm, abs_of_pos (Real.sqrt_pos.mpr hu_pos),
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hu_pos).ne']

private lemma hasDerivAt_sphereGeodesic {n : ℕ} (ω v : SpaceVec n) :
    HasDerivAt (sphereGeodesic ω v) v 0 := by
  let u : ℝ → ℝ := fun t ↦ 1 + t ^ 2 * ‖v‖ ^ 2
  have hu_pos : 0 < u 0 := by dsimp only [u]; norm_num
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (0 : ℝ)) 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hu_deriv : HasDerivAt u 0 0 := by
    simpa [u] using (hsq.mul_const (‖v‖ ^ 2)).const_add 1
  have hsqrt_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (u t)) 0 0 := by
    simpa using hu_deriv.sqrt hu_pos.ne'
  have hinv_deriv : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (u t))⁻¹) 0 0 := by
    convert hsqrt_deriv.inv (Real.sqrt_pos.mpr hu_pos).ne' using 1; simp
  have hvec_deriv : HasDerivAt (fun t : ℝ ↦ ω + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ω
  change HasDerivAt (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2))⁻¹ • (ω + t • v)) v 0
  convert hinv_deriv.smul hvec_deriv using 1
  simp [u]

private lemma sphereGeodesic_eventually_mem_sphereBall {n : ℕ} {ω₀ ω v : SpaceVec n} {δ : ℝ}
    (hω : ω ∈ sphereBall ω₀ δ) (hv : ⟪ω, v⟫_ℝ = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, sphereGeodesic ω v t ∈ sphereBall ω₀ δ := by
  obtain ⟨hω_norm, hω_dist⟩ := (mem_sphereBall_iff ω₀ δ ω).mp hω
  have hcont : ContinuousAt (sphereGeodesic ω v) 0 :=
    (hasDerivAt_sphereGeodesic ω v).continuousAt
  have hlt : ‖sphereGeodesic ω v 0 - ω₀‖ < δ := by rwa [sphereGeodesic_zero]
  filter_upwards [(hcont.sub continuousAt_const).norm.eventually_lt continuousAt_const hlt]
    with t ht
  exact (mem_sphereBall_iff ω₀ δ _).mpr ⟨norm_sphereGeodesic hω_norm hv t, ht⟩

/-- Intrinsic tangential derivative along the spherical arc `(1 + t^2 ‖v‖^2)^{-1/2} (ω + t v)`
at `t = 0`. Depends only on values of `F` on `sphereBall ω₀ δ` when `ω ∈ sphereBall ω₀ δ` and
`⟪ω, v⟫ = 0`. -/
def sphereTangDeriv {n : ℕ} (F : SpaceVec n → ℂ) (ω v : SpaceVec n) : ℂ :=
  deriv (fun t : ℝ ↦ F (sphereGeodesic ω v t)) 0

/-- Function-level unfolding of `sphereTangDeriv`. -/
lemma sphereTangDeriv_def {n : ℕ} (F : SpaceVec n → ℂ) (ω v : SpaceVec n) :
    sphereTangDeriv F ω v =
      deriv (fun t : ℝ ↦ F ((Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2))⁻¹ • (ω + t • v))) 0 := by rfl

/-- `i`-th coordinate of the intrinsic spherical tangential gradient
`sphereTangGrad F ω i := sphereTangDeriv F ω (e_i - ω_i • ω)`. -/
def sphereTangGrad {n : ℕ} (F : SpaceVec n → ℂ) (ω : SpaceVec n) (i : Fin n) : ℂ :=
  sphereTangDeriv F ω (EuclideanSpace.single i (1 : ℝ) - ω i • ω)

/-- Function-level unfolding of `sphereTangGrad`. -/
lemma sphereTangGrad_def {n : ℕ} (F : SpaceVec n → ℂ) (ω : SpaceVec n) :
    sphereTangGrad F ω = fun i ↦ sphereTangDeriv F ω (EuclideanSpace.single i (1 : ℝ) - ω i • ω) :=
  by rfl

@[simp]
theorem sphereTangGrad_apply {n : ℕ} (F : SpaceVec n → ℂ) (ω : SpaceVec n) (i : Fin n) :
    sphereTangGrad F ω i =
      sphereTangDeriv F ω (EuclideanSpace.single i (1 : ℝ) - ω i • ω) := by rfl

private lemma inner_proj_single_eq_zero {n : ℕ} {ω : SpaceVec n} (hω : ‖ω‖ = 1) (i : Fin n) :
    ⟪ω, EuclideanSpace.single i (1 : ℝ) - ω i • ω⟫_ℝ = 0 := by
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hω, one_pow, mul_one,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, sub_self]

theorem sphereTangDeriv_eq_of_eqOn_sphereBall {n : ℕ} {F₁ F₂ : SpaceVec n → ℂ}
    {ω₀ ω v : SpaceVec n} {δ : ℝ} (hω : ω ∈ sphereBall ω₀ δ) (hv : ⟪ω, v⟫_ℝ = 0)
    (heq : ∀ ω' ∈ sphereBall ω₀ δ, F₁ ω' = F₂ ω') :
    sphereTangDeriv F₁ ω v = sphereTangDeriv F₂ ω v := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [sphereGeodesic_eventually_mem_sphereBall hω hv] with t ht
  exact heq _ ht

theorem sphereTangGrad_eq_of_eqOn_sphereBall {n : ℕ} {F₁ F₂ : SpaceVec n → ℂ}
    {ω₀ ω : SpaceVec n} {δ : ℝ} (hω : ω ∈ sphereBall ω₀ δ)
    (heq : ∀ ω' ∈ sphereBall ω₀ δ, F₁ ω' = F₂ ω') (i : Fin n) :
    sphereTangGrad F₁ ω i = sphereTangGrad F₂ ω i :=
  sphereTangDeriv_eq_of_eqOn_sphereBall hω
    (inner_proj_single_eq_zero ((mem_sphereBall_iff ω₀ δ ω).mp hω).1 i) heq

theorem sphereTangDeriv_eq_fderiv {n : ℕ} {F : SpaceVec n → ℂ} {ω v : SpaceVec n}
    (hF : DifferentiableAt ℝ F ω) :
    sphereTangDeriv F ω v = fderiv ℝ F ω v := by
  have h1 : HasFDerivAt F (fderiv ℝ F ω) (sphereGeodesic ω v 0) := by
    rw [sphereGeodesic_zero]; exact hF.hasFDerivAt
  exact (h1.comp_hasDerivAt 0 (hasDerivAt_sphereGeodesic ω v)).deriv

theorem sphereTangGrad_eq_tangGradSphere {n : ℕ} {F : SpaceVec n → ℂ} {ω : SpaceVec n}
    (hF : DifferentiableAt ℝ F ω) (i : Fin n) :
    sphereTangGrad F ω i = tangGradSphere F ω i := by
  rw [sphereTangGrad_apply, tangGradSphere_eq_fderiv_proj,
    sphereTangDeriv_eq_fderiv hF]

theorem sphereTangGrad_eq_of_eqOn_sphere {n : ℕ} {F₁ F₂ : SpaceVec n → ℂ} {ω : SpaceVec n}
    (hω : ‖ω‖ = 1) (heq : ∀ ω' : SpaceVec n, ‖ω'‖ = 1 → F₁ ω' = F₂ ω') (i : Fin n) :
    sphereTangGrad F₁ ω i = sphereTangGrad F₂ ω i := by
  refine Filter.EventuallyEq.deriv_eq (Filter.Eventually.of_forall fun t ↦ ?_)
  exact heq _ (norm_sphereGeodesic hω (inner_proj_single_eq_zero hω i) t)

end SphereTangentialCalculus

section SecondOrderSliceRecovery

private lemma contDiff_fderiv_mlrt_spacetime {n m : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) (tx v : Spacetime n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ω : SpaceVec n ↦ fderiv ℝ (fun y ↦ mlrt c m k f y ω) tx v) := by
  let H : Spacetime n × SpaceVec n → ℂ := fun p ↦ mlrt c m k f p.1 p.2
  have hH : ContDiff ℝ (⊤ : ℕ∞) H := contDiff_mlrt hc k hf
  have hderiv : ContDiff ℝ (⊤ : ℕ∞) (fun p : Spacetime n × SpaceVec n ↦ fderiv ℝ H p) :=
    hH.fderiv_right (by simp)
  have heq : (fun ω : SpaceVec n ↦ fderiv ℝ (fun y ↦ mlrt c m k f y ω) tx v) =
      fun ω ↦ (ContinuousLinearMap.apply ℝ ℂ (v, 0)) (fderiv ℝ H (tx, ω)) := by
    ext ω
    have hpair : HasFDerivAt (fun y : Spacetime n ↦ (y, ω))
        ((ContinuousLinearMap.id ℝ (Spacetime n)).prod 0) tx :=
      (hasFDerivAt_id (𝕜 := ℝ) tx).prodMk (hasFDerivAt_const (𝕜 := ℝ) ω tx)
    have hcomp := (hH.differentiable (by simp) (tx, ω)).hasFDerivAt.comp tx hpair
    rw [show (fun y : Spacetime n ↦ mlrt c m k f y ω) = H ∘ fun y ↦ (y, ω) from rfl,
      hcomp.fderiv]
    simp
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℂ (v, (0 : SpaceVec n))).contDiff.comp
    (hderiv.comp (contDiff_const.prodMk contDiff_id))

private lemma contDiff_tangGradSphere_mlrt {n m : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) (tx : Spacetime n) (i : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun ω : SpaceVec n ↦ tangGradSphere (fun ω' ↦ mlrt c m k f tx ω') ω i) := by
  let F : SpaceVec n → ℂ := fun ω' ↦ mlrt c m k f tx ω'
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_mlrt_dir hc k hf tx
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hpd : ∀ p : Fin n, ContDiff ℝ (⊤ : ℕ∞) (fun ω ↦ fderiv ℝ F ω (EuclideanSpace.single p 1)) :=
    fun p ↦ (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single p (1 : ℝ))).contDiff.comp hd
  have hcoord : ∀ j : Fin n, ContDiff ℝ (⊤ : ℕ∞) (fun ω : SpaceVec n ↦ (ω j : ℂ)) :=
    fun j ↦ Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj j : SpaceVec n →L[ℝ] ℝ).contDiff
  simp only [tangGradSphere_def]
  exact (hpd i).sub ((hcoord i).mul (ContDiff.sum fun j _ ↦ (hcoord j).mul (hpd j)))

/-- Data-only remainder functional `K_k(M_k, M_{k+1}, tx, ω, i)` corresponding to
`mlrt 1 1 k (slice_{i+1} f) + ω_i mlrt 1 1 k (slice_0 f)` (with the sign of `ω_i M_k` repaired
from `\Psi_1^{(0),(i)}` at `main_mlrt_final.tex:1009`). -/
def twoTensorRemData {n : ℕ} (M0 M1 : Spacetime n → SpaceVec n → ℂ)
    (tx : Spacetime n) (ω : SpaceVec n) (i : Fin n) : ℂ :=
  (ω i : ℂ) * M0 tx ω +
    (1 / 2 : ℂ) * sphereTangGrad (fun ω' ↦ M0 tx ω') ω i -
    (1 / 2 : ℂ) * (fderiv ℝ (fun y ↦ M1 y ω) tx (EuclideanSpace.single (Fin.succ i) 1) -
      (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
        fderiv ℝ (fun y ↦ M1 y ω) tx (EuclideanSpace.single (Fin.succ j) 1))

private def twoTensorRemSmooth {n : ℕ} (M0 M1 : Spacetime n → SpaceVec n → ℂ)
    (tx : Spacetime n) (ω : SpaceVec n) (i : Fin n) : ℂ :=
  (ω i : ℂ) * M0 tx ω +
    (1 / 2 : ℂ) * tangGradSphere (fun ω' ↦ M0 tx ω') ω i -
    (1 / 2 : ℂ) * (fderiv ℝ (fun y ↦ M1 y ω) tx (EuclideanSpace.single (Fin.succ i) 1) -
      (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
        fderiv ℝ (fun y ↦ M1 y ω) tx (EuclideanSpace.single (Fin.succ j) 1))

private lemma twoTensorRemData_eq_smooth {n : ℕ} {M0 M1 : Spacetime n → SpaceVec n → ℂ}
    {tx : Spacetime n} {ω : SpaceVec n} (hM0 : DifferentiableAt ℝ (fun ω' ↦ M0 tx ω') ω)
    (i : Fin n) :
    twoTensorRemData M0 M1 tx ω i = twoTensorRemSmooth M0 M1 tx ω i := by
  simp only [twoTensorRemData, twoTensorRemSmooth, sphereTangGrad_eq_tangGradSphere hM0]

private lemma contDiff_twoTensorRemSmooth {n : ℕ} {k : ℕ}
    {f : Spacetime n → (Spacetime n) [×2]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n 2 f) (tx : Spacetime n) (i : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ω : SpaceVec n ↦
      twoTensorRemSmooth (mlrt 1 2 k f) (mlrt 1 2 (k + 1) f) tx ω i) := by
  have hcoord : ∀ j : Fin n, ContDiff ℝ (⊤ : ℕ∞) (fun ω : SpaceVec n ↦ (ω j : ℂ)) :=
    fun j ↦ Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj j : SpaceVec n →L[ℝ] ℝ).contDiff
  have hm0 := contDiff_mlrt_dir zero_lt_one k hf tx
  have htg := contDiff_tangGradSphere_mlrt zero_lt_one k hf tx i
  have hfd : ∀ p : Fin n, ContDiff ℝ (⊤ : ℕ∞) (fun ω : SpaceVec n ↦
      fderiv ℝ (fun y ↦ mlrt 1 2 (k + 1) f y ω) tx (EuclideanSpace.single (Fin.succ p) 1)) :=
    fun p ↦ contDiff_fderiv_mlrt_spacetime zero_lt_one (k + 1) hf tx _
  dsimp only [twoTensorRemSmooth]
  exact ((hcoord i).mul hm0).add (contDiff_const.mul htg) |>.sub
    (contDiff_const.mul ((hfd i).sub ((hcoord i).mul (ContDiff.sum fun j _ ↦
      (hcoord j).mul (hfd j)))))

private lemma twoTensorRemData_eq_of_eqOn_sphereBall {n : ℕ} {ω₀ ω : SpaceVec n} {δ : ℝ}
    (hω : ω ∈ sphereBall ω₀ δ) {M0 M0' M1 M1' : Spacetime n → SpaceVec n → ℂ}
    (heq0 : ∀ y, ∀ ω' ∈ sphereBall ω₀ δ, M0 y ω' = M0' y ω')
    (heq1 : ∀ y, ∀ ω' ∈ sphereBall ω₀ δ, M1 y ω' = M1' y ω') (tx : Spacetime n) (i : Fin n) :
    twoTensorRemData M0 M1 tx ω i = twoTensorRemData M0' M1' tx ω i := by
  have hm0 : M0 tx ω = M0' tx ω := heq0 tx ω hω
  have hm1 : (fun y ↦ M1 y ω) = fun y ↦ M1' y ω := funext fun y ↦ heq1 y ω hω
  have htg : sphereTangGrad (fun ω' ↦ M0 tx ω') ω i = sphereTangGrad (fun ω' ↦ M0' tx ω') ω i :=
    sphereTangGrad_eq_of_eqOn_sphereBall hω (fun ω' hω' ↦ heq0 tx ω' hω') i
  simp only [twoTensorRemData, hm0, htg, hm1]

theorem twoTensorRemData_mlrt_eq {n : ℕ} {f : Spacetime n → (Spacetime n) [×2]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n 2 f) (k : ℕ) (tx : Spacetime n) (ω : SpaceVec n)
    (i : Fin n) :
    mlrt 1 1 k (fun y ↦ tensorSlice (f y) (Fin.succ i)) tx ω =
      -(ω i : ℂ) * mlrt 1 1 k (fun y ↦ tensorSlice (f y) 0) tx ω +
        twoTensorRemData (mlrt 1 2 k f) (mlrt 1 2 (k + 1) f) tx ω i := by
  have h1 := mlrt_slice_eq_neg_zero_slice_add_rem zero_lt_one k hf tx ω i
  simp only [Nat.cast_one, one_add_one_eq_two, Complex.ofReal_one] at h1
  rw [twoTensorRemData_eq_smooth (differentiable_mlrt_dir zero_lt_one k hf tx ω) i]
  dsimp only [twoTensorRemSmooth]
  have hc2 : (2 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hc2
  rw [h1]
  ring

/-- Data-only reconstruction of `mlrt 1 1 0 (fun y ↦ tensorSlice (f y) 0) tx ω` from
`M0, M1, M2` on `sphereBall ω₀ δ`. -/
def reconTwoSlice0 (n : ℕ) (M0 M1 M2 : Spacetime n → SpaceVec n → ℂ)
    (tx : Spacetime n) (ω : SpaceVec n) : ℂ :=
  ((n + 1 : ℂ))⁻¹ *
    (M0 tx ω +
      ∑ i : Fin n, sphereTangGrad (fun ω' ↦ twoTensorRemData M0 M1 tx ω' i) ω i -
      ∑ i : Fin n,
        (fderiv ℝ (fun y ↦ twoTensorRemData M1 M2 y ω i) tx (EuclideanSpace.single (Fin.succ i) 1) -
          (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
            fderiv ℝ (fun y ↦ twoTensorRemData M1 M2 y ω i) tx
              (EuclideanSpace.single (Fin.succ j) 1)))

/-- Data-only reconstruction of `mlrt 1 1 0 (fun y ↦ tensorSlice (f y) p) tx ω` for all
`p : Fin (n + 1)`. -/
def reconTwoSlice (n : ℕ) (M0 M1 M2 : Spacetime n → SpaceVec n → ℂ) (p : Fin (n + 1))
    (tx : Spacetime n) (ω : SpaceVec n) : ℂ :=
  Fin.cases (reconTwoSlice0 n M0 M1 M2 tx ω)
    (fun i ↦ -(ω i : ℂ) * reconTwoSlice0 n M0 M1 M2 tx ω + twoTensorRemData M0 M1 tx ω i) p

theorem reconTwoSlice_eq_of_eqOn_sphereBall {n : ℕ} {ω₀ ω : SpaceVec n} {δ : ℝ}
    (hω : ω ∈ sphereBall ω₀ δ) {M0 M0' M1 M1' M2 M2' : Spacetime n → SpaceVec n → ℂ}
    (heq0 : ∀ y, ∀ ω' ∈ sphereBall ω₀ δ, M0 y ω' = M0' y ω')
    (heq1 : ∀ y, ∀ ω' ∈ sphereBall ω₀ δ, M1 y ω' = M1' y ω')
    (heq2 : ∀ y, ∀ ω' ∈ sphereBall ω₀ δ, M2 y ω' = M2' y ω')
    (p : Fin (n + 1)) (tx : Spacetime n) :
    reconTwoSlice n M0 M1 M2 p tx ω = reconTwoSlice n M0' M1' M2' p tx ω := by
  have hrem0 : ∀ y, ∀ ω' ∈ sphereBall ω₀ δ, ∀ i : Fin n,
      twoTensorRemData M0 M1 y ω' i = twoTensorRemData M0' M1' y ω' i :=
    fun y ω' hω' i ↦ twoTensorRemData_eq_of_eqOn_sphereBall hω' heq0 heq1 y i
  have hrem1 : ∀ y, ∀ i : Fin n,
      twoTensorRemData M1 M2 y ω i = twoTensorRemData M1' M2' y ω i :=
    fun y i ↦ twoTensorRemData_eq_of_eqOn_sphereBall hω heq1 heq2 y i
  have hs0 : reconTwoSlice0 n M0 M1 M2 tx ω = reconTwoSlice0 n M0' M1' M2' tx ω := by
    dsimp only [reconTwoSlice0]
    rw [heq0 tx ω hω]
    have h1 : ∀ i : Fin n,
        sphereTangGrad (fun ω' ↦ twoTensorRemData M0 M1 tx ω' i) ω i =
        sphereTangGrad (fun ω' ↦ twoTensorRemData M0' M1' tx ω' i) ω i := fun i ↦
      sphereTangGrad_eq_of_eqOn_sphereBall hω (fun ω' hω' ↦ hrem0 tx ω' hω' i) i
    have h2 : ∀ i : Fin n,
        (fun y ↦ twoTensorRemData M1 M2 y ω i) = fun y ↦ twoTensorRemData M1' M2' y ω i :=
      fun i ↦ funext fun y ↦ hrem1 y i
    simp_rw [h1, h2]
  refine Fin.cases hs0 (fun i ↦ ?_) p
  simp only [reconTwoSlice, Fin.cases_succ, hs0, hrem0 tx ω hω i]

private lemma sum_sq_norm_one_c {n : ℕ} {ω : SpaceVec n} (hω : ‖ω‖ = 1) :
    ∑ i : Fin n, (ω i : ℂ) ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq ω
  rw [hω, one_pow] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  exact_mod_cast h.symm

private lemma sum_coord_tang_cancel_two {n : ℕ} {ω : SpaceVec n} (hω : ‖ω‖ = 1) (V : Fin n → ℂ) :
    ∑ i : Fin n, (ω i : ℂ) * (V i - (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) * V j) = 0 := by
  have hsq := sum_sq_norm_one_c hω
  have h1 : (∑ i : Fin n, (ω i : ℂ) ^ 2) * ∑ j : Fin n, (ω j : ℂ) * V j =
      ∑ i : Fin n, (ω i : ℂ) ^ 2 * ∑ j : Fin n, (ω j : ℂ) * V j := Finset.sum_mul _ _ _
  have h2 : ∑ i : Fin n, (ω i : ℂ) * (V i - (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) * V j) =
      ∑ i : Fin n, (ω i : ℂ) * V i -
        (∑ i : Fin n, (ω i : ℂ) ^ 2) * ∑ j : Fin n, (ω j : ℂ) * V j := by
    rw [h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h2, hsq, one_mul, sub_self]

private lemma tangGradSphere_add {n : ℕ} {F G : SpaceVec n → ℂ} {ω : SpaceVec n}
    (hF : DifferentiableAt ℝ F ω) (hG : DifferentiableAt ℝ G ω) (i : Fin n) :
    tangGradSphere (fun ω' ↦ F ω' + G ω') ω i =
      tangGradSphere F ω i + tangGradSphere G ω i := by
  simp only [tangGradSphere_apply, fderiv_fun_add hF hG, add_apply, mul_add,
    Finset.sum_add_distrib]
  ring

private lemma tangGradSphere_neg_coord_mul {n : ℕ} (G : SpaceVec n → ℂ) {ω : SpaceVec n}
    (hG : DifferentiableAt ℝ G ω) (i : Fin n) :
    tangGradSphere (fun ω' ↦ -(ω' i : ℂ) * G ω') ω i =
      -((1 - (ω i : ℂ) ^ 2)) * G ω - (ω i : ℂ) * tangGradSphere G ω i := by
  let L_i : SpaceVec n →L[ℝ] ℂ :=
    ((-1 : ℝ) : ℝ) • (Complex.ofRealCLM.comp (EuclideanSpace.proj i : SpaceVec n →L[ℝ] ℝ))
  have hL_eq : ∀ ω' : SpaceVec n, -(ω' i : ℂ) = L_i ω' := fun ω' ↦ by
    simp [L_i, PiLp.proj_apply]
  have hmul : HasFDerivAt (fun ω' ↦ -(ω' i : ℂ) * G ω') (L_i ω • fderiv ℝ G ω + G ω • L_i) ω :=
    (L_i.hasFDerivAt.mul hG.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ω' ↦ by simp [hL_eq])
  have hpd : ∀ p : Fin n,
      fderiv ℝ (fun ω' ↦ -(ω' i : ℂ) * G ω') ω (EuclideanSpace.single p (1 : ℝ)) =
      (if p = i then (-1 : ℂ) else 0) * G ω -
        (ω i : ℂ) * fderiv ℝ G ω (EuclideanSpace.single p (1 : ℝ)) := fun p ↦ by
    rw [hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, L_i, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, PiLp.proj_apply, PiLp.single_apply, Complex.real_smul]
    by_cases hp : p = i
    · subst hp; simp; ring
    · simp [hp, Ne.symm hp]
  rw [tangGradSphere_apply, tangGradSphere_apply]
  simp_rw [hpd]
  have hsum_delta : (∑ j : Fin n, (ω j : ℂ) *
      ((if j = i then (-1 : ℂ) else 0) * G ω -
        (ω i : ℂ) * fderiv ℝ G ω (EuclideanSpace.single j (1 : ℝ)))) =
      -(ω i : ℂ) * G ω -
        (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) * fderiv ℝ G ω (EuclideanSpace.single j (1 : ℝ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_delta]; simp only [↓reduceIte]; ring

theorem reconTwoSlice_mlrt_eq {n : ℕ}
    {f : Spacetime n → (Spacetime n) [×2]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n 2 f)
    (hJ : ∀ tx : Spacetime n, JOpSub n 1 le_rfl (f tx) = 0)
    (p : Fin (n + 1)) (tx : Spacetime n) {ω : SpaceVec n} (hω : ‖ω‖ = 1) :
    reconTwoSlice n (mlrt 1 2 0 f) (mlrt 1 2 1 f) (mlrt 1 2 2 f) p tx ω =
      mlrt 1 1 0 (fun y ↦ tensorSlice (f y) p) tx ω := by
  let g : Fin (n + 1) → Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ :=
    fun q y ↦ tensorSlice (f y) q
  have hg : ∀ q, IsSmoothCompactSymTensor n 1 (g q) := fun q ↦ hf.tensorSlice q
  let G0 : SpaceVec n → ℂ := fun ω' ↦ mlrt 1 1 0 (g 0) tx ω'
  have hG0_diff : DifferentiableAt ℝ G0 ω := differentiable_mlrt_dir zero_lt_one 0 (hg 0) tx ω
  let K0s : Fin n → SpaceVec n → ℂ :=
    fun i ω' ↦ twoTensorRemSmooth (mlrt 1 2 0 f) (mlrt 1 2 1 f) tx ω' i
  have hK0s_diff : ∀ i : Fin n, DifferentiableAt ℝ (K0s i) ω := fun i ↦
    (contDiff_twoTensorRemSmooth hf tx i).differentiable (by simp) ω
  have hK0_tg : ∀ i : Fin n,
      sphereTangGrad (fun ω' ↦ twoTensorRemData (mlrt 1 2 0 f) (mlrt 1 2 1 f) tx ω' i) ω i =
      tangGradSphere (K0s i) ω i := fun i ↦ by
    rw [sphereTangGrad_eq_of_eqOn_sphere hω fun ω' _ ↦
        twoTensorRemData_eq_smooth (differentiable_mlrt_dir zero_lt_one 0 hf tx ω') i,
      sphereTangGrad_eq_tangGradSphere (hK0s_diff i)]
  have hslice_smooth : ∀ i : Fin n, ∀ ω' : SpaceVec n,
      mlrt 1 1 0 (g (Fin.succ i)) tx ω' = -(ω' i : ℂ) * G0 ω' + K0s i ω' := fun i ω' ↦ by
    rw [twoTensorRemData_mlrt_eq hf 0 tx ω' i,
      twoTensorRemData_eq_smooth (differentiable_mlrt_dir zero_lt_one 0 hf tx ω') i]
  have hlhs_i : ∀ i : Fin n,
      tangGradSphere (fun ω' ↦ mlrt 1 1 0 (g (Fin.succ i)) tx ω') ω i =
      mlrt 1 0 0 (fun y ↦ tensorSlice (g (Fin.succ i) y) (Fin.succ i)) tx ω -
        (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
          mlrt 1 0 0 (fun y ↦ tensorSlice (g (Fin.succ i) y) (Fin.succ j)) tx ω +
        (fderiv ℝ (fun y ↦ twoTensorRemData (mlrt 1 2 1 f) (mlrt 1 2 2 f) y ω i) tx
            (EuclideanSpace.single (Fin.succ i) 1) -
          (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
            fderiv ℝ (fun y ↦ twoTensorRemData (mlrt 1 2 1 f) (mlrt 1 2 2 f) y ω i) tx
              (EuclideanSpace.single (Fin.succ j) 1)) -
        (ω i : ℂ) * (fderiv ℝ (fun y ↦ mlrt 1 1 1 (g 0) y ω) tx
            (EuclideanSpace.single (Fin.succ i) 1) -
          (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
            fderiv ℝ (fun y ↦ mlrt 1 1 1 (g 0) y ω) tx
              (EuclideanSpace.single (Fin.succ j) 1)) := fun i ↦ by
    have hrank : ∀ q : Fin n,
        fderiv ℝ (fun ω' ↦ mlrt 1 1 0 (g (Fin.succ i)) tx ω') ω (EuclideanSpace.single q 1) =
        mlrt 1 0 0 (fun y ↦ tensorSlice (g (Fin.succ i) y) (Fin.succ q)) tx ω +
          fderiv ℝ (fun y ↦ mlrt 1 1 1 (g (Fin.succ i)) y ω) tx
            (EuclideanSpace.single (Fin.succ q) 1) := fun q ↦ by
      have hr := mlrt_rank_reducer zero_lt_one 0 (hg (Fin.succ i)) q tx ω
      simp only [Nat.cast_zero, zero_add, one_mul] at hr
      rw [hr]; ring
    have hfun1 : (fun y ↦ mlrt 1 1 1 (g (Fin.succ i)) y ω) =
        fun y ↦ -(ω i : ℂ) * mlrt 1 1 1 (g 0) y ω +
          twoTensorRemData (mlrt 1 2 1 f) (mlrt 1 2 2 f) y ω i :=
      funext fun y ↦ twoTensorRemData_mlrt_eq hf 1 y ω i
    have hdiff_pos : DifferentiableAt ℝ (fun y ↦ (ω i : ℂ) * mlrt 1 1 1 (g 0) y ω) tx :=
      (differentiable_mlrt_spacetime zero_lt_one 1 (hg 0) ω tx).const_mul _
    have hdiff_k1 : DifferentiableAt ℝ (fun y ↦ -(ω i : ℂ) * mlrt 1 1 1 (g 0) y ω) tx :=
      (differentiable_mlrt_spacetime zero_lt_one 1 (hg 0) ω tx).const_mul _
    have hdiff_rem : DifferentiableAt ℝ
        (fun y ↦ twoTensorRemData (mlrt 1 2 1 f) (mlrt 1 2 2 f) y ω i) tx := by
      have heq : (fun y ↦ twoTensorRemData (mlrt 1 2 1 f) (mlrt 1 2 2 f) y ω i) =
          fun y ↦ mlrt 1 1 1 (g (Fin.succ i)) y ω + (ω i : ℂ) * mlrt 1 1 1 (g 0) y ω := by
        ext y; rw [congrFun hfun1 y]; ring
      rw [heq]
      exact (differentiable_mlrt_spacetime zero_lt_one 1 (hg (Fin.succ i)) ω tx).add hdiff_pos
    have hfd_k1 : ∀ q : Fin n,
        fderiv ℝ (fun y ↦ mlrt 1 1 1 (g (Fin.succ i)) y ω) tx
          (EuclideanSpace.single (Fin.succ q) 1) =
        -(ω i : ℂ) * fderiv ℝ (fun y ↦ mlrt 1 1 1 (g 0) y ω) tx
            (EuclideanSpace.single (Fin.succ q) 1) +
          fderiv ℝ (fun y ↦ twoTensorRemData (mlrt 1 2 1 f) (mlrt 1 2 2 f) y ω i) tx
            (EuclideanSpace.single (Fin.succ q) 1) := fun q ↦ by
      rw [hfun1, fderiv_fun_add hdiff_k1 hdiff_rem, add_apply,
        ← dirDeriv_apply, dirDeriv_const_mul _ _ _ tx
          (differentiable_mlrt_spacetime zero_lt_one 1 (hg 0) ω tx), dirDeriv_apply]
    rw [tangGradSphere_apply]
    simp_rw [hrank, hfd_k1, mul_add, Finset.sum_add_distrib]
    have hpull : (∑ j : Fin n, (ω j : ℂ) * (-(ω i : ℂ) *
        fderiv ℝ (fun y ↦ mlrt 1 1 1 (g 0) y ω) tx (EuclideanSpace.single (Fin.succ j) 1))) =
        -(ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
          fderiv ℝ (fun y ↦ mlrt 1 1 1 (g 0) y ω) tx (EuclideanSpace.single (Fin.succ j) 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpull]; ring
  have hrhs_i : ∀ i : Fin n,
      tangGradSphere (fun ω' ↦ mlrt 1 1 0 (g (Fin.succ i)) tx ω') ω i =
      -((1 - (ω i : ℂ) ^ 2)) * G0 ω - (ω i : ℂ) * tangGradSphere G0 ω i +
        tangGradSphere (K0s i) ω i := fun i ↦ by
    have hfun : (fun ω' ↦ mlrt 1 1 0 (g (Fin.succ i)) tx ω') =
        fun ω' ↦ -(ω' i : ℂ) * G0 ω' + K0s i ω' := funext (hslice_smooth i)
    have hdiff_mul : DifferentiableAt ℝ (fun ω' ↦ -(ω' i : ℂ) * G0 ω') ω :=
      ((Complex.ofRealCLM.comp
        (EuclideanSpace.proj i : SpaceVec n →L[ℝ] ℝ)).differentiableAt.neg).mul hG0_diff
    rw [hfun, tangGradSphere_add hdiff_mul (hK0s_diff i) i,
      tangGradSphere_neg_coord_mul G0 hG0_diff i]
  have hsum_eq := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = Finset.univ)
    fun i _ ↦ (hlhs_i i).symm.trans (hrhs_i i)
  have htrace : (∑ i : Fin n, mlrt 1 0 0 (fun y ↦ tensorSlice (g (Fin.succ i) y) (Fin.succ i))
      tx ω) = mlrt 1 0 0 (fun y ↦ tensorSlice (g 0 y) 0) tx ω := by
    have hpt : ∀ y : Spacetime n,
        ∑ i : Fin n, tensorSlice (g (Fin.succ i) y) (Fin.succ i) (fun _ ↦ lightDir 1 ω) =
        tensorSlice (g 0 y) 0 (fun _ ↦ lightDir 1 ω) := fun y ↦ by
      have hJy := congrFun (congrArg tensorComp (hJ y)) ![]
      rw [tensorComp_zero, Pi.zero_apply, JOpSub_add_two, JOp_tensorComp_apply] at hJy
      simp only [Complex.ofReal_one, one_pow, neg_one_mul] at hJy
      have hterm : ∀ q : Fin (n + 1),
          tensorComp (f y) (Fin.snoc (Fin.snoc ![] q) q) =
          tensorSlice (g q y) q (fun _ ↦ lightDir 1 ω) := fun q ↦ by
        rw [tensorSlice_apply, tensorSlice_apply, tensorComp_apply]
        refine congrArg (f y) (funext fun j ↦ by fin_cases j <;> rfl)
      simp_rw [hterm] at hJy
      exact eq_of_sub_eq_zero (by linear_combination hJy)
    simp_rw [mlrt_apply]
    rw [← integral_finsetSum _ fun i _ ↦
      integrable_mlrt_integrand zero_lt_one 0 ((hg (Fin.succ i)).tensorSlice (Fin.succ i)) tx ω]
    congr 1 with s; simp only [pow_zero, one_mul]; exact hpt (tx + s • lightDir 1 ω)
  have hquad : (∑ i : Fin n, (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
      mlrt 1 0 0 (fun y ↦ tensorSlice (g (Fin.succ i) y) (Fin.succ j)) tx ω) =
      mlrt 1 2 0 f tx ω - 2 * G0 ω + mlrt 1 0 0 (fun y ↦ tensorSlice (g 0 y) 0) tx ω := by
    have h2 : mlrt 1 2 0 f tx ω =
        mlrt 1 0 0 (fun y ↦ tensorSlice (g 0 y) 0) tx ω +
          ∑ j : Fin n, (ω j : ℂ) * mlrt 1 0 0 (fun y ↦ tensorSlice (g 0 y) (Fin.succ j)) tx ω +
          (∑ i : Fin n, (ω i : ℂ) * mlrt 1 0 0 (fun y ↦ tensorSlice (g (Fin.succ i) y) 0) tx ω +
            ∑ i : Fin n, (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
              mlrt 1 0 0 (fun y ↦ tensorSlice (g (Fin.succ i) y) (Fin.succ j)) tx ω) := by
      rw [mlrt_succ_eq_linear_slices zero_lt_one 0 hf tx ω, Complex.ofReal_one, one_mul,
        mlrt_succ_eq_linear_slices zero_lt_one 0 (hg 0) tx ω, Complex.ofReal_one, one_mul]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [g]
      rw [mlrt_succ_eq_linear_slices zero_lt_one 0 (hf.tensorSlice (Fin.succ j)) tx ω,
        Complex.ofReal_one, one_mul, mul_add, Finset.mul_sum]
    have hsym0 : ∀ i : Fin n,
        mlrt 1 0 0 (fun y ↦ tensorSlice (g (Fin.succ i) y) 0) tx ω =
        mlrt 1 0 0 (fun y ↦ tensorSlice (g 0 y) (Fin.succ i)) tx ω := fun i ↦ by
      simp_rw [mlrt_apply, g, tensorSlice_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ congrArg ((s : ℂ) ^ 0 * ·) ?_)
      have hsw := (mem_symmetricTensorSpace_iff.mp (hf.sym (tx + s • lightDir 1 ω)))
        (Equiv.swap 0 1)
        ![EuclideanSpace.single (Fin.succ i) (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)]
      have hL : Fin.snoc (Fin.snoc (fun _ : Fin 0 ↦ lightDir 1 ω) (EuclideanSpace.single 0 (1 : ℝ)))
          (EuclideanSpace.single (Fin.succ i) (1 : ℝ)) =
          ![EuclideanSpace.single (Fin.succ i) (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)] ∘
            ⇑(Equiv.swap 0 1) := by
        funext j; fin_cases j <;> rfl
      have hR : Fin.snoc (Fin.snoc (fun _ : Fin 0 ↦ lightDir 1 ω)
            (EuclideanSpace.single (Fin.succ i) (1 : ℝ))) (EuclideanSpace.single 0 (1 : ℝ)) =
          ![EuclideanSpace.single (Fin.succ i) (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)] := by
        funext j; fin_cases j <;> rfl
      rw [hL, hR]
      exact hsw
    have hG0_exp : G0 ω = mlrt 1 0 0 (fun y ↦ tensorSlice (g 0 y) 0) tx ω +
        ∑ j : Fin n, (ω j : ℂ) *
          mlrt 1 0 0 (fun y ↦ tensorSlice (g 0 y) (Fin.succ j)) tx ω := by
      dsimp only [G0]
      rw [mlrt_succ_eq_linear_slices zero_lt_one 0 (hg 0) tx ω, Complex.ofReal_one, one_mul]
    simp_rw [hsym0] at h2
    linear_combination -h2 + 2 * hG0_exp
  have hrhs_simp : (∑ i : Fin n, (-((1 - (ω i : ℂ) ^ 2)) * G0 ω -
      (ω i : ℂ) * tangGradSphere G0 ω i + tangGradSphere (K0s i) ω i)) =
      (1 - (n : ℂ)) * G0 ω + ∑ i : Fin n, tangGradSphere (K0s i) ω i := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      tangGradSphere_inner_eq_zero G0 hω, sub_zero]
    have hc : ∑ i : Fin n, -((1 - (ω i : ℂ) ^ 2)) = 1 - (n : ℂ) := by
      simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_one, sum_sq_norm_one_c hω]; ring
    rw [hc]
  have hkill := sum_coord_tang_cancel_two hω fun j ↦
    fderiv ℝ (fun y ↦ mlrt 1 1 1 (g 0) y ω) tx (EuclideanSpace.single (Fin.succ j) 1)
  have hlhs_simp : (∑ i : Fin n,
      (mlrt 1 0 0 (fun y ↦ tensorSlice (g (Fin.succ i) y) (Fin.succ i)) tx ω -
        (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
          mlrt 1 0 0 (fun y ↦ tensorSlice (g (Fin.succ i) y) (Fin.succ j)) tx ω +
        (fderiv ℝ (fun y ↦ twoTensorRemData (mlrt 1 2 1 f) (mlrt 1 2 2 f) y ω i) tx
            (EuclideanSpace.single (Fin.succ i) 1) -
          (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
            fderiv ℝ (fun y ↦ twoTensorRemData (mlrt 1 2 1 f) (mlrt 1 2 2 f) y ω i) tx
              (EuclideanSpace.single (Fin.succ j) 1)) -
        (ω i : ℂ) * (fderiv ℝ (fun y ↦ mlrt 1 1 1 (g 0) y ω) tx
            (EuclideanSpace.single (Fin.succ i) 1) -
          (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
            fderiv ℝ (fun y ↦ mlrt 1 1 1 (g 0) y ω) tx
              (EuclideanSpace.single (Fin.succ j) 1)))) =
      2 * G0 ω - mlrt 1 2 0 f tx ω +
        ∑ i : Fin n, (fderiv ℝ (fun y ↦ twoTensorRemData (mlrt 1 2 1 f) (mlrt 1 2 2 f) y ω i) tx
            (EuclideanSpace.single (Fin.succ i) 1) -
          (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
            fderiv ℝ (fun y ↦ twoTensorRemData (mlrt 1 2 1 f) (mlrt 1 2 2 f) y ω i) tx
              (EuclideanSpace.single (Fin.succ j) 1)) := by
    rw [Finset.sum_sub_distrib, hkill, sub_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      htrace, hquad]
    ring
  rw [hlhs_simp, hrhs_simp] at hsum_eq
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hs0 : reconTwoSlice0 n (mlrt 1 2 0 f) (mlrt 1 2 1 f) (mlrt 1 2 2 f) tx ω = G0 ω := by
    dsimp only [reconTwoSlice0]
    simp_rw [hK0_tg]
    rw [show mlrt 1 2 0 f tx ω + ∑ i : Fin n, tangGradSphere (K0s i) ω i -
        ∑ i : Fin n, (fderiv ℝ (fun y ↦ twoTensorRemData (mlrt 1 2 1 f) (mlrt 1 2 2 f) y ω i) tx
            (EuclideanSpace.single (Fin.succ i) 1) -
          (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
            fderiv ℝ (fun y ↦ twoTensorRemData (mlrt 1 2 1 f) (mlrt 1 2 2 f) y ω i) tx
              (EuclideanSpace.single (Fin.succ j) 1)) = ((n : ℂ) + 1) * G0 ω by
      linear_combination -hsum_eq]
    rw [← mul_assoc, inv_mul_cancel₀ hn1, one_mul]
  refine Fin.cases hs0 (fun i ↦ ?_) p
  simp only [reconTwoSlice, Fin.cases_succ, hs0]
  exact (twoTensorRemData_mlrt_eq hf 0 tx ω i).symm

end SecondOrderSliceRecovery

section AlgebraicTwoTensorReconstruction

/-- Symmetric rank-2 bilinear reconstruction kernel
`Q(ζ)(x, y) := ∑ p, y_p P_p(ζ)![x] + (⟪ζ, x⟫ / ‖ζ‖^2) * ∑ q, ζ_q P_q(ζ)![y]` built from the
reconstructed orthogonal projections `P_p(ζ)` of the `p`-th tensor slices. -/
def twoTensorQ {n : ℕ} (P : Fin (n + 1) → (Spacetime n) [×1]→L[ℝ] ℂ) (ζ : Spacetime n) :
    (Spacetime n) [×2]→L[ℝ] ℂ :=
  let P_clm : Fin (n + 1) → Spacetime n →L[ℝ] ℂ := fun q ↦ (P q).toContinuousLinearMap ![0] 0
  have hP_clm : ∀ q y, P_clm q y = P q ![y] := fun q y ↦
    congrArg (P q) (by ext j; fin_cases j; rfl)
  let φ : Spacetime n →L[ℝ] Spacetime n →L[ℝ] ℂ :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            (∑ p : Fin (n + 1), (y p : ℂ) * P p ![x]) +
              ((⟪ζ, x⟫_ℝ : ℂ) / (‖ζ‖ ^ 2 : ℂ)) *
                ∑ q : Fin (n + 1), (ζ q : ℂ) * P q ![y]
          map_add' := fun y₁ y₂ ↦ by
            have hlin : ∀ q : Fin (n + 1), P q ![y₁ + y₂] = P q ![y₁] + P q ![y₂] := fun q ↦ by
              simp_rw [← hP_clm, map_add]
            simp only [PiLp.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib, hlin,
              mul_add]
            ring
          map_smul' := fun r y ↦ by
            have hlin : ∀ q : Fin (n + 1), P q ![r • y] = (r : ℂ) * P q ![y] := fun q ↦ by
              simp_rw [← hP_clm, map_smul, Complex.real_smul]
            simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
              Complex.real_smul, hlin]
            have hs1 : (∑ p : Fin (n + 1), ((r : ℂ) * (y p : ℂ)) * P p ![x]) =
                (r : ℂ) * ∑ p : Fin (n + 1), (y p : ℂ) * P p ![x] := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
            have hs2 : (∑ q : Fin (n + 1), (ζ q : ℂ) * ((r : ℂ) * P q ![y])) =
                (r : ℂ) * ∑ q : Fin (n + 1), (ζ q : ℂ) * P q ![y] := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
            rw [hs1, hs2]; ring
          cont := by
            have hcontP : ∀ q : Fin (n + 1), Continuous fun y : Spacetime n ↦ P q ![y] :=
              fun q ↦ by simp_rw [← hP_clm]; exact (P_clm q).continuous
            fun_prop }
      map_add' := fun x₁ x₂ ↦ by
        ext y
        have hlin : ∀ p : Fin (n + 1), P p ![x₁ + x₂] = P p ![x₁] + P p ![x₂] := fun p ↦ by
          simp_rw [← hP_clm, map_add]
        simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, add_apply, hlin,
          mul_add, Finset.sum_add_distrib, inner_add_right, Complex.ofReal_add, add_div, add_mul]
        ring
      map_smul' := fun r x ↦ by
        ext y
        have hlin : ∀ p : Fin (n + 1), P p ![r • x] = (r : ℂ) * P p ![x] := fun p ↦ by
          simp_rw [← hP_clm, map_smul, Complex.real_smul]
        simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, smul_apply, hlin,
          inner_smul_right, Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul]
        simp_rw [mul_left_comm, ← Finset.mul_sum]
        ring
      cont := by
        refine continuous_clm_apply.mpr fun y ↦ ?_
        dsimp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
        have hcontP : ∀ p : Fin (n + 1), Continuous fun x : Spacetime n ↦ P p ![x] := fun p ↦ by
          simp_rw [← hP_clm]; exact (P_clm p).continuous
        fun_prop }
  (TauCeti.continuousMultilinearCurryFin2 ℝ (Spacetime n) ℂ).symm φ

@[simp]
theorem twoTensorQ_apply {n : ℕ} (P : Fin (n + 1) → (Spacetime n) [×1]→L[ℝ] ℂ)
    (ζ : Spacetime n) (v : Fin 2 → Spacetime n) :
    twoTensorQ P ζ v =
      (∑ p : Fin (n + 1), (v 1 p : ℂ) * P p ![v 0]) +
        ((⟪ζ, v 0⟫_ℝ : ℂ) / (‖ζ‖ ^ 2 : ℂ)) *
          ∑ q : Fin (n + 1), (ζ q : ℂ) * P q ![v 1] :=
  TauCeti.continuousMultilinearCurryFin2_symm_apply ℝ (Spacetime n) ℂ _ v

/-- Rank-2 outer product tensor `ζ ⊗ ζ` sending `(x, y) ↦ ⟪ζ, x⟫ * ⟪ζ, y⟫`. -/
def vecOuter2 {n : ℕ} (ζ : Spacetime n) : (Spacetime n) [×2]→L[ℝ] ℂ :=
  let φ : Spacetime n →L[ℝ] Spacetime n →L[ℝ] ℂ :=
    { toFun := fun x ↦ (⟪ζ, x⟫_ℝ : ℂ) • (Complex.ofRealCLM ∘L innerSL ℝ ζ)
      map_add' := fun x₁ x₂ ↦ by simp [inner_add_right, add_smul]
      map_smul' := fun r x ↦ by
        ext y; simp [inner_smul_right, Complex.real_smul]; ring
      cont := ((Complex.ofRealCLM ∘L innerSL ℝ ζ).continuous.smul continuous_const) }
  (TauCeti.continuousMultilinearCurryFin2 ℝ (Spacetime n) ℂ).symm φ

@[simp]
theorem vecOuter2_apply {n : ℕ} (ζ : Spacetime n) (v : Fin 2 → Spacetime n) :
    vecOuter2 ζ v = (⟪ζ, v 0⟫_ℝ : ℂ) * (⟪ζ, v 1⟫_ℝ : ℂ) := by
  rw [vecOuter2, TauCeti.continuousMultilinearCurryFin2_symm_apply]
  simp

theorem JOpSub_vecOuter2 {n : ℕ} (ζ : Spacetime n) :
    JOpSub n 1 le_rfl (vecOuter2 ζ) ![] =
      ((‖spatialPart ζ‖ ^ 2 - (ζ 0) ^ 2 : ℝ) : ℂ) := by
  rw [JOpSub_add_two, JOp_apply, contractPair_apply]
  have he : ∀ a b : Fin (n + 1),
      vecOuter2 ζ (Fin.snoc (Fin.snoc ![] (EuclideanSpace.single a (1 : ℝ)))
        (EuclideanSpace.single b (1 : ℝ))) = (ζ a : ℂ) * (ζ b : ℂ) := fun a b ↦ by
    rw [vecOuter2_apply]
    simp [EuclideanSpace.inner_single_right]
  have hdiag : ∀ a : Fin (n + 1),
      (∑ b : Fin (n + 1), minkowskiTensor n 1
          ![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)] *
        ((ζ a : ℂ) * (ζ b : ℂ))) =
      (if a = 0 then -1 else 1) * (ζ a : ℂ) ^ 2 := fun a ↦ by
    rw [Finset.sum_eq_single a]
    · simp only [minkowskiTensor_basis]
      cases a using Fin.cases with
      | zero => simp; ring
      | succ k => simp [Fin.succ_ne_zero]; ring
    · intro b _ hb
      refine mul_eq_zero.mpr (Or.inl ?_)
      simp only [minkowskiTensor_basis, ite_eq_right hb.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simp_rw [he, hdiag, Fin.sum_univ_succ]
  simp only [↓reduceIte, Fin.succ_ne_zero, neg_one_mul, one_mul]
  have hsp : ∑ a : Fin n, (ζ a.succ : ℂ) ^ 2 = ((‖spatialPart ζ‖ ^ 2 : ℝ) : ℂ) := by
    have h := EuclideanSpace.norm_sq_eq (spatialPart ζ)
    simp only [Real.norm_eq_abs, sq_abs, spatialPart_apply] at h
    exact_mod_cast h.symm
  rw [hsp]; push_cast; ring

/-- Constructive cone reconstruction of `unnormFourier f ζ` for a trace-free symmetric `2`-tensor
field `f` on `spacelikeSliceCone ω₀ δ` (`3 ≤ n`), from `M0, M1, M2` on `sphereBall ω₀ δ`. -/
def reconTwoOnCone (n : ℕ) (ω₀ : SpaceVec n) (δ : ℝ)
    (M0 M1 M2 : Spacetime n → SpaceVec n → ℂ) (ζ : Spacetime n) : (Spacetime n) [×2]→L[ℝ] ℂ :=
  let P : Fin (n + 1) → (Spacetime n) [×1]→L[ℝ] ℂ :=
    fun p ↦ reconVecOrthoData n ω₀ δ (reconTwoSlice n M0 M1 M2 p) ζ
  let Q := twoTensorQ P ζ
  let denom : ℂ := ((‖spatialPart ζ‖ ^ 2 - (ζ 0) ^ 2 : ℝ) : ℂ)
  Q - (JOpSub n 1 le_rfl Q ![] / denom) • vecOuter2 ζ

theorem reconTwoOnCone_eq_of_eqOn_sphereBall {n : ℕ} (ω₀ : SpaceVec n) (δ : ℝ)
    {M0 M0' M1 M1' M2 M2' : Spacetime n → SpaceVec n → ℂ}
    (heq0 : ∀ y, ∀ ω' ∈ sphereBall ω₀ δ, M0 y ω' = M0' y ω')
    (heq1 : ∀ y, ∀ ω' ∈ sphereBall ω₀ δ, M1 y ω' = M1' y ω')
    (heq2 : ∀ y, ∀ ω' ∈ sphereBall ω₀ δ, M2 y ω' = M2' y ω') :
    reconTwoOnCone n ω₀ δ M0 M1 M2 = reconTwoOnCone n ω₀ δ M0' M1' M2' := by
  funext ζ
  dsimp only [reconTwoOnCone]
  have hP : (fun p ↦ reconVecOrthoData n ω₀ δ (reconTwoSlice n M0 M1 M2 p) ζ) =
      fun p ↦ reconVecOrthoData n ω₀ δ (reconTwoSlice n M0' M1' M2' p) ζ := by
    funext p
    exact congrFun (reconVecOrthoData_eq_of_eqOn_sphereBall ω₀ δ
      fun tx ω hω ↦ reconTwoSlice_eq_of_eqOn_sphereBall hω heq0 heq1 heq2 p tx) ζ
  rw [hP]

theorem reconTwoOnCone_eq_unnormFourier {n : ℕ} (hn : 3 ≤ n) (ω₀ : SpaceVec n) (δ : ℝ)
    {f : Spacetime n → (Spacetime n) [×2]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor n 2 f)
    (hJ : ∀ tx : Spacetime n, JOpSub n 1 le_rfl (f tx) = 0)
    {ζ : Spacetime n} (hζ : ζ ∈ spacelikeSliceCone ω₀ δ) :
    reconTwoOnCone n ω₀ δ (mlrt 1 2 0 f) (mlrt 1 2 1 f) (mlrt 1 2 2 f) ζ =
      unnormFourier f ζ := by
  have hstrict : |ζ 0| < ‖spatialPart ζ‖ := ((mem_spacelikeSliceCone_iff ω₀ δ ζ).mp hζ).1
  have hsp_gt : (ζ 0) ^ 2 < ‖spatialPart ζ‖ ^ 2 := by
    rw [← sq_abs (ζ 0)]
    exact sq_lt_sq' (by linarith [abs_nonneg (ζ 0)]) hstrict
  have hdenom_ne : ((‖spatialPart ζ‖ ^ 2 - (ζ 0) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr hsp_gt).ne'
  have hζ_ne : ζ ≠ 0 := by
    intro h0
    have h0s : spatialPart (0 : Spacetime n) = 0 := by ext i; simp [spatialPart_apply]
    rw [h0, h0s] at hstrict; simp at hstrict
  have hnorm_ne : (‖ζ‖ ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hζ_ne)
  let F := unnormFourier f ζ
  have hf_int : Integrable f volume :=
    hf.contDiff.continuous.integrable_of_hasCompactSupport hf.hasCompactSupport
  have hF_sym : F ∈ SymmetricTensorSpace (Spacetime n) 2 := by
    rw [mem_symmetricTensorSpace_iff]; intro σ v
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Spacetime n) ℂ
    change L (v ∘ σ) F = L v F
    have hc : Continuous fun tx : Spacetime n ↦ Complex.exp (-Complex.I * (⟪tx, ζ⟫_ℝ : ℂ)) := by
      fun_prop
    have hint : Integrable (fun tx : Spacetime n ↦
        Complex.exp (-Complex.I * (⟪tx, ζ⟫_ℝ : ℂ)) • f tx) volume :=
      hf_int.norm.mono' (hc.aestronglyMeasurable.smul hf_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun tx ↦ by
          rw [norm_smul, show -Complex.I * (⟪tx, ζ⟫_ℝ : ℂ) = (-⟪tx, ζ⟫_ℝ : ℝ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul])
    rw [show F = ∫ tx : Spacetime n, Complex.exp (-Complex.I * (⟪tx, ζ⟫_ℝ : ℂ)) • f tx from
        unnormFourier_apply f ζ,
      ← (L (v ∘ σ)).integral_comp_comm hint, ← (L v).integral_comp_comm hint]
    congr 1 with tx
    simp only [L, ContinuousMultilinearMap.apply_apply, smul_apply,
      (mem_symmetricTensorSpace_iff.mp (hf.sym tx)) σ v]
  have hJF : JOpSub n 1 le_rfl F = 0 := by
    let L := (JOpSubCLM n 1 (by omega : 2 ≤ 2)).restrictScalars ℝ
    rw [← JOpSubCLM_apply]; change L F = 0
    have hc : Continuous fun tx : Spacetime n ↦ Complex.exp (-Complex.I * (⟪tx, ζ⟫_ℝ : ℂ)) := by
      fun_prop
    have hint : Integrable (fun tx : Spacetime n ↦
        Complex.exp (-Complex.I * (⟪tx, ζ⟫_ℝ : ℂ)) • f tx) volume :=
      hf_int.norm.mono' (hc.aestronglyMeasurable.smul hf_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun tx ↦ by
          rw [norm_smul, show -Complex.I * (⟪tx, ζ⟫_ℝ : ℂ) = (-⟪tx, ζ⟫_ℝ : ℝ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul])
    rw [show F = ∫ tx : Spacetime n, Complex.exp (-Complex.I * (⟪tx, ζ⟫_ℝ : ℂ)) • f tx from
        unnormFourier_apply f ζ,
      ← L.integral_comp_comm hint]
    simp only [L, ContinuousLinearMap.coe_restrictScalars', map_smul, JOpSubCLM_apply, hJ,
      smul_zero, integral_zero]
  have hP_eq : ∀ p : Fin (n + 1),
      reconVecOrthoData n ω₀ δ (reconTwoSlice n (mlrt 1 2 0 f) (mlrt 1 2 1 f) (mlrt 1 2 2 f) p) ζ =
        orthoProjTensor1 (tensorSlice F p) ζ := fun p ↦ by
    have hslice_data : reconVecOrthoData n ω₀ δ
        (reconTwoSlice n (mlrt 1 2 0 f) (mlrt 1 2 1 f) (mlrt 1 2 2 f) p) =
        reconVecOrthoData n ω₀ δ (mlrt 1 1 0 (fun y ↦ tensorSlice (f y) p)) :=
      reconVecOrthoData_eq_of_eqOn_sphereBall ω₀ δ fun tx ω hω ↦
        reconTwoSlice_mlrt_eq hf hJ p tx ((mem_sphereBall_iff ω₀ δ ω).mp hω).1
    rw [hslice_data, reconVecOrthoData_eq_orthoProj hn ω₀ δ (hf.tensorSlice p) hζ]
    congr 1
    let L₀ := contractLastCLM (m := 1) (EuclideanSpace.single p (1 : ℝ))
    let L := L₀.restrictScalars ℝ
    have hc : Continuous fun tx : Spacetime n ↦ Complex.exp (-Complex.I * (⟪tx, ζ⟫_ℝ : ℂ)) := by
      fun_prop
    have hint : Integrable (fun tx : Spacetime n ↦
        Complex.exp (-Complex.I * (⟪tx, ζ⟫_ℝ : ℂ)) • f tx) volume :=
      hf_int.norm.mono' (hc.aestronglyMeasurable.smul hf_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun tx ↦ by
          rw [norm_smul, show -Complex.I * (⟪tx, ζ⟫_ℝ : ℂ) = (-⟪tx, ζ⟫_ℝ : ℝ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul])
    rw [show (fun y ↦ tensorSlice (f y) p) = fun y ↦ L (f y) from funext fun y ↦ by
        simp [L, L₀, tensorSlice_def],
      show tensorSlice F p = L F from by simp [L, L₀, tensorSlice_def],
      unnormFourier_apply,
      show F = ∫ tx : Spacetime n, Complex.exp (-Complex.I * (⟪tx, ζ⟫_ℝ : ℂ)) • f tx from
        unnormFourier_apply f ζ,
      ← L.integral_comp_comm hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun tx ↦ ?_)
    exact (L₀.map_smul (Complex.exp (-Complex.I * (⟪tx, ζ⟫_ℝ : ℂ))) (f tx)).symm
  have hQ_eq : twoTensorQ (fun p ↦ orthoProjTensor1 (tensorSlice F p) ζ) ζ =
      F - (F ![ζ, ζ] / (‖ζ‖ ^ 4 : ℂ)) • vecOuter2 ζ := by
    ext v
    have hP_eval : ∀ (p : Fin (n + 1)) (z : Spacetime n),
        orthoProjTensor1 (tensorSlice F p) ζ ![z] =
          F ![z, EuclideanSpace.single p 1] -
            (F ![ζ, EuclideanSpace.single p 1] / (‖ζ‖ ^ 2 : ℂ)) * (⟪ζ, z⟫_ℝ : ℂ) := fun p z ↦ by
      rw [orthoProjTensor1_apply, radialCoeff_apply, vecToTensor1_rvec_apply]
      congr 1
      · rw [tensorSlice_apply]; exact congrArg F (by ext j; fin_cases j <;> rfl)
      · congr 2; rw [tensorSlice_apply]; exact congrArg F (by ext j; fin_cases j <;> rfl)
    have hlin_sum : ∀ (w z : Spacetime n),
        ∑ p : Fin (n + 1), (w p : ℂ) * F ![z, EuclideanSpace.single p 1] = F ![z, w] :=
      fun w z ↦ by
      let Lz : Spacetime n →L[ℝ] ℂ := F.toContinuousLinearMap ![z, 0] 1
      have hLz : ∀ u : Spacetime n, Lz u = F ![z, u] := fun u ↦ by
        change F (Function.update ![z, 0] 1 u) = F ![z, u]
        exact congrArg F (by ext j; fin_cases j <;> rfl)
      have hw : w = ∑ p : Fin (n + 1), w p • EuclideanSpace.single p (1 : ℝ) := by
        ext j; simp [EuclideanSpace.single, Pi.single_apply]
      conv_rhs => rw [← hLz w, hw, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_smul, Complex.real_smul, hLz]
    have hFz : F ![ζ, v 1] = F ![v 1, ζ] := by
      have h := (mem_symmetricTensorSpace_iff.mp hF_sym) (Equiv.swap 0 1) ![v 1, ζ]
      have hvec : (![v 1, ζ] : Fin 2 → Spacetime n) ∘ ⇑(Equiv.swap 0 1) = ![ζ, v 1] := by
        ext j; fin_cases j <;> simp
      exact hvec ▸ h
    rw [twoTensorQ_apply, sub_apply, smul_apply, smul_eq_mul, vecOuter2_apply]
    simp_rw [hP_eval, mul_sub, Finset.sum_sub_distrib, hlin_sum]
    have hsub1 : (∑ p : Fin (n + 1),
        (v 1 p : ℂ) * (F ![ζ, EuclideanSpace.single p 1] / (‖ζ‖ ^ 2 : ℂ) * (⟪ζ, v 0⟫_ℝ : ℂ))) =
        F ![ζ, v 1] / (‖ζ‖ ^ 2 : ℂ) * (⟪ζ, v 0⟫_ℝ : ℂ) := by
      have hfac : ∀ p : Fin (n + 1),
          (v 1 p : ℂ) * (F ![ζ, EuclideanSpace.single p 1] / (‖ζ‖ ^ 2 : ℂ) * (⟪ζ, v 0⟫_ℝ : ℂ)) =
          ((⟪ζ, v 0⟫_ℝ : ℂ) / (‖ζ‖ ^ 2 : ℂ)) * ((v 1 p : ℂ) * F ![ζ, EuclideanSpace.single p 1]) :=
        fun p ↦ by ring
      simp_rw [hfac, ← Finset.mul_sum, hlin_sum]
      ring
    have hsub2 : (∑ q : Fin (n + 1),
        (ζ q : ℂ) * (F ![ζ, EuclideanSpace.single q 1] / (‖ζ‖ ^ 2 : ℂ) * (⟪ζ, v 1⟫_ℝ : ℂ))) =
        F ![ζ, ζ] / (‖ζ‖ ^ 2 : ℂ) * (⟪ζ, v 1⟫_ℝ : ℂ) := by
      have hfac : ∀ q : Fin (n + 1),
          (ζ q : ℂ) * (F ![ζ, EuclideanSpace.single q 1] / (‖ζ‖ ^ 2 : ℂ) * (⟪ζ, v 1⟫_ℝ : ℂ)) =
          ((⟪ζ, v 1⟫_ℝ : ℂ) / (‖ζ‖ ^ 2 : ℂ)) * ((ζ q : ℂ) * F ![ζ, EuclideanSpace.single q 1]) :=
        fun q ↦ by ring
      simp_rw [hfac, ← Finset.mul_sum, hlin_sum]
      ring
    rw [hsub1, hsub2, hFz]
    change F ![v 0, v 1] - F ![v 1, ζ] / (‖ζ‖ ^ 2 : ℂ) * (⟪ζ, v 0⟫_ℝ : ℂ) +
        ((⟪ζ, v 0⟫_ℝ : ℂ) / (‖ζ‖ ^ 2 : ℂ)) *
          (F ![v 1, ζ] - F ![ζ, ζ] / (‖ζ‖ ^ 2 : ℂ) * (⟪ζ, v 1⟫_ℝ : ℂ)) =
      F v - F ![ζ, ζ] / (‖ζ‖ ^ 4 : ℂ) * ((⟪ζ, v 0⟫_ℝ : ℂ) * (⟪ζ, v 1⟫_ℝ : ℂ))
    have hv : ![v 0, v 1] = v := by ext j; fin_cases j <;> rfl
    rw [hv, show (‖ζ‖ ^ 4 : ℂ) = (‖ζ‖ ^ 2 : ℂ) * (‖ζ‖ ^ 2 : ℂ) by ring]
    field_simp [hnorm_ne]
    ring
  dsimp only [reconTwoOnCone]
  simp_rw [hP_eq]
  rw [hQ_eq]
  have hJQ : JOpSub n 1 le_rfl (F - (F ![ζ, ζ] / (‖ζ‖ ^ 4 : ℂ)) • vecOuter2 ζ) ![] =
      -(F ![ζ, ζ] / (‖ζ‖ ^ 4 : ℂ)) * ((‖spatialPart ζ‖ ^ 2 - (ζ 0) ^ 2 : ℝ) : ℂ) := by
    rw [← JOpSubCLM_apply, map_sub, map_smul, JOpSubCLM_apply, JOpSubCLM_apply, hJF, zero_sub,
      neg_apply, smul_apply, smul_eq_mul, JOpSub_vecOuter2]
    ring
  rw [hJQ]
  have hcoeff : (-(F ![ζ, ζ] / (‖ζ‖ ^ 4 : ℂ)) * ((‖spatialPart ζ‖ ^ 2 - (ζ 0) ^ 2 : ℝ) : ℂ)) /
      ((‖spatialPart ζ‖ ^ 2 - (ζ 0) ^ 2 : ℝ) : ℂ) = -(F ![ζ, ζ] / (‖ζ‖ ^ 4 : ℂ)) := by
    field_simp [hdenom_ne]
  rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Global analytic continuation of `reconTwoOnCone` from `spacelikeSliceCone ω₀ δ` via Taylor
series at a cone base point. -/
def reconFourierTwo (n : ℕ) (ω₀ : SpaceVec n) (δ : ℝ)
    (M0 M1 M2 : Spacetime n → SpaceVec n → ℂ) (η : Spacetime n) : (Spacetime n) [×2]→L[ℝ] ℂ := by
  classical
  exact if hne : (spacelikeSliceCone ω₀ δ).Nonempty then
    let ζ₀ := hne.some
    ∑' k : ℕ, (k.factorial : ℂ)⁻¹ •
      iteratedFDeriv ℝ k (reconTwoOnCone n ω₀ δ M0 M1 M2) ζ₀ (fun _ ↦ η - ζ₀)
  else 0

private lemma iteratedFDeriv_eq_of_eventuallyEq_two {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f₁ f₂ : E → F} {x : E}
    (h : f₁ =ᶠ[𝓝 x] f₂) (k : ℕ) :
    iteratedFDeriv ℝ k f₁ x = iteratedFDeriv ℝ k f₂ x := by
  have h' : f₁ =ᶠ[𝓝[Set.univ] x] f₂ := by simpa only [nhdsWithin_univ] using h
  rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
  exact h'.iteratedFDerivWithin_eq h.eq_of_nhds k

theorem reconFourierTwo_eq_unnormFourier {n : ℕ} (hn : 3 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    {ω₀ : SpaceVec n} (hω₀ : ‖ω₀‖ = 1) {f : Spacetime n → (Spacetime n) [×2]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n 2 f)
    (hJ : ∀ tx : Spacetime n, JOpSub n 1 le_rfl (f tx) = 0) (η : Spacetime n) :
    reconFourierTwo n ω₀ δ (mlrt 1 2 0 f) (mlrt 1 2 1 f) (mlrt 1 2 2 f) η = unnormFourier f η := by
  classical
  have hne : (spacelikeSliceCone ω₀ δ).Nonempty := nonempty_spacelikeSliceCone (by omega) hδ hω₀
  rw [reconFourierTwo, dite_eq_left hne]; dsimp only
  have hev : reconTwoOnCone n ω₀ δ (mlrt 1 2 0 f) (mlrt 1 2 1 f) (mlrt 1 2 2 f) =ᶠ[𝓝 hne.some]
      unnormFourier f := by
    filter_upwards [(isOpen_spacelikeSliceCone ω₀ δ).mem_nhds hne.some_mem] with ζ hζ
    exact reconTwoOnCone_eq_unnormFourier hn ω₀ δ hf hJ hζ
  simp_rw [iteratedFDeriv_eq_of_eventuallyEq_two hev]
  exact (unnormFourier_eq_tsum_iteratedFDeriv
    (hf.contDiff.continuous.integrable_of_hasCompactSupport hf.hasCompactSupport)
    hf.hasCompactSupport hne.some η).symm

/-- Constructive global reconstruction of a trace-free symmetric `2`-tensor field from
partial-sphere data `mlrt 1 2 k f` (`k = 0, 1, 2`) on `sphereBall ω₀ δ` (`Proposition \ref{rec_2t}`,
`3 ≤ n`). -/
def reconstructTwo (n : ℕ) (ω₀ : SpaceVec n) (δ : ℝ)
    (M0 M1 M2 : Spacetime n → SpaceVec n → ℂ) (tx : Spacetime n) : (Spacetime n) [×2]→L[ℝ] ℂ :=
  ((2 * Real.pi) ^ (Module.finrank ℝ (Spacetime n)) : ℝ)⁻¹ •
    ∫ η : Spacetime n, Complex.exp (Complex.I * (⟪tx, η⟫_ℝ : ℂ)) •
      reconFourierTwo n ω₀ δ M0 M1 M2 η

/-- Full constructive recovery (`Proposition \ref{rec_2t}`): for `3 ≤ n`, `0 < δ`, `‖ω₀‖ = 1`,
`f ∈ C_c^∞(ℝ^{1+n}; S^2)` with `JOpSub n 1 le_rfl (f tx) = 0`, `reconstructTwo` recovers `f`
everywhere from `(mlrt 1 2 k f)` (`k = 0, 1, 2`) on `sphereBall ω₀ δ`. -/
theorem rec_2t {n : ℕ} (hn : 3 ≤ n) {δ : ℝ} (hδ : 0 < δ) {ω₀ : SpaceVec n} (hω₀ : ‖ω₀‖ = 1)
    {f : Spacetime n → (Spacetime n) [×2]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor n 2 f)
    (hJ : ∀ tx : Spacetime n, JOpSub n 1 le_rfl (f tx) = 0) (tx : Spacetime n) :
    reconstructTwo n ω₀ δ (mlrt 1 2 0 f) (mlrt 1 2 1 f) (mlrt 1 2 2 f) tx = f tx := by
  dsimp only [reconstructTwo]
  simp_rw [reconFourierTwo_eq_unnormFourier hn hδ hω₀ hf hJ]
  exact fourierInv_unnormFourier_eq hf.contDiff.continuous
    (hf.contDiff.continuous.integrable_of_hasCompactSupport hf.hasCompactSupport)
    (integrable_unnormFourier hf.contDiff hf.hasCompactSupport) tx

theorem reconstructTwo_eq_of_eqOn_sphereBall {n : ℕ} (ω₀ : SpaceVec n) (δ : ℝ)
    {M0 M0' M1 M1' M2 M2' : Spacetime n → SpaceVec n → ℂ}
    (heq0 : ∀ y, ∀ ω' ∈ sphereBall ω₀ δ, M0 y ω' = M0' y ω')
    (heq1 : ∀ y, ∀ ω' ∈ sphereBall ω₀ δ, M1 y ω' = M1' y ω')
    (heq2 : ∀ y, ∀ ω' ∈ sphereBall ω₀ δ, M2 y ω' = M2' y ω') (tx : Spacetime n) :
    reconstructTwo n ω₀ δ M0 M1 M2 tx = reconstructTwo n ω₀ δ M0' M1' M2' tx := by
  have hc := reconTwoOnCone_eq_of_eqOn_sphereBall ω₀ δ heq0 heq1 heq2
  simp only [reconstructTwo, reconFourierTwo, hc]

end AlgebraicTwoTensorReconstruction

section Counterexamples

/-- Literal `\Psi_1^{(0),(i)}` from `main_mlrt_final.tex:1009` with the sign bug `+ ω_i M_0`. -/
def paperTwoPsi1Lit {n : ℕ} (M0 M1 : Spacetime n → SpaceVec n → ℂ)
    (tx : Spacetime n) (ω : SpaceVec n) (i : Fin n) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ (fun y ↦ M1 y ω) tx (EuclideanSpace.single (Fin.succ i) 1) -
      (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
        fderiv ℝ (fun y ↦ M1 y ω) tx (EuclideanSpace.single (Fin.succ j) 1) -
      tangGradSphere (fun ω' ↦ M0 tx ω') ω i) +
    (ω i : ℂ) * M0 tx ω

private noncomputable def traceFreePairTensor3 (b : Spacetime 3 → ℝ) :
    Spacetime 3 → (Spacetime 3) [×2]→L[ℝ] ℂ :=
  let T0 : (Spacetime 3) [×2]→L[ℝ] ℂ :=
    let φ : Spacetime 3 →L[ℝ] Spacetime 3 →L[ℝ] ℂ :=
      { toFun := fun x ↦
          { toFun := fun y ↦ (x 0 * y 0 + x 1 * y 1 : ℝ)
            map_add' := fun y₁ y₂ ↦ by simp; ring
            map_smul' := fun r y ↦ by simp [Complex.real_smul]; ring
            cont := by fun_prop }
        map_add' := fun x₁ x₂ ↦ by ext y; simp; ring
        map_smul' := fun r x ↦ by ext y; simp [Complex.real_smul]; ring
        cont := by
          apply continuous_clm_apply.mpr; intro y
          dsimp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
          fun_prop }
    (TauCeti.continuousMultilinearCurryFin2 ℝ (Spacetime 3) ℂ).symm φ
  fun tx ↦ (b tx : ℝ) • T0

/-- Counterexample showing that the literal sign of `ω_i \tilde{L}^{2,0} f^{(2)}` inside
`\Psi_1^{(0),(i)}` in `\eqref{rec_1}` (`main_mlrt_final.tex:1007-1009`) fails for a trace-free
`f ∈ C_c^∞(ℝ^{1+3}; S^2)`. -/
theorem rec_1_literal_false :
    ∃ (f : Spacetime 3 → (Spacetime 3) [×2]→L[ℝ] ℂ) (ω : SpaceVec 3),
      IsSmoothCompactSymTensor 3 2 f ∧ (∀ tx, JOpSub 3 1 le_rfl (f tx) = 0) ∧ ‖ω‖ = 1 ∧
      mlrt 1 1 0 (fun y ↦ tensorSlice (f y) (Fin.succ 0)) 0 ω ≠
        -(ω 0 : ℂ) * mlrt 1 1 0 (fun y ↦ tensorSlice (f y) 0) 0 ω -
          paperTwoPsi1Lit (mlrt 1 2 0 f) (mlrt 1 2 1 f) 0 ω 0 := by
  let b : ContDiffBump (0 : Spacetime 3) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f := traceFreePairTensor3 b
  let ω : SpaceVec 3 := EuclideanSpace.single 0 1
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := b.contDiff.smul contDiff_const
  have hf_cpt : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact b.hasCompactSupport.isCompact fun tx htx ↦
      subset_tsupport _ (Function.mem_support.mpr fun hb0 ↦ htx
        (by simp [f, traceFreePairTensor3, hb0]))
  have hf_sym : ∀ tx, f tx ∈ SymmetricTensorSpace (Spacetime 3) 2 := fun tx ↦ by
    rw [mem_symmetricTensorSpace_iff]; intro σ v
    rw [show f tx = (b tx : ℝ) • _ from rfl, smul_apply, smul_apply]
    congr 1; rw [TauCeti.continuousMultilinearCurryFin2_symm_apply]
    dsimp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
    have hcases : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
      match h0 : σ 0, h1 : σ 1 with
      | 0, 0 => exfalso; exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
      | 0, 1 => exact Or.inl ⟨rfl, rfl⟩
      | 1, 0 => exact Or.inr ⟨rfl, rfl⟩
      | 1, 1 => exfalso; exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp [h0, h1]
    · simp [h0, h1]; ring
  have hf : IsSmoothCompactSymTensor 3 2 f := ⟨hf_cd, hf_cpt, hf_sym⟩
  have hJ : ∀ tx, JOpSub 3 1 le_rfl (f tx) = 0 := fun tx ↦ by
    refine tensorComp_ext (funext fun idx ↦ ?_)
    rw [tensorComp_zero, Pi.zero_apply, JOpSub_add_two, JOp_tensorComp_apply]
    have hsnoc : ∀ a : Fin 4, Fin.snoc (Fin.snoc idx a) a = ![a, a] := fun a ↦ by
      funext j; fin_cases j <;> rfl
    simp_rw [hsnoc]
    simp [f, traceFreePairTensor3, tensorComp_apply,
      TauCeti.continuousMultilinearCurryFin2_symm_apply, EuclideanSpace.single,
      Fin.sum_univ_three]
  have hω : ‖ω‖ = 1 := by simp [ω]
  let I0 : ℝ := ∫ s : ℝ, b (s • lightDir 1 ω)
  have hb_int : Integrable (fun s : ℝ ↦ b (s • lightDir 1 ω)) volume := by
    have hcont : Continuous (fun s : ℝ ↦ b (s • lightDir 1 ω)) :=
      b.continuous.comp (continuous_id.smul continuous_const)
    obtain ⟨S, _, hvan⟩ := exists_bound_lightRay_vanish zero_lt_one b.hasCompactSupport 0
    refine hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -S) (b := S)) fun s hs ↦ by_contra fun hnot ↦ hs ?_)
    have hlt : S < |s| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h | h
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl h)
    simpa using hvan 0 ω s (by simp) hlt
  have hI0_pos : 0 < I0 := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ b.nonneg) hb_int]
    exact (isOpen_ne_fun (b.continuous.comp (continuous_id.smul continuous_const))
      continuous_const).measure_pos volume ⟨0, show b ((0 : ℝ) • lightDir 1 ω) ≠ 0 by
        rw [zero_smul, b.one_of_mem_closedBall (by simp [b])]; exact one_ne_zero⟩
  refine ⟨f, ω, hf, hJ, hω, ?_⟩
  have htrue := twoTensorRemData_mlrt_eq hf 0 0 ω 0
  have hrem_eq : twoTensorRemData (mlrt 1 2 0 f) (mlrt 1 2 1 f) 0 ω 0 +
      paperTwoPsi1Lit (mlrt 1 2 0 f) (mlrt 1 2 1 f) 0 ω 0 = 2 * (ω 0 : ℂ) * mlrt 1 2 0 f 0 ω := by
    rw [twoTensorRemData_eq_smooth (differentiable_mlrt_dir zero_lt_one 0 hf 0 ω) 0]
    dsimp only [twoTensorRemSmooth, paperTwoPsi1Lit]; ring
  intro hlit
  have hm0 : mlrt 1 2 0 f 0 ω = (2 * I0 : ℂ) := by
    rw [mlrt_apply]
    have hpt : ∀ s : ℝ, (s : ℂ) ^ 0 * f (0 + s • lightDir 1 ω) (fun _ ↦ lightDir 1 ω) =
        (2 : ℂ) * (b (s • lightDir 1 ω) : ℂ) := fun s ↦ by
      have hld0 : lightDir (1 : ℝ) ω 0 = 1 := lightDir_apply_zero 1 ω
      have hld1 : lightDir (1 : ℝ) ω 1 = 1 := by
        rw [show (1 : Fin 4) = Fin.succ 0 from rfl, lightDir_apply_succ]; simp [ω]
      simp [f, traceFreePairTensor3, TauCeti.continuousMultilinearCurryFin2_symm_apply,
        Complex.real_smul, hld0, hld1]; ring
    simp_rw [hpt, integral_const_mul, show (∫ s : ℝ, (b (s • lightDir 1 ω) : ℂ)) = (I0 : ℂ) from
      integral_ofReal]
  have hzero : 2 * (ω 0 : ℂ) * mlrt 1 2 0 f 0 ω = 0 := by
    rw [← hrem_eq]; linear_combination hlit - htrue
  rw [hm0, show (ω 0 : ℂ) = 1 from by simp [ω]] at hzero
  have hI0_eq : (I0 : ℂ) = 0 := by linear_combination hzero / 4
  exact hI0_pos.ne' (Complex.ofReal_injective hI0_eq)

end Counterexamples

end Papers.arxiv_2510_18450
