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

public import Papers.arxiv_2510_18450.TransformSupport

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Analytical Calculus of the Momentum Light Ray Transform

Building on `TransformSupport` (which this module publicly re-exports), this module establishes
the core differential and slice identities for the Momentum Light Ray Transform (`mlrt` and
`mlrtSphere`):

- Rank-reduction identity (`mlrt_rank_reducer`), linear slice expansion
  (`mlrt_succ_eq_linear_slices`), and vanishing on symmetric products with the Minkowski metric
  tensor `minkowskiTensor n (1 / c)` (`mlrtSphere_symProdSub_minkowski_eq_zero`).
- Spherical tangential gradient (`tangGradSphere`), sphere-restriction extension independence
  (`fderiv_eq_of_eventuallyEqOn_sphere`, `tangGradSphere_eq_of_eventuallyEqOn_sphere`), and
  orthogonality.
- Inhomogeneous rank-reduction identity (`mlrt_slice_eq_neg_zero_slice_add_rem`), slice relations
  under vanishing top moment (`lemma2_7_slice_relation`), and the trace-radial identity at `k = 0`
  (`preresult_1_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18450

open MeasureTheory Set
open scoped InnerProductSpace Topology

section Helpers

private lemma symmetric_update_const_eq_snoc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {T : E [×(m + 1)]→L[ℝ] ℂ} (hT : T ∈ SymmetricTensorSpace E (m + 1))
    (w u : E) (j : Fin (m + 1)) :
    T (Function.update (fun _ ↦ w) j u) = T (Fin.snoc (fun _ ↦ w) u) := by
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap j (Fin.last m)
  have hvec : Function.update (fun _ ↦ w) j u = (Fin.snoc (fun _ ↦ w) u) ∘ σ := by
    ext i
    rw [Function.comp_apply]
    by_cases hij : i = j
    · subst hij; simp [σ]
    · by_cases hil : i = Fin.last m
      · subst hil
        obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr (fun h ↦ hij h.symm)
        simp only [σ, Equiv.swap_apply_right, ← hk, Fin.snoc_castSucc]
        rw [Function.update_of_ne (Fin.castSucc_ne_last k).symm]
      · rw [Equiv.swap_apply_of_ne_of_ne hij hil, Function.update_of_ne hij]
        obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hil
        simp
  rw [hvec]
  exact ((mem_symmetricTensorSpace_iff).mp hT) σ (Fin.snoc (fun _ ↦ w) u)

private lemma euclideanSpace_eq_sum_single {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x = ∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [Pi.single_apply]

private lemma lightDirLinearCLM_single {n : ℕ} (p : Fin n) :
    lightDirLinearCLM n (EuclideanSpace.single p (1 : ℝ)) =
      EuclideanSpace.single (Fin.succ p) (1 : ℝ) := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp

private lemma sum_sq_of_norm_one {n : ℕ} {ω : SpaceVec n} (hω : ‖ω‖ = 1) :
    ∑ i : Fin n, (ω i : ℂ) ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq ω
  rw [hω, one_pow] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  exact_mod_cast h.symm

end Helpers

section RankReductionAndMinkowskiKernel

/-- Rank-reduction identity relating the `m`-tensor slice `(f^{(m+1)})_p` to the spatial
`ω_p`-derivative and `x_p`-derivative of `mlrt`. -/
theorem mlrt_rank_reducer {n m : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×(m + 1)]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n (m + 1) f) (p : Fin n)
    (tx : Spacetime n) (ω : SpaceVec n) :
    ((m + 1 : ℂ)) * mlrt c m k (fun y ↦ tensorSlice (f y) (Fin.succ p)) tx ω =
      fderiv ℝ (fun ω' ↦ mlrt c (m + 1) k f tx ω') ω (EuclideanSpace.single p (1 : ℝ)) -
        fderiv ℝ (fun y ↦ mlrt c (m + 1) (k + 1) f y ω) tx
          (EuclideanSpace.single (Fin.succ p) (1 : ℝ)) := by
  rw [fderiv_mlrt_dir_apply hc k hf tx ω (EuclideanSpace.single p (1 : ℝ)),
    fderiv_mlrt_spacetime_apply hc (k + 1) hf tx (EuclideanSpace.single (Fin.succ p) (1 : ℝ)) ω]
  simp_rw [lightDirLinearCLM_single]
  have hsum : ∀ s : ℝ,
      (s : ℂ) ^ k *
        ((s • fderiv ℝ f (tx + s • lightDir c ω)
            (EuclideanSpace.single (Fin.succ p) (1 : ℝ))) (fun _ ↦ lightDir c ω) +
          ∑ j : Fin (m + 1), f (tx + s • lightDir c ω)
            (Function.update (fun _ ↦ lightDir c ω) j
              (EuclideanSpace.single (Fin.succ p) (1 : ℝ)))) =
      ((m + 1 : ℂ) * ((s : ℂ) ^ k *
          tensorSlice (f (tx + s • lightDir c ω)) (Fin.succ p) (fun _ ↦ lightDir c ω))) +
        ((s : ℂ) ^ (k + 1) *
          fderiv ℝ f (tx + s • lightDir c ω) (EuclideanSpace.single (Fin.succ p) (1 : ℝ))
            (fun _ ↦ lightDir c ω)) := fun s ↦ by
    have hsym : ∀ j : Fin (m + 1),
        f (tx + s • lightDir c ω) (Function.update (fun _ ↦ lightDir c ω) j
          (EuclideanSpace.single (Fin.succ p) (1 : ℝ))) =
        tensorSlice (f (tx + s • lightDir c ω)) (Fin.succ p) (fun _ ↦ lightDir c ω) := fun j ↦ by
      rw [symmetric_update_const_eq_snoc (hf.sym _), tensorSlice_apply]
    simp_rw [hsym, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, smul_apply, Complex.real_smul]
    push_cast
    ring
  simp_rw [hsum]
  have hint1 : Integrable (fun s : ℝ ↦ (m + 1 : ℂ) * ((s : ℂ) ^ k *
      tensorSlice (f (tx + s • lightDir c ω)) (Fin.succ p) (fun _ ↦ lightDir c ω))) :=
    (integrable_mlrt_integrand hc k (hf.tensorSlice (Fin.succ p)) tx ω).const_mul _
  have hint2 : Integrable (fun s : ℝ ↦ (s : ℂ) ^ (k + 1) *
      fderiv ℝ f (tx + s • lightDir c ω) (EuclideanSpace.single (Fin.succ p) (1 : ℝ))
        (fun _ ↦ lightDir c ω)) :=
    integrable_mlrt_fderiv_integrand hc (k + 1) hf tx
      (EuclideanSpace.single (Fin.succ p) (1 : ℝ)) ω
  rw [mlrt_apply, integral_add hint1 hint2, integral_const_mul]
  ring

/-- Expansion of `mlrt c (m + 1) k f tx ω` in terms of the temporal slice `0` and spatial
slices `Fin.succ j`. -/
theorem mlrt_succ_eq_linear_slices {n m : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×(m + 1)]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n (m + 1) f) (tx : Spacetime n) (ω : SpaceVec n) :
    mlrt c (m + 1) k f tx ω =
      (c : ℂ) * mlrt c m k (fun y ↦ tensorSlice (f y) 0) tx ω +
        ∑ j : Fin n, (ω j : ℂ) *
          mlrt c m k (fun y ↦ tensorSlice (f y) (Fin.succ j)) tx ω := by
  have hpt : ∀ s : ℝ,
      (s : ℂ) ^ k * f (tx + s • lightDir c ω) (fun _ ↦ lightDir c ω) =
      (c : ℂ) * ((s : ℂ) ^ k *
          tensorSlice (f (tx + s • lightDir c ω)) 0 (fun _ ↦ lightDir c ω)) +
        ∑ j : Fin n, (ω j : ℂ) * ((s : ℂ) ^ k *
          tensorSlice (f (tx + s • lightDir c ω)) (Fin.succ j) (fun _ ↦ lightDir c ω)) := by
    intro s
    let T := f (tx + s • lightDir c ω)
    let L : Spacetime n →L[ℝ] ℂ := T.curryRight (fun _ ↦ lightDir c ω)
    have hL : T (fun _ ↦ lightDir c ω) = L (lightDir c ω) := by
      change T (fun _ ↦ lightDir c ω) = T (Fin.snoc (fun _ ↦ lightDir c ω) (lightDir c ω))
      congr 1
      exact funext (Fin.lastCases (by simp) fun _ ↦ by simp)
    have hLval_pt : ∀ p : Fin (n + 1), L (EuclideanSpace.single p (1 : ℝ)) =
        tensorSlice T p (fun _ ↦ lightDir c ω) := fun p ↦
      (T.curryRight_apply _ _).trans (tensorSlice_apply T p _).symm
    have hdec : lightDir c ω = c • EuclideanSpace.single 0 (1 : ℝ) +
        ∑ j : Fin n, ω j • EuclideanSpace.single (Fin.succ j) (1 : ℝ) := by
      conv_lhs => rw [euclideanSpace_eq_sum_single (lightDir c ω), Fin.sum_univ_succ]
      simp [lightDir_apply_zero, lightDir_apply_succ]
    have hLval : L (lightDir c ω) =
        (c : ℂ) * tensorSlice T 0 (fun _ ↦ lightDir c ω) +
          ∑ j : Fin n, (ω j : ℂ) * tensorSlice T (Fin.succ j) (fun _ ↦ lightDir c ω) := by
      conv_lhs => rw [hdec]
      rw [map_add, map_smul, map_sum, hLval_pt 0, Complex.real_smul]
      simp_rw [map_smul, hLval_pt, Complex.real_smul]
    rw [hL, hLval]
    simp only [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [mlrt_apply, hpt]
  have hint0 : Integrable (fun s : ℝ ↦ (c : ℂ) * ((s : ℂ) ^ k *
      tensorSlice (f (tx + s • lightDir c ω)) 0 (fun _ ↦ lightDir c ω))) :=
    (integrable_mlrt_integrand hc k (hf.tensorSlice 0) tx ω).const_mul _
  have hintj : ∀ j ∈ Finset.univ, Integrable (fun s : ℝ ↦ (ω j : ℂ) * ((s : ℂ) ^ k *
      tensorSlice (f (tx + s • lightDir c ω)) (Fin.succ j) (fun _ ↦ lightDir c ω))) :=
    fun j _ ↦ (integrable_mlrt_integrand hc k (hf.tensorSlice (Fin.succ j)) tx ω).const_mul _
  rw [integral_add hint0 (MeasureTheory.integrable_finsetSum _ hintj), integral_const_mul,
    MeasureTheory.integral_finsetSum _ hintj]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

/-- The Minkowski metric tensor `g_{1/c}` vanishes on any light ray direction `(c, ω)` with
`‖ω‖ = 1` and `c ≠ 0`. -/
theorem minkowskiTensor_inv_lightDir_eq_zero {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    {ω : SpaceVec n} (hω : ω ∈ Metric.sphere (0 : SpaceVec n) 1) :
    minkowskiTensor n (1 / c) (fun _ ↦ lightDir c ω) = 0 := by
  have hsum_sq := sum_sq_of_norm_one (show ‖ω‖ = 1 by simpa using hω)
  have hsumC : ∑ i : Fin n, (ω i : ℂ) * (ω i : ℂ) = 1 := by
    simpa [pow_two] using hsum_sq
  rw [minkowskiTensor_apply]
  simp only [lightDir_apply_zero, lightDir_apply_succ, hsumC]
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  push_cast
  field_simp
  ring

/-- Any symmetric tensor product of `minkowskiTensor n (1 / c)` with an `(m - 2)`-tensor field
lies in the kernel of `mlrtSphere c m k`. -/
theorem mlrtSphere_symProdSub_minkowski_eq_zero {n m : ℕ} {c : ℝ} (hc : c ≠ 0)
    (hm : 2 ≤ m) (g : Spacetime n → (Spacetime n) [×(m - 2)]→L[ℝ] ℂ) (k : ℕ)
    (tx : Spacetime n) (ω : Metric.sphere (0 : SpaceVec n) 1) :
    mlrtSphere c m k (fun y ↦ symProdSub hm (minkowskiTensor n (1 / c)) (g y)) tx ω = 0 := by
  have hmink : minkowskiTensor n (1 / c) (fun _ ↦ lightDir c ω.1) = 0 :=
    minkowskiTensor_inv_lightDir_eq_zero hc ω.2
  have hpt : ∀ s : ℝ, symProdSub hm (minkowskiTensor n (1 / c))
      (g (tx + s • lightDir c ω.1)) (fun _ ↦ lightDir c ω.1) = 0 := fun s ↦ by
    rw [symProdSub_apply, symProd_apply]
    dsimp only [Function.comp_apply]
    simp_rw [hmink, mul_zero, Finset.sum_const_zero, mul_zero]
  simp_rw [mlrtSphere_apply, mlrt_apply, hpt, mul_zero, integral_zero]

end RankReductionAndMinkowskiKernel

section TangentialGradientAndSliceRelations

/-- The `i`-th component of the spherical tangential gradient `∇_S F(ω)` on `𝕊^{n-1} ⊂ ℝ^n`. -/
def tangGradSphere {n : ℕ} (F : SpaceVec n → ℂ) (ω : SpaceVec n) (i : Fin n) : ℂ :=
  fderiv ℝ F ω (EuclideanSpace.single i (1 : ℝ)) -
    (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) * fderiv ℝ F ω (EuclideanSpace.single j (1 : ℝ))

/-- Function-level unfolding of `tangGradSphere`. -/
lemma tangGradSphere_def {n : ℕ} (F : SpaceVec n → ℂ) (ω : SpaceVec n) :
    tangGradSphere F ω = fun i ↦
      fderiv ℝ F ω (EuclideanSpace.single i (1 : ℝ)) -
        (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) * fderiv ℝ F ω (EuclideanSpace.single j (1 : ℝ)) := by
  rfl

@[simp]
theorem tangGradSphere_apply {n : ℕ} (F : SpaceVec n → ℂ) (ω : SpaceVec n) (i : Fin n) :
    tangGradSphere F ω i =
      fderiv ℝ F ω (EuclideanSpace.single i (1 : ℝ)) -
        (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) * fderiv ℝ F ω (EuclideanSpace.single j (1 : ℝ)) := by
  rfl

/-- `tangGradSphere` equals the directional derivative along the orthogonal projection
`e_i - ω_i • ω`. -/
theorem tangGradSphere_eq_fderiv_proj {n : ℕ} {F : SpaceVec n → ℂ} {ω : SpaceVec n}
    (i : Fin n) :
    tangGradSphere F ω i = fderiv ℝ F ω (EuclideanSpace.single i (1 : ℝ) - ω i • ω) := by
  have hlin : fderiv ℝ F ω ω =
      ∑ j : Fin n, (ω j : ℂ) * fderiv ℝ F ω (EuclideanSpace.single j (1 : ℝ)) := by
    conv_lhs => arg 2; rw [euclideanSpace_eq_sum_single ω]
    simp [map_sum, map_smul, Complex.real_smul]
  rw [tangGradSphere_apply, map_sub, map_smul, Complex.real_smul, hlin]

/-- Directional derivatives tangent to `Metric.sphere (0 : SpaceVec n) 1` depend only on the
restriction of `F` to a spherical neighborhood of `ω`. -/
theorem fderiv_eq_of_eventuallyEqOn_sphere {n : ℕ} {F₁ F₂ : SpaceVec n → ℂ}
    {ω v : SpaceVec n} (hω : ‖ω‖ = 1) (hv : ⟪ω, v⟫_ℝ = 0)
    (hF₁ : DifferentiableAt ℝ F₁ ω) (hF₂ : DifferentiableAt ℝ F₂ ω)
    (heq : F₁ =ᶠ[nhdsWithin ω (Metric.sphere (0 : SpaceVec n) 1)] F₂) :
    fderiv ℝ F₁ ω v = fderiv ℝ F₂ ω v := by
  let u : ℝ → ℝ := fun t ↦ 1 + t ^ 2 * ‖v‖ ^ 2
  let γ : ℝ → SpaceVec n := fun t ↦ (Real.sqrt (u t))⁻¹ • (ω + t • v)
  have hu_pos : ∀ t : ℝ, 0 < u t := fun t ↦ by dsimp only [u]; positivity
  have hγ_mem : ∀ t : ℝ, γ t ∈ Metric.sphere (0 : SpaceVec n) 1 := fun t ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv]
    have hnorm_sq : ‖ω + t • v‖ ^ 2 = u t := by
      rw [norm_add_sq_real, inner_smul_right, hv, mul_zero, mul_zero, add_zero, hω, one_pow,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnorm : ‖ω + t • v‖ = Real.sqrt (u t) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
    rw [hnorm, abs_of_pos (Real.sqrt_pos.mpr (hu_pos t)),
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (hu_pos t)).ne']
  have hγ_zero : γ (0 : ℝ) = ω := by simp [γ, u]
  have hγ_deriv : HasDerivAt γ v (0 : ℝ) := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (0 : ℝ)) (0 : ℝ) := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    have hu_deriv : HasDerivAt u (0 : ℝ) (0 : ℝ) := by
      simpa [u] using ((hsq.mul_const (‖v‖ ^ 2)).const_add (1 : ℝ))
    have hsqrt_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (u t)) (0 : ℝ) (0 : ℝ) := by
      simpa using hu_deriv.sqrt (hu_pos (0 : ℝ)).ne'
    have hinv_deriv : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (u t))⁻¹) (0 : ℝ) (0 : ℝ) := by
      convert hsqrt_deriv.inv (Real.sqrt_pos.mpr (hu_pos (0 : ℝ))).ne' using 1
      simp
    have hvec_deriv : HasDerivAt (fun t : ℝ ↦ ω + t • v) v (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ω
    convert hinv_deriv.smul hvec_deriv using 1
    simp [u]
  have hγ_tend :
      Filter.Tendsto γ (𝓝 (0 : ℝ)) (nhdsWithin ω (Metric.sphere (0 : SpaceVec n) 1)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall hγ_mem⟩
    have ht := hγ_deriv.continuousAt.tendsto
    rwa [hγ_zero] at ht
  have hev_comp : (F₁ ∘ γ) =ᶠ[𝓝 (0 : ℝ)] (F₂ ∘ γ) := hγ_tend.eventually heq
  have hF₁' : HasFDerivAt F₁ (fderiv ℝ F₁ ω) (γ (0 : ℝ)) := by
    rw [hγ_zero]; exact hF₁.hasFDerivAt
  have hF₂' : HasFDerivAt F₂ (fderiv ℝ F₂ ω) (γ (0 : ℝ)) := by
    rw [hγ_zero]; exact hF₂.hasFDerivAt
  have h1 : HasDerivAt (F₁ ∘ γ) (fderiv ℝ F₁ ω v) (0 : ℝ) := hF₁'.comp_hasDerivAt (0 : ℝ) hγ_deriv
  have h2 : HasDerivAt (F₂ ∘ γ) (fderiv ℝ F₂ ω v) (0 : ℝ) := hF₂'.comp_hasDerivAt (0 : ℝ) hγ_deriv
  rw [← h1.deriv, ← h2.deriv, hev_comp.deriv_eq]

/-- `tangGradSphere` depends only on the values of `F` on `Metric.sphere (0 : SpaceVec n) 1`
in a neighborhood of `ω`. -/
theorem tangGradSphere_eq_of_eventuallyEqOn_sphere {n : ℕ} {F₁ F₂ : SpaceVec n → ℂ}
    {ω : SpaceVec n} (hω : ‖ω‖ = 1) (hF₁ : DifferentiableAt ℝ F₁ ω)
    (hF₂ : DifferentiableAt ℝ F₂ ω)
    (heq : F₁ =ᶠ[nhdsWithin ω (Metric.sphere (0 : SpaceVec n) 1)] F₂) :
    tangGradSphere F₁ ω = tangGradSphere F₂ ω := by
  ext i
  rw [tangGradSphere_eq_fderiv_proj, tangGradSphere_eq_fderiv_proj]
  refine fderiv_eq_of_eventuallyEqOn_sphere hω ?_ hF₁ hF₂ heq
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hω, one_pow, mul_one,
    EuclideanSpace.inner_single_right]
  simp

/-- If `F₁ = F₂` on `sphereBall ω₀ δ` and `ω ∈ sphereBall ω₀ δ`, then their spherical tangential
gradients agree at `ω`. -/
theorem tangGradSphere_eq_of_eqOn_sphereBall {n : ℕ} {F₁ F₂ : SpaceVec n → ℂ}
    {ω₀ ω : SpaceVec n} {δ : ℝ} (hω : ω ∈ sphereBall ω₀ δ)
    (hF₁ : DifferentiableAt ℝ F₁ ω) (hF₂ : DifferentiableAt ℝ F₂ ω)
    (heq : ∀ ω' ∈ sphereBall ω₀ δ, F₁ ω' = F₂ ω') :
    tangGradSphere F₁ ω = tangGradSphere F₂ ω := by
  rw [mem_sphereBall_iff] at hω
  refine tangGradSphere_eq_of_eventuallyEqOn_sphere hω.1 hF₁ hF₂ ?_
  have hmem : sphereBall ω₀ δ ∈ nhdsWithin ω (Metric.sphere (0 : SpaceVec n) 1) := by
    have hball : Metric.ball ω₀ δ ∈ 𝓝 ω :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_eq_norm] using hω.2)
    have hsub : Metric.sphere (0 : SpaceVec n) 1 ∩ Metric.ball ω₀ δ = sphereBall ω₀ δ := by
      ext ω'
      rw [mem_inter_iff, mem_sphereBall_iff, Metric.mem_sphere, dist_zero_right, Metric.mem_ball,
        dist_eq_norm]
    rw [← hsub]
    exact inter_mem_nhdsWithin _ hball
  exact Filter.eventually_of_mem hmem heq

/-- If `F` vanishes on `sphereBall ω₀ δ`, then `tangGradSphere F ω = 0` for every
`ω ∈ sphereBall ω₀ δ`. -/
theorem tangGradSphere_eq_zero_of_eq_zero_on_sphereBall {n : ℕ} {F : SpaceVec n → ℂ}
    {ω₀ ω : SpaceVec n} {δ : ℝ} (hω : ω ∈ sphereBall ω₀ δ) (hF : DifferentiableAt ℝ F ω)
    (hzero : ∀ ω' ∈ sphereBall ω₀ δ, F ω' = 0) :
    tangGradSphere F ω = 0 := by
  rw [tangGradSphere_eq_of_eqOn_sphereBall hω hF (differentiableAt_const (0 : ℂ)) hzero]
  ext i
  simp [tangGradSphere_apply]

/-- Orthogonality relation `∑ i, ω_i * (tangGradSphere F ω)_i = 0` for `‖ω‖ = 1`. -/
theorem tangGradSphere_inner_eq_zero {n : ℕ} (F : SpaceVec n → ℂ) {ω : SpaceVec n}
    (hω : ‖ω‖ = 1) :
    ∑ i : Fin n, (ω i : ℂ) * tangGradSphere F ω i = 0 := by
  have hsum_sq : ∑ i : Fin n, (ω i : ℂ) * (ω i : ℂ) = 1 := by
    simpa [pow_two] using sum_sq_of_norm_one hω
  simp only [tangGradSphere_apply, mul_sub, Finset.sum_sub_distrib]
  have hfact :
      (∑ i : Fin n, (ω i : ℂ) * ((ω i : ℂ) *
        ∑ j : Fin n, (ω j : ℂ) * fderiv ℝ F ω (EuclideanSpace.single j (1 : ℝ)))) =
      (∑ i : Fin n, (ω i : ℂ) * (ω i : ℂ)) *
        ∑ j : Fin n, (ω j : ℂ) * fderiv ℝ F ω (EuclideanSpace.single j (1 : ℝ)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfact, hsum_sq, one_mul, sub_self]

/-- Inhomogeneous rank-reduction identity expressing `(m + 1) * mlrt c m k (slice_{i+1} f)` in
terms of the `0`-th slice, `mlrt c (m + 1) k f`, its spherical tangential gradient, and spatial
derivatives of `mlrt c (m + 1) (k + 1) f`. -/
theorem mlrt_slice_eq_neg_zero_slice_add_rem {n m : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    {f : Spacetime n → (Spacetime n) [×(m + 1)]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n (m + 1) f) (tx : Spacetime n) (ω : SpaceVec n)
    (i : Fin n) :
    ((m + 1 : ℂ)) * mlrt c m k (fun y ↦ tensorSlice (f y) (Fin.succ i)) tx ω =
      -((m + 1 : ℂ) * ((c : ℂ) * (ω i : ℂ))) *
          mlrt c m k (fun y ↦ tensorSlice (f y) 0) tx ω +
        ((m + 1 : ℂ) * (ω i : ℂ)) * mlrt c (m + 1) k f tx ω +
        tangGradSphere (fun ω' ↦ mlrt c (m + 1) k f tx ω') ω i -
        (fderiv ℝ (fun y ↦ mlrt c (m + 1) (k + 1) f y ω) tx
            (EuclideanSpace.single (Fin.succ i) (1 : ℝ)) -
          (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
            fderiv ℝ (fun y ↦ mlrt c (m + 1) (k + 1) f y ω) tx
              (EuclideanSpace.single (Fin.succ j) (1 : ℝ))) := by
  have hr : ∀ p : Fin n,
      fderiv ℝ (fun ω' ↦ mlrt c (m + 1) k f tx ω') ω (EuclideanSpace.single p (1 : ℝ)) =
      ((m + 1 : ℂ)) * mlrt c m k (fun y ↦ tensorSlice (f y) (Fin.succ p)) tx ω +
        fderiv ℝ (fun y ↦ mlrt c (m + 1) (k + 1) f y ω) tx
          (EuclideanSpace.single (Fin.succ p) (1 : ℝ)) := fun p ↦ by
    rw [mlrt_rank_reducer hc k hf p tx ω]; ring
  rw [tangGradSphere_apply]
  simp_rw [hr]
  have hsum : ∑ j : Fin n, (ω j : ℂ) *
      mlrt c m k (fun y ↦ tensorSlice (f y) (Fin.succ j)) tx ω =
      mlrt c (m + 1) k f tx ω - (c : ℂ) * mlrt c m k (fun y ↦ tensorSlice (f y) 0) tx ω := by
    rw [mlrt_succ_eq_linear_slices hc k hf tx ω]; ring
  simp only [mul_add, Finset.sum_add_distrib]
  have hpull : (∑ j : Fin n, (ω j : ℂ) * ((m + 1 : ℂ) *
      mlrt c m k (fun y ↦ tensorSlice (f y) (Fin.succ j)) tx ω)) =
      (m + 1 : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
        mlrt c m k (fun y ↦ tensorSlice (f y) (Fin.succ j)) tx ω := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpull, hsum]
  ring

/-- Vanishing of the top moment `mlrt c (m + 1) (m + 1) f` on `sphereBall ω₀ δ` relates all
spatial slices to the `0`-th slice for `k ≤ m`. -/
theorem lemma2_7_slice_relation_gen {n m : ℕ} {c : ℝ} (hc : 0 < c)
    {f : Spacetime n → (Spacetime n) [×(m + 1)]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n (m + 1) f) {ω₀ : SpaceVec n} {δ : ℝ}
    (hvanish : ∀ ω' ∈ sphereBall ω₀ δ, ∀ y : Spacetime n, mlrt c (m + 1) (m + 1) f y ω' = 0)
    {k : ℕ} (hk : k ≤ m) {ω : SpaceVec n} (hω : ω ∈ sphereBall ω₀ δ)
    (tx : Spacetime n) (i : Fin n) :
    mlrt c m k (fun y ↦ tensorSlice (f y) (Fin.succ i)) tx ω =
      -((c : ℂ) * (ω i : ℂ)) * mlrt c m k (fun y ↦ tensorSlice (f y) 0) tx ω := by
  have hlower : ∀ ω' ∈ sphereBall ω₀ δ, ∀ j ≤ m + 1, ∀ y : Spacetime n,
      mlrt c (m + 1) j f y ω' = 0 :=
    fun ω' hω' j hj y ↦ mlrt_eq_zero_of_top_moment_eq_zero hc (m + 1) hf ω'
      (hvanish ω' hω') j hj y
  have h1 := mlrt_slice_eq_neg_zero_slice_add_rem hc k hf tx ω i
  have hk_val : mlrt c (m + 1) k f tx ω = 0 := hlower ω hω k (by omega) tx
  have htang : tangGradSphere (fun ω' ↦ mlrt c (m + 1) k f tx ω') ω i = 0 :=
    congrFun (tangGradSphere_eq_zero_of_eq_zero_on_sphereBall hω
      (differentiable_mlrt_dir hc k hf tx ω) (fun ω' hω' ↦ hlower ω' hω' k (by omega) tx)) i
  have hfun_k1 : (fun y ↦ mlrt c (m + 1) (k + 1) f y ω) = 0 :=
    funext fun y ↦ hlower ω hω (k + 1) (by omega) y
  rw [hk_val, htang, hfun_k1] at h1
  simp only [Pi.zero_apply, fderiv_zero, zero_apply, mul_zero, add_zero,
    Finset.sum_const_zero, sub_zero] at h1
  apply mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero m : (m + 1 : ℂ) ≠ 0)
  rw [h1]
  ring

/-- Specialization of `lemma2_7_slice_relation_gen` to symmetric `2`-tensor fields. -/
theorem lemma2_7_slice_relation {n : ℕ} {c : ℝ} (hc : 0 < c)
    {f : Spacetime n → (Spacetime n) [×2]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n 2 f) {ω₀ : SpaceVec n} {δ : ℝ}
    (hvanish : ∀ ω' ∈ sphereBall ω₀ δ, ∀ y : Spacetime n, mlrt c 2 2 f y ω' = 0)
    {k : ℕ} (hk : k ≤ 1) {ω : SpaceVec n} (hω : ω ∈ sphereBall ω₀ δ)
    (tx : Spacetime n) (i : Fin n) :
    mlrt c 1 k (fun y ↦ tensorSlice (f y) (Fin.succ i)) tx ω =
      -((c : ℂ) * (ω i : ℂ)) * mlrt c 1 k (fun y ↦ tensorSlice (f y) 0) tx ω :=
  lemma2_7_slice_relation_gen hc hf hvanish hk hω tx i

private lemma sum_coord_tang_cancel {n : ℕ} {ω : SpaceVec n} (hω : ‖ω‖ = 1) (c : ℂ)
    (V : Fin n → ℂ) :
    ∑ i : Fin n, (c * (ω i : ℂ)) * (V i - (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) * V j) = 0 := by
  have hsq := sum_sq_of_norm_one hω
  have h1 : (∑ i : Fin n, (ω i : ℂ) ^ 2) * ∑ j : Fin n, (ω j : ℂ) * V j =
      ∑ i : Fin n, (ω i : ℂ) ^ 2 * ∑ j : Fin n, (ω j : ℂ) * V j := Finset.sum_mul _ _ _
  have h2 : ∑ i : Fin n, (c * (ω i : ℂ)) * (V i - (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) * V j) =
      c * (∑ i : Fin n, (ω i : ℂ) * V i -
        (∑ i : Fin n, (ω i : ℂ) ^ 2) * ∑ j : Fin n, (ω j : ℂ) * V j) := by
    rw [h1, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h2, hsq, one_mul, sub_self, mul_zero]

private lemma tangGradSphere_coord_mul {n : ℕ} (c : ℝ) (G : SpaceVec n → ℂ)
    {ω : SpaceVec n} (hG : DifferentiableAt ℝ G ω) (i : Fin n) :
    DifferentiableAt ℝ (fun ω' ↦ -((c : ℂ) * (ω' i : ℂ)) * G ω') ω ∧
      tangGradSphere (fun ω' ↦ -((c : ℂ) * (ω' i : ℂ)) * G ω') ω i =
        -((c : ℂ) * (1 - (ω i : ℂ) ^ 2)) * G ω -
          ((c : ℂ) * (ω i : ℂ)) * tangGradSphere G ω i := by
  let L_i : SpaceVec n →L[ℝ] ℂ :=
    ((ContinuousLinearMap.lsmul ℂ ℂ (-(c : ℂ))).restrictScalars ℝ).comp
      (Complex.ofRealCLM.comp (EuclideanSpace.proj i))
  have hL_eq : ∀ ω' : SpaceVec n, -((c : ℂ) * (ω' i : ℂ)) = L_i ω' := fun ω' ↦ by
    simp [L_i, PiLp.proj_apply]
  have hmul : HasFDerivAt (fun ω' ↦ -((c : ℂ) * (ω' i : ℂ)) * G ω')
      (L_i ω • fderiv ℝ G ω + G ω • L_i) ω :=
    (L_i.hasFDerivAt.mul hG.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ω' ↦ by simp [hL_eq])
  refine ⟨hmul.differentiableAt, ?_⟩
  have hpd : ∀ p : Fin n,
      fderiv ℝ (fun ω' ↦ -((c : ℂ) * (ω' i : ℂ)) * G ω') ω (EuclideanSpace.single p (1 : ℝ)) =
      (if p = i then -(c : ℂ) else 0) * G ω -
        ((c : ℂ) * (ω i : ℂ)) * fderiv ℝ G ω (EuclideanSpace.single p (1 : ℝ)) := fun p ↦ by
    rw [hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, L_i, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.lsmul_apply,
      Complex.ofRealCLM_apply, PiLp.proj_apply, PiLp.single_apply]
    by_cases hp : p = i
    · subst hp; simp; ring
    · simp [hp, Ne.symm hp]
  rw [tangGradSphere_apply, tangGradSphere_apply]
  simp_rw [hpd]
  have hsum_delta : (∑ j : Fin n, (ω j : ℂ) *
      ((if j = i then -(c : ℂ) else 0) * G ω -
        ((c : ℂ) * (ω i : ℂ)) * fderiv ℝ G ω (EuclideanSpace.single j (1 : ℝ)))) =
      -(c : ℂ) * (ω i : ℂ) * G ω -
        ((c : ℂ) * (ω i : ℂ)) *
          ∑ j : Fin n, (ω j : ℂ) * fderiv ℝ G ω (EuclideanSpace.single j (1 : ℝ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_delta]
  simp only [↓reduceIte]
  ring

/-- Trace-minus-radial identity for second-order slices at `k = 0` under vanishing of
`mlrt c 2 2 f` on `sphereBall ω₀ δ`. -/
theorem preresult_1_zero {n : ℕ} {c : ℝ} (hc : 0 < c)
    {f : Spacetime n → (Spacetime n) [×2]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n 2 f) {ω₀ : SpaceVec n} {δ : ℝ}
    (hvanish : ∀ ω' ∈ sphereBall ω₀ δ, ∀ y : Spacetime n, mlrt c 2 2 f y ω' = 0)
    {ω : SpaceVec n} (hω : ω ∈ sphereBall ω₀ δ) (tx : Spacetime n) :
    ∑ i : Fin n, mlrt c 0 0 (fun y ↦ tensorSlice (tensorSlice (f y) (Fin.succ i)) (Fin.succ i))
        tx ω -
      ∑ i : Fin n, ∑ j : Fin n, (ω i : ℂ) * (ω j : ℂ) *
        mlrt c 0 0 (fun y ↦ tensorSlice (tensorSlice (f y) (Fin.succ i)) (Fin.succ j)) tx ω =
      ((c : ℂ) * (1 - (n : ℂ))) * mlrt c 1 0 (fun y ↦ tensorSlice (f y) 0) tx ω := by
  have hω1 : ‖ω‖ = 1 := ((mem_sphereBall_iff ω₀ δ ω).mp hω).1
  let g0 : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ := fun y ↦ tensorSlice (f y) 0
  have hg0 : IsSmoothCompactSymTensor n 1 g0 := hf.tensorSlice 0
  let G : SpaceVec n → ℂ := fun ω' ↦ mlrt c 1 0 g0 tx ω'
  have hG_diff : DifferentiableAt ℝ G ω := differentiable_mlrt_dir hc 0 hg0 tx ω
  have hrel0 : ∀ i : Fin n, ∀ ω' ∈ sphereBall ω₀ δ,
      mlrt c 1 0 (fun y ↦ tensorSlice (f y) (Fin.succ i)) tx ω' =
        -((c : ℂ) * (ω' i : ℂ)) * G ω' :=
    fun i ω' hω' ↦ lemma2_7_slice_relation hc hf hvanish (by omega) hω' tx i
  have hrel1 : ∀ i : Fin n, ∀ y : Spacetime n,
      mlrt c 1 1 (fun z ↦ tensorSlice (f z) (Fin.succ i)) y ω =
        -((c : ℂ) * (ω i : ℂ)) * mlrt c 1 1 g0 y ω :=
    fun i y ↦ lemma2_7_slice_relation hc hf hvanish (by omega) hω y i
  have hlhs : ∀ i : Fin n,
      tangGradSphere (fun ω' ↦ mlrt c 1 0 (fun y ↦ tensorSlice (f y) (Fin.succ i)) tx ω') ω i =
        mlrt c 0 0 (fun y ↦ tensorSlice (tensorSlice (f y) (Fin.succ i)) (Fin.succ i)) tx ω -
          (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
            mlrt c 0 0 (fun y ↦ tensorSlice (tensorSlice (f y) (Fin.succ i)) (Fin.succ j)) tx ω -
          ((c : ℂ) * (ω i : ℂ)) * (fderiv ℝ (fun y ↦ mlrt c 1 1 g0 y ω) tx
            (EuclideanSpace.single (Fin.succ i) (1 : ℝ)) -
            (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
              fderiv ℝ (fun y ↦ mlrt c 1 1 g0 y ω) tx
                (EuclideanSpace.single (Fin.succ j) (1 : ℝ))) := fun i ↦ by
    let gi : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ := fun y ↦ tensorSlice (f y) (Fin.succ i)
    have hgi : IsSmoothCompactSymTensor n 1 gi := hf.tensorSlice (Fin.succ i)
    have hrank : ∀ p : Fin n,
        fderiv ℝ (fun ω' ↦ mlrt c 1 0 gi tx ω') ω (EuclideanSpace.single p (1 : ℝ)) =
        mlrt c 0 0 (fun y ↦ tensorSlice (gi y) (Fin.succ p)) tx ω +
          fderiv ℝ (fun y ↦ mlrt c 1 1 gi y ω) tx
            (EuclideanSpace.single (Fin.succ p) (1 : ℝ)) := fun p ↦ by
      have hr := mlrt_rank_reducer hc 0 hgi p tx ω
      simp only [Nat.cast_zero, zero_add, one_mul] at hr
      rw [hr]
      ring
    have hdf_i : ∀ p : Fin n,
        fderiv ℝ (fun y ↦ mlrt c 1 1 gi y ω) tx (EuclideanSpace.single (Fin.succ p) (1 : ℝ)) =
        (-((c : ℂ) * (ω i : ℂ))) * fderiv ℝ (fun y ↦ mlrt c 1 1 g0 y ω) tx
            (EuclideanSpace.single (Fin.succ p) (1 : ℝ)) := by
      intro p
      have hfun_i : (fun y ↦ mlrt c 1 1 gi y ω) =
          fun y ↦ (-((c : ℂ) * (ω i : ℂ))) * mlrt c 1 1 g0 y ω := funext (hrel1 i)
      rw [hfun_i, ← dirDeriv_apply, dirDeriv_const_mul _ _ _ tx
        (differentiable_mlrt_spacetime hc 1 hg0 ω tx), dirDeriv_apply]
    rw [tangGradSphere_apply]
    dsimp only [gi] at hrank hdf_i
    simp_rw [hrank, hdf_i, mul_add, Finset.sum_add_distrib]
    have hpull : (∑ j : Fin n, (ω j : ℂ) * ((-((c : ℂ) * (ω i : ℂ))) *
        fderiv ℝ (fun y ↦ mlrt c 1 1 g0 y ω) tx
          (EuclideanSpace.single (Fin.succ j) (1 : ℝ)))) =
        (-((c : ℂ) * (ω i : ℂ))) * ∑ j : Fin n, (ω j : ℂ) *
          fderiv ℝ (fun y ↦ mlrt c 1 1 g0 y ω) tx
            (EuclideanSpace.single (Fin.succ j) (1 : ℝ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpull]
    ring
  have hrhs : ∀ i : Fin n,
      tangGradSphere (fun ω' ↦ -((c : ℂ) * (ω' i : ℂ)) * G ω') ω i =
        -((c : ℂ) * (1 - (ω i : ℂ) ^ 2)) * G ω -
          ((c : ℂ) * (ω i : ℂ)) * tangGradSphere G ω i :=
    fun i ↦ (tangGradSphere_coord_mul c G hG_diff i).2
  have heq_i : ∀ i : Fin n,
      tangGradSphere (fun ω' ↦ mlrt c 1 0 (fun y ↦ tensorSlice (f y) (Fin.succ i)) tx ω') ω i =
      tangGradSphere (fun ω' ↦ -((c : ℂ) * (ω' i : ℂ)) * G ω') ω i := fun i ↦
    congrFun (tangGradSphere_eq_of_eqOn_sphereBall hω
      (differentiable_mlrt_dir hc 0 (hf.tensorSlice (Fin.succ i)) tx ω)
      (tangGradSphere_coord_mul c G hG_diff i).1 (hrel0 i)) i
  have hsum_all := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = Finset.univ)
    fun i _ ↦ (hlhs i).symm.trans ((heq_i i).trans (hrhs i))
  have hkill_G : (∑ i : Fin n, ((c : ℂ) * (ω i : ℂ)) * tangGradSphere G ω i) = 0 := by
    calc (∑ i : Fin n, ((c : ℂ) * (ω i : ℂ)) * tangGradSphere G ω i)
        = (c : ℂ) * ∑ i : Fin n, (ω i : ℂ) * tangGradSphere G ω i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by rw [tangGradSphere_inner_eq_zero G hω1, mul_zero]
  have hrhs_simp : (∑ i : Fin n, (-((c : ℂ) * (1 - (ω i : ℂ) ^ 2)) * G ω -
      ((c : ℂ) * (ω i : ℂ)) * tangGradSphere G ω i)) =
      ((c : ℂ) * (1 - (n : ℂ))) * G ω := by
    rw [Finset.sum_sub_distrib, hkill_G, sub_zero, ← Finset.sum_mul]
    have hcoeff : ∑ i : Fin n, -((c : ℂ) * (1 - (ω i : ℂ) ^ 2)) = (c : ℂ) * (1 - (n : ℂ)) := by
      simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, sum_sq_of_norm_one hω1]
      ring
    rw [hcoeff]
  have hkill_x := sum_coord_tang_cancel hω1 (c : ℂ) fun j ↦
    fderiv ℝ (fun y ↦ mlrt c 1 1 g0 y ω) tx (EuclideanSpace.single (Fin.succ j) (1 : ℝ))
  have hlhs_simp : (∑ i : Fin n,
      (mlrt c 0 0 (fun y ↦ tensorSlice (tensorSlice (f y) (Fin.succ i)) (Fin.succ i)) tx ω -
        (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
          mlrt c 0 0 (fun y ↦ tensorSlice (tensorSlice (f y) (Fin.succ i)) (Fin.succ j)) tx ω -
        ((c : ℂ) * (ω i : ℂ)) * (fderiv ℝ (fun y ↦ mlrt c 1 1 g0 y ω) tx
          (EuclideanSpace.single (Fin.succ i) (1 : ℝ)) -
          (ω i : ℂ) * ∑ j : Fin n, (ω j : ℂ) *
            fderiv ℝ (fun y ↦ mlrt c 1 1 g0 y ω) tx
              (EuclideanSpace.single (Fin.succ j) (1 : ℝ))))) =
      ∑ i : Fin n,
          mlrt c 0 0 (fun y ↦ tensorSlice (tensorSlice (f y) (Fin.succ i)) (Fin.succ i)) tx ω -
        ∑ i : Fin n, ∑ j : Fin n, (ω i : ℂ) * (ω j : ℂ) *
          mlrt c 0 0 (fun y ↦ tensorSlice (tensorSlice (f y) (Fin.succ i)) (Fin.succ j))
            tx ω := by
    rw [Finset.sum_sub_distrib, hkill_x, sub_zero, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlhs_simp, hrhs_simp] at hsum_all
  exact hsum_all

end TangentialGradientAndSliceRelations

end Papers.arxiv_2510_18450
