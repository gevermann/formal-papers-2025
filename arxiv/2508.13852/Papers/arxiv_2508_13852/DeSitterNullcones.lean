module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis J. Alias, Josue Melendez, Matias
   Navarro, Didier A. Solis, "Codimension two spacelike submanifolds into null hypersurfaces of
   generalized Robertson-Walker spacetimes", arXiv:2508.13852, https://arxiv.org/abs/2508.13852v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.ConformalCompleteness
public import Papers.arxiv_2508_13852.DeSitter
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
import TauCeti.Geometry.Sphere.Connected

/-!
# Nullcones `Λ_α⁺ ⊂ 𝕊_1^{n+2}` and Spherical Classification (`arXiv:2508.13852`, §6.2)

Spherical conformal projection `Ψ : S → 𝕊ⁿ`, local diffeomorphism theorem (`thm:GCone`),
completeness/compactness and global isometry / conformal diffeomorphism classifications
for `2 ≤ n` (`prop:luisA6`, `rem` at L1389, and compact corollary at L1420).
See `DeSitterNullconesErrata` for the `n = 1` counterexamples (Erratum 2) and
`DeSitterSphereClassification` for the canonical embeddings (`ex:luisA3`–`ex:luisA5`)
and factorization theorems (`thm:luisA7`, L1558).
-/

public section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Module Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff EuclideanSpace InnerProductSpace Manifold TauCeti Topology

namespace Papers.arxiv_2508_13852

section SphericalMapAndLocalDiffeomorph

private lemma deSitterR_ne_zero_of_cone {n : ℕ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {x : ℝ × EuclideanSpace ℝ (Fin (n + 2))} (hx : x ∈ deSitterLightConeAlpha n α)
    (hloc : 0 < α → α < 1 →
      x ∈ deSitterLightConeAlphaNeg n α ∨ x ∈ deSitterLightConeAlphaPos n α) :
    deSitterR α x.1 ≠ 0 := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · exact deSitterR_ne_zero_of_mem_alpha_zero hx
  · rcases eq_or_lt_of_le hα.2 with rfl | hα1
    · exact deSitterR_ne_zero_of_mem_alpha_one hx
    · rcases hloc hα0 hα1 with hneg | hpos
      · exact deSitterR_ne_zero_of_mem_alphaNeg hα0 hneg
      · exact deSitterR_ne_zero_of_mem_alphaPos hα0 hpos

private lemma norm_init_eq_abs_deSitterR {n : ℕ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {x : ℝ × EuclideanSpace ℝ (Fin (n + 2))} (hx : x ∈ deSitterLightConeAlpha n α) :
    ‖((snocCLE (n + 1)).symm x.2).1‖ = |deSitterR α x.1| := by
  have hsq : ‖((snocCLE (n + 1)).symm x.2).1‖ ^ 2 = |deSitterR α x.1| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sq_abs]
    simpa [snocCLE_symm_apply_fst] using sum_sq_init_eq_deSitterR_sq hα hx
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

/-- Ambient spherical vector `(R(x₁))⁻¹ • (x₂, ..., x_{n+2})` associated with `x ∈ Λ_α⁺`. -/
def deSitterNullconeSphereVec (n : ℕ) (α : ℝ)
    (x : ℝ × EuclideanSpace ℝ (Fin (n + 2))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (deSitterR α x.1)⁻¹ • ((snocCLE (n + 1)).symm x.2).1

/-- Unfolding lemma for `deSitterNullconeSphereVec`. -/
lemma deSitterNullconeSphereVec_def (n : ℕ) (α : ℝ)
    (x : ℝ × EuclideanSpace ℝ (Fin (n + 2))) :
    deSitterNullconeSphereVec n α x =
      (deSitterR α x.1)⁻¹ • ((snocCLE (n + 1)).symm x.2).1 := by rfl

/-- When `x ∈ Λ_α⁺` avoids the throat `R(x₁) = 0`, `deSitterNullconeSphereVec n α x` lies on
the unit sphere `𝕊ⁿ`. -/
lemma deSitterNullconeSphereVec_mem_sphere {n : ℕ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {x : ℝ × EuclideanSpace ℝ (Fin (n + 2))} (hx : x ∈ deSitterLightConeAlpha n α)
    (hloc : 0 < α → α < 1 →
      x ∈ deSitterLightConeAlphaNeg n α ∨ x ∈ deSitterLightConeAlphaPos n α) :
    deSitterNullconeSphereVec n α x ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, deSitterNullconeSphereVec_def, norm_smul,
    Real.norm_eq_abs, abs_inv, norm_init_eq_abs_deSitterR hα hx]
  exact inv_mul_cancel₀ (abs_ne_zero.mpr (deSitterR_ne_zero_of_cone hα hx hloc))

/-- The spherical projection map `Ψ(p) = (R(ψ₁(p)))⁻¹ • (ψ₂(p), ..., ψ_{n+2}(p)) : S → 𝕊ⁿ`
of a submanifold factoring through `Λ_α⁺` (`Λ_{α,-}⁺` or `Λ_{α,+}⁺` when `0 < α < 1`). -/
def deSitterNullconeSphereMap (n : ℕ) (α : ℝ) {S : Type*}
    (ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2)))
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hcone : ∀ p : S, ψ p ∈ deSitterLightConeAlpha n α)
    (hloc : 0 < α → α < 1 →
      (∀ p : S, ψ p ∈ deSitterLightConeAlphaNeg n α) ∨
        (∀ p : S, ψ p ∈ deSitterLightConeAlphaPos n α))
    (p : S) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨deSitterNullconeSphereVec n α (ψ p),
    deSitterNullconeSphereVec_mem_sphere hα (hcone p)
      (fun h0 h1 ↦ (hloc h0 h1).imp (fun h ↦ h p) (fun h ↦ h p))⟩

/-- Coercion of `deSitterNullconeSphereMap` to `EuclideanSpace ℝ (Fin (n + 1))`. -/
@[simp, grind =]
lemma coe_deSitterNullconeSphereMap {n : ℕ} {α : ℝ} {S : Type*}
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hcone : ∀ p : S, ψ p ∈ deSitterLightConeAlpha n α)
    (hloc : 0 < α → α < 1 →
      (∀ p : S, ψ p ∈ deSitterLightConeAlphaNeg n α) ∨
        (∀ p : S, ψ p ∈ deSitterLightConeAlphaPos n α))
    (p : S) :
    (deSitterNullconeSphereMap n α ψ hα hcone hloc p : EuclideanSpace ℝ (Fin (n + 1))) =
      deSitterNullconeSphereVec n α (ψ p) := by rfl

private lemma contMDiff_deSitterR_fst
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S]
    {n : ℕ} (α : ℝ) {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hψ : ContMDiff I_S 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2))) ∞ ψ) :
    ContMDiff I_S 𝓘(ℝ) ∞ (fun p : S ↦ deSitterR α (ψ p).1) := by
  have hu : ContMDiff I_S 𝓘(ℝ) ∞ (fun p : S ↦ (ψ p).1) :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (n + 2)))).contDiff.contMDiff.comp hψ
  have heq : (fun p : S ↦ deSitterR α (ψ p).1) =
      (fun s : ℝ ↦ α * s - Real.sqrt (1 - α ^ 2)) ∘ (fun p : S ↦ (ψ p).1) :=
    funext fun p ↦ deSitterR_def α (ψ p).1
  rw [heq]
  exact ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff.comp hu

private lemma deSitterNullconeSphereMap_contMDiff
    {n : ℕ} {α : ℝ}
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hψ_sm : ContMDiff I_S 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2))) ∞ ψ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hcone : ∀ p : S, ψ p ∈ deSitterLightConeAlpha n α)
    (hloc : 0 < α → α < 1 →
      (∀ p : S, ψ p ∈ deSitterLightConeAlphaNeg n α) ∨
        (∀ p : S, ψ p ∈ deSitterLightConeAlphaPos n α)) :
    ContMDiff I_S (𝓡 n) ∞ (deSitterNullconeSphereMap n α ψ hα hcone hloc) := by
  let E_a := EuclideanSpace ℝ (Fin (n + 2))
  let E_n := EuclideanSpace ℝ (Fin (n + 1))
  let X : S → E_n := fun p ↦ ((snocCLE (n + 1)).symm (ψ p).2).1
  let R : S → ℝ := fun p ↦ deSitterR α (ψ p).1
  have hψ2_sm : ContMDiff I_S 𝓘(ℝ, E_a) ∞ (fun p ↦ (ψ p).2) :=
    (ContinuousLinearMap.snd ℝ ℝ E_a).contDiff.contMDiff.comp hψ_sm
  have hX_sm : ContMDiff I_S 𝓘(ℝ, E_n) ∞ X :=
    ((ContinuousLinearMap.fst ℝ E_n ℝ).comp
      (snocCLE (n + 1)).symm.toContinuousLinearMap).contDiff.contMDiff.comp hψ2_sm
  have hR_sm : ContMDiff I_S 𝓘(ℝ) ∞ R := contMDiff_deSitterR_fst α hψ_sm
  have hR_ne : ∀ p : S, R p ≠ 0 := fun p ↦
    deSitterR_ne_zero_of_cone hα (hcone p)
      (fun h0 h1 ↦ (hloc h0 h1).imp (fun h ↦ h p) (fun h ↦ h p))
  have hraw_sm : ContMDiff I_S 𝓘(ℝ, E_n) ∞
      (fun p ↦ deSitterNullconeSphereVec n α (ψ p)) :=
    (hR_sm.inv₀ hR_ne).smul hX_sm
  exact hraw_sm.codRestrict_sphere fun p ↦ deSitterNullconeSphereVec_mem_sphere hα (hcone p)
    (fun h0 h1 ↦ (hloc h0 h1).imp (fun h ↦ h p) (fun h ↦ h p))

private lemma deSitterNullconeSphereMap_pullback
    {n : ℕ} {α : ℝ}
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2)))) ψ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hcone : ∀ p : S, ψ p ∈ deSitterLightConeAlpha n α)
    (hloc : 0 < α → α < 1 →
      (∀ p : S, ψ p ∈ deSitterLightConeAlphaNeg n α) ∨
        (∀ p : S, ψ p ∈ deSitterLightConeAlphaPos n α))
    (p : S) (v w : TangentSpace I_S p) :
    inner ℝ
        (mfderiv I_S (𝓡 n) (deSitterNullconeSphereMap n α ψ hα hcone hloc) p v)
        (mfderiv I_S (𝓡 n) (deSitterNullconeSphereMap n α ψ hα hcone hloc) p w) =
      (deSitterR α (ψ p).1)⁻¹ ^ 2 * inner ℝ v w := by
  let E_a := EuclideanSpace ℝ (Fin (n + 2))
  let E_n := EuclideanSpace ℝ (Fin (n + 1))
  let u : S → ℝ := fun q ↦ (ψ q).1
  let X : S → E_n := fun q ↦ ((snocCLE (n + 1)).symm (ψ q).2).1
  let z : S → ℝ := fun q ↦ ((snocCLE (n + 1)).symm (ψ q).2).2
  let R : S → ℝ := fun q ↦ deSitterR α (u q)
  let raw : S → E_n := fun q ↦ deSitterNullconeSphereVec n α (ψ q)
  let Ψ := deSitterNullconeSphereMap n α ψ hα hcone hloc
  have hΨ_sm : ContMDiff I_S (𝓡 n) ∞ Ψ :=
    deSitterNullconeSphereMap_contMDiff hψ.contMDiff hα hcone hloc
  have hu_sm : ContMDiff I_S 𝓘(ℝ) ∞ u :=
    (ContinuousLinearMap.fst ℝ ℝ E_a).contDiff.contMDiff.comp hψ.contMDiff
  have hψ2_sm : ContMDiff I_S 𝓘(ℝ, E_a) ∞ (fun q ↦ (ψ q).2) :=
    (ContinuousLinearMap.snd ℝ ℝ E_a).contDiff.contMDiff.comp hψ.contMDiff
  have hX_sm : ContMDiff I_S 𝓘(ℝ, E_n) ∞ X :=
    ((ContinuousLinearMap.fst ℝ E_n ℝ).comp
      (snocCLE (n + 1)).symm.toContinuousLinearMap).contDiff.contMDiff.comp hψ2_sm
  have hz_sm : ContMDiff I_S 𝓘(ℝ) ∞ z :=
    ((ContinuousLinearMap.snd ℝ E_n ℝ).comp
      (snocCLE (n + 1)).symm.toContinuousLinearMap).contDiff.contMDiff.comp hψ2_sm
  have hR_sm : ContMDiff I_S 𝓘(ℝ) ∞ R := contMDiff_deSitterR_fst α hψ.contMDiff
  have hR_ne : ∀ q : S, R q ≠ 0 := fun q ↦
    deSitterR_ne_zero_of_cone hα (hcone q)
      (fun h0 h1 ↦ (hloc h0 h1).imp (fun h ↦ h q) (fun h ↦ h q))
  have hψ_d : MDifferentiableAt I_S 𝓘(ℝ, ℝ × E_a) ψ p := hψ.mdifferentiableAt p
  have hψ2_d : MDifferentiableAt I_S 𝓘(ℝ, E_a) (fun q ↦ (ψ q).2) p :=
    (hψ2_sm p).mdifferentiableAt (by simp)
  have hu_d : MDifferentiableAt I_S 𝓘(ℝ) u p := (hu_sm p).mdifferentiableAt (by simp)
  have hX_d : MDifferentiableAt I_S 𝓘(ℝ, E_n) X p := (hX_sm p).mdifferentiableAt (by simp)
  have hz_d : MDifferentiableAt I_S 𝓘(ℝ) z p := (hz_sm p).mdifferentiableAt (by simp)
  have hR_d : MDifferentiableAt I_S 𝓘(ℝ) R p := (hR_sm p).mdifferentiableAt (by simp)
  have hinv_d : MDifferentiableAt I_S 𝓘(ℝ) (fun q ↦ (R q)⁻¹) p :=
    ((hR_sm.inv₀ hR_ne) p).mdifferentiableAt (by simp)
  have hΨ_d : MDifferentiableAt I_S (𝓡 n) Ψ p := (hΨ_sm p).mdifferentiableAt (by simp)
  have hval_d : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E_n) ((↑) : Metric.sphere (0 : E_n) 1 → E_n) (Ψ p) :=
    (contMDiff_coe_sphere (m := 1) (Ψ p)).mdifferentiableAt one_ne_zero
  have hX_sq : ∀ q : S, inner ℝ (X q) (X q) = R q ^ 2 := fun q ↦ by
    rw [real_inner_self_eq_norm_sq, norm_init_eq_abs_deSitterR hα (hcone q), sq_abs]
  have hdR : ∀ ξ : TangentSpace I_S p,
      mvfderiv I_S R p ξ = α * mvfderiv I_S u p ξ := fun ξ ↦ by
    have heq : R = (fun s : ℝ ↦ α * s - Real.sqrt (1 - α ^ 2)) ∘ u :=
      funext fun q ↦ deSitterR_def α (u q)
    have hd1 : HasDerivAt (fun s : ℝ ↦ α * s - Real.sqrt (1 - α ^ 2)) α (u p) := by
      have h0 := ((hasDerivAt_id (u p)).const_mul α).sub
        (hasDerivAt_const (u p) (Real.sqrt (1 - α ^ 2)))
      rwa [mul_one, sub_zero] at h0
    have hc := DFunLike.congr_fun
      (TauCeti.mvfderiv_scalar_comp hu_d hd1.differentiableAt) ξ
    rw [heq]
    refine hc.trans ?_
    rw [smul_apply, smul_eq_mul, hd1.deriv]
  have hdz : ∀ ξ : TangentSpace I_S p,
      mvfderiv I_S z p ξ = Real.sqrt (1 - α ^ 2) * mvfderiv I_S u p ξ := fun ξ ↦ by
    have heq : z = (fun s : ℝ ↦ α + Real.sqrt (1 - α ^ 2) * s) ∘ u := funext fun q ↦ by
      dsimp only [z, Function.comp_apply]
      rw [snocCLE_symm_apply_snd]
      exact (mem_deSitterLightConeAlpha.mp (hcone q)).2.1
    have hd1 : HasDerivAt (fun s : ℝ ↦ α + Real.sqrt (1 - α ^ 2) * s)
        (Real.sqrt (1 - α ^ 2)) (u p) := by
      have h0 := (hasDerivAt_const (u p) α).add
        ((hasDerivAt_id (u p)).const_mul (Real.sqrt (1 - α ^ 2)))
      rwa [zero_add, mul_one] at h0
    have hc := DFunLike.congr_fun
      (TauCeti.mvfderiv_scalar_comp hu_d hd1.differentiableAt) ξ
    rw [heq]
    refine hc.trans ?_
    rw [smul_apply, smul_eq_mul, hd1.deriv]
  have h_inner_X : ∀ ξ : TangentSpace I_S p,
      inner ℝ (mvfderiv I_S X p ξ) (X p) = α * R p * mvfderiv I_S u p ξ := fun ξ ↦ by
    have heq : (fun q ↦ inner ℝ (X q) (X q)) = fun q ↦ R q ^ 2 := funext hX_sq
    have hl : mvfderiv I_S (fun q ↦ inner ℝ (X q) (X q)) p ξ =
        2 * inner ℝ (mvfderiv I_S X p ξ) (X p) := by
      rw [TauCeti.mvfderiv_inner_apply (𝕜 := ℝ) hX_d hX_d ξ, real_inner_comm (X p)]
      ring
    have hr : mvfderiv I_S (fun q ↦ R q ^ 2) p ξ = 2 * R p * mvfderiv I_S R p ξ := by
      have h := DFunLike.congr_fun
        (TauCeti.mvfderiv_scalar_comp hR_d (hasDerivAt_pow 2 (R p)).differentiableAt) ξ
      rw [smul_apply, smul_eq_mul, (hasDerivAt_pow 2 (R p)).deriv] at h
      exact h.trans (by ring)
    have htot := congrArg (fun f : S → ℝ ↦ mvfderiv I_S f p ξ) heq
    rw [hl, hr, hdR ξ] at htot
    linarith
  have hd_inv : ∀ ξ : TangentSpace I_S p,
      mvfderiv I_S (fun q ↦ (R q)⁻¹) p ξ = -(α * mvfderiv I_S u p ξ) / R p ^ 2 := fun ξ ↦ by
    have h := DFunLike.congr_fun
      (TauCeti.mvfderiv_scalar_comp hR_d (hasDerivAt_inv (hR_ne p)).differentiableAt) ξ
    rw [smul_apply, smul_eq_mul, (hasDerivAt_inv (hR_ne p)).deriv, hdR ξ] at h
    exact h.trans (by ring)
  have hd_raw : ∀ ξ : TangentSpace I_S p,
      mvfderiv I_S raw p ξ =
        (R p)⁻¹ • mvfderiv I_S X p ξ -
          ((α * mvfderiv I_S u p ξ) / R p ^ 2) • X p := fun ξ ↦ by
    change mvfderiv I_S ((fun q ↦ (R q)⁻¹) • X) p ξ = _
    rw [mvfderiv_smul hinv_d hX_d]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hd_inv ξ,
      neg_div, neg_smul, sub_eq_add_neg]
  have hd_sph : ∀ ξ : TangentSpace I_S p,
      mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E_n) 1 → E_n) (Ψ p)
        (mfderiv I_S (𝓡 n) Ψ p ξ) = mvfderiv I_S raw p ξ := fun ξ ↦ by
    have hc := mfderiv_comp_apply p hval_d hΨ_d ξ
    rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply, ← hc]
    rfl
  have hd_ψ : ∀ ξ : TangentSpace I_S p,
      (mvfderiv I_S ψ p ξ).1 = mvfderiv I_S u p ξ ∧
      (snocCLE (n + 1)).symm (mvfderiv I_S ψ p ξ).2 =
        (mvfderiv I_S X p ξ, mvfderiv I_S z p ξ) := fun ξ ↦ by
    have h1 : (mvfderiv I_S ψ p ξ).1 = mvfderiv I_S u p ξ := by
      have hc := (ContinuousLinearMap.fst ℝ ℝ E_a).mvfderiv_comp_apply hψ_d ξ
      simpa [u, Function.comp_def] using hc.symm
    have h2 : (mvfderiv I_S ψ p ξ).2 = mvfderiv I_S (fun q ↦ (ψ q).2) p ξ := by
      have hc := (ContinuousLinearMap.snd ℝ ℝ E_a).mvfderiv_comp_apply hψ_d ξ
      simpa [Function.comp_def] using hc.symm
    refine ⟨h1, ?_⟩
    rw [h2]
    have hcomp := (snocCLE (n + 1)).symm.toContinuousLinearMap.mvfderiv_comp_apply hψ2_d ξ
    have hf : ((snocCLE (n + 1)).symm ∘ fun q ↦ (ψ q).2) = fun q ↦ (X q, z q) := by
      ext q <;> rfl
    have hpair : mvfderiv I_S (fun q ↦ (X q, z q)) p ξ =
        (mvfderiv I_S X p ξ, mvfderiv I_S z p ξ) := by
      have hx1 := (ContinuousLinearMap.fst ℝ E_n ℝ).mvfderiv_comp_apply (hX_d.prodMk_space hz_d) ξ
      have hz1 := (ContinuousLinearMap.snd ℝ E_n ℝ).mvfderiv_comp_apply (hX_d.prodMk_space hz_d) ξ
      exact Prod.ext hx1.symm hz1.symm
    exact hcomp.symm.trans ((DFunLike.congr_fun (congrArg (mvfderiv I_S · p) hf) ξ).trans hpair)
  have h_imm : inner ℝ v w =
      inner ℝ (mvfderiv I_S X p v) (mvfderiv I_S X p w) -
        α ^ 2 * (mvfderiv I_S u p v * mvfderiv I_S u p w) := by
    rw [← hψ.inner_mfderiv p v w, minkowskiMetric_apply]
    change minkowskiBilinCLM E_a (mvfderiv I_S ψ p v) (mvfderiv I_S ψ p w) = _
    rw [minkowskiBilinCLM_apply, inner_snocCLE_symm (n + 1)]
    obtain ⟨hv1, hv2⟩ := hd_ψ v
    obtain ⟨hw1, hw2⟩ := hd_ψ w
    rw [hv1, hv2, hw1, hw2]
    dsimp only
    rw [hdz v, hdz w]
    have hsq : Real.sqrt (1 - α ^ 2) * Real.sqrt (1 - α ^ 2) = 1 - α ^ 2 :=
      Real.mul_self_sqrt (by nlinarith [hα.1, hα.2])
    calc inner ℝ (mvfderiv I_S X p v) (mvfderiv I_S X p w) +
          Real.sqrt (1 - α ^ 2) * mvfderiv I_S u p v *
            (Real.sqrt (1 - α ^ 2) * mvfderiv I_S u p w) -
          mvfderiv I_S u p v * mvfderiv I_S u p w
        = inner ℝ (mvfderiv I_S X p v) (mvfderiv I_S X p w) +
            (Real.sqrt (1 - α ^ 2) * Real.sqrt (1 - α ^ 2) - 1) *
              (mvfderiv I_S u p v * mvfderiv I_S u p w) := by ring
      _ = inner ℝ (mvfderiv I_S X p v) (mvfderiv I_S X p w) -
            α ^ 2 * (mvfderiv I_S u p v * mvfderiv I_S u p w) := by rw [hsq]; ring
  rw [TauCeti.inner_tangentSpace_sphere, hd_sph v, hd_sph w, hd_raw v, hd_raw w]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hX_sq p]
  have h_inner_X_w : inner ℝ (X p) (mvfderiv I_S X p w) = α * R p * mvfderiv I_S u p w :=
    (real_inner_comm _ _).trans (h_inner_X w)
  rw [h_inner_X v, h_inner_X_w, h_imm]
  have hR0 : deSitterR α (ψ p).1 ≠ 0 := hR_ne p
  dsimp only [R, u]
  field_simp [hR0]
  ring

/-- **Theorem (`\label{thm:GCone}`, L1300–1373)**: Let `ψ : S → Λ_α⁺ ⊂ 𝕊_1^{n+2}` be a
codimension-two spacelike submanifold (`α ∈ [0, 1]`; contained in `Λ_{α,-}⁺` or `Λ_{α,+}⁺` when
`0 < α < 1`). Then the spherical projection `Ψ : S → 𝕊ⁿ` satisfies
`Ψ^* g_{𝕊ⁿ} = (R(ψ₁))⁻² g_S` and is a smooth local diffeomorphism. -/
theorem thm_6_4_localDiffeomorph_sphere
    (n : ℕ) (α : ℝ)
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
    (hdim : Module.finrank ℝ E_S = n)
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2)))) ψ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hcone : ∀ p : S, ψ p ∈ deSitterLightConeAlpha n α)
    (hloc : 0 < α → α < 1 →
      (∀ p : S, ψ p ∈ deSitterLightConeAlphaNeg n α) ∨
        (∀ p : S, ψ p ∈ deSitterLightConeAlphaPos n α)) :
    let Ψ := deSitterNullconeSphereMap n α ψ hα hcone hloc
    (∀ (p : S) (v w : TangentSpace I_S p),
      inner ℝ (mfderiv I_S (𝓡 n) Ψ p v) (mfderiv I_S (𝓡 n) Ψ p w) =
        (deSitterR α (ψ p).1)⁻¹ ^ 2 * inner ℝ v w) ∧
      IsLocalDiffeomorph I_S (𝓡 n) ∞ Ψ := by
  intro Ψ
  have hsm := deSitterNullconeSphereMap_contMDiff hψ.contMDiff hα hcone hloc
  have hpb := deSitterNullconeSphereMap_pullback hψ hα hcone hloc
  refine ⟨hpb, isLocalDiffeomorph_iff.mpr fun p ↦ ?_⟩
  have hR0 : deSitterR α (ψ p).1 ≠ 0 :=
    deSitterR_ne_zero_of_cone hα (hcone p)
      (fun h0 h1 ↦ (hloc h0 h1).imp (fun h ↦ h p) (fun h ↦ h p))
  have hinj : Function.Injective (mfderiv I_S (𝓡 n) Ψ p) := fun v w hvw ↦ by
    have h0 : mfderiv I_S (𝓡 n) Ψ p (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    have hinner := hpb p (v - w) (v - w)
    rw [h0, inner_zero_left] at hinner
    have hcoeff : ((deSitterR α (ψ p).1)⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hR0)
    have hii : inner ℝ (v - w) (v - w) = 0 := (mul_eq_zero.mp hinner.symm).resolve_left hcoeff
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hii)
  have hdim_target : Module.finrank ℝ E_S = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
    hdim.trans finrank_euclideanSpace_fin.symm
  exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hsm.contMDiffOn isOpen_univ (mem_univ p)
    BoundarylessManifold.isInteriorPoint (by simp) hinj hdim_target

end SphericalMapAndLocalDiffeomorph

section Proposition66AndCorollary67

private lemma prop_6_6_finish
    {n : ℕ} {α : ℝ}
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S]
    [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hcone : ∀ p : S, ψ p ∈ deSitterLightConeAlpha n α)
    (hloc : 0 < α → α < 1 →
      (∀ p : S, ψ p ∈ deSitterLightConeAlphaNeg n α) ∨
        (∀ p : S, ψ p ∈ deSitterLightConeAlphaPos n α))
    (Φ : S ≃ₘ^∞⟮I_S, 𝓡 n⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (hΦ : ⇑Φ = deSitterNullconeSphereMap n α ψ hα hcone hloc)
    (hpb : ∀ (p : S) (v w : TangentSpace I_S p),
      inner ℝ
          (mfderiv I_S (𝓡 n) (deSitterNullconeSphereMap n α ψ hα hcone hloc) p v)
          (mfderiv I_S (𝓡 n) (deSitterNullconeSphereMap n α ψ hα hcone hloc) p w) =
        (deSitterR α (ψ p).1)⁻¹ ^ 2 * inner ℝ v w) :
    CompactSpace S ∧
      ∃ Φ' : S ≃ₘ^∞⟮I_S, 𝓡 n⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
        (∀ p : S, (Φ' p : EuclideanSpace ℝ (Fin (n + 1))) = deSitterNullconeSphereVec n α (ψ p)) ∧
        ∀ (p : S) (v w : TangentSpace I_S p),
          inner ℝ (mfderiv I_S (𝓡 n) Φ' p v) (mfderiv I_S (𝓡 n) Φ' p w) =
            (deSitterR α (ψ p).1)⁻¹ ^ 2 * inner ℝ v w := by
  have _ : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  refine ⟨Φ.symm.toHomeomorph.compactSpace, Φ, fun p ↦ ?_, fun p v w ↦ ?_⟩
  · exact (congrArg Subtype.val (congrFun hΦ p)).trans
      (coe_deSitterNullconeSphereMap hα hcone hloc p)
  · have hderiv := congrArg (fun f : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      inner ℝ (mfderiv I_S (𝓡 n) f p v) (mfderiv I_S (𝓡 n) f p w)) hΦ
    exact hderiv.trans (hpb p v w)

/-- **Proposition 6.6(a) (`prop:luisA6`, `2 ≤ n`, `α = 0`)**: Any complete connected spacelike
`n`-submanifold (`2 ≤ n`) factoring through `Λ₀⁺ ⊂ 𝕊_1^{n+2}` is compact and globally isometric to
the round sphere `𝕊ⁿ` via `deSitterNullconeSphereVec`. -/
theorem prop_6_6_a
    (n : ℕ) (hn : 2 ≤ n)
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
    {S : Type*} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
    [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompleteSpace S]
    (hdim : Module.finrank ℝ E_S = n)
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2)))) ψ)
    (hcone : ∀ p : S, ψ p ∈ deSitterLightConeAlpha n 0) :
    CompactSpace S ∧
      ∃ Φ : TauCeti.RiemannianIsometry I_S (𝓡 n) S
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
        ∀ p : S, (Φ p : EuclideanSpace ℝ (Fin (n + 1))) = deSitterNullconeSphereVec n 0 (ψ p) := by
  let hloc : (0 : ℝ) < 0 → (0 : ℝ) < 1 →
      (∀ p : S, ψ p ∈ deSitterLightConeAlphaNeg n 0) ∨
        (∀ p : S, ψ p ∈ deSitterLightConeAlphaPos n 0) :=
    fun h0 _ ↦ False.elim (lt_irrefl 0 h0)
  let hα0 : (0 : ℝ) ∈ Set.Icc 0 1 := Set.left_mem_Icc.mpr zero_le_one
  let Ψ := deSitterNullconeSphereMap n 0 ψ hα0 hcone hloc
  have hpb_loc := thm_6_4_localDiffeomorph_sphere n 0 hdim hψ hα0 hcone hloc
  have hsm := deSitterNullconeSphereMap_contMDiff hψ.contMDiff hα0 hcone hloc
  have hinner : ∀ (p : S) (v w : TangentSpace I_S p),
      inner ℝ (mfderiv I_S (𝓡 n) Ψ p v) (mfderiv I_S (𝓡 n) Ψ p w) = inner ℝ v w := fun p v w ↦ by
    simpa [deSitterR_zero] using hpb_loc.1 p v w
  have hiso_loc : IsLocalRiemannianIsometry I_S (𝓡 n) Ψ :=
    ⟨hsm, fun p ↦ (hpb_loc.2 p).isInvertible_mfderiv (by simp), hinner⟩
  have _ : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace hn
  obtain ⟨Φ, hΦ⟩ := RiemannianGeometry.riemannianIsometry_of_isLocalRiemannianIsometry hiso_loc
  have _ : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact ⟨Φ.toDiffeomorph.symm.toHomeomorph.compactSpace, Φ, fun p ↦
    (congrArg Subtype.val (congrFun hΦ p)).trans (coe_deSitterNullconeSphereMap hα0 hcone hloc p)⟩

/-- **Proposition 6.6(b) (`prop:luisA6`, `2 ≤ n`, `0 < α < 1`, `Λ_{α,-}⁺`)**: Any complete
connected spacelike `n`-submanifold (`2 ≤ n`) factoring through `Λ_{α,-}⁺ ⊂ 𝕊_1^{n+2}` is compact
and conformally diffeomorphic to the round sphere `𝕊ⁿ` with conformal factor `R(ψ₁)⁻²`. -/
theorem prop_6_6_b
    (n : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
    {S : Type*} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun p : S ↦ TangentSpace I_S p)]
    [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompleteSpace S]
    (hdim : Module.finrank ℝ E_S = n)
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2)))) ψ)
    (hcone : ∀ p : S, ψ p ∈ deSitterLightConeAlphaNeg n α) :
    CompactSpace S ∧
      ∃ Φ : S ≃ₘ^∞⟮I_S, 𝓡 n⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
        (∀ p : S, (Φ p : EuclideanSpace ℝ (Fin (n + 1))) = deSitterNullconeSphereVec n α (ψ p)) ∧
        ∀ (p : S) (v w : TangentSpace I_S p),
          inner ℝ (mfderiv I_S (𝓡 n) Φ p v) (mfderiv I_S (𝓡 n) Φ p w) =
            (deSitterR α (ψ p).1)⁻¹ ^ 2 * inner ℝ v w := by
  let hcone' : ∀ p : S, ψ p ∈ deSitterLightConeAlpha n α :=
    fun p ↦ (mem_deSitterLightConeAlphaNeg.mp (hcone p)).1
  let hloc : 0 < α → α < 1 →
      (∀ p : S, ψ p ∈ deSitterLightConeAlphaNeg n α) ∨
        (∀ p : S, ψ p ∈ deSitterLightConeAlphaPos n α) := fun _ _ ↦ Or.inl hcone
  have hΨ_sm := deSitterNullconeSphereMap_contMDiff hψ.contMDiff
    (Set.Ioo_subset_Icc_self hα) hcone' hloc
  have hpb := deSitterNullconeSphereMap_pullback hψ (Set.Ioo_subset_Icc_self hα) hcone' hloc
  let ρ : S → ℝ := fun p ↦ -(deSitterR α (ψ p).1)⁻¹
  have hR_neg : ∀ p : S, deSitterR α (ψ p).1 < 0 := fun p ↦
    deSitterR_neg_of_mem_alphaNeg hα.1 (hcone p)
  have hρ_pos : ∀ p : S, 0 < ρ p := fun p ↦ neg_pos.mpr (inv_lt_zero.mpr (hR_neg p))
  have hρ_sm : ContMDiff I_S 𝓘(ℝ) ∞ ρ :=
    ((contMDiff_deSitterR_fst α hψ.contMDiff).inv₀ fun p ↦ (hR_neg p).ne).neg
  have hconf : ∀ (p : S) (v w : TangentSpace I_S p),
      inner ℝ (mfderiv I_S (𝓡 n) (deSitterNullconeSphereMap n α ψ (Set.Ioo_subset_Icc_self hα)
        hcone' hloc) p v)
        (mfderiv I_S (𝓡 n) (deSitterNullconeSphereMap n α ψ (Set.Ioo_subset_Icc_self hα)
          hcone' hloc) p w) = ρ p ^ 2 * inner ℝ v w := fun p v w ↦ by
    simpa [ρ, neg_sq] using hpb p v w
  have hsqrt_pos : 0 < Real.sqrt (1 - α ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hα.1, hα.2])
  have hc_le : ∀ p : S, (Real.sqrt (1 - α ^ 2))⁻¹ ≤ ρ p := fun p ↦ by
    have hu_pos : 0 < (ψ p).1 := (mem_deSitterLightConeAlpha.mp (hcone' p)).2.2
    have hlt : -deSitterR α (ψ p).1 < Real.sqrt (1 - α ^ 2) := by
      rw [deSitterR_def]; nlinarith [hα.1]
    simpa [ρ, inv_neg] using inv_anti₀ (neg_pos.mpr (hR_neg p)) hlt.le
  have _ : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace hn
  obtain ⟨Φ, hΦ⟩ := RiemannianGeometry.conformalDiffeomorph_of_pullback_eq_sq_of_le
    (hdim.trans finrank_euclideanSpace_fin.symm) hΨ_sm hρ_sm hρ_pos hconf
    (inv_pos.mpr hsqrt_pos) hc_le
  exact prop_6_6_finish (Set.Ioo_subset_Icc_self hα) hcone' hloc Φ hΦ hpb

/-- **Proposition 6.6(c) (`prop:luisA6`, `2 ≤ n`, `0 < α < 1`, `Λ_{α,+}⁺`)**: Any complete
connected spacelike `n`-submanifold (`2 ≤ n`) factoring through `Λ_{α,+}⁺ ⊂ 𝕊_1^{n+2}` such that
`u = ψ₁` satisfies `u(p) ≤ C r(p) log r(p)` for large distance is compact and conformally
diffeomorphic to `𝕊ⁿ` with conformal factor `R(ψ₁)⁻²`. -/
theorem prop_6_6_c
    (n : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
    {S : Type*} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun p : S ↦ TangentSpace I_S p)]
    [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompleteSpace S]
    (hdim : Module.finrank ℝ E_S = n)
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2)))) ψ)
    (hcone : ∀ p : S, ψ p ∈ deSitterLightConeAlphaPos n α)
    (o : S) {C R₀ : ℝ} (hC : 0 < C) (hR₀ : 1 < R₀)
    (hbound : ∀ p : S, R₀ ≤ dist o p → (ψ p).1 ≤ C * dist o p * Real.log (dist o p)) :
    CompactSpace S ∧
      ∃ Φ : S ≃ₘ^∞⟮I_S, 𝓡 n⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
        (∀ p : S, (Φ p : EuclideanSpace ℝ (Fin (n + 1))) = deSitterNullconeSphereVec n α (ψ p)) ∧
        ∀ (p : S) (v w : TangentSpace I_S p),
          inner ℝ (mfderiv I_S (𝓡 n) Φ p v) (mfderiv I_S (𝓡 n) Φ p w) =
            (deSitterR α (ψ p).1)⁻¹ ^ 2 * inner ℝ v w := by
  let hcone' : ∀ p : S, ψ p ∈ deSitterLightConeAlpha n α :=
    fun p ↦ (mem_deSitterLightConeAlphaPos.mp (hcone p)).1
  let hloc : 0 < α → α < 1 →
      (∀ p : S, ψ p ∈ deSitterLightConeAlphaNeg n α) ∨
        (∀ p : S, ψ p ∈ deSitterLightConeAlphaPos n α) := fun _ _ ↦ Or.inr hcone
  have hΨ_sm := deSitterNullconeSphereMap_contMDiff hψ.contMDiff
    (Set.Ioo_subset_Icc_self hα) hcone' hloc
  have hpb := deSitterNullconeSphereMap_pullback hψ (Set.Ioo_subset_Icc_self hα) hcone' hloc
  let ρ : S → ℝ := fun p ↦ (deSitterR α (ψ p).1)⁻¹
  have hR_pos : ∀ p : S, 0 < deSitterR α (ψ p).1 := fun p ↦
    deSitterR_pos_of_mem_alphaPos hα.1 (hcone p)
  have hρ_pos : ∀ p : S, 0 < ρ p := fun p ↦ inv_pos.mpr (hR_pos p)
  have hρ_sm : ContMDiff I_S 𝓘(ℝ) ∞ ρ :=
    (contMDiff_deSitterR_fst α hψ.contMDiff).inv₀ fun p ↦ (hR_pos p).ne'
  have hR_le : ∀ p : S, R₀ ≤ dist o p →
      deSitterR α (ψ p).1 ≤ (α * C) * dist o p * Real.log (dist o p) := fun p hp ↦ by
    have h1 : deSitterR α (ψ p).1 ≤ α * (ψ p).1 := by
      rw [deSitterR_def]; linarith [Real.sqrt_nonneg (1 - α ^ 2)]
    have h2 : α * (ψ p).1 ≤ α * (C * dist o p * Real.log (dist o p)) :=
      mul_le_mul_of_nonneg_left (hbound p hp) hα.1.le
    linarith
  have _ : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace hn
  obtain ⟨Φ, hΦ⟩ := RiemannianGeometry.conformalDiffeomorph_of_pullback_eq_sq
    (hdim.trans finrank_euclideanSpace_fin.symm) hΨ_sm hρ_sm hρ_pos hpb o
    (inv_pos.mpr (mul_pos hα.1 hC)) hR₀ fun p hp ↦ by
      rw [div_eq_mul_inv, ← mul_inv]
      exact inv_anti₀ (hR_pos p) ((hR_le p hp).trans_eq (by ring))
  exact prop_6_6_finish (Set.Ioo_subset_Icc_self hα) hcone' hloc Φ hΦ hpb

/-- **Proposition 6.6(c), bounded-above specialization (L1389)**: The Aviles–McOwen hypothesis of
`prop_6_6_c` holds automatically whenever `u = ψ₁` is bounded above (`BddAbove (Set.range u)`). -/
theorem prop_6_6_c_of_bddAbove
    (n : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
    {S : Type*} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun p : S ↦ TangentSpace I_S p)]
    [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompleteSpace S]
    (hdim : Module.finrank ℝ E_S = n)
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2)))) ψ)
    (hcone : ∀ p : S, ψ p ∈ deSitterLightConeAlphaPos n α)
    (hbdd : BddAbove (Set.range fun p : S ↦ (ψ p).1)) :
    CompactSpace S ∧
      ∃ Φ : S ≃ₘ^∞⟮I_S, 𝓡 n⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
        (∀ p : S, (Φ p : EuclideanSpace ℝ (Fin (n + 1))) = deSitterNullconeSphereVec n α (ψ p)) ∧
        ∀ (p : S) (v w : TangentSpace I_S p),
          inner ℝ (mfderiv I_S (𝓡 n) Φ p v) (mfderiv I_S (𝓡 n) Φ p w) =
            (deSitterR α (ψ p).1)⁻¹ ^ 2 * inner ℝ v w := by
  obtain ⟨o⟩ := ‹ConnectedSpace S›.toNonempty
  obtain ⟨M, hM⟩ := hbdd
  refine prop_6_6_c n hn α hα hdim hψ hcone o (lt_of_lt_of_le zero_lt_one (le_max_right M 1))
    (Real.one_lt_exp_iff.mpr zero_lt_one) fun p hp ↦ ?_
  have hlog : 1 ≤ Real.log (dist o p) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hp
  have hr : 1 ≤ dist o p := (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans hp
  have hm1_nn : 0 ≤ max M 1 := le_trans zero_le_one (le_max_right M 1)
  have hprod : 1 ≤ dist o p * Real.log (dist o p) := by nlinarith
  exact (hM (Set.mem_range_self p)).trans
    ((le_max_left M 1).trans ((le_mul_of_one_le_right hm1_nn hprod).trans_eq (by ring)))

private lemma exists_bound_of_ereal_limsup_lt_top {α : Type*} {l : Filter α} {u : α → ℝ}
    (hlt : Filter.limsup (fun a ↦ (u a : EReal)) l < ⊤) :
    ∃ b : ℝ, ∀ᶠ a in l, u a ≤ b := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, Filter.limsup (fun a ↦ (u a : EReal)) l < (c : EReal) := by
    cases h : Filter.limsup (fun a ↦ (u a : EReal)) l with
    | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
    | top => exact False.elim (lt_irrefl ⊤ (h ▸ hlt))
    | coe x => exact ⟨x + 1, by simpa [h] using EReal.coe_lt_coe_iff.mpr (lt_add_one x)⟩
  exact ⟨c, Filter.eventually_lt_of_limsup_lt hc |>.mono fun _ ha ↦ (EReal.coe_lt_coe_iff.mp ha).le⟩

/-- **Proposition 6.6(c), `limsup` specialization (L1389)**: The Aviles–McOwen hypothesis holds
whenever `limsup_{r → ∞} u / (r log r) < +∞`. -/
theorem prop_6_6_c_of_limsup
    (n : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
    {S : Type*} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun p : S ↦ TangentSpace I_S p)]
    [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompleteSpace S]
    (hdim : Module.finrank ℝ E_S = n)
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2)))) ψ)
    (hcone : ∀ p : S, ψ p ∈ deSitterLightConeAlphaPos n α)
    (o : S)
    (hlim : Filter.limsup
      (fun p : S ↦ (((ψ p).1 / (dist o p * Real.log (dist o p))) : EReal))
      (Filter.comap (dist o) Filter.atTop) < ⊤) :
    CompactSpace S ∧
      ∃ Φ : S ≃ₘ^∞⟮I_S, 𝓡 n⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
        (∀ p : S, (Φ p : EuclideanSpace ℝ (Fin (n + 1))) = deSitterNullconeSphereVec n α (ψ p)) ∧
        ∀ (p : S) (v w : TangentSpace I_S p),
          inner ℝ (mfderiv I_S (𝓡 n) Φ p v) (mfderiv I_S (𝓡 n) Φ p w) =
            (deSitterR α (ψ p).1)⁻¹ ^ 2 * inner ℝ v w := by
  obtain ⟨b, hb⟩ := exists_bound_of_ereal_limsup_lt_top hlim
  rw [Filter.eventually_comap, Filter.eventually_atTop] at hb
  obtain ⟨R₁, hR₁⟩ := hb
  refine prop_6_6_c n hn α hα hdim hψ hcone o (lt_of_lt_of_le zero_lt_one (le_max_right b 1))
    (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) (le_max_right R₁ _)) fun p hp ↦ ?_
  have h1 : R₁ ≤ dist o p := (le_max_left R₁ _).trans hp
  have h2 : Real.exp 1 ≤ dist o p := (le_max_right R₁ _).trans hp
  have hlog : 1 ≤ Real.log (dist o p) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h2
  have hden_pos : 0 < dist o p * Real.log (dist o p) :=
    mul_pos (lt_of_lt_of_le (Real.exp_pos 1) h2) (lt_of_lt_of_le zero_lt_one hlog)
  exact ((div_le_iff₀ hden_pos).mp
    ((hR₁ (dist o p) h1 p rfl).trans (le_max_left b 1))).trans_eq (by ring)

/-- **Corollary (L1420–1423, `2 ≤ n`)**: Every compact connected codimension-two spacelike
`n`-submanifold (`2 ≤ n`) factoring through `Λ_α⁺ ⊂ 𝕊_1^{n+2}` (`Λ_{α,-}⁺` or `Λ_{α,+}⁺` when
`0 < α < 1`) is conformally diffeomorphic to the round sphere `𝕊ⁿ`. -/
theorem cor_6_7_compact_conformal
    (n : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
    {S : Type*} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun p : S ↦ TangentSpace I_S p)]
    [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompactSpace S]
    (hdim : Module.finrank ℝ E_S = n)
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2)))) ψ)
    (hcone : ∀ p : S, ψ p ∈ deSitterLightConeAlpha n α)
    (hloc : 0 < α → α < 1 →
      (∀ p : S, ψ p ∈ deSitterLightConeAlphaNeg n α) ∨
        (∀ p : S, ψ p ∈ deSitterLightConeAlphaPos n α)) :
    ∃ Φ : S ≃ₘ^∞⟮I_S, 𝓡 n⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      ∀ (p : S) (v w : TangentSpace I_S p),
        inner ℝ (mfderiv I_S (𝓡 n) Φ p v) (mfderiv I_S (𝓡 n) Φ p w) =
          (deSitterR α (ψ p).1)⁻¹ ^ 2 * inner ℝ v w := by
  have _ : CompleteSpace S := inferInstance
  have hbdd : BddAbove (Set.range fun p : S ↦ (ψ p).1) :=
    Set.image_univ ▸ (isCompact_univ.image hψ.contMDiff.continuous.fst).bddAbove
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · obtain ⟨_, Φ, _⟩ := prop_6_6_a n hn hdim hψ hcone
    exact ⟨Φ.toDiffeomorph, fun p v w ↦ by
      simp [deSitterR_zero, Φ.inner_mfderiv p v w]⟩
  · rcases eq_or_lt_of_le hα.2 with rfl | hα1
    · have hcone_std : ∀ p : S, ψ p ∈ deSitterLightConeStd n := fun p ↦
        deSitterLightConeAlpha_one_eq_std n ▸ hcone p
      have hpb := (thm_6_4_localDiffeomorph_sphere n 1 hdim hψ hα hcone hloc).1
      obtain ⟨M, hM⟩ := hbdd
      let Ψ := deSitterNullconeSphereMap n 1 ψ hα hcone hloc
      have hΨ_sm := deSitterNullconeSphereMap_contMDiff hψ.contMDiff hα hcone hloc
      let ρ : S → ℝ := fun p ↦ ((ψ p).1)⁻¹
      have hu_pos : ∀ p : S, 0 < (ψ p).1 := fun p ↦ (mem_deSitterLightConeStd.mp (hcone_std p)).2.2
      have hM_pos : 0 < M := lt_of_lt_of_le (hu_pos (Classical.arbitrary S))
        (hM (Set.mem_range_self _))
      have hu_sm : ContMDiff I_S 𝓘(ℝ) ∞ (fun p : S ↦ (ψ p).1) :=
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (n + 2)))).contDiff.contMDiff.comp
          hψ.contMDiff
      have hρ_sm : ContMDiff I_S 𝓘(ℝ) ∞ ρ := hu_sm.inv₀ fun p ↦ (hu_pos p).ne'
      have _ : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
        TauCeti.simplyConnectedSpace_sphere_euclideanSpace hn
      obtain ⟨Φ, hΦ⟩ := RiemannianGeometry.conformalDiffeomorph_of_pullback_eq_sq_of_le
        (hdim.trans finrank_euclideanSpace_fin.symm) hΨ_sm hρ_sm
        (fun p ↦ inv_pos.mpr (hu_pos p))
        (fun p v w ↦ by simpa [ρ, deSitterR_one] using hpb p v w) (inv_pos.mpr hM_pos)
        fun p ↦ inv_anti₀ (hu_pos p) (hM (Set.mem_range_self p))
      exact ⟨Φ, fun p v w ↦ by
        have hderiv := congrArg (fun f : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
          inner ℝ (mfderiv I_S (𝓡 n) f p v) (mfderiv I_S (𝓡 n) f p w)) hΦ
        exact hderiv.trans (hpb p v w)⟩
    · rcases hloc hα0 hα1 with hneg | hpos
      · obtain ⟨_, Φ, _, hpb⟩ := prop_6_6_b n hn α ⟨hα0, hα1⟩ hdim hψ hneg
        exact ⟨Φ, hpb⟩
      · obtain ⟨_, Φ, _, hpb⟩ := prop_6_6_c_of_bddAbove n hn α ⟨hα0, hα1⟩ hdim hψ hpos hbdd
        exact ⟨Φ, hpb⟩

end Proposition66AndCorollary67

end Papers.arxiv_2508_13852

end
