/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Cie\'slak, Micha{\l} Gaczkowski,
   Wojciech Kry\'nski, "A functional inequality between Hessians in spaces with non-zero
   curvature", arXiv:2506.07292 (v2), https://arxiv.org/abs/2506.07292v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07292.FunctionalInequality
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature

import PaperLib.Geometry.Riemannian.SphereLaplacian
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Errata Counterexamples and Intended-Domain Non-Vacuity Witnesses (`arXiv:2506.07292`)

Provides two classes of machine-checked witnesses for the formalization of
Tomasz Cieślak, Michał Gaczkowski, and Wojciech Kryński, *A functional inequality between Hessians
in spaces with non-zero curvature* (`arXiv:2506.07292`):

1. **Disproofs of printed source discrepancies**:
   * `Papers.arxiv_2506_07292.erratum_byparts_sign_counterexample_sphere_two`: disproves the
     printed sign-free integration-by-parts formula `\eqref{byparts}` (`CGK_0620.tex`, lines
     181–183) on the round $2$-sphere $S^2$ via the height function $p \mapsto p_0$.
   * `Papers.arxiv_2506_07292.erratum_pierwsze_counterexample_circle`,
     `Papers.arxiv_2506_07292.erratum_trzecie_counterexample_circle`,
     `Papers.arxiv_2506_07292.erratum_piate_counterexample_circle`: disprove the printed Section 3
     identities `\eqref{pierwsze}` (lines 216–220), `\eqref{trzecie}` (lines 227–231), and
     `\eqref{piate}` (lines 251–255), all of which suffer from a missing factor of $\frac{1}{2}$
     on line 213, using the positive smooth function $u(p) = 2 + p_0$ on the round unit circle
     $S^1$ together with the exact $1$-dimensional Hessian relation
     $\nabla^2 u(\nabla u, \nabla u) = |\nabla u|^2 \Delta_g u$.
2. **Intended-domain joint non-vacuity on a non-flat curved manifold**:
   * `Papers.arxiv_2506_07292.non_zero_curvature_joint_witness_sphere_two`: exhibits the unit
     round $2$-sphere $S^2$ (`scalarCurvature = 2 > 0`, constant sectional curvature `1`) and
     $u(p) = 2 + p_0 > 0$, proving all hypotheses of `Theorem \ref{glowne}` and
     `Proposition \ref{Bernis}` hold jointly while every integral quantity
     $\int_{S^2} \frac{|\nabla u|^4}{u^3}$, $\int_{S^2} u |\nabla^2 \log u|^2$, and
     $\int_{S^2} |\nabla^2 \sqrt{u}|^2$ is strictly positive.

## Main declarations

* `Papers.arxiv_2506_07292.erratum_byparts_sign_counterexample_sphere_two`
* `Papers.arxiv_2506_07292.erratum_pierwsze_counterexample_circle`
* `Papers.arxiv_2506_07292.erratum_trzecie_counterexample_circle`
* `Papers.arxiv_2506_07292.erratum_piate_counterexample_circle`
* `Papers.arxiv_2506_07292.non_zero_curvature_joint_witness_sphere_two`

## Source correspondence

* `CGK_0620.tex`:
  * Section 2 `\eqref{byparts}` (lines 181–183):
    `Papers.arxiv_2506_07292.erratum_byparts_sign_counterexample_sphere_two`.
  * Section 3 `\eqref{pierwsze}` (lines 213, 216–220):
    `Papers.arxiv_2506_07292.erratum_pierwsze_counterexample_circle`.
  * Section 3 `\eqref{trzecie}` (lines 213, 227–231):
    `Papers.arxiv_2506_07292.erratum_trzecie_counterexample_circle`.
  * Section 3 `\eqref{piate}` (lines 213, 251–255):
    `Papers.arxiv_2506_07292.erratum_piate_counterexample_circle`.
  * Section 1 `Theorem \ref{glowne}` and `Proposition \ref{Bernis}` (lines 115–133):
    `Papers.arxiv_2506_07292.non_zero_curvature_joint_witness_sphere_two`.

## Formalization notes

Disproofs and positive witnesses companion to `Papers/arxiv_2506_07292/README.md`
(`## Formalization Notes`).
-/

public section

open Bundle CovariantDerivative Filter MeasureTheory Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2506_07292

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

section SphereWitnessHelpers

private def sphereHeightZero (n : ℕ) [NeZero (n + 1)]
    (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : ℝ :=
  inner ℝ (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) (p : EuclideanSpace ℝ (Fin (n + 1)))

private def spherePositiveTest (n : ℕ) [NeZero (n + 1)]
    (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : ℝ :=
  2 + sphereHeightZero n p

private lemma contMDiff_sphereHeightZero (n : ℕ) [NeZero (n + 1)] :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (sphereHeightZero n) :=
  (innerSL ℝ (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))).contDiff.contMDiff.comp
    contMDiff_coe_sphere

private lemma contMDiff_spherePositiveTest (n : ℕ) [NeZero (n + 1)] :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (spherePositiveTest n) :=
  contMDiff_const.add (contMDiff_sphereHeightZero n)

private lemma sphereHeightZero_abs_le_one (n : ℕ) [NeZero (n + 1)]
    (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    |sphereHeightZero n p| ≤ 1 := by
  have hle := abs_real_inner_le_norm
    (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) (p : EuclideanSpace ℝ (Fin (n + 1)))
  have h1 : ‖EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)‖ = 1 := by simp
  have h2 : ‖(p : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := norm_eq_of_mem_sphere p
  dsimp only [sphereHeightZero]
  rwa [h1, h2, mul_one] at hle

private lemma spherePositiveTest_pos (n : ℕ) [NeZero (n + 1)]
    (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    0 < spherePositiveTest n p := by
  have h := (abs_le.mp (sphereHeightZero_abs_le_one n p)).1
  dsimp only [spherePositiveTest]
  linarith

private lemma sphereHeightZero_eq_apply (n : ℕ) [NeZero (n + 1)]
    (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereHeightZero n p = (p : EuclideanSpace ℝ (Fin (n + 1))) 0 := by
  dsimp only [sphereHeightZero]
  rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]

private lemma mgradient_spherePositiveTest (n : ℕ) [NeZero (n + 1)]
    (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    mgradient (𝓡 n) (spherePositiveTest n) p = mgradient (𝓡 n) (sphereHeightZero n) p := by
  let _ : IsManifold (𝓡 n) 1 (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    IsManifold.of_le le_top
  have hadd : spherePositiveTest n = (fun _ ↦ (2 : ℝ)) + sphereHeightZero n := rfl
  rw [hadd, mgradient_add mdifferentiable_const
    ((contMDiff_sphereHeightZero n).mdifferentiable (by simp)), mgradient_const]
  simp only [Pi.add_apply, Pi.zero_apply, zero_add]

private lemma norm_sq_mgradient_spherePositiveTest (n : ℕ) [NeZero (n + 1)]
    (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ‖mgradient (𝓡 n) (spherePositiveTest n) p‖ ^ 2 = 1 - sphereHeightZero n p ^ 2 := by
  rw [mgradient_spherePositiveTest]
  have hsq := TauCeti.norm_mgradient_inner_coe_sphere_sq (n := n)
    (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) p
  have hnorm : ‖EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)‖ = 1 := by simp
  dsimp only [sphereHeightZero]
  rwa [hnorm, one_pow] at hsq

private lemma pos_integral_grad_pow_four_div_cube_sphere (n : ℕ) :
    0 < ∫ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
        ‖mgradient (𝓡 (n + 1)) (spherePositiveTest (n + 1)) x‖ ^ 4 /
          spherePositiveTest (n + 1) x ^ 3
      ∂riemannianVolume (𝓡 (n + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) := by
  let u := spherePositiveTest (n + 1)
  have hu := contMDiff_spherePositiveTest (n + 1)
  have hpos := spherePositiveTest_pos (n + 1)
  have hcont : Continuous (fun x ↦ ‖mgradient (𝓡 (n + 1)) u x‖ ^ 4 / u x ^ 3) := by
    let _ : IsManifold (𝓡 (n + 1)) ∞ (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
      IsManifold.of_le le_top
    let _ : IsContMDiffRiemannianBundle (𝓡 (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦ TangentSpace (𝓡 (n + 1)) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) le_top
    have hρ : Continuous (fun x ↦ ‖mgradient (𝓡 (n + 1)) u x‖ ^ 2) :=
      (contMDiff_norm_sq_mgradient_smooth (𝓡 (n + 1)) hu).continuous
    have heq : (fun x ↦ ‖mgradient (𝓡 (n + 1)) u x‖ ^ 4 / u x ^ 3) =
        fun x ↦ (‖mgradient (𝓡 (n + 1)) u x‖ ^ 2) ^ 2 / u x ^ 3 := by
      ext x
      ring
    rw [heq]
    exact (hρ.pow 2).div (hu.continuous.pow 3) fun x ↦ pow_ne_zero 3 (hpos x).ne'
  let q₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 :=
    ⟨EuclideanSpace.single (1 : Fin (n + 2)) (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_one] at hv
    exact Nat.zero_ne_one hv
  have hq₀_ht : sphereHeightZero (n + 1) q₀ = 0 := by
    rw [sphereHeightZero_eq_apply]
    simp [q₀, EuclideanSpace.single, h01]
  have hq₀_u : u q₀ = 2 := by
    dsimp only [u, spherePositiveTest]
    rw [hq₀_ht, add_zero]
  have hq₀_g : ‖mgradient (𝓡 (n + 1)) u q₀‖ ^ 2 = 1 := by
    dsimp only [u]
    rw [norm_sq_mgradient_spherePositiveTest, hq₀_ht]
    norm_num
  have hq₀_ne : ‖mgradient (𝓡 (n + 1)) u q₀‖ ^ 4 / u q₀ ^ 3 ≠ 0 := by
    have h4 : ‖mgradient (𝓡 (n + 1)) u q₀‖ ^ 4 = (‖mgradient (𝓡 (n + 1)) u q₀‖ ^ 2) ^ 2 := by ring
    rw [h4, hq₀_g, hq₀_u]
    norm_num
  let _ : IsManifold (𝓡 (n + 1)) 1 (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
    IsManifold.of_le le_top
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _)
    (fun x ↦ div_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (hpos x).le _)) hq₀_ne

private lemma hessian_mgradient_self_eq_norm_sq_mul_laplace_of_finrank_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 1)
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (u : M → ℝ) (x : M) :
    hessian I u x (mgradient I u x) (mgradient I u x) =
      ‖mgradient I u x‖ ^ 2 * laplaceBeltrami I u x := by
  have hdimT : Module.finrank ℝ (TangentSpace I x) = 1 := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  let b : OrthonormalBasis (Fin 1) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hdimT)
  let v := mgradient I u x
  have hv : v = inner ℝ (b 0) v • b 0 := by
    have h := (b.sum_repr' v).symm
    rwa [Fin.sum_univ_one] at h
  have hΔ : laplaceBeltrami I u x = hessian I u x (b 0) (b 0) := by
    rw [laplaceBeltrami_eq_sum_hessian I u x b, Fin.sum_univ_one]
  have hnorm : ‖v‖ ^ 2 = inner ℝ (b 0) v ^ 2 := by
    calc
      ‖v‖ ^ 2 = inner ℝ v v := (real_inner_self_eq_norm_sq v).symm
      _ = inner ℝ (inner ℝ (b 0) v • b 0) (inner ℝ (b 0) v • b 0) := by rw [← hv]
      _ = inner ℝ (b 0) v * (inner ℝ (b 0) v * inner ℝ (b 0) (b 0)) := by
          rw [real_inner_smul_left, real_inner_smul_right]
      _ = inner ℝ (b 0) v ^ 2 := by
          rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0]
          ring
  calc
    hessian I u x v v
        = hessian I u x (inner ℝ (b 0) v • b 0) (inner ℝ (b 0) v • b 0) := by rw [← hv]
    _ = inner ℝ (b 0) v * (inner ℝ (b 0) v * hessian I u x (b 0) (b 0)) := by
        simp only [hessian_smul_left, hessian_smul_right]
    _ = ‖v‖ ^ 2 * laplaceBeltrami I u x := by
        rw [hnorm, hΔ]
        ring

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instContRiemWitnessHelper :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

private lemma three_mul_integral_hessian_eq_two_mul_grad_pow_four_of_finrank_one
    (hdim : Module.finrank ℝ E = 1)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    3 * ∫ x, hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2
        ∂riemannianVolume I M =
      2 * ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have h2 := integral_norm_sq_mgradient_div_sq_mul_laplaceBeltrami I hu hpos
  have hpt : (fun x ↦ ‖mgradient I u x‖ ^ 2 / u x ^ 2 * laplaceBeltrami I u x) =
      fun x ↦ hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2 := by
    ext x
    rw [hessian_mgradient_self_eq_norm_sq_mul_laplace_of_finrank_one hdim I u x]
    ring
  rw [hpt] at h2
  linarith

end

end SphereWitnessHelpers

section ErrataCounterexamples

/-- **Counterexample to unsigned integration by parts for the trace Laplacian**:
The unsigned identity $\int_M g(\nabla f, \nabla u)\,\mathrm{dVol}_g =
\int_M f\,\Delta_g u\,\mathrm{dVol}_g$ fails under the convention
$\Delta_g = \mathrm{tr}\,\nabla^2$ (for which $\Delta_g$ is negative semidefinite on closed
manifolds). On $S^2$ with $f(p) = u(p) = p_0$, the left-hand side is
$\int_{S^2} |\nabla f|^2\,\mathrm{dVol}_g > 0$, whereas the true identity gives
$\int_{S^2} f\,\Delta_g f\,\mathrm{dVol}_g = -\int_{S^2} |\nabla f|^2\,\mathrm{dVol}_g < 0$. -/
theorem erratum_byparts_sign_counterexample_sphere_two :
    ¬ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        {M : Type} [TopologicalSpace M] [ChartedSpace H M]
        [T2Space M] [IsManifold I ∞ M]
        [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
        {f u : M → ℝ},
        let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
          IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
        ContMDiff I 𝓘(ℝ) ∞ f → ContMDiff I 𝓘(ℝ) ∞ u →
        ∫ x, inner ℝ (mgradient I f x) (mgradient I u x) ∂riemannianVolume I M =
          ∫ x, f x * laplaceBeltrami I u x ∂riemannianVolume I M) := by
  intro hprinted
  let _ : IsManifold (𝓡 2) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := IsManifold.of_le le_top
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) le_top
  let f := sphereHeightZero 2
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f := contMDiff_sphereHeightZero 2
  have hwrong := hprinted (E := EuclideanSpace ℝ (Fin 2)) (H := EuclideanSpace ℝ (Fin 2))
    (I := 𝓡 2) (M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) hf hf
  have htrue := integral_inner_mgradient_eq_neg_integral_mul_laplaceBeltrami (𝓡 2)
    (hf.of_le (by simp)) (hf.of_le (by simp))
  have hzero : ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖mgradient (𝓡 2) f x‖ ^ 2
      ∂riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 0 := by
    have heq : (fun x ↦ inner ℝ (mgradient (𝓡 2) f x) (mgradient (𝓡 2) f x)) =
        fun x ↦ ‖mgradient (𝓡 2) f x‖ ^ 2 :=
      funext fun x ↦ real_inner_self_eq_norm_sq _
    rw [heq] at hwrong htrue
    linarith
  have hcont : Continuous (fun x ↦ ‖mgradient (𝓡 2) f x‖ ^ 2) :=
    (contMDiff_norm_sq_mgradient_smooth (𝓡 2) hf).continuous
  let q₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single (1 : Fin 3) (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have hq₀_ht : f q₀ = 0 := by
    dsimp only [f]
    rw [sphereHeightZero_eq_apply]
    simp [q₀, EuclideanSpace.single]
  have hq₀_ne : ‖mgradient (𝓡 2) f q₀‖ ^ 2 ≠ 0 := by
    have hsq := TauCeti.norm_mgradient_inner_coe_sphere_sq (n := 2)
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) q₀
    have hnorm : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
    change ‖mgradient (𝓡 2) f q₀‖ ^ 2 = _ at hsq
    rw [hnorm, one_pow] at hsq
    change ‖mgradient (𝓡 2) f q₀‖ ^ 2 = 1 - f q₀ ^ 2 at hsq
    rw [hq₀_ht] at hsq
    rw [hsq]
    norm_num
  have hpos : 0 < ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖mgradient (𝓡 2) f x‖ ^ 2
      ∂riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun _ ↦ sq_nonneg _) hq₀_ne
  linarith

private lemma erratum_circle_discrepancy_ne_zero :
    let u := spherePositiveTest 1
    let _ : IsManifold (𝓡 1) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := IsManifold.of_le le_top
    let _ : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ TangentSpace (𝓡 1) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) le_top
    (1 / 4 : ℝ) * ∫ x, hessian (𝓡 1) u x (mgradient (𝓡 1) u x) (mgradient (𝓡 1) u x) / u x ^ 2
        ∂riemannianVolume (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) -
      (3 / 16 : ℝ) * ∫ x, ‖mgradient (𝓡 1) u x‖ ^ 4 / u x ^ 3
        ∂riemannianVolume (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ 0 := by
  intro u _ _
  have hu := contMDiff_spherePositiveTest 1
  have hpos := spherePositiveTest_pos 1
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  have hrel := three_mul_integral_hessian_eq_two_mul_grad_pow_four_of_finrank_one
    (𝓡 1) hdim hu hpos
  have hGpos := pos_integral_grad_pow_four_div_cube_sphere 0
  linarith

private lemma erratum_circle_apply
    (P : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        {M : Type} [TopologicalSpace M] [ChartedSpace H M]
        [T2Space M] [IsManifold I ∞ M]
        [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)],
        (M → ℝ) → Prop)
    (hprinted : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        {M : Type} [TopologicalSpace M] [ChartedSpace H M]
        [T2Space M] [IsManifold I ∞ M]
        [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
        {u : M → ℝ},
        let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
          IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
        ContMDiff I 𝓘(ℝ) ∞ u → (∀ x, 0 < u x) → P I u)
    (hcontra :
      let _ : IsManifold (𝓡 1) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
        IsManifold.of_le le_top
      let _ : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
          (fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ TangentSpace (𝓡 1) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ω) le_top
      P (𝓡 1) (spherePositiveTest 1) → False) :
    False := by
  let _ : IsManifold (𝓡 1) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := IsManifold.of_le le_top
  let _ : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ TangentSpace (𝓡 1) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) le_top
  exact hcontra (hprinted (E := EuclideanSpace ℝ (Fin 1)) (H := EuclideanSpace ℝ (Fin 1))
    (I := 𝓡 1) (M := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (contMDiff_spherePositiveTest 1) (spherePositiveTest_pos 1))

/-- **Counterexample to the unhalved initial Bochner decomposition for $\sqrt{u}$**:
Doubling the quadratic coefficients $+\frac{1}{4}$ and $-\frac{3}{16}$ in the initial Bochner
decomposition of $\int_M |\nabla^2 \sqrt{u}|^2$ to $+\frac{1}{2}$ and $-\frac{3}{8}$ yields a
universally false identity, refuted on $S^1$ with $u(p) = 2 + p_0$ (where the discrepancy
evaluates to $-\frac{1}{48}\int_{S^1} \frac{|\nabla u|^4}{u^3} < 0$). -/
theorem erratum_pierwsze_counterexample_circle :
    ¬ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        {M : Type} [TopologicalSpace M] [ChartedSpace H M]
        [T2Space M] [IsManifold I ∞ M]
        [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
        {u : M → ℝ},
        let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
          IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
        ContMDiff I 𝓘(ℝ) ∞ u → (∀ x, 0 < u x) →
        ∫ x, hessianSqNorm I (fun y ↦ √(u y)) x ∂riemannianVolume I M =
          -(1 / 4 : ℝ) * ∫ x, inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I u) x) / u x
              ∂riemannianVolume I M +
            (1 / 8 : ℝ) * ∫ x, ‖mgradient I u x‖ ^ 2 / u x ^ 2 * laplaceBeltrami I u x
              ∂riemannianVolume I M +
            (1 / 2 : ℝ) * ∫ x, hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2
              ∂riemannianVolume I M -
            (3 / 8 : ℝ) * ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M -
            (1 / 4 : ℝ) * ∫ x, (leviCivitaConnection I M).ricciTensor x
                (mgradient I u x) (mgradient I u x) / u x
              ∂riemannianVolume I M) := by
  intro hprinted
  refine erratum_circle_apply _ hprinted fun hwrong ↦ erratum_circle_discrepancy_ne_zero ?_
  have htrue := integral_hessianSqNorm_sqrt (𝓡 1)
    (contMDiff_spherePositiveTest 1) (spherePositiveTest_pos 1)
  linarith

/-- **Counterexample to the miscoefficiented simplified Bochner decomposition for $\sqrt{u}$**:
Replacing the exact coefficients $0$ and $+\frac{1}{16}$ on
$\frac{\nabla^2 u(\nabla u,\nabla u)}{u^2}$ and $\frac{|\nabla u|^4}{u^3}$ by $+\frac{1}{4}$ and
$-\frac{1}{8}$ fails on $S^1$ with $u(p) = 2 + p_0$, leaving the non-zero discrepancy
$-\frac{1}{48}\int_{S^1} \frac{|\nabla u|^4}{u^3} < 0$. -/
theorem erratum_trzecie_counterexample_circle :
    ¬ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        {M : Type} [TopologicalSpace M] [ChartedSpace H M]
        [T2Space M] [IsManifold I ∞ M]
        [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
        {u : M → ℝ},
        let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
          IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
        ContMDiff I 𝓘(ℝ) ∞ u → (∀ x, 0 < u x) →
        ∫ x, hessianSqNorm I (fun y ↦ √(u y)) x ∂riemannianVolume I M =
          -(1 / 4 : ℝ) * ∫ x, inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I u) x) / u x
              ∂riemannianVolume I M +
            (1 / 4 : ℝ) * ∫ x, hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2
              ∂riemannianVolume I M -
            (1 / 8 : ℝ) * ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M -
            (1 / 4 : ℝ) * ∫ x, (leviCivitaConnection I M).ricciTensor x
                (mgradient I u x) (mgradient I u x) / u x
              ∂riemannianVolume I M) := by
  intro hprinted
  refine erratum_circle_apply _ hprinted fun hwrong ↦ erratum_circle_discrepancy_ne_zero ?_
  have htrue := integral_hessianSqNorm_sqrt_simplified (𝓡 1)
    (contMDiff_spherePositiveTest 1) (spherePositiveTest_pos 1)
  linarith

/-- **Counterexample to the miscoefficiented Ricci-free Hessian comparison identity**:
Writing $+\frac{1}{2}$ and $-\frac{3}{8}$ instead of $+\frac{1}{4}$ and $-\frac{3}{16}$ in the
comparison identity relating $\int_M |\nabla^2 \sqrt{u}|^2$ and $\int_M u |\nabla^2 \log u|^2$
is refuted on $S^1$ with $u(p) = 2 + p_0$, where the difference evaluates to
$-\frac{1}{48}\int_{S^1} \frac{|\nabla u|^4}{u^3} < 0$. -/
theorem erratum_piate_counterexample_circle :
    ¬ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        {M : Type} [TopologicalSpace M] [ChartedSpace H M]
        [T2Space M] [IsManifold I ∞ M]
        [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
        {u : M → ℝ},
        let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
          IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
        ContMDiff I 𝓘(ℝ) ∞ u → (∀ x, 0 < u x) →
        ∫ x, hessianSqNorm I (fun y ↦ √(u y)) x ∂riemannianVolume I M =
          (1 / 4 : ℝ) * ∫ x, u x * hessianSqNorm I (fun y ↦ Real.log (u y)) x
              ∂riemannianVolume I M +
            (1 / 2 : ℝ) * ∫ x, hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2
              ∂riemannianVolume I M -
            (3 / 8 : ℝ) * ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M) := by
  intro hprinted
  refine erratum_circle_apply _ hprinted fun hwrong ↦ erratum_circle_discrepancy_ne_zero ?_
  have htrue := integral_hessianSqNorm_sqrt_eq_comparison (𝓡 1)
    (contMDiff_spherePositiveTest 1) (spherePositiveTest_pos 1)
  linarith

end ErrataCounterexamples

section IntendedDomainWitness

/-- **Intended-domain joint non-vacuity witness on a positively curved manifold**: on the round
unit $2$-sphere $S^2$ (`scalarCurvature = 2 > 0`, constant sectional curvature `1`), the smooth
positive function $u(p) = 2 + p_0$ satisfies all hypotheses of the Bernis-type and Hessian
functional inequalities with all three energy integrals strictly positive. -/
theorem non_zero_curvature_joint_witness_sphere_two :
    let E := EuclideanSpace ℝ (Fin 3)
    let M := sphere (0 : E) 1
    (CovariantDerivative.leviCivitaConnection (𝓡 2) M).HasConstantSectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 2)) 1 ∧
      (∀ p : M, (CovariantDerivative.leviCivitaConnection (𝓡 2) M).scalarCurvature p = 2) ∧
      ∃ u : M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ u ∧ (∀ x, 0 < u x) ∧
        0 < ∫ x, ‖mgradient (𝓡 2) u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume (𝓡 2) M ∧
        0 < ∫ x, u x * hessianSqNorm (𝓡 2) (fun y ↦ Real.log (u y)) x
            ∂riemannianVolume (𝓡 2) M ∧
        0 < ∫ x, hessianSqNorm (𝓡 2) (fun y ↦ √(u y)) x ∂riemannianVolume (𝓡 2) M ∧
        (∫ x, ‖mgradient (𝓡 2) u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume (𝓡 2) M ≤
          (√(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) + 2) ^ 2 *
            ∫ x, u x * hessianSqNorm (𝓡 2) (fun y ↦ Real.log (u y)) x
              ∂riemannianVolume (𝓡 2) M) ∧
        (∫ x, hessianSqNorm (𝓡 2) (fun y ↦ √(u y)) x ∂riemannianVolume (𝓡 2) M ≤
          (1 / 4 + (√(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) + 2) *
              (√(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) + 1) / 4) *
            ∫ x, u x * hessianSqNorm (𝓡 2) (fun y ↦ Real.log (u y)) x
              ∂riemannianVolume (𝓡 2) M) := by
  intro E M
  let _ : IsManifold (𝓡 2) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := IsManifold.of_le le_top
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) le_top
  refine ⟨TauCeti.hasConstantSectionalCurvature_sphere, fun p ↦ ?_, spherePositiveTest 2,
    contMDiff_spherePositiveTest 2, spherePositiveTest_pos 2, ?_, ?_, ?_,
    bernis_inequality_le (𝓡 2) (contMDiff_spherePositiveTest 2) (spherePositiveTest_pos 2),
    hessian_sqrt_le_mul_hessian_log_le (𝓡 2)
      (contMDiff_spherePositiveTest 2) (spherePositiveTest_pos 2)⟩
  · rw [TauCeti.scalarCurvature_sphere]
    norm_num
  · exact pos_integral_grad_pow_four_div_cube_sphere 1
  · have hpos4 : 0 < ∫ x, ‖mgradient (𝓡 2) (spherePositiveTest 2) x‖ ^ 4 /
        spherePositiveTest 2 x ^ 3 ∂riemannianVolume (𝓡 2) M :=
      pos_integral_grad_pow_four_div_cube_sphere 1
    have hbernis := bernis_inequality_le (𝓡 2)
      (contMDiff_spherePositiveTest 2) (spherePositiveTest_pos 2)
    have hCpos : 0 < (√(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) + 2) ^ 2 := by positivity
    nlinarith
  · have hu := contMDiff_spherePositiveTest 2
    have hpos := spherePositiveTest_pos 2
    have hsq := contMDiff_sqrt_of_pos (𝓡 2) hu hpos
    have hcont : Continuous (hessianSqNorm (𝓡 2) fun y ↦ √(spherePositiveTest 2 y)) :=
      continuous_hessianSqNorm (𝓡 2) (hsq.of_le (by simp))
    let p₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩
    have hp₀_ht : sphereHeightZero 2 p₀ = 1 := by
      rw [sphereHeightZero_eq_apply]
      simp [p₀, EuclideanSpace.single]
    have hp₀_u : spherePositiveTest 2 p₀ = 3 := by
      dsimp only [spherePositiveTest]
      rw [hp₀_ht]
      norm_num
    have hp₀_grad : ‖mgradient (𝓡 2) (spherePositiveTest 2) p₀‖ ^ 2 = 0 := by
      rw [norm_sq_mgradient_spherePositiveTest, hp₀_ht]
      norm_num
    have hp₀_Δu : laplaceBeltrami (𝓡 2) (spherePositiveTest 2) p₀ = -2 := by
      have hadd : spherePositiveTest 2 =
          (fun _ ↦ (2 : ℝ)) +
            (MvPolynomial.sphereEval (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) : M → ℝ) := by
        ext q
        dsimp only [Pi.add_apply, spherePositiveTest]
        rw [sphereHeightZero_eq_apply, MvPolynomial.sphereEval_apply]
        simp [MvPolynomial.eval_X]
      rw [hadd, laplaceBeltrami_add (𝓡 2) contMDiff_const
          ((MvPolynomial.contMDiff_sphereEval (n := 2) _).of_le (by simp)) p₀,
        laplaceBeltrami_const, zero_add, MvPolynomial.laplaceBeltrami_sphereEval_X_zero_fin_three,
        MvPolynomial.sphereEval_apply]
      simp [p₀, MvPolynomial.eval_X, EuclideanSpace.single]
    have hp₀_Δsq : laplaceBeltrami (𝓡 2) (fun y ↦ √(spherePositiveTest 2 y)) p₀ = -1 / √3 := by
      rw [laplaceBeltrami_sqrt_eq (𝓡 2) (hu.of_le (by simp)) hpos p₀, hp₀_Δu, hp₀_u, hp₀_grad]
      ring
    have htr := laplaceBeltrami_sq_le_finrank_mul_hessianSqNorm (𝓡 2)
      (fun y ↦ √(spherePositiveTest 2 y)) p₀
    rw [hp₀_Δsq] at htr
    have h3 : √3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq_pos : 0 < (-1 / √3 : ℝ) ^ 2 := sq_pos_of_ne_zero (div_ne_zero (by norm_num) h3)
    have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
    rw [hdim] at htr
    have hhess_ne : hessianSqNorm (𝓡 2) (fun y ↦ √(spherePositiveTest 2 y)) p₀ ≠ 0 := by
      nlinarith
    exact hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun x ↦ hessianSqNorm_nonneg (𝓡 2) _ x) hhess_ne

end IntendedDomainWitness

end Papers.arxiv_2506_07292
