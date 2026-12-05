/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Boetius, Abdelrahman Abdelnaby, Ashok
   Kumar, Stefan Leue, Abdalla Swikir, Fares J. Abu-Dakka, "Stable Robot Motions on Manifolds:
   Learning Lyapunov-Constrained Neural Manifold ODEs", arXiv:2510.05707 (v1),
   https://arxiv.org/abs/2510.05707. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2510_05707.SphereAndSolvers
public import Papers.arxiv_2510_05707.StableNMODE
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance

/-!
# Geodesic `S^3` Joint Non-Vacuity Domain Witness for sNMODE

This module formalizes the joint non-vacuity witness for Theorem 2
on the geodesic unit quaternion sphere `S^3` with cut-locus singularity `E_sing = {-x_e}` from
Boetius et al., `arXiv:2510.05707v1`, under standard Lean axioms using canonical `Mathlib` and
`TauCeti` carriers.

## Main declarations

* `Papers.arxiv_2510_05707.sphere3_preconnectedSpace`: preconnectedness of `Sphere3` (`S^3`).
* `Papers.arxiv_2510_05707.sNMODE_s3_joint_witness`: joint non-vacuity witness on geodesic `S^3`
  with `E_sing = {-x_e}`, non-constant Lipschitz `H_net` and strictly convex Lipschitz `C`,
  verifying every hypothesis of `sNMODE_isAlphaExpStable_of_singularity` simultaneously.

## Source correspondence

* `root.tex` (`arXiv:2510.05707v1`):
  * Section 3.1 (Example 1) & Section 4.2: geodesic `S^3` joint
    witness for singular-locus sNMODE stability.
-/

public section

noncomputable section

open Bundle Manifold Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold NNReal

namespace Papers.arxiv_2510_05707

/-- `Sphere3` (`S^3`) is preconnected. -/
theorem sphere3_preconnectedSpace : PreconnectedSpace Sphere3 :=
  Subtype.preconnectedSpace
    (isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)

private def geodS3ToSphere3 :
    TauCeti.RiemannianIsometry (𝓡 3) (𝓡 3)
      (TauCeti.WithMetric (TauCeti.sphereRoundMetric (n := 3) (E := EuclideanSpace ℝ (Fin 4))))
      Sphere3 where
  toDiffeomorph :=
    TauCeti.WithMetric.diffeomorph
      (TauCeti.sphereRoundMetric (n := 3) (E := EuclideanSpace ℝ (Fin 4))) ∞
  inner_mfderiv' x v w := by
    rw [TauCeti.WithMetric.coe_diffeomorph]
    exact (TauCeti.WithMetric.inner_def x v w).symm

private lemma s3_geod_edist_eq
    (x y : TauCeti.WithMetric
      (TauCeti.sphereRoundMetric (n := 3) (E := EuclideanSpace ℝ (Fin 4)))) :
    Manifold.riemannianEDist (𝓡 3) x y =
      Manifold.riemannianEDist (𝓡 3) x.ofWithMetric y.ofWithMetric := by
  have h := (geodS3ToSphere3.riemannianEDist_eq x y).symm
  change Manifold.riemannianEDist (𝓡 3) x y =
    Manifold.riemannianEDist (𝓡 3) (geodS3ToSphere3.toDiffeomorph x)
      (geodS3ToSphere3.toDiffeomorph y) at h
  simpa only [geodS3ToSphere3, TauCeti.WithMetric.coe_diffeomorph] using h

private lemma s3_arccos_le_pi_div_two_mul_norm
    (x e₀ : Sphere3) :
    Real.arccos ⟪(x : EuclideanSpace ℝ (Fin 4)), (e₀ : EuclideanSpace ℝ (Fin 4))⟫_ℝ ≤
      (Real.pi / 2) * ‖(x : EuclideanSpace ℝ (Fin 4)) - (e₀ : EuclideanSpace ℝ (Fin 4))‖ := by
  let E4 := EuclideanSpace ℝ (Fin 4)
  let c : ℝ := ⟪(x : E4), (e₀ : E4)⟫_ℝ
  let θ : ℝ := Real.arccos c
  have hx : ‖(x : E4)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have he₀ : ‖(e₀ : E4)‖ = 1 := mem_sphere_zero_iff_norm.mp e₀.2
  have hc : c ∈ Icc (-1 : ℝ) 1 := real_inner_mem_Icc_of_norm_eq_one hx he₀
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg c
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi c
  have hsin_lower : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have h1 := Real.mul_le_sin (div_nonneg hθ0 zero_le_two) (by linarith)
    rw [show (2 : ℝ) / Real.pi * (θ / 2) = θ / Real.pi by
      field_simp [Real.pi_pos.ne']] at h1
    exact h1
  have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin_sq : (2 * Real.sin (θ / 2)) ^ 2 =
      ‖(x : E4) - (e₀ : E4)‖ ^ 2 := by
    have hcos : Real.cos θ = c := Real.cos_arccos hc.1 hc.2
    have hcos2 : Real.cos (2 * (θ / 2)) = 2 * Real.cos (θ / 2) ^ 2 - 1 :=
      Real.cos_two_mul (θ / 2)
    have htrig : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
    have h2mul : 2 * (θ / 2) = θ := by ring
    rw [h2mul, hcos] at hcos2
    have hnorm_sq : ‖(x : E4) - (e₀ : E4)‖ ^ 2 = 2 - 2 * c := by
      rw [norm_sub_sq_real, hx, he₀]
      simp only [one_pow]
      change 1 - 2 * c + 1 = 2 - 2 * c
      ring
    linarith [show (2 * Real.sin (θ / 2)) ^ 2 = 4 * Real.sin (θ / 2) ^ 2 by ring]
  have hchord : 2 * Real.sin (θ / 2) = ‖(x : E4) - (e₀ : E4)‖ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sin (θ / 2)), hsin_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have h2div : (2 / Real.pi) * θ ≤ ‖(x : E4) - (e₀ : E4)‖ := by
    rw [← hchord]
    linarith [show (2 / Real.pi) * θ = 2 * (θ / Real.pi) by ring]
  have hpi : 0 < Real.pi := Real.pi_pos
  calc θ = (Real.pi / 2) * ((2 / Real.pi) * θ) := by field_simp [hpi.ne']
    _ ≤ (Real.pi / 2) * ‖(x : E4) - (e₀ : E4)‖ :=
        mul_le_mul_of_nonneg_left h2div (by positivity)

private lemma hasMFDerivAt_zero_of_squeeze
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f φ : M → ℝ} {x₀ : M}
    (hf_cont : ContinuousAt f x₀) (hf₀ : f x₀ = 0) (hφ₀ : φ x₀ = 0)
    (hnonneg : ∀ y, 0 ≤ f y) (hle : ∀ y, f y ≤ φ y)
    (hφ : HasMFDerivAt I 𝓘(ℝ) φ x₀ 0) :
    HasMFDerivAt I 𝓘(ℝ) f x₀ 0 := by
  refine ⟨hf_cont, ?_⟩
  have hφ_o := hasFDerivWithinAt_iff_isLittleO.mp hφ.2
  rw [hasFDerivWithinAt_iff_isLittleO]
  simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp,
    zero_apply, sub_zero] at hφ_o ⊢
  have hbigO :
      (fun z ↦ writtenInExtChartAt I 𝓘(ℝ, ℝ) x₀ f z -
        writtenInExtChartAt I 𝓘(ℝ, ℝ) x₀ f (extChartAt I x₀ x₀))
        =O[𝓝[range I] extChartAt I x₀ x₀]
      (fun z ↦ writtenInExtChartAt I 𝓘(ℝ, ℝ) x₀ φ z -
        writtenInExtChartAt I 𝓘(ℝ, ℝ) x₀ φ (extChartAt I x₀ x₀)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun z ↦ ?_⟩
    simp only [writtenInExtChartAt, Function.comp_apply,
      PartialEquiv.left_inv _ (mem_extChartAt_source x₀),
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
      hf₀, hφ₀, sub_zero, one_mul, Real.norm_eq_abs]
    have hnn : 0 ≤ f ((extChartAt I x₀).symm z) := hnonneg _
    have hle' : f ((extChartAt I x₀).symm z) ≤ φ ((extChartAt I x₀).symm z) := hle _
    rw [abs_of_nonneg hnn, abs_of_nonneg (hnn.trans hle')]
    exact hle'
  exact hbigO.trans_isLittleO hφ_o

private lemma s3_C_psi_norm {F : Type*} [NormedAddCommGroup F] (v : F) :
    ‖WithLp.toLp 2 ((1 : ℝ), v)‖ = Real.sqrt (1 + ‖v‖ ^ 2) := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp

private lemma s3_C_lipschitz {F : Type*} [NormedAddCommGroup F] (y₀ : F) :
    LipschitzWith 1 (fun y : F ↦ Real.sqrt (1 + ‖y - y₀‖ ^ 2) - 1) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y z
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have hy : Real.sqrt (1 + ‖y - y₀‖ ^ 2) = ‖WithLp.toLp 2 ((1 : ℝ), y - y₀)‖ :=
    (s3_C_psi_norm (y - y₀)).symm
  have hz : Real.sqrt (1 + ‖z - y₀‖ ^ 2) = ‖WithLp.toLp 2 ((1 : ℝ), z - y₀)‖ :=
    (s3_C_psi_norm (z - y₀)).symm
  have hsub : Real.sqrt (1 + ‖y - y₀‖ ^ 2) - 1 - (Real.sqrt (1 + ‖z - y₀‖ ^ 2) - 1) =
      ‖WithLp.toLp 2 ((1 : ℝ), y - y₀)‖ - ‖WithLp.toLp 2 ((1 : ℝ), z - y₀)‖ := by
    rw [hy, hz]; ring
  rw [hsub]
  have hdiff : WithLp.toLp 2 ((1 : ℝ), y - y₀) - WithLp.toLp 2 ((1 : ℝ), z - y₀) =
      WithLp.toLp 2 ((0 : ℝ), y - z) := by
    apply WithLp.ofLp_injective
    ext <;> simp
  have hnorm_diff :
      ‖WithLp.toLp 2 ((1 : ℝ), y - y₀) - WithLp.toLp 2 ((1 : ℝ), z - y₀)‖ = dist y z := by
    rw [hdiff, WithLp.prod_norm_eq_of_L2]
    simp [Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  exact (abs_norm_sub_norm_le _ _).trans_eq hnorm_diff

private lemma s3_C_strictConvexOn {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (y₀ : F) :
    StrictConvexOn ℝ univ (fun y : F ↦ Real.sqrt (1 + ‖y - y₀‖ ^ 2) - 1) := by
  refine ⟨convex_univ, fun y _ z _ hyz a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  let y' : F := y - y₀
  let z' : F := z - y₀
  have hcomb : a • y + b • z - y₀ = a • y' + b • z' := by
    dsimp [y', z']
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  have hdiff_ne : y' - z' ≠ 0 := by
    intro h0
    apply hyz
    have h1 : y - y₀ = z - y₀ := sub_eq_zero.mp h0
    exact sub_left_inj.mp h1
  have hdiff_pos : 0 < ‖y' - z'‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hdiff_ne)
  let U : ℝ := 1 + ‖y'‖ ^ 2
  let W : ℝ := 1 + ‖z'‖ ^ 2
  have hU : 0 < U := by positivity
  have hW : 0 < W := by positivity
  have hcs : ⟪y', z'⟫_ℝ ^ 2 ≤ ‖y'‖ ^ 2 * ‖z'‖ ^ 2 := by
    have h1 : |⟪y', z'⟫_ℝ| ^ 2 ≤ (‖y'‖ * ‖z'‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y' z') 2
    rw [sq_abs, mul_pow] at h1
    exact h1
  have hdiff_sq : ‖y' - z'‖ ^ 2 = ‖y'‖ ^ 2 - 2 * ⟪y', z'⟫_ℝ + ‖z'‖ ^ 2 :=
    norm_sub_sq_real y' z'
  have hinner_sq_lt : (1 + ⟪y', z'⟫_ℝ) ^ 2 < (Real.sqrt U * Real.sqrt W) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hU.le, Real.sq_sqrt hW.le]
    dsimp [U, W]
    nlinarith
  have hinner_lt : 1 + ⟪y', z'⟫_ℝ < Real.sqrt U * Real.sqrt W := by
    by_cases hsign : 0 ≤ 1 + ⟪y', z'⟫_ℝ
    · exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hinner_sq_lt
    · exact (not_le.mp hsign).trans_le (by positivity)
  have hcomb_sq : ‖a • y' + b • z'‖ ^ 2 =
      a ^ 2 * ‖y'‖ ^ 2 + 2 * a * b * ⟪y', z'⟫_ℝ + b ^ 2 * ‖z'‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, real_inner_smul_left, real_inner_smul_right]
    ring
  have h_one_sq : a ^ 2 + 2 * a * b + b ^ 2 = 1 := by
    nlinarith [hab]
  have h_rhs_pos : 0 < a * Real.sqrt U + b * Real.sqrt W := by positivity
  have h_sq_lt : 1 + ‖a • y' + b • z'‖ ^ 2 < (a * Real.sqrt U + b * Real.sqrt W) ^ 2 := by
    have hrhs_sq : (a * Real.sqrt U + b * Real.sqrt W) ^ 2 =
        a ^ 2 * U + 2 * a * b * (Real.sqrt U * Real.sqrt W) + b ^ 2 * W := by
      calc (a * Real.sqrt U + b * Real.sqrt W) ^ 2
          = a ^ 2 * (Real.sqrt U) ^ 2 + 2 * a * b * (Real.sqrt U * Real.sqrt W) +
              b ^ 2 * (Real.sqrt W) ^ 2 := by ring
        _ = a ^ 2 * U + 2 * a * b * (Real.sqrt U * Real.sqrt W) + b ^ 2 * W := by
            rw [Real.sq_sqrt hU.le, Real.sq_sqrt hW.le]
    rw [hrhs_sq, hcomb_sq]
    have hmul : 2 * a * b * (1 + ⟪y', z'⟫_ℝ) < 2 * a * b * (Real.sqrt U * Real.sqrt W) :=
      mul_lt_mul_of_pos_left hinner_lt (by positivity)
    dsimp [U, W] at *
    linarith
  have hsqrt_lt : Real.sqrt (1 + ‖a • y' + b • z'‖ ^ 2) < a * Real.sqrt U + b * Real.sqrt W :=
    Real.sqrt_lt' h_rhs_pos |>.mpr h_sq_lt
  rw [hcomb]
  dsimp [U, W, y', z'] at hsqrt_lt
  linarith

private lemma s3_V_diff_and_grad (e₀ : Sphere3) :
    let GeodS3 :=
      TauCeti.WithMetric (TauCeti.sphereRoundMetric (n := 3) (E := EuclideanSpace ℝ (Fin 4)))
    let x_e := TauCeti.WithMetric.toWithMetric
      (TauCeti.sphereRoundMetric (n := 3) (E := EuclideanSpace ℝ (Fin 4))) e₀
    let x_ant := TauCeti.WithMetric.toWithMetric
      (TauCeti.sphereRoundMetric (n := 3) (E := EuclideanSpace ℝ (Fin 4))) (-e₀)
    let V : GeodS3 → ℝ := fun x ↦
      smoothedRelu (Real.sqrt (5 - 4 *
        ⟪(x.ofWithMetric : EuclideanSpace ℝ (Fin 4)),
          (e₀ : EuclideanSpace ℝ (Fin 4))⟫_ℝ) - 1) +
        (Real.arccos ⟪(x.ofWithMetric : EuclideanSpace ℝ (Fin 4)),
          (e₀ : EuclideanSpace ℝ (Fin 4))⟫_ℝ) ^ 2
    (∀ x ∉ ({x_ant} : Set GeodS3), MDifferentiableAt (𝓡 3) 𝓘(ℝ) V x) ∧
      (∀ x ∉ insert x_e ({x_ant} : Set GeodS3), TauCeti.Manifold.mgradient (𝓡 3) V x ≠ 0) := by
  intro GeodS3 x_e x_ant V
  let E4 := EuclideanSpace ℝ (Fin 4)
  let ι : GeodS3 → E4 := Subtype.val ∘ TauCeti.WithMetric.ofWithMetric
  have hι_mdiff : ContMDiff (𝓡 3) 𝓘(ℝ, E4) 1 ι :=
    contMDiff_coe_sphere.comp TauCeti.WithMetric.contMDiff_ofWithMetric
  let u : GeodS3 → ℝ := fun x ↦ ⟪ι x, (e₀ : E4)⟫_ℝ
  have hu_eq : u = fun x ↦ innerSL ℝ (e₀ : E4) (ι x) := by
    funext x
    change ⟪ι x, (e₀ : E4)⟫_ℝ = innerSL ℝ (e₀ : E4) (ι x)
    rw [innerSL_apply_apply, real_inner_comm]
  have hu_mdiff : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ) u x := fun x ↦ by
    rw [hu_eq]
    exact (innerSL ℝ (e₀ : E4)).contDiff.contMDiff.mdifferentiableAt one_ne_zero |>.comp x
      ((hι_mdiff x).mdifferentiableAt one_ne_zero)
  have he₀_norm : ‖(e₀ : E4)‖ = 1 := mem_sphere_zero_iff_norm.mp e₀.2
  let ψ : ℝ → ℝ := fun t ↦ smoothedRelu (Real.sqrt (5 - 4 * t) - 1)
  let V₁ : GeodS3 → ℝ := fun x ↦ ψ (u x)
  let V₂ : GeodS3 → ℝ := fun x ↦ (Real.arccos (u x)) ^ 2
  have hV_split : V = fun x ↦ V₁ x + V₂ x := rfl
  have hψ_deriv : ∀ x : GeodS3, ∃ d₁ ≤ (0 : ℝ), HasDerivAt ψ d₁ (u x) := by
    intro x
    have hx_norm : ‖(x.ofWithMetric : E4)‖ = 1 := mem_sphere_zero_iff_norm.mp x.ofWithMetric.2
    have hIcc := real_inner_mem_Icc_of_norm_eq_one hx_norm he₀_norm
    have h54 : 0 < 5 - 4 * u x := by
      have hu_le : u x ≤ 1 := hIcc.2
      linarith
    have hlin : HasDerivAt (fun t : ℝ ↦ 5 - 4 * t) (-4) (u x) := by
      have h1 := ((hasDerivAt_id (u x)).const_mul 4).const_sub 5
      simpa using h1
    have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (5 - 4 * t))
        ((-4) / (2 * Real.sqrt (5 - 4 * u x))) (u x) := hlin.sqrt h54.ne'
    have hsub : HasDerivAt (fun t : ℝ ↦ Real.sqrt (5 - 4 * t) - 1)
        ((-4) / (2 * Real.sqrt (5 - 4 * u x))) (u x) := hsqrt.sub_const 1
    have hcomp := (hasDerivAt_smoothedRelu (Real.sqrt (5 - 4 * u x) - 1)).comp (u x) hsub
    refine ⟨_, ?_, hcomp⟩
    have h01 := smoothedReluDeriv_mem_Icc (Real.sqrt (5 - 4 * u x) - 1)
    have hdiv : (-4) / (2 * Real.sqrt (5 - 4 * u x)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    exact mul_nonpos_of_nonneg_of_nonpos h01.1 hdiv
  have hV₁_diff : ∀ x : GeodS3, MDifferentiableAt (𝓡 3) 𝓘(ℝ) V₁ x := fun x ↦ by
    obtain ⟨_, _, hd₁⟩ := hψ_deriv x
    exact hd₁.differentiableAt.mdifferentiableAt.comp x (hu_mdiff x)
  have hmem_Ioo : ∀ x : GeodS3, x ≠ x_e → x ≠ x_ant → u x ∈ Ioo (-1 : ℝ) 1 := by
    intro x hne1 hne2
    have hx_norm : ‖(x.ofWithMetric : E4)‖ = 1 := mem_sphere_zero_iff_norm.mp x.ofWithMetric.2
    have hIcc := real_inner_mem_Icc_of_norm_eq_one hx_norm he₀_norm
    refine ⟨lt_of_le_of_ne hIcc.1 ?_, lt_of_le_of_ne hIcc.2 ?_⟩
    · intro heq
      have hsub := (inner_eq_neg_one_iff_of_norm_eq_one hx_norm he₀_norm).mp heq.symm
      exact hne2 (TauCeti.WithMetric.ofWithMetric_injective (Subtype.ext hsub))
    · intro heq
      have hsub := (inner_eq_one_iff_of_norm_eq_one hx_norm he₀_norm).mp heq
      exact hne1 (TauCeti.WithMetric.ofWithMetric_injective (Subtype.ext hsub))
  have hV_off : ∀ x : GeodS3, x ≠ x_e → x ≠ x_ant →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ) V x ∧ TauCeti.Manifold.mgradient (𝓡 3) V x ≠ 0 := by
    intro x hne1 hne2
    have hIoo := hmem_Ioo x hne1 hne2
    let φ : ℝ → ℝ := fun t ↦ (Real.arccos t) ^ 2
    have hφ_deriv : HasDerivAt φ
        (-(2 * Real.arccos (u x) / Real.sqrt (1 - (u x) ^ 2))) (u x) := by
      have ha := Real.hasDerivAt_arccos hIoo.1.ne' hIoo.2.ne
      have hpow : HasDerivAt (fun t ↦ (Real.arccos t) ^ 2)
          ((2 : ℕ) * (Real.arccos (u x)) ^ (2 - 1) * (-(1 / Real.sqrt (1 - (u x) ^ 2))))
          (u x) := ha.pow 2
      refine hpow.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    have hV₂_diff_x : MDifferentiableAt (𝓡 3) 𝓘(ℝ) V₂ x :=
      hφ_deriv.differentiableAt.mdifferentiableAt.comp x (hu_mdiff x)
    have hV_diff_x : MDifferentiableAt (𝓡 3) 𝓘(ℝ) V x :=
      (hV₁_diff x).add hV₂_diff_x
    refine ⟨hV_diff_x, ?_⟩
    let w : E4 := (e₀ : E4) - (u x) • (x.ofWithMetric : E4)
    have hx_norm : ‖(x.ofWithMetric : E4)‖ = 1 := mem_sphere_zero_iff_norm.mp x.ofWithMetric.2
    have hw_orth : inner ℝ (x.ofWithMetric : E4) w = 0 := by
      have hcomm : inner ℝ (x.ofWithMetric : E4) (e₀ : E4) = u x := rfl
      simp only [w, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx_norm,
        one_pow, mul_one, hcomm, sub_self]
    have hw_mem : w ∈ (ℝ ∙ (x.ofWithMetric : E4))ᗮ :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw_orth
    let v₀ : TangentSpace (𝓡 3) x.ofWithMetric :=
      (TauCeti.sphereTangentEquiv x.ofWithMetric).symm ⟨w, hw_mem⟩
    let v : TangentSpace (𝓡 3) x :=
      mfderiv (𝓡 3) (𝓡 3) (TauCeti.WithMetric.toWithMetric _) x.ofWithMetric v₀
    have hv_img : mvfderiv (𝓡 3) ι x v = w := by
      rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply]
      have hof : mfderiv (𝓡 3) (𝓡 3) TauCeti.WithMetric.ofWithMetric x v = v₀ := by
        rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
        exact TauCeti.WithMetric.mfderiv_toWithMetric_apply _ _
      rw [hof, mvfderiv_apply_eq_mfderiv_apply]
      have hcoe := TauCeti.coe_sphereTangentEquiv_apply x.ofWithMetric v₀
      have hv₀_eq : TauCeti.sphereTangentEquiv x.ofWithMetric v₀ = ⟨w, hw_mem⟩ :=
        (TauCeti.sphereTangentEquiv x.ofWithMetric).apply_symm_apply _
      rw [hv₀_eq] at hcoe
      exact hcoe.symm
    have hmvf_u : mvfderiv (𝓡 3) u x v = 1 - (u x) ^ 2 := by
      have hu_v : mvfderiv (𝓡 3) u x v = inner ℝ (e₀ : E4) (mvfderiv (𝓡 3) ι x v) := by
        rw [hu_eq]
        exact (innerSL ℝ (e₀ : E4)).mvfderiv_comp_apply
          ((hι_mdiff x).mdifferentiableAt one_ne_zero) v
      rw [hu_v, hv_img]
      simp only [w, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm,
        one_pow]
      have hcomm : inner ℝ (e₀ : E4) (x.ofWithMetric : E4) = u x := real_inner_comm _ _
      rw [hcomm]
      ring
    obtain ⟨d₁, hd₁_nonpos, hd₁⟩ := hψ_deriv x
    have h1u_pos : 0 < 1 - (u x) ^ 2 := by nlinarith [hIoo.1, hIoo.2]
    have hmvf_V₁ : mvfderiv (𝓡 3) V₁ x v = d₁ * (1 - (u x) ^ 2) := by
      have hcomp := TauCeti.mvfderiv_scalar_comp (hu_mdiff x) hd₁.differentiableAt
      have hcomp_v := congrArg (fun L ↦ L v) hcomp
      rw [smul_apply, smul_eq_mul, hd₁.deriv, hmvf_u] at hcomp_v
      exact hcomp_v
    have hmvf_V₂ : mvfderiv (𝓡 3) V₂ x v =
        -(2 * Real.arccos (u x) / Real.sqrt (1 - (u x) ^ 2)) * (1 - (u x) ^ 2) := by
      have hcomp := TauCeti.mvfderiv_scalar_comp (hu_mdiff x) hφ_deriv.differentiableAt
      have hcomp_v := congrArg (fun L ↦ L v) hcomp
      rw [smul_apply, smul_eq_mul, hφ_deriv.deriv, hmvf_u] at hcomp_v
      exact hcomp_v
    have hmvf_V : mvfderiv (𝓡 3) V x v = mvfderiv (𝓡 3) V₁ x v + mvfderiv (𝓡 3) V₂ x v := by
      have hV_sum : V = V₁ + V₂ := rfl
      rw [hV_sum, mvfderiv_add (hV₁_diff x) hV₂_diff_x]
      rfl
    have hinner_neg : inner ℝ (TauCeti.Manifold.mgradient (𝓡 3) V x) v < 0 := by
      rw [TauCeti.Manifold.inner_mgradient, hmvf_V, hmvf_V₁, hmvf_V₂]
      have harc_pos : 0 < Real.arccos (u x) := Real.arccos_pos.mpr hIoo.2
      have hsqrt_pos : 0 < Real.sqrt (1 - (u x) ^ 2) := Real.sqrt_pos.mpr h1u_pos
      have hv1_le : d₁ * (1 - (u x) ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd₁_nonpos h1u_pos.le
      have hv2_lt : -(2 * Real.arccos (u x) / Real.sqrt (1 - (u x) ^ 2)) * (1 - (u x) ^ 2) < 0 :=
        mul_neg_of_neg_of_pos
          (neg_neg_of_pos (div_pos (mul_pos two_pos harc_pos) hsqrt_pos)) h1u_pos
      linarith
    intro hgrad0
    rw [hgrad0, inner_zero_left] at hinner_neg
    exact lt_irrefl 0 hinner_neg
  refine ⟨?_, ?_⟩
  · intro x hx
    by_cases hxe : x = x_e
    · subst hxe
      let φ : GeodS3 → ℝ := fun y ↦ (Real.pi / 2) ^ 2 * ‖ι y - (e₀ : E4)‖ ^ 2
      have hφ_amb : HasFDerivAt (fun z : E4 ↦ (Real.pi / 2) ^ 2 * ‖z - (e₀ : E4)‖ ^ 2)
          (0 : E4 →L[ℝ] ℝ) (e₀ : E4) := by
        have h1 : HasFDerivAt (fun z : E4 ↦ z - (e₀ : E4))
            (ContinuousLinearMap.id ℝ E4) (e₀ : E4) :=
          (hasFDerivAt_id (e₀ : E4)).sub_const (e₀ : E4)
        have h2 := h1.norm_sq.const_mul ((Real.pi / 2) ^ 2)
        refine h2.congr_fderiv ?_
        ext w
        simp
      have hφ_man : HasMFDerivAt (𝓡 3) 𝓘(ℝ) φ x_e 0 := by
        have hι_xe : HasMFDerivAt (𝓡 3) 𝓘(ℝ, E4) ι x_e (mfderiv (𝓡 3) 𝓘(ℝ, E4) ι x_e) :=
          ((hι_mdiff x_e).mdifferentiableAt one_ne_zero).hasMFDerivAt
        have hcomp := (HasFDerivAt.hasMFDerivAt hφ_amb).comp x_e hι_xe
        exact hcomp.congr_mfderiv (by ext v; rfl)
      have hV₂_cont : ContinuousAt V₂ x_e := by
        have huc : Continuous u := by
          rw [hu_eq]
          exact (innerSL ℝ (e₀ : E4)).continuous.comp
            (continuous_subtype_val.comp TauCeti.WithMetric.continuous_ofWithMetric)
        exact ((Real.continuous_arccos.comp huc).pow 2).continuousAt
      have hV₂_zero : V₂ x_e = 0 := by
        simp [V₂, u, ι, x_e, he₀_norm]
      have hφ_zero : φ x_e = 0 := by simp [φ, ι, x_e]
      have hV₂_nn : ∀ y, 0 ≤ V₂ y := fun y ↦ sq_nonneg _
      have hV₂_le : ∀ y, V₂ y ≤ φ y := fun y ↦ by
        have hle := s3_arccos_le_pi_div_two_mul_norm y.ofWithMetric e₀
        have hsq := pow_le_pow_left₀ (Real.arccos_nonneg _) hle 2
        simpa [V₂, u, φ, ι, mul_pow] using hsq
      have hV₂_diff_xe : MDifferentiableAt (𝓡 3) 𝓘(ℝ) V₂ x_e :=
        (hasMFDerivAt_zero_of_squeeze
          hV₂_cont hV₂_zero hφ_zero hV₂_nn hV₂_le hφ_man).mdifferentiableAt
      exact (hV₁_diff x_e).add hV₂_diff_xe
    · exact (hV_off x hxe (by simpa [mem_singleton_iff] using hx)).1
  · intro x hx
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
    exact (hV_off x hx.1 hx.2).2

private lemma s3_baseVectorField_ne_zero (e₀ e₁ : Sphere3)
    (horth : inner ℝ (e₁ : EuclideanSpace ℝ (Fin 4))
      (e₀ : EuclideanSpace ℝ (Fin 4)) = 0)
    (hι : ∀ x : TauCeti.WithMetric
      (TauCeti.sphereRoundMetric (n := 3) (E := EuclideanSpace ℝ (Fin 4))),
      Function.Injective
        (mvfderiv (𝓡 3) (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) x)) :
    baseVectorField (𝓡 3) (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) hι
      (fun v : EuclideanSpace ℝ (Fin 4) ↦ -v)
      (TauCeti.WithMetric.toWithMetric _ e₀)
      (TauCeti.WithMetric.toWithMetric _ e₁) ≠ 0 := by
  let E4 := EuclideanSpace ℝ (Fin 4)
  let GeodS3 := TauCeti.WithMetric (TauCeti.sphereRoundMetric (n := 3) (E := E4))
  let ι : GeodS3 → E4 := Subtype.val ∘ TauCeti.WithMetric.ofWithMetric
  let x₁ : GeodS3 := TauCeti.WithMetric.toWithMetric _ e₁
  have he₀_orth : (e₀ : E4) ∈ (ℝ ∙ (e₁ : E4))ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr horth
  let v₀ : TangentSpace (𝓡 3) e₁ :=
    (TauCeti.sphereTangentEquiv e₁).symm ⟨(e₀ : E4), he₀_orth⟩
  let v : TangentSpace (𝓡 3) x₁ :=
    mfderiv (𝓡 3) (𝓡 3) (TauCeti.WithMetric.toWithMetric _) e₁ v₀
  have hv_img : mvfderiv (𝓡 3) ι x₁ v = (e₀ : E4) := by
    rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply]
    have hof : mfderiv (𝓡 3) (𝓡 3) TauCeti.WithMetric.ofWithMetric x₁ v = v₀ := by
      rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
      exact TauCeti.WithMetric.mfderiv_toWithMetric_apply _ _
    rw [hof, mvfderiv_apply_eq_mfderiv_apply]
    have hcoe := TauCeti.coe_sphereTangentEquiv_apply e₁ v₀
    have hv₀_eq : TauCeti.sphereTangentEquiv e₁ v₀ = ⟨(e₀ : E4), he₀_orth⟩ :=
      (TauCeti.sphereTangentEquiv e₁).apply_symm_apply _
    rw [hv₀_eq] at hcoe
    exact hcoe.symm
  intro hg0
  have hmv := congrArg (mvfderiv (𝓡 3) ι x₁) hg0
  rw [map_zero] at hmv
  rw [baseVectorField_def, mvfderiv_ambientTangentProj] at hmv
  have hinner := congrArg (fun w : E4 ↦ inner ℝ w (e₀ : E4)) hmv
  rw [inner_zero_left] at hinner
  have he₀_mem : (e₀ : E4) ∈ LinearMap.range (mvfderiv (𝓡 3) ι x₁).toLinearMap :=
    ⟨v, hv_img⟩
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr he₀_mem] at hinner
  have hdiff :
      ((fun w : E4 ↦ -w) (ι x₁) -
        (fun w : E4 ↦ -w) (ι (TauCeti.WithMetric.toWithMetric _ e₀))) =
      (e₀ : E4) - (e₁ : E4) := by
    simp [ι, x₁]
    abel
  rw [hdiff, inner_sub_left, horth, sub_zero, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp e₀.2, one_pow] at hinner
  norm_num at hinner

/-- **Witness 2 (unit quaternion sphere `S^3`, singular-locus stability)**: on `GeodS3` with
geodesic distance `d(x, y) = arccos ⟪x, y⟫` via `TauCeti.MetricSpace.ofRiemannianMetric`,
equilibrium `x_e = e₀`, singular locus `E_sing = {-e₀}`, `1`-Lipschitz embedding `ι`,
non-constant feature lift `H_net = id`, `1`-Lipschitz strictly convex
`C(y) = √(1 + ‖y - y₀‖²) - 1` (`y₀ = (e₀, e₀)`), `ε = 1`, `α = 2`, and `h(v) = -v`, every
hypothesis of `sNMODE_isAlphaExpStable_of_singularity` holds jointly, certifying `1`-exponential
stability with overshoot `√2` (with no local-maximum hypothesis on `E_sing`). -/
theorem sNMODE_s3_joint_witness :
    let E4 := EuclideanSpace ℝ (Fin 4)
    let GeodS3 :=
      TauCeti.WithMetric (TauCeti.sphereRoundMetric (n := 3) (E := E4))
    let _ : T3Space GeodS3 := (TauCeti.WithMetric.homeomorph _).symm.t3Space
    let _ : PreconnectedSpace Sphere3 := sphere3_preconnectedSpace
    let _ : PreconnectedSpace GeodS3 :=
      (TauCeti.WithMetric.homeomorph _).symm.surjective.denseRange.preconnectedSpace
        (TauCeti.WithMetric.homeomorph _).symm.continuous
    let _ : MetricSpace GeodS3 := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 3) GeodS3
    let e₀ : Sphere3 := ⟨EuclideanSpace.single 0 (1 : ℝ),
      mem_sphere_zero_iff_norm.mpr
        ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 4)).norm_eq_one 0)⟩
    let x_e : GeodS3 := TauCeti.WithMetric.toWithMetric _ e₀
    let x_ant : GeodS3 := TauCeti.WithMetric.toWithMetric _ (-e₀)
    let E_sing : Set GeodS3 := {x_ant}
    let _ : DecidablePred (· ∈ E_sing) := Classical.decPred _
    let ι : GeodS3 → E4 := Subtype.val ∘ TauCeti.WithMetric.ofWithMetric
    let h : E4 → E4 := fun v ↦ -v
    let H_net : E4 → E4 := id
    let y₀ : WithLp 2 (E4 × E4) := WithLp.toLp 2 ((e₀ : E4), (e₀ : E4))
    let C : WithLp 2 (E4 × E4) → ℝ := fun y ↦ Real.sqrt (1 + ‖y - y₀‖ ^ 2) - 1
    ∃ hι : ∀ x, Function.Injective (mvfderiv (𝓡 3) ι x),
      let g := baseVectorField (𝓡 3) ι hι h x_e
      let V := lyapunovCandidate ι (featureLift H_net) C 1 x_e
      let f := stableVectorField (𝓡 3) g V 2 E_sing
      E_sing.Finite ∧ x_e ∉ E_sing ∧
        ConvexOn ℝ univ C ∧ StrictConvexOn ℝ univ C ∧
        C (featureLift H_net (ι x_e)) = 0 ∧
        LipschitzWith 1 ι ∧ LipschitzWith 1 H_net ∧ LipschitzWith 1 C ∧
        (∀ x ∉ E_sing, MDifferentiableAt (𝓡 3) 𝓘(ℝ) V x) ∧
        (∀ x ∉ insert x_e E_sing, TauCeti.Manifold.mgradient (𝓡 3) V x ≠ 0) ∧
        V x_ant = 3 / 2 + Real.pi ^ 2 ∧
        (∃ x : GeodS3, g x ≠ 0) ∧
        IsQuasiGloballyStableWith (𝓡 3) f x_e E_sing 1 (Real.sqrt 2) ∧
        IsAlphaExpStable (𝓡 3) f x_e 1 := by
  extract_lets E4 GeodS3 instT3 instPreSph instPreGeod instMet e₀ x_e x_ant E_sing instDec ι h
    H_net y₀ C V
  have hι : ∀ x, Function.Injective (mvfderiv (𝓡 3) ι x) := by
    intro x v₁ v₂ hv
    rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
      TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at hv
    exact injective_mvfderiv_subtypeVal_sphere x.ofWithMetric hv
  refine ⟨hι, ?_⟩
  extract_lets g f
  have hE_fin : E_sing.Finite := finite_singleton x_ant
  have hxe_ne : x_e ≠ x_ant := by
    intro heq
    have hsub : (e₀ : E4) = (-e₀ : Sphere3) :=
      congrArg Subtype.val (congrArg TauCeti.WithMetric.ofWithMetric heq)
    have h0 := congrArg (fun v : E4 ↦ v 0) hsub
    have he₀0 : (e₀ : E4) 0 = 1 := by
      simp [e₀, EuclideanSpace.single]
    simp [he₀0] at h0
    linarith
  have hx_e_notMem : x_e ∉ E_sing := by simpa [E_sing] using hxe_ne
  have hC_scvx : StrictConvexOn ℝ univ C := s3_C_strictConvexOn y₀
  have hC_cvx : ConvexOn ℝ univ C := hC_scvx.convexOn
  have hC_xe : C (featureLift H_net (ι x_e)) = 0 := by
    simp [C, featureLift_def, H_net, y₀, ι, x_e]
  have hι_lip : LipschitzWith 1 ι := by
    intro x y
    rw [ENNReal.coe_one, one_mul]
    have hchord : edist (ι x) (ι y) ≤
        Manifold.riemannianEDist (𝓡 3) x.ofWithMetric y.ofWithMetric := by
      have h1 : edist (ι x) (ι y) = edist x.ofWithMetric y.ofWithMetric := rfl
      rw [h1]
      exact TauCeti.edist_le_riemannianEDist_sphere x.ofWithMetric y.ofWithMetric
    have hdist_eq :
        Manifold.riemannianEDist (𝓡 3) x.ofWithMetric y.ofWithMetric = edist x y := by
      rw [← s3_geod_edist_eq x y]
      rfl
    exact hchord.trans_eq hdist_eq
  have hH_lip : LipschitzWith 1 H_net := LipschitzWith.id
  have hC_lip : LipschitzWith 1 C := s3_C_lipschitz y₀
  have hdist_arccos : ∀ x : GeodS3, dist x x_e =
      Real.arccos ⟪(x.ofWithMetric : E4), (e₀ : E4)⟫_ℝ := by
    intro x
    have hed : edist x x_e = Manifold.riemannianEDist (𝓡 3) x.ofWithMetric e₀ := by
      change Manifold.riemannianEDist (𝓡 3) x x_e = _
      rw [s3_geod_edist_eq]
    rw [dist_edist, hed]
    exact sphere3_geodesicDist_eq_arccos x.ofWithMetric e₀
  have hC_eq : ∀ x : GeodS3, C (featureLift H_net (ι x)) =
      Real.sqrt (5 - 4 * ⟪(x.ofWithMetric : E4), (e₀ : E4)⟫_ℝ) - 1 := by
    intro x
    have hx_norm : ‖(x.ofWithMetric : E4)‖ = 1 := mem_sphere_zero_iff_norm.mp x.ofWithMetric.2
    have he₀_norm : ‖(e₀ : E4)‖ = 1 := mem_sphere_zero_iff_norm.mp e₀.2
    have hnorm_diff : ‖ι x - (e₀ : E4)‖ ^ 2 =
        2 - 2 * ⟪(x.ofWithMetric : E4), (e₀ : E4)⟫_ℝ := by
      rw [norm_sub_sq_real]
      change ‖(x.ofWithMetric : E4)‖ ^ 2 - 2 * ⟪(x.ofWithMetric : E4), (e₀ : E4)⟫_ℝ +
          ‖(e₀ : E4)‖ ^ 2 = 2 - 2 * ⟪(x.ofWithMetric : E4), (e₀ : E4)⟫_ℝ
      rw [hx_norm, he₀_norm]
      ring
    have hnorm_prod : ‖featureLift H_net (ι x) - y₀‖ ^ 2 =
        4 - 4 * ⟪(x.ofWithMetric : E4), (e₀ : E4)⟫_ℝ := by
      have hdist_sq : dist (featureLift H_net (ι x)) y₀ ^ 2 =
          dist (ι x) (e₀ : E4) ^ 2 + dist (ι x) (e₀ : E4) ^ 2 := by
        simp only [featureLift_def, H_net, id_eq, y₀, WithLp.prod_dist_eq_of_L2]
        rw [Real.sq_sqrt (by positivity)]
        rfl
      rw [← dist_eq_norm (featureLift H_net (ι x)) y₀, hdist_sq, dist_eq_norm, hnorm_diff]
      ring
    have h54 : 1 + ‖featureLift H_net (ι x) - y₀‖ ^ 2 =
        5 - 4 * ⟪(x.ofWithMetric : E4), (e₀ : E4)⟫_ℝ := by
      rw [hnorm_prod]
      ring
    dsimp [C]
    rw [h54]
  have hV_eq : V = fun x : GeodS3 ↦
      smoothedRelu (Real.sqrt (5 - 4 * ⟪(x.ofWithMetric : E4), (e₀ : E4)⟫_ℝ) - 1) +
        (Real.arccos ⟪(x.ofWithMetric : E4), (e₀ : E4)⟫_ℝ) ^ 2 := by
    funext x
    dsimp only [V]
    rw [lyapunovCandidate_def, hC_eq x, hC_xe, sub_zero, one_mul, hdist_arccos x]
  obtain ⟨hV_diff_raw, hV_grad_raw⟩ := s3_V_diff_and_grad e₀
  have hV_diff : ∀ x ∉ E_sing, MDifferentiableAt (𝓡 3) 𝓘(ℝ) V x := by
    rw [hV_eq]
    exact hV_diff_raw
  have hV_grad : ∀ x ∉ insert x_e E_sing, TauCeti.Manifold.mgradient (𝓡 3) V x ≠ 0 := by
    rw [hV_eq]
    exact hV_grad_raw
  have hV_ant : V x_ant = 3 / 2 + Real.pi ^ 2 := by
    rw [hV_eq]
    have he₀_norm : ‖(e₀ : E4)‖ = 1 := mem_sphere_zero_iff_norm.mp e₀.2
    have hinner_ant :
        ⟪(x_ant.ofWithMetric : E4), (e₀ : E4)⟫_ℝ = -1 := by
      simp [x_ant, inner_neg_left, he₀_norm]
    dsimp only
    rw [hinner_ant]
    have hsqrt9 : Real.sqrt (5 - 4 * (-1 : ℝ)) - 1 = 2 := by
      rw [show (5 - 4 * (-1 : ℝ)) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hsqrt9, smoothedRelu_of_one_le (by norm_num : (1 : ℝ) ≤ 2), Real.arccos_neg_one]
    ring
  have hg_ne : ∃ x : GeodS3, g x ≠ 0 := by
    let e₁ : Sphere3 := ⟨EuclideanSpace.single 1 (1 : ℝ),
      mem_sphere_zero_iff_norm.mpr
        ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 4)).norm_eq_one 1)⟩
    have horth : inner ℝ (e₁ : E4) (e₀ : E4) = 0 := by
      have h01 : (1 : Fin 4) ≠ 0 := by decide
      exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 4)).inner_eq_zero h01
    exact ⟨TauCeti.WithMetric.toWithMetric _ e₁,
      s3_baseVectorField_ne_zero e₀ e₁ horth hι⟩
  have hstab := sNMODE_isQuasiGloballyStableWith_of_singularity hι h H_net C x_e E_sing
    hι_lip hH_lip hC_lip zero_lt_one (by norm_num : (0 : ℝ) ≤ 2)
    hE_fin hx_e_notMem hV_diff hV_grad
  have hexp := sNMODE_isAlphaExpStable_of_singularity hι h H_net C x_e E_sing
    hι_lip hH_lip hC_lip zero_lt_one (by norm_num : (0 : ℝ) < 2)
    hE_fin hx_e_notMem hV_diff hV_grad
  have hrate : (2 : ℝ) / 2 = 1 := by norm_num
  have hsqrt2 : Real.sqrt (((1 / 2 : ℝ) * (((1 : ℝ≥0) : ℝ) *
      Real.sqrt (((1 : ℝ≥0) : ℝ) ^ 2 + 1) * (1 : ℝ≥0)) ^ 2 + 1) / 1) = Real.sqrt 2 := by
    norm_num
  rw [hrate, hsqrt2] at hstab
  rw [hrate] at hexp
  exact ⟨hE_fin, hx_e_notMem, hC_cvx, hC_scvx, hC_xe, hι_lip, hH_lip, hC_lip,
    hV_diff, hV_grad, hV_ant, hg_ne, hstab, hexp⟩

end Papers.arxiv_2510_05707
