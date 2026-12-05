module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Manzoni, "On the solution of the
   harmonic-divgrad PDEs system", arXiv:2501.07506 (v2), https://arxiv.org/abs/2501.07506, DOI:
   https://doi.org/10.1007/s10958-026-08676-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07506.HarmonicDivGradSystem
public import Papers.arxiv_2501_07506.SpaceFormKillingHopf

import PaperLib.Geometry.Riemannian.SphereLaplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization

/-!
# Explicit Spherical-Harmonic Modes, Scaling Identities, and Sharpness Witnesses

This module establishes the scaled round-sphere Laplace–Beltrami identity and constructs explicit
smooth nontrivial solutions on round spheres `S^{d+1}(1 / √K)` (`K > 0`, dimension `d + 1 ≥ 1`)
complementing Section 3 of Federico Manzoni, *"On the solution of the harmonic-divgrad PDEs
system"* (`arXiv:2501.07506v2`), under standard Lean axioms:

1. **Boundary regime `k₁ = 0`** (`isRiemannianHarmonicDivGradSolution_const_zero`,
   `counterexample_k₁_zero_sphere`): every constant scalar field `f = c` with `X = 0` solves the
   system for `(0, k₂)` (outside the `k₁ > 0, k₂ > 0` domain of Theorems 3.1–3.2), with `f ≠ 0`
   and `f ≠ div X` when `c ≠ 0`.
2. **General round-sphere Laplace–Beltrami scaling identity
   (`laplaceBeltrami_comp_ofWithMetric_sphereCurvatureMetric`)** and **first spherical harmonic
   (`ℓ = 1`) gradient eigenmode** (`sphereCoord0`, `laplaceBeltrami_sphereCoord0`,
   `roughLaplacian_mgradient_of_hasConstantSectionalCurvature`,
   `laplaceBeltrami_sphereCoord0_withMetric`): `Δ_{g_K} (v ∘ ofWithMetric) = K · Δ_{S^{d+1}} v`,
   giving `Δ f_K = -(d + 1) K f_K` and `(∇*∇)(grad f_K) = K grad f_K`.
3. **Sharpness along the `ℓ = 1` branch of the excluded resonance set `𝕁`**
   (`isRiemannianHarmonicDivGradSolution_smul_mgradient`,
   `counterexample_celestial_sphere_pos_params`, `exists_nontrivial_solution_sphere_of_lt_four`,
   `exists_nonconstant_solution_sphere_of_eq_four_k₁_zero`): explicit smooth nontrivial solutions
   with `f ≠ 0`, `X ≠ 0`, and `f ≠ div X` along the `ℓ = 1` resonance curve
   `k₁ = (d + 1) K (4 - K - k₂) / (K + k₂)` (including `(k₁, k₂) = (2, 1)` on unit `S²`), showing
   that excluding the resonance locus `𝕁` in Theorem 3.1 is necessary, and establishing sharpness of
   the supplementary Bochner energy thresholds (`4 ≤ K + k₂` and `k₁ = 0, 4 < K + k₂`).

## Source correspondence

- `main.tex` (`arXiv:2501.07506v2`): Section 3 (Definition 3.1,
  Lemma 3.1, Theorem 3.1, and Section 4 discussion of dropping `k₁ > 0, k₂ > 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_07506

open Bundle CovariantDerivative Function Manifold Metric Module Set TauCeti TauCeti.Manifold
open scoped Bundle ContDiff EuclideanSpace InnerProductSpace Laplacian Manifold
  RealInnerProductSpace TauCeti Topology

local instance instFactFinrankEuclideanSpaceSuccTwo (d : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private theorem inner_euclideanSpace_single_self {n : ℕ} (i : Fin n) :
    ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 1 := by
  rw [EuclideanSpace.inner_single_left, PiLp.single_apply]; simp

private theorem inner_euclideanSpace_single_of_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) :
    ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_single_left, PiLp.single_apply]; simp [h.symm]

private theorem norm_euclideanSpace_single_one {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_euclideanSpace_single_self]
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]

/-! ### 1. Boundary Regime `k₁ = 0`: Constant-Scalar Solutions -/

section ConstantScalarZeroMode

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- When `k₁ = 0`, every constant scalar field `fun _ ↦ c` paired with `0` solves
`IsRiemannianHarmonicDivGradSolution I 0 k₂ (fun _ ↦ c) 0` for arbitrary `k₂ : ℝ`. -/
theorem isRiemannianHarmonicDivGradSolution_const_zero (c k₂ : ℝ) :
    IsRiemannianHarmonicDivGradSolution I (M := M) 0 k₂ (fun _ ↦ c) 0 where
  contMDiff_scalar := contMDiff_const
  contMDiff_vec := contMDiff_zeroSection ℝ (TangentSpace I)
  scalar_eq x := by
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    simp [laplaceBeltrami_const, divergence_zero]
  vec_eq x := by simp [mgradient_const, CovariantDerivative.roughLaplacian_zero]

/-- Pseudo-Riemannian formulation of `isRiemannianHarmonicDivGradSolution_const_zero`. -/
theorem isHarmonicDivGradSolution_const_zero (c k₂ : ℝ) :
    IsHarmonicDivGradSolution (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
      (leviCivitaConnection I M) 0 k₂ (fun _ ↦ c) 0 :=
  (isHarmonicDivGradSolution_ofRiemannianBundle_iff 0 k₂ (fun _ ↦ c) 0).mpr
    (isRiemannianHarmonicDivGradSolution_const_zero I c k₂)

end ConstantScalarZeroMode

section ScaledSphereCarrier

/-- Smooth round metric of sectional curvature `K > 0` (radius `1 / √K`) on `S^{d+1} ⊂ ℝ^{d+2}`. -/
@[expose]
def sphereCurvatureMetric (d : ℕ) {K : ℝ} (hK : 0 < K) :
    ContMDiffRiemannianMetric (𝓡 (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
        TangentSpace (𝓡 (d + 1)) x) :=
  TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
    (1 / Real.sqrt K) (one_div_pos.mpr (Real.sqrt_pos.mpr hK))

/-- Definitional unfolding of `sphereCurvatureMetric`. -/
theorem sphereCurvatureMetric_def (d : ℕ) {K : ℝ} (hK : 0 < K) :
    sphereCurvatureMetric d hK =
      TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
        (1 / Real.sqrt K) (one_div_pos.mpr (Real.sqrt_pos.mpr hK)) := by rfl

/-- `T3Space` structure on `WithMetric (sphereCurvatureMetric d hK)`. -/
theorem t3Space_sphereCurvatureMetric (d : ℕ) {K : ℝ} (hK : 0 < K) :
    T3Space (WithMetric (sphereCurvatureMetric d hK)) :=
  (WithMetric.homeomorph (sphereCurvatureMetric d hK)).isEmbedding.t3Space

/-- Preconnectedness of the rescaled round `(d + 1)`-sphere `WithMetric gS` for `r > 0`. -/
theorem preconnectedSpace_withMetric_sphereRoundMetricOfRadius (d : ℕ) {r : ℝ} (hr : 0 < r) :
    PreconnectedSpace (WithMetric (TauCeti.sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1) r hr)) := by
  let gS := TauCeti.sphereRoundMetricOfRadius
    (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1) r hr
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (d + 2))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_cast; omega
  have _ : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :=
    Subtype.preconnectedSpace (isPathConnected_sphere
      (E := EuclideanSpace ℝ (Fin (d + 2))) hrank 0 zero_le_one).isConnected.isPreconnected
  exact DenseRange.preconnectedSpace (WithMetric.homeomorph gS).symm.surjective.denseRange
    (WithMetric.homeomorph gS).symm.continuous

/-- Preconnectedness of `WithMetric (sphereCurvatureMetric d hK)`. -/
theorem preconnectedSpace_sphereCurvatureMetric (d : ℕ) {K : ℝ} (hK : 0 < K) :
    PreconnectedSpace (WithMetric (sphereCurvatureMetric d hK)) :=
  preconnectedSpace_withMetric_sphereRoundMetricOfRadius d _

private theorem nonempty_sphereCurvatureMetric (d : ℕ) {K : ℝ} (hK : 0 < K) :
    Nonempty (WithMetric (sphereCurvatureMetric d hK)) :=
  ⟨WithMetric.toWithMetric (sphereCurvatureMetric d hK) ⟨EuclideanSpace.single 0 (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, norm_euclideanSpace_single_one]⟩⟩

/-- Connectedness of `WithMetric (sphereCurvatureMetric d hK)`. -/
theorem connectedSpace_sphereCurvatureMetric (d : ℕ) {K : ℝ} (hK : 0 < K) :
    ConnectedSpace (WithMetric (sphereCurvatureMetric d hK)) :=
  { toPreconnectedSpace := preconnectedSpace_sphereCurvatureMetric d hK
    toNonempty := nonempty_sphereCurvatureMetric d hK }

/-- Intrinsic Riemannian `MetricSpace` structure on `WithMetric (sphereCurvatureMetric d hK)`. -/
@[expose, instance_reducible]
def metricSpaceSphereCurvature (d : ℕ) {K : ℝ} (hK : 0 < K) :
    MetricSpace (WithMetric (sphereCurvatureMetric d hK)) :=
  let _ := t3Space_sphereCurvatureMetric d hK
  let _ := preconnectedSpace_sphereCurvatureMetric d hK
  MetricSpace.ofRiemannianMetric (𝓡 (d + 1)) (WithMetric (sphereCurvatureMetric d hK))

/-- **Counterexample for `k₁ = 0` on round spheres `S^{d+1}(1 / √K)`**:
For every `d : ℕ`, `K : ℝ` (`0 < K`), and `k₂ : ℝ` (including `0 ≤ k₂` and `4 ≤ K + k₂`), the
round `(d + 1)`-sphere of sectional curvature `K` is a positive-curvature space form admitting a
smooth solution `(f, X)` for `(0, k₂)` with `f ≠ 0` and `f ≠ divergence (𝓡 (d + 1)) X`. -/
theorem counterexample_k₁_zero_sphere (d : ℕ) {K : ℝ} (hK : 0 < K) (k₂ : ℝ) :
    let gS := sphereCurvatureMetric d hK
    let _ : MetricSpace (WithMetric gS) := metricSpaceSphereCurvature d hK
    IsSpaceForm (𝓡 (d + 1)) (WithMetric gS) K ∧
      ∃ (f : WithMetric gS → ℝ) (X : Π p : WithMetric gS, TangentSpace (𝓡 (d + 1)) p),
        IsRiemannianHarmonicDivGradSolution (𝓡 (d + 1)) 0 k₂ f X ∧
          f ≠ 0 ∧ f ≠ divergence (𝓡 (d + 1)) X := by
  intro gS _
  refine ⟨isSpaceForm_sphereRoundMetricOfRadius d hK, fun _ ↦ (1 : ℝ), 0,
    isRiemannianHarmonicDivGradSolution_const_zero (𝓡 (d + 1)) 1 k₂, ?_, ?_⟩
  · obtain ⟨z₀⟩ := nonempty_sphereCurvatureMetric d hK
    intro h0; have hz := congrFun h0 z₀; simp at hz
  · obtain ⟨z₀⟩ := nonempty_sphereCurvatureMetric d hK
    let _ : IsManifold (𝓡 (d + 1)) 2 (WithMetric gS) := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle (𝓡 (d + 1)) 1 (EuclideanSpace ℝ (Fin (d + 1)))
        (fun x : WithMetric gS ↦ TangentSpace (𝓡 (d + 1)) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    intro hdiv
    have hz : (1 : ℝ) = divergence (𝓡 (d + 1)) 0 z₀ := congrFun hdiv z₀
    rw [divergence_zero] at hz; norm_num at hz

end ScaledSphereCarrier

/-! ### 2. First Spherical Harmonic (`ℓ = 1`) and Rough-Laplacian Gradient Eigenmode -/

section FirstSphericalHarmonic

/-- First ambient coordinate function `p ↦ ⟪e₀, p⟫` on the unit `(d + 1)`-sphere `S^{d+1}`. -/
def sphereCoord0 (d : ℕ) (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) : ℝ :=
  ⟪EuclideanSpace.single 0 (1 : ℝ), (p : EuclideanSpace ℝ (Fin (d + 2)))⟫_ℝ

/-- Unapplied definitional formula for `sphereCoord0`. -/
theorem sphereCoord0_def (d : ℕ) :
    sphereCoord0 d = fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
      ⟪EuclideanSpace.single 0 (1 : ℝ), (p : EuclideanSpace ℝ (Fin (d + 2)))⟫_ℝ := by rfl

/-- Pointwise evaluation formula for `sphereCoord0`. -/
@[simp, grind =]
theorem sphereCoord0_apply (d : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    sphereCoord0 d p =
      ⟪EuclideanSpace.single 0 (1 : ℝ), (p : EuclideanSpace ℝ (Fin (d + 2)))⟫_ℝ := by rfl

/-- `sphereCoord0 d` is smooth (`C^∞`) on the unit `(d + 1)`-sphere. -/
theorem contMDiff_sphereCoord0 (d : ℕ) :
    ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ (sphereCoord0 d) := by
  let L : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))
  have heq : sphereCoord0 d = L ∘ Subtype.val := by funext p; simp [L]
  rw [heq]; exact L.contDiff.contMDiff.comp contMDiff_coe_sphere

private def sphereNorthPole (d : ℕ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, norm_euclideanSpace_single_one]⟩

private theorem sphereCoord0_northPole (d : ℕ) : sphereCoord0 d (sphereNorthPole d) = 1 := by
  rw [sphereCoord0_apply]; exact inner_euclideanSpace_single_self (0 : Fin (d + 2))

/-- `sphereCoord0 d` is not identically zero on `S^{d+1}`. -/
theorem sphereCoord0_ne_zero (d : ℕ) : sphereCoord0 d ≠ 0 := by
  intro h0
  have hp := congrFun h0 (sphereNorthPole d)
  rw [sphereCoord0_northPole, Pi.zero_apply] at hp
  exact one_ne_zero hp

private def sphereEquatorPoint (d : ℕ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 :=
  ⟨EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, norm_euclideanSpace_single_one]⟩

private theorem norm_mgradient_sphereCoord0_equator_sq (d : ℕ) :
    ‖mgradient (𝓡 (d + 1)) (sphereCoord0 d) (sphereEquatorPoint d)‖ ^ 2 = 1 := by
  have hsq := TauCeti.norm_mgradient_inner_coe_sphere_sq (n := d + 1)
    (EuclideanSpace.single (0 : Fin (d + 2)) (1 : ℝ)) (sphereEquatorPoint d)
  rw [sphereCoord0_def, hsq, norm_euclideanSpace_single_one]
  have hne : (⟨1, by omega⟩ : Fin (d + 2)) ≠ 0 := fun h ↦ Nat.one_ne_zero (congrArg Fin.val h)
  have horth : ⟪EuclideanSpace.single (0 : Fin (d + 2)) (1 : ℝ),
      (sphereEquatorPoint d : EuclideanSpace ℝ (Fin (d + 2)))⟫_ℝ = 0 :=
    inner_euclideanSpace_single_of_ne hne
  rw [horth]; ring

/-- `mgradient (𝓡 (d + 1)) (sphereCoord0 d)` does not vanish identically on `S^{d+1}`. -/
theorem mgradient_sphereCoord0_ne_zero (d : ℕ) :
    mgradient (𝓡 (d + 1)) (sphereCoord0 d) ≠ 0 := by
  intro h0
  have hq : mgradient (𝓡 (d + 1)) (sphereCoord0 d) (sphereEquatorPoint d) = 0 :=
    congrFun h0 (sphereEquatorPoint d)
  have hsq := norm_mgradient_sphereCoord0_equator_sq d
  rw [hq, norm_zero, zero_pow two_ne_zero] at hsq
  exact zero_ne_one hsq

/-- **Eigenvalue identity for `sphereCoord0` (`ℓ = 1`)**:
`Δ_{S^{d+1}} (sphereCoord0 d) = -(d + 1) · sphereCoord0 d`. -/
theorem laplaceBeltrami_sphereCoord0 (d : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    laplaceBeltrami (𝓡 (d + 1)) (sphereCoord0 d) p = -((d + 1 : ℝ)) * sphereCoord0 d p := by
  let L : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))
  have heq : sphereCoord0 d = (L : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) ∘ Subtype.val := by
    funext q; simp [L]
  have hhom : ∀ t : ℝ, 0 < t →
      (L : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (t • (p : _)) =
        t ^ 1 * (L : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (p : _) := fun t _ ↦ by
    rw [pow_one, L.map_smul, smul_eq_mul]
  have hfderiv : fderiv ℝ (L : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) = fun _ ↦ L :=
    funext fun _ ↦ L.fderiv
  have hΔ : Δ (L : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (p : _) = 0 := by
    rw [TauCeti.laplacian_eq_traceL, hfderiv, fderiv_const_apply, map_zero]
  have heig := TauCeti.laplaceBeltrami_comp_coe_sphere_of_homogeneous_of_laplacian_eq_zero
    (n := d + 1) (F := (L : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)) (p := p) (ℓ := 1)
    L.contDiff.contDiffAt hhom hΔ
  have hLp : L (p : EuclideanSpace ℝ (Fin (d + 2))) = sphereCoord0 d p := by simp [L]
  conv_lhs => rw [heq]
  rw [heig, hLp]; push_cast; ring

end FirstSphericalHarmonic

section RoughLaplacianGradientEigenfield

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] in
private theorem contMDiff_mgradient_infty {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    CMDiff ∞ (T% (mgradient I f)) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hfm : ContMDiff I 𝓘(ℝ) ((∞ : ℕ∞ω) + 1) f := by simpa using hf
  exact contMDiff_mgradient (n := ∞) hfm

/-- **Rough-Laplacian eigenfield identity for scalar Laplace eigenfunctions on Einstein manifolds**:
if `f : M → ℝ` is smooth with `Δ f = -μ f` everywhere and `Ric_x = ρ g_x`, then at `x`,
`(∇*∇)(grad f)(x) = (μ - ρ) • grad f(x)`. -/
theorem roughLaplacian_mgradient_of_laplaceBeltrami_eq_neg_mul
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {μ ρ : ℝ}
    (heig : ∀ y : M, laplaceBeltrami I f y = -μ * f y)
    {x : M} (hRic : ∀ u v : TangentSpace I x,
      (leviCivitaConnection I M).ricciTensor x u v = ρ * ⟪u, v⟫_ℝ) :
    (leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) (mgradient I f) x =
      (μ - ρ) • mgradient I f x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  apply ext_inner_right ℝ
  intro w
  have hlap_eq : laplaceBeltrami I f = fun y : M ↦ (-μ) • f y := funext fun y ↦ by simp [heig y]
  have hmdf : mvfderiv I (laplaceBeltrami I f) x w = -μ * ⟪mgradient I f x, w⟫_ℝ := by
    rw [hlap_eq, mvfderiv_const_smul ((hf x).mdifferentiableAt (by simp)),
      smul_apply, smul_eq_mul, inner_mgradient]
  have hRic' : (leviCivitaConnection I M).ricciTensor x w (mgradient I f x) =
      ρ * ⟪mgradient I f x, w⟫_ℝ := by rw [hRic w (mgradient I f x), real_inner_comm]
  rw [(leviCivitaConnection I M).roughLaplacian_eq_sum (leviCivitaConnection I M)
      (mgradient I f) x b, inner_neg_left, sum_inner,
    sum_inner_secondCovariantDerivative_mgradient_self hf x b w, hmdf, hRic',
    real_inner_smul_left]
  ring

/-- **Rough-Laplacian eigenfield identity on constant-sectional-curvature manifolds**:
if `(M, g)` has constant sectional curvature `K` and `f : M → ℝ` is smooth with `Δ f = -μ f`, then
`(∇*∇)(grad f)(x) = (μ - (dim M - 1) K) • grad f(x)`. -/
theorem roughLaplacian_mgradient_of_hasConstantSectionalCurvature
    {K : ℝ} (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) K)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {μ : ℝ}
    (heig : ∀ y : M, laplaceBeltrami I f y = -μ * f y) (x : M) :
    (leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) (mgradient I f) x =
      (μ - ((Module.finrank ℝ E : ℝ) - 1) * K) • mgradient I f x := by
  refine roughLaplacian_mgradient_of_laplaceBeltrami_eq_neg_mul hf heig fun u v ↦ ?_
  have hRic :=
    (hK.hasSectionalCurvatureAt x).ricciTensor_eq (torsion_leviCivitaConnection_eq_zero I)
  simpa [TauCeti.finrank_tangentSpace] using LinearMap.congr_fun (LinearMap.congr_fun hRic u) v

end RoughLaplacianGradientEigenfield

section ScaledSphereEigenmode

private def withMetricRiemannianIsometryOfEqInner
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hinner : ∀ x : M, ∀ v w : TangentSpace I x, g₁.inner x v w = g₂.inner x v w) :
    RiemannianIsometry I I (WithMetric g₁) (WithMetric g₂) where
  toDiffeomorph := WithMetric.diffeomorphWithMetric g₁ g₂ ∞
  inner_mfderiv' x v w := by
    have hcomp : (WithMetric.ofWithMetric : WithMetric g₂ → M) ∘
        WithMetric.diffeomorphWithMetric g₁ g₂ ∞ =
        (WithMetric.ofWithMetric : WithMetric g₁ → M) := by
      funext y
      rw [Function.comp_apply, WithMetric.diffeomorphWithMetric_apply,
        WithMetric.ofWithMetric_toWithMetric]
    have hmv (u : TangentSpace I x) :
        mfderiv I I (WithMetric.ofWithMetric : WithMetric g₂ → M)
          (WithMetric.diffeomorphWithMetric g₁ g₂ ∞ x)
          (mfderiv I I (WithMetric.diffeomorphWithMetric g₁ g₂ ∞) x u) =
          mfderiv I I (WithMetric.ofWithMetric : WithMetric g₁ → M) x u := by
      rw [← ContinuousLinearMap.comp_apply,
        ← mfderiv_comp x (WithMetric.hasMFDerivAt_ofWithMetric _).mdifferentiableAt
          ((WithMetric.diffeomorphWithMetric g₁ g₂ ∞).contMDiff.mdifferentiable (by simp) x),
        hcomp]
      rfl
    rw [WithMetric.inner_def, WithMetric.inner_def, hmv v, hmv w,
      WithMetric.diffeomorphWithMetric_apply, WithMetric.ofWithMetric_toWithMetric,
      hinner x.ofWithMetric]

private def withMetricRiemannianIsometryTarget
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hinner : ∀ x : M, ∀ v w : TangentSpace I x, g.inner x v w = inner ℝ v w) :
    RiemannianIsometry I I (WithMetric g) M where
  toDiffeomorph := WithMetric.diffeomorph g ∞
  inner_mfderiv' x v w := by
    have hcoe : ⇑(WithMetric.diffeomorph g ∞) = WithMetric.ofWithMetric :=
      WithMetric.coe_diffeomorph ∞
    rw [hcoe, WithMetric.inner_def, ← hinner x.ofWithMetric]

private theorem laplaceBeltrami_withMetric_eq_target
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hinner : ∀ x : M, ∀ v w : TangentSpace I x, g.inner x v w = inner ℝ v w)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (y : WithMetric g) :
    laplaceBeltrami I (f ∘ WithMetric.ofWithMetric) y = laplaceBeltrami I f y.ofWithMetric := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 (WithMetric g) := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric g ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let Φ : RiemannianIsometry I I (WithMetric g) M := withMetricRiemannianIsometryTarget g hinner
  have hΦ : ⇑Φ = (WithMetric.ofWithMetric : WithMetric g → M) := WithMetric.coe_diffeomorph ∞
  have hcomp : (f ∘ (WithMetric.ofWithMetric : WithMetric g → M)) = f ∘ Φ := by rw [hΦ]
  rw [hcomp, Φ.laplaceBeltrami_comp ((hf (Φ y)).of_le (by simp)), hΦ]

private theorem laplaceBeltrami_withMetric_rescale_const_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (y : WithMetric (g₀.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc)) :
    laplaceBeltrami I (f ∘ WithMetric.ofWithMetric) y =
      c⁻¹ * laplaceBeltrami I (f ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric g₀ y.ofWithMetric) := by
  let gR := g₀.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hscale := g₀.laplaceBeltrami_rescale_const (by simp) hc (hf.of_le (by simp)) y.ofWithMetric
  refine Eq.trans ?_ (Eq.trans hscale (congrArg (c⁻¹ * ·) ?_))
  · let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gR.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
      Bundle.instIsContMDiffRiemannianBundle gR
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    exact laplaceBeltrami_withMetric_eq_target gR (fun _ _ _ ↦ rfl) hf y
  · let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
      Bundle.instIsContMDiffRiemannianBundle g₀
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    exact (laplaceBeltrami_withMetric_eq_target g₀ (fun _ _ _ ↦ rfl) hf
      (WithMetric.toWithMetric g₀ y.ofWithMetric)).symm

private def sphereUnitMetric (d : ℕ) :
    ContMDiffRiemannianMetric (𝓡 (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
        TangentSpace (𝓡 (d + 1)) x) :=
  (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)).ofLE le_top

private def sphereRescaledMetric (d : ℕ) {K : ℝ} (hK : 0 < K) :
    ContMDiffRiemannianMetric (𝓡 (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
        TangentSpace (𝓡 (d + 1)) x) :=
  (sphereUnitMetric d).rescale (fun _ ↦ (1 / Real.sqrt K) ^ 2) contMDiff_const
    fun _ ↦ pow_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hK)) 2

private def sphereCurvatureToRescaledIsometry (d : ℕ) {K : ℝ} (hK : 0 < K) :
    RiemannianIsometry (𝓡 (d + 1)) (𝓡 (d + 1))
      (WithMetric (sphereCurvatureMetric d hK))
      (WithMetric (sphereRescaledMetric d hK)) :=
  withMetricRiemannianIsometryOfEqInner (sphereCurvatureMetric d hK)
    (sphereRescaledMetric d hK) fun p v w ↦ by
      have h₁ : (sphereCurvatureMetric d hK).inner p v w =
          (1 / Real.sqrt K) ^ 2 * inner ℝ v w := by
        rw [sphereCurvatureMetric_def, TauCeti.sphereRoundMetricOfRadius_inner]
      have h₂ : (sphereRescaledMetric d hK).inner p v w =
          (1 / Real.sqrt K) ^ 2 * inner ℝ v w := by
        dsimp only [sphereRescaledMetric, sphereUnitMetric]
        rw [ContMDiffRiemannianMetric.rescale_inner, ContMDiffRiemannianMetric.ofLE_inner,
          TauCeti.sphereRoundMetric_inner, TauCeti.inner_tangentSpace_sphere]
      exact h₁.trans h₂.symm

private theorem laplaceBeltrami_comp_ofWithMetric_unitMetric (d : ℕ)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → ℝ}
    (hv : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ v)
    (w : WithMetric (sphereUnitMetric d)) :
    laplaceBeltrami (𝓡 (d + 1)) (v ∘ WithMetric.ofWithMetric) w =
      laplaceBeltrami (𝓡 (d + 1)) v w.ofWithMetric := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1
  let _ : IsContMDiffRiemannianBundle (𝓡 (d + 1)) 1 (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : S ↦ TangentSpace (𝓡 (d + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  exact laplaceBeltrami_withMetric_eq_target (sphereUnitMetric d) (fun p u v' ↦ by
    dsimp only [sphereUnitMetric]
    rw [ContMDiffRiemannianMetric.ofLE_inner, TauCeti.sphereRoundMetric_inner,
      TauCeti.inner_tangentSpace_sphere]) hv w

private theorem laplaceBeltrami_comp_ofWithMetric_rescaledMetric (d : ℕ) {K : ℝ} (hK : 0 < K)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → ℝ}
    (hv : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ v)
    (y : WithMetric (sphereRescaledMetric d hK)) :
    laplaceBeltrami (𝓡 (d + 1)) (v ∘ WithMetric.ofWithMetric) y =
      K * laplaceBeltrami (𝓡 (d + 1)) v y.ofWithMetric := by
  have hscale := laplaceBeltrami_withMetric_rescale_const_aux (sphereUnitMetric d)
    (pow_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hK)) 2) hv y
  have hrK : (((1 / Real.sqrt K) ^ 2)⁻¹ : ℝ) = K := by
    rw [div_pow, one_pow, Real.sq_sqrt hK.le, one_div, inv_inv]
  refine hscale.trans ?_
  rw [laplaceBeltrami_comp_ofWithMetric_unitMetric d hv, WithMetric.ofWithMetric_toWithMetric, hrK]

/-- **Laplace–Beltrami scaling identity on `S^{d+1}(1 / √K)`**:
for any smooth function `v` on the unit `(d + 1)`-sphere `S^{d+1}`, the Laplace–Beltrami operator
of `v ∘ WithMetric.ofWithMetric` on `WithMetric (sphereCurvatureMetric d hK)` satisfies
`Δ_{g_K} (v ∘ ofWithMetric)(z) = K · Δ_{S^{d+1}} v (z.ofWithMetric)`. -/
theorem laplaceBeltrami_comp_ofWithMetric_sphereCurvatureMetric (d : ℕ) {K : ℝ} (hK : 0 < K)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → ℝ}
    (hv : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ v)
    (z : WithMetric (sphereCurvatureMetric d hK)) :
    laplaceBeltrami (𝓡 (d + 1)) (v ∘ WithMetric.ofWithMetric) z =
      K * laplaceBeltrami (𝓡 (d + 1)) v z.ofWithMetric := by
  let WC := WithMetric (sphereCurvatureMetric d hK)
  let WR := WithMetric (sphereRescaledMetric d hK)
  let _ : IsManifold (𝓡 (d + 1)) 2 WC := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡 (d + 1)) 2 WR := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 (d + 1)) 1 (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : WC ↦ TangentSpace (𝓡 (d + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 (d + 1)) 1 (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : WR ↦ TangentSpace (𝓡 (d + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let Ψ := sphereCurvatureToRescaledIsometry d hK
  have hΨ_coe : ⇑Ψ = ⇑(WithMetric.diffeomorphWithMetric (sphereCurvatureMetric d hK)
      (sphereRescaledMetric d hK) ∞) := rfl
  have hΨ_fn : (v ∘ (WithMetric.ofWithMetric : WC → _)) =
      (v ∘ (WithMetric.ofWithMetric : WR → _)) ∘ Ψ := by
    funext x; simp only [Function.comp_apply, hΨ_coe, WithMetric.diffeomorphWithMetric_apply]
  have hfR : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ (v ∘ (WithMetric.ofWithMetric : WR → _)) :=
    hv.comp WithMetric.contMDiff_ofWithMetric
  have hstep1 : laplaceBeltrami (𝓡 (d + 1)) (v ∘ WithMetric.ofWithMetric) z =
      laplaceBeltrami (𝓡 (d + 1)) (v ∘ WithMetric.ofWithMetric) (Ψ z) := by
    conv_lhs => rw [hΨ_fn]
    exact Ψ.laplaceBeltrami_comp ((hfR (Ψ z)).of_le (by simp))
  have hΨz : (Ψ z).ofWithMetric = z.ofWithMetric := by
    rw [hΨ_coe, WithMetric.diffeomorphWithMetric_apply, WithMetric.ofWithMetric_toWithMetric]
  rw [hstep1, laplaceBeltrami_comp_ofWithMetric_rescaledMetric d hK hv (Ψ z), hΨz]

/-- **Scaled `ℓ = 1` eigenvalue identity on `S^{d+1}(1 / √K)`**:
on `WithMetric (sphereCurvatureMetric d hK)`, `Δ (sphereCoord0 d ∘ ofWithMetric)(z) =
-(d + 1) K · (sphereCoord0 d ∘ ofWithMetric)(z)`. -/
theorem laplaceBeltrami_sphereCoord0_withMetric (d : ℕ) {K : ℝ} (hK : 0 < K)
    (z : WithMetric (sphereCurvatureMetric d hK)) :
    laplaceBeltrami (𝓡 (d + 1)) (sphereCoord0 d ∘ WithMetric.ofWithMetric) z =
      -((d + 1 : ℝ) * K) * (sphereCoord0 d ∘ WithMetric.ofWithMetric) z := by
  rw [laplaceBeltrami_comp_ofWithMetric_sphereCurvatureMetric d hK (contMDiff_sphereCoord0 d) z,
    laplaceBeltrami_sphereCoord0 d z.ofWithMetric, Function.comp_apply]
  ring

/-- Rough-Laplacian gradient eigenfield identity on `WithMetric (sphereCurvatureMetric d hK)`:
`(∇*∇)(grad (sphereCoord0 d ∘ ofWithMetric))(z) = K • grad (sphereCoord0 d ∘ ofWithMetric)(z)`. -/
theorem roughLaplacian_mgradient_sphereCoord0_withMetric (d : ℕ) {K : ℝ} (hK : 0 < K)
    (z : WithMetric (sphereCurvatureMetric d hK)) :
    let gS := sphereCurvatureMetric d hK
    let _ : T2Space (WithMetric gS) := (WithMetric.homeomorph gS).isEmbedding.t2Space
    (leviCivitaConnection (𝓡 (d + 1)) (WithMetric gS)).roughLaplacian
        (leviCivitaConnection (𝓡 (d + 1)) (WithMetric gS))
        (mgradient (𝓡 (d + 1)) (sphereCoord0 d ∘ WithMetric.ofWithMetric)) z =
      K • mgradient (𝓡 (d + 1)) (sphereCoord0 d ∘ WithMetric.ofWithMetric) z := by
  intro gS _
  let _ : MetricSpace (WithMetric gS) := metricSpaceSphereCurvature d hK
  have hSF : IsSpaceForm (𝓡 (d + 1)) (WithMetric gS) K := isSpaceForm_sphereRoundMetricOfRadius d hK
  have hf_K : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞
      (sphereCoord0 d ∘ (WithMetric.ofWithMetric : WithMetric gS → _)) :=
    (contMDiff_sphereCoord0 d).comp WithMetric.contMDiff_ofWithMetric
  have h := roughLaplacian_mgradient_of_hasConstantSectionalCurvature
    hSF.hasConstantSectionalCurvature hf_K (laplaceBeltrami_sphereCoord0_withMetric d hK) z
  have hcoeff : (d + 1 : ℝ) * K -
      ((Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) : ℝ) - 1) * K = K := by
    rw [finrank_euclideanSpace_fin]; push_cast; ring
  exact h.trans (by rw [hcoeff])

/-- Non-vanishing of `sphereCoord0 d ∘ WithMetric.ofWithMetric` on `S^{d+1}(r)`. -/
theorem sphereCoord0_comp_ofWithMetric_ne_zero (d : ℕ) {r : ℝ} (hr : 0 < r) :
    let gS := TauCeti.sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1) r hr
    (sphereCoord0 d ∘ (WithMetric.ofWithMetric : WithMetric gS → _)) ≠ 0 := by
  intro gS h0
  have hp := congrFun h0 (WithMetric.toWithMetric gS (sphereNorthPole d))
  rw [Function.comp_apply, WithMetric.ofWithMetric_toWithMetric, sphereCoord0_northPole,
    Pi.zero_apply] at hp
  exact one_ne_zero hp

/-- Non-vanishing of `mgradient (𝓡 (d + 1)) (sphereCoord0 d ∘ WithMetric.ofWithMetric)`. -/
theorem mgradient_sphereCoord0_comp_ofWithMetric_ne_zero (d : ℕ) {r : ℝ} (hr : 0 < r) :
    let gS := TauCeti.sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1) r hr
    mgradient (𝓡 (d + 1)) (sphereCoord0 d ∘ (WithMetric.ofWithMetric : WithMetric gS → _)) ≠
      0 := by
  intro gS hgrad0
  have hunit_ne : mgradient (𝓡 (d + 1)) (sphereCoord0 d) (sphereEquatorPoint d) ≠ 0 := fun hq ↦ by
    have hsq := norm_mgradient_sphereCoord0_equator_sq d
    rw [hq, norm_zero, zero_pow two_ne_zero] at hsq; exact zero_ne_one hsq
  let v := mgradient (𝓡 (d + 1)) (sphereCoord0 d) (sphereEquatorPoint d)
  have hmv_ne : mvfderiv (𝓡 (d + 1)) (sphereCoord0 d) (sphereEquatorPoint d) v ≠ 0 := by
    rw [← inner_mgradient, real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hunit_ne)
  let z₁ : WithMetric gS := WithMetric.toWithMetric gS (sphereEquatorPoint d)
  let w : TangentSpace (𝓡 (d + 1)) z₁ :=
    mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) (WithMetric.toWithMetric gS) (sphereEquatorPoint d) v
  have hz₁ : mgradient (𝓡 (d + 1)) (sphereCoord0 d ∘ WithMetric.ofWithMetric) z₁ = 0 :=
    congrFun hgrad0 z₁
  have hmv_zero : mvfderiv (𝓡 (d + 1)) (sphereCoord0 d ∘ WithMetric.ofWithMetric) z₁ w = 0 := by
    rw [← inner_mgradient, hz₁, inner_zero_left]
  rw [WithMetric.mvfderiv_comp_ofWithMetric_apply,
    WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric] at hmv_zero
  exact hmv_ne hmv_zero

private theorem smul_mgradient_sphereCoord0_withMetric_ne_zero
    (d : ℕ) {K c : ℝ} (hK : 0 < K) (hc : c ≠ 0) :
    let gS := sphereCurvatureMetric d hK
    c • mgradient (𝓡 (d + 1))
      (sphereCoord0 d ∘ (WithMetric.ofWithMetric : WithMetric gS → _)) ≠ 0 := by
  intro gS hX0
  have hgrad0 : mgradient (𝓡 (d + 1))
      (sphereCoord0 d ∘ (WithMetric.ofWithMetric : WithMetric gS → _)) = 0 :=
    funext fun z : WithMetric gS ↦ (smul_eq_zero.mp (by
      simpa only [Pi.smul_apply, Pi.zero_apply] using congrFun hX0 z)).resolve_left hc
  exact mgradient_sphereCoord0_comp_ofWithMetric_ne_zero d
    (one_div_pos.mpr (Real.sqrt_pos.mpr hK)) hgrad0

private theorem sphereCoord0_withMetric_ne_divergence_smul_mgradient
    (d : ℕ) {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    let gS := sphereCurvatureMetric d hK
    let f_K : WithMetric gS → ℝ := sphereCoord0 d ∘ WithMetric.ofWithMetric
    f_K ≠ divergence (𝓡 (d + 1)) (c • mgradient (𝓡 (d + 1)) f_K) := by
  intro gS f_K hdiv
  let _ : IsManifold (𝓡 (d + 1)) 2 (WithMetric gS) := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 (d + 1)) 1 (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : WithMetric gS ↦ TangentSpace (𝓡 (d + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hf_K : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ f_K :=
    (contMDiff_sphereCoord0 d).comp WithMetric.contMDiff_ofWithMetric
  let z₀ : WithMetric gS := WithMetric.toWithMetric gS (sphereNorthPole d)
  have hz₀ : (sphereCoord0 d ∘ WithMetric.ofWithMetric) z₀ = 1 := by
    rw [Function.comp_apply, WithMetric.ofWithMetric_toWithMetric, sphereCoord0_northPole]
  have hz : f_K z₀ = divergence (𝓡 (d + 1)) (c • mgradient (𝓡 (d + 1)) f_K) z₀ := congrFun hdiv z₀
  dsimp only [f_K] at hz
  rw [divergence_smul (𝓡 (d + 1)) c _ z₀ (mdifferentiable_mgradient (hf_K.of_le (by simp)) z₀),
    ← laplaceBeltrami_def, laplaceBeltrami_sphereCoord0_withMetric d hK z₀, hz₀] at hz
  linarith [mul_pos hc (mul_pos (by positivity : (0 : ℝ) < (d + 1 : ℝ)) hK)]

end ScaledSphereEigenmode

/-! ### 3. Gradient-Ansatz Solutions, Celestial `S²` Counterexample & Sharp `K + k₂ < 4` Theorem -/

section GradientAnsatzAndSharpness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **General gradient-ansatz solution lemma**:
if `f : M → ℝ` is smooth with `Δ f = -(d + 1) K f` and `(∇*∇)(grad f) = K • grad f`, and
`0 < K + k₂`, then `(f, (2 / (K + k₂)) • grad f)` solves `IsRiemannianHarmonicDivGradSolution I
k₁ k₂` for `k₁ = (d + 1) K (4 - K - k₂) / (K + k₂)`. -/
theorem isRiemannianHarmonicDivGradSolution_smul_mgradient
    {d : ℕ} {K k₂ : ℝ} (hKk₂ : 0 < K + k₂) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hlap : ∀ x : M, laplaceBeltrami I f x = -((d + 1 : ℝ) * K) * f x)
    (hrough : ∀ x : M,
      (leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) (mgradient I f) x =
        K • mgradient I f x) :
    IsRiemannianHarmonicDivGradSolution I (((d + 1 : ℝ) * K * (4 - K - k₂)) / (K + k₂)) k₂
      f ((2 / (K + k₂)) • mgradient I f) where
  contMDiff_scalar := hf
  contMDiff_vec := contMDiff_const.smul_section (contMDiff_mgradient_infty hf)
  scalar_eq x := by
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hgrad_md : MDifferentiableAt I I.tangent
        (fun y ↦ (⟨y, mgradient I f y⟩ : TangentBundle I M)) x :=
      mdifferentiable_mgradient (hf.of_le (by simp)) x
    have hdiv : divergence I ((2 / (K + k₂)) • mgradient I f) x =
        (2 / (K + k₂)) * (-((d + 1 : ℝ) * K) * f x) := by
      rw [divergence_smul I (2 / (K + k₂)) (mgradient I f) x hgrad_md,
        ← laplaceBeltrami_def, hlap x]
    rw [hlap x, hdiv]; have hne : K + k₂ ≠ 0 := hKk₂.ne'; field_simp [hne]; ring
  vec_eq x := by
    let cov := leviCivitaConnection I M
    rw [Pi.smul_apply, cov.roughLaplacian_const_smul cov (2 / (K + k₂)) x, hrough x,
      smul_smul, smul_smul]
    have hcoeff : -k₂ * (2 / (K + k₂)) - 2 / (K + k₂) * K + 2 = 0 := by
      have hne : K + k₂ ≠ 0 := hKk₂.ne'; field_simp [hne]; ring
    rw [← sub_smul, ← add_smul, hcoeff, zero_smul]

end GradientAnsatzAndSharpness

section MainCounterexamples

/-- Harmonic–divgrad solution property of `(sphereCoord0 1, grad (sphereCoord0 1))` on the unit
round 2-sphere `S² ⊂ ℝ³` for `k₁ = 2` and `k₂ = 1`. -/
theorem isRiemannianHarmonicDivGradSolution_celestial_sphere :
    IsRiemannianHarmonicDivGradSolution (𝓡 2) 2 1
      (sphereCoord0 1) (mgradient (𝓡 2) (sphereCoord0 1)) := by
  have hlap : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      laplaceBeltrami (𝓡 2) (sphereCoord0 1) p = -(((1 : ℕ) + 1 : ℝ) * 1) * sphereCoord0 1 p :=
    fun p ↦ by rw [laplaceBeltrami_sphereCoord0 1 p]; norm_num
  have hrough : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (leviCivitaConnection (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).roughLaplacian
        (leviCivitaConnection (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
        (mgradient (𝓡 2) (sphereCoord0 1)) p =
        (1 : ℝ) • mgradient (𝓡 2) (sphereCoord0 1) p := fun p ↦ by
    have h := roughLaplacian_mgradient_of_hasConstantSectionalCurvature
      TauCeti.hasConstantSectionalCurvature_sphere (contMDiff_sphereCoord0 1) hlap p
    have hcoeff : (((1 : ℕ) + 1 : ℝ) * 1 -
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) * 1) = 1 := by
      rw [finrank_euclideanSpace_fin]; norm_num
    rw [h, hcoeff]
  have hsol := isRiemannianHarmonicDivGradSolution_smul_mgradient (d := 1) (K := 1) (k₂ := 1)
    (by norm_num) (contMDiff_sphereCoord0 1) hlap hrough
  have hk₁ : (((1 : ℕ) + 1 : ℝ) * 1 * (4 - 1 - 1)) / (1 + 1) = 2 := by norm_num
  have hc : (2 : ℝ) / (1 + 1) = 1 := by norm_num
  rw [hk₁, hc, one_smul] at hsol; exact hsol

private theorem counterexample_sphere_pos_params_aux (d : ℕ) {K k₂ : ℝ} (hK : 0 < K)
    (hKk₂ : 0 < K + k₂) :
    let gS := sphereCurvatureMetric d hK
    let _ : MetricSpace (WithMetric gS) := metricSpaceSphereCurvature d hK
    IsSpaceForm (𝓡 (d + 1)) (WithMetric gS) K ∧
      ∃ (f : WithMetric gS → ℝ) (X : Π p : WithMetric gS, TangentSpace (𝓡 (d + 1)) p),
        IsRiemannianHarmonicDivGradSolution (𝓡 (d + 1))
            (((d + 1 : ℝ) * K * (4 - K - k₂)) / (K + k₂)) k₂ f X ∧
          IsHarmonicDivGradSolution
            (ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 (d + 1)) (WithMetric gS))
            (leviCivitaConnection (𝓡 (d + 1)) (WithMetric gS))
            (((d + 1 : ℝ) * K * (4 - K - k₂)) / (K + k₂)) k₂ f X ∧
          f ≠ 0 ∧ X ≠ 0 ∧ f ≠ divergence (𝓡 (d + 1)) X := by
  intro gS _
  let f_K : WithMetric gS → ℝ := sphereCoord0 d ∘ WithMetric.ofWithMetric
  have hf_K : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ f_K :=
    (contMDiff_sphereCoord0 d).comp WithMetric.contMDiff_ofWithMetric
  have hsol := isRiemannianHarmonicDivGradSolution_smul_mgradient hKk₂ hf_K
    (laplaceBeltrami_sphereCoord0_withMetric d hK)
    (roughLaplacian_mgradient_sphereCoord0_withMetric d hK)
  have hr : 0 < 1 / Real.sqrt K := one_div_pos.mpr (Real.sqrt_pos.mpr hK)
  have hc_pos : 0 < 2 / (K + k₂) := div_pos zero_lt_two hKk₂
  refine ⟨isSpaceForm_sphereRoundMetricOfRadius d hK, f_K,
    (2 / (K + k₂)) • mgradient (𝓡 (d + 1)) f_K, hsol,
    (isHarmonicDivGradSolution_ofRiemannianBundle_iff _ _ _ _).mpr hsol,
    sphereCoord0_comp_ofWithMetric_ne_zero d hr,
    smul_mgradient_sphereCoord0_withMetric_ne_zero d hK hc_pos.ne',
    sphereCoord0_withMetric_ne_divergence_smul_mgradient d hK hc_pos⟩

/-- **Strictly positive parameter counterexample on the unit celestial 2-sphere `S² ⊂ ℝ³`**:
With `D = 4` (`d = 1`, dimension `D - 2 = 2`), `K = 1 > 0`, `k₁ = 2 > 0`, and `k₂ = 1 > 0`, the unit
sphere `WithMetric (sphereCurvatureMetric 1 _)` endowed with its intrinsic Riemannian metric
`metricSpaceSphereCurvature` satisfies `IsSpaceForm (𝓡 2) _ 1` (including `IsRiemannianManifold`)
and admits a smooth nontrivial solution `(f, X)` of both `IsRiemannianHarmonicDivGradSolution` and
`IsHarmonicDivGradSolution` with `f ≠ 0`, `X ≠ 0`, and `f ≠ divergence (𝓡 2) X`. -/
theorem counterexample_celestial_sphere_pos_params :
    let gS := sphereCurvatureMetric 1 (one_pos : (0 : ℝ) < 1)
    let _ : MetricSpace (WithMetric gS) := metricSpaceSphereCurvature 1 (one_pos : (0 : ℝ) < 1)
    IsSpaceForm (𝓡 2) (WithMetric gS) 1 ∧
      ∃ (f : WithMetric gS → ℝ) (X : Π p : WithMetric gS, TangentSpace (𝓡 2) p),
        IsRiemannianHarmonicDivGradSolution (𝓡 2) 2 1 f X ∧
          IsHarmonicDivGradSolution
            (ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 2) (WithMetric gS))
            (leviCivitaConnection (𝓡 2) (WithMetric gS))
            2 1 f X ∧
          f ≠ 0 ∧ X ≠ 0 ∧ f ≠ divergence (𝓡 2) X := by
  have hk₁ : (((1 : ℕ) + 1 : ℝ) * (1 : ℝ) * (4 - 1 - 1)) / (1 + 1) = 2 := by norm_num
  obtain ⟨hSF, f, X, hR, hP, hf0, hX0, hdiv⟩ :=
    counterexample_sphere_pos_params_aux 1 (one_pos : (0 : ℝ) < 1) (k₂ := 1) (by norm_num)
  rw [hk₁] at hR hP
  exact ⟨hSF, f, X, hR, hP, hf0, hX0, hdiv⟩

/-- **Exact sharpness of the `4 ≤ K + k₂` trivialization threshold across dimensions & curvatures**:
For every `d : ℕ` (in particular `d ≥ 1`, dimension `d + 1 ≥ 2`), `K : ℝ` (`0 < K`), and `k₂ : ℝ`
(`0 ≤ k₂`) satisfying `K + k₂ < 4`, `S^{d+1}(1 / √K)` admits `k₁ > 0`
(`k₁ = (d + 1) K (4 - K - k₂) / (K + k₂)`) and a smooth solution `(f, X)` with `f ≠ 0`, `X ≠ 0`,
and `f ≠ divergence (𝓡 (d + 1)) X`. -/
theorem exists_nontrivial_solution_sphere_of_lt_four
    (d : ℕ) {K : ℝ} (hK : 0 < K) {k₂ : ℝ} (hk₂ : 0 ≤ k₂) (hlt : K + k₂ < 4) :
    let gS := sphereCurvatureMetric d hK
    let _ : MetricSpace (WithMetric gS) := metricSpaceSphereCurvature d hK
    IsSpaceForm (𝓡 (d + 1)) (WithMetric gS) K ∧
      ∃ k₁ : ℝ, 0 < k₁ ∧ ∃ (f : WithMetric gS → ℝ)
        (X : Π p : WithMetric gS, TangentSpace (𝓡 (d + 1)) p),
        IsRiemannianHarmonicDivGradSolution (𝓡 (d + 1)) k₁ k₂ f X ∧
          f ≠ 0 ∧ X ≠ 0 ∧ f ≠ divergence (𝓡 (d + 1)) X := by
  intro gS _
  have hKk₂ : 0 < K + k₂ := add_pos_of_pos_of_nonneg hK hk₂
  have hd_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  have hk₁_pos : 0 < ((d + 1 : ℝ) * K * (4 - K - k₂)) / (K + k₂) :=
    div_pos (mul_pos (mul_pos hd_pos hK) (by linarith)) hKk₂
  let f_K : WithMetric gS → ℝ := sphereCoord0 d ∘ WithMetric.ofWithMetric
  have hf_K : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ f_K :=
    (contMDiff_sphereCoord0 d).comp WithMetric.contMDiff_ofWithMetric
  have hc_pos : 0 < 2 / (K + k₂) := div_pos zero_lt_two hKk₂
  exact ⟨isSpaceForm_sphereRoundMetricOfRadius d hK, _, hk₁_pos, f_K,
    (2 / (K + k₂)) • mgradient (𝓡 (d + 1)) f_K,
    isRiemannianHarmonicDivGradSolution_smul_mgradient hKk₂ hf_K
      (laplaceBeltrami_sphereCoord0_withMetric d hK)
      (roughLaplacian_mgradient_sphereCoord0_withMetric d hK),
    sphereCoord0_comp_ofWithMetric_ne_zero d _,
    smul_mgradient_sphereCoord0_withMetric_ne_zero d hK hc_pos.ne',
    sphereCoord0_withMetric_ne_divergence_smul_mgradient d hK hc_pos⟩

/-- **Borderline `K + k₂ = 4`, `k₁ = 0` non-constant mode**:
When `K + k₂ = 4` (`0 < K`) and `k₁ = 0`, `(f_K, (1 / 2) • mgradient f_K)` is a smooth non-constant
solution on `S^{d+1}(1 / √K)` with `X ≠ 0` and `f ≠ divergence (𝓡 (d + 1)) X`, showing `4 < K + k₂`
is also sharp for classifying `k₁ = 0` solutions as `(f = const, X = 0)`. -/
theorem exists_nonconstant_solution_sphere_of_eq_four_k₁_zero
    (d : ℕ) {K k₂ : ℝ} (hK : 0 < K) (heq : K + k₂ = 4) :
    let gS := sphereCurvatureMetric d hK
    let _ : MetricSpace (WithMetric gS) := metricSpaceSphereCurvature d hK
    IsSpaceForm (𝓡 (d + 1)) (WithMetric gS) K ∧
      ∃ (f : WithMetric gS → ℝ) (X : Π p : WithMetric gS, TangentSpace (𝓡 (d + 1)) p),
        IsRiemannianHarmonicDivGradSolution (𝓡 (d + 1)) 0 k₂ f X ∧
          f ≠ 0 ∧ X ≠ 0 ∧ f ≠ divergence (𝓡 (d + 1)) X := by
  intro gS _
  have hKk₂ : 0 < K + k₂ := by linarith
  let f_K : WithMetric gS → ℝ := sphereCoord0 d ∘ WithMetric.ofWithMetric
  have hf_K : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ f_K :=
    (contMDiff_sphereCoord0 d).comp WithMetric.contMDiff_ofWithMetric
  have hsol := isRiemannianHarmonicDivGradSolution_smul_mgradient hKk₂ hf_K
    (laplaceBeltrami_sphereCoord0_withMetric d hK)
    (roughLaplacian_mgradient_sphereCoord0_withMetric d hK)
  have hk₁ : (((d + 1 : ℝ) * K * (4 - K - k₂)) / (K + k₂)) = 0 := by
    have h4 : 4 - K - k₂ = 0 := by linarith
    rw [h4, mul_zero, zero_div]
  have hc : 2 / (K + k₂) = (1 / 2 : ℝ) := by rw [heq]; norm_num
  rw [hk₁, hc] at hsol
  exact ⟨isSpaceForm_sphereRoundMetricOfRadius d hK, f_K,
    (1 / 2 : ℝ) • mgradient (𝓡 (d + 1)) f_K, hsol,
    sphereCoord0_comp_ofWithMetric_ne_zero d _,
    smul_mgradient_sphereCoord0_withMetric_ne_zero d hK (by norm_num),
    sphereCoord0_withMetric_ne_divergence_smul_mgradient d hK (by norm_num)⟩

end MainCounterexamples

end Papers.arxiv_2501_07506

end
