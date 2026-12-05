module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Geometry-preserving
   Numerical Scheme for Riemannian Stochastic Differential Equations", arXiv:2504.12631v1,
   https://arxiv.org/abs/2504.12631v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Papers.arxiv_2504_12631.ExpApproximation
public import Papers.arxiv_2504_12631.SdeAndScheme

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.Manifold.IsManifold.Pi

/-!
# Intrinsic Submanifold Bridge, Compactness Sufficiency, and Unit Sphere Geometry

This module bridges the ambient constraint-set formulation `zeroLocus h` of embedded submanifolds
in Euclidean space with `Manifold.IsEmbeddedSubmanifold`, proves automatic satisfaction of the
standing normal-coercivity, gradient-lower-bound, and higher-derivative assumptions on compact
manifolds, and develops the explicit Riemannian geometry and spherical Brownian motion Itô SDE on
the unit sphere `S^n ⊂ ℝ^{n+1}` under standard Lean axioms.

## Main declarations

* `finrank_normalSpace_eq`, `finrank_tangentSpace_eq`: normal dimension `m` and tangent dimension
  `n` on `fullRankLocus h`.
* `ker_fderiv_eq_tangentSpace`, `surjective_fderiv_of_mem_fullRankLocus`,
  `IsRegularZeroLocus.isRegularValue_zero`, `IsRegularZeroLocus.isEmbeddedSubmanifold`,
  `IsRegularZeroLocus.submanifoldTangentSubspace_eq_tangentSpace`,
  `IsRegularZeroLocus.exists_inducedManifold_smoothEmbedding`: regular level-set bridge to
  `Manifold.IsEmbeddedSubmanifold` and induced `C³` smooth-embedding manifold structure.
* `HasNormalCoercivity.hasGradLowerBound`,
  `IsRegularZeroLocus.exists_hasNormalCoercivity_of_isCompact`,
  `IsRegularZeroLocus.exists_hasGradLowerBound_of_isCompact`,
  `IsRegularZeroLocus.exists_hasHigherDerivBounds_of_isCompact`: compactness sufficiency for
  Assumptions 3 and 4.
* `sphereConstraint`, `zeroLocus_sphereConstraint`, `gradient_sphereConstraint`,
  `isRegularZeroLocus_sphereConstraint`, `hasGradLowerBound_sphereConstraint`,
  `hasNormalCoercivity_sphereConstraint`, `hasHigherDerivBounds_sphereConstraint`: unit sphere
  constraint `h(x) = ‖x‖² - 1` and verification of all manifold regularity assumptions.
* `mem_tangentSpace_sphereConstraint_iff`, `normalProj_sphereConstraint`,
  `tangentProj_sphereConstraint`, `secondFundamentalForm_sphereConstraint`,
  `geoCurve_sphereConstraint`, `geoExp_sphereConstraint`: closed-form projections, second
  fundamental form, geodesics, and exponential map on `S^n`.
* `sphereDrift`, `sphereDiff`, `sphereDiff_eq_tangentProj`, `differentiable_sphereDiff`,
  `fderiv_sphereDiff`, `stratToItoDrift_sphereDiff`, `stratToItoTanDrift_sphereDiff`,
  `stratToItoNormDrift_sphereDiff`, `sum_inner_sphereDiff_mul`, `isTangentCoeff_sphere`,
  `hasCoeffLipschitz_sphere`, `hasCoeffBound_sphere`: spherical Brownian motion coefficients and
  Stratonovich-to-Itô drift `- (n / 2) • x`.

## Source correspondence

* Section 2.1 (`N_x M` and `T_x M` dimensions), Section 4 (compactness remark following
  Assumption 3), and Sections 6.1--6.2 (Brownian motion and closed-form exponential map on `S^n`)
  of Wang and Solo (arXiv:2504.12631v1).

## Formalization Notes

* None in this module.
-/

public section
noncomputable section

open Filter Finset Function Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2504_12631

/-! ### 1. Normal/tangent dimensions and `Manifold.IsEmbeddedSubmanifold` bridge -/
section SubmanifoldBridge
variable {n m : ℕ} {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}

/-- On `fullRankLocus h`, the normal space `normalSpace h x` has real dimension `m`. -/
theorem finrank_normalSpace_eq {x : EuclideanSpace ℝ (Fin (n + m))} (hx : x ∈ fullRankLocus h) :
    Module.finrank ℝ (normalSpace h x) = m := by
  rw [normalSpace_def, finrank_span_eq_card (mem_fullRankLocus_iff.mp hx), Fintype.card_fin]

/-- On `fullRankLocus h`, the tangent space `tangentSpace h x` has real dimension `n`. -/
theorem finrank_tangentSpace_eq {x : EuclideanSpace ℝ (Fin (n + m))} (hx : x ∈ fullRankLocus h) :
    Module.finrank ℝ (tangentSpace h x) = n := by
  have horth := Submodule.finrank_add_finrank_orthogonal (normalSpace h x)
  rw [← tangentSpace_def, finrank_normalSpace_eq hx, finrank_euclideanSpace_fin] at horth
  omega

/-- Under `IsRegularZeroLocus h`, `normalSpace h x` has dimension `m` at every `x ∈ zeroLocus h`.
-/
theorem IsRegularZeroLocus.finrank_normalSpace_eq (hr : IsRegularZeroLocus h)
    {x : EuclideanSpace ℝ (Fin (n + m))} (hx : x ∈ zeroLocus h) :
    Module.finrank ℝ (normalSpace h x) = m :=
  Papers.arxiv_2504_12631.finrank_normalSpace_eq (hr.zeroLocus_subset_fullRankLocus hx)

/-- Under `IsRegularZeroLocus h`, `tangentSpace h x` has dimension `n` at every `x ∈ zeroLocus h`.
-/
theorem IsRegularZeroLocus.finrank_tangentSpace_eq (hr : IsRegularZeroLocus h)
    {x : EuclideanSpace ℝ (Fin (n + m))} (hx : x ∈ zeroLocus h) :
    Module.finrank ℝ (tangentSpace h x) = n :=
  Papers.arxiv_2504_12631.finrank_tangentSpace_eq (hr.zeroLocus_subset_fullRankLocus hx)

private lemma fderiv_apply_eq_inner_gradient {x : EuclideanSpace ℝ (Fin (n + m))}
    (hh : DifferentiableAt ℝ h x)
    (v : EuclideanSpace ℝ (Fin (n + m))) (l : Fin m) :
    fderiv ℝ h x v l = inner ℝ (gradient (fun y ↦ h y l) x) v := by
  rw [fderiv_pi (differentiableAt_pi.mp hh), ContinuousLinearMap.pi_apply, inner_gradient_left]

/-- At a differentiable point `x` of `h`, the kernel of `fderiv ℝ h x` equals `tangentSpace h x`.
-/
theorem ker_fderiv_eq_tangentSpace {x : EuclideanSpace ℝ (Fin (n + m))}
    (hh : DifferentiableAt ℝ h x) :
    LinearMap.ker (fderiv ℝ h x).toLinearMap = tangentSpace h x := by
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, funext_iff, Pi.zero_apply,
    fderiv_apply_eq_inner_gradient hh, mem_tangentSpace_iff]

/-- At a differentiable point `x ∈ fullRankLocus h`, `fderiv ℝ h x` is surjective onto `Fin m → ℝ`.
-/
theorem surjective_fderiv_of_mem_fullRankLocus {x : EuclideanSpace ℝ (Fin (n + m))}
    (hh : DifferentiableAt ℝ h x)
    (hx : x ∈ fullRankLocus h) :
    Function.Surjective (fderiv ℝ h x) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ h x).toLinearMap
  rw [ker_fderiv_eq_tangentSpace hh, finrank_tangentSpace_eq hx, finrank_euclideanSpace_fin] at hrk
  have hrange : Module.finrank ℝ (LinearMap.range (fderiv ℝ h x).toLinearMap) =
      Module.finrank ℝ (Fin m → ℝ) := by rw [Module.finrank_fin_fun]; omega
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrange)

/-- Under `IsRegularZeroLocus h`, `0 : Fin m → ℝ` is a regular value of `h`. -/
theorem IsRegularZeroLocus.isRegularValue_zero (hr : IsRegularZeroLocus h) :
    TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))) 𝓘(ℝ, Fin m → ℝ) h 0 := by
  rw [TauCeti.isRegularValue_iff]
  intro x hx
  rw [TauCeti.isRegularPoint_iff, mfderiv_eq_fderiv]
  exact surjective_fderiv_of_mem_fullRankLocus (hr.contDiff.differentiable (by norm_num) x)
    (hr.zeroLocus_subset_fullRankLocus (mem_zeroLocus.mpr hx))

/-- Under `IsRegularZeroLocus h`, `zeroLocus h` is an `n`-dimensional `C³` embedded submanifold of
`EuclideanSpace ℝ (Fin (n + m))` in the intrinsic sense of `Manifold.IsEmbeddedSubmanifold`. -/
theorem IsRegularZeroLocus.isEmbeddedSubmanifold (hr : IsRegularZeroLocus h) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))) 3 n (zeroLocus h) := by
  have hpre : zeroLocus h = h ⁻¹' ({0} : Set (Fin m → ℝ)) := by ext x; simp [mem_zeroLocus]
  have hdim_le : Module.finrank ℝ (Fin m → ℝ) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + m))) :=
    by
    rw [Module.finrank_fin_fun, finrank_euclideanSpace_fin]; omega
  have hdim_sub : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + m))) - Module.finrank ℝ (Fin m → ℝ) =
    n := by
    rw [Module.finrank_fin_fun, finrank_euclideanSpace_fin]; omega
  have hsub := Manifold.isEmbeddedSubmanifold_preimage_regularValue (r := 3) (by norm_num)
    hr.contDiff.contMDiff BoundarylessManifold.isInteriorPoint hr.isRegularValue_zero hdim_le
  rwa [hdim_sub, ← hpre] at hsub

/-- Under `IsRegularZeroLocus h`, `Manifold.submanifoldTangentSubspace` of `zeroLocus h` at
`x ∈ zeroLocus h` coincides with `tangentSpace h x`. -/
theorem IsRegularZeroLocus.submanifoldTangentSubspace_eq_tangentSpace (hr : IsRegularZeroLocus h)
    {x : EuclideanSpace ℝ (Fin (n + m))} (hx : x ∈ zeroLocus h) :
    Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))) (zeroLocus h) x =
      tangentSpace h x := by
  have hpre : zeroLocus h = h ⁻¹' ({0} : Set (Fin m → ℝ)) := by ext y; simp [mem_zeroLocus]
  have hx' : x ∈ h ⁻¹' ({0} : Set (Fin m → ℝ)) := by rwa [← hpre]
  rw [hpre, Manifold.submanifoldTangentSubspace_preimage_regularValue (r := 3) (by norm_num)
    hr.contDiff.contMDiff BoundarylessManifold.isInteriorPoint hr.isRegularValue_zero hx',
    mfderiv_eq_fderiv]
  exact ker_fderiv_eq_tangentSpace (hr.contDiff.differentiable (by norm_num) x)

/-- Under `IsRegularZeroLocus h`, `zeroLocus h` inherits a `C³` manifold structure modeled on
`Fin n → ℝ` for which `Subtype.val : zeroLocus h → EuclideanSpace ℝ (Fin (n + m))` is a `C³` smooth
    embedding. -/
theorem IsRegularZeroLocus.exists_inducedManifold_smoothEmbedding (hr : IsRegularZeroLocus h) :
    ∃ C : ChartedSpace (Fin n → ℝ) (zeroLocus h),
      let _ := C
      IsManifold 𝓘(ℝ, Fin n → ℝ) 3 (zeroLocus h) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))) 3
        (Subtype.val : zeroLocus h → EuclideanSpace ℝ (Fin (n + m))) :=
  hr.isEmbeddedSubmanifold.exists_inducedManifold_smoothEmbedding
end SubmanifoldBridge

/-! ### 2. Compactness sufficiency for Assumptions 3 and 4 -/
section CompactnessSufficiency
variable {n m : ℕ} {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}

/-- Singular-value coercivity `HasNormalCoercivity h L₁` implies `HasGradLowerBound h L₁`. -/
theorem HasNormalCoercivity.hasGradLowerBound {L₁ : ℝ} (hc : HasNormalCoercivity h L₁) :
    HasGradLowerBound h L₁ := by
  rw [hasNormalCoercivity_iff] at hc
  rw [hasGradLowerBound_iff]
  refine ⟨hc.1, fun x hx l ↦ ?_⟩
  have hspec := hc.2 x hx (EuclideanSpace.single l (1 : ℝ))
  have hnorm : ‖EuclideanSpace.single l (1 : ℝ)‖ = 1 := by simp [EuclideanSpace.single]
  have hsum :
      ∑ i : Fin m, (EuclideanSpace.single l (1 : ℝ)).ofLp i • gradient (fun y ↦ h y i) x =
        gradient (fun y ↦ h y l) x := by simp [EuclideanSpace.single]
  rwa [hnorm, mul_one, hsum] at hspec

/-- On any compact regular zero locus `zeroLocus h`, `h` satisfies `HasNormalCoercivity h L₁` for
some `L₁ > 0`. -/
theorem IsRegularZeroLocus.exists_hasNormalCoercivity_of_isCompact (hr : IsRegularZeroLocus h)
    (hK : IsCompact (zeroLocus h)) : ∃ L₁ : ℝ, HasNormalCoercivity h L₁ := by
  by_cases hne : (zeroLocus h).Nonempty
  · by_cases hm : m = 0
    · subst hm
      exact ⟨1, (hasNormalCoercivity_iff _ _).mpr
        ⟨one_pos, fun _ _ c ↦ by simp [Subsingleton.elim c 0]⟩⟩
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      let S : Set (EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin m)) :=
        zeroLocus h ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1
      have hS_ne : S.Nonempty := hne.prod
        ⟨EuclideanSpace.single ⟨0, hm_pos⟩ (1 : ℝ), by simp [EuclideanSpace.single]⟩
      let φ : EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin m) → ℝ :=
        fun p ↦ ‖∑ l : Fin m, p.2.ofLp l • gradient (fun y ↦ h y l) p.1‖
      have hgrad_cont : ∀ l : Fin m, Continuous (fun x ↦ gradient (fun y ↦ h y l) x) :=
        fun l ↦ (contDiff_component hr.contDiff l).continuous_gradient (by norm_num)
      have hproj_cont : ∀ l : Fin m, Continuous (fun c : EuclideanSpace ℝ (Fin m) ↦ c.ofLp l) :=
        fun l ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) l).continuous
      have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
      obtain ⟨p₀, hp₀S, hmin⟩ :=
        (hK.prod (isCompact_sphere 0 1)).exists_isMinOn hS_ne hφ_cont.continuousOn
      have hφ_pos : 0 < φ p₀ := by
        refine lt_of_le_of_ne (norm_nonneg _) fun hzero ↦ ?_
        have hli := Fintype.linearIndependent_iff.mp (hr.linearIndependent p₀.1 hp₀S.1)
          (fun l ↦ p₀.2.ofLp l) (norm_eq_zero.mp hzero.symm)
        have hp2_zero : p₀.2 = 0 := by ext l; exact hli l
        have hnorm1 : ‖p₀.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp₀S.2
        simp [hp2_zero] at hnorm1
      refine ⟨φ p₀, (hasNormalCoercivity_iff _ _).mpr ⟨hφ_pos, fun x hx c ↦ ?_⟩⟩
      by_cases hc0 : c = 0
      · simp [hc0]
      · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
        let u : EuclideanSpace ℝ (Fin m) := ‖c‖⁻¹ • c
        have hu_sphere : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
            inv_mul_cancel₀ hc_pos.ne']
        have hle : φ p₀ ≤ φ (x, u) := hmin ⟨hx, hu_sphere⟩
        have hpull : ∑ l : Fin m, (‖c‖⁻¹ * c.ofLp l) • gradient (fun y ↦ h y l) x =
            ‖c‖⁻¹ • ∑ l : Fin m, c.ofLp l • gradient (fun y ↦ h y l) x := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (smul_smul _ _ _).symm
        have hφ_scale :
            φ (x, u) = ‖c‖⁻¹ * ‖∑ l : Fin m, c.ofLp l • gradient (fun y ↦ h y l) x‖ := by
          dsimp [φ, u]
          rw [hpull, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
        exact (le_inv_mul_iff₀' hc_pos).mp (hφ_scale ▸ hle)
  · exact ⟨1, (hasNormalCoercivity_iff _ _).mpr ⟨one_pos, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩⟩

/-- On any compact regular zero locus `zeroLocus h`, `h` satisfies `HasGradLowerBound h L₁` for
some `L₁ > 0`. -/
theorem IsRegularZeroLocus.exists_hasGradLowerBound_of_isCompact (hr : IsRegularZeroLocus h)
    (hK : IsCompact (zeroLocus h)) : ∃ L₁ : ℝ, HasGradLowerBound h L₁ :=
  let ⟨L₁, hL₁⟩ := hr.exists_hasNormalCoercivity_of_isCompact hK
  ⟨L₁, hL₁.hasGradLowerBound⟩

/-- On any compact regular zero locus `zeroLocus h`, `h` satisfies `HasHigherDerivBounds h L₂ L₃`
for some `L₂, L₃ > 0`. -/
theorem IsRegularZeroLocus.exists_hasHigherDerivBounds_of_isCompact (hr : IsRegularZeroLocus h)
    (hK : IsCompact (zeroLocus h)) : ∃ L₂ L₃ : ℝ, HasHigherDerivBounds h L₂ L₃ := by
  let d₂ : Fin m → EuclideanSpace ℝ (Fin (n + m)) → ℝ :=
    fun i x ↦ ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ h z i) y) x‖
  let d₃ : Fin m → EuclideanSpace ℝ (Fin (n + m)) → ℝ := fun i x ↦ ‖iteratedFDeriv ℝ 3
    (fun z ↦ h z i) x‖
  have hd₂_cont : ∀ l : Fin m, Continuous (d₂ l) := fun l ↦ Continuous.norm
    (((contDiff_component hr.contDiff l).fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).continuous
  have hd₃_cont : ∀ l : Fin m, Continuous (d₃ l) := fun l ↦ Continuous.norm
    ((contDiff_component hr.contDiff l).continuous_iteratedFDeriv (m := 3) le_rfl)
  have hcont₂ : Continuous (fun x ↦ ∑ i : Fin m, d₂ i x) := by fun_prop
  have hcont₃ : Continuous (fun x ↦ ∑ i : Fin m, d₃ i x) := by fun_prop
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn hcont₂.continuousOn
  obtain ⟨C₃, hC₃⟩ := hK.exists_bound_of_continuousOn hcont₃.continuousOn
  refine ⟨max 1 C₂, max 1 C₃, (hasHigherDerivBounds_iff _ _ _).mpr
    ⟨lt_of_lt_of_le zero_lt_one (le_max_left 1 C₂),
      lt_of_lt_of_le zero_lt_one (le_max_left 1 C₃), ?_, ?_⟩⟩
  · intro x hx l w w'
    have hle : d₂ l x ≤ max 1 C₂ := by
      have h1 := hC₂ x hx
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)] at h1
      exact (Finset.single_le_sum (f := fun i ↦ d₂ i x) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ l)).trans (h1.trans (le_max_right 1 C₂))
    calc |fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ h z l) y) x w w'|
        = ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ h z l) y) x w w'‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ h z l) y) x w‖ * ‖w'‖ :=
          ContinuousLinearMap.le_opNorm _ w'
      _ ≤ (d₂ l x * ‖w‖) * ‖w'‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ w
      _ ≤ max 1 C₂ * ‖w‖ * ‖w'‖ := by gcongr
  · intro x hx l w
    have hle : d₃ l x ≤ max 1 C₃ := by
      have h1 := hC₃ x hx
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)] at h1
      exact (Finset.single_le_sum (f := fun i ↦ d₃ i x) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ l)).trans (h1.trans (le_max_right 1 C₃))
    have hprod : (∏ i : Fin 3, ‖![w, w, w] i‖) = ‖w‖ ^ 3 := by
      rw [Fin.prod_univ_three]; simp; ring
    calc |iteratedFDeriv ℝ 3 (fun z ↦ h z l) x ![w, w, w]|
        = ‖iteratedFDeriv ℝ 3 (fun z ↦ h z l) x ![w, w, w]‖ := (Real.norm_eq_abs _).symm
      _ ≤ d₃ l x * ∏ i : Fin 3, ‖![w, w, w] i‖ := ContinuousMultilinearMap.le_opNorm _ _
      _ = d₃ l x * ‖w‖ ^ 3 := by rw [hprod]
      _ ≤ max 1 C₃ * ‖w‖ ^ 3 := by gcongr
end CompactnessSufficiency

/-! ### 3. Unit sphere `S^n ⊂ ℝ^{n+1}` geometry and closed-form exponential map -/
section UnitSphereGeometry

/-- Constraint map `h(x) = ‖x‖² - 1` cutting out the unit sphere `S^n ⊂ ℝ^{n+1}` (`m = 1`). -/
def sphereConstraint (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) → Fin 1 → ℝ := fun x _ ↦ ‖x‖ ^ 2 - 1

/-- Definitional unfolding of `sphereConstraint`. -/
theorem sphereConstraint_def (n : ℕ) : sphereConstraint n = fun x _ ↦ ‖x‖ ^ 2 - 1 := by rfl

@[simp, grind =]
theorem sphereConstraint_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (l : Fin 1) :
    sphereConstraint n x l = ‖x‖ ^ 2 - 1 := by rfl

@[simp, grind =]
theorem mem_zeroLocus_sphereConstraint_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ zeroLocus (sphereConstraint n) ↔ ‖x‖ = 1 := by
  rw [mem_zeroLocus_iff_forall]
  refine ⟨fun hx ↦ ?_, fun hx _ ↦ by simp [hx]⟩
  rcases sq_eq_one_iff.mp (sub_eq_zero.mp (hx 0)) with h1 | hm1
  · exact h1
  · linarith [norm_nonneg x]

/-- The zero locus of `sphereConstraint n` is `Metric.sphere 0 1` in `ℝ^{n+1}`. -/
theorem zeroLocus_sphereConstraint (n : ℕ) :
    zeroLocus (sphereConstraint n) = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  ext x; simp

/-- The unit sphere `zeroLocus (sphereConstraint n)` is compact. -/
theorem isCompact_zeroLocus_sphereConstraint (n : ℕ) :
    IsCompact (zeroLocus (sphereConstraint n)) := by
  rw [zeroLocus_sphereConstraint]; exact isCompact_sphere 0 1

/-- The unit sphere `zeroLocus (sphereConstraint n)` is nonempty for every `n : ℕ`. -/
theorem zeroLocus_sphereConstraint_nonempty (n : ℕ) :
    (zeroLocus (sphereConstraint n)).Nonempty :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), by simp [EuclideanSpace.single]⟩

/-- Smoothness (`C^∞`) of `sphereConstraint n`. -/
theorem contDiff_infty_sphereConstraint (n : ℕ) : ContDiff ℝ ∞ (sphereConstraint n) := by
  refine contDiff_pi.mpr fun _ ↦ ?_
  have heq : (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖x‖ ^ 2 - 1) = fun x ↦ inner ℝ x x - 1 := by
    ext x; rw [real_inner_self_eq_norm_sq]
  rw [sphereConstraint_def]; dsimp; rw [heq]
  exact (contDiff_id.inner ℝ contDiff_id).sub contDiff_const

/-- `C³` regularity of `sphereConstraint n`. -/
theorem contDiff_sphereConstraint (n : ℕ) : ContDiff ℝ 3 (sphereConstraint n) :=
  (contDiff_infty_sphereConstraint n).of_le (by simp)

private lemma hasFDerivAt_sphereConstraint_comp (n : ℕ) (l : Fin 1)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    HasFDerivAt (fun y ↦ sphereConstraint n y l)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1))) ((2 : ℝ) • x)) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ sphereConstraint n y l) =
      fun y ↦ inner ℝ y y - 1 := by ext y; rw [sphereConstraint_apply, real_inner_self_eq_norm_sq]
  rw [heq]
  refine (((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).sub_const (1 : ℝ)).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply, id_eq]
  rw [real_inner_smul_left, real_inner_comm v x]
  ring

private lemma fderiv_sphereConstraint_comp (n : ℕ) (l : Fin 1)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (fun y ↦ sphereConstraint n y l) x =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1))) ((2 : ℝ) • x) :=
  (hasFDerivAt_sphereConstraint_comp n l x).fderiv

/-- The Euclidean gradient of `sphereConstraint n` at `x` is `2 • x`. -/
theorem gradient_sphereConstraint (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    gradient (fun y ↦ sphereConstraint n y 0) x = (2 : ℝ) • x :=
  (hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_sphereConstraint_comp n 0 x)).gradient

private lemma gradient_sphereConstraint_all (n : ℕ) (l : Fin 1)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    gradient (fun y ↦ sphereConstraint n y l) x = (2 : ℝ) • x := by
  rw [Subsingleton.elim l 0, gradient_sphereConstraint]

private lemma fderiv_fderiv_sphereConstraint_comp (n : ℕ) (l : Fin 1)
    (x u v : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ sphereConstraint n z l) y) x u v = 2 * inner ℝ u v := by
  let B : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    (2 : ℝ) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).toContinuousLinearMap
  have hB : (fun y ↦ fderiv ℝ (fun z ↦ sphereConstraint n z l) y) = B := by
    ext y w; rw [fderiv_sphereConstraint_comp]; simp [B]
  rw [hB, B.fderiv]; simp [B]

private lemma iteratedFDeriv_three_sphereConstraint_comp (n : ℕ) (l : Fin 1)
    (x u v w : EuclideanSpace ℝ (Fin (n + 1))) :
    iteratedFDeriv ℝ 3 (fun z ↦ sphereConstraint n z l) x ![u, v, w] = 0 := by
  let B : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    (2 : ℝ) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).toContinuousLinearMap
  have hB2 : (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun q ↦ sphereConstraint n q l) z) y) =
      fun _ ↦ B := by ext y p q; rw [fderiv_fderiv_sphereConstraint_comp]; simp [B]
  rw [iteratedFDeriv_three_eq_fderiv_fderiv_fderiv, hB2, (hasFDerivAt_const B x).fderiv]
  simp

/-- Uniform gradient lower bound `‖∇ h(x)‖ = 2 ≥ 2` on `S^n`. -/
theorem hasGradLowerBound_sphereConstraint (n : ℕ) : HasGradLowerBound (sphereConstraint n) 2 := by
  rw [hasGradLowerBound_iff]
  refine ⟨by norm_num, fun x hx l ↦ ?_⟩
  rw [gradient_sphereConstraint_all, norm_smul, Real.norm_of_nonneg (by positivity),
    mem_zeroLocus_sphereConstraint_iff.mp hx, mul_one]

/-- Normal coercivity with constant `L₁ = 2` on `S^n`. -/
theorem hasNormalCoercivity_sphereConstraint (n : ℕ) :
    HasNormalCoercivity (sphereConstraint n) 2 :=
  (hasGradLowerBound_sphereConstraint n).hasNormalCoercivity_of_one

/-- `sphereConstraint n` defines a regular zero locus for every `n : ℕ`. -/
theorem isRegularZeroLocus_sphereConstraint (n : ℕ) : IsRegularZeroLocus (sphereConstraint n) :=
  IsRegularZeroLocus.of_hasNormalCoercivity (contDiff_sphereConstraint n)
    (hasNormalCoercivity_sphereConstraint n)

/-- Uniform second- and third-order derivative bounds `(L₂, L₃) = (2, 1)` on `S^n`. -/
theorem hasHigherDerivBounds_sphereConstraint (n : ℕ) :
    HasHigherDerivBounds (sphereConstraint n) 2 1 := by
  rw [hasHigherDerivBounds_iff]
  refine ⟨by norm_num, by norm_num, fun x _ l w w' ↦ ?_, fun x _ l w ↦ ?_⟩
  · rw [fderiv_fderiv_sphereConstraint_comp, abs_mul, abs_of_nonneg (by positivity), mul_assoc]
    gcongr; exact abs_real_inner_le_norm w w'
  · rw [iteratedFDeriv_three_sphereConstraint_comp, abs_zero]; positivity

/-- A vector `v` lies in `tangentSpace (sphereConstraint n) x` if and only if `⟪x, v⟫ = 0`. -/
@[simp, grind =]
theorem mem_tangentSpace_sphereConstraint_iff {n : ℕ} {x v : EuclideanSpace ℝ (Fin (n + 1))} :
    v ∈ tangentSpace (sphereConstraint n) x ↔ inner ℝ x v = 0 := by
  rw [mem_tangentSpace_iff]
  refine ⟨fun hv ↦ ?_, fun hxv l ↦ ?_⟩
  · have h0 := hv 0; rw [gradient_sphereConstraint, real_inner_smul_left] at h0; linarith
  · rw [gradient_sphereConstraint_all, real_inner_smul_left, hxv, mul_zero]

/-- Every scalar multiple `c • x` lies in `normalSpace (sphereConstraint n) x`. -/
theorem smul_mem_normalSpace_sphereConstraint {n : ℕ} (c : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : c • x ∈ normalSpace (sphereConstraint n) x := by
  have h2 := gradient_mem_normalSpace (sphereConstraint n) 0 x
  rw [gradient_sphereConstraint] at h2
  have hx_mem : x ∈ normalSpace (sphereConstraint n) x := by
    simpa using (normalSpace (sphereConstraint n) x).smul_mem (1 / 2 : ℝ) h2
  exact (normalSpace (sphereConstraint n) x).smul_mem c hx_mem

/-- Orthogonal projection onto `N_x S^n` at `x ∈ S^n`: `w^⊥ = ⟪x, w⟫ • x`. -/
theorem normalProj_sphereConstraint {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ zeroLocus (sphereConstraint n)) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    normalProj (sphereConstraint n) x w = inner ℝ x w • x := by
  rw [normalProj_of_one, gradient_sphereConstraint, real_inner_smul_left, norm_smul,
    Real.norm_of_nonneg (by positivity), mem_zeroLocus_sphereConstraint_iff.mp hx, mul_one,
    smul_smul]
  congr 1; ring

/-- Orthogonal projection onto `T_x S^n` at `x ∈ S^n`: `P(x) w = w - ⟪x, w⟫ • x`. -/
theorem tangentProj_sphereConstraint {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ zeroLocus (sphereConstraint n)) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    tangentProj (sphereConstraint n) x w = w - inner ℝ x w • x := by
  rw [tangentProj_eq_sub_normalProj, normalProj_sphereConstraint hx]

/-- Second fundamental form of `S^n ⊂ ℝ^{n+1}` at `x ∈ S^n`: `Π_x(u, v) = - ⟪u, v⟫ • x`. -/
theorem secondFundamentalForm_sphereConstraint {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ zeroLocus (sphereConstraint n)) (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    secondFundamentalForm (sphereConstraint n) x u v = - inner ℝ u v • x := by
  rw [secondFundamentalForm_of_one, fderiv_fderiv_sphereConstraint_comp,
    gradient_sphereConstraint, norm_smul, Real.norm_of_nonneg (by positivity),
    mem_zeroLocus_sphereConstraint_iff.mp hx, mul_one, smul_smul]
  congr 1; ring

/-- Closed-form geodesic curve on `S^n`: for `x ∈ S^n` and `v ∈ T_x S^n`,
`γ_{x, v}(t) = cos(t ‖v‖) • x + (sin(t ‖v‖) / ‖v‖) • v`. -/
theorem geoCurve_sphereConstraint {n : ℕ} {x v : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ zeroLocus (sphereConstraint n)) (hv : v ∈ tangentSpace (sphereConstraint n) x)
    (t : ℝ) :
    geoCurve (sphereConstraint n) x v t =
      Real.cos (t * ‖v‖) • x + (Real.sin (t * ‖v‖) / ‖v‖) • v := by
  by_cases hv0 : v = 0
  · subst hv0; simp
  · have hv_ne : ‖v‖ ≠ 0 := (norm_pos_iff.mpr hv0).ne'
    have hxx : inner ℝ x x = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_zeroLocus_sphereConstraint_iff.mp hx, one_pow]
    have hxv : inner ℝ x v = 0 := mem_tangentSpace_sphereConstraint_iff.mp hv
    have hvx : inner ℝ v x = 0 := by rw [real_inner_comm, hxv]
    have hvv : inner ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun s ↦ Real.cos (s * ‖v‖) • x + (Real.sin (s * ‖v‖) / ‖v‖) • v
    let γ' : ℝ → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun s ↦ (- (‖v‖ * Real.sin (s * ‖v‖))) • x + Real.cos (s * ‖v‖) • v
    have hγ_mem : ∀ s, γ s ∈ zeroLocus (sphereConstraint n) := by
      intro s; rw [mem_zeroLocus_sphereConstraint_iff]
      have hdiv : Real.sin (s * ‖v‖) / ‖v‖ * (Real.sin (s * ‖v‖) / ‖v‖ * ‖v‖ ^ 2) =
          Real.sin (s * ‖v‖) ^ 2 := by field_simp [hv_ne]
      have hsq : ‖γ s‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [γ, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, hxx, hxv, hvx, hvv, hdiv]
        linarith [Real.cos_sq_add_sin_sq (s * ‖v‖)]
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · exact h1
      · linarith [norm_nonneg (γ s)]
    have hγ_deriv : ∀ s, HasDerivAt γ (γ' s) s := by
      intro s
      have hlin : HasDerivAt (fun τ ↦ τ * ‖v‖) ‖v‖ s :=
        ((hasDerivAt_id s).mul_const ‖v‖).congr_deriv (one_mul ‖v‖)
      have hcos : HasDerivAt (fun τ ↦ Real.cos (τ * ‖v‖)) (- (‖v‖ * Real.sin (s * ‖v‖))) s :=
        hlin.cos.congr_deriv (by ring)
      have hsin : HasDerivAt (fun τ ↦ Real.sin (τ * ‖v‖) / ‖v‖) (Real.cos (s * ‖v‖)) s :=
        (hlin.sin.div_const ‖v‖).congr_deriv (mul_div_cancel_right₀ _ hv_ne)
      exact (hcos.smul_const x).add (hsin.smul_const v)
    have hderiv_eq : deriv γ = γ' := funext fun s ↦ (hγ_deriv s).deriv
    have hγ'_deriv : ∀ s, HasDerivAt γ' (- (‖v‖ ^ 2) • γ s) s := by
      intro s
      have hlin : HasDerivAt (fun τ ↦ τ * ‖v‖) ‖v‖ s :=
        ((hasDerivAt_id s).mul_const ‖v‖).congr_deriv (one_mul ‖v‖)
      have h1 : HasDerivAt (fun τ ↦ - (‖v‖ * Real.sin (τ * ‖v‖)))
          (- (‖v‖ ^ 2 * Real.cos (s * ‖v‖))) s :=
        ((hlin.sin.const_mul ‖v‖).neg).congr_deriv (by ring)
      have h2 : HasDerivAt (fun τ ↦ Real.cos (τ * ‖v‖)) (- (‖v‖ * Real.sin (s * ‖v‖))) s :=
        hlin.cos.congr_deriv (by ring)
      refine ((h1.smul_const x).add (h2.smul_const v)).congr_deriv ?_
      ext i
      simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hv_ne]
      ring
    have hγ'_norm_sq : ∀ s, inner ℝ (γ' s) (γ' s) = ‖v‖ ^ 2 := by
      intro s
      simp only [γ', inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hxx, hxv, hvx, hvv]
      calc -(‖v‖ * Real.sin (s * ‖v‖)) * (-(‖v‖ * Real.sin (s * ‖v‖)) * 1) +
            -(‖v‖ * Real.sin (s * ‖v‖)) * (Real.cos (s * ‖v‖) * 0) +
          (Real.cos (s * ‖v‖) * (-(‖v‖ * Real.sin (s * ‖v‖)) * 0) +
            Real.cos (s * ‖v‖) * (Real.cos (s * ‖v‖) * ‖v‖ ^ 2))
          = ‖v‖ ^ 2 * (Real.sin (s * ‖v‖) ^ 2 + Real.cos (s * ‖v‖) ^ 2) := by ring
        _ = ‖v‖ ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
    have hγ_geo : IsGeodesicCurve (sphereConstraint n) γ :=
      (isGeodesicCurve_iff _ _).mpr ⟨hγ_mem, fun s ↦ (hγ_deriv s).differentiableAt,
        hderiv_eq ▸ fun s ↦ (hγ'_deriv s).differentiableAt, fun s ↦ by
          rw [hderiv_eq, (hγ'_deriv s).deriv,
            secondFundamentalForm_sphereConstraint (hγ_mem s), hγ'_norm_sq s]⟩
    have heq := hγ_geo.eq_geoCurve (isRegularZeroLocus_sphereConstraint n)
    have hγ0 : γ 0 = x := by simp [γ]
    have hdγ0 : deriv γ 0 = v := by rw [hderiv_eq]; simp [γ']
    rw [hγ0, hdγ0] at heq
    exact (congrFun heq t).symm

/-- Closed-form exponential map on `S^n`: for `x ∈ S^n` and `v ∈ T_x S^n`,
`exp_x(v) = cos(‖v‖) • x + (sin(‖v‖) / ‖v‖) • v`. -/
theorem geoExp_sphereConstraint {n : ℕ} {x v : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ zeroLocus (sphereConstraint n)) (hv : v ∈ tangentSpace (sphereConstraint n) x) :
    geoExp (sphereConstraint n) x v = Real.cos ‖v‖ • x + (Real.sin ‖v‖ / ‖v‖) • v := by
  rw [geoExp_def, geoCurve_sphereConstraint hx hv, one_mul]

/-- Unit-direction form of the exponential map on `S^n`:
`exp_x(v) = cos(‖v‖) • x + sin(‖v‖) • (‖v‖⁻¹ • v)`. -/
theorem geoExp_sphereConstraint_smul_inv {n : ℕ} {x v : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ zeroLocus (sphereConstraint n)) (hv : v ∈ tangentSpace (sphereConstraint n) x) :
    geoExp (sphereConstraint n) x v = Real.cos ‖v‖ • x + Real.sin ‖v‖ • (‖v‖⁻¹ • v) := by
  rw [geoExp_sphereConstraint hx hv, smul_smul, div_eq_mul_inv]
end UnitSphereGeometry

/-! ### 4. Spherical Brownian motion coefficients and Stratonovich-to-Itô drift -/
section SphericalBrownianSDE

/-- Zero Stratonovich drift `α_s = 0` for Brownian motion on `S^n`. -/
def sphereDrift (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
  fun _ ↦ 0

/-- Definitional unfolding of `sphereDrift`. -/
theorem sphereDrift_def (n : ℕ) : sphereDrift n = fun _ ↦ 0 := by rfl

@[simp, grind =]
theorem sphereDrift_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) : sphereDrift n x = 0 := by
  rfl

/-- Ambient diffusion vector fields `α_j(x) = e_j - x_j • x = (I - x xᵀ) e_j` (`j : Fin (n + 1)`)
for Brownian motion on `S^n ⊂ ℝ^{n+1}`. -/
def sphereDiff (n : ℕ) (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single j 1 - x.ofLp j • x

/-- Definitional unfolding of `sphereDiff`. -/
theorem sphereDiff_def (n : ℕ) (j : Fin (n + 1)) :
    sphereDiff n j = fun x ↦ EuclideanSpace.single j 1 - x.ofLp j • x := by rfl

@[simp, grind =]
theorem sphereDiff_apply (n : ℕ) (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereDiff n j x = EuclideanSpace.single j 1 - x.ofLp j • x := by rfl

/-- On `S^n`, `sphereDiff n j x` equals the orthogonal tangent projection `P(x) e_j`. -/
theorem sphereDiff_eq_tangentProj {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ zeroLocus (sphereConstraint n)) (j : Fin (n + 1)) :
    sphereDiff n j x = tangentProj (sphereConstraint n) x (EuclideanSpace.single j 1) := by
  rw [tangentProj_sphereConstraint hx, EuclideanSpace.inner_single_right]; simp

/-- Explicit Fréchet derivative `HasFDerivAt` of `sphereDiff n j` at any `x ∈ ℝ^{n+1}`. -/
theorem hasFDerivAt_sphereDiff (n : ℕ) (j : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    HasFDerivAt (sphereDiff n j)
      (- ((PiLp.proj 2 (fun _ : Fin (n + 1) ↦ ℝ) j).smulRight x +
          x.ofLp j • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))))) x := by
  rw [sphereDiff_def]
  let proj_j : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (n + 1) ↦ ℝ) j
  have hsmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ y.ofLp j • y)
      (x.ofLp j • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) +
        proj_j.smulRight x) x :=
    (proj_j.hasFDerivAt (x := x)).smul (hasFDerivAt_id x)
  refine ((hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ)) x).sub hsmul).congr_fderiv ?_
  ext w i; simp [proj_j]; ring

/-- Global differentiability of `sphereDiff n j`. -/
theorem differentiable_sphereDiff (n : ℕ) (j : Fin (n + 1)) :
    Differentiable ℝ (sphereDiff n j) :=
  fun x ↦ (hasFDerivAt_sphereDiff n j x).differentiableAt

/-- Directional derivative formula `D(sphereDiff n j)(x)(w) = - w_j • x - x_j • w`. -/
@[simp, grind =]
theorem fderiv_sphereDiff (n : ℕ) (j : Fin (n + 1))
    (x w : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (sphereDiff n j) x w = - w.ofLp j • x - x.ofLp j • w := by
  rw [(hasFDerivAt_sphereDiff n j x).fderiv]
  ext i; simp; ring

private lemma sum_coord_smul_single {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ j : Fin (n + 1), x.ofLp j • EuclideanSpace.single j (1 : ℝ) = x := by
  ext i; simp [EuclideanSpace.single, Pi.single_apply, mul_ite]

/-- Stratonovich-to-Itô drift conversion on `S^n`: for `x ∈ S^n`,
`stratToItoDrift (sphereDiff n) x = - (n / 2) • x`. -/
theorem stratToItoDrift_sphereDiff {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ zeroLocus (sphereConstraint n)) :
    stratToItoDrift (sphereDiff n) x = - ((n : ℝ) / 2) • x := by
  have hnorm_sq : ∑ j : Fin (n + 1), x.ofLp j ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, mem_zeroLocus_sphereConstraint_iff.mp hx, one_pow]
  have hterm : ∀ j : Fin (n + 1), fderiv ℝ (sphereDiff n j) x (sphereDiff n j x) =
      (-1 + 2 * x.ofLp j ^ 2) • x - x.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    intro j
    rw [fderiv_sphereDiff]
    have hcoord : (sphereDiff n j x).ofLp j = 1 - x.ofLp j ^ 2 := by
      simp [sphereDiff_apply, EuclideanSpace.single, sq]
    rw [hcoord, sphereDiff_apply]
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [stratToItoDrift_apply]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_coord_smul_single]
  have hscalar : ∑ j : Fin (n + 1), (-1 + 2 * x.ofLp j ^ 2) = 1 - (n : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum, hnorm_sq]
    ring
  rw [hscalar]
  ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring

/-- On `S^n`, the tangential component of the Stratonovich-to-Itô drift vanishes:
`stratToItoTanDrift (sphereConstraint n) (sphereDiff n) x = 0`. -/
theorem stratToItoTanDrift_sphereDiff {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ zeroLocus (sphereConstraint n)) :
    stratToItoTanDrift (sphereConstraint n) (sphereDiff n) x = 0 := by
  rw [stratToItoTanDrift_def]; dsimp only
  rw [stratToItoDrift_sphereDiff hx]
  exact tangentProj_eq_zero_of_mem_normalSpace
    (smul_mem_normalSpace_sphereConstraint (- ((n : ℝ) / 2)) x)

/-- On `S^n`, the normal component of the Stratonovich-to-Itô drift equals `- (n / 2) • x`. -/
theorem stratToItoNormDrift_sphereDiff {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ zeroLocus (sphereConstraint n)) :
    stratToItoNormDrift (sphereConstraint n) (sphereDiff n) x = - ((n : ℝ) / 2) • x := by
  rw [stratToItoNormDrift_def]; dsimp only
  rw [stratToItoDrift_sphereDiff hx]
  exact normalProj_of_mem (smul_mem_normalSpace_sphereConstraint (- ((n : ℝ) / 2)) x)

/-- Quadratic-variation pairing identity on `S^n`:
`∑_j ⟪u, P(x) e_j⟫ ⟪v, P(x) e_j⟫ = ⟪u, P(x) v⟫`. -/
theorem sum_inner_sphereDiff_mul {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ zeroLocus (sphereConstraint n)) (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ j : Fin (n + 1), inner ℝ u (sphereDiff n j x) * inner ℝ v (sphereDiff n j x) =
      inner ℝ u (tangentProj (sphereConstraint n) x v) := by
  have hnorm_sq : ∑ j : Fin (n + 1), x.ofLp j ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, mem_zeroLocus_sphereConstraint_iff.mp hx, one_pow]
  have hpair : ∀ w : EuclideanSpace ℝ (Fin (n + 1)), ∀ j : Fin (n + 1),
      inner ℝ w (sphereDiff n j x) = w.ofLp j - x.ofLp j * inner ℝ w x := fun w j ↦ by
    rw [sphereDiff_apply, inner_sub_right, EuclideanSpace.inner_single_right,
      real_inner_smul_right]; simp
  simp_rw [hpair]
  have hterm : ∀ j : Fin (n + 1),
      (u.ofLp j - x.ofLp j * inner ℝ u x) * (v.ofLp j - x.ofLp j * inner ℝ v x) =
        u.ofLp j * v.ofLp j - (u.ofLp j * x.ofLp j) * inner ℝ v x -
          (v.ofLp j * x.ofLp j) * inner ℝ u x + x.ofLp j ^ 2 * (inner ℝ u x * inner ℝ v x) :=
    fun _ ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hinner_eq : ∀ a b : EuclideanSpace ℝ (Fin (n + 1)),
      ∑ j : Fin (n + 1), a.ofLp j * b.ofLp j = inner ℝ a b := fun a b ↦ by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  rw [hinner_eq u v, hinner_eq u x, hinner_eq v x, hnorm_sq, one_mul,
    tangentProj_sphereConstraint hx, inner_sub_right, real_inner_smul_right,
    real_inner_comm x v]
  ring

/-- Tangency of the spherical Brownian motion coefficients `(sphereDrift n, sphereDiff n)` on
`S^n`. -/
theorem isTangentCoeff_sphere (n : ℕ) :
    IsTangentCoeff (sphereConstraint n) (sphereDrift n) (sphereDiff n) := by
  rw [isTangentCoeff_iff]
  intro x hx
  refine ⟨by simp [(tangentSpace (sphereConstraint n) x).zero_mem], fun j ↦ ?_⟩
  rw [sphereDiff_eq_tangentProj hx]
  exact tangentProj_mem _ _ _

/-- Uniform Lipschitz continuity of `sphereDrift n`, `stratToItoDrift (sphereDiff n)`, and
`sphereDiff n` on `S^n` with constant `max 2 (n / 2 + 1)` for every `n : ℕ`. -/
theorem hasCoeffLipschitz_sphere (n : ℕ) :
    HasCoeffLipschitz (sphereConstraint n) (sphereDrift n) (stratToItoDrift (sphereDiff n))
      (sphereDiff n) (max 2 ((n : ℝ) / 2 + 1)) := by
  let L : ℝ := max 2 ((n : ℝ) / 2 + 1)
  have hL_ge2 : (2 : ℝ) ≤ L := le_max_left _ _
  have hL_pos : 0 < L := lt_of_lt_of_le two_pos hL_ge2
  have hL_ge_half : (n : ℝ) / 2 ≤ L :=
    (show (n : ℝ) / 2 ≤ (n : ℝ) / 2 + 1 by linarith).trans (le_max_right _ _)
  rw [hasCoeffLipschitz_iff]
  refine ⟨hL_pos, fun x hx x' hx' ↦ ⟨?_, ?_, ?_⟩⟩
  · simp only [sphereDrift_apply, sub_self, norm_zero]; positivity
  · rw [stratToItoDrift_sphereDiff hx, stratToItoDrift_sphereDiff hx', ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hL_ge_half (norm_nonneg _)
  · intro j
    have hx1 : ‖x‖ = 1 := mem_zeroLocus_sphereConstraint_iff.mp hx
    have hx'1 : ‖x'‖ = 1 := mem_zeroLocus_sphereConstraint_iff.mp hx'
    have hdiff : sphereDiff n j x - sphereDiff n j x' =
        (x'.ofLp j - x.ofLp j) • x' + x.ofLp j • (x' - x) := by
      ext i; simp only [sphereDiff_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]; ring
    have hcoord_diff : |x'.ofLp j - x.ofLp j| ≤ ‖x - x'‖ := by
      have h1 : ‖(x - x').ofLp j‖ ≤ ‖x - x'‖ := PiLp.norm_apply_le (x - x') j
      rw [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm] at h1
      exact h1
    have hcoord_x : |x.ofLp j| ≤ 1 := by
      have h1 : ‖x.ofLp j‖ ≤ ‖x‖ := PiLp.norm_apply_le x j
      simpa [Real.norm_eq_abs, hx1] using h1
    rw [hdiff]
    calc ‖(x'.ofLp j - x.ofLp j) • x' + x.ofLp j • (x' - x)‖
        ≤ ‖(x'.ofLp j - x.ofLp j) • x'‖ + ‖x.ofLp j • (x' - x)‖ := norm_add_le _ _
      _ = |x'.ofLp j - x.ofLp j| + |x.ofLp j| * ‖x - x'‖ := by
          simp [norm_smul, Real.norm_eq_abs, hx'1, norm_sub_rev, abs_sub_comm]
      _ ≤ ‖x - x'‖ + 1 * ‖x - x'‖ := by gcongr
      _ = 2 * ‖x - x'‖ := by ring
      _ ≤ L * ‖x - x'‖ := mul_le_mul_of_nonneg_right hL_ge2 (norm_nonneg _)

/-- Uniform boundedness of `sphereDrift n`, `stratToItoDrift (sphereDiff n)`, and `sphereDiff n`
on `S^n` with constant `n / 2 + 1` for every `n : ℕ`. -/
theorem hasCoeffBound_sphere (n : ℕ) :
    HasCoeffBound (sphereConstraint n) (sphereDrift n) (stratToItoDrift (sphereDiff n))
      (sphereDiff n) ((n : ℝ) / 2 + 1) := by
  rw [hasCoeffBound_iff]
  refine ⟨by positivity, fun x hx ↦ ⟨?_, ?_, ?_⟩⟩
  · simp only [sphereDrift_apply, norm_zero]; positivity
  · rw [stratToItoDrift_sphereDiff hx, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity), mem_zeroLocus_sphereConstraint_iff.mp hx, mul_one]
    linarith
  · intro j
    rw [sphereDiff_eq_tangentProj hx]
    calc ‖tangentProj (sphereConstraint n) x (EuclideanSpace.single j 1)‖
        ≤ ‖EuclideanSpace.single j (1 : ℝ)‖ := norm_tangentProj_le _ _ _
      _ = 1 := by simp [EuclideanSpace.single]
      _ ≤ (n : ℝ) / 2 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
end SphericalBrownianSDE

end Papers.arxiv_2504_12631
