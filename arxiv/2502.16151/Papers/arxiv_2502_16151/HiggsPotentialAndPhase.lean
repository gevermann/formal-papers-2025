module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvester G. A. Borsboom, Hessel B.
   Posthuma, "Global Gauge Symmetries and Spatial Asymptotic Boundary Conditions in Yang-Mills
   Theory", arXiv:2502.16151, https://arxiv.org/abs/2502.16151v4, DOI:
   https://doi.org/10.21468/SciPostPhys.20.6.185. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16151.HiggsCovariantDeriv
public import Papers.arxiv_2502_16151.BoundaryDecay
public import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.GroupTheory.QuotientGroup.KerEquiv

/-!
# Higgs Potential, Yang-Mills-Higgs Lagrangian, and General Phase Quotients

Formalization of the Higgs potential, Yang-Mills-Higgs Lagrangian, unbroken phase, and general
broken-phase stabilizer quotient in Section 5 (`SciPostversion2__1_.tex:552-570`) of Borsboom and
Posthuma (`arXiv:2502.16151v4`):

* Quartic Higgs potential `higgsPotential μ lam v = -μ * ‖v‖^2 + lam * ‖v‖^4`, its roots, and
  global minimizers in the unbroken (`μ ≤ 0`) and broken (`0 < μ`) regimes.
* Spatial `L²` norms `higgsFieldNormSq`, `higgsCovDerivNormSq`, potential integral
  `higgsPotentialIntegral`, and gauge-invariant Yang-Mills-Higgs Lagrangian `ymhLagrangian`.
* Unbroken phase (`unbrokenHiggsPreservingSubgroup`): preserving `φ|_{∂D³} = 0`,
  `ψ_φ|_{∂D³} = 0`, and `D_A φ|_{∂D³} = 0`, proving `𝒢^I_unbroken = 𝒢^I`.
* Broken phase (`brokenHiggsPreservingSubgroup`): orbit tangent obstruction
  `brokenHiggs_orbit_tangent_obstruction` and sharp quotient isomorphism
  `(brokenHiggsPreservingSubgroup IG G φ₀ ⧸ boundaryTrivialInBroken IG G φ₀) ≃* Stab_G(φ₀)`.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric MulOpposite Set TauCeti
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold Matrix.Norms.Operator
  RealInnerProductSpace

namespace Papers.arxiv_2502_16151

/-! ### Higgs Potential and Yang-Mills-Higgs Lagrangian (`SciPostversion2__1_.tex:552-562`) -/

section HiggsPotentialAndYMH

section Potential

variable {V : Type*} [NormedAddCommGroup V]

/-- Quartic Higgs potential `V(φ) = -μ ‖φ‖² + λ ‖φ‖⁴` (`SciPostversion2__1_.tex:560`). -/
def higgsPotential (μ lam : ℝ) (v : V) : ℝ :=
  -μ * ‖v‖ ^ 2 + lam * ‖v‖ ^ 4

theorem higgsPotential_def (μ lam : ℝ) (v : V) :
    higgsPotential μ lam v = -μ * ‖v‖ ^ 2 + lam * ‖v‖ ^ 4 := (rfl)

@[simp]
theorem higgsPotential_zero (μ lam : ℝ) : higgsPotential μ lam (0 : V) = 0 := by
  simp [higgsPotential_def]

theorem higgsPotential_smul {G : Type*} [Group G] [DistribMulAction G V]
    [IsIsometricSMul G V] (μ lam : ℝ) (g : G) (v : V) :
    higgsPotential μ lam (g • v) = higgsPotential μ lam v := by
  have hg : ‖g • v‖ = ‖v‖ := by
    have h := (isometry_smul V g).dist_eq v 0
    rwa [dist_zero_right, smul_zero, dist_zero_right] at h
  simp [higgsPotential_def, hg]

/-- Roots of `higgsPotential μ lam` (`SciPostversion2__1_.tex:562`):
`V(v) = 0` iff `v = 0` or `‖v‖² = μ / lam`. -/
theorem higgsPotential_eq_zero_iff {μ lam : ℝ} (hlam : lam ≠ 0) (v : V) :
    higgsPotential μ lam v = 0 ↔ v = 0 ∨ ‖v‖ ^ 2 = μ / lam := by
  rw [higgsPotential_def, show (-μ * ‖v‖ ^ 2 + lam * ‖v‖ ^ 4 : ℝ) =
      ‖v‖ ^ 2 * (lam * ‖v‖ ^ 2 - μ) by ring, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero, eq_div_iff hlam, mul_comm]

theorem higgsPotential_eq_sq_sub {μ lam : ℝ} (hlam : lam ≠ 0) (v : V) :
    higgsPotential μ lam v = lam * (‖v‖ ^ 2 - μ / (2 * lam)) ^ 2 - μ ^ 2 / (4 * lam) := by
  rw [higgsPotential_def]; field_simp; ring

theorem higgsPotential_ge_neg_sq_div {μ lam : ℝ} (hlam : 0 < lam) (v : V) :
    -(μ ^ 2 / (4 * lam)) ≤ higgsPotential μ lam v := by
  rw [higgsPotential_eq_sq_sub hlam.ne']
  have hsq : 0 ≤ lam * (‖v‖ ^ 2 - μ / (2 * lam)) ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
  linarith

/-- In the unbroken regime `μ ≤ 0, 0 < lam`, `v = 0` is the unique global minimizer of
`higgsPotential μ lam` (`SciPostversion2__1_.tex:564`). -/
theorem higgsPotential_isMinOn_zero_of_nonpos {μ lam : ℝ} (hμ : μ ≤ 0) (hlam : 0 < lam) :
    (∀ v : V, higgsPotential μ lam (0 : V) ≤ higgsPotential μ lam v) ∧
      (∀ v : V, higgsPotential μ lam v = higgsPotential μ lam (0 : V) ↔ v = 0) := by
  have hge (v : V) : 0 ≤ higgsPotential μ lam v := by
    rw [higgsPotential_def]
    exact add_nonneg (mul_nonneg (neg_nonneg.mpr hμ) (sq_nonneg _))
      (mul_nonneg hlam.le (pow_nonneg (norm_nonneg _) 4))
  refine ⟨fun v ↦ (higgsPotential_zero (V := V) μ lam).symm ▸ hge v, fun v ↦ ?_⟩
  rw [higgsPotential_zero, higgsPotential_def]
  constructor
  · intro hv
    have h1 : 0 ≤ -μ * ‖v‖ ^ 2 := mul_nonneg (neg_nonneg.mpr hμ) (sq_nonneg _)
    have h2 : 0 ≤ lam * ‖v‖ ^ 4 := mul_nonneg hlam.le (pow_nonneg (norm_nonneg _) 4)
    have h2_0 : lam * ‖v‖ ^ 4 = 0 := by linarith
    have hn4 : ‖v‖ ^ 4 = 0 := (mul_eq_zero.mp h2_0).resolve_left hlam.ne'
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hn4)
  · rintro rfl; simp

/-- In the broken regime `0 < μ, 0 < lam`, the global minimizers of `higgsPotential μ lam` on a
nontrivial normed vector space `V` are precisely the sphere `‖v‖² = μ / (2 * lam)`
(`SciPostversion2__1_.tex:560-566`). -/
theorem higgsPotential_isMinOn_sphere [NormedSpace ℝ V] [Nontrivial V]
    {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (v : V) :
    (∀ w : V, higgsPotential μ lam v ≤ higgsPotential μ lam w) ↔ ‖v‖ ^ 2 = μ / (2 * lam) := by
  constructor
  · intro hmin
    have hsqpos : 0 < μ / (2 * lam) := by positivity
    obtain ⟨u, hu⟩ := exists_ne (0 : V)
    let c : ℝ := Real.sqrt (μ / (2 * lam)) / ‖u‖
    let w : V := c • u
    have hw : ‖w‖ ^ 2 = μ / (2 * lam) := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu), Real.sq_sqrt hsqpos.le]
    have hmin_w := hmin w
    rw [higgsPotential_eq_sq_sub hlam.ne', higgsPotential_eq_sq_sub hlam.ne', hw, sub_self,
      zero_pow two_ne_zero, mul_zero] at hmin_w
    have hle : lam * (‖v‖ ^ 2 - μ / (2 * lam)) ^ 2 ≤ 0 := by linarith
    have hge : 0 ≤ lam * (‖v‖ ^ 2 - μ / (2 * lam)) ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
    have h0 : (‖v‖ ^ 2 - μ / (2 * lam)) ^ 2 = 0 :=
      (mul_eq_zero.mp (le_antisymm hle hge)).resolve_left hlam.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · intro hv w
    rw [higgsPotential_eq_sq_sub hlam.ne' v, hv, sub_self,
      zero_pow two_ne_zero, mul_zero, zero_sub]
    exact higgsPotential_ge_neg_sq_div hlam w

/-- Squared `L²` norm `∫_Σ ‖ψ(x)‖² dx` of a trivialized Higgs field `ψ : Space3 → V`. -/
def higgsFieldNormSq (ψ : Space3 → V) : ℝ :=
  ∫ x : Space3, ‖ψ x‖ ^ 2

theorem higgsFieldNormSq_def (ψ : Space3 → V) :
    higgsFieldNormSq ψ = ∫ x : Space3, ‖ψ x‖ ^ 2 := (rfl)

theorem higgsFieldNormSq_nonneg (ψ : Space3 → V) : 0 ≤ higgsFieldNormSq ψ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Spatial integral `∫_Σ V(φ(x)) dx` of the Higgs potential
(`SciPostversion2__1_.tex:554`). -/
def higgsPotentialIntegral (μ lam : ℝ) (φ : Space3 → V) : ℝ :=
  ∫ x : Space3, higgsPotential μ lam (φ x)

theorem higgsPotentialIntegral_def (μ lam : ℝ) (φ : Space3 → V) :
    higgsPotentialIntegral μ lam φ = ∫ x : Space3, higgsPotential μ lam (φ x) := (rfl)

end Potential

section YMH

variable {EG HG V : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Squared `L²` norm `∫_Σ ∑_i ‖(D_A φ)(x)(e_i)‖² dx` of the covariant derivative `1`-form. -/
def higgsCovDerivNormSq (Dφ : Space3 → Space3 [⋀^Fin 1]→L[ℝ] V) : ℝ :=
  ∫ x : Space3, ∑ i : Fin 3, ‖Dφ x ![EuclideanSpace.basisFun (Fin 3) ℝ i]‖ ^ 2

theorem higgsCovDerivNormSq_def (Dφ : Space3 → Space3 [⋀^Fin 1]→L[ℝ] V) :
    higgsCovDerivNormSq Dφ =
      ∫ x : Space3, ∑ i : Fin 3, ‖Dφ x ![EuclideanSpace.basisFun (Fin 3) ℝ i]‖ ^ 2 := (rfl)

theorem higgsCovDerivNormSq_nonneg (Dφ : Space3 → Space3 [⋀^Fin 1]→L[ℝ] V) :
    0 ≤ higgsCovDerivNormSq Dφ :=
  integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Temporal-gauge Yang-Mills-Higgs Lagrangian (`SciPostversion2__1_.tex:554`):
`ℒ_YMH(A, α, φ, ψ) = (1/2)‖α‖² - (1/2)‖F‖² + (1/2)‖ψ‖² - (1/2)‖D_A φ‖² - ∫_Σ V(φ)`. -/
def ymhLagrangian (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (μ lam : ℝ)
    (α : Space3 → Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber IG G)
    (F : Space3 → Space3 [⋀^Fin 2]→L[ℝ] AdjointLieFiber IG G)
    (φ ψ : Space3 → V)
    (Dφ : Space3 → Space3 [⋀^Fin 1]→L[ℝ] V) : ℝ :=
  ymLagrangian κ α F + (1 / 2 : ℝ) * higgsFieldNormSq ψ -
    (1 / 2 : ℝ) * higgsCovDerivNormSq Dφ - higgsPotentialIntegral μ lam φ

theorem ymhLagrangian_def (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (μ lam : ℝ) (α : Space3 → Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber IG G)
    (F : Space3 → Space3 [⋀^Fin 2]→L[ℝ] AdjointLieFiber IG G)
    (φ ψ : Space3 → V) (Dφ : Space3 → Space3 [⋀^Fin 1]→L[ℝ] V) :
    ymhLagrangian κ μ lam α F φ ψ Dφ =
      ymLagrangian κ α F + (1 / 2 : ℝ) * higgsFieldNormSq ψ -
        (1 / 2 : ℝ) * higgsCovDerivNormSq Dφ - higgsPotentialIntegral μ lam φ := (rfl)

/-- **Gauge invariance of the Yang-Mills-Higgs Lagrangian** (`SciPostversion2__1_.tex:554, 564`):
under any pointwise gauge transformation `g : Space3 → G` acting isometrically on `V` and
preserving an
`Ad`-invariant inner product `κ` on `𝔤`, `ℒ_YMH` is unchanged. -/
theorem ymhLagrangian_gaugeInvariant [FiniteDimensional ℝ V]
    [DistribMulAction G V] [SMulCommClass G ℝ V] [IsIsometricSMul G V]
    {κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ}
    (hκ : IsAdInvariantInnerProduct κ) (μ lam : ℝ) (g : Space3 → G)
    (α : Space3 → Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber IG G)
    (F : Space3 → Space3 [⋀^Fin 2]→L[ℝ] AdjointLieFiber IG G)
    (φ ψ : Space3 → V) (Dφ : Space3 → Space3 [⋀^Fin 1]→L[ℝ] V) :
    let α' : Space3 → Space3 [⋀^Fin 1]→L[ℝ] AdjointLieFiber IG G :=
      fun x ↦ (AdjointLieFiber.adjointCLM IG (g x)).compContinuousAlternatingMap (α x)
    let F' : Space3 → Space3 [⋀^Fin 2]→L[ℝ] AdjointLieFiber IG G :=
      fun x ↦ (AdjointLieFiber.adjointCLM IG (g x)).compContinuousAlternatingMap (F x)
    let φ' : Space3 → V := fun x ↦ g x • φ x
    let ψ' : Space3 → V := fun x ↦ g x • ψ x
    let Dφ' : Space3 → Space3 [⋀^Fin 1]→L[ℝ] V := fun x ↦
      (LinearMap.toContinuousLinearMap
        ((DistribSMul.toLinearMap ℝ V (g x) : V →ₗ[ℝ] V))).compContinuousAlternatingMap (Dφ x)
    ymhLagrangian κ μ lam α' F' φ' ψ' Dφ' = ymhLagrangian κ μ lam α F φ ψ Dφ := by
  intro α' F' φ' ψ' Dφ'
  have h1 : ymFormNormSq κ 1 α' = ymFormNormSq κ 1 α := by
    rw [ymFormNormSq_def, ymFormNormSq_def]
    refine integral_congr_ae (.of_forall fun x ↦ ymPointwiseInner_gsmul hκ 1 (g x) (α x) (α x))
  have h2 : ymFormNormSq κ 2 F' = ymFormNormSq κ 2 F := by
    rw [ymFormNormSq_def, ymFormNormSq_def]
    refine integral_congr_ae (.of_forall fun x ↦ ymPointwiseInner_gsmul hκ 2 (g x) (F x) (F x))
  have h3 : higgsFieldNormSq ψ' = higgsFieldNormSq ψ := by
    rw [higgsFieldNormSq_def, higgsFieldNormSq_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [ψ']; rw [norm_smul_eq_of_isIsometricSMul (G := G)]
  have h4 : higgsCovDerivNormSq Dφ' = higgsCovDerivNormSq Dφ := by
    rw [higgsCovDerivNormSq_def, higgsCovDerivNormSq_def]
    refine integral_congr_ae (.of_forall fun x ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
    dsimp only [Dφ']
    simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply]
    change ‖g x • Dφ x ![EuclideanSpace.basisFun (Fin 3) ℝ i]‖ ^ 2 = _
    rw [norm_smul_eq_of_isIsometricSMul (G := G)]
  have h5 : higgsPotentialIntegral μ lam φ' = higgsPotentialIntegral μ lam φ := by
    rw [higgsPotentialIntegral_def, higgsPotentialIntegral_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [φ']; rw [higgsPotential_smul]
  rw [ymhLagrangian_def, ymhLagrangian_def, ymLagrangian_def, ymLagrangian_def,
    h1, h2, h3, h4, h5]

end YMH

end HiggsPotentialAndYMH

/-! ### Unbroken Higgs Phase (`SciPostversion2__1_.tex:564`) -/

section UnbrokenPhase

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContMDiffSMul IG 𝓘(ℝ, V) ∞ G V]

/-- Subgroup of `boundaryConstantGaugeSubgroup IG G` preserving the unbroken-phase asymptotic
boundary condition `φ|_{∂D³} = 0` (`SciPostversion2__1_.tex:564`). -/
def unbrokenHiggsPreservingSubgroup : Subgroup (CompactGaugeGroup IG G) where
  carrier := {g | g ∈ boundaryConstantGaugeSubgroup IG G ∧
    ∀ φ : CompactHiggsField V, (∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → φ x = 0) →
      ∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → higgsFieldSmul g φ x = 0}
  mul_mem' := by
    rintro g h ⟨hg, hgφ⟩ ⟨hh, hhφ⟩
    refine ⟨(boundaryConstantGaugeSubgroup IG G).mul_mem hg hh, fun φ hφ x hx ↦ ?_⟩
    rw [higgsFieldSmul_mul]
    exact hgφ (higgsFieldSmul h φ) (hhφ φ hφ) x hx
  one_mem' := ⟨(boundaryConstantGaugeSubgroup IG G).one_mem, fun φ hφ x hx ↦ by
    rw [higgsFieldSmul_one]; exact hφ x hx⟩
  inv_mem' := by
    rintro g ⟨hg, _⟩
    refine ⟨(boundaryConstantGaugeSubgroup IG G).inv_mem hg, fun φ hφ x hx ↦ ?_⟩
    rw [higgsFieldSmul_apply, hφ x hx, smul_zero]

omit [SMulCommClass G ℝ V] in
@[simp]
theorem mem_unbrokenHiggsPreservingSubgroup_iff (g : CompactGaugeGroup IG G) :
    g ∈ unbrokenHiggsPreservingSubgroup IG G V ↔ g ∈ boundaryConstantGaugeSubgroup IG G ∧
      ∀ φ : CompactHiggsField V, (∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → φ x = 0) →
        ∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → higgsFieldSmul g φ x = 0 :=
  Iff.rfl

/-- All three unbroken-phase asymptotic boundary conditions (`φ|_{∂D³} = 0`, `ψ_φ|_{∂D³} = 0`,
`D_A φ|_{∂D³} = 0`) are automatically preserved by every `g ∈ CompactGaugeGroup IG G`
(`SciPostversion2__1_.tex:564`). -/
theorem unbrokenHiggs_boundaryConditions_preserved [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [FiniteDimensional ℝ V]
    (g : CompactGaugeGroup IG G) (A : SmoothForm (𝓡∂ 3) CompactSpace3 (AdjointLieFiber IG G) 1)
    (φ ψ : CompactHiggsField V)
    (hφ : ∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → φ x = 0)
    (hψ : ∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → ψ x = 0)
    (hD : ∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → (higgsCovDeriv A φ).1 x = 0) :
    (∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → higgsFieldSmul g φ x = 0) ∧
    (∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → higgsFieldSmul g ψ x = 0) ∧
    (∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 →
      (higgsCovDeriv (gaugeActLocalConnection g A) (higgsFieldSmul g φ)).1 x = 0) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [higgsFieldSmul_apply, hφ x hx, smul_zero]
  · rw [higgsFieldSmul_apply, hψ x hx, smul_zero]
  · apply ContinuousAlternatingMap.ext; intro v
    rw [show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl,
      higgsCovDeriv_gaugeCovariant, hD x hx]
    exact smul_zero (g x)

omit [SMulCommClass G ℝ V] in
/-- **Unbroken phase boundary-preserving gauge group (`SciPostversion2__1_.tex:564`)**:
requiring preservation of `φ|_{∂D³} = 0` imposes no extra restriction on `𝒢^I`, so
`𝒢^I_unbroken = 𝒢^I`. -/
theorem unbrokenHiggsPreservingSubgroup_eq_boundaryConstantGaugeSubgroup :
    unbrokenHiggsPreservingSubgroup IG G V = boundaryConstantGaugeSubgroup IG G := by
  ext g; rw [mem_unbrokenHiggsPreservingSubgroup_iff]
  refine ⟨fun h ↦ h.1, fun hg ↦ ⟨hg, fun φ hφ x hx ↦ ?_⟩⟩
  rw [higgsFieldSmul_apply, hφ x hx, smul_zero]

end UnbrokenPhase

/-! ### Broken Phase Orbit Tangent Obstruction and Stabilizer Quotient
(`SciPostversion2__1_.tex:566-570`) -/

section BrokenPhaseGeneral

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  {V : Type*}

/-- **Broken-phase orbit tangent obstruction (`SciPostversion2__1_.tex:566`)**: if the `G`-orbit
through `φ₀` has a nontrivial infinitesimal tangent vector `d/dt|_{t=0} (exp(t ξ) • φ₀) ≠ 0`,
then constant
gauge transformations along `t ↦ exp(t ξ)` generate nonzero velocity at infinity `‖x‖ = 1`,
violating the finite-energy requirement `ψ_φ|_{∂D³} = 0`. -/
theorem brokenHiggs_orbit_tangent_obstruction [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MulAction G V] [ContMDiffSMul IG 𝓘(ℝ, V) ∞ G V]
    [CompleteSpace EG] [IG.Boundaryless] {φ₀ : V}
    (ξ : GroupLieAlgebra IG G)
    (hξ : let _ : T2Space G := IG.t2Space_of_lieGroup ∞
      deriv (fun t : ℝ ↦ mulInvariantExp (I := IG) (G := G) (t • ξ) • φ₀) 0 ≠ 0) :
    let _ : T2Space G := IG.t2Space_of_lieGroup ∞
    let γ : ℝ → CompactGaugeGroup IG G := fun t ↦
      ContMDiffMap.const (M := CompactSpace3) (mulInvariantExp (I := IG) (G := G) (t • ξ))
    (∀ t : ℝ, γ t ∈ boundaryConstantGaugeSubgroup IG G) ∧
      ∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 →
        deriv (fun t : ℝ ↦ higgsFieldSmul (γ t) (ContMDiffMap.const φ₀) x) 0 ≠ 0 := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  refine ⟨fun t ↦ (mem_boundaryConstantGaugeSubgroup_iff IG G _).mpr fun _ _ ↦ rfl, fun _ _ ↦ ?_⟩
  simp_rw [higgsFieldSmul_apply]
  change deriv (fun t : ℝ ↦ mulInvariantExp (I := IG) (G := G) (t • ξ) • φ₀) 0 ≠ 0
  exact hξ

variable [MulAction G V]

/-- Subgroup `𝒢^I_{φ₀}` of `boundaryConstantGaugeSubgroup IG G` preserving a fixed asymptotic
vacuum value `φ₀ : V` at `∂D³` (`SciPostversion2__1_.tex:568`). -/
def brokenHiggsPreservingSubgroup (φ₀ : V) : Subgroup (CompactGaugeGroup IG G) where
  carrier := {g | g ∈ boundaryConstantGaugeSubgroup IG G ∧
    ∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → g x • φ₀ = φ₀}
  mul_mem' := fun hg hh ↦ ⟨(boundaryConstantGaugeSubgroup IG G).mul_mem hg.1 hh.1,
    fun x hx ↦ by
      simp only [ContMDiffMap.coe_mul, Pi.mul_apply, mul_smul]
      rw [hh.2 x hx, hg.2 x hx]⟩
  one_mem' := ⟨(boundaryConstantGaugeSubgroup IG G).one_mem, fun _ _ ↦ one_smul G φ₀⟩
  inv_mem' := fun hg ↦ ⟨(boundaryConstantGaugeSubgroup IG G).inv_mem hg.1, fun x hx ↦ by
    simp only [ContMDiffMap.coe_inv, Pi.inv_apply]
    exact inv_smul_eq_iff.mpr (hg.2 x hx).symm⟩

@[simp]
theorem mem_brokenHiggsPreservingSubgroup_iff (φ₀ : V) (g : CompactGaugeGroup IG G) :
    g ∈ brokenHiggsPreservingSubgroup IG G φ₀ ↔
      g ∈ boundaryConstantGaugeSubgroup IG G ∧
        ∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → g x • φ₀ = φ₀ :=
  Iff.rfl

theorem brokenHiggsPreservingSubgroup_le_boundaryConstantGaugeSubgroup (φ₀ : V) :
    brokenHiggsPreservingSubgroup IG G φ₀ ≤ boundaryConstantGaugeSubgroup IG G :=
  fun _ h ↦ h.1

theorem mem_brokenHiggsPreservingSubgroup_iff_stabilizer (φ₀ : V)
    (g : boundaryConstantGaugeSubgroup IG G) :
    (g : CompactGaugeGroup IG G) ∈ brokenHiggsPreservingSubgroup IG G φ₀ ↔
      boundaryGaugeValue IG G g ∈ MulAction.stabilizer G φ₀ := by
  rw [mem_brokenHiggsPreservingSubgroup_iff, MulAction.mem_stabilizer_iff,
    boundaryGaugeValue_def]
  refine ⟨fun ⟨_, h⟩ ↦ h northPole3 northPole3_norm, fun h ↦ ⟨g.2, fun x hx ↦ ?_⟩⟩
  rw [boundaryGaugeValue_apply IG G g hx, boundaryGaugeValue_def]
  exact h

theorem boundaryTrivialGaugeSubgroup_le_brokenHiggsPreservingSubgroup (φ₀ : V) :
    boundaryTrivialGaugeSubgroup IG G ≤ brokenHiggsPreservingSubgroup IG G φ₀ := by
  intro g hg
  refine ⟨boundaryTrivialGaugeSubgroup_le_boundaryConstantGaugeSubgroup IG G hg, fun x hx ↦ ?_⟩
  rw [mem_boundaryTrivialGaugeSubgroup_iff] at hg
  rw [hg x hx, one_smul]

/-- Ambient `CompactGaugeGroup` subgroup of boundary-trivial transformations `𝒢^∞`, viewed inside
`brokenHiggsPreservingSubgroup IG G φ₀`. -/
def boundaryTrivialInBroken (φ₀ : V) : Subgroup (brokenHiggsPreservingSubgroup IG G φ₀) :=
  (boundaryTrivialGaugeSubgroup IG G).comap (brokenHiggsPreservingSubgroup IG G φ₀).subtype

@[simp]
theorem mem_boundaryTrivialInBroken_iff (φ₀ : V)
    (g : brokenHiggsPreservingSubgroup IG G φ₀) :
    g ∈ boundaryTrivialInBroken IG G φ₀ ↔ (g : CompactGaugeGroup IG G) ∈
      boundaryTrivialGaugeSubgroup IG G :=
  Iff.rfl

instance instNormalBoundaryTrivialInBroken (φ₀ : V) :
    (boundaryTrivialInBroken IG G φ₀).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  rw [mem_boundaryTrivialInBroken_iff, mem_boundaryTrivialGaugeSubgroup_iff] at hn ⊢
  intro x hx
  change g.1 x * n.1 x * (g⁻¹).1 x = 1
  rw [hn x hx, mul_one]
  change g.1 x * (g.1 x)⁻¹ = 1
  exact mul_inv_cancel (g.1 x)

/-- Boundary evaluation homomorphism `𝒢^I_{φ₀} →* Stab_G(φ₀)`. -/
def brokenBoundaryValueHom (φ₀ : V) :
    brokenHiggsPreservingSubgroup IG G φ₀ →* MulAction.stabilizer G φ₀ where
  toFun g := ⟨boundaryGaugeValue IG G ⟨g.1, g.2.1⟩,
    (mem_brokenHiggsPreservingSubgroup_iff_stabilizer IG G φ₀ ⟨g.1, g.2.1⟩).mp g.2⟩
  map_one' := Subtype.ext (boundaryGaugeValue IG G).map_one
  map_mul' g h := Subtype.ext ((boundaryGaugeValue IG G).map_mul ⟨g.1, g.2.1⟩ ⟨h.1, h.2.1⟩)

@[simp]
theorem coe_brokenBoundaryValueHom_apply (φ₀ : V)
    (g : brokenHiggsPreservingSubgroup IG G φ₀) :
    (brokenBoundaryValueHom IG G φ₀ g : G) = g.1 northPole3 :=
  boundaryGaugeValue_def IG G ⟨g.1, g.2.1⟩

theorem brokenBoundaryValueHom_ker (φ₀ : V) :
    (brokenBoundaryValueHom IG G φ₀).ker = boundaryTrivialInBroken IG G φ₀ := by
  ext g
  rw [MonoidHom.mem_ker, Subtype.ext_iff, coe_brokenBoundaryValueHom_apply, Subgroup.coe_one,
    mem_boundaryTrivialInBroken_iff, mem_boundaryTrivialGaugeSubgroup_iff]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ h northPole3 northPole3_norm⟩
  have hconst := (mem_boundaryConstantGaugeSubgroup_iff IG G g.1).mp g.2.1 x hx
  rw [hconst, h]

theorem brokenBoundaryValueHom_surjective (φ₀ : V) :
    Function.Surjective (brokenBoundaryValueHom IG G φ₀) := by
  intro c
  have hc_const : ContMDiffMap.const (I := 𝓡∂ 3) (M := CompactSpace3) (I' := IG) c.1 ∈
      boundaryConstantGaugeSubgroup IG G :=
    (mem_boundaryConstantGaugeSubgroup_iff IG G _).mpr fun _ _ ↦ rfl
  refine ⟨⟨ContMDiffMap.const (M := CompactSpace3) c.1, ⟨hc_const, fun _ _ ↦ c.2⟩⟩, ?_⟩
  exact Subtype.ext (boundaryGaugeValue_def IG G _)

/-- **Sharp broken-phase quotient theorem** (correcting `SciPostversion2__1_.tex:568-570`):
the quotient of vacuum-preserving asymptotically constant gauge transformations by
asymptotically trivial ones
is canonically isomorphic to the stabilizer `Stab_G(φ₀)` of the asymptotic vacuum value `φ₀`:
`(𝒢^I_{φ₀} ⧸ 𝒢^∞) ≃* Stab_G(φ₀)`. -/
def brokenHiggsQuotientEquivStabilizer (φ₀ : V) :
    (brokenHiggsPreservingSubgroup IG G φ₀ ⧸ boundaryTrivialInBroken IG G φ₀) ≃*
      MulAction.stabilizer G φ₀ :=
  (QuotientGroup.quotientMulEquivOfEq (brokenBoundaryValueHom_ker IG G φ₀).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (brokenBoundaryValueHom IG G φ₀)
      (brokenBoundaryValueHom_surjective IG G φ₀))

@[simp]
theorem brokenHiggsQuotientEquivStabilizer_apply_mk (φ₀ : V)
    (g : brokenHiggsPreservingSubgroup IG G φ₀) :
    (brokenHiggsQuotientEquivStabilizer IG G φ₀ (QuotientGroup.mk g) : G) = g.1 northPole3 := by
  dsimp only [brokenHiggsQuotientEquivStabilizer, MulEquiv.trans_apply]
  change (QuotientGroup.quotientKerEquivOfSurjective (brokenBoundaryValueHom IG G φ₀)
    (brokenBoundaryValueHom_surjective IG G φ₀) (QuotientGroup.mk g) : G) = _
  rw [TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk,
    coe_brokenBoundaryValueHom_apply]

/-- Exact criterion for the broken-phase equality `𝒢^I_{φ₀} = 𝒢^∞`: it holds if and only if
`Stab_G(φ₀) = ⊥` (`SciPostversion2__1_.tex:568`). -/
theorem brokenHiggsPreservingSubgroup_eq_boundaryTrivial_iff (φ₀ : V) :
    brokenHiggsPreservingSubgroup IG G φ₀ = boundaryTrivialGaugeSubgroup IG G ↔
      MulAction.stabilizer G φ₀ = ⊥ := by
  constructor
  · intro heq
    ext c
    rw [Subgroup.mem_bot]
    constructor
    · intro hc
      have hc_const : ContMDiffMap.const (I := 𝓡∂ 3) (M := CompactSpace3) (I' := IG) c ∈
          boundaryConstantGaugeSubgroup IG G :=
        (mem_boundaryConstantGaugeSubgroup_iff IG G _).mpr fun _ _ ↦ rfl
      have hmem : ContMDiffMap.const (I := 𝓡∂ 3) (M := CompactSpace3) (I' := IG) c ∈
          brokenHiggsPreservingSubgroup IG G φ₀ := ⟨hc_const, fun _ _ ↦ hc⟩
      rw [heq, mem_boundaryTrivialGaugeSubgroup_iff] at hmem
      exact hmem northPole3 northPole3_norm
    · rintro rfl; exact (MulAction.stabilizer G φ₀).one_mem
  · intro hbot
    refine le_antisymm (fun g hg ↦ ?_)
      (boundaryTrivialGaugeSubgroup_le_brokenHiggsPreservingSubgroup IG G φ₀)
    rw [mem_boundaryTrivialGaugeSubgroup_iff]
    intro x hx
    have hstab : g northPole3 ∈ MulAction.stabilizer G φ₀ :=
      hg.2 northPole3 northPole3_norm
    rw [hbot, Subgroup.mem_bot] at hstab
    have hconst := (mem_boundaryConstantGaugeSubgroup_iff IG G g).mp hg.1 x hx
    rw [hconst, hstab]

end BrokenPhaseGeneral

end Papers.arxiv_2502_16151
