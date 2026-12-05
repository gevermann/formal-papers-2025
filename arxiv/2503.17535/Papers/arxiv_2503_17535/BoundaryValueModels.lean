module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Melia, Daniel Fortunato, Jeremy
   Hoskins, Rebecca Willett, "Hardware Acceleration for HPS Algorithms in Two and Three
   Dimensions", arXiv:2503.17535, https://arxiv.org/abs/2503.17535v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.DirichletNeumann
public import PaperLib.Analysis.PDE.WaveguideScattering.CayleyImpedance
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.Analysis.PDE.ClassicalSolution
public import TauCeti.Analysis.PDE.DirichletProblem

import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Continuous Elliptic Boundary-Value Models and Two-Dimensional Benchmark PDEs

Formalization under standard Lean axioms of the continuous elliptic boundary-value problems,
Poincaré–Steklov operator relations, and two-dimensional analytical benchmark PDEs from Sections 1,
3, and 5.1 of Melia, Fortunato, Hoskins, and Willett, *Hardware Acceleration for HPS Algorithms in
Two and Three Dimensions* (`arXiv:2503.17535`).

## Main declarations

1. **Continuous elliptic BVP superposition and DtN/ItI Cayley duality**:
   `variationalDirichlet_split_particular_homog`, `sobolevDirichlet_split_particular_homog`,
   `dtnToImpedance`, `dtnToItI`, `itiToDtN`, `dtnToItI_apply_incoming_eq_outgoing`,
   `dtnToItI_cayleyImpedanceEquiv`, `isAccretive_dtnToImpedance_of_isSelfAdjoint`,
   `isUnit_one_add_dtnToImpedance_of_isUniformlyAccretive`, `existsUnique_robin_bvp`,
   `existsUnique_robin_impedance_bvp`.
2. **2D variable-coefficient Poisson Dirichlet problem**:
   `squareDomain2D`, `poissonAdvectionOp2D`, `advectionDrift2D`, `manufacturedDtNSol`,
   `manufacturedDtNSource`, `contDiff_manufacturedDtNSol`, `laplacian_manufacturedDtNSol`,
   `poissonAdvectionOp2D_manufacturedDtNSol_eq`, `exists_w1p_manufacturedDtNSol_weak_eq`.
3. **2D inhomogeneous Helmholtz Robin problem**:
   `helmholtzPotential2D`, `helmholtzBumpOp2D`, `manufacturedItISol`, `manufacturedItISource`,
   `robinTrace2D`, `contDiff_manufacturedItISol`, `laplacian_manufacturedItISol`,
   `helmholtzBumpOp2D_manufacturedItISol_eq`, and exact side traces on `[-1, 1]^2`.

## Source correspondence

* Section 1 & Section 3 (`problem:elliptic_BVP`, `problem:dirichlet_data`):
  `variationalDirichlet_split_particular_homog`, `sobolevDirichlet_split_particular_homog`,
  `dtnToImpedance`, `dtnToItI`, `itiToDtN`, `dtnToItI_apply_incoming_eq_outgoing`,
  `dtnToItI_cayleyImpedanceEquiv`, `existsUnique_robin_impedance_bvp`.
* Section 5.1 (`eq:DtN_problem`, `eq:ItI_problem`): `poissonAdvectionOp2D`, `manufacturedDtNSol`,
  `poissonAdvectionOp2D_manufacturedDtNSol_eq`, `exists_w1p_manufacturedDtNSol_weak_eq`,
  `helmholtzBumpOp2D`, `manufacturedItISol`, `helmholtzBumpOp2D_manufacturedItISol_eq`, and the
  four side Robin trace theorems.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace ContinuousLinearMap

abbrev IsAccretive {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (Z : H →L[𝕜] H) : Prop :=
  PaperLib.ContinuousLinearMap.IsAccretive Z

abbrev IsUniformlyAccretive {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (Z : H →L[𝕜] H) (γ : ℝ) : Prop :=
  PaperLib.ContinuousLinearMap.IsUniformlyAccretive Z γ

noncomputable abbrev impedanceToScattering {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (Z : H →L[𝕜] H) : H →L[𝕜] H :=
  PaperLib.ContinuousLinearMap.impedanceToScattering Z

noncomputable abbrev scatteringToImpedance {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (S : H →L[𝕜] H) : H →L[𝕜] H :=
  PaperLib.ContinuousLinearMap.scatteringToImpedance S

end ContinuousLinearMap

namespace Papers.arxiv_2503_17535

open InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace Matrix NNReal Topology

/-! ### 1. Continuous Elliptic BVP Superposition and DtN/ItI Cayley Duality -/

section ContinuousBVP

open ContinuousLinearMap
open PaperLib.ContinuousLinearMap hiding
  IsAccretive IsUniformlyAccretive impedanceToScattering scatteringToImpedance

/-- Normalized boundary impedance operator `Z = (i η)⁻¹ Λ` for `Λ : H →L[ℂ] H` and `η : ℝ`. -/
def dtnToImpedance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (η : ℝ) (Λ : H →L[ℂ] H) : H →L[ℂ] H :=
  (Complex.I * (η : ℂ))⁻¹ • Λ

/-- Definitional expansion of `dtnToImpedance`. -/
theorem dtnToImpedance_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (η : ℝ) (Λ : H →L[ℂ] H) : dtnToImpedance η Λ = (Complex.I * (η : ℂ))⁻¹ • Λ := rfl

/-- Pointwise evaluation of `dtnToImpedance`. -/
@[simp, grind =] theorem dtnToImpedance_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (η : ℝ) (Λ : H →L[ℂ] H) (u : H) :
    dtnToImpedance η Λ u = (Complex.I * (η : ℂ))⁻¹ • Λ u := rfl

/-- Continuous impedance-to-impedance (ItI) scattering operator `S = (Z - I)(I + Z)⁻¹`. -/
def dtnToItI {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (η : ℝ) (Λ : H →L[ℂ] H) : H →L[ℂ] H :=
  (dtnToImpedance η Λ).impedanceToScattering

/-- Definitional expansion of `dtnToItI`. -/
theorem dtnToItI_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (η : ℝ) (Λ : H →L[ℂ] H) :
    dtnToItI η Λ = (dtnToImpedance η Λ).impedanceToScattering := rfl

/-- Pointwise evaluation of `dtnToItI`. -/
@[simp, grind =] theorem dtnToItI_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (η : ℝ) (Λ : H →L[ℂ] H) (g : H) :
    dtnToItI η Λ g = (dtnToImpedance η Λ).impedanceToScattering g := rfl

/-- Continuous Dirichlet-to-Neumann operator `Λ = (i η)(I + S)(I - S)⁻¹`. -/
def itiToDtN {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (η : ℝ) (S : H →L[ℂ] H) : H →L[ℂ] H :=
  (Complex.I * (η : ℂ)) • S.scatteringToImpedance

/-- Definitional expansion of `itiToDtN`. -/
theorem itiToDtN_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (η : ℝ) (S : H →L[ℂ] H) :
    itiToDtN η S = (Complex.I * (η : ℂ)) • S.scatteringToImpedance := rfl

/-- Pointwise evaluation of `itiToDtN`. -/
@[simp, grind =] theorem itiToDtN_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (η : ℝ) (S : H →L[ℂ] H) (u : H) :
    itiToDtN η S u = (Complex.I * (η : ℂ)) • S.scatteringToImpedance u := rfl

/-- Boundary Robin bilinear form `b(φ, ψ) = η ⟪φ, ψ⟫` on a real inner product trace space. -/
def robinBoundaryForm {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    (η : ℝ) : T →L[ℝ] T →L[ℝ] ℝ :=
  η • (innerSL ℝ : T →L[ℝ] T →L[ℝ] ℝ)

/-- Definitional expansion of `robinBoundaryForm`. -/
theorem robinBoundaryForm_def {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    (η : ℝ) : robinBoundaryForm η = η • (innerSL ℝ : T →L[ℝ] T →L[ℝ] ℝ) := rfl

/-- Pointwise evaluation of `robinBoundaryForm`. -/
@[simp, grind =] theorem robinBoundaryForm_apply {T : Type*} [NormedAddCommGroup T]
    [InnerProductSpace ℝ T] (η : ℝ) (φ ψ : T) : robinBoundaryForm η φ ψ = η * ⟪φ, ψ⟫_ℝ := rfl

/-- **Continuous elliptic BVP superposition (particular + homogeneous decomposition)**:
the unique inhomogeneous solution `u` splits uniquely as `u = v + w` (`v ∈ γ.ker`,
`w = harmonicLift ha₀ hγ g`) with additive boundary flux via `dirichletToNeumann`. -/
theorem variationalDirichlet_split_particular_homog
    {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    {a : E →L[ℝ] E →L[ℝ] ℝ} {γ : E →L[ℝ] T}
    (ha₀ : IsCoercive (zeroTraceForm a γ)) (hγ : Function.Surjective γ)
    (ℓ : StrongDual ℝ E) (g : T) :
    (∃! u : E, γ u = g ∧ ∀ z ∈ γ.ker, a u z = ℓ z) ∧
    (∃! v : E, γ v = 0 ∧ ∀ z ∈ γ.ker, a v z = ℓ z) ∧
    (∃! w : E, γ w = g ∧ ∀ z ∈ γ.ker, a w z = 0) ∧
    ∀ u v w : E, (γ u = g ∧ ∀ z ∈ γ.ker, a u z = ℓ z) →
      (γ v = 0 ∧ ∀ z ∈ γ.ker, a v z = ℓ z) → (γ w = g ∧ ∀ z ∈ γ.ker, a w z = 0) →
      w = IsCoercive.harmonicLift ha₀ hγ g ∧ u = v + w ∧
      (∀ φ : T, a u (IsCoercive.harmonicLift ha₀ hγ φ) =
        IsCoercive.dirichletToNeumann ha₀ hγ g φ + a v (IsCoercive.harmonicLift ha₀ hγ φ)) := by
  have hu_ex : ∃! u : E, γ u = g ∧ ∀ z ∈ γ.ker, a u z = ℓ z := by
    simpa only [Subtype.forall, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype] using
      IsCoercive.existsUnique_dirichlet ha₀ hγ g (ℓ.comp γ.ker.subtypeL)
  have hv_ex : ∃! v : E, γ v = 0 ∧ ∀ z ∈ γ.ker, a v z = ℓ z := by
    simpa only [Subtype.forall, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype] using
      IsCoercive.existsUnique_dirichlet ha₀ hγ 0 (ℓ.comp γ.ker.subtypeL)
  have hw_ex : ∃! w : E, γ w = g ∧ ∀ z ∈ γ.ker, a w z = 0 :=
    IsCoercive.existsUnique_harmonicLift ha₀ hγ g
  refine ⟨hu_ex, hv_ex, hw_ex, fun u v w ⟨hgu, hau⟩ ⟨hgv, hav⟩ ⟨hgw, haw⟩ ↦ ?_⟩
  have hw_eq : w = IsCoercive.harmonicLift ha₀ hγ g :=
    (IsCoercive.eq_harmonicLift_iff ha₀ hγ).mpr ⟨hgw, mem_harmonicSubspace_iff.mpr haw⟩
  have huvw : u = v + w := by
    refine hu_ex.unique ⟨hgu, hau⟩ ⟨by rw [map_add, hgv, hgw, zero_add], fun z hz ↦ ?_⟩
    rw [map_add, _root_.add_apply, hav z hz, haw z hz, add_zero]
  refine ⟨hw_eq, huvw, fun φ ↦ ?_⟩
  rw [huvw, hw_eq, map_add, _root_.add_apply, IsCoercive.dirichletToNeumann_apply, add_comm]

/-- **Sobolev `H¹(Ω)` particular–homogeneous splitting**: for any coercive divergence-form
operator on `Ω ⊆ ℝⁿ`, `g ∈ H¹(Ω)`, and `ℓ ∈ H⁻¹(Ω)`, the unique solution `u ∈ H¹(Ω)`
splits uniquely as `u = v + w` with `v ∈ H¹₀(Ω)` and `w ∈ g + H¹₀(Ω)` `a`-harmonic. -/
theorem sobolevDirichlet_split_particular_homog
    {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) (b x) (c x)) ⊤
      (mu.restrict Omega))
    (hcoercive : IsCoercive (TauCeti.PDE.energyFormH1L0 hcoeff))
    (g : TauCeti.W1p mu Omega 2) (ℓ : StrongDual ℝ (TauCeti.W1p0 mu Omega 2)) :
    (∃! u : TauCeti.W1p mu Omega 2, u - g ∈ TauCeti.w1p0Submodule mu Omega 2 ∧
      ∀ z : TauCeti.W1p0 mu Omega 2,
        TauCeti.PDE.energyFormH1 a b c u (z : TauCeti.W1p mu Omega 2) = ℓ z) ∧
    (∃! v : TauCeti.W1p mu Omega 2, v ∈ TauCeti.w1p0Submodule mu Omega 2 ∧
      ∀ z : TauCeti.W1p0 mu Omega 2,
        TauCeti.PDE.energyFormH1 a b c v (z : TauCeti.W1p mu Omega 2) = ℓ z) ∧
    (∃! w : TauCeti.W1p mu Omega 2, w - g ∈ TauCeti.w1p0Submodule mu Omega 2 ∧
      ∀ z : TauCeti.W1p0 mu Omega 2,
        TauCeti.PDE.energyFormH1 a b c w (z : TauCeti.W1p mu Omega 2) = 0) ∧
    ∀ u v w : TauCeti.W1p mu Omega 2,
      (u - g ∈ TauCeti.w1p0Submodule mu Omega 2 ∧ ∀ z : TauCeti.W1p0 mu Omega 2,
        TauCeti.PDE.energyFormH1 a b c u (z : TauCeti.W1p mu Omega 2) = ℓ z) →
      (v ∈ TauCeti.w1p0Submodule mu Omega 2 ∧ ∀ z : TauCeti.W1p0 mu Omega 2,
        TauCeti.PDE.energyFormH1 a b c v (z : TauCeti.W1p mu Omega 2) = ℓ z) →
      (w - g ∈ TauCeti.w1p0Submodule mu Omega 2 ∧ ∀ z : TauCeti.W1p0 mu Omega 2,
        TauCeti.PDE.energyFormH1 a b c w (z : TauCeti.W1p mu Omega 2) = 0) →
      u = v + w := by
  have hu_ex :=
    TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq hcoeff hcoercive g ℓ
  have hv_ex : ∃! v : TauCeti.W1p mu Omega 2, v ∈ TauCeti.w1p0Submodule mu Omega 2 ∧
      ∀ z : TauCeti.W1p0 mu Omega 2,
        TauCeti.PDE.energyFormH1 a b c v (z : TauCeti.W1p mu Omega 2) = ℓ z := by
    simpa only [sub_zero] using
      TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq hcoeff hcoercive 0 ℓ
  have hw_ex : ∃! w : TauCeti.W1p mu Omega 2, w - g ∈ TauCeti.w1p0Submodule mu Omega 2 ∧
      ∀ z : TauCeti.W1p0 mu Omega 2,
        TauCeti.PDE.energyFormH1 a b c w (z : TauCeti.W1p mu Omega 2) = 0 := by
    simpa only [zero_apply] using
      TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq hcoeff hcoercive g 0
  refine ⟨hu_ex, hv_ex, hw_ex, fun u v w ⟨hug, hau⟩ ⟨hv0, hav⟩ ⟨hwg, haw⟩ ↦ ?_⟩
  refine hu_ex.unique ⟨hug, hau⟩ ⟨?_, fun z ↦ ?_⟩
  · rw [show v + w - g = v + (w - g) by abel]
    exact (TauCeti.w1p0Submodule mu Omega 2).add_mem hv0 hwg
  · rw [TauCeti.PDE.energyFormH1_add_left hcoeff, hav z, haw z, add_zero]

/-- **Continuous DtN-to-ItI action on incoming and outgoing impedance data**: when `η > 0` and
`IsUnit (1 + dtnToImpedance η Λ)`, `dtnToItI η Λ` maps `Λ u + i η u` to `Λ u - i η u`. -/
theorem dtnToItI_apply_incoming_eq_outgoing
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {η : ℝ} (hη : 0 < η) {Λ : H →L[ℂ] H}
    (hUnit : IsUnit (1 + dtnToImpedance η Λ)) (u : H) :
    dtnToItI η Λ (Λ u + (Complex.I * (η : ℂ)) • u) = Λ u - (Complex.I * (η : ℂ)) • u := by
  set c : ℂ := Complex.I * (η : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hη.ne')
  have h1Z : (1 + dtnToImpedance η Λ) (c • u) = Λ u + c • u := by
    rw [add_apply, one_apply_eq_self, dtnToImpedance_apply, map_smul, smul_smul,
      inv_mul_cancel₀ hc, one_smul, add_comm]
  rcases hUnit with ⟨U, hU⟩
  have hinv : Ring.inverse (1 + dtnToImpedance η Λ) (Λ u + c • u) = c • u := by
    rw [← h1Z, ← hU, Ring.inverse_unit]
    exact DFunLike.congr_fun U.inv_mul (c • u)
  rw [dtnToItI_apply]
  dsimp only [ContinuousLinearMap.impedanceToScattering]
  rw [impedanceToScattering_def, mul_def, comp_apply, hinv,
    sub_apply, one_apply_eq_self, dtnToImpedance_apply, map_smul, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

/-- Recovering `Λ` from `dtnToItI η Λ` via `itiToDtN η`. -/
theorem itiToDtN_dtnToItI {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {η : ℝ} (hη : 0 < η) {Λ : H →L[ℂ] H} (hUnit : IsUnit (1 + dtnToImpedance η Λ)) :
    itiToDtN η (dtnToItI η Λ) = Λ := by
  have hc : Complex.I * (η : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hη.ne')
  rw [itiToDtN_def, dtnToItI_def]
  rw [show (dtnToImpedance η Λ).impedanceToScattering.scatteringToImpedance =
    dtnToImpedance η Λ from scatteringToImpedance_impedanceToScattering hUnit]
  rw [dtnToImpedance_def, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Recovering `S` from `itiToDtN η S` via `dtnToItI η`. -/
theorem dtnToItI_itiToDtN {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {η : ℝ} (hη : 0 < η) {S : H →L[ℂ] H} (hUnit : IsUnit (1 - S)) :
    dtnToItI η (itiToDtN η S) = S := by
  have hc : Complex.I * (η : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hη.ne')
  rw [dtnToItI_def, dtnToImpedance_def, itiToDtN_def, smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact impedanceToScattering_scatteringToImpedance hUnit

/-- Bundled Cayley equivalence `cayleyImpedanceEquiv ℂ H` specialized to `dtnToImpedance η Λ`
and `dtnToItI η Λ`. -/
theorem dtnToItI_cayleyImpedanceEquiv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {η : ℝ} (hη : 0 < η) (Λ : H →L[ℂ] H) (hUnit : IsUnit (1 + dtnToImpedance η Λ)) :
    let Z : {Z : H →L[ℂ] H // IsUnit (1 + Z)} := ⟨dtnToImpedance η Λ, hUnit⟩
    let S : {S : H →L[ℂ] H // IsUnit (1 - S)} := cayleyImpedanceEquiv ℂ H Z
    (S : H →L[ℂ] H) = dtnToItI η Λ ∧ itiToDtN η (S : H →L[ℂ] H) = Λ ∧
      (cayleyImpedanceEquiv ℂ H).symm S = Z :=
  ⟨cayleyImpedanceEquiv_apply ⟨dtnToImpedance η Λ, hUnit⟩,
    by rw [cayleyImpedanceEquiv_apply]; exact itiToDtN_dtnToItI hη hUnit,
    (cayleyImpedanceEquiv ℂ H).symm_apply_apply ⟨dtnToImpedance η Λ, hUnit⟩⟩

/-- When `Λ` is self-adjoint on a complex Hilbert space and `η > 0`, `dtnToImpedance η Λ` is
skew-adjoint and accretive, `1 + dtnToImpedance η Λ` is invertible, `dtnToItI η Λ` is
unitary, and `dtnToItI η Λ` maps `Λ u + i η u` to `Λ u - i η u`. -/
theorem isAccretive_dtnToImpedance_of_isSelfAdjoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {η : ℝ} (hη : 0 < η) {Λ : H →L[ℂ] H} (hΛ : IsSelfAdjoint Λ) :
    (dtnToImpedance η Λ).adjoint = -(dtnToImpedance η Λ) ∧
    (dtnToImpedance η Λ).IsAccretive ∧ IsUnit (1 + dtnToImpedance η Λ) ∧
    dtnToItI η Λ ∈ unitary (H →L[ℂ] H) ∧
    ∀ u : H, dtnToItI η Λ (Λ u + (Complex.I * (η : ℂ)) • u) =
      Λ u - (Complex.I * (η : ℂ)) • u := by
  have hZ_skew : (dtnToImpedance η Λ).adjoint = -(dtnToImpedance η Λ) := by
    have hc : (starRingEnd ℂ) ((Complex.I * (η : ℂ))⁻¹) = -((Complex.I * (η : ℂ))⁻¹) := by
      simp only [map_inv₀, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [dtnToImpedance_def, map_smulₛₗ, hc, hΛ.adjoint_eq, neg_smul]
  have hZ_acc : (dtnToImpedance η Λ).IsAccretive := isAccretive_of_adjoint_eq_neg hZ_skew
  have hUnit : IsUnit (1 + dtnToImpedance η Λ) := hZ_acc.isUnit_one_add
  exact ⟨hZ_skew, hZ_acc, hUnit, (impedanceToScattering_mem_unitary_iff hUnit).mpr hZ_skew,
    dtnToItI_apply_incoming_eq_outgoing hη hUnit⟩

private lemma isUnit_one_add_dtnToImpedance_aux {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {η : ℝ} (hη : 0 < η) {Λ : H →L[ℂ] H}
    (hT : IsUnit ((Complex.I * (η : ℂ)) • (1 : H →L[ℂ] H) + Λ)) :
    IsUnit (1 + dtnToImpedance η Λ) := by
  have hc : Complex.I * (η : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hη.ne')
  rcases hT with ⟨U, hU⟩
  let V : H →L[ℂ] H := ↑U⁻¹
  have hUV : ∀ x, (U : H →L[ℂ] H) (V x) = x := DFunLike.congr_fun U.mul_inv
  have hVU : ∀ x, V ((U : H →L[ℂ] H) x) = x := DFunLike.congr_fun U.inv_mul
  have h_eq : (1 + dtnToImpedance η Λ) =
      (Complex.I * (η : ℂ))⁻¹ • ((Complex.I * (η : ℂ)) • (1 : H →L[ℂ] H) + Λ) := by
    ext x
    simp only [add_apply, one_apply_eq_self, dtnToImpedance_apply, smul_apply, smul_add,
      smul_smul, inv_mul_cancel₀ hc, one_smul]
  refine ⟨⟨1 + dtnToImpedance η Λ, (Complex.I * (η : ℂ)) • V, ?_, ?_⟩, rfl⟩
  · ext x
    rw [mul_apply_eq_comp, h_eq, smul_apply, ← hU, smul_apply, map_smul, hUV,
      smul_smul, inv_mul_cancel₀ hc, one_smul, one_apply_eq_self]
  · ext x
    rw [mul_apply_eq_comp, smul_apply, h_eq, smul_apply, ← hU, map_smul, hVU,
      smul_smul, mul_inv_cancel₀ hc, one_smul, one_apply_eq_self]

/-- When `Λ` is uniformly accretive (`Λ.IsUniformlyAccretive c`) on a complex Hilbert space
and `η > 0`, `1 + dtnToImpedance η Λ` is invertible via Lax–Milgram and `dtnToItI η Λ` maps
`Λ u + i η u` to `Λ u - i η u`. -/
theorem isUnit_one_add_dtnToImpedance_of_isUniformlyAccretive
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {η c : ℝ} (hη : 0 < η) {Λ : H →L[ℂ] H} (hΛ : Λ.IsUniformlyAccretive c) :
    IsUnit (1 + dtnToImpedance η Λ) ∧
    ∀ u : H, dtnToItI η Λ (Λ u + (Complex.I * (η : ℂ)) • u) =
      Λ u - (Complex.I * (η : ℂ)) • u := by
  have hT : IsUnit ((Complex.I * (η : ℂ)) • (1 : H →L[ℂ] H) + Λ) := by
    refine ContinuousLinearMap.isUnit_of_coercive
      ((Complex.I * (η : ℂ)) • (1 : H →L[ℂ] H) + Λ) hΛ.pos fun x ↦ ?_
    have hconj : ((starRingEnd ℂ) (Complex.I * (η : ℂ))).re = 0 := by
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.mul_re]
      simp only [Complex.neg_re, Complex.I_re, neg_zero, Complex.ofReal_re, zero_mul,
        Complex.neg_im, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero]
    have him : (⟪x, x⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) x
    have hre : RCLike.re ⟪((Complex.I * (η : ℂ)) • (1 : H →L[ℂ] H) + Λ) x, x⟫_ℂ =
        RCLike.re ⟪Λ x, x⟫_ℂ := by
      rw [add_apply, smul_apply, one_apply_eq_self, inner_add_left, inner_smul_left,
        map_add, RCLike.re_to_complex, Complex.mul_re, hconj, zero_mul, him,
        mul_zero, sub_zero, zero_add]
    rw [hre, inner_re_symm]
    exact hΛ.le_re_inner x
  have hUnit : IsUnit (1 + dtnToImpedance η Λ) := isUnit_one_add_dtnToImpedance_aux hη hT
  exact ⟨hUnit, dtnToItI_apply_incoming_eq_outgoing hη hUnit⟩

/-- **Coupled Robin boundary-value well-posedness** via `IsCoercive.existsUnique_robin`. -/
theorem existsUnique_robin_bvp
    {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [CompleteSpace T]
    {a : E →L[ℝ] E →L[ℝ] ℝ} {γ : E →L[ℝ] T}
    (ha₀ : IsCoercive (zeroTraceForm a γ)) (hγ : Function.Surjective γ)
    {b : T →L[ℝ] T →L[ℝ] ℝ} (hb : IsCoercive (IsCoercive.dirichletToNeumann ha₀ hγ + b))
    (ℓ : StrongDual ℝ E) (g : StrongDual ℝ T) :
    ∃! u : E, ∀ v : E, a u v + b (γ u) (γ v) = ℓ v + g (γ v) :=
  IsCoercive.existsUnique_robin ha₀ hγ hb ℓ g

/-- Coercivity of `dirichletToNeumann ha₀ hγ + robinBoundaryForm η` for `a w w ≥ 0`, `η > 0`. -/
theorem isCoercive_dirichletToNeumann_add_robinBoundaryForm
    {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [CompleteSpace T]
    {a : E →L[ℝ] E →L[ℝ] ℝ} {γ : E →L[ℝ] T}
    (ha₀ : IsCoercive (zeroTraceForm a γ)) (hγ : Function.Surjective γ)
    (hpos : ∀ w : E, 0 ≤ a w w) {η : ℝ} (hη : 0 < η) :
    IsCoercive (IsCoercive.dirichletToNeumann ha₀ hγ + robinBoundaryForm η) := by
  refine ⟨η, hη, fun φ ↦ ?_⟩
  have hdtn : 0 ≤ IsCoercive.dirichletToNeumann ha₀ hγ φ φ :=
    IsCoercive.dirichletToNeumann_self_nonneg ha₀ hγ hpos φ
  rw [_root_.add_apply, _root_.add_apply, robinBoundaryForm_apply, real_inner_self_eq_norm_sq, sq]
  nlinarith

/-- **Continuous Robin impedance BVP well-posedness**: unique solvability of
`a(u, v) + η ⟪γ u, γ v⟫ = ℓ(v) + g(γ v)` for `η > 0`. -/
theorem existsUnique_robin_impedance_bvp
    {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [CompleteSpace T]
    {a : E →L[ℝ] E →L[ℝ] ℝ} {γ : E →L[ℝ] T}
    (ha₀ : IsCoercive (zeroTraceForm a γ)) (hγ : Function.Surjective γ)
    (hpos : ∀ w : E, 0 ≤ a w w) {η : ℝ} (hη : 0 < η)
    (ℓ : StrongDual ℝ E) (g : StrongDual ℝ T) :
    ∃! u : E, ∀ v : E, a u v + η * ⟪γ u, γ v⟫_ℝ = ℓ v + g (γ v) := by
  have hb := isCoercive_dirichletToNeumann_add_robinBoundaryForm ha₀ hγ hpos hη
  simpa only [robinBoundaryForm_apply] using existsUnique_robin_bvp ha₀ hγ hb ℓ g

end ContinuousBVP

/-! ### 2. Private Coordinate, Box-Domain & Calculus Helpers -/

section Helpers

private abbrev coordCLM (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma hasFDerivAt_coord_comp {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin n)
    {f : ℝ → F} {f' : F} (x : EuclideanSpace ℝ (Fin n)) (hf : HasDerivAt f f' (x i)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ f (y i))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f').comp (coordCLM n i)) x :=
  hf.hasFDerivAt.comp x (coordCLM n i).hasFDerivAt

private lemma fderiv_coord_comp_single {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {f' : F} (i j : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hf : HasDerivAt f f' (x i)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ f (y i)) x
      (EuclideanSpace.single j 1) = if j = i then f' else 0 := by
  rw [(hasFDerivAt_coord_comp i x hf).fderiv]
  simp [coordCLM, PiLp.single_apply, eq_comm]

private lemma laplacian_coord_comp {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} (i : Fin n)
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ f (y i)) x = deriv (deriv f) (x i) := by
  have hcomp : ContDiff ℝ (1 + 1) (fun y : EuclideanSpace ℝ (Fin n) ↦ f (y i)) :=
    hf.comp (coordCLM n i).contDiff
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ fun y : EuclideanSpace ℝ (Fin n) ↦ f (y i)) x :=
    (hcomp.fderiv_right le_rfl).differentiable (by simp) x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hdiff2]
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf' : ContDiff ℝ (1 + 1) f := hf
  have hf2 : Differentiable ℝ (deriv f) := hf'.deriv'.differentiable (by simp)
  have hterm : ∀ j : Fin n,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ f (z i)) y
        (EuclideanSpace.basisFun (Fin n) ℝ j)) x (EuclideanSpace.basisFun (Fin n) ℝ j) =
      if j = i then deriv (deriv f) (x i) else 0 := by
    intro j
    rw [EuclideanSpace.basisFun_apply]
    have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ f (z i)) y (EuclideanSpace.single j 1)) =
        fun y ↦ if j = i then deriv f (y i) else 0 := by
      funext y; exact fderiv_coord_comp_single i j (hf1 (y i)).hasDerivAt
    rw [hfun]
    split_ifs with hji
    · subst hji; simpa using fderiv_coord_comp_single j j (hf2 (x j)).hasDerivAt
    · simp
  simp_rw [hterm]
  simp

private lemma gradient_coord_comp {n : ℕ} {f : ℝ → ℝ} (i : Fin n)
    (hf : Differentiable ℝ f) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ f (y i)) x =
      deriv f (x i) • EuclideanSpace.single i (1 : ℝ) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, (hasFDerivAt_coord_comp i x (hf (x i)).hasDerivAt).fderiv,
    real_inner_smul_left, EuclideanSpace.inner_single_left]
  simp [coordCLM, mul_comm]

private lemma laplacian_prod2D {f₀ f₁ : ℝ → ℝ}
    (hf₀ : ContDiff ℝ 2 f₀) (hf₁ : ContDiff ℝ 2 f₁) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ f₀ (y 0) * f₁ (y 1)) x =
      deriv (deriv f₀) (x 0) * f₁ (x 1) + f₀ (x 0) * deriv (deriv f₁) (x 1) := by
  have h0 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ f₀ (y 0)) x :=
    (hf₀.comp (coordCLM 2 0).contDiff).contDiffAt
  have h1 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ f₁ (y 1)) x :=
    (hf₁.comp (coordCLM 2 1).contDiff).contDiffAt
  rw [h0.laplacian_fun_mul h1, laplacian_coord_comp 0 hf₀ x, laplacian_coord_comp 1 hf₁ x,
    gradient_coord_comp 0 (hf₀.differentiable (by norm_num)) x,
    gradient_coord_comp 1 (hf₁.differentiable (by norm_num)) x,
    real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
    PiLp.single_apply]
  simp only [Fin.reduceEq, ↓reduceIte, mul_zero]
  ring

private lemma boxDomain_subset_ball {n : ℕ} (hn : n ≤ 3) {a b : ℝ}
    (ha : -1 ≤ a) (hb : b ≤ 1) :
    {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Ioo a b} ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 := by
  intro x hx
  rw [mem_ball_zero_iff]
  have hsq : ‖x‖ ^ 2 < 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin n, ‖x i‖ ^ 2 < 1 := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs]; nlinarith [(hx i).1, (hx i).2]
    calc ∑ i : Fin n, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (hterm i).le
      _ = n := by simp
      _ < 2 ^ 2 := by
        have hn' : (n : ℝ) ≤ 3 := by exact_mod_cast hn
        linarith
  nlinarith [norm_nonneg x]

private lemma memLp_two_of_continuous_of_isBounded {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C ((ae_restrict_iff' Omega.isOpen.measurableSet).2
    (ae_of_all _ fun x hx ↦ hC x (subset_closure hx)))

end Helpers

/-! ### 3. 2D Variable-Coefficient Poisson Dirichlet Problem -/

section Poisson2D

/-- Open square domain `Ω = (-1, 1)^2 ⊆ ℝ^2`. -/
def squareDomain2D : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Ioo (-1 : ℝ) 1}
  is_open' := by
    have hset : {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Ioo (-1 : ℝ) 1} =
        ((EuclideanSpace.proj (0 : Fin 2)) ⁻¹' Set.Ioo (-1 : ℝ) 1) ∩
          ((EuclideanSpace.proj (1 : Fin 2)) ⁻¹' Set.Ioo (-1 : ℝ) 1) := by
      ext x; simp [Fin.forall_fin_two]
    rw [hset]
    exact (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)

/-- Definitional expansion of `squareDomain2D`. -/
theorem squareDomain2D_def : (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2))) =
    {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Ioo (-1 : ℝ) 1} := rfl

/-- Membership characterization for `squareDomain2D`. -/
@[simp, grind =] theorem mem_squareDomain2D_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ squareDomain2D ↔ ∀ i : Fin 2, x i ∈ Set.Ioo (-1 : ℝ) 1 := Iff.rfl

/-- `squareDomain2D = (-1, 1)^2` is contained in the Euclidean ball `B(0, 2) ⊆ ℝ^2`. -/
theorem squareDomain2D_subset_ball :
    (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 :=
  boxDomain_subset_ball (by norm_num) le_rfl le_rfl

/-- 2D elliptic operator `L u(x) = Δ u(x) - cos(5 x₂) ∂₀ u(x) + sin(5 x₂) ∂₁ u(x)`. -/
def poissonAdvectionOp2D (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Δ u x - Real.cos (5 * x 1) * fderiv ℝ u x (EuclideanSpace.single 0 1) +
    Real.sin (5 * x 1) * fderiv ℝ u x (EuclideanSpace.single 1 1)

/-- Definitional expansion of `poissonAdvectionOp2D`. -/
theorem poissonAdvectionOp2D_def (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    poissonAdvectionOp2D u x =
      Δ u x - Real.cos (5 * x 1) * fderiv ℝ u x (EuclideanSpace.single 0 1) +
        Real.sin (5 * x 1) * fderiv ℝ u x (EuclideanSpace.single 1 1) := rfl

/-- Pointwise evaluation of `poissonAdvectionOp2D`. -/
@[simp, grind =] theorem poissonAdvectionOp2D_apply (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    poissonAdvectionOp2D u x =
      Δ u x - Real.cos (5 * x 1) * fderiv ℝ u x (EuclideanSpace.single 0 1) +
        Real.sin (5 * x 1) * fderiv ℝ u x (EuclideanSpace.single 1 1) := rfl

/-- Divergence-form drift vector field `b(x) = (cos(5 x₂), -sin(5 x₂))` for `-L`. -/
def advectionDrift2D (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (5 * x 1), -Real.sin (5 * x 1)]

/-- Definitional expansion of `advectionDrift2D`. -/
theorem advectionDrift2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    advectionDrift2D x = WithLp.toLp 2 ![Real.cos (5 * x 1), -Real.sin (5 * x 1)] := rfl

/-- Coordinate evaluation of `advectionDrift2D`. -/
@[simp, grind =] theorem advectionDrift2D_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    advectionDrift2D x i = ![Real.cos (5 * x 1), -Real.sin (5 * x 1)] i := rfl

/-- Exact manufactured solution `u(x₁, x₂) = exp(5 x₁) sin(5 x₂) + sin(10 π x₁) sin(π x₂)`. -/
def manufacturedDtNSol (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (5 * x 0) * Real.sin (5 * x 1) +
    Real.sin (10 * Real.pi * x 0) * Real.sin (Real.pi * x 1)

/-- Definitional expansion of `manufacturedDtNSol`. -/
theorem manufacturedDtNSol_def (x : EuclideanSpace ℝ (Fin 2)) :
    manufacturedDtNSol x = Real.exp (5 * x 0) * Real.sin (5 * x 1) +
      Real.sin (10 * Real.pi * x 0) * Real.sin (Real.pi * x 1) := rfl

/-- Pointwise evaluation of `manufacturedDtNSol`. -/
@[simp, grind =] theorem manufacturedDtNSol_apply (x : EuclideanSpace ℝ (Fin 2)) :
    manufacturedDtNSol x = Real.exp (5 * x 0) * Real.sin (5 * x 1) +
      Real.sin (10 * Real.pi * x 0) * Real.sin (Real.pi * x 1) := rfl

/-- Closed-form manufactured source `f = poissonAdvectionOp2D manufacturedDtNSol`. -/
def manufacturedDtNSource (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -101 * Real.pi ^ 2 * Real.sin (10 * Real.pi * x 0) * Real.sin (Real.pi * x 1) -
    10 * Real.pi * Real.cos (5 * x 1) * Real.cos (10 * Real.pi * x 0) * Real.sin (Real.pi * x 1) +
    Real.pi * Real.sin (5 * x 1) * Real.sin (10 * Real.pi * x 0) * Real.cos (Real.pi * x 1)

/-- Definitional expansion of `manufacturedDtNSource`. -/
theorem manufacturedDtNSource_def (x : EuclideanSpace ℝ (Fin 2)) :
    manufacturedDtNSource x =
      -101 * Real.pi ^ 2 * Real.sin (10 * Real.pi * x 0) * Real.sin (Real.pi * x 1) -
        10 * Real.pi * Real.cos (5 * x 1) * Real.cos (10 * Real.pi * x 0) *
          Real.sin (Real.pi * x 1) +
        Real.pi * Real.sin (5 * x 1) * Real.sin (10 * Real.pi * x 0) * Real.cos (Real.pi * x 1) :=
  rfl

/-- Pointwise evaluation of `manufacturedDtNSource`. -/
@[simp, grind =] theorem manufacturedDtNSource_apply (x : EuclideanSpace ℝ (Fin 2)) :
    manufacturedDtNSource x =
      -101 * Real.pi ^ 2 * Real.sin (10 * Real.pi * x 0) * Real.sin (Real.pi * x 1) -
        10 * Real.pi * Real.cos (5 * x 1) * Real.cos (10 * Real.pi * x 0) *
          Real.sin (Real.pi * x 1) +
        Real.pi * Real.sin (5 * x 1) * Real.sin (10 * Real.pi * x 0) * Real.cos (Real.pi * x 1) :=
  rfl

private lemma contDiff_exp_mul (c : ℝ) : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.exp (c * t)) :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

private lemma contDiff_sin_mul (c : ℝ) : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.sin (c * t)) :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

private lemma hasDerivAt_real_exp_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t :=
  ((Real.hasDerivAt_exp (c * t)).comp t ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)

private lemma hasDerivAt_real_sin_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (c * s)) (c * Real.cos (c * t)) t :=
  ((Real.hasDerivAt_sin (c * t)).comp t ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)

private lemma deriv_deriv_sin_mul (c t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ Real.sin (c * s))) t = -c ^ 2 * Real.sin (c * t) := by
  have hd1 : deriv (fun s : ℝ ↦ Real.sin (c * s)) = fun s ↦ c * Real.cos (c * s) :=
    funext fun s ↦ (hasDerivAt_real_sin_mul c s).deriv
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.cos (c * s)) (-c * Real.sin (c * t)) t :=
    ((Real.hasDerivAt_cos (c * t)).comp t ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)
  rw [hd1, deriv_const_mul _ hd2.differentiableAt, hd2.deriv]; ring

/-- The manufactured 2D DtN solution `manufacturedDtNSol` is smooth (`C^∞`) on `ℝ^2`. -/
theorem contDiff_manufacturedDtNSol : ContDiff ℝ ∞ manufacturedDtNSol :=
  (((contDiff_exp_mul 5).comp (coordCLM 2 0).contDiff).mul
    ((contDiff_sin_mul 5).comp (coordCLM 2 1).contDiff)).add
    (((contDiff_sin_mul (10 * Real.pi)).comp (coordCLM 2 0).contDiff).mul
      ((contDiff_sin_mul Real.pi).comp (coordCLM 2 1).contDiff))

private lemma hasFDerivAt_manufacturedDtNSol (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt manufacturedDtNSol
      ((Real.exp (5 * x 0) • ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (5 * Real.cos (5 * x 1))).comp (coordCLM 2 1)) +
        Real.sin (5 * x 1) • ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (5 * Real.exp (5 * x 0))).comp (coordCLM 2 0))) +
       (Real.sin (10 * Real.pi * x 0) • ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (Real.pi * Real.cos (Real.pi * x 1))).comp (coordCLM 2 1)) +
        Real.sin (Real.pi * x 1) • ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (10 * Real.pi * Real.cos (10 * Real.pi * x 0))).comp (coordCLM 2 0)))) x :=
  ((hasFDerivAt_coord_comp 0 x (hasDerivAt_real_exp_mul 5 (x 0))).mul
    (hasFDerivAt_coord_comp 1 x (hasDerivAt_real_sin_mul 5 (x 1)))).add
    ((hasFDerivAt_coord_comp 0 x (hasDerivAt_real_sin_mul (10 * Real.pi) (x 0))).mul
      (hasFDerivAt_coord_comp 1 x (hasDerivAt_real_sin_mul Real.pi (x 1))))

/-- Exact `x₁`-partial derivative of `manufacturedDtNSol`. -/
theorem fderiv_manufacturedDtNSol_single_zero (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ manufacturedDtNSol x (EuclideanSpace.single 0 1) =
      5 * Real.exp (5 * x 0) * Real.sin (5 * x 1) +
        10 * Real.pi * Real.cos (10 * Real.pi * x 0) * Real.sin (Real.pi * x 1) := by
  rw [(hasFDerivAt_manufacturedDtNSol x).fderiv]; simp [coordCLM]; ring

/-- Exact `x₂`-partial derivative of `manufacturedDtNSol`. -/
theorem fderiv_manufacturedDtNSol_single_one (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ manufacturedDtNSol x (EuclideanSpace.single 1 1) =
      5 * Real.exp (5 * x 0) * Real.cos (5 * x 1) +
        Real.pi * Real.sin (10 * Real.pi * x 0) * Real.cos (Real.pi * x 1) := by
  rw [(hasFDerivAt_manufacturedDtNSol x).fderiv]; simp [coordCLM]; ring

/-- Exact 2D Laplacian of `manufacturedDtNSol`: `-101 π² sin(10 π x₁) sin(π x₂)`. -/
theorem laplacian_manufacturedDtNSol (x : EuclideanSpace ℝ (Fin 2)) :
    Δ manufacturedDtNSol x =
      -101 * Real.pi ^ 2 * Real.sin (10 * Real.pi * x 0) * Real.sin (Real.pi * x 1) := by
  have h1 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (5 * y 0) * Real.sin (5 * y 1)) :=
    (((contDiff_exp_mul 5).comp (coordCLM 2 0).contDiff).mul
      ((contDiff_sin_mul 5).comp (coordCLM 2 1).contDiff)).of_le (by simp)
  have h2 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (10 * Real.pi * y 0) * Real.sin (Real.pi * y 1)) :=
    (((contDiff_sin_mul (10 * Real.pi)).comp (coordCLM 2 0).contDiff).mul
      ((contDiff_sin_mul Real.pi).comp (coordCLM 2 1).contDiff)).of_le (by simp)
  have hsum : manufacturedDtNSol =
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (5 * y 0) * Real.sin (5 * y 1)) +
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          Real.sin (10 * Real.pi * y 0) * Real.sin (Real.pi * y 1)) := rfl
  have hd_exp : deriv (deriv (fun s : ℝ ↦ Real.exp (5 * s))) (x 0) = 25 * Real.exp (5 * x 0) := by
    have hd1 : deriv (fun s : ℝ ↦ Real.exp (5 * s)) = fun s ↦ 5 * Real.exp (5 * s) :=
      funext fun s ↦ (hasDerivAt_real_exp_mul 5 s).deriv
    have hd2 := hasDerivAt_real_exp_mul 5 (x 0)
    rw [hd1, deriv_const_mul _ hd2.differentiableAt, hd2.deriv]; ring
  rw [hsum, h1.contDiffAt.laplacian_add h2.contDiffAt,
    laplacian_prod2D ((contDiff_exp_mul 5).of_le (by simp))
      ((contDiff_sin_mul 5).of_le (by simp)) x,
    laplacian_prod2D ((contDiff_sin_mul (10 * Real.pi)).of_le (by simp))
      ((contDiff_sin_mul Real.pi).of_le (by simp)) x,
    hd_exp, deriv_deriv_sin_mul 5 (x 1), deriv_deriv_sin_mul (10 * Real.pi) (x 0),
    deriv_deriv_sin_mul Real.pi (x 1)]
  ring

/-- Pointwise PDE residual `poissonAdvectionOp2D manufacturedDtNSol x = manufacturedDtNSource x`. -/
theorem poissonAdvectionOp2D_manufacturedDtNSol_eq (x : EuclideanSpace ℝ (Fin 2)) :
    poissonAdvectionOp2D manufacturedDtNSol x = manufacturedDtNSource x := by
  rw [poissonAdvectionOp2D_apply, laplacian_manufacturedDtNSol,
    fderiv_manufacturedDtNSol_single_zero, fderiv_manufacturedDtNSol_single_one,
    manufacturedDtNSource_apply]
  ring

/-- Uniform ellipticity (`λ = 1, Λ = 1`) of the principal part of `poissonAdvectionOp2D`. -/
theorem uniformlyEllipticOn_poissonAdvectionOp2D :
    TauCeti.PDE.UniformlyEllipticOn (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2)))
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 :=
  TauCeti.PDE.uniformlyEllipticOn_const_one_one (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2)))

/-- The advection vector field `advectionDrift2D` has unit Euclidean norm everywhere. -/
theorem norm_advectionDrift2D (x : EuclideanSpace ℝ (Fin 2)) : ‖advectionDrift2D x‖ = 1 := by
  have hsq : ‖advectionDrift2D x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [advectionDrift2D_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, neg_sq]
    exact Real.cos_sq_add_sin_sq (5 * x 1)
  nlinarith [norm_nonneg (advectionDrift2D x)]

/-- `manufacturedDtNSol` lies in `L²((-1, 1)^2)`. -/
theorem memLp_manufacturedDtNSol :
    MemLp manufacturedDtNSol 2
      (volume.restrict (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
  memLp_two_of_continuous_of_isBounded (isBounded_ball.subset squareDomain2D_subset_ball)
    contDiff_manufacturedDtNSol.continuous

/-- `manufacturedDtNSource` lies in `L²((-1, 1)^2)`. -/
theorem memLp_manufacturedDtNSource :
    MemLp manufacturedDtNSource 2
      (volume.restrict (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hcont : Continuous manufacturedDtNSource := by unfold manufacturedDtNSource; fun_prop
  exact memLp_two_of_continuous_of_isBounded
    (isBounded_ball.subset squareDomain2D_subset_ball) hcont

/-- **Weak-form consistency on `(-1, 1)^2`**: `manufacturedDtNSol` defines `u ∈ H¹((-1, 1)^2)`
agreeing a.e. with `manufacturedDtNSol` and `∇ manufacturedDtNSol` and satisfying the weak
equation against all `v ∈ H¹₀((-1, 1)^2)` and `φ ∈ 𝓓((-1, 1)^2, ℝ)`. -/
theorem exists_w1p_manufacturedDtNSol_weak_eq :
    ∃ u : TauCeti.W1p volume squareDomain2D 2,
      TauCeti.W1p.value u =ᵐ[volume.restrict squareDomain2D] manufacturedDtNSol ∧
      TauCeti.W1p.gradient u =ᵐ[volume.restrict squareDomain2D] ∇ manufacturedDtNSol ∧
      (∀ v : TauCeti.W1p0 volume squareDomain2D 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) advectionDrift2D 0 u
          (v : TauCeti.W1p volume squareDomain2D 2) =
          ∫ x in squareDomain2D, -manufacturedDtNSource x *
            TauCeti.W1p.value (v : TauCeti.W1p volume squareDomain2D 2) x) ∧
      (∀ φ : 𝓓(squareDomain2D, ℝ),
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) advectionDrift2D 0 u
          (TauCeti.W1p.ofTestFunctionₗ volume squareDomain2D 2 φ) =
          ∫ x in squareDomain2D, -manufacturedDtNSource x * φ x) := by
  have hb : Bornology.IsBounded (squareDomain2D : Set (EuclideanSpace ℝ (Fin 2))) :=
    isBounded_ball.subset squareDomain2D_subset_ball
  have hgrad_mem : MemLp (∇ manufacturedDtNSol) 2 (volume.restrict squareDomain2D) :=
    memLp_two_of_continuous_of_isBounded hb
      (contDiff_manufacturedDtNSol.continuous_gradient (by norm_num))
  obtain ⟨u, huv, hug⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (contDiff_manufacturedDtNSol.contDiffOn.of_le (by simp)) memLp_manufacturedDtNSol hgrad_mem
  have hΔ_mem : MemLp (Δ manufacturedDtNSol) 2 (volume.restrict squareDomain2D) :=
    memLp_two_of_continuous_of_isBounded hb
      (contDiff_manufacturedDtNSol.of_le (by simp)).continuous_laplacian
  have hcont_b : Continuous advectionDrift2D := by
    change Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
        ![Real.cos (5 * x 1), -Real.sin (5 * x 1)])
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun i ↦ by
        fin_cases i
        · simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta,
            Matrix.cons_val_zero]
          fun_prop
        · simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, continuous_fun_neg_iff]
          fun_prop)
  have hcoeff1 : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦
      TauCeti.PDE.energyIntegrand (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
      ⊤ (volume.restrict squareDomain2D) :=
    TauCeti.PDE.memLp_energyIntegrand_of_continuousOn hb.isCompact_closure
      continuousOn_const continuousOn_const continuousOn_const
  have hweak0 : ∀ v : TauCeti.W1p0 volume squareDomain2D 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) advectionDrift2D 0 u
        (v : TauCeti.W1p volume squareDomain2D 2) =
        ∫ x in squareDomain2D, -manufacturedDtNSource x *
          TauCeti.W1p.value (v : TauCeti.W1p volume squareDomain2D 2) x := by
    intro v
    set vw : TauCeti.W1p volume squareDomain2D 2 := (v : TauCeti.W1p volume squareDomain2D 2)
    have hint1 := TauCeti.PDE.integrable_energyIntegrand_jetField hcoeff1 u vw
    have hdrift_mem : MemLp (fun x ↦ ⟪advectionDrift2D x, TauCeti.W1p.gradient u x⟫_ℝ) 2
        (volume.restrict squareDomain2D) :=
      (Lp.memLp (TauCeti.W1p.gradient u)).norm.mono'
        (hcont_b.aestronglyMeasurable.inner
          (Lp.memLp (TauCeti.W1p.gradient u)).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm (advectionDrift2D x) _).trans
            (by rw [norm_advectionDrift2D, one_mul]))
    have hint_drift : Integrable (fun x ↦
        ⟪advectionDrift2D x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value vw x)
        (volume.restrict squareDomain2D) :=
      hdrift_mem.integrable_mul (Lp.memLp (TauCeti.W1p.value vw))
    have hsplit : TauCeti.PDE.energyFormH1 (fun _ ↦ 1) advectionDrift2D 0 u vw =
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 u vw +
          ∫ x in squareDomain2D,
            ⟪advectionDrift2D x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value vw x := by
      have hsub_eq : (fun x ↦ TauCeti.PDE.energyIntegrand (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (advectionDrift2D x) (0 : ℝ) (TauCeti.PDE.jetField u x) (TauCeti.PDE.jetField vw x)) =
          fun x ↦ TauCeti.PDE.energyIntegrand (1 : Matrix (Fin 2) (Fin 2) ℝ)
            (0 : EuclideanSpace ℝ (Fin 2)) (0 : ℝ)
            (TauCeti.PDE.jetField u x) (TauCeti.PDE.jetField vw x) +
            ⟪advectionDrift2D x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value vw x := by
        ext x
        simp [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.driftForm_apply,
          TauCeti.PDE.massForm_apply]
      rw [TauCeti.PDE.energyFormH1_def, TauCeti.PDE.energyFormH1_def]
      simp only [Pi.zero_apply]
      rw [hsub_eq, integral_add hint1 hint_drift]
    have hgreen := TauCeti.PDE.energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
      (contDiff_manufacturedDtNSol.contDiffOn.of_le (by simp)) huv hΔ_mem v
    have hint_lap : Integrable (fun x ↦ -Δ manufacturedDtNSol x * TauCeti.W1p.value vw x)
        (volume.restrict squareDomain2D) :=
      hΔ_mem.neg.integrable_mul (Lp.memLp (TauCeti.W1p.value vw))
    rw [hsplit, hgreen, ← integral_add hint_lap hint_drift]
    refine integral_congr_ae ?_
    filter_upwards [hug] with x hxg
    have h0 : ∇ manufacturedDtNSol x 0 =
        fderiv ℝ manufacturedDtNSol x (EuclideanSpace.single 0 1) := by
      rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp
    have h1 : ∇ manufacturedDtNSol x 1 =
        fderiv ℝ manufacturedDtNSol x (EuclideanSpace.single 1 1) := by
      rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp
    have hinner : ⟪advectionDrift2D x, TauCeti.W1p.gradient u x⟫_ℝ =
        Real.cos (5 * x 1) * fderiv ℝ manufacturedDtNSol x (EuclideanSpace.single 0 1) -
          Real.sin (5 * x 1) * fderiv ℝ manufacturedDtNSol x (EuclideanSpace.single 1 1) := by
      rw [hxg, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [advectionDrift2D_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        RCLike.inner_apply, conj_trivial]
      change ∇ manufacturedDtNSol x 0 * Real.cos (5 * x 1) +
        ∇ manufacturedDtNSol x 1 * -Real.sin (5 * x 1) = _
      rw [h0, h1]; ring
    rw [hinner, ← poissonAdvectionOp2D_manufacturedDtNSol_eq x, poissonAdvectionOp2D_apply]
    ring
  refine ⟨u, huv, hug, hweak0, fun φ ↦ ?_⟩
  have hφ := hweak0 ⟨_, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  refine hφ.trans (integral_congr_ae ?_)
  filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (p := 2) φ] with x hx
  rw [hx]

end Poisson2D

/-! ### 4. 2D Inhomogeneous Helmholtz Robin Problem -/

section Helmholtz2D

/-- Variable Helmholtz potential `q(x) = 1 + exp(-50 ‖x‖^2)` on `ℝ^2`. -/
def helmholtzPotential2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 + Real.exp (-50 * ‖x‖ ^ 2)

/-- Definitional expansion of `helmholtzPotential2D`. -/
theorem helmholtzPotential2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzPotential2D x = 1 + Real.exp (-50 * ‖x‖ ^ 2) := rfl

/-- Pointwise evaluation of `helmholtzPotential2D`. -/
@[simp, grind =] theorem helmholtzPotential2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzPotential2D x = 1 + Real.exp (-50 * ‖x‖ ^ 2) := rfl

/-- 2D variable-potential Helmholtz operator `H u(x) = Δ u(x) + (1 + exp(-50 ‖x‖^2)) u(x)`. -/
def helmholtzBumpOp2D (u : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Δ u x + (helmholtzPotential2D x : ℂ) * u x

/-- Definitional expansion of `helmholtzBumpOp2D`. -/
theorem helmholtzBumpOp2D_def (u : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzBumpOp2D u x = Δ u x + (helmholtzPotential2D x : ℂ) * u x := rfl

/-- Pointwise evaluation of `helmholtzBumpOp2D`. -/
@[simp, grind =] theorem helmholtzBumpOp2D_apply (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzBumpOp2D u x = Δ u x + (helmholtzPotential2D x : ℂ) * u x := rfl

/-- Exact manufactured complex solution `u(x₁, x₂) = exp(20 i x₁) + exp(30 i x₂)`. -/
def manufacturedItISol (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (20 * Complex.I * (x 0 : ℂ)) + Complex.exp (30 * Complex.I * (x 1 : ℂ))

/-- Definitional expansion of `manufacturedItISol`. -/
theorem manufacturedItISol_def (x : EuclideanSpace ℝ (Fin 2)) : manufacturedItISol x =
    Complex.exp (20 * Complex.I * (x 0 : ℂ)) + Complex.exp (30 * Complex.I * (x 1 : ℂ)) := rfl

/-- Pointwise evaluation of `manufacturedItISol`. -/
@[simp, grind =] theorem manufacturedItISol_apply (x : EuclideanSpace ℝ (Fin 2)) :
    manufacturedItISol x =
      Complex.exp (20 * Complex.I * (x 0 : ℂ)) + Complex.exp (30 * Complex.I * (x 1 : ℂ)) := rfl

/-- Closed-form manufactured Helmholtz source `f = helmholtzBumpOp2D manufacturedItISol`. -/
def manufacturedItISource (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (-399 + (Real.exp (-50 * ‖x‖ ^ 2) : ℂ)) * Complex.exp (20 * Complex.I * (x 0 : ℂ)) +
    (-899 + (Real.exp (-50 * ‖x‖ ^ 2) : ℂ)) * Complex.exp (30 * Complex.I * (x 1 : ℂ))

/-- Definitional expansion of `manufacturedItISource`. -/
theorem manufacturedItISource_def (x : EuclideanSpace ℝ (Fin 2)) :
    manufacturedItISource x =
      (-399 + (Real.exp (-50 * ‖x‖ ^ 2) : ℂ)) * Complex.exp (20 * Complex.I * (x 0 : ℂ)) +
        (-899 + (Real.exp (-50 * ‖x‖ ^ 2) : ℂ)) * Complex.exp (30 * Complex.I * (x 1 : ℂ)) := rfl

/-- Pointwise evaluation of `manufacturedItISource`. -/
@[simp, grind =] theorem manufacturedItISource_apply (x : EuclideanSpace ℝ (Fin 2)) :
    manufacturedItISource x =
      (-399 + (Real.exp (-50 * ‖x‖ ^ 2) : ℂ)) * Complex.exp (20 * Complex.I * (x 0 : ℂ)) +
        (-899 + (Real.exp (-50 * ‖x‖ ^ 2) : ℂ)) * Complex.exp (30 * Complex.I * (x 1 : ℂ)) := rfl

/-- Robin boundary trace `∂_n u(x) + i u(x)` along outward normal `n : ℝ^2`. -/
def robinTrace2D (u : EuclideanSpace ℝ (Fin 2) → ℂ) (n x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  fderiv ℝ u x n + Complex.I * u x

/-- Definitional expansion of `robinTrace2D`. -/
theorem robinTrace2D_def (u : EuclideanSpace ℝ (Fin 2) → ℂ) (n x : EuclideanSpace ℝ (Fin 2)) :
    robinTrace2D u n x = fderiv ℝ u x n + Complex.I * u x := rfl

/-- Pointwise evaluation of `robinTrace2D`. -/
@[simp, grind =] theorem robinTrace2D_apply (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (n x : EuclideanSpace ℝ (Fin 2)) :
    robinTrace2D u n x = fderiv ℝ u x n + Complex.I * u x := rfl

private lemma contDiff_complex_exp_freq (freq : ℂ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ Complex.exp (freq * (t : ℂ))) :=
  ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp
    ((contDiff_const (c := freq)).mul Complex.ofRealCLM.contDiff)

private lemma hasDerivAt_complex_exp_freq (freq : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (freq * (s : ℂ)))
      (freq * Complex.exp (freq * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ freq * (s : ℂ)) (0 * (t : ℂ) + freq * 1) t :=
    (hasDerivAt_const t freq).mul (Complex.ofRealCLM.hasDerivAt (x := t))
  exact ((Complex.hasDerivAt_exp (freq * (t : ℂ))).comp t h1).congr_deriv (by ring)

private lemma deriv_deriv_complex_exp_freq (freq : ℂ) (t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ Complex.exp (freq * (s : ℂ)))) t =
      freq ^ 2 * Complex.exp (freq * (t : ℂ)) := by
  have hd1 : deriv (fun s : ℝ ↦ Complex.exp (freq * (s : ℂ))) =
      fun s : ℝ ↦ freq * Complex.exp (freq * (s : ℂ)) :=
    funext fun s ↦ (hasDerivAt_complex_exp_freq freq s).deriv
  have hd2 := hasDerivAt_complex_exp_freq freq t
  rw [hd1, deriv_const_mul _ hd2.differentiableAt, hd2.deriv]; ring

/-- The manufactured 2D Helmholtz solution `manufacturedItISol` is smooth (`C^∞`). -/
theorem contDiff_manufacturedItISol : ContDiff ℝ ∞ manufacturedItISol :=
  ((contDiff_complex_exp_freq (20 * Complex.I)).comp (coordCLM 2 0).contDiff).add
    ((contDiff_complex_exp_freq (30 * Complex.I)).comp (coordCLM 2 1).contDiff)

private lemma hasFDerivAt_manufacturedItISol (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt manufacturedItISol
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (20 * Complex.I * Complex.exp (20 * Complex.I * (x 0 : ℂ)))).comp (coordCLM 2 0) +
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (30 * Complex.I * Complex.exp (30 * Complex.I * (x 1 : ℂ)))).comp (coordCLM 2 1)) x :=
  (hasFDerivAt_coord_comp 0 x (hasDerivAt_complex_exp_freq (20 * Complex.I) (x 0))).add
    (hasFDerivAt_coord_comp 1 x (hasDerivAt_complex_exp_freq (30 * Complex.I) (x 1)))

/-- Exact `x₁`-partial derivative of `manufacturedItISol`. -/
theorem fderiv_manufacturedItISol_single_zero (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ manufacturedItISol x (EuclideanSpace.single 0 1) =
      20 * Complex.I * Complex.exp (20 * Complex.I * (x 0 : ℂ)) := by
  rw [(hasFDerivAt_manufacturedItISol x).fderiv]; simp [coordCLM]

/-- Exact `x₂`-partial derivative of `manufacturedItISol`. -/
theorem fderiv_manufacturedItISol_single_one (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ manufacturedItISol x (EuclideanSpace.single 1 1) =
      30 * Complex.I * Complex.exp (30 * Complex.I * (x 1 : ℂ)) := by
  rw [(hasFDerivAt_manufacturedItISol x).fderiv]; simp [coordCLM]

/-- Exact 2D Laplacian of `manufacturedItISol`: `-400 exp(20 i x₁) - 900 exp(30 i x₂)`. -/
theorem laplacian_manufacturedItISol (x : EuclideanSpace ℝ (Fin 2)) :
    Δ manufacturedItISol x =
      -400 * Complex.exp (20 * Complex.I * (x 0 : ℂ)) -
        900 * Complex.exp (30 * Complex.I * (x 1 : ℂ)) := by
  have h0 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (20 * Complex.I * (y 0 : ℂ))) :=
    ((contDiff_complex_exp_freq (20 * Complex.I)).comp (coordCLM 2 0).contDiff).of_le (by simp)
  have h1 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (30 * Complex.I * (y 1 : ℂ))) :=
    ((contDiff_complex_exp_freq (30 * Complex.I)).comp (coordCLM 2 1).contDiff).of_le (by simp)
  have hsum : manufacturedItISol =
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (20 * Complex.I * (y 0 : ℂ))) +
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (30 * Complex.I * (y 1 : ℂ))) := rfl
  rw [hsum, h0.contDiffAt.laplacian_add h1.contDiffAt,
    laplacian_coord_comp 0 ((contDiff_complex_exp_freq (20 * Complex.I)).of_le (by simp)) x,
    laplacian_coord_comp 1 ((contDiff_complex_exp_freq (30 * Complex.I)).of_le (by simp)) x,
    deriv_deriv_complex_exp_freq (20 * Complex.I) (x 0),
    deriv_deriv_complex_exp_freq (30 * Complex.I) (x 1)]
  have h20 : (20 * Complex.I) ^ 2 = -400 := by
    linear_combination 400 * Complex.I_mul_I
  have h30 : (30 * Complex.I) ^ 2 = -900 := by
    linear_combination 900 * Complex.I_mul_I
  rw [h20, h30]; ring

/-- Pointwise Helmholtz PDE identity
`helmholtzBumpOp2D manufacturedItISol x = manufacturedItISource x`. -/
theorem helmholtzBumpOp2D_manufacturedItISol_eq (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzBumpOp2D manufacturedItISol x = manufacturedItISource x := by
  rw [helmholtzBumpOp2D_apply, helmholtzPotential2D_apply, laplacian_manufacturedItISol,
    manufacturedItISol_apply, manufacturedItISource_apply]
  push_cast; ring

/-- Exact Robin boundary trace on `x₁ = 1`: `21 i exp(20 i) + i exp(30 i x₂)`. -/
theorem robinTrace2D_manufacturedItISol_right {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = 1) :
    robinTrace2D manufacturedItISol (EuclideanSpace.single 0 1) x =
      21 * Complex.I * Complex.exp (20 * Complex.I) +
        Complex.I * Complex.exp (30 * Complex.I * (x 1 : ℂ)) := by
  rw [robinTrace2D_apply, fderiv_manufacturedItISol_single_zero, manufacturedItISol_apply, hx]
  simp only [Complex.ofReal_one, mul_one]; ring

/-- Exact Robin boundary trace on `x₁ = -1`: `-19 i exp(-20 i) + i exp(30 i x₂)`. -/
theorem robinTrace2D_manufacturedItISol_left {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = -1) :
    robinTrace2D manufacturedItISol (-EuclideanSpace.single 0 1) x =
      -19 * Complex.I * Complex.exp (-20 * Complex.I) +
        Complex.I * Complex.exp (30 * Complex.I * (x 1 : ℂ)) := by
  rw [robinTrace2D_apply, map_neg, fderiv_manufacturedItISol_single_zero,
    manufacturedItISol_apply, hx]
  simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one]; ring

/-- Exact Robin boundary trace on `x₂ = 1`: `i exp(20 i x₁) + 31 i exp(30 i)`. -/
theorem robinTrace2D_manufacturedItISol_top {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 1) :
    robinTrace2D manufacturedItISol (EuclideanSpace.single 1 1) x =
      Complex.I * Complex.exp (20 * Complex.I * (x 0 : ℂ)) +
        31 * Complex.I * Complex.exp (30 * Complex.I) := by
  rw [robinTrace2D_apply, fderiv_manufacturedItISol_single_one, manufacturedItISol_apply, hx]
  simp only [Complex.ofReal_one, mul_one]; ring

/-- Exact Robin boundary trace on `x₂ = -1`: `i exp(20 i x₁) - 29 i exp(-30 i)`. -/
theorem robinTrace2D_manufacturedItISol_bottom {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = -1) :
    robinTrace2D manufacturedItISol (-EuclideanSpace.single 1 1) x =
      Complex.I * Complex.exp (20 * Complex.I * (x 0 : ℂ)) -
        29 * Complex.I * Complex.exp (-30 * Complex.I) := by
  rw [robinTrace2D_apply, map_neg, fderiv_manufacturedItISol_single_one,
    manufacturedItISol_apply, hx]
  simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one]; ring

end Helmholtz2D

end Papers.arxiv_2503_17535

end
