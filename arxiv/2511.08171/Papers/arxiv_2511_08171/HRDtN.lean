module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bangti Jin, Fengru Wang, Jun Zou, "A Stable
   Iterative Direct Sampling Method for Elliptic Inverse Problems with Partial Cauchy Data",
   arXiv:2511.08171, https://arxiv.org/abs/2511.08171. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08171.ProblemSetup
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Heterogeneously Regularized Dirichlet-to-Neumann Map and Adjoint Implementation

Formalizes Sections 4.2 and 5 (adjoint realization) of Jin, Wang, and Zou (`arXiv:2511.08171v1`)
on the heterogeneously regularized Dirichlet-to-Neumann (HR-DtN) map `Λ_{α,D}(𝒜)`, its mixed
variational well-posedness and stability, the HR-DtN lifting operator `ℋ_D[u]^*`, its Gramian
`𝒢_D[u]`, and the two-problem realization via an adjoint HR-DtN system.

## Main declarations

* `Papers.«arxiv-2511.08171».hrRegWeight`, `Papers.«arxiv-2511.08171».hrSqrtWeight`,
  `Papers.«arxiv-2511.08171».hrInvSqrtWeight`, `Papers.«arxiv-2511.08171».hrWeightMul`,
  `Papers.«arxiv-2511.08171».hrSqrtMul`, `Papers.«arxiv-2511.08171».hrInvSqrtMul`:
  heterogeneous boundary weights on `L^∞(∂Ω, σ_∂)` and symmetric multiplication operators on
  `L²(∂Ω, σ_∂)`.
* `Papers.«arxiv-2511.08171».IsHRDtNSolution`, `Papers.«arxiv-2511.08171».HRProductSpace`,
  `Papers.«arxiv-2511.08171».hrMixedForm`, `Papers.«arxiv-2511.08171».hrMixedRHS`,
  `Papers.«arxiv-2511.08171».hrdtnState`, `Papers.«arxiv-2511.08171».hrdtnMap`,
  `Papers.«arxiv-2511.08171».lemma1`: mixed variational formulation of the HR-DtN system,
  Lax–Milgram well-posedness, and weighted stability estimate.
* `Papers.«arxiv-2511.08171».hrAdjointLift`, `Papers.«arxiv-2511.08171».hrGramian`,
  `Papers.«arxiv-2511.08171».IsHRDtNAdjointSolution`,
  `Papers.«arxiv-2511.08171».hrdtnAdjointState`, `Papers.«arxiv-2511.08171».hrdtnAdjointDual`,
  `Papers.«arxiv-2511.08171».lemma2`: HR-DtN lifting operator, symmetric nonnegative Gramian,
  adjoint HR-DtN problem, and realization of `ℋ_D[u]^*` via two elliptic problems.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.08171v1`) Section 4.2
(`subsec:hrdm`) and Section 5 (`sec:IMP`, `lemma1`, `lemma2`, equations `eqn12`, `eqn32`,
`eqn27`, `eqn28`, `eqn29`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_08171

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

/-! ### Section 1: Heterogeneous Boundary Weights and Multiplication Operators -/

section HeterogeneousWeights

variable {d : ℕ}

/-- Piecewise-constant heterogeneous boundary regularization weight
`α_D = α_d χ_{Γ_D} + α_n χ_{Γ_N}` in `L^∞(∂Ω, σ_∂)`. -/
def hrRegWeight (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (αd αn : ℝ) : Lp ℝ ∞ (SurfaceMeasure Ω) :=
  αd • TauCeti.linftyIndicator (SurfaceMeasure Ω) ΓD hΓD +
    αn • TauCeti.linftyIndicator (SurfaceMeasure Ω) ΓDᶜ hΓD.compl

/-- Definitional unfolding of `hrRegWeight`. -/
theorem hrRegWeight_def (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (αd αn : ℝ) :
    hrRegWeight Ω ΓD hΓD αd αn =
      αd • TauCeti.linftyIndicator (SurfaceMeasure Ω) ΓD hΓD +
        αn • TauCeti.linftyIndicator (SurfaceMeasure Ω) ΓDᶜ hΓD.compl := rfl

/-- Almost-everywhere evaluation of `hrRegWeight`. -/
theorem coeFn_hrRegWeight (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (αd αn : ℝ) :
    (hrRegWeight Ω ΓD hΓD αd αn : Euclid d → ℝ) =ᵐ[SurfaceMeasure Ω]
      fun x ↦ ΓD.indicator (fun _ ↦ αd) x + ΓDᶜ.indicator (fun _ ↦ αn) x := by
  classical
  rw [hrRegWeight_def]
  filter_upwards [
    Lp.coeFn_add
      (αd • TauCeti.linftyIndicator (SurfaceMeasure Ω) ΓD hΓD)
      (αn • TauCeti.linftyIndicator (SurfaceMeasure Ω) ΓDᶜ hΓD.compl),
    Lp.coeFn_smul αd (TauCeti.linftyIndicator (SurfaceMeasure Ω) ΓD hΓD),
    Lp.coeFn_smul αn (TauCeti.linftyIndicator (SurfaceMeasure Ω) ΓDᶜ hΓD.compl),
    TauCeti.coeFn_linftyIndicator (μ := SurfaceMeasure Ω) hΓD,
    TauCeti.coeFn_linftyIndicator (μ := SurfaceMeasure Ω) hΓD.compl]
    with x hadd hsd hsn hindD hindN
  rw [hadd, Pi.add_apply, hsd, hsn, Pi.smul_apply, Pi.smul_apply, hindD, hindN,
    smul_eq_mul, smul_eq_mul]
  by_cases hx : x ∈ ΓD <;> simp [hx]

/-- Square-root boundary regularization weight `√α_d χ_{Γ_D} + √α_n χ_{Γ_N}` in `L^∞(∂Ω)`. -/
def hrSqrtWeight (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (αd αn : ℝ) : Lp ℝ ∞ (SurfaceMeasure Ω) :=
  hrRegWeight Ω ΓD hΓD √αd √αn

/-- Definitional unfolding of `hrSqrtWeight`. -/
theorem hrSqrtWeight_def (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (αd αn : ℝ) :
    hrSqrtWeight Ω ΓD hΓD αd αn = hrRegWeight Ω ΓD hΓD √αd √αn := rfl

/-- Almost-everywhere evaluation of `hrSqrtWeight`. -/
theorem coeFn_hrSqrtWeight (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (αd αn : ℝ) :
    (hrSqrtWeight Ω ΓD hΓD αd αn : Euclid d → ℝ) =ᵐ[SurfaceMeasure Ω]
      fun x ↦ ΓD.indicator (fun _ ↦ √αd) x + ΓDᶜ.indicator (fun _ ↦ √αn) x :=
  coeFn_hrRegWeight Ω ΓD hΓD √αd √αn

/-- Inverse square-root boundary weight `(√α_d)⁻¹ χ_{Γ_D} + (√α_n)⁻¹ χ_{Γ_N}` in `L^∞(∂Ω)`. -/
def hrInvSqrtWeight (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (αd αn : ℝ) : Lp ℝ ∞ (SurfaceMeasure Ω) :=
  hrRegWeight Ω ΓD hΓD (√αd)⁻¹ (√αn)⁻¹

/-- Definitional unfolding of `hrInvSqrtWeight`. -/
theorem hrInvSqrtWeight_def (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (αd αn : ℝ) :
    hrInvSqrtWeight Ω ΓD hΓD αd αn = hrRegWeight Ω ΓD hΓD (√αd)⁻¹ (√αn)⁻¹ := rfl

/-- Almost-everywhere evaluation of `hrInvSqrtWeight`. -/
theorem coeFn_hrInvSqrtWeight (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) (αd αn : ℝ) :
    (hrInvSqrtWeight Ω ΓD hΓD αd αn : Euclid d → ℝ) =ᵐ[SurfaceMeasure Ω]
      fun x ↦ ΓD.indicator (fun _ ↦ (√αd)⁻¹) x + ΓDᶜ.indicator (fun _ ↦ (√αn)⁻¹) x :=
  coeFn_hrRegWeight Ω ΓD hΓD (√αd)⁻¹ (√αn)⁻¹

/-- Pointwise multiplication operator `q ↦ α_D q` on `L²(∂Ω, σ_∂)`. -/
def hrWeightMul (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (αd αn : ℝ) : BoundaryL2 Ω →L[ℝ] BoundaryL2 Ω :=
  linftyMulL2 (SurfaceMeasure Ω) (hrRegWeight Ω ΓD hΓD αd αn)

/-- Definitional unfolding of `hrWeightMul`. -/
theorem hrWeightMul_def (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (αd αn : ℝ) :
    hrWeightMul Ω ΓD hΓD αd αn =
      linftyMulL2 (SurfaceMeasure Ω) (hrRegWeight Ω ΓD hΓD αd αn) := rfl

/-- Decomposition of `hrWeightMul` via complementary partial-boundary projections. -/
@[simp, grind =]
theorem hrWeightMul_apply (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (αd αn : ℝ) (q : BoundaryL2 Ω) :
    hrWeightMul Ω ΓD hΓD αd αn q =
      αd • boundaryIndicatorMulL Ω ΓD hΓD q +
        αn • boundaryIndicatorMulL Ω ΓDᶜ hΓD.compl q := by
  rw [hrWeightMul_def, hrRegWeight_def, map_add, map_smul, map_smul, add_apply, smul_apply,
    smul_apply, boundaryIndicatorMulL_def, boundaryIndicatorMulL_def]

/-- Almost-everywhere evaluation of `hrWeightMul`. -/
theorem coeFn_hrWeightMul (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (αd αn : ℝ) (q : BoundaryL2 Ω) :
    (hrWeightMul Ω ΓD hΓD αd αn q : Euclid d → ℝ) =ᵐ[SurfaceMeasure Ω]
      fun x ↦ (ΓD.indicator (fun _ ↦ αd) x + ΓDᶜ.indicator (fun _ ↦ αn) x) * q x := by
  rw [hrWeightMul_def]
  filter_upwards [coeFn_linftyMulL2 (SurfaceMeasure Ω) (hrRegWeight Ω ΓD hΓD αd αn) q,
    coeFn_hrRegWeight Ω ΓD hΓD αd αn] with x hmul hw
  rw [hmul, hw]

/-- Pointwise multiplication operator `q ↦ √α_D q` on `L²(∂Ω, σ_∂)`. -/
def hrSqrtMul (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (αd αn : ℝ) : BoundaryL2 Ω →L[ℝ] BoundaryL2 Ω :=
  linftyMulL2 (SurfaceMeasure Ω) (hrSqrtWeight Ω ΓD hΓD αd αn)

/-- Definitional unfolding of `hrSqrtMul`. -/
theorem hrSqrtMul_def (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (αd αn : ℝ) :
    hrSqrtMul Ω ΓD hΓD αd αn =
      linftyMulL2 (SurfaceMeasure Ω) (hrSqrtWeight Ω ΓD hΓD αd αn) := rfl

/-- Decomposition of `hrSqrtMul` via complementary partial-boundary projections. -/
@[simp, grind =]
theorem hrSqrtMul_apply (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (αd αn : ℝ) (q : BoundaryL2 Ω) :
    hrSqrtMul Ω ΓD hΓD αd αn q =
      √αd • boundaryIndicatorMulL Ω ΓD hΓD q +
        √αn • boundaryIndicatorMulL Ω ΓDᶜ hΓD.compl q := by
  rw [hrSqrtMul_def, hrSqrtWeight_def, ← hrWeightMul_def, hrWeightMul_apply]

/-- Almost-everywhere evaluation of `hrSqrtMul`. -/
theorem coeFn_hrSqrtMul (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (αd αn : ℝ) (q : BoundaryL2 Ω) :
    (hrSqrtMul Ω ΓD hΓD αd αn q : Euclid d → ℝ) =ᵐ[SurfaceMeasure Ω]
      fun x ↦ (ΓD.indicator (fun _ ↦ √αd) x + ΓDᶜ.indicator (fun _ ↦ √αn) x) * q x := by
  rw [hrSqrtMul_def, hrSqrtWeight_def, ← hrWeightMul_def]
  exact coeFn_hrWeightMul Ω ΓD hΓD √αd √αn q

/-- Pointwise multiplication operator `q ↦ α_D^{-1/2} q` on `L²(∂Ω, σ_∂)`. -/
def hrInvSqrtMul (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (αd αn : ℝ) : BoundaryL2 Ω →L[ℝ] BoundaryL2 Ω :=
  linftyMulL2 (SurfaceMeasure Ω) (hrInvSqrtWeight Ω ΓD hΓD αd αn)

/-- Definitional unfolding of `hrInvSqrtMul`. -/
theorem hrInvSqrtMul_def (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (αd αn : ℝ) :
    hrInvSqrtMul Ω ΓD hΓD αd αn =
      linftyMulL2 (SurfaceMeasure Ω) (hrInvSqrtWeight Ω ΓD hΓD αd αn) := rfl

/-- Decomposition of `hrInvSqrtMul` via complementary partial-boundary projections. -/
@[simp, grind =]
theorem hrInvSqrtMul_apply (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (αd αn : ℝ) (q : BoundaryL2 Ω) :
    hrInvSqrtMul Ω ΓD hΓD αd αn q =
      (√αd)⁻¹ • boundaryIndicatorMulL Ω ΓD hΓD q +
        (√αn)⁻¹ • boundaryIndicatorMulL Ω ΓDᶜ hΓD.compl q := by
  rw [hrInvSqrtMul_def, hrInvSqrtWeight_def, ← hrWeightMul_def, hrWeightMul_apply]

/-- Almost-everywhere evaluation of `hrInvSqrtMul`. -/
theorem coeFn_hrInvSqrtMul (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    (αd αn : ℝ) (q : BoundaryL2 Ω) :
    (hrInvSqrtMul Ω ΓD hΓD αd αn q : Euclid d → ℝ) =ᵐ[SurfaceMeasure Ω]
      fun x ↦ (ΓD.indicator (fun _ ↦ (√αd)⁻¹) x + ΓDᶜ.indicator (fun _ ↦ (√αn)⁻¹) x) * q x := by
  rw [hrInvSqrtMul_def, hrInvSqrtWeight_def, ← hrWeightMul_def]
  exact coeFn_hrWeightMul Ω ΓD hΓD (√αd)⁻¹ (√αn)⁻¹ q

/-- Symmetry of `hrWeightMul` in `L²(∂Ω, σ_∂)`. -/
theorem inner_hrWeightMul_left (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) (αd αn : ℝ) (p q : BoundaryL2 Ω) :
    ⟪hrWeightMul Ω ΓD hΓD αd αn p, q⟫_ℝ = ⟪p, hrWeightMul Ω ΓD hΓD αd αn q⟫_ℝ :=
  inner_linftyMulL2_left (SurfaceMeasure Ω) _ p q

/-- Symmetry of `hrSqrtMul` in `L²(∂Ω, σ_∂)`. -/
theorem inner_hrSqrtMul_left (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) (αd αn : ℝ) (p q : BoundaryL2 Ω) :
    ⟪hrSqrtMul Ω ΓD hΓD αd αn p, q⟫_ℝ = ⟪p, hrSqrtMul Ω ΓD hΓD αd αn q⟫_ℝ :=
  inner_linftyMulL2_left (SurfaceMeasure Ω) _ p q

/-- Symmetry of `hrInvSqrtMul` in `L²(∂Ω, σ_∂)`. -/
theorem inner_hrInvSqrtMul_left (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) (αd αn : ℝ) (p q : BoundaryL2 Ω) :
    ⟪hrInvSqrtMul Ω ΓD hΓD αd αn p, q⟫_ℝ = ⟪p, hrInvSqrtMul Ω ΓD hΓD αd αn q⟫_ℝ :=
  inner_linftyMulL2_left (SurfaceMeasure Ω) _ p q

private lemma boundaryIndicatorMulL_compl_apply_self (Ω : Opens (Euclid d))
    (Γ : Set (Euclid d)) (hΓ : MeasurableSet Γ) (q : BoundaryL2 Ω) :
    boundaryIndicatorMulL Ω Γᶜ hΓ.compl (boundaryIndicatorMulL Ω Γ hΓ q) = 0 := by
  classical
  refine Lp.ext ?_
  filter_upwards [coeFn_boundaryIndicatorMulL Ω Γᶜ hΓ.compl (boundaryIndicatorMulL Ω Γ hΓ q),
    coeFn_boundaryIndicatorMulL Ω Γ hΓ q, Lp.coeFn_zero ℝ 2 (SurfaceMeasure Ω)] with x h1 h2 h0
  rw [h1, h0, Pi.zero_apply]
  by_cases hx : x ∈ Γ <;> simp [hx, h2]

private lemma hrWeightMul_comp_hrWeightMul (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) (αd₁ αn₁ αd₂ αn₂ : ℝ) (q : BoundaryL2 Ω) :
    hrWeightMul Ω ΓD hΓD αd₁ αn₁ (hrWeightMul Ω ΓD hΓD αd₂ αn₂ q) =
      hrWeightMul Ω ΓD hΓD (αd₁ * αd₂) (αn₁ * αn₂) q := by
  simp only [hrWeightMul_apply, map_add, map_smul,
    boundaryIndicatorMulL_idempotent, boundaryIndicatorMulL_compl_self,
    boundaryIndicatorMulL_compl_apply_self, smul_zero, add_zero, zero_add, smul_smul,
    mul_comm αd₂ αd₁, mul_comm αn₂ αn₁]

/-- Applying `hrSqrtMul` twice yields `hrWeightMul` when `0 ≤ αd` and `0 ≤ αn`. -/
theorem hrSqrtMul_hrSqrtMul (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) {αd αn : ℝ} (hαd : 0 ≤ αd) (hαn : 0 ≤ αn) (q : BoundaryL2 Ω) :
    hrSqrtMul Ω ΓD hΓD αd αn (hrSqrtMul Ω ΓD hΓD αd αn q) =
      hrWeightMul Ω ΓD hΓD αd αn q := by
  simp only [hrSqrtMul_def, hrSqrtWeight_def, ← hrWeightMul_def]
  rw [hrWeightMul_comp_hrWeightMul, Real.mul_self_sqrt hαd, Real.mul_self_sqrt hαn]

/-- Left-inverse identity `hrSqrtMul (hrInvSqrtMul q) = q` for positive weights. -/
theorem hrSqrtMul_hrInvSqrtMul (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (q : BoundaryL2 Ω) :
    hrSqrtMul Ω ΓD hΓD αd αn (hrInvSqrtMul Ω ΓD hΓD αd αn q) = q := by
  simp only [hrSqrtMul_def, hrSqrtWeight_def, hrInvSqrtMul_def, hrInvSqrtWeight_def,
    ← hrWeightMul_def]
  rw [hrWeightMul_comp_hrWeightMul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hαd).ne', mul_inv_cancel₀ (Real.sqrt_pos.mpr hαn).ne',
    hrWeightMul_apply, one_smul, one_smul, boundaryIndicatorMulL_add_compl]

/-- Right-inverse identity `hrInvSqrtMul (hrSqrtMul q) = q` for positive weights. -/
theorem hrInvSqrtMul_hrSqrtMul (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (q : BoundaryL2 Ω) :
    hrInvSqrtMul Ω ΓD hΓD αd αn (hrSqrtMul Ω ΓD hΓD αd αn q) = q := by
  simp only [hrInvSqrtMul_def, hrInvSqrtWeight_def, hrSqrtMul_def, hrSqrtWeight_def,
    ← hrWeightMul_def]
  rw [hrWeightMul_comp_hrWeightMul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hαd).ne', inv_mul_cancel₀ (Real.sqrt_pos.mpr hαn).ne',
    hrWeightMul_apply, one_smul, one_smul, boundaryIndicatorMulL_add_compl]

private lemma inner_boundaryIndicatorMulL_self (Ω : Opens (Euclid d)) (Γ : Set (Euclid d))
    (hΓ : MeasurableSet Γ) (p : BoundaryL2 Ω) :
    ⟪boundaryIndicatorMulL Ω Γ hΓ p, p⟫_ℝ = ‖boundaryIndicatorMulL Ω Γ hΓ p‖ ^ 2 := by
  calc ⟪boundaryIndicatorMulL Ω Γ hΓ p, p⟫_ℝ
      = ⟪boundaryIndicatorMulL Ω Γ hΓ p,
          boundaryIndicatorMulL Ω Γ hΓ p + boundaryIndicatorMulL Ω Γᶜ hΓ.compl p⟫_ℝ := by
        rw [boundaryIndicatorMulL_add_compl]
    _ = ‖boundaryIndicatorMulL Ω Γ hΓ p‖ ^ 2 := by
        rw [inner_add_right, real_inner_self_eq_norm_sq, inner_boundaryIndicatorMulL_compl,
          add_zero]

private lemma inner_boundaryIndicatorMulL_compl_self (Ω : Opens (Euclid d)) (Γ : Set (Euclid d))
    (hΓ : MeasurableSet Γ) (p : BoundaryL2 Ω) :
    ⟪boundaryIndicatorMulL Ω Γᶜ hΓ.compl p, p⟫_ℝ =
      ‖boundaryIndicatorMulL Ω Γᶜ hΓ.compl p‖ ^ 2 := by
  calc ⟪boundaryIndicatorMulL Ω Γᶜ hΓ.compl p, p⟫_ℝ
      = ⟪boundaryIndicatorMulL Ω Γᶜ hΓ.compl p,
          boundaryIndicatorMulL Ω Γ hΓ p + boundaryIndicatorMulL Ω Γᶜ hΓ.compl p⟫_ℝ := by
        rw [boundaryIndicatorMulL_add_compl]
    _ = ‖boundaryIndicatorMulL Ω Γᶜ hΓ.compl p‖ ^ 2 := by
        have hzero : ⟪boundaryIndicatorMulL Ω Γᶜ hΓ.compl p,
            boundaryIndicatorMulL Ω Γ hΓ p⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact inner_boundaryIndicatorMulL_compl Ω Γ hΓ p p
        rw [inner_add_right, hzero, zero_add, real_inner_self_eq_norm_sq]

/-- Boundary energy identity `⟪α_D p, p⟫ = α_d ‖p‖_{L²(Γ_D)}² + α_n ‖p‖_{L²(Γ_N)}²`. -/
theorem inner_hrWeightMul_self_eq (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) (αd αn : ℝ) (p : BoundaryL2 Ω) :
    ⟪hrWeightMul Ω ΓD hΓD αd αn p, p⟫_ℝ =
      αd * ‖boundaryIndicatorMulL Ω ΓD hΓD p‖ ^ 2 +
        αn * ‖boundaryIndicatorMulL Ω ΓDᶜ hΓD.compl p‖ ^ 2 := by
  simp only [hrWeightMul_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  rw [inner_boundaryIndicatorMulL_self Ω ΓD hΓD p,
    inner_boundaryIndicatorMulL_compl_self Ω ΓD hΓD p]

/-- Squared `L²(∂Ω)` norm of `hrWeightMul` split along `Γ_D` and `Γ_N`. -/
theorem norm_sq_hrWeightMul (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) (αd αn : ℝ) (v : BoundaryL2 Ω) :
    ‖hrWeightMul Ω ΓD hΓD αd αn v‖ ^ 2 =
      αd ^ 2 * ‖boundaryIndicatorMulL Ω ΓD hΓD v‖ ^ 2 +
        αn ^ 2 * ‖boundaryIndicatorMulL Ω ΓDᶜ hΓD.compl v‖ ^ 2 := by
  rw [hrWeightMul_apply, norm_add_sq_real, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, inner_boundaryIndicatorMulL_compl, mul_zero, mul_zero, mul_zero,
    add_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs]

/-- Squared `L²(∂Ω)` norm of `hrSqrtMul` equals `⟪α_D p, p⟫` for nonnegative weights. -/
theorem norm_sq_hrSqrtMul (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) {αd αn : ℝ} (hαd : 0 ≤ αd) (hαn : 0 ≤ αn) (p : BoundaryL2 Ω) :
    ‖hrSqrtMul Ω ΓD hΓD αd αn p‖ ^ 2 = ⟪hrWeightMul Ω ΓD hΓD αd αn p, p⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, ← inner_hrSqrtMul_left,
    hrSqrtMul_hrSqrtMul Ω ΓD hΓD hαd hαn p]

/-- Weighted energy identity `‖α_D^{-1/2} v‖² = α_d⁻¹ ‖v‖_{L²(Γ_D)}² + α_n⁻¹ ‖v‖_{L²(Γ_N)}²`. -/
theorem norm_sq_hrInvSqrtMul (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (v : BoundaryL2 Ω) :
    ‖hrInvSqrtMul Ω ΓD hΓD αd αn v‖ ^ 2 =
      αd⁻¹ * ‖boundaryIndicatorMulL Ω ΓD hΓD v‖ ^ 2 +
        αn⁻¹ * ‖boundaryIndicatorMulL Ω ΓDᶜ hΓD.compl v‖ ^ 2 := by
  rw [hrInvSqrtMul_def, hrInvSqrtWeight_def, ← hrWeightMul_def, norm_sq_hrWeightMul,
    inv_pow, inv_pow, Real.sq_sqrt hαd.le, Real.sq_sqrt hαn.le]

/-- Continuous linear equivalence `q ↦ √α_D q` on `L²(∂Ω, σ_∂)` for positive weights
`α_d, α_n > 0`, with inverse `q ↦ α_D^{-1/2} q`. -/
def hrSqrtEquiv (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) :
    BoundaryL2 Ω ≃L[ℝ] BoundaryL2 Ω :=
  ContinuousLinearEquiv.equivOfInverse
    (hrSqrtMul Ω ΓD hΓD αd αn)
    (hrInvSqrtMul Ω ΓD hΓD αd αn)
    (hrInvSqrtMul_hrSqrtMul Ω ΓD hΓD hαd hαn)
    (hrSqrtMul_hrInvSqrtMul Ω ΓD hΓD hαd hαn)

/-- Definitional unfolding of `hrSqrtEquiv`. -/
theorem hrSqrtEquiv_def (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) :
    hrSqrtEquiv Ω ΓD hΓD hαd hαn =
      ContinuousLinearEquiv.equivOfInverse
        (hrSqrtMul Ω ΓD hΓD αd αn)
        (hrInvSqrtMul Ω ΓD hΓD αd αn)
        (hrInvSqrtMul_hrSqrtMul Ω ΓD hΓD hαd hαn)
        (hrSqrtMul_hrInvSqrtMul Ω ΓD hΓD hαd hαn) := rfl

/-- Evaluation of `hrSqrtEquiv`. -/
@[simp, grind =]
theorem hrSqrtEquiv_apply (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (q : BoundaryL2 Ω) :
    hrSqrtEquiv Ω ΓD hΓD hαd hαn q = hrSqrtMul Ω ΓD hΓD αd αn q := rfl

/-- Evaluation of `(hrSqrtEquiv ...).symm`. -/
@[simp, grind =]
theorem hrSqrtEquiv_symm_apply (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (q : BoundaryL2 Ω) :
    (hrSqrtEquiv Ω ΓD hΓD hαd hαn).symm q = hrInvSqrtMul Ω ΓD hΓD αd αn q := rfl

end HeterogeneousWeights

/-! ### Section 2: HR-DtN System, Mixed Variational Formulation, and Well-Posedness -/

section HRDtNSystem

/-- Two-sided norm bound deduced from a one-sided upper bound on a real bilinear form. -/
theorem abs_bilin_le_of_upper_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {M : ℝ} (hbdd : ∀ w z : E, B w z ≤ M * ‖w‖ * ‖z‖)
    (w z : E) : |B w z| ≤ M * ‖w‖ * ‖z‖ := by
  rw [abs_le]
  refine ⟨?_, hbdd w z⟩
  have hneg := hbdd w (-z)
  rw [map_neg, norm_neg] at hneg
  linarith

/-- Continuous bilinear form induced by a linear map `B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ` satisfying a
one-sided upper bound `B w z ≤ M * ‖w‖ * ‖z‖`. -/
def bilinToCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ w z : E, B w z ≤ M * ‖w‖ * ‖z‖) :
    E →L[ℝ] StrongDual ℝ E :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ (B w).mkContinuous (M * ‖w‖) fun z ↦ by
        rw [Real.norm_eq_abs]
        exact abs_bilin_le_of_upper_le hbdd w z
      map_add' := fun w₁ w₂ ↦ ContinuousLinearMap.ext fun z ↦ by
        simp [LinearMap.mkContinuous_apply]
      map_smul' := fun c w ↦ ContinuousLinearMap.ext fun z ↦ by
        simp [LinearMap.mkContinuous_apply] }
    M fun w ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ by
      rw [Real.norm_eq_abs]
      exact abs_bilin_le_of_upper_le hbdd w z

/-- Definitional unfolding of `bilinToCLM`. -/
theorem bilinToCLM_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ w z : E, B w z ≤ M * ‖w‖ * ‖z‖) :
    bilinToCLM B hM hbdd =
      LinearMap.mkContinuous
        { toFun := fun w ↦ (B w).mkContinuous (M * ‖w‖) fun z ↦ by
            rw [Real.norm_eq_abs]
            exact abs_bilin_le_of_upper_le hbdd w z
          map_add' := fun w₁ w₂ ↦ ContinuousLinearMap.ext fun z ↦ by
            simp [LinearMap.mkContinuous_apply]
          map_smul' := fun c w ↦ ContinuousLinearMap.ext fun z ↦ by
            simp [LinearMap.mkContinuous_apply] }
        M fun w ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ by
          rw [Real.norm_eq_abs]
          exact abs_bilin_le_of_upper_le hbdd w z := rfl

/-- Evaluation of `bilinToCLM`. -/
@[simp, grind =]
theorem bilinToCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ w z : E, B w z ≤ M * ‖w‖ * ‖z‖) (w z : E) :
    bilinToCLM B hM hbdd w z = B w z := rfl

/-- Boundedness of the abstract mixed saddle-point bilinear form on `WithLp 2 (V × B)`. -/
theorem abs_mixedSaddle_le {V B : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (A : V →L[ℝ] StrongDual ℝ V) (T : V →L[ℝ] B) (S : B →L[ℝ] B)
    (x y : WithLp 2 (V × B)) :
    |A x.fst y.fst - ⟪S x.snd, T y.fst⟫_ℝ + ⟪S (T x.fst), y.snd⟫_ℝ + ⟪x.snd, y.snd⟫_ℝ| ≤
      (‖A‖ + ‖S‖ * ‖T‖ + ‖S‖ * ‖T‖ + 1) * ‖x‖ * ‖y‖ := by
  have h1 : |A x.fst y.fst| ≤ ‖A‖ * ‖x‖ * ‖y‖ :=
    calc |A x.fst y.fst|
        ≤ ‖A‖ * ‖x.fst‖ * ‖y.fst‖ := A.le_opNorm₂ x.fst y.fst
      _ ≤ ‖A‖ * ‖x‖ * ‖y‖ := by
          gcongr
          · exact WithLp.norm_fst_le _ x
          · exact WithLp.norm_fst_le _ y
  have h2 : |⟪S x.snd, T y.fst⟫_ℝ| ≤ (‖S‖ * ‖T‖) * ‖x‖ * ‖y‖ :=
    calc |⟪S x.snd, T y.fst⟫_ℝ|
        ≤ ‖S x.snd‖ * ‖T y.fst‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖S‖ * ‖x.snd‖) * (‖T‖ * ‖y.fst‖) :=
          mul_le_mul (S.le_opNorm _) (T.le_opNorm _) (norm_nonneg _) (by positivity)
      _ ≤ (‖S‖ * ‖x‖) * (‖T‖ * ‖y‖) := by
          gcongr
          · exact WithLp.norm_snd_le _ x
          · exact WithLp.norm_fst_le _ y
      _ = (‖S‖ * ‖T‖) * ‖x‖ * ‖y‖ := by ring
  have h3 : |⟪S (T x.fst), y.snd⟫_ℝ| ≤ (‖S‖ * ‖T‖) * ‖x‖ * ‖y‖ :=
    calc |⟪S (T x.fst), y.snd⟫_ℝ|
        ≤ ‖S (T x.fst)‖ * ‖y.snd‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖S‖ * (‖T‖ * ‖x.fst‖)) * ‖y.snd‖ := by
          gcongr
          exact (S.le_opNorm _).trans (by gcongr; exact T.le_opNorm _)
      _ ≤ (‖S‖ * (‖T‖ * ‖x‖)) * ‖y‖ := by
          gcongr
          · exact WithLp.norm_fst_le _ x
          · exact WithLp.norm_snd_le _ y
      _ = (‖S‖ * ‖T‖) * ‖x‖ * ‖y‖ := by ring
  have h4 : |⟪x.snd, y.snd⟫_ℝ| ≤ 1 * ‖x‖ * ‖y‖ :=
    calc |⟪x.snd, y.snd⟫_ℝ|
        ≤ ‖x.snd‖ * ‖y.snd‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * ‖y‖ :=
          mul_le_mul (WithLp.norm_snd_le _ x) (WithLp.norm_snd_le _ y)
            (norm_nonneg _) (norm_nonneg _)
      _ = 1 * ‖x‖ * ‖y‖ := by ring
  calc |A x.fst y.fst - ⟪S x.snd, T y.fst⟫_ℝ + ⟪S (T x.fst), y.snd⟫_ℝ + ⟪x.snd, y.snd⟫_ℝ|
      ≤ |A x.fst y.fst - ⟪S x.snd, T y.fst⟫_ℝ + ⟪S (T x.fst), y.snd⟫_ℝ| + |⟪x.snd, y.snd⟫_ℝ| :=
        abs_add_le _ _
    _ ≤ |A x.fst y.fst - ⟪S x.snd, T y.fst⟫_ℝ| + |⟪S (T x.fst), y.snd⟫_ℝ| + |⟪x.snd, y.snd⟫_ℝ| := by
        gcongr; exact abs_add_le _ _
    _ ≤ (|A x.fst y.fst| + |⟪S x.snd, T y.fst⟫_ℝ|) + |⟪S (T x.fst), y.snd⟫_ℝ| +
          |⟪x.snd, y.snd⟫_ℝ| := by
        gcongr; exact abs_sub _ _
    _ ≤ (‖A‖ * ‖x‖ * ‖y‖ + (‖S‖ * ‖T‖) * ‖x‖ * ‖y‖) + (‖S‖ * ‖T‖) * ‖x‖ * ‖y‖ +
          1 * ‖x‖ * ‖y‖ := by linarith
    _ = (‖A‖ + ‖S‖ * ‖T‖ + ‖S‖ * ‖T‖ + 1) * ‖x‖ * ‖y‖ := by ring

/-- Row functional of `mixedSaddleForm` evaluated at `x : WithLp 2 (V × B)`. -/
def mixedSaddleRow {V B : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (A : V →L[ℝ] StrongDual ℝ V) (T : V →L[ℝ] B) (S : B →L[ℝ] B)
    (x : WithLp 2 (V × B)) : StrongDual ℝ (WithLp 2 (V × B)) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦
        A x.fst y.fst - ⟪S x.snd, T y.fst⟫_ℝ + ⟪S (T x.fst), y.snd⟫_ℝ + ⟪x.snd, y.snd⟫_ℝ
      map_add' := fun y₁ y₂ ↦ by
        simp only [WithLp.add_fst, WithLp.add_snd, map_add, inner_add_right]
        ring
      map_smul' := fun c y ↦ by
        simp only [WithLp.smul_fst, WithLp.smul_snd, map_smul, inner_smul_right,
          RingHom.id_apply, smul_eq_mul]
        ring }
    ((‖A‖ + ‖S‖ * ‖T‖ + ‖S‖ * ‖T‖ + 1) * ‖x‖) fun y ↦ by
      rw [Real.norm_eq_abs]
      exact abs_mixedSaddle_le A T S x y

/-- Evaluation of `mixedSaddleRow`. -/
@[simp, grind =]
theorem mixedSaddleRow_apply {V B : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (A : V →L[ℝ] StrongDual ℝ V) (T : V →L[ℝ] B) (S : B →L[ℝ] B)
    (x y : WithLp 2 (V × B)) :
    mixedSaddleRow A T S x y =
      A x.fst y.fst - ⟪S x.snd, T y.fst⟫_ℝ + ⟪S (T x.fst), y.snd⟫_ℝ + ⟪x.snd, y.snd⟫_ℝ := rfl

/-- Abstract mixed saddle-point bilinear form on `WithLp 2 (V × B)`. -/
def mixedSaddleForm {V B : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (A : V →L[ℝ] StrongDual ℝ V) (T : V →L[ℝ] B) (S : B →L[ℝ] B) :
    WithLp 2 (V × B) →L[ℝ] StrongDual ℝ (WithLp 2 (V × B)) :=
  LinearMap.mkContinuous
    { toFun := mixedSaddleRow A T S
      map_add' := fun x₁ x₂ ↦ ContinuousLinearMap.ext fun y ↦ by
        simp only [add_apply, mixedSaddleRow_apply, WithLp.add_fst, WithLp.add_snd,
          map_add, inner_add_left]
        ring
      map_smul' := fun c x ↦ ContinuousLinearMap.ext fun y ↦ by
        simp only [RingHom.id_apply, smul_apply, smul_eq_mul, mixedSaddleRow_apply,
          WithLp.smul_fst, WithLp.smul_snd, map_smul, inner_smul_left, RCLike.conj_to_real]
        ring }
    (‖A‖ + ‖S‖ * ‖T‖ + ‖S‖ * ‖T‖ + 1) fun x ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by
        rw [Real.norm_eq_abs]
        exact abs_mixedSaddle_le A T S x y

/-- Definitional unfolding of `mixedSaddleForm`. -/
theorem mixedSaddleForm_def {V B : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (A : V →L[ℝ] StrongDual ℝ V) (T : V →L[ℝ] B) (S : B →L[ℝ] B) :
    mixedSaddleForm A T S =
      LinearMap.mkContinuous
        { toFun := mixedSaddleRow A T S
          map_add' := fun x₁ x₂ ↦ ContinuousLinearMap.ext fun y ↦ by
            simp only [add_apply, mixedSaddleRow_apply, WithLp.add_fst, WithLp.add_snd,
              map_add, inner_add_left]
            ring
          map_smul' := fun c x ↦ ContinuousLinearMap.ext fun y ↦ by
            simp only [RingHom.id_apply, smul_apply, smul_eq_mul, mixedSaddleRow_apply,
              WithLp.smul_fst, WithLp.smul_snd, map_smul, inner_smul_left, RCLike.conj_to_real]
            ring }
        (‖A‖ + ‖S‖ * ‖T‖ + ‖S‖ * ‖T‖ + 1) fun x ↦
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by
            rw [Real.norm_eq_abs]
            exact abs_mixedSaddle_le A T S x y := rfl

/-- Evaluation of `mixedSaddleForm`. -/
@[simp, grind =]
theorem mixedSaddleForm_apply {V B : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (A : V →L[ℝ] StrongDual ℝ V) (T : V →L[ℝ] B) (S : B →L[ℝ] B)
    (x y : WithLp 2 (V × B)) :
    mixedSaddleForm A T S x y =
      A x.fst y.fst - ⟪S x.snd, T y.fst⟫_ℝ + ⟪S (T x.fst), y.snd⟫_ℝ + ⟪x.snd, y.snd⟫_ℝ := rfl

/-- Abstract equivalence between the unscaled saddle-point system and the `S`-scaled mixed
variational problem on `WithLp 2 (V × B)`. -/
theorem mixedSaddleForm_iff {V B : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (A : V →L[ℝ] StrongDual ℝ V) (T : V →L[ℝ] B) (S Sinv W : B →L[ℝ] B)
    (hS_symm : ∀ a b : B, ⟪S a, b⟫_ℝ = ⟪a, S b⟫_ℝ)
    (hSinv_symm : ∀ a b : B, ⟪Sinv a, b⟫_ℝ = ⟪a, Sinv b⟫_ℝ)
    (hSS : ∀ a : B, S (S a) = W a)
    (hSinvS : ∀ a : B, Sinv (S a) = a)
    (hSSinv : ∀ a : B, S (Sinv a) = a)
    (v : B) (w : V) (p : B) :
    ((∀ z : V, A w z - ⟪p, T z⟫_ℝ = 0) ∧
      (∀ q : B, ⟪T w, q⟫_ℝ + ⟪W p, q⟫_ℝ = ⟪v, q⟫_ℝ)) ↔
    ∀ y : WithLp 2 (V × B),
      mixedSaddleForm A T Sinv (WithLp.toLp 2 (w, S p)) y = ⟪Sinv v, y.snd⟫_ℝ := by
  have hS_adj : ∀ a b : B, ⟪S a, b⟫_ℝ = ⟪W a, Sinv b⟫_ℝ := fun a b ↦ by
    calc ⟪S a, b⟫_ℝ
        = ⟪S a, S (Sinv b)⟫_ℝ := by rw [hSSinv b]
      _ = ⟪S (S a), Sinv b⟫_ℝ := (hS_symm (S a) (Sinv b)).symm
      _ = ⟪W a, Sinv b⟫_ℝ := by rw [hSS a]
  constructor
  · rintro ⟨h1, h2⟩ y
    change A w y.fst - ⟪Sinv (S p), T y.fst⟫_ℝ + ⟪Sinv (T w), y.snd⟫_ℝ + ⟪S p, y.snd⟫_ℝ =
      ⟪Sinv v, y.snd⟫_ℝ
    rw [hSinvS p, h1 y.fst, zero_add, hSinv_symm (T w) y.snd, hS_adj p y.snd,
      hSinv_symm v y.snd, h2 (Sinv y.snd)]
  · intro h
    constructor
    · intro z
      have hz := h (WithLp.toLp 2 (z, 0))
      change A w z - ⟪Sinv (S p), T z⟫_ℝ + ⟪Sinv (T w), 0⟫_ℝ + ⟪S p, 0⟫_ℝ =
        ⟪Sinv v, 0⟫_ℝ at hz
      rw [hSinvS p, inner_zero_right, inner_zero_right, inner_zero_right,
        add_zero, add_zero] at hz
      exact hz
    · intro q
      have hq := h (WithLp.toLp 2 (0, S q))
      change A w 0 - ⟪Sinv (S p), T 0⟫_ℝ + ⟪Sinv (T w), S q⟫_ℝ + ⟪S p, S q⟫_ℝ =
        ⟪Sinv v, S q⟫_ℝ at hq
      rw [map_zero, map_zero, inner_zero_right, sub_zero, zero_add, hSinv_symm (T w) (S q),
        hSinvS q, ← hS_symm (S p) q, hSS p, hSinv_symm v (S q), hSinvS q] at hq
      exact hq

/-- Mixed Hilbert product space `H¹(Ω) × L²(∂Ω, σ_∂)` with `L²`-product norm. -/
abbrev HRProductSpace {d : ℕ} (Ω : Opens (Euclid d)) :=
  WithLp 2 (H1Space Ω × BoundaryL2 Ω)

/-- Variational characterization of a solution `(w, p)` to the HR-DtN saddle-point system with
input datum `v ∈ L²(∂Ω)` and heterogeneous weight `(α_d, α_n)`. -/
def IsHRDtNSolution {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) (αd αn : ℝ)
    (𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (v : BoundaryL2 Ω) (w : H1Space Ω) (p : BoundaryL2 Ω) : Prop :=
  (∀ z : H1Space Ω, 𝒜 w z - ⟪p, traceOp hd hΩ z⟫_ℝ = 0) ∧
    (∀ q : BoundaryL2 Ω,
      ⟪traceOp hd hΩ w, q⟫_ℝ + ⟪hrWeightMul Ω ΓD hΓD αd αn p, q⟫_ℝ = ⟪v, q⟫_ℝ)

/-- Definitional unfolding of `IsHRDtNSolution`. -/
theorem isHRDtNSolution_def {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) (αd αn : ℝ)
    (𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (v : BoundaryL2 Ω) (w : H1Space Ω) (p : BoundaryL2 Ω) :
    IsHRDtNSolution hd hΩ ΓD hΓD αd αn 𝒜 v w p ↔
      (∀ z : H1Space Ω, 𝒜 w z - ⟪p, traceOp hd hΩ z⟫_ℝ = 0) ∧
        (∀ q : BoundaryL2 Ω,
          ⟪traceOp hd hΩ w, q⟫_ℝ + ⟪hrWeightMul Ω ΓD hΓD αd αn p, q⟫_ℝ = ⟪v, q⟫_ℝ) :=
  Iff.rfl

/-- Unfolded characterization of `IsHRDtNSolution`. -/
@[simp, grind =]
theorem isHRDtNSolution_iff {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) (αd αn : ℝ)
    (𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (v : BoundaryL2 Ω) (w : H1Space Ω) (p : BoundaryL2 Ω) :
    IsHRDtNSolution hd hΩ ΓD hΓD αd αn 𝒜 v w p ↔
      (∀ z : H1Space Ω, 𝒜 w z - ⟪p, traceOp hd hΩ z⟫_ℝ = 0) ∧
        (∀ q : BoundaryL2 Ω,
          ⟪traceOp hd hΩ w, q⟫_ℝ + ⟪hrWeightMul Ω ΓD hΓD αd αn p, q⟫_ℝ = ⟪v, q⟫_ℝ) :=
  Iff.rfl

/-- Symmetrized continuous bilinear form on `H¹(Ω) × L²(∂Ω)` associated with the substituted
variable `p̃ = √α_D p` in the HR-DtN system. -/
def hrMixedForm {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) (αd αn : ℝ)
    (𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)) :
    HRProductSpace Ω →L[ℝ] StrongDual ℝ (HRProductSpace Ω) :=
  mixedSaddleForm 𝒜 (traceOp hd hΩ) (hrInvSqrtMul Ω ΓD hΓD αd αn)

/-- Definitional unfolding of `hrMixedForm`. -/
theorem hrMixedForm_def {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) (αd αn : ℝ)
    (𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)) :
    hrMixedForm hd hΩ ΓD hΓD αd αn 𝒜 =
      mixedSaddleForm 𝒜 (traceOp hd hΩ) (hrInvSqrtMul Ω ΓD hΓD αd αn) := rfl

/-- Evaluation of the mixed variational bilinear form `hrMixedForm`. -/
@[simp, grind =]
theorem hrMixedForm_apply {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) (αd αn : ℝ)
    (𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)) (x y : HRProductSpace Ω) :
    hrMixedForm hd hΩ ΓD hΓD αd αn 𝒜 x y =
      𝒜 x.fst y.fst -
        ⟪hrInvSqrtMul Ω ΓD hΓD αd αn x.snd, traceOp hd hΩ y.fst⟫_ℝ +
        ⟪hrInvSqrtMul Ω ΓD hΓD αd αn (traceOp hd hΩ x.fst), y.snd⟫_ℝ +
        ⟪x.snd, y.snd⟫_ℝ := rfl

/-- Right-hand side functional `v ↦ ([z, q̃] ↦ ⟪α_D^{-1/2} v, q̃⟫)` on `HRProductSpace Ω`. -/
def hrMixedRHS {d : ℕ} (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) (αd αn : ℝ) :
    BoundaryL2 Ω →L[ℝ] StrongDual ℝ (HRProductSpace Ω) :=
  (adjointPairForm (WithLp.sndL 2 ℝ (H1Space Ω) (BoundaryL2 Ω))).comp
    (hrInvSqrtMul Ω ΓD hΓD αd αn)

/-- Definitional unfolding of `hrMixedRHS`. -/
theorem hrMixedRHS_def {d : ℕ} (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) (αd αn : ℝ) :
    hrMixedRHS Ω ΓD hΓD αd αn =
      (adjointPairForm (WithLp.sndL 2 ℝ (H1Space Ω) (BoundaryL2 Ω))).comp
        (hrInvSqrtMul Ω ΓD hΓD αd αn) := rfl

/-- Evaluation of `hrMixedRHS`. -/
@[simp, grind =]
theorem hrMixedRHS_apply {d : ℕ} (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) (αd αn : ℝ) (v : BoundaryL2 Ω) (y : HRProductSpace Ω) :
    hrMixedRHS Ω ΓD hΓD αd αn v y = ⟪hrInvSqrtMul Ω ΓD hΓD αd αn v, y.snd⟫_ℝ := by
  rw [hrMixedRHS_def, ContinuousLinearMap.comp_apply, adjointPairForm_apply, WithLp.sndL_apply]

/-- Diagonal evaluation `hrMixedForm x x = 𝒜 x.fst x.fst + ‖x.snd‖²` by cross-term
cancellation. -/
theorem hrMixedForm_self {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) (αd αn : ℝ)
    (𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)) (x : HRProductSpace Ω) :
    hrMixedForm hd hΩ ΓD hΓD αd αn 𝒜 x x = 𝒜 x.fst x.fst + ‖x.snd‖ ^ 2 := by
  have hsym :
      ⟪hrInvSqrtMul Ω ΓD hΓD αd αn x.snd, traceOp hd hΩ x.fst⟫_ℝ =
        ⟪hrInvSqrtMul Ω ΓD hΓD αd αn (traceOp hd hΩ x.fst), x.snd⟫_ℝ := by
    rw [inner_hrInvSqrtMul_left, real_inner_comm]
  rw [hrMixedForm_apply, hsym, real_inner_self_eq_norm_sq]
  ring

/-- Coercivity of `hrMixedForm` whenever `𝒜` is coercive on `H¹(Ω)`. -/
theorem isCoercive_hrMixedForm {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) (αd αn : ℝ)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜) :
    IsCoercive (hrMixedForm hd hΩ ΓD hΓD αd αn 𝒜) := by
  obtain ⟨c, hc, hle⟩ := hA
  refine ⟨min c 1, lt_min hc zero_lt_one, fun x ↦ ?_⟩
  have hfst : c * ‖x.fst‖ ^ 2 ≤ 𝒜 x.fst x.fst := by
    have := hle x.fst
    rwa [mul_assoc, ← sq] at this
  have hm1 : min c 1 * ‖x.fst‖ ^ 2 ≤ c * ‖x.fst‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left c 1) (sq_nonneg _)
  have hm2 : min c 1 * ‖x.snd‖ ^ 2 ≤ 1 * ‖x.snd‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right c 1) (sq_nonneg _)
  calc min c 1 * ‖x‖ * ‖x‖
      = min c 1 * ‖x‖ ^ 2 := by rw [mul_assoc, ← sq]
    _ = min c 1 * (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) := by rw [WithLp.prod_norm_sq_eq_of_L2]
    _ = min c 1 * ‖x.fst‖ ^ 2 + min c 1 * ‖x.snd‖ ^ 2 := mul_add _ _ _
    _ ≤ 𝒜 x.fst x.fst + ‖x.snd‖ ^ 2 := by linarith
    _ = hrMixedForm hd hΩ ΓD hΓD αd αn 𝒜 x x := (hrMixedForm_self hd hΩ ΓD hΓD αd αn 𝒜 x).symm

/-- Equivalence between solving the HR-DtN system `(w, p)` and solving the mixed variational
problem for `(w, √α_D p)` when `0 < α_d` and `0 < α_n`. -/
theorem isHRDtNSolution_iff_hrMixedForm {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    (𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (v : BoundaryL2 Ω) (w : H1Space Ω) (p : BoundaryL2 Ω) :
    IsHRDtNSolution hd hΩ ΓD hΓD αd αn 𝒜 v w p ↔
      ∀ y : HRProductSpace Ω,
        hrMixedForm hd hΩ ΓD hΓD αd αn 𝒜
            (WithLp.toLp 2 (w, hrSqrtMul Ω ΓD hΓD αd αn p)) y =
          hrMixedRHS Ω ΓD hΓD αd αn v y := by
  rw [isHRDtNSolution_iff,
    mixedSaddleForm_iff 𝒜 (traceOp hd hΩ)
      (hrSqrtMul Ω ΓD hΓD αd αn) (hrInvSqrtMul Ω ΓD hΓD αd αn)
      (hrWeightMul Ω ΓD hΓD αd αn)
      (inner_hrSqrtMul_left Ω ΓD hΓD αd αn)
      (inner_hrInvSqrtMul_left Ω ΓD hΓD αd αn)
      (hrSqrtMul_hrSqrtMul Ω ΓD hΓD hαd.le hαn.le)
      (hrInvSqrtMul_hrSqrtMul Ω ΓD hΓD hαd hαn)
      (hrSqrtMul_hrInvSqrtMul Ω ΓD hΓD hαd hαn) v w p]
  simp only [hrMixedForm_def, hrMixedRHS_apply]

/-- Joint solution operator `v ↦ (w, p)` of the HR-DtN system via Lax–Milgram on
`HRProductSpace Ω` and inverse scaling `(hrSqrtEquiv).symm`. -/
def hrdtnPair {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜) :
    BoundaryL2 Ω →L[ℝ] H1Space Ω × BoundaryL2 Ω :=
  ((WithLp.fstL 2 ℝ (H1Space Ω) (BoundaryL2 Ω)).prod
      (((hrSqrtEquiv Ω ΓD hΓD hαd hαn).symm : BoundaryL2 Ω →L[ℝ] BoundaryL2 Ω).comp
        (WithLp.sndL 2 ℝ (H1Space Ω) (BoundaryL2 Ω)))).comp
    ((isCoercive_hrMixedForm hd hΩ ΓD hΓD αd αn hA).solutionOfFunctional.comp
      (hrMixedRHS Ω ΓD hΓD αd αn))

/-- Definitional unfolding of `hrdtnPair`. -/
theorem hrdtnPair_def {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜) :
    hrdtnPair hd hΩ ΓD hΓD hαd hαn hA =
      ((WithLp.fstL 2 ℝ (H1Space Ω) (BoundaryL2 Ω)).prod
          (((hrSqrtEquiv Ω ΓD hΓD hαd hαn).symm : BoundaryL2 Ω →L[ℝ] BoundaryL2 Ω).comp
            (WithLp.sndL 2 ℝ (H1Space Ω) (BoundaryL2 Ω)))).comp
        ((isCoercive_hrMixedForm hd hΩ ΓD hΓD αd αn hA).solutionOfFunctional.comp
          (hrMixedRHS Ω ΓD hΓD αd αn)) := rfl

/-- Primal state solution operator `v ↦ w` of the HR-DtN system via Lax–Milgram on the mixed
product space `HRProductSpace Ω`. -/
def hrdtnState {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜) :
    BoundaryL2 Ω →L[ℝ] H1Space Ω :=
  (ContinuousLinearMap.fst ℝ (H1Space Ω) (BoundaryL2 Ω)).comp
    (hrdtnPair hd hΩ ΓD hΓD hαd hαn hA)

/-- Definitional unfolding of `hrdtnState`. -/
theorem hrdtnState_def {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜) :
    hrdtnState hd hΩ ΓD hΓD hαd hαn hA =
      (ContinuousLinearMap.fst ℝ (H1Space Ω) (BoundaryL2 Ω)).comp
        (hrdtnPair hd hΩ ΓD hΓD hαd hαn hA) := rfl

/-- Evaluation of `hrdtnState`. -/
theorem hrdtnState_apply {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (v : BoundaryL2 Ω) :
    hrdtnState hd hΩ ΓD hΓD hαd hαn hA v =
      ((isCoercive_hrMixedForm hd hΩ ΓD hΓD αd αn hA).solutionOfFunctional
        (hrMixedRHS Ω ΓD hΓD αd αn v)).fst := rfl

/-- Heterogeneously regularized Dirichlet-to-Neumann (HR-DtN) map `Λ_{α,D}(𝒜) : v ↦ p`
mapping `L²(∂Ω, σ_∂)` continuously to `L²(∂Ω, σ_∂)`. -/
def hrdtnMap {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜) :
    BoundaryL2 Ω →L[ℝ] BoundaryL2 Ω :=
  (ContinuousLinearMap.snd ℝ (H1Space Ω) (BoundaryL2 Ω)).comp
    (hrdtnPair hd hΩ ΓD hΓD hαd hαn hA)

/-- Definitional unfolding of `hrdtnMap`. -/
theorem hrdtnMap_def {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜) :
    hrdtnMap hd hΩ ΓD hΓD hαd hαn hA =
      (ContinuousLinearMap.snd ℝ (H1Space Ω) (BoundaryL2 Ω)).comp
        (hrdtnPair hd hΩ ΓD hΓD hαd hαn hA) := rfl

/-- Evaluation of `hrdtnMap`. -/
theorem hrdtnMap_apply {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (v : BoundaryL2 Ω) :
    hrdtnMap hd hΩ ΓD hΓD hαd hαn hA v =
      hrInvSqrtMul Ω ΓD hΓD αd αn
        ((isCoercive_hrMixedForm hd hΩ ΓD hΓD αd αn hA).solutionOfFunctional
          (hrMixedRHS Ω ΓD hΓD αd αn v)).snd := rfl

/-- The pair `(hrdtnState v, hrdtnMap v)` solves the HR-DtN system. -/
theorem isHRDtNSolution_hrdtnState_hrdtnMap {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (v : BoundaryL2 Ω) :
    IsHRDtNSolution hd hΩ ΓD hΓD αd αn 𝒜 v
      (hrdtnState hd hΩ ΓD hΓD hαd hαn hA v)
      (hrdtnMap hd hΩ ΓD hΓD hαd hαn hA v) := by
  rw [isHRDtNSolution_iff_hrMixedForm hd hΩ ΓD hΓD hαd hαn 𝒜]
  intro y
  let x := (isCoercive_hrMixedForm hd hΩ ΓD hΓD αd αn hA).solutionOfFunctional
    (hrMixedRHS Ω ΓD hΓD αd αn v)
  have hsqrt : hrSqrtMul Ω ΓD hΓD αd αn (hrdtnMap hd hΩ ΓD hΓD hαd hαn hA v) = x.snd := by
    rw [hrdtnMap_apply]
    exact hrSqrtMul_hrInvSqrtMul Ω ΓD hΓD hαd hαn x.snd
  have hx : WithLp.toLp 2 (hrdtnState hd hΩ ΓD hΓD hαd hαn hA v,
      hrSqrtMul Ω ΓD hΓD αd αn (hrdtnMap hd hΩ ΓD hΓD hαd hαn hA v)) = x := by
    rw [hrdtnState_apply, hsqrt]
    rfl
  rw [hx]
  exact (isCoercive_hrMixedForm hd hΩ ΓD hΓD αd αn hA).apply_solutionOfFunctional_eq
    (hrMixedRHS Ω ΓD hΓD αd αn v) y

/-- Uniqueness of the primal state component `w` in the HR-DtN system. -/
theorem eq_hrdtnState_of_isHRDtNSolution {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    {v : BoundaryL2 Ω} {w : H1Space Ω} {p : BoundaryL2 Ω}
    (hsol : IsHRDtNSolution hd hΩ ΓD hΓD αd αn 𝒜 v w p) :
    w = hrdtnState hd hΩ ΓD hΓD hαd hαn hA v := by
  have hmix := (isHRDtNSolution_iff_hrMixedForm hd hΩ ΓD hΓD hαd hαn 𝒜 v w p).mp hsol
  have heq := (isCoercive_hrMixedForm hd hΩ ΓD hΓD αd αn hA).eq_solutionOfFunctional hmix
  simpa [hrdtnState_apply] using congrArg WithLp.fst heq

/-- Uniqueness of the dual boundary component `p = Λ_{α,D}(𝒜) v` in the HR-DtN system. -/
theorem eq_hrdtnMap_of_isHRDtNSolution {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    {v : BoundaryL2 Ω} {w : H1Space Ω} {p : BoundaryL2 Ω}
    (hsol : IsHRDtNSolution hd hΩ ΓD hΓD αd αn 𝒜 v w p) :
    p = hrdtnMap hd hΩ ΓD hΓD hαd hαn hA v := by
  have hmix := (isHRDtNSolution_iff_hrMixedForm hd hΩ ΓD hΓD hαd hαn 𝒜 v w p).mp hsol
  have heq := (isCoercive_hrMixedForm hd hΩ ΓD hΓD αd αn hA).eq_solutionOfFunctional hmix
  have hsnd : hrSqrtMul Ω ΓD hΓD αd αn p =
      ((isCoercive_hrMixedForm hd hΩ ΓD hΓD αd αn hA).solutionOfFunctional
        (hrMixedRHS Ω ΓD hΓD αd αn v)).snd :=
    congrArg WithLp.snd heq
  calc p = hrInvSqrtMul Ω ΓD hΓD αd αn (hrSqrtMul Ω ΓD hΓD αd αn p) :=
        (hrInvSqrtMul_hrSqrtMul Ω ΓD hΓD hαd hαn p).symm
    _ = hrdtnMap hd hΩ ΓD hΓD hαd hαn hA v := by rw [hsnd, hrdtnMap_apply]

/-- Weighted boundary stability estimate for any solution `(w, p)` of the HR-DtN system. -/
theorem hrdtnMap_stability_of_isHRDtNSolution {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    {v : BoundaryL2 Ω} {w : H1Space Ω} {p : BoundaryL2 Ω}
    (hsol : IsHRDtNSolution hd hΩ ΓD hΓD αd αn 𝒜 v w p) :
    αd * ‖boundaryIndicatorMulL Ω ΓD hΓD p‖ ^ 2 +
        αn * ‖boundaryIndicatorMulL Ω ΓDᶜ hΓD.compl p‖ ^ 2 ≤
      αd⁻¹ * ‖boundaryIndicatorMulL Ω ΓD hΓD v‖ ^ 2 +
        αn⁻¹ * ‖boundaryIndicatorMulL Ω ΓDᶜ hΓD.compl v‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := hsol
  have hAw : 0 ≤ 𝒜 w w := hA.apply_self_nonneg w
  have htr : ⟪traceOp hd hΩ w, p⟫_ℝ = 𝒜 w w := by
    have hz := h1 w
    rw [real_inner_comm] at hz
    linarith
  have hinner : ⟪hrWeightMul Ω ΓD hΓD αd αn p, p⟫_ℝ ≤ ⟪v, p⟫_ℝ := by
    have hp := h2 p
    linarith
  have hvp : ⟪v, p⟫_ℝ ≤ ‖hrInvSqrtMul Ω ΓD hΓD αd αn v‖ * ‖hrSqrtMul Ω ΓD hΓD αd αn p‖ :=
    calc ⟪v, p⟫_ℝ
        = ⟪v, hrInvSqrtMul Ω ΓD hΓD αd αn (hrSqrtMul Ω ΓD hΓD αd αn p)⟫_ℝ := by
          rw [hrInvSqrtMul_hrSqrtMul Ω ΓD hΓD hαd hαn p]
      _ = ⟪hrInvSqrtMul Ω ΓD hΓD αd αn v, hrSqrtMul Ω ΓD hΓD αd αn p⟫_ℝ :=
          (inner_hrInvSqrtMul_left Ω ΓD hΓD αd αn v _).symm
      _ ≤ ‖hrInvSqrtMul Ω ΓD hΓD αd αn v‖ * ‖hrSqrtMul Ω ΓD hΓD αd αn p‖ :=
          real_inner_le_norm _ _
  have hsq_le :
      ‖hrSqrtMul Ω ΓD hΓD αd αn p‖ ^ 2 ≤
        ‖hrInvSqrtMul Ω ΓD hΓD αd αn v‖ * ‖hrSqrtMul Ω ΓD hΓD αd αn p‖ := by
    rw [norm_sq_hrSqrtMul Ω ΓD hΓD hαd.le hαn.le p]
    exact hinner.trans hvp
  have hnorm_le : ‖hrSqrtMul Ω ΓD hΓD αd αn p‖ ≤ ‖hrInvSqrtMul Ω ΓD hΓD αd αn v‖ := by
    by_cases hp0 : ‖hrSqrtMul Ω ΓD hΓD αd αn p‖ = 0
    · rw [hp0]; exact norm_nonneg _
    · have hp_pos : 0 < ‖hrSqrtMul Ω ΓD hΓD αd αn p‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp0)
      nlinarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  rwa [norm_sq_hrSqrtMul Ω ΓD hΓD hαd.le hαn.le p, inner_hrWeightMul_self_eq,
    norm_sq_hrInvSqrtMul Ω ΓD hΓD hαd hαn v] at hsq

/-- Weighted boundary stability estimate for `hrdtnMap`. -/
theorem hrdtnMap_stability {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (v : BoundaryL2 Ω) :
    αd * ‖boundaryIndicatorMulL Ω ΓD hΓD (hrdtnMap hd hΩ ΓD hΓD hαd hαn hA v)‖ ^ 2 +
        αn * ‖boundaryIndicatorMulL Ω ΓDᶜ hΓD.compl
          (hrdtnMap hd hΩ ΓD hΓD hαd hαn hA v)‖ ^ 2 ≤
      αd⁻¹ * ‖boundaryIndicatorMulL Ω ΓD hΓD v‖ ^ 2 +
        αn⁻¹ * ‖boundaryIndicatorMulL Ω ΓDᶜ hΓD.compl v‖ ^ 2 :=
  hrdtnMap_stability_of_isHRDtNSolution hd hΩ ΓD hΓD hαd hαn hA
    (isHRDtNSolution_hrdtnState_hrdtnMap hd hΩ ΓD hΓD hαd hαn hA v)

/-- Existence, joint uniqueness of `(w, p)`, and weighted stability for the HR-DtN system under
general coercivity of `𝒜`. -/
theorem existsUnique_hrdtnSolution_and_estimate {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (v : BoundaryL2 Ω) :
    ∃! x : H1Space Ω × BoundaryL2 Ω,
      IsHRDtNSolution hd hΩ ΓD hΓD αd αn 𝒜 v x.1 x.2 ∧
      αd * ‖boundaryIndicatorMulL Ω ΓD hΓD x.2‖ ^ 2 +
          αn * ‖boundaryIndicatorMulL Ω ΓDᶜ hΓD.compl x.2‖ ^ 2 ≤
        αd⁻¹ * ‖boundaryIndicatorMulL Ω ΓD hΓD v‖ ^ 2 +
          αn⁻¹ * ‖boundaryIndicatorMulL Ω ΓDᶜ hΓD.compl v‖ ^ 2 := by
  refine ⟨(hrdtnState hd hΩ ΓD hΓD hαd hαn hA v, hrdtnMap hd hΩ ΓD hΓD hαd hαn hA v),
    ⟨isHRDtNSolution_hrdtnState_hrdtnMap hd hΩ ΓD hΓD hαd hαn hA v,
      hrdtnMap_stability hd hΩ ΓD hΓD hαd hαn hA v⟩, ?_⟩
  rintro ⟨w, p⟩ ⟨hsol, _⟩
  exact Prod.ext
    (eq_hrdtnState_of_isHRDtNSolution hd hΩ ΓD hΓD hαd hαn hA hsol)
    (eq_hrdtnMap_of_isHRDtNSolution hd hΩ ΓD hΓD hαd hαn hA hsol)

/-- Well-posedness and weighted stability of the HR-DtN system for a coercive, bounded bilinear
form `𝒜` on `H¹(Ω)`. -/
theorem lemma1 {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    (𝒜 : H1Space Ω →ₗ[ℝ] H1Space Ω →ₗ[ℝ] ℝ) {m M : ℝ}
    (hm : 0 < m) (hcoer : ∀ w : H1Space Ω, m * ‖w‖ ^ 2 ≤ 𝒜 w w)
    (hM : 0 < M) (hbdd : ∀ w z : H1Space Ω, 𝒜 w z ≤ M * ‖w‖ * ‖z‖)
    (v : BoundaryL2 Ω) :
    ∃! p : BoundaryL2 Ω,
      (∃ w : H1Space Ω,
        IsHRDtNSolution hd hΩ ΓD hΓD αd αn (bilinToCLM 𝒜 hM.le hbdd) v w p) ∧
      αd * ‖boundaryIndicatorMulL Ω ΓD hΓD p‖ ^ 2 +
          αn * ‖boundaryIndicatorMulL Ω ΓDᶜ hΓD.compl p‖ ^ 2 ≤
        αd⁻¹ * ‖boundaryIndicatorMulL Ω ΓD hΓD v‖ ^ 2 +
          αn⁻¹ * ‖boundaryIndicatorMulL Ω ΓDᶜ hΓD.compl v‖ ^ 2 := by
  let 𝒜_clm := bilinToCLM 𝒜 hM.le hbdd
  have hA : IsCoercive 𝒜_clm := ⟨m, hm, fun w ↦ by
    rw [bilinToCLM_apply, mul_assoc, ← sq]
    exact hcoer w⟩
  refine ⟨hrdtnMap hd hΩ ΓD hΓD hαd hαn hA v,
    ⟨⟨hrdtnState hd hΩ ΓD hΓD hαd hαn hA v,
        isHRDtNSolution_hrdtnState_hrdtnMap hd hΩ ΓD hΓD hαd hαn hA v⟩,
      hrdtnMap_stability hd hΩ ΓD hΓD hαd hαn hA v⟩, ?_⟩
  rintro p ⟨⟨w, hwp⟩, _⟩
  exact eq_hrdtnMap_of_isHRDtNSolution hd hΩ ΓD hΓD hαd hαn hA hwp

end HRDtNSystem

/-! ### Section 3: HR-DtN Lifting Operator, Gramian, and Adjoint Realization -/

section HRAdjointAndGramian

/-- HR-DtN lifting operator `ℋ_D[u]^* : L²(∂Ω, σ_∂) →L[ℝ] (L^∞(Ω))'` defined via duality
pairing `⟨ℋ_D[u]^* v, q⟩ = ⟪Λ_{α,D}(𝒜) v, Λ_{α,D}(𝒜) (ℋ[u] q)⟫_{L²(∂Ω)}`. -/
def hrAdjointLift {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)) :
    BoundaryL2 Ω →L[ℝ] StrongDual ℝ (LinftySpace Ω) :=
  (adjointPairForm
    ((hrdtnMap hd hΩ ΓD hΓD hαd hαn hA).comp (forwardOp hd hΩ hA Bτ_y))).comp
    (hrdtnMap hd hΩ ΓD hΓD hαd hαn hA)

/-- Definitional unfolding of `hrAdjointLift`. -/
theorem hrAdjointLift_def {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)) :
    hrAdjointLift hd hΩ ΓD hΓD hαd hαn hA Bτ_y =
      (adjointPairForm
        ((hrdtnMap hd hΩ ΓD hΓD hαd hαn hA).comp (forwardOp hd hΩ hA Bτ_y))).comp
        (hrdtnMap hd hΩ ΓD hΓD hαd hαn hA) := rfl

/-- Evaluation of the HR-DtN lifting operator `⟨ℋ_D[u]^* v, q⟩`. -/
@[simp, grind =]
theorem hrAdjointLift_apply {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (v : BoundaryL2 Ω) (q : LinftySpace Ω) :
    hrAdjointLift hd hΩ ΓD hΓD hαd hαn hA Bτ_y v q =
      ⟪hrdtnMap hd hΩ ΓD hΓD hαd hαn hA v,
        hrdtnMap hd hΩ ΓD hΓD hαd hαn hA (forwardOp hd hΩ hA Bτ_y q)⟫_ℝ := by
  rw [hrAdjointLift_def, ContinuousLinearMap.comp_apply, adjointPairForm_apply,
    ContinuousLinearMap.comp_apply]

/-- HR-DtN Gramian operator `𝒢_D[u] = ℋ_D[u]^* ∘ ℋ[u] : L^∞(Ω) →L[ℝ] (L^∞(Ω))'`. -/
def hrGramian {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)) :
    LinftySpace Ω →L[ℝ] StrongDual ℝ (LinftySpace Ω) :=
  (hrAdjointLift hd hΩ ΓD hΓD hαd hαn hA Bτ_y).comp (forwardOp hd hΩ hA Bτ_y)

/-- Definitional unfolding of `hrGramian`. -/
theorem hrGramian_def {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)) :
    hrGramian hd hΩ ΓD hΓD hαd hαn hA Bτ_y =
      (hrAdjointLift hd hΩ ΓD hΓD hαd hαn hA Bτ_y).comp (forwardOp hd hΩ hA Bτ_y) := rfl

/-- Evaluation of the HR-DtN Gramian `⟨𝒢_D[u] u₁, u₂⟩`. -/
@[simp, grind =]
theorem hrGramian_apply {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (u q : LinftySpace Ω) :
    hrGramian hd hΩ ΓD hΓD hαd hαn hA Bτ_y u q =
      ⟪hrdtnMap hd hΩ ΓD hΓD hαd hαn hA (forwardOp hd hΩ hA Bτ_y u),
        hrdtnMap hd hΩ ΓD hΓD hαd hαn hA (forwardOp hd hΩ hA Bτ_y q)⟫_ℝ := by
  rw [hrGramian_def, ContinuousLinearMap.comp_apply, hrAdjointLift_apply]

/-- Symmetry of the HR-DtN Gramian pairing. -/
theorem hrGramian_symm {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (u q : LinftySpace Ω) :
    hrGramian hd hΩ ΓD hΓD hαd hαn hA Bτ_y u q =
      hrGramian hd hΩ ΓD hΓD hαd hαn hA Bτ_y q u := by
  rw [hrGramian_apply, hrGramian_apply, real_inner_comm]

/-- Quadratic identity `⟨𝒢_D[u] q, q⟩ = ‖Λ_{α,D}(𝒜) (ℋ[u] q)‖_{L²(∂Ω)}²`. -/
theorem hrGramian_self_eq_norm_sq {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (q : LinftySpace Ω) :
    hrGramian hd hΩ ΓD hΓD hαd hαn hA Bτ_y q q =
      ‖hrdtnMap hd hΩ ΓD hΓD hαd hαn hA (forwardOp hd hΩ hA Bτ_y q)‖ ^ 2 := by
  rw [hrGramian_apply, real_inner_self_eq_norm_sq]

/-- Positive semidefiniteness `0 ≤ ⟨𝒢_D[u] q, q⟩` of the HR-DtN Gramian. -/
theorem hrGramian_self_nonneg {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (q : LinftySpace Ω) :
    0 ≤ hrGramian hd hΩ ΓD hΓD hαd hαn hA Bτ_y q q := by
  rw [hrGramian_self_eq_norm_sq]
  exact sq_nonneg _

/-- Variational characterization of a solution `(w₂, p₂)` to the adjoint HR-DtN saddle-point
system with input `p₁ ∈ L²(∂Ω)`. -/
def IsHRDtNAdjointSolution {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) (αd αn : ℝ)
    (𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (p₁ : BoundaryL2 Ω) (w₂ : H1Space Ω) (p₂ : BoundaryL2 Ω) : Prop :=
  (∀ z : H1Space Ω, 𝒜 z w₂ + ⟪p₂, traceOp hd hΩ z⟫_ℝ = 0) ∧
    (∀ q : BoundaryL2 Ω,
      -⟪traceOp hd hΩ w₂, q⟫_ℝ + ⟪hrWeightMul Ω ΓD hΓD αd αn p₂, q⟫_ℝ = ⟪p₁, q⟫_ℝ)

/-- Definitional unfolding of `IsHRDtNAdjointSolution`. -/
theorem isHRDtNAdjointSolution_def {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) (αd αn : ℝ)
    (𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (p₁ : BoundaryL2 Ω) (w₂ : H1Space Ω) (p₂ : BoundaryL2 Ω) :
    IsHRDtNAdjointSolution hd hΩ ΓD hΓD αd αn 𝒜 p₁ w₂ p₂ ↔
      (∀ z : H1Space Ω, 𝒜 z w₂ + ⟪p₂, traceOp hd hΩ z⟫_ℝ = 0) ∧
        (∀ q : BoundaryL2 Ω,
          -⟪traceOp hd hΩ w₂, q⟫_ℝ + ⟪hrWeightMul Ω ΓD hΓD αd αn p₂, q⟫_ℝ = ⟪p₁, q⟫_ℝ) :=
  Iff.rfl

/-- Unfolded characterization of `IsHRDtNAdjointSolution`. -/
@[simp, grind =]
theorem isHRDtNAdjointSolution_iff {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) (αd αn : ℝ)
    (𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (p₁ : BoundaryL2 Ω) (w₂ : H1Space Ω) (p₂ : BoundaryL2 Ω) :
    IsHRDtNAdjointSolution hd hΩ ΓD hΓD αd αn 𝒜 p₁ w₂ p₂ ↔
      (∀ z : H1Space Ω, 𝒜 z w₂ + ⟪p₂, traceOp hd hΩ z⟫_ℝ = 0) ∧
        (∀ q : BoundaryL2 Ω,
          -⟪traceOp hd hΩ w₂, q⟫_ℝ + ⟪hrWeightMul Ω ΓD hΓD αd αn p₂, q⟫_ℝ = ⟪p₁, q⟫_ℝ) :=
  Iff.rfl

/-- Flipping a coercive bilinear form preserves coercivity with the same constant. -/
theorem isCoercive_flip {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E →L[ℝ] StrongDual ℝ E} (hB : IsCoercive B) : IsCoercive B.flip := by
  obtain ⟨c, hc, hle⟩ := hB
  exact ⟨c, hc, fun w ↦ by simpa [ContinuousLinearMap.flip_apply] using hle w⟩

/-- Equivalence between solving the adjoint HR-DtN system `(w₂, p₂)` for `𝒜` and solving the
primal HR-DtN system `(-w₂, p₂)` for the transposed operator `𝒜.flip`. -/
theorem isHRDtNAdjointSolution_iff_isHRDtNSolution_flip {d : ℕ} (hd : 0 < d)
    {Ω : Opens (Euclid d)} (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD) (αd αn : ℝ)
    (𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (p₁ : BoundaryL2 Ω) (w₂ : H1Space Ω) (p₂ : BoundaryL2 Ω) :
    IsHRDtNAdjointSolution hd hΩ ΓD hΓD αd αn 𝒜 p₁ w₂ p₂ ↔
      IsHRDtNSolution hd hΩ ΓD hΓD αd αn 𝒜.flip p₁ (-w₂) p₂ := by
  rw [isHRDtNAdjointSolution_iff, isHRDtNSolution_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor
  · intro z
    rw [ContinuousLinearMap.flip_apply, map_neg]
    linarith [h1 z]
  · intro q
    rw [map_neg, inner_neg_left]
    exact h2 q
  · intro z
    have hz := h1 z
    rw [ContinuousLinearMap.flip_apply, map_neg] at hz
    linarith
  · intro q
    have hq := h2 q
    rwa [map_neg, inner_neg_left] at hq

/-- Adjoint state solution operator `p₁ ↦ w₂` for the adjoint HR-DtN system. -/
def hrdtnAdjointState {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜) :
    BoundaryL2 Ω →L[ℝ] H1Space Ω :=
  -(hrdtnState hd hΩ ΓD hΓD hαd hαn (isCoercive_flip hA))

/-- Definitional unfolding of `hrdtnAdjointState`. -/
theorem hrdtnAdjointState_def {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜) :
    hrdtnAdjointState hd hΩ ΓD hΓD hαd hαn hA =
      -(hrdtnState hd hΩ ΓD hΓD hαd hαn (isCoercive_flip hA)) := rfl

/-- Evaluation of `hrdtnAdjointState`. -/
theorem hrdtnAdjointState_apply {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (p₁ : BoundaryL2 Ω) :
    hrdtnAdjointState hd hΩ ΓD hΓD hαd hαn hA p₁ =
      -(hrdtnState hd hΩ ΓD hΓD hαd hαn (isCoercive_flip hA) p₁) := rfl

/-- Adjoint boundary solution operator `p₁ ↦ p₂ = Λ_{α,D}(𝒜^*) p₁` for the adjoint HR-DtN
system. -/
def hrdtnAdjointDual {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜) :
    BoundaryL2 Ω →L[ℝ] BoundaryL2 Ω :=
  hrdtnMap hd hΩ ΓD hΓD hαd hαn (isCoercive_flip hA)

/-- Definitional unfolding of `hrdtnAdjointDual`. -/
theorem hrdtnAdjointDual_def {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜) :
    hrdtnAdjointDual hd hΩ ΓD hΓD hαd hαn hA =
      hrdtnMap hd hΩ ΓD hΓD hαd hαn (isCoercive_flip hA) := rfl

/-- Evaluation of `hrdtnAdjointDual`. -/
theorem hrdtnAdjointDual_apply {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (p₁ : BoundaryL2 Ω) :
    hrdtnAdjointDual hd hΩ ΓD hΓD hαd hαn hA p₁ =
      hrdtnMap hd hΩ ΓD hΓD hαd hαn (isCoercive_flip hA) p₁ := rfl

/-- The pair `(hrdtnAdjointState p₁, hrdtnAdjointDual p₁)` solves the adjoint HR-DtN system. -/
theorem isHRDtNAdjointSolution_hrdtnAdjointState_hrdtnAdjointDual {d : ℕ} (hd : 0 < d)
    {Ω : Opens (Euclid d)} (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (p₁ : BoundaryL2 Ω) :
    IsHRDtNAdjointSolution hd hΩ ΓD hΓD αd αn 𝒜 p₁
      (hrdtnAdjointState hd hΩ ΓD hΓD hαd hαn hA p₁)
      (hrdtnAdjointDual hd hΩ ΓD hΓD hαd hαn hA p₁) := by
  rw [isHRDtNAdjointSolution_iff_isHRDtNSolution_flip, hrdtnAdjointState_apply, neg_neg,
    hrdtnAdjointDual_apply]
  exact isHRDtNSolution_hrdtnState_hrdtnMap hd hΩ ΓD hΓD hαd hαn (isCoercive_flip hA) p₁

/-- Uniqueness of the state component `w₂` in the adjoint HR-DtN system. -/
theorem eq_hrdtnAdjointState_of_isHRDtNAdjointSolution {d : ℕ} (hd : 0 < d)
    {Ω : Opens (Euclid d)} (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    {p₁ : BoundaryL2 Ω} {w₂ : H1Space Ω} {p₂ : BoundaryL2 Ω}
    (hsol : IsHRDtNAdjointSolution hd hΩ ΓD hΓD αd αn 𝒜 p₁ w₂ p₂) :
    w₂ = hrdtnAdjointState hd hΩ ΓD hΓD hαd hαn hA p₁ := by
  rw [isHRDtNAdjointSolution_iff_isHRDtNSolution_flip] at hsol
  have heq := eq_hrdtnState_of_isHRDtNSolution hd hΩ ΓD hΓD hαd hαn (isCoercive_flip hA) hsol
  rw [hrdtnAdjointState_apply]
  exact neg_eq_iff_eq_neg.mp heq

/-- Uniqueness of the boundary component `p₂` in the adjoint HR-DtN system. -/
theorem eq_hrdtnAdjointDual_of_isHRDtNAdjointSolution {d : ℕ} (hd : 0 < d)
    {Ω : Opens (Euclid d)} (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    {p₁ : BoundaryL2 Ω} {w₂ : H1Space Ω} {p₂ : BoundaryL2 Ω}
    (hsol : IsHRDtNAdjointSolution hd hΩ ΓD hΓD αd αn 𝒜 p₁ w₂ p₂) :
    p₂ = hrdtnAdjointDual hd hΩ ΓD hΓD hαd hαn hA p₁ := by
  rw [isHRDtNAdjointSolution_iff_isHRDtNSolution_flip] at hsol
  exact eq_hrdtnMap_of_isHRDtNSolution hd hΩ ΓD hΓD hαd hαn (isCoercive_flip hA) hsol

/-- Existence and uniqueness of the solution pair `(w₂, p₂)` to the adjoint HR-DtN system. -/
theorem existsUnique_hrdtnAdjointSolution {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (p₁ : BoundaryL2 Ω) :
    ∃! x : H1Space Ω × BoundaryL2 Ω,
      IsHRDtNAdjointSolution hd hΩ ΓD hΓD αd αn 𝒜 p₁ x.1 x.2 := by
  refine ⟨(hrdtnAdjointState hd hΩ ΓD hΓD hαd hαn hA p₁,
      hrdtnAdjointDual hd hΩ ΓD hΓD hαd hαn hA p₁),
    isHRDtNAdjointSolution_hrdtnAdjointState_hrdtnAdjointDual hd hΩ ΓD hΓD hαd hαn hA p₁, ?_⟩
  rintro ⟨w₂, p₂⟩ hsol
  exact Prod.ext
    (eq_hrdtnAdjointState_of_isHRDtNAdjointSolution hd hΩ ΓD hΓD hαd hαn hA hsol)
    (eq_hrdtnAdjointDual_of_isHRDtNAdjointSolution hd hΩ ΓD hΓD hαd hαn hA hsol)

/-- Adjoint relation `⟪p₁, Λ_{α,D}(𝒜) ṽ⟫ = ⟪p₂, ṽ⟫` whenever `(w₂, p₂)` solves the adjoint
HR-DtN system with datum `p₁`. -/
theorem inner_hrdtnMap_eq_of_isHRDtNAdjointSolution {d : ℕ} (hd : 0 < d)
    {Ω : Opens (Euclid d)} (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    {p₁ : BoundaryL2 Ω} {w₂ : H1Space Ω} {p₂ : BoundaryL2 Ω}
    (h2 : IsHRDtNAdjointSolution hd hΩ ΓD hΓD αd αn 𝒜 p₁ w₂ p₂)
    (vtilde : BoundaryL2 Ω) :
    ⟪p₁, hrdtnMap hd hΩ ΓD hΓD hαd hαn hA vtilde⟫_ℝ = ⟪p₂, vtilde⟫_ℝ := by
  obtain ⟨h2a, h2b⟩ := h2
  let wtilde := hrdtnState hd hΩ ΓD hΓD hαd hαn hA vtilde
  let ptilde := hrdtnMap hd hΩ ΓD hΓD hαd hαn hA vtilde
  obtain ⟨hsa, hsb⟩ := isHRDtNSolution_hrdtnState_hrdtnMap hd hΩ ΓD hΓD hαd hαn hA vtilde
  have htr_w2 : ⟪traceOp hd hΩ w₂, ptilde⟫_ℝ = 𝒜 wtilde w₂ := by
    have hzw := hsa w₂
    rw [real_inner_comm] at hzw
    linarith
  have hA_wt : -𝒜 wtilde w₂ = ⟪p₂, traceOp hd hΩ wtilde⟫_ℝ := by
    have haw := h2a wtilde
    linarith
  have hwt_symm : ⟪hrWeightMul Ω ΓD hΓD αd αn p₂, ptilde⟫_ℝ =
      ⟪hrWeightMul Ω ΓD hΓD αd αn ptilde, p₂⟫_ℝ := by
    rw [inner_hrWeightMul_left, real_inner_comm p₂]
  have htr_wt : ⟪p₂, traceOp hd hΩ wtilde⟫_ℝ = ⟪traceOp hd hΩ wtilde, p₂⟫_ℝ :=
    real_inner_comm _ _
  calc ⟪p₁, ptilde⟫_ℝ
      = -⟪traceOp hd hΩ w₂, ptilde⟫_ℝ + ⟪hrWeightMul Ω ΓD hΓD αd αn p₂, ptilde⟫_ℝ :=
        (h2b ptilde).symm
    _ = -𝒜 wtilde w₂ + ⟪hrWeightMul Ω ΓD hΓD αd αn p₂, ptilde⟫_ℝ := by rw [htr_w2]
    _ = ⟪traceOp hd hΩ wtilde, p₂⟫_ℝ + ⟪hrWeightMul Ω ΓD hΓD αd αn ptilde, p₂⟫_ℝ := by
        rw [hA_wt, htr_wt, hwt_symm]
    _ = ⟪vtilde, p₂⟫_ℝ := hsb p₂
    _ = ⟪p₂, vtilde⟫_ℝ := real_inner_comm _ _

/-- Two-problem realization of the HR-DtN lifting operator: given solutions `(w₁, p₁)` of the
primal HR-DtN system with datum `v` and `(w₂, p₂)` of the adjoint HR-DtN system with datum `p₁`,
the lifting satisfies `ℋ_D[u]^* v = -ℬ_τ[y(u)]^* w₂`. -/
theorem lemma2 {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    {v : BoundaryL2 Ω} {w₁ : H1Space Ω} {p₁ : BoundaryL2 Ω}
    {w₂ : H1Space Ω} {p₂ : BoundaryL2 Ω}
    (h1 : IsHRDtNSolution hd hΩ ΓD hΓD αd αn 𝒜 v w₁ p₁)
    (h2 : IsHRDtNAdjointSolution hd hΩ ΓD hΓD αd αn 𝒜 p₁ w₂ p₂) :
    hrAdjointLift hd hΩ ΓD hΓD hαd hαn hA Bτ_y v = -(adjointTransposeOp Bτ_y w₂) := by
  have hp1 : p₁ = hrdtnMap hd hΩ ΓD hΓD hαd hαn hA v :=
    eq_hrdtnMap_of_isHRDtNSolution hd hΩ ΓD hΓD hαd hαn hA h1
  ext q
  rw [hrAdjointLift_apply, neg_apply, adjointTransposeOp_apply, ← hp1,
    inner_hrdtnMap_eq_of_isHRDtNAdjointSolution hd hΩ ΓD hΓD hαd hαn hA h2, forwardOp_apply]
  have h2a := h2.1 (hA.solutionOfFunctional (Bτ_y q))
  have hAq : 𝒜 (hA.solutionOfFunctional (Bτ_y q)) w₂ = Bτ_y q w₂ :=
    hA.apply_solutionOfFunctional_eq (Bτ_y q) w₂
  linarith

/-- Direct evaluation of `ℋ_D[u]^* v` via the canonical HR-DtN primal and adjoint solvers. -/
theorem hrAdjointLift_eq_neg_adjointTransposeOp {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (v : BoundaryL2 Ω) :
    hrAdjointLift hd hΩ ΓD hΓD hαd hαn hA Bτ_y v =
      -(adjointTransposeOp Bτ_y
        (hrdtnAdjointState hd hΩ ΓD hΓD hαd hαn hA
          (hrdtnMap hd hΩ ΓD hΓD hαd hαn hA v))) :=
  lemma2 hd hΩ ΓD hΓD hαd hαn hA Bτ_y
    (isHRDtNSolution_hrdtnState_hrdtnMap hd hΩ ΓD hΓD hαd hαn hA v)
    (isHRDtNAdjointSolution_hrdtnAdjointState_hrdtnAdjointDual hd hΩ ΓD hΓD hαd hαn hA
      (hrdtnMap hd hΩ ΓD hΓD hαd hαn hA v))

end HRAdjointAndGramian

end Papers.arxiv_2511_08171
