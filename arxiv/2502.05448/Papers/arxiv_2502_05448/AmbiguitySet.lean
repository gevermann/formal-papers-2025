module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Wu, Chao Ning, "Distributionally
   Robust Model Predictive Control with Mixture of Gaussian Processes", arXiv:2502.05448 (v1),
   https://arxiv.org/abs/2502.05448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.DistributionallyRobust.WassersteinTailRisk
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.Basic

/-!
# Constraint Sets, State-Dependent Moment Ambiguity Sets, and DR-CVaR Constraints

This module formalizes the geometric constraint sets, state-dependent local and mixture moment
ambiguity sets, shifted one-step state ambiguity sets, and distributionally robust Conditional
Value-at-Risk ($\mathrm{DR\text{-}CVaR}$) constraints of Sections II and IV.A of Jingyi Wu and
Chao Ning, *Distributionally Robust Model Predictive Control with Mixture of Gaussian Processes*
(`arXiv:2502.05448v1`), under standard Lean axioms:

1. **Box state/disturbance sets and polyhedral input sets**: `boxSet`, `coordInterval`, and
   `polyhedralSet`, together with membership characterizations, nonemptiness criteria, convexity,
   closedness, compactness of boxes, interior characterization at the origin, and the polyhedral
   representation of arbitrary boxes (`boxSet_eq_polyhedralSet`).
2. **Local state-dependent moment ambiguity sets**: `localAmbiguitySet`, capturing probability
   measures concentrated on a coordinate support set $W_\tau \subseteq \mathbb{R}$ with prescribed
   mean $\mu$ and variance upper bound $\Sigma$, along with the second-moment identity
   $\int \xi^2 \, d\rho = \int (\xi - \mu)^2 \, d\rho + \mu^2 \le \Sigma + \mu^2$, Dirac
   feasibility, interval nonemptiness, and convexity.
3. **Mixture and shifted one-step state ambiguity sets**: `mixtureAmbiguitySet` (weighted
   Minkowski combination of local moment ambiguity sets) and `shiftedStateAmbiguitySet`
   (pushforward under $\xi \mapsto z_\tau + \xi$), together with probability-measure preservation,
   support concentration, moment bounds, interval nonemptiness, and convexity.
4. **$\mathrm{DR\text{-}CVaR}$ constraints and Rockafellar–Uryasev variational equivalence**:
   `boundSign`, `cvarLossFun`, and `SatisfiesDRCVaRConstraint`, together with exact equivalences
   to worst-case Expected Shortfall (`satisfiesDRCVaRConstraint_iff_rvExpectedShortfall`) and the
   shifted Rockafellar–Uryasev variational objective (`satisfiesDRCVaRConstraint_iff_cvarShiftObj`),
   the Nemirovski–Shapiro chance-constraint guarantee
   (`chanceConstraint_of_satisfiesDRCVaRConstraint`), and a concrete non-degenerate two-mode
   mixture witness (`exists_nondegenerate_mixture_drCVaR_witness`).

## Main declarations

- `Papers.arxiv_2502_05448.boxSet`, `Papers.arxiv_2502_05448.coordInterval`,
  `Papers.arxiv_2502_05448.polyhedralSet`, `Papers.arxiv_2502_05448.nonempty_boxSet_iff`,
  `Papers.arxiv_2502_05448.convex_boxSet`, `Papers.arxiv_2502_05448.isClosed_boxSet`,
  `Papers.arxiv_2502_05448.isCompact_boxSet`, `Papers.arxiv_2502_05448.convex_polyhedralSet`,
  `Papers.arxiv_2502_05448.isClosed_polyhedralSet`,
  `Papers.arxiv_2502_05448.boxSet_eq_polyhedralSet`.
- `Papers.arxiv_2502_05448.localAmbiguitySet`,
  `Papers.arxiv_2502_05448.secondMoment_eq_add_sq`,
  `Papers.arxiv_2502_05448.secondMoment_le_of_mem_localAmbiguitySet`,
  `Papers.arxiv_2502_05448.dirac_mem_localAmbiguitySet`,
  `Papers.arxiv_2502_05448.nonempty_localAmbiguitySet_Icc_iff`,
  `Papers.arxiv_2502_05448.convex_localAmbiguitySet`.
- `Papers.arxiv_2502_05448.mixtureAmbiguitySet`,
  `Papers.arxiv_2502_05448.shiftedStateAmbiguitySet`,
  `Papers.arxiv_2502_05448.isProbabilityMeasure_of_mem_mixtureAmbiguitySet`,
  `Papers.arxiv_2502_05448.isProbabilityMeasure_of_mem_shiftedStateAmbiguitySet`,
  `Papers.arxiv_2502_05448.compl_null_of_mem_mixtureAmbiguitySet`,
  `Papers.arxiv_2502_05448.nonempty_mixtureAmbiguitySet_Icc_iff`,
  `Papers.arxiv_2502_05448.convex_mixtureAmbiguitySet`.
- `Papers.arxiv_2502_05448.boundSign`, `Papers.arxiv_2502_05448.cvarLossFun`,
  `Papers.arxiv_2502_05448.SatisfiesDRCVaRConstraint`,
  `Papers.arxiv_2502_05448.satisfiesDRCVaRConstraint_iff_rvExpectedShortfall`,
  `Papers.arxiv_2502_05448.satisfiesDRCVaRConstraint_iff_cvarShiftObj`,
  `Papers.arxiv_2502_05448.chanceConstraint_of_satisfiesDRCVaRConstraint`,
  `Papers.arxiv_2502_05448.exists_nondegenerate_mixture_drCVaR_witness`.

## Source correspondence

Corresponds to Sections II and IV.A (and the Rockafellar–Uryasev step of Section IV.C) of
`main.tex` (`arXiv:2502.05448v1`):

- Section II (`\label{state_cons}`, lines 106 & 118): `boxSet`,
  `coordInterval`, `polyhedralSet`, `nonempty_boxSet_iff`, `convex_boxSet`, `isClosed_boxSet`,
  `isCompact_boxSet`, `zero_mem_interior_boxSet_iff`, `convex_polyhedralSet`,
  `isClosed_polyhedralSet`, `boxSet_eq_polyhedralSet`.
- Section II (`\label{DR-CVaR}`, lines 122–130) & Section IV.A (`\label{first}`,
  lines 239–246 & 280–283): `boundSign`, `cvarLossFun`, `SatisfiesDRCVaRConstraint`,
  `satisfiesDRCVaRConstraint_iff_rvExpectedShortfall`,
  `chanceConstraint_of_satisfiesDRCVaRConstraint`.
- Section IV.A (`\label{local_as}`, lines 219–227): `localAmbiguitySet`,
  `secondMoment_eq_add_sq`, `secondMoment_le_of_mem_localAmbiguitySet`,
  `dirac_mem_localAmbiguitySet`, `nonempty_localAmbiguitySet_Icc_iff`, `convex_localAmbiguitySet`.
- Section IV.A (`\label{mixed ambiguity set}`, lines 228–232 & 249): `mixtureAmbiguitySet`,
  `shiftedStateAmbiguitySet`, `isProbabilityMeasure_of_mem_mixtureAmbiguitySet`,
  `isProbabilityMeasure_of_mem_shiftedStateAmbiguitySet`, `compl_null_of_mem_mixtureAmbiguitySet`,
  `nonempty_mixtureAmbiguitySet_Icc_iff`, `convex_mixtureAmbiguitySet`.
- Section IV.C (`\label{CVaR def}`, lines 349–357): `satisfiesDRCVaRConstraint_iff_cvarShiftObj`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_05448

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Topology

/-! ### 1. Box State/Disturbance Sets and Polyhedral Input Sets -/

section ConstraintSets

/-- Coordinatewise closed box constraint set `[\tilde{x}_1, \tilde{x}_2] \subseteq \mathbb{R}^n`
in `EuclideanSpace ℝ (Fin n)`. -/
def boxSet {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ j : Fin n, x₁.ofLp j ≤ x.ofLp j ∧ x.ofLp j ≤ x₂.ofLp j}

/-- Definitional unfolding of `boxSet`. -/
theorem boxSet_def {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    boxSet x₁ x₂ = {x | ∀ j : Fin n, x₁.ofLp j ≤ x.ofLp j ∧ x.ofLp j ≤ x₂.ofLp j} :=
  rfl

/-- Membership characterization for `boxSet`. -/
@[simp, grind =]
theorem mem_boxSet_iff {n : ℕ} {x₁ x₂ x : EuclideanSpace ℝ (Fin n)} :
    x ∈ boxSet x₁ x₂ ↔ ∀ j : Fin n, x₁.ofLp j ≤ x.ofLp j ∧ x.ofLp j ≤ x₂.ofLp j :=
  Iff.rfl

/-- Preimage representation of `boxSet x₁ x₂` under `EuclideanSpace.equiv (Fin n) ℝ` as a
coordinatewise order interval `Set.Icc x₁.ofLp x₂.ofLp`. -/
theorem boxSet_eq_preimage_Icc {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    boxSet x₁ x₂ = (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' Set.Icc x₁.ofLp x₂.ofLp := by
  ext x
  simp [Pi.le_def, forall_and]

/-- Preimage representation of `boxSet x₁ x₂` under `EuclideanSpace.equiv (Fin n) ℝ` as a
product of one-dimensional closed intervals. -/
theorem boxSet_eq_preimage_pi_Icc {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    boxSet x₁ x₂ =
      (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹'
        Set.pi Set.univ fun j : Fin n ↦ Set.Icc (x₁.ofLp j) (x₂.ofLp j) := by
  rw [boxSet_eq_preimage_Icc, Set.pi_univ_Icc]

/-- Nonemptiness of `boxSet x₁ x₂` is equivalent to coordinatewise ordering `x₁ ≤ x₂`. -/
theorem nonempty_boxSet_iff {n : ℕ} {x₁ x₂ : EuclideanSpace ℝ (Fin n)} :
    (boxSet x₁ x₂).Nonempty ↔ ∀ j : Fin n, x₁.ofLp j ≤ x₂.ofLp j :=
  ⟨fun ⟨_, hx⟩ j ↦ (hx j).1.trans (hx j).2, fun h ↦ ⟨x₁, fun j ↦ ⟨le_rfl, h j⟩⟩⟩

/-- Every box set `boxSet x₁ x₂` is convex over `ℝ`. -/
theorem convex_boxSet {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (boxSet x₁ x₂) := by
  rw [boxSet_eq_preimage_Icc]
  exact (convex_Icc x₁.ofLp x₂.ofLp).linear_preimage
    (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap

/-- Every box set `boxSet x₁ x₂` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_boxSet {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    IsClosed (boxSet x₁ x₂) := by
  rw [boxSet_eq_preimage_Icc]
  exact isClosed_Icc.preimage (EuclideanSpace.equiv (Fin n) ℝ).continuous

/-- Every box set `boxSet x₁ x₂` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_boxSet {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    IsCompact (boxSet x₁ x₂) := by
  rw [boxSet_eq_preimage_pi_Icc]
  exact (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The origin belongs to `boxSet x₁ x₂` if and only if `x₁ ≤ 0 ≤ x₂` coordinatewise. -/
theorem zero_mem_boxSet_iff {n : ℕ} {x₁ x₂ : EuclideanSpace ℝ (Fin n)} :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ boxSet x₁ x₂ ↔
      ∀ j : Fin n, x₁.ofLp j ≤ 0 ∧ 0 ≤ x₂.ofLp j := by
  simp

/-- The origin belongs to the topological interior of `boxSet x₁ x₂` if and only if
`x₁ < 0 < x₂` coordinatewise. -/
theorem zero_mem_interior_boxSet_iff {n : ℕ} {x₁ x₂ : EuclideanSpace ℝ (Fin n)} :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (boxSet x₁ x₂) ↔
      ∀ j : Fin n, x₁.ofLp j < 0 ∧ 0 < x₂.ofLp j := by
  have hpre :
      (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph ⁻¹'
        interior (Set.pi Set.univ fun j : Fin n ↦ Set.Icc (x₁.ofLp j) (x₂.ofLp j)) =
      interior (boxSet x₁ x₂) := by
    rw [(EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.preimage_interior, boxSet_eq_preimage_pi_Icc]
    rfl
  rw [← hpre, interior_pi_set Set.finite_univ]
  simp [interior_Icc]

/-- Coordinate support interval `[\tilde{w}_1^{(\tau)}, \tilde{w}_2^{(\tau)}] \subseteq \mathbb{R}`
for disturbance component `\tau`. -/
def coordInterval {n : ℕ} (w₁ w₂ : EuclideanSpace ℝ (Fin n)) (τ : Fin n) : Set ℝ :=
  Set.Icc (w₁.ofLp τ) (w₂.ofLp τ)

/-- Definitional unfolding of `coordInterval`. -/
theorem coordInterval_def {n : ℕ} (w₁ w₂ : EuclideanSpace ℝ (Fin n)) (τ : Fin n) :
    coordInterval w₁ w₂ τ = Set.Icc (w₁.ofLp τ) (w₂.ofLp τ) :=
  rfl

/-- Membership characterization for `coordInterval`. -/
@[simp, grind =]
theorem mem_coordInterval_iff {n : ℕ} {w₁ w₂ : EuclideanSpace ℝ (Fin n)} {τ : Fin n} {ξ : ℝ} :
    ξ ∈ coordInterval w₁ w₂ τ ↔ w₁.ofLp τ ≤ ξ ∧ ξ ≤ w₂.ofLp τ :=
  Iff.rfl

/-- Every coordinate support interval `coordInterval w₁ w₂ τ` is Borel measurable. -/
theorem measurableSet_coordInterval {n : ℕ} (w₁ w₂ : EuclideanSpace ℝ (Fin n)) (τ : Fin n) :
    MeasurableSet (coordInterval w₁ w₂ τ) :=
  measurableSet_Icc

/-- Every coordinate support interval `coordInterval w₁ w₂ τ` is compact. -/
theorem isCompact_coordInterval {n : ℕ} (w₁ w₂ : EuclideanSpace ℝ (Fin n)) (τ : Fin n) :
    IsCompact (coordInterval w₁ w₂ τ) :=
  isCompact_Icc

/-- Every coordinate support interval `coordInterval w₁ w₂ τ` is convex over `ℝ`. -/
theorem convex_coordInterval {n : ℕ} (w₁ w₂ : EuclideanSpace ℝ (Fin n)) (τ : Fin n) :
    Convex ℝ (coordInterval w₁ w₂ τ) :=
  convex_Icc (w₁.ofLp τ) (w₂.ofLp τ)

/-- Nonemptiness of `coordInterval w₁ w₂ τ` is equivalent to `w₁.ofLp τ ≤ w₂.ofLp τ`. -/
theorem nonempty_coordInterval_iff {n : ℕ} {w₁ w₂ : EuclideanSpace ℝ (Fin n)} {τ : Fin n} :
    (coordInterval w₁ w₂ τ).Nonempty ↔ w₁.ofLp τ ≤ w₂.ofLp τ :=
  Set.nonempty_Icc

/-- A vector belongs to `boxSet w₁ w₂` if and only if each coordinate belongs to
`coordInterval w₁ w₂ τ`. -/
theorem mem_boxSet_iff_forall_coordInterval {n : ℕ} {w₁ w₂ w : EuclideanSpace ℝ (Fin n)} :
    w ∈ boxSet w₁ w₂ ↔ ∀ τ : Fin n, w.ofLp τ ∈ coordInterval w₁ w₂ τ :=
  Iff.rfl

/-- Polyhedral input constraint set `\{u \in \mathbb{R}^m \mid H u \le h\}` in
`EuclideanSpace ℝ (Fin m)`. -/
def polyhedralSet {m p : ℕ} (H : Matrix (Fin p) (Fin m) ℝ) (h : Fin p → ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {u | ∀ r : Fin p, (H *ᵥ u.ofLp) r ≤ h r}

/-- Definitional unfolding of `polyhedralSet`. -/
theorem polyhedralSet_def {m p : ℕ} (H : Matrix (Fin p) (Fin m) ℝ) (h : Fin p → ℝ) :
    polyhedralSet H h = {u | ∀ r : Fin p, (H *ᵥ u.ofLp) r ≤ h r} :=
  rfl

/-- Membership characterization for `polyhedralSet`. -/
@[simp, grind =]
theorem mem_polyhedralSet_iff {m p : ℕ} {H : Matrix (Fin p) (Fin m) ℝ} {h : Fin p → ℝ}
    {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ polyhedralSet H h ↔ ∀ r : Fin p, (H *ᵥ u.ofLp) r ≤ h r :=
  Iff.rfl

/-- Preimage representation of `polyhedralSet H h` via `Matrix.matrixPolyhedron H h`. -/
theorem polyhedralSet_eq_preimage_matrixPolyhedron {m p : ℕ}
    (H : Matrix (Fin p) (Fin m) ℝ) (h : Fin p → ℝ) :
    polyhedralSet H h = (EuclideanSpace.equiv (Fin m) ℝ) ⁻¹' Matrix.matrixPolyhedron H h := by
  ext u
  simp [Pi.le_def, PiLp.coe_continuousLinearEquiv]

/-- Every polyhedral set `polyhedralSet H h` is convex over `ℝ`. -/
theorem convex_polyhedralSet {m p : ℕ} (H : Matrix (Fin p) (Fin m) ℝ) (h : Fin p → ℝ) :
    Convex ℝ (polyhedralSet H h) := by
  rw [polyhedralSet_eq_preimage_matrixPolyhedron]
  exact (Matrix.convex_matrixPolyhedron H h).linear_preimage
    (EuclideanSpace.equiv (Fin m) ℝ).toLinearMap

/-- Every polyhedral set `polyhedralSet H h` is closed in `EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_polyhedralSet {m p : ℕ} (H : Matrix (Fin p) (Fin m) ℝ) (h : Fin p → ℝ) :
    IsClosed (polyhedralSet H h) := by
  rw [polyhedralSet_eq_preimage_matrixPolyhedron]
  exact (Matrix.isClosed_matrixPolyhedron H h).preimage
    (EuclideanSpace.equiv (Fin m) ℝ).continuous

/-- The origin belongs to `polyhedralSet H h` if and only if `0 ≤ h` componentwise. -/
theorem zero_mem_polyhedralSet_iff {m p : ℕ} {H : Matrix (Fin p) (Fin m) ℝ} {h : Fin p → ℝ} :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ polyhedralSet H h ↔ ∀ r : Fin p, 0 ≤ h r := by
  simp

/-- Every box set `boxSet x₁ x₂` in `EuclideanSpace ℝ (Fin n)` is a polyhedral set with `n + n`
linear inequalities. -/
theorem boxSet_eq_polyhedralSet {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    ∃ (p : ℕ) (H : Matrix (Fin p) (Fin n) ℝ) (h : Fin p → ℝ),
      boxSet x₁ x₂ = polyhedralSet H h := by
  let H : Matrix (Fin (n + n)) (Fin n) ℝ :=
    Matrix.of (Fin.addCases (fun j k ↦ (1 : Matrix (Fin n) (Fin n) ℝ) j k)
      (fun j k ↦ -(1 : Matrix (Fin n) (Fin n) ℝ) j k))
  let h : Fin (n + n) → ℝ := Fin.addCases x₂.ofLp (-x₁.ofLp)
  refine ⟨n + n, H, h, ?_⟩
  ext u
  simp only [mem_boxSet_iff, mem_polyhedralSet_iff, Fin.forall_fin_add, h, Fin.addCases_left,
    Fin.addCases_right, ← forall_and]
  refine forall_congr' fun j ↦ ?_
  have h1 : (H *ᵥ u.ofLp) (Fin.castAdd n j) = u.ofLp j := by
    have hrow : ∀ k : Fin n, H (Fin.castAdd n j) k = (1 : Matrix (Fin n) (Fin n) ℝ) j k :=
      fun k ↦ by
        dsimp only [H]
        rw [Matrix.of_apply, Fin.addCases_left]
    rw [Matrix.mulVec, dotProduct]
    simp_rw [hrow]
    change ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ u.ofLp) j = u.ofLp j
    simp
  have h2 : (H *ᵥ u.ofLp) (Fin.natAdd n j) = -u.ofLp j := by
    have hrow : ∀ k : Fin n, H (Fin.natAdd n j) k = -(1 : Matrix (Fin n) (Fin n) ℝ) j k :=
      fun k ↦ by
        dsimp only [H]
        rw [Matrix.of_apply, Fin.addCases_right]
    rw [Matrix.mulVec, dotProduct]
    simp_rw [hrow]
    change (-(1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ u.ofLp) j = -u.ofLp j
    rw [Matrix.neg_mulVec, Matrix.one_mulVec]
    rfl
  rw [h1, h2]
  simp only [Pi.neg_apply, neg_le_neg_iff]
  exact and_comm

end ConstraintSets

/-! ### 2. Local State-Dependent Moment Ambiguity Set -/

section LocalAmbiguitySet

/-- Local state-dependent moment ambiguity set `\mathcal{W}_{\tau,j}(\mathbb{W}, x^*)`:
Borel probability measures on `ℝ` concentrated on the coordinate support set `Wτ` with finite
first and second moments, mean `μ`, and variance bounded above by `sigma`. -/
def localAmbiguitySet (Wτ : Set ℝ) (μ sigma : ℝ) : Set (Measure ℝ) :=
  {ρ : Measure ℝ | IsProbabilityMeasure ρ ∧ ρ Wτᶜ = 0 ∧
    Integrable (fun ξ : ℝ ↦ ξ) ρ ∧ Integrable (fun ξ : ℝ ↦ ξ ^ 2) ρ ∧
    (∫ ξ : ℝ, ξ ∂ρ) = μ ∧ (∫ ξ : ℝ, (ξ - μ) ^ 2 ∂ρ) ≤ sigma}

/-- Definitional unfolding of `localAmbiguitySet`. -/
theorem localAmbiguitySet_def (Wτ : Set ℝ) (μ sigma : ℝ) :
    localAmbiguitySet Wτ μ sigma =
      {ρ : Measure ℝ | IsProbabilityMeasure ρ ∧ ρ Wτᶜ = 0 ∧
        Integrable (fun ξ : ℝ ↦ ξ) ρ ∧ Integrable (fun ξ : ℝ ↦ ξ ^ 2) ρ ∧
        (∫ ξ : ℝ, ξ ∂ρ) = μ ∧ (∫ ξ : ℝ, (ξ - μ) ^ 2 ∂ρ) ≤ sigma} :=
  rfl

/-- Membership characterization for `localAmbiguitySet`. -/
@[simp, grind =]
theorem mem_localAmbiguitySet_iff {Wτ : Set ℝ} {μ sigma : ℝ} {ρ : Measure ℝ} :
    ρ ∈ localAmbiguitySet Wτ μ sigma ↔
      IsProbabilityMeasure ρ ∧ ρ Wτᶜ = 0 ∧
        Integrable (fun ξ : ℝ ↦ ξ) ρ ∧ Integrable (fun ξ : ℝ ↦ ξ ^ 2) ρ ∧
        (∫ ξ : ℝ, ξ ∂ρ) = μ ∧ (∫ ξ : ℝ, (ξ - μ) ^ 2 ∂ρ) ≤ sigma :=
  Iff.rfl

/-- Every measure `ρ ∈ localAmbiguitySet Wτ μ sigma` is concentrated almost everywhere on `Wτ`. -/
theorem ae_mem_of_mem_localAmbiguitySet {Wτ : Set ℝ} {μ sigma : ℝ} {ρ : Measure ℝ}
    (hρ : ρ ∈ localAmbiguitySet Wτ μ sigma) : ∀ᵐ ξ ∂ρ, ξ ∈ Wτ :=
  ae_iff.mpr hρ.2.1

/-- Set integration over `Wτ` coincides with full-space integration for every
`ρ ∈ localAmbiguitySet Wτ μ sigma`. -/
theorem setIntegral_eq_integral_of_mem_localAmbiguitySet {Wτ : Set ℝ} {μ sigma : ℝ} {ρ : Measure ℝ}
    (hρ : ρ ∈ localAmbiguitySet Wτ μ sigma) (f : ℝ → ℝ) :
    (∫ ξ in Wτ, f ξ ∂ρ) = ∫ ξ : ℝ, f ξ ∂ρ := by
  rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_of_mem_localAmbiguitySet hρ)]

/-- Centered squared deviations `(ξ - μ) ^ 2` are integrable under every
`ρ ∈ localAmbiguitySet Wτ μ sigma`. -/
theorem integrable_sub_sq_of_mem_localAmbiguitySet {Wτ : Set ℝ} {μ sigma : ℝ} {ρ : Measure ℝ}
    (hρ : ρ ∈ localAmbiguitySet Wτ μ sigma) :
    Integrable (fun ξ : ℝ ↦ (ξ - μ) ^ 2) ρ := by
  have : IsProbabilityMeasure ρ := hρ.1
  have h1 : Integrable (fun ξ : ℝ ↦ ξ) ρ := hρ.2.2.1
  have h2 : Integrable (fun ξ : ℝ ↦ ξ ^ 2) ρ := hρ.2.2.2.1
  have heq : (fun ξ : ℝ ↦ (ξ - μ) ^ 2) = fun ξ : ℝ ↦ ξ ^ 2 - 2 * μ * ξ + μ ^ 2 := by
    ext ξ
    ring
  rw [heq]
  exact (h2.sub (h1.const_mul (2 * μ))).add (integrable_const (μ ^ 2))

/-- Exact second-moment identity `∫ ξ ^ 2 dρ = ∫ (ξ - μ) ^ 2 dρ + μ ^ 2` for every measure
`ρ ∈ localAmbiguitySet Wτ μ sigma`. -/
theorem secondMoment_eq_add_sq {Wτ : Set ℝ} {μ sigma : ℝ} {ρ : Measure ℝ}
    (hρ : ρ ∈ localAmbiguitySet Wτ μ sigma) :
    (∫ ξ : ℝ, ξ ^ 2 ∂ρ) = (∫ ξ : ℝ, (ξ - μ) ^ 2 ∂ρ) + μ ^ 2 := by
  have : IsProbabilityMeasure ρ := hρ.1
  have h1 : Integrable (fun ξ : ℝ ↦ ξ) ρ := hρ.2.2.1
  have hmean : (∫ ξ : ℝ, ξ ∂ρ) = μ := hρ.2.2.2.2.1
  have hsub : Integrable (fun ξ : ℝ ↦ (ξ - μ) ^ 2) ρ :=
    integrable_sub_sq_of_mem_localAmbiguitySet hρ
  have hid : (fun ξ : ℝ ↦ ξ ^ 2) = fun ξ : ℝ ↦ (ξ - μ) ^ 2 + (2 * μ * ξ - μ ^ 2) := by
    ext ξ
    ring
  have hlin : Integrable (fun ξ : ℝ ↦ 2 * μ * ξ - μ ^ 2) ρ :=
    (h1.const_mul (2 * μ)).sub (integrable_const (μ ^ 2))
  rw [hid, integral_add hsub hlin, integral_sub (h1.const_mul (2 * μ)) (integrable_const (μ ^ 2)),
    integral_const_mul, hmean, integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-- Second-moment upper bound `∫ ξ ^ 2 dρ ≤ sigma + μ ^ 2` for every measure
`ρ ∈ localAmbiguitySet Wτ μ sigma`. -/
theorem secondMoment_le_of_mem_localAmbiguitySet {Wτ : Set ℝ} {μ sigma : ℝ} {ρ : Measure ℝ}
    (hρ : ρ ∈ localAmbiguitySet Wτ μ sigma) :
    (∫ ξ : ℝ, ξ ^ 2 ∂ρ) ≤ sigma + μ ^ 2 := by
  rw [secondMoment_eq_add_sq hρ]
  linarith [hρ.2.2.2.2.2]

/-- The Dirac point mass `Measure.dirac μ` belongs to `localAmbiguitySet Wτ μ sigma` whenever
`μ ∈ Wτ` and `0 ≤ sigma`. -/
theorem dirac_mem_localAmbiguitySet {Wτ : Set ℝ} {μ sigma : ℝ} (hμ : μ ∈ Wτ) (hsigma : 0 ≤ sigma) :
    Measure.dirac μ ∈ localAmbiguitySet Wτ μ sigma := by
  refine ⟨Measure.dirac.isProbabilityMeasure, ?_, integrable_dirac eNorm_lt_top,
    integrable_dirac eNorm_lt_top, ?_, ?_⟩
  · simp [Measure.dirac_apply, hμ]
  · simp [integral_dirac]
  · simp [integral_dirac, hsigma]

/-- For a closed interval support `Set.Icc a b`, `localAmbiguitySet (Set.Icc a b) μ sigma` is
nonempty if and only if `μ ∈ Set.Icc a b` and `0 ≤ sigma`. -/
theorem nonempty_localAmbiguitySet_Icc_iff {a b μ sigma : ℝ} :
    (localAmbiguitySet (Set.Icc a b) μ sigma).Nonempty ↔ μ ∈ Set.Icc a b ∧ 0 ≤ sigma := by
  constructor
  · rintro ⟨ρ, hρ⟩
    have : IsProbabilityMeasure ρ := hρ.1
    have hae : ∀ᵐ ξ ∂ρ, ξ ∈ Set.Icc a b := ae_mem_of_mem_localAmbiguitySet hρ
    have h1 : Integrable (fun ξ : ℝ ↦ ξ) ρ := hρ.2.2.1
    have hmean : (∫ ξ : ℝ, ξ ∂ρ) = μ := hρ.2.2.2.2.1
    have ha : a ≤ μ := by
      have hle := integral_mono_ae (integrable_const a) h1 (hae.mono fun ξ hξ ↦ hξ.1)
      simpa [hmean] using hle
    have hb : μ ≤ b := by
      have hle := integral_mono_ae h1 (integrable_const b) (hae.mono fun ξ hξ ↦ hξ.2)
      simpa [hmean] using hle
    have hsigma : 0 ≤ sigma :=
      (integral_nonneg fun ξ ↦ sq_nonneg (ξ - μ)).trans hρ.2.2.2.2.2
    exact ⟨⟨ha, hb⟩, hsigma⟩
  · rintro ⟨hμ, hsigma⟩
    exact ⟨Measure.dirac μ, dirac_mem_localAmbiguitySet hμ hsigma⟩

/-- Convex combinations `ENNReal.ofReal u • ρ₁ + ENNReal.ofReal v • ρ₂` with `u, v ≥ 0` and
`u + v = 1` preserve membership in `localAmbiguitySet Wτ μ sigma`. -/
theorem ennreal_smul_add_mem_localAmbiguitySet {Wτ : Set ℝ} {μ sigma : ℝ} {ρ₁ ρ₂ : Measure ℝ}
    (h₁ : ρ₁ ∈ localAmbiguitySet Wτ μ sigma) (h₂ : ρ₂ ∈ localAmbiguitySet Wτ μ sigma)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    ENNReal.ofReal u • ρ₁ + ENNReal.ofReal v • ρ₂ ∈ localAmbiguitySet Wτ μ sigma := by
  have : IsProbabilityMeasure ρ₁ := h₁.1
  have : IsProbabilityMeasure ρ₂ := h₂.1
  have hprob : IsProbabilityMeasure (ENNReal.ofReal u • ρ₁ + ENNReal.ofReal v • ρ₂) := ⟨by
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add hu hv, huv, ENNReal.ofReal_one]⟩
  have hsupp : (ENNReal.ofReal u • ρ₁ + ENNReal.ofReal v • ρ₂) Wτᶜ = 0 := by
    simp [add_apply, smul_apply, h₁.2.1, h₂.2.1]
  have hint1 : Integrable (fun ξ : ℝ ↦ ξ) (ENNReal.ofReal u • ρ₁ + ENNReal.ofReal v • ρ₂) :=
    (h₁.2.2.1.smul_measure ENNReal.ofReal_ne_top).add_measure
      (h₂.2.2.1.smul_measure ENNReal.ofReal_ne_top)
  have hint2 :
      Integrable (fun ξ : ℝ ↦ ξ ^ 2) (ENNReal.ofReal u • ρ₁ + ENNReal.ofReal v • ρ₂) :=
    (h₁.2.2.2.1.smul_measure ENNReal.ofReal_ne_top).add_measure
      (h₂.2.2.2.1.smul_measure ENNReal.ofReal_ne_top)
  have hmean :
      (∫ ξ : ℝ, ξ ∂(ENNReal.ofReal u • ρ₁ + ENNReal.ofReal v • ρ₂)) = μ := by
    rw [integral_add_measure (h₁.2.2.1.smul_measure ENNReal.ofReal_ne_top)
      (h₂.2.2.1.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hu,
      ENNReal.toReal_ofReal hv, smul_eq_mul, smul_eq_mul, h₁.2.2.2.2.1, h₂.2.2.2.2.1]
    calc
      u * μ + v * μ = (u + v) * μ := by ring
      _ = μ := by rw [huv, one_mul]
  have hvar :
      (∫ ξ : ℝ, (ξ - μ) ^ 2 ∂(ENNReal.ofReal u • ρ₁ + ENNReal.ofReal v • ρ₂)) ≤ sigma := by
    have hsub₁ := integrable_sub_sq_of_mem_localAmbiguitySet h₁
    have hsub₂ := integrable_sub_sq_of_mem_localAmbiguitySet h₂
    rw [integral_add_measure (hsub₁.smul_measure ENNReal.ofReal_ne_top)
      (hsub₂.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hu,
      ENNReal.toReal_ofReal hv, smul_eq_mul, smul_eq_mul]
    calc
      u * (∫ ξ : ℝ, (ξ - μ) ^ 2 ∂ρ₁) + v * (∫ ξ : ℝ, (ξ - μ) ^ 2 ∂ρ₂) ≤
          u * sigma + v * sigma :=
        add_le_add (mul_le_mul_of_nonneg_left h₁.2.2.2.2.2 hu)
          (mul_le_mul_of_nonneg_left h₂.2.2.2.2.2 hv)
      _ = (u + v) * sigma := by ring
      _ = sigma := by rw [huv, one_mul]
  exact ⟨hprob, hsupp, hint1, hint2, hmean, hvar⟩

/-- Every local state-dependent moment ambiguity set `localAmbiguitySet Wτ μ sigma` is convex
over `ℝ≥0`. -/
theorem convex_localAmbiguitySet (Wτ : Set ℝ) (μ sigma : ℝ) :
    Convex ℝ≥0 (localAmbiguitySet Wτ μ sigma) := by
  intro ρ₁ h₁ ρ₂ h₂ a b _ _ hab
  have hab' : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hsmul : a • ρ₁ + b • ρ₂ =
      ENNReal.ofReal (a : ℝ) • ρ₁ + ENNReal.ofReal (b : ℝ) • ρ₂ := by
    simp [Measure.coe_nnreal_smul]
  rw [hsmul]
  exact ennreal_smul_add_mem_localAmbiguitySet h₁ h₂ a.coe_nonneg b.coe_nonneg hab'

end LocalAmbiguitySet

/-! ### 3. Mixture State-Dependent Ambiguity Set and Shifted One-Step Ambiguity Set -/

section MixtureAmbiguitySet

/-- Mixture state-dependent ambiguity set `\mathcal{W}_\tau(x^*)`: weighted Minkowski
combination `\sum_{j=1}^{M} \gamma_j \mathcal{W}_{\tau,j}(\mathbb{W}, x^*)` of local moment
ambiguity sets. -/
def mixtureAmbiguitySet {M : ℕ} (γ : Fin M → ℝ) (Wτ : Set ℝ) (μ sigma : Fin M → ℝ) :
    Set (Measure ℝ) :=
  {P : Measure ℝ | ∃ ρ : Fin M → Measure ℝ,
    (∀ j : Fin M, ρ j ∈ localAmbiguitySet Wτ (μ j) (sigma j)) ∧
    P = ∑ j : Fin M, ENNReal.ofReal (γ j) • ρ j}

/-- Definitional unfolding of `mixtureAmbiguitySet`. -/
theorem mixtureAmbiguitySet_def {M : ℕ} (γ : Fin M → ℝ) (Wτ : Set ℝ) (μ sigma : Fin M → ℝ) :
    mixtureAmbiguitySet γ Wτ μ sigma =
      {P : Measure ℝ | ∃ ρ : Fin M → Measure ℝ,
        (∀ j : Fin M, ρ j ∈ localAmbiguitySet Wτ (μ j) (sigma j)) ∧
        P = ∑ j : Fin M, ENNReal.ofReal (γ j) • ρ j} :=
  rfl

/-- Membership characterization for `mixtureAmbiguitySet`. -/
@[simp, grind =]
theorem mem_mixtureAmbiguitySet_iff {M : ℕ} {γ : Fin M → ℝ} {Wτ : Set ℝ} {μ sigma : Fin M → ℝ}
    {P : Measure ℝ} :
    P ∈ mixtureAmbiguitySet γ Wτ μ sigma ↔
      ∃ ρ : Fin M → Measure ℝ,
        (∀ j : Fin M, ρ j ∈ localAmbiguitySet Wτ (μ j) (sigma j)) ∧
        P = ∑ j : Fin M, ENNReal.ofReal (γ j) • ρ j :=
  Iff.rfl

/-- Shifted one-step state ambiguity set `Q_\tau(x_{1|t})`: pushforward of
`mixtureAmbiguitySet γ Wτ μ sigma` under the affine state transition `\xi \mapsto z_\tau + \xi`. -/
def shiftedStateAmbiguitySet {M : ℕ} (zτ : ℝ) (γ : Fin M → ℝ) (Wτ : Set ℝ)
    (μ sigma : Fin M → ℝ) : Set (Measure ℝ) :=
  {Q : Measure ℝ | ∃ P ∈ mixtureAmbiguitySet γ Wτ μ sigma, Q = P.map (fun ξ : ℝ ↦ zτ + ξ)}

/-- Definitional unfolding of `shiftedStateAmbiguitySet`. -/
theorem shiftedStateAmbiguitySet_def {M : ℕ} (zτ : ℝ) (γ : Fin M → ℝ) (Wτ : Set ℝ)
    (μ sigma : Fin M → ℝ) :
    shiftedStateAmbiguitySet zτ γ Wτ μ sigma =
      {Q : Measure ℝ | ∃ P ∈ mixtureAmbiguitySet γ Wτ μ sigma, Q = P.map (fun ξ : ℝ ↦ zτ + ξ)} :=
  rfl

/-- Membership characterization for `shiftedStateAmbiguitySet`. -/
@[simp, grind =]
theorem mem_shiftedStateAmbiguitySet_iff {M : ℕ} {zτ : ℝ} {γ : Fin M → ℝ} {Wτ : Set ℝ}
    {μ sigma : Fin M → ℝ} {Q : Measure ℝ} :
    Q ∈ shiftedStateAmbiguitySet zτ γ Wτ μ sigma ↔
      ∃ P ∈ mixtureAmbiguitySet γ Wτ μ sigma, Q = P.map (fun ξ : ℝ ↦ zτ + ξ) :=
  Iff.rfl

/-- Every measure `P ∈ mixtureAmbiguitySet γ Wτ μ sigma` is a finite measure. -/
theorem isFiniteMeasure_of_mem_mixtureAmbiguitySet {M : ℕ} {γ : Fin M → ℝ} {Wτ : Set ℝ}
    {μ sigma : Fin M → ℝ} {P : Measure ℝ} (hP : P ∈ mixtureAmbiguitySet γ Wτ μ sigma) :
    IsFiniteMeasure P := by
  obtain ⟨ρ, hρ, rfl⟩ := hP
  have hfin : ∀ j : Fin M, IsFiniteMeasure (ENNReal.ofReal (γ j) • ρ j) := fun j ↦ by
    have : IsProbabilityMeasure (ρ j) := (hρ j).1
    exact ⟨by simp [smul_apply, ENNReal.ofReal_lt_top]⟩
  exact inferInstance

/-- When the mixture weights `γ` lie on the probability simplex (`0 ≤ γ j` and `∑ j, γ j = 1`),
every measure `P ∈ mixtureAmbiguitySet γ Wτ μ sigma` is a Borel probability measure. -/
theorem isProbabilityMeasure_of_mem_mixtureAmbiguitySet {M : ℕ} {γ : Fin M → ℝ} {Wτ : Set ℝ}
    {μ sigma : Fin M → ℝ} (hγ : ∀ j : Fin M, 0 ≤ γ j) (hγ_sum : ∑ j : Fin M, γ j = 1)
    {P : Measure ℝ} (hP : P ∈ mixtureAmbiguitySet γ Wτ μ sigma) :
    IsProbabilityMeasure P := by
  obtain ⟨ρ, hρ, rfl⟩ := hP
  refine ⟨?_⟩
  rw [sum_apply]
  have hterm : ∀ j : Fin M, (ENNReal.ofReal (γ j) • ρ j) Set.univ = ENNReal.ofReal (γ j) :=
    fun j ↦ by
      have : IsProbabilityMeasure (ρ j) := (hρ j).1
      simp [smul_apply]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hγ j, hγ_sum, ENNReal.ofReal_one]

/-- When the mixture weights `γ` lie on the probability simplex, every shifted state measure
`Q ∈ shiftedStateAmbiguitySet zτ γ Wτ μ sigma` is a Borel probability measure. -/
theorem isProbabilityMeasure_of_mem_shiftedStateAmbiguitySet {M : ℕ} {zτ : ℝ} {γ : Fin M → ℝ}
    {Wτ : Set ℝ} {μ sigma : Fin M → ℝ} (hγ : ∀ j : Fin M, 0 ≤ γ j)
    (hγ_sum : ∑ j : Fin M, γ j = 1) {Q : Measure ℝ}
    (hQ : Q ∈ shiftedStateAmbiguitySet zτ γ Wτ μ sigma) :
    IsProbabilityMeasure Q := by
  obtain ⟨P, hP, rfl⟩ := hQ
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_mixtureAmbiguitySet hγ hγ_sum hP
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr ‹_›

/-- Every measure `P ∈ mixtureAmbiguitySet γ Wτ μ sigma` assigns zero measure to `Wτᶜ`. -/
theorem compl_null_of_mem_mixtureAmbiguitySet {M : ℕ} {γ : Fin M → ℝ} {Wτ : Set ℝ}
    {μ sigma : Fin M → ℝ} {P : Measure ℝ} (hP : P ∈ mixtureAmbiguitySet γ Wτ μ sigma) :
    P Wτᶜ = 0 := by
  obtain ⟨ρ, hρ, rfl⟩ := hP
  rw [sum_apply]
  simp [smul_apply, fun j ↦ (hρ j).2.1]

/-- Every measure `P ∈ mixtureAmbiguitySet γ Wτ μ sigma` is concentrated almost everywhere on
`Wτ`. -/
theorem ae_mem_of_mem_mixtureAmbiguitySet {M : ℕ} {γ : Fin M → ℝ} {Wτ : Set ℝ}
    {μ sigma : Fin M → ℝ} {P : Measure ℝ} (hP : P ∈ mixtureAmbiguitySet γ Wτ μ sigma) :
    ∀ᵐ ξ ∂P, ξ ∈ Wτ :=
  ae_iff.mpr (compl_null_of_mem_mixtureAmbiguitySet hP)

/-- The identity function `ξ ↦ ξ` is integrable under every
`P ∈ mixtureAmbiguitySet γ Wτ μ sigma`. -/
theorem integrable_id_of_mem_mixtureAmbiguitySet {M : ℕ} {γ : Fin M → ℝ} {Wτ : Set ℝ}
    {μ sigma : Fin M → ℝ} {P : Measure ℝ} (hP : P ∈ mixtureAmbiguitySet γ Wτ μ sigma) :
    Integrable (fun ξ : ℝ ↦ ξ) P := by
  obtain ⟨ρ, hρ, rfl⟩ := hP
  exact integrable_finsetSum_measure.mpr fun j _ ↦
    (hρ j).2.2.1.smul_measure ENNReal.ofReal_ne_top

/-- The square function `ξ ↦ ξ ^ 2` is integrable under every
`P ∈ mixtureAmbiguitySet γ Wτ μ sigma`. -/
theorem integrable_sq_of_mem_mixtureAmbiguitySet {M : ℕ} {γ : Fin M → ℝ} {Wτ : Set ℝ}
    {μ sigma : Fin M → ℝ} {P : Measure ℝ} (hP : P ∈ mixtureAmbiguitySet γ Wτ μ sigma) :
    Integrable (fun ξ : ℝ ↦ ξ ^ 2) P := by
  obtain ⟨ρ, hρ, rfl⟩ := hP
  exact integrable_finsetSum_measure.mpr fun j _ ↦
    (hρ j).2.2.2.1.smul_measure ENNReal.ofReal_ne_top

/-- Exact first-moment identity `∫ ξ dP = ∑ j, γ j * μ j` for every
`P ∈ mixtureAmbiguitySet γ Wτ μ sigma` with nonnegative weights `γ`. -/
theorem integral_id_of_mem_mixtureAmbiguitySet {M : ℕ} {γ : Fin M → ℝ} {Wτ : Set ℝ}
    {μ sigma : Fin M → ℝ} (hγ : ∀ j : Fin M, 0 ≤ γ j) {P : Measure ℝ}
    (hP : P ∈ mixtureAmbiguitySet γ Wτ μ sigma) :
    (∫ ξ : ℝ, ξ ∂P) = ∑ j : Fin M, γ j * μ j := by
  obtain ⟨ρ, hρ, rfl⟩ := hP
  rw [integral_finsetSum_measure fun j _ ↦ (hρ j).2.2.1.smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hγ j), smul_eq_mul, (hρ j).2.2.2.2.1]

/-- Second-moment upper bound `∫ ξ ^ 2 dP ≤ ∑ j, γ j * (sigma j + (μ j) ^ 2)` for every
`P ∈ mixtureAmbiguitySet γ Wτ μ sigma` with nonnegative weights `γ`. -/
theorem secondMoment_le_of_mem_mixtureAmbiguitySet {M : ℕ} {γ : Fin M → ℝ} {Wτ : Set ℝ}
    {μ sigma : Fin M → ℝ} (hγ : ∀ j : Fin M, 0 ≤ γ j) {P : Measure ℝ}
    (hP : P ∈ mixtureAmbiguitySet γ Wτ μ sigma) :
    (∫ ξ : ℝ, ξ ^ 2 ∂P) ≤ ∑ j : Fin M, γ j * (sigma j + (μ j) ^ 2) := by
  obtain ⟨ρ, hρ, rfl⟩ := hP
  rw [integral_finsetSum_measure fun j _ ↦ (hρ j).2.2.2.1.smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hγ j), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (secondMoment_le_of_mem_localAmbiguitySet (hρ j)) (hγ j)

/-- For a closed interval support `Set.Icc a b`, `mixtureAmbiguitySet γ (Set.Icc a b) μ sigma` is
nonempty if and only if every component satisfies `μ j ∈ Set.Icc a b` and `0 ≤ sigma j`. -/
theorem nonempty_mixtureAmbiguitySet_Icc_iff {M : ℕ} (γ : Fin M → ℝ) (a b : ℝ)
    (μ sigma : Fin M → ℝ) :
    (mixtureAmbiguitySet γ (Set.Icc a b) μ sigma).Nonempty ↔
      ∀ j : Fin M, μ j ∈ Set.Icc a b ∧ 0 ≤ sigma j := by
  constructor
  · rintro ⟨_, ρ, hρ, rfl⟩ j
    exact nonempty_localAmbiguitySet_Icc_iff.mp ⟨ρ j, hρ j⟩
  · intro h
    refine ⟨∑ j : Fin M, ENNReal.ofReal (γ j) • Measure.dirac (μ j),
      fun j ↦ Measure.dirac (μ j),
      fun j ↦ dirac_mem_localAmbiguitySet (h j).1 (h j).2, rfl⟩

/-- For a closed interval support `Set.Icc a b`,
`shiftedStateAmbiguitySet zτ γ (Set.Icc a b) μ sigma` is nonempty if and only if every component
satisfies `μ j ∈ Set.Icc a b` and `0 ≤ sigma j`. -/
theorem nonempty_shiftedStateAmbiguitySet_Icc_iff {M : ℕ} (zτ : ℝ) (γ : Fin M → ℝ) (a b : ℝ)
    (μ sigma : Fin M → ℝ) :
    (shiftedStateAmbiguitySet zτ γ (Set.Icc a b) μ sigma).Nonempty ↔
      ∀ j : Fin M, μ j ∈ Set.Icc a b ∧ 0 ≤ sigma j := by
  rw [← nonempty_mixtureAmbiguitySet_Icc_iff γ a b μ sigma]
  exact ⟨fun ⟨_, P, hP, _⟩ ↦ ⟨P, hP⟩,
    fun ⟨P, hP⟩ ↦ ⟨P.map (fun ξ : ℝ ↦ zτ + ξ), P, hP, rfl⟩⟩

/-- Convex combinations `ENNReal.ofReal u • P₁ + ENNReal.ofReal v • P₂` with `u, v ≥ 0` and
`u + v = 1` preserve membership in `mixtureAmbiguitySet γ Wτ μ sigma`. -/
theorem ennreal_smul_add_mem_mixtureAmbiguitySet {M : ℕ} {γ : Fin M → ℝ} {Wτ : Set ℝ}
    {μ sigma : Fin M → ℝ} {P₁ P₂ : Measure ℝ}
    (h₁ : P₁ ∈ mixtureAmbiguitySet γ Wτ μ sigma) (h₂ : P₂ ∈ mixtureAmbiguitySet γ Wτ μ sigma)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    ENNReal.ofReal u • P₁ + ENNReal.ofReal v • P₂ ∈ mixtureAmbiguitySet γ Wτ μ sigma := by
  obtain ⟨ρ₁, hρ₁, rfl⟩ := h₁
  obtain ⟨ρ₂, hρ₂, rfl⟩ := h₂
  refine ⟨fun j ↦ ENNReal.ofReal u • ρ₁ j + ENNReal.ofReal v • ρ₂ j,
    fun j ↦ ennreal_smul_add_mem_localAmbiguitySet (hρ₁ j) (hρ₂ j) hu hv huv, ?_⟩
  have hterm : ∀ j : Fin M,
      ENNReal.ofReal (γ j) • (ENNReal.ofReal u • ρ₁ j + ENNReal.ofReal v • ρ₂ j) =
        ENNReal.ofReal u • (ENNReal.ofReal (γ j) • ρ₁ j) +
          ENNReal.ofReal v • (ENNReal.ofReal (γ j) • ρ₂ j) := fun j ↦ by
    rw [smul_add, smul_comm (ENNReal.ofReal (γ j)), smul_comm (ENNReal.ofReal (γ j))]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]

/-- Every mixture state-dependent ambiguity set `mixtureAmbiguitySet γ Wτ μ sigma` is convex
over `ℝ≥0`. -/
theorem convex_mixtureAmbiguitySet {M : ℕ} (γ : Fin M → ℝ) (Wτ : Set ℝ) (μ sigma : Fin M → ℝ) :
    Convex ℝ≥0 (mixtureAmbiguitySet γ Wτ μ sigma) := by
  intro P₁ h₁ P₂ h₂ a b _ _ hab
  have hab' : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hsmul : a • P₁ + b • P₂ =
      ENNReal.ofReal (a : ℝ) • P₁ + ENNReal.ofReal (b : ℝ) • P₂ := by
    simp [Measure.coe_nnreal_smul]
  rw [hsmul]
  exact ennreal_smul_add_mem_mixtureAmbiguitySet h₁ h₂ a.coe_nonneg b.coe_nonneg hab'

/-- Every shifted one-step state ambiguity set `shiftedStateAmbiguitySet zτ γ Wτ μ sigma` is convex
over `ℝ≥0`. -/
theorem convex_shiftedStateAmbiguitySet {M : ℕ} (zτ : ℝ) (γ : Fin M → ℝ) (Wτ : Set ℝ)
    (μ sigma : Fin M → ℝ) :
    Convex ℝ≥0 (shiftedStateAmbiguitySet zτ γ Wτ μ sigma) := by
  rintro _ ⟨P₁, h₁, rfl⟩ _ ⟨P₂, h₂, rfl⟩ a b ha hb hab
  have hmeas : Measurable (fun ξ : ℝ ↦ zτ + ξ) := by fun_prop
  refine ⟨a • P₁ + b • P₂, convex_mixtureAmbiguitySet γ Wτ μ sigma h₁ h₂ ha hb hab, ?_⟩
  rw [Measure.map_add _ _ hmeas, Measure.map_smul _ hmeas.aemeasurable,
    Measure.map_smul _ hmeas.aemeasurable]

end MixtureAmbiguitySet

/-! ### 4. DR-CVaR Risk Constraints and Rockafellar–Uryasev Equivalence -/

section DRCVaRConstraints

/-- Sign factor `(-1)^{i+1}` for `i : Fin 2`, giving `-1` for the lower state bound (`i = 0`)
and `+1` for the upper state bound (`i = 1`). -/
def boundSign (i : Fin 2) : ℝ := (-1 : ℝ) ^ (i.val + 1)

/-- Definitional unfolding of `boundSign`. -/
theorem boundSign_def (i : Fin 2) : boundSign i = (-1 : ℝ) ^ (i.val + 1) :=
  rfl

/-- Lower-bound sign `boundSign 0 = -1`. -/
@[simp, grind =]
theorem boundSign_zero : boundSign 0 = -1 := by
  norm_num [boundSign_def]

/-- Upper-bound sign `boundSign 1 = 1`. -/
@[simp, grind =]
theorem boundSign_one : boundSign 1 = 1 := by
  norm_num [boundSign_def]

/-- Squaring `boundSign i` yields `1`. -/
@[simp]
theorem boundSign_sq (i : Fin 2) : boundSign i ^ 2 = 1 := by
  fin_cases i <;> norm_num

/-- `boundSign i` is nonzero for every `i : Fin 2`. -/
theorem boundSign_ne_zero (i : Fin 2) : boundSign i ≠ 0 := by
  fin_cases i <;> norm_num

/-- One-dimensional affine constraint loss `(-1)^{i+1} (y - \tilde{x}_i^{(\tau)})`
associated with lower (`i = 0`) or upper (`i = 1`) box bound `xBoundτ`. -/
def cvarLossFun (i : Fin 2) (xBoundτ y : ℝ) : ℝ :=
  boundSign i * (y - xBoundτ)

/-- Definitional unfolding of `cvarLossFun`. -/
theorem cvarLossFun_def (i : Fin 2) (xBoundτ y : ℝ) :
    cvarLossFun i xBoundτ y = boundSign i * (y - xBoundτ) :=
  rfl

/-- Pointwise evaluation of `cvarLossFun`. -/
@[simp, grind =]
theorem cvarLossFun_apply (i : Fin 2) (xBoundτ y : ℝ) :
    cvarLossFun i xBoundτ y = boundSign i * (y - xBoundτ) :=
  rfl

/-- Affine shift decomposition of `cvarLossFun` evaluated at `zτ + ξ`. -/
theorem cvarLossFun_add (i : Fin 2) (xBoundτ zτ ξ : ℝ) :
    cvarLossFun i xBoundτ (zτ + ξ) =
      boundSign i * (zτ - xBoundτ) + boundSign i * ξ := by
  simp only [cvarLossFun_apply]
  ring

/-- Membership in `boxSet x₁ x₂` is equivalent to nonpositivity of `cvarLossFun 0` and
`cvarLossFun 1` in every coordinate. -/
theorem mem_boxSet_iff_cvarLossFun_le_zero {n : ℕ} {x₁ x₂ x : EuclideanSpace ℝ (Fin n)} :
    x ∈ boxSet x₁ x₂ ↔
      ∀ τ : Fin n,
        cvarLossFun 0 (x₁.ofLp τ) (x.ofLp τ) ≤ 0 ∧
          cvarLossFun 1 (x₂.ofLp τ) (x.ofLp τ) ≤ 0 := by
  simp only [mem_boxSet_iff, cvarLossFun_apply, boundSign_zero, boundSign_one]
  refine forall_congr' fun τ ↦ ?_
  constructor <;> intro h <;> constructor <;> linarith

/-- Under any measure `P ∈ mixtureAmbiguitySet γ Wτ μ sigma`, the shifted affine loss
`ξ ↦ cvarLossFun i xBoundτ (zτ + ξ)` is integrable. -/
theorem integrable_cvarLossFun_add_of_mem_mixtureAmbiguitySet {M : ℕ} {zτ xBoundτ : ℝ}
    {i : Fin 2} {γ : Fin M → ℝ} {Wτ : Set ℝ} {μ sigma : Fin M → ℝ} {P : Measure ℝ}
    (hP : P ∈ mixtureAmbiguitySet γ Wτ μ sigma) :
    Integrable (fun ξ : ℝ ↦ cvarLossFun i xBoundτ (zτ + ξ)) P := by
  have : IsFiniteMeasure P := isFiniteMeasure_of_mem_mixtureAmbiguitySet hP
  have hid : Integrable (fun ξ : ℝ ↦ ξ) P := integrable_id_of_mem_mixtureAmbiguitySet hP
  simp_rw [cvarLossFun_add]
  exact (integrable_const (boundSign i * (zτ - xBoundτ))).add (hid.const_mul (boundSign i))

/-- Under any shifted state measure `Q ∈ shiftedStateAmbiguitySet zτ γ Wτ μ sigma`, the affine loss
`cvarLossFun i xBoundτ` is integrable. -/
theorem integrable_cvarLossFun_of_mem_shiftedStateAmbiguitySet {M : ℕ} {zτ xBoundτ : ℝ}
    {i : Fin 2} {γ : Fin M → ℝ} {Wτ : Set ℝ} {μ sigma : Fin M → ℝ} {Q : Measure ℝ}
    (hQ : Q ∈ shiftedStateAmbiguitySet zτ γ Wτ μ sigma) :
    Integrable (cvarLossFun i xBoundτ) Q := by
  obtain ⟨P, hP, rfl⟩ := hQ
  have hcont : Continuous (fun y : ℝ ↦ cvarLossFun i xBoundτ y) := by
    simp only [cvarLossFun_apply]
    fun_prop
  exact (integrable_map_measure hcont.aestronglyMeasurable
    (by fun_prop : Continuous fun ξ : ℝ ↦ zτ + ξ).aemeasurable).mpr
    (integrable_cvarLossFun_add_of_mem_mixtureAmbiguitySet hP)

/-- Exact identity relating `ChanceConstrained.cvarShiftObj` on the pushed-forward measure
`P.map (fun ξ : ℝ ↦ zτ + ξ)` at `t = -β` to the Rockafellar–Uryasev excess-loss expectation
under `P`. -/
theorem cvarShiftObj_map_add_neg (P : Measure ℝ) (zτ xBoundτ ε β : ℝ) (i : Fin 2) :
    ChanceConstrained.cvarShiftObj (P.map (fun ξ : ℝ ↦ zτ + ξ))
      (cvarLossFun i xBoundτ) ε (-β) =
      β + ε⁻¹ * (∫ ξ : ℝ,
        max (boundSign i * (zτ - xBoundτ) + boundSign i * ξ - β) 0 ∂P) := by
  rw [ChanceConstrained.cvarShiftObj_apply]
  have hcont : Continuous (fun y : ℝ ↦ max (cvarLossFun i xBoundτ y + (-β)) 0) := by
    simp only [cvarLossFun_apply]
    fun_prop
  rw [integral_map (by fun_prop : Continuous fun ξ : ℝ ↦ zτ + ξ).aemeasurable
    hcont.aestronglyMeasurable]
  have harg : ∀ ξ : ℝ,
      max (cvarLossFun i xBoundτ (zτ + ξ) + -β) 0 =
        max (boundSign i * (zτ - xBoundτ) + boundSign i * ξ - β) 0 := fun ξ ↦ by
    congr 1
    rw [cvarLossFun_add]
    ring
  simp_rw [harg]
  ring

/-- Distributionally robust CVaR constraint for coordinate `\tau` and bound index `i : Fin 2`:
every shifted one-step state distribution `Q \in Q_\tau(x_{1|t})` is CVaR-feasible at risk level
`\varepsilon` for `cvarLossFun i xBoundτ`. -/
def SatisfiesDRCVaRConstraint {M : ℕ} (zτ xBoundτ ε : ℝ) (i : Fin 2) (γ : Fin M → ℝ)
    (Wτ : Set ℝ) (μ sigma : Fin M → ℝ) : Prop :=
  ChanceConstrained.IsDRCVaRFeasible
    (shiftedStateAmbiguitySet zτ γ Wτ μ sigma) (cvarLossFun i xBoundτ) ε

/-- Definitional unfolding of `SatisfiesDRCVaRConstraint`. -/
theorem satisfiesDRCVaRConstraint_def {M : ℕ} (zτ xBoundτ ε : ℝ) (i : Fin 2)
    (γ : Fin M → ℝ) (Wτ : Set ℝ) (μ sigma : Fin M → ℝ) :
    SatisfiesDRCVaRConstraint zτ xBoundτ ε i γ Wτ μ sigma ↔
      ChanceConstrained.IsDRCVaRFeasible
        (shiftedStateAmbiguitySet zτ γ Wτ μ sigma) (cvarLossFun i xBoundτ) ε :=
  Iff.rfl

/-- Characterization of `SatisfiesDRCVaRConstraint`. -/
@[simp, grind =]
theorem satisfiesDRCVaRConstraint_iff {M : ℕ} {zτ xBoundτ ε : ℝ} {i : Fin 2}
    {γ : Fin M → ℝ} {Wτ : Set ℝ} {μ sigma : Fin M → ℝ} :
    SatisfiesDRCVaRConstraint zτ xBoundτ ε i γ Wτ μ sigma ↔
      ∀ Q ∈ shiftedStateAmbiguitySet zτ γ Wτ μ sigma,
        ChanceConstrained.IsMeasureCVaRFeasible Q (cvarLossFun i xBoundτ) ε :=
  Iff.rfl

/-- Equivalence between `SatisfiesDRCVaRConstraint` and nonpositivity of worst-case Expected
Shortfall `ProbabilityTheory.rvExpectedShortfall Q (1 - ε) (cvarLossFun i xBoundτ)` over all
`Q ∈ shiftedStateAmbiguitySet zτ γ Wτ μ sigma`. -/
theorem satisfiesDRCVaRConstraint_iff_rvExpectedShortfall {M : ℕ} {zτ xBoundτ ε : ℝ}
    {i : Fin 2} {γ : Fin M → ℝ} {Wτ : Set ℝ} {μ sigma : Fin M → ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hγ : ∀ j : Fin M, 0 ≤ γ j)
    (hγ_sum : ∑ j : Fin M, γ j = 1) :
    SatisfiesDRCVaRConstraint zτ xBoundτ ε i γ Wτ μ sigma ↔
      ∀ Q ∈ shiftedStateAmbiguitySet zτ γ Wτ μ sigma,
        ProbabilityTheory.rvExpectedShortfall Q (1 - ε) (cvarLossFun i xBoundτ) ≤ 0 := by
  rw [satisfiesDRCVaRConstraint_iff]
  refine forall₂_congr fun Q hQ ↦ ?_
  have : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_shiftedStateAmbiguitySet hγ hγ_sum hQ
  rw [ChanceConstrained.isMeasureCVaRFeasible_iff_rvExpectedShortfall_le_zero hε]
  exact and_iff_right (integrable_cvarLossFun_of_mem_shiftedStateAmbiguitySet hQ)

/-- Rockafellar–Uryasev variational characterization of `SatisfiesDRCVaRConstraint`:
feasibility holds if and only if for every mixture disturbance law `P ∈ mixtureAmbiguitySet`,
there exists a threshold `β : ℝ` achieving nonpositive shifted excess-loss objective. -/
theorem satisfiesDRCVaRConstraint_iff_cvarShiftObj {M : ℕ} {zτ xBoundτ ε : ℝ}
    {i : Fin 2} {γ : Fin M → ℝ} {Wτ : Set ℝ} {μ sigma : Fin M → ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hγ : ∀ j : Fin M, 0 ≤ γ j)
    (hγ_sum : ∑ j : Fin M, γ j = 1) :
    SatisfiesDRCVaRConstraint zτ xBoundτ ε i γ Wτ μ sigma ↔
      ∀ P ∈ mixtureAmbiguitySet γ Wτ μ sigma,
        ∃ β : ℝ,
          β + ε⁻¹ * (∫ ξ : ℝ,
            max (boundSign i * (zτ - xBoundτ) + boundSign i * ξ - β) 0 ∂P) ≤ 0 := by
  rw [satisfiesDRCVaRConstraint_iff_rvExpectedShortfall hε hγ hγ_sum]
  constructor
  · intro h P hP
    let Q := P.map (fun ξ : ℝ ↦ zτ + ξ)
    have hQ : Q ∈ shiftedStateAmbiguitySet zτ γ Wτ μ sigma := ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure Q :=
      isProbabilityMeasure_of_mem_shiftedStateAmbiguitySet hγ hγ_sum hQ
    have hInt : Integrable (cvarLossFun i xBoundτ) Q :=
      integrable_cvarLossFun_of_mem_shiftedStateAmbiguitySet hQ
    obtain ⟨t, ht⟩ := (ChanceConstrained.isLeast_range_cvarShiftObj hInt hε).1
    refine ⟨-t, ?_⟩
    rw [← cvarShiftObj_map_add_neg, neg_neg]
    exact ht.trans_le (h Q hQ)
  · rintro h Q ⟨P, hP, rfl⟩
    have hQ : P.map (fun ξ : ℝ ↦ zτ + ξ) ∈ shiftedStateAmbiguitySet zτ γ Wτ μ sigma :=
      ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure (P.map (fun ξ : ℝ ↦ zτ + ξ)) :=
      isProbabilityMeasure_of_mem_shiftedStateAmbiguitySet hγ hγ_sum hQ
    have hInt : Integrable (cvarLossFun i xBoundτ) (P.map (fun ξ : ℝ ↦ zτ + ξ)) :=
      integrable_cvarLossFun_of_mem_shiftedStateAmbiguitySet hQ
    obtain ⟨β, hβ⟩ := h P hP
    have hle := (ChanceConstrained.isLeast_range_cvarShiftObj hInt hε).2 ⟨-β, rfl⟩
    rw [cvarShiftObj_map_add_neg] at hle
    exact hle.trans hβ

/-- Epsilon-slack Rockafellar–Uryasev characterization of `SatisfiesDRCVaRConstraint`:
the infimum over `β : ℝ` of the shifted excess-loss objective is `≤ 0` for every
`P ∈ mixtureAmbiguitySet γ Wτ μ sigma`. -/
theorem satisfiesDRCVaRConstraint_iff_forall_pos_exists_beta {M : ℕ} {zτ xBoundτ ε : ℝ}
    {i : Fin 2} {γ : Fin M → ℝ} {Wτ : Set ℝ} {μ sigma : Fin M → ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hγ : ∀ j : Fin M, 0 ≤ γ j)
    (hγ_sum : ∑ j : Fin M, γ j = 1) :
    SatisfiesDRCVaRConstraint zτ xBoundτ ε i γ Wτ μ sigma ↔
      ∀ P ∈ mixtureAmbiguitySet γ Wτ μ sigma,
        ∀ δ : ℝ, 0 < δ →
          ∃ β : ℝ,
            β + ε⁻¹ * (∫ ξ : ℝ,
              max (boundSign i * (zτ - xBoundτ) + boundSign i * ξ - β) 0 ∂P) ≤ δ := by
  rw [satisfiesDRCVaRConstraint_iff_rvExpectedShortfall hε hγ hγ_sum]
  constructor
  · intro h P hP δ hδ
    let Q := P.map (fun ξ : ℝ ↦ zτ + ξ)
    have hQ : Q ∈ shiftedStateAmbiguitySet zτ γ Wτ μ sigma := ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure Q :=
      isProbabilityMeasure_of_mem_shiftedStateAmbiguitySet hγ hγ_sum hQ
    have hInt : Integrable (cvarLossFun i xBoundτ) Q :=
      integrable_cvarLossFun_of_mem_shiftedStateAmbiguitySet hQ
    obtain ⟨t, ht⟩ := (ChanceConstrained.isLeast_range_cvarShiftObj hInt hε).1
    refine ⟨-t, ?_⟩
    rw [← cvarShiftObj_map_add_neg, neg_neg]
    linarith [ht, h Q hQ]
  · rintro h Q ⟨P, hP, rfl⟩
    have hQ : P.map (fun ξ : ℝ ↦ zτ + ξ) ∈ shiftedStateAmbiguitySet zτ γ Wτ μ sigma :=
      ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure (P.map (fun ξ : ℝ ↦ zτ + ξ)) :=
      isProbabilityMeasure_of_mem_shiftedStateAmbiguitySet hγ hγ_sum hQ
    have hInt : Integrable (cvarLossFun i xBoundτ) (P.map (fun ξ : ℝ ↦ zτ + ξ)) :=
      integrable_cvarLossFun_of_mem_shiftedStateAmbiguitySet hQ
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨β, hβ⟩ := h P hP δ hδ
    have hle := (ChanceConstrained.isLeast_range_cvarShiftObj hInt hε).2 ⟨-β, rfl⟩
    rw [cvarShiftObj_map_add_neg] at hle
    linarith

/-- Nemirovski–Shapiro conservative approximation: `SatisfiesDRCVaRConstraint` implies that
every shifted state distribution `Q ∈ shiftedStateAmbiguitySet zτ γ Wτ μ sigma` satisfies the
individual chance constraint `1 - ε ≤ Q.real {y | cvarLossFun i xBoundτ y ≤ 0}`. -/
theorem chanceConstraint_of_satisfiesDRCVaRConstraint {M : ℕ} {zτ xBoundτ ε : ℝ}
    {i : Fin 2} {γ : Fin M → ℝ} {Wτ : Set ℝ} {μ sigma : Fin M → ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hγ : ∀ j : Fin M, 0 ≤ γ j)
    (hγ_sum : ∑ j : Fin M, γ j = 1)
    (h : SatisfiesDRCVaRConstraint zτ xBoundτ ε i γ Wτ μ sigma) :
    ∀ Q ∈ shiftedStateAmbiguitySet zτ γ Wτ μ sigma,
      1 - ε ≤ Q.real {y | cvarLossFun i xBoundτ y ≤ 0} :=
  ChanceConstrained.drjcc_real_of_isDRCVaRFeasible
    (fun _ hQ ↦ isProbabilityMeasure_of_mem_shiftedStateAmbiguitySet hγ hγ_sum hQ) hε h

/-- Lower and upper coordinatewise chance-constraint guarantees implied by imposing
`SatisfiesDRCVaRConstraint` for both `i = 0` (`x₁`) and `i = 1` (`x₂`). -/
theorem chanceConstraint_Icc_of_satisfiesDRCVaRConstraint {M : ℕ} {zτ x₁τ x₂τ ε : ℝ}
    {γ : Fin M → ℝ} {Wτ : Set ℝ} {μ sigma : Fin M → ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hγ : ∀ j : Fin M, 0 ≤ γ j)
    (hγ_sum : ∑ j : Fin M, γ j = 1)
    (h₀ : SatisfiesDRCVaRConstraint zτ x₁τ ε 0 γ Wτ μ sigma)
    (h₁ : SatisfiesDRCVaRConstraint zτ x₂τ ε 1 γ Wτ μ sigma) :
    ∀ Q ∈ shiftedStateAmbiguitySet zτ γ Wτ μ sigma,
      1 - ε ≤ Q.real {y | x₁τ ≤ y} ∧ 1 - ε ≤ Q.real {y | y ≤ x₂τ} := by
  intro Q hQ
  have hlower := chanceConstraint_of_satisfiesDRCVaRConstraint hε hγ hγ_sum h₀ Q hQ
  have hupper := chanceConstraint_of_satisfiesDRCVaRConstraint hε hγ hγ_sum h₁ Q hQ
  have heq₀ : {y : ℝ | cvarLossFun 0 x₁τ y ≤ 0} = {y : ℝ | x₁τ ≤ y} := by
    ext y
    simp only [Set.mem_ofPred_eq, cvarLossFun_apply, boundSign_zero]
    constructor <;> intro h <;> linarith
  have heq₁ : {y : ℝ | cvarLossFun 1 x₂τ y ≤ 0} = {y : ℝ | y ≤ x₂τ} := by
    ext y
    simp only [Set.mem_ofPred_eq, cvarLossFun_apply, boundSign_one]
    constructor <;> intro h <;> linarith
  rw [heq₀] at hlower
  rw [heq₁] at hupper
  exact ⟨hlower, hupper⟩

end DRCVaRConstraints

/-! ### 5. Non-Degenerate Two-Mode Mixture Benchmark Witness -/

section NonVacuityWitness

private noncomputable def twoPointLocalMeasure (m : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • Measure.dirac (m - 1 / 4) +
    ENNReal.ofReal (1 / 2) • Measure.dirac (m + 1 / 4)

private lemma twoPointLocalMeasure_mem_localAmbiguitySet {m : ℝ}
    (hm : m ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    twoPointLocalMeasure m ∈ localAmbiguitySet (Set.Icc (-1 : ℝ) 1) m (1 / 8) := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : m - 1 / 4 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have h2 : m + 1 / 4 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hprob : IsProbabilityMeasure (twoPointLocalMeasure m) := ⟨by
    simp only [twoPointLocalMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add hhalf hhalf]
    norm_num⟩
  have hsupp : twoPointLocalMeasure m (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
    have hd1 : Measure.dirac (m - 1 / 4) (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
      rw [Measure.dirac_apply, Set.indicator_of_notMem (not_not.mpr h1)]
    have hd2 : Measure.dirac (m + 1 / 4) (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
      rw [Measure.dirac_apply, Set.indicator_of_notMem (not_not.mpr h2)]
    rw [twoPointLocalMeasure, add_apply, smul_apply, smul_apply, hd1, hd2]
    simp
  have hint_id : Integrable (fun ξ : ℝ ↦ ξ) (twoPointLocalMeasure m) :=
    ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
  have hint_sq : Integrable (fun ξ : ℝ ↦ ξ ^ 2) (twoPointLocalMeasure m) :=
    ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
  have hmean : (∫ ξ : ℝ, ξ ∂twoPointLocalMeasure m) = m := by
    simp only [twoPointLocalMeasure]
    rw [integral_add_measure
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hhalf,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
    ring
  have hvar : (∫ ξ : ℝ, (ξ - m) ^ 2 ∂twoPointLocalMeasure m) ≤ 1 / 8 := by
    simp only [twoPointLocalMeasure]
    rw [integral_add_measure
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hhalf,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
    norm_num
  exact ⟨hprob, hsupp, hint_id, hint_sq, hmean, hvar⟩

/-- Joint intended-domain non-vacuity witness: there exists a genuine bimodal mixture ambiguity set
with distinct component means (`-1/4 ≠ 1/4`), positive component variances (`1/8 > 0`), and a
non-Dirac bimodal distribution `P₀` with strictly positive variance (`∫ (ξ - 0)^2 dP₀ = 1/8`)
satisfying `SatisfiesDRCVaRConstraint` at risk tolerance `ε = 1/5` and yielding the
distributionally robust chance constraint `4/5 ≤ Q₀.real {y | cvarLossFun 1 2 y ≤ 0}`. -/
theorem exists_nondegenerate_mixture_drCVaR_witness :
    ∃ (γ μ sigma : Fin 2 → ℝ) (P₀ Q₀ : Measure ℝ),
      (∀ j : Fin 2, 0 ≤ γ j) ∧
      (∑ j : Fin 2, γ j) = 1 ∧
      μ 0 ≠ μ 1 ∧
      (∀ j : Fin 2, 0 < sigma j) ∧
      P₀ ∈ mixtureAmbiguitySet γ (Set.Icc (-1 : ℝ) 1) μ sigma ∧
      0 < (∫ ξ : ℝ, ξ ^ 2 ∂P₀) ∧
      Q₀ ∈ shiftedStateAmbiguitySet 0 γ (Set.Icc (-1 : ℝ) 1) μ sigma ∧
      SatisfiesDRCVaRConstraint 0 2 (1 / 5) 1 γ (Set.Icc (-1 : ℝ) 1) μ sigma ∧
      (4 / 5 : ℝ) ≤ Q₀.real {y | cvarLossFun 1 2 y ≤ 0} := by
  let γ : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let μ : Fin 2 → ℝ := ![-1 / 4, 1 / 4]
  let sigma : Fin 2 → ℝ := fun _ ↦ (1 / 8 : ℝ)
  let ρ : Fin 2 → Measure ℝ := fun j ↦ twoPointLocalMeasure (μ j)
  let P₀ : Measure ℝ := ∑ j : Fin 2, ENNReal.ofReal (γ j) • ρ j
  let Q₀ : Measure ℝ := P₀.map (fun ξ : ℝ ↦ (0 : ℝ) + ξ)
  have hγ : ∀ j : Fin 2, 0 ≤ γ j := fun _ ↦ by norm_num [γ]
  have hγ_sum : (∑ j : Fin 2, γ j) = 1 := by simp [γ]
  have hμ_ne : μ 0 ≠ μ 1 := by norm_num [μ]
  have hsigma_pos : ∀ j : Fin 2, 0 < sigma j := fun _ ↦ by norm_num [sigma]
  have hρ_mem : ∀ j : Fin 2, ρ j ∈ localAmbiguitySet (Set.Icc (-1 : ℝ) 1) (μ j) (sigma j) := by
    intro j
    fin_cases j
    · exact twoPointLocalMeasure_mem_localAmbiguitySet ⟨by norm_num [μ], by norm_num [μ]⟩
    · exact twoPointLocalMeasure_mem_localAmbiguitySet ⟨by norm_num [μ], by norm_num [μ]⟩
  have hP₀ : P₀ ∈ mixtureAmbiguitySet γ (Set.Icc (-1 : ℝ) 1) μ sigma := ⟨ρ, hρ_mem, rfl⟩
  have hQ₀ : Q₀ ∈ shiftedStateAmbiguitySet 0 γ (Set.Icc (-1 : ℝ) 1) μ sigma := ⟨P₀, hP₀, rfl⟩
  have hsecond : 0 < (∫ ξ : ℝ, ξ ^ 2 ∂P₀) := by
    have h0 : (∫ ξ : ℝ, ξ ^ 2 ∂ρ 0) = 1 / 8 := by
      simp only [ρ, μ, Matrix.cons_val_zero, twoPointLocalMeasure]
      rw [integral_add_measure
        ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
        integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
      norm_num
    have h1 : (∫ ξ : ℝ, ξ ^ 2 ∂ρ 1) = 1 / 8 := by
      simp only [ρ, μ, Matrix.cons_val_one, twoPointLocalMeasure]
      rw [integral_add_measure
        ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
        integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
      norm_num
    have hsum : (∫ ξ : ℝ, ξ ^ 2 ∂P₀) = 1 / 8 := by
      simp only [P₀]
      rw [integral_finsetSum_measure fun j _ ↦
        (hρ_mem j).2.2.2.1.smul_measure ENNReal.ofReal_ne_top, Fin.sum_univ_two,
        integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (hγ 0),
        smul_eq_mul, smul_eq_mul, h0, h1]
      norm_num [γ]
    linarith
  have hε : (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hdrcvar : SatisfiesDRCVaRConstraint 0 2 (1 / 5) 1 γ (Set.Icc (-1 : ℝ) 1) μ sigma := by
    rw [satisfiesDRCVaRConstraint_iff_cvarShiftObj hε hγ hγ_sum]
    intro P hP
    refine ⟨0, ?_⟩
    have hae : ∀ᵐ ξ ∂P, ξ ∈ Set.Icc (-1 : ℝ) 1 := ae_mem_of_mem_mixtureAmbiguitySet hP
    have hzero : (fun ξ : ℝ ↦
        max (boundSign 1 * ((0 : ℝ) - 2) + boundSign 1 * ξ - 0) 0) =ᵐ[P] 0 := by
      refine hae.mono fun ξ hξ ↦ ?_
      simp only [Pi.zero_apply, boundSign_one, max_eq_right_iff]
      linarith [hξ.2]
    rw [integral_congr_ae hzero]
    simp
  have hjcc : (4 / 5 : ℝ) ≤ Q₀.real {y | cvarLossFun 1 2 y ≤ 0} := by
    have h := chanceConstraint_of_satisfiesDRCVaRConstraint hε hγ hγ_sum hdrcvar Q₀ hQ₀
    linarith
  exact ⟨γ, μ, sigma, P₀, Q₀, hγ, hγ_sum, hμ_ne, hsigma_pos, hP₀, hsecond, hQ₀, hdrcvar, hjcc⟩

end NonVacuityWitness

end Papers.arxiv_2502_05448
