module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abrar Ahmed Naqash, Fardeen Ahmad Sofi,
   Mohammad Haris Khan, Sundus Abdi, "Solving a Nonlinear Eigenvalue Equation in Quantum
   Information Theory: A Hybrid Approach to Entanglement Quantification", arXiv:2511.11300 (v1),
   https://arxiv.org/abs/2511.11300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.PiTensorProduct
public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Geometric Measure of Entanglement and Coupled Nonlinear Eigenvalue Operators

This module formalizes the foundational variational and operator structures for the geometric
measure of entanglement (GME) of multipartite and bipartite pure quantum states, under standard
Lean axioms:

* Unit-norm product factor tuples (`IsUnitFactorTuple`), pure-tensor overlaps (`productOverlap`,
  `sqProductOverlap`), maximum separable overlap $\Lambda_{\max}$ (`maxProductOverlap`), geometric
  measure of entanglement $E_G(\psi) = 1 - \Lambda_{\max}^2$ (`geometricEntanglement`), and closest
  separable product states (`IsClosestProductState`).
* Bipartite constrained overlap (`bipartiteOverlap`, `bipartiteMaxOverlap`,
  `bipartiteGeometricEntanglement`), bipartite Lagrangian functional (`bipartiteLagrangian`),
  bipartite slot contractions (`bipartiteContractLeft`, `bipartiteContractRight`), positive
  semidefinite reduced operators $M_A(\phi_B)$ and $M_B(\phi_A)$ (`reducedOpA`, `reducedOpB`), and
  identification of the `Fin 2` multipartite carrier with the binary tensor product.
* Multipartite partial contractions $\lvert v_i \rangle = \langle \phi_{-i} \vert \psi \rangle$
  (`partialContraction`), subsystem reduced operators $M_i(\{\phi_j\}_{j \neq i})$ (`reducedOp`),
  multipartite Lagrangian (`multipartiteLagrangian`), coupled nonlinear eigenvalue predicates
  (`IsBlockStationary`, `IsStationaryProductState`), and the normalized self-consistent fixed-point
  map $\mathcal{F}$ (`fixedPointMap`).

## Main declarations

* `Papers.arxiv_2511_11300.IsUnitFactorTuple`
* `Papers.arxiv_2511_11300.productOverlap`, `Papers.arxiv_2511_11300.sqProductOverlap`
* `Papers.arxiv_2511_11300.maxProductOverlap`, `Papers.arxiv_2511_11300.geometricEntanglement`
* `Papers.arxiv_2511_11300.IsClosestProductState`
* `Papers.arxiv_2511_11300.bipartiteLagrangian`, `Papers.arxiv_2511_11300.reducedOpA`,
  `Papers.arxiv_2511_11300.reducedOpB`
* `Papers.arxiv_2511_11300.partialContraction`, `Papers.arxiv_2511_11300.reducedOp`
* `Papers.arxiv_2511_11300.IsBlockStationary`,
  `Papers.arxiv_2511_11300.IsStationaryProductState`
* `Papers.arxiv_2511_11300.fixedPointMap`

## Source correspondence

* `arXiv:2511.11300v1` (`main.tex`), Section 2 (lines 65--198):
  `\label{eq:GME-definition}`, `\label{eq:overlap}`, `\label{eq:nonlinearA}`,
  `\label{eq:nonlinearB}`, `\label{eq:multipartite}`, and fixed-point map $\mathcal{F}$
  (lines 171--184), plus Section 3.2 `\label{eq:iteration}` (lines 325--331).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_11300

open QuantumInformation InnerProductSpace
open scoped InnerProductSpace TensorProduct PiTensorProduct

/-! ### Unit-norm product factor tuples -/

section UnitFactors

variable {ι : Type*} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]

/-- Predicate asserting that every local factor `φ i` of a product tuple `φ : ∀ i, H i` is a
normalized unit vector (`‖φ i‖ = 1`). -/
def IsUnitFactorTuple (φ : ∀ i, H i) : Prop :=
  ∀ i, IsNormalizedState (φ i)

theorem isUnitFactorTuple_def (φ : ∀ i, H i) :
    IsUnitFactorTuple φ = ∀ i, IsNormalizedState (φ i) := by
  rfl

@[simp]
theorem isUnitFactorTuple_iff (φ : ∀ i, H i) :
    IsUnitFactorTuple φ ↔ ∀ i, ‖φ i‖ = 1 := by
  simp [IsUnitFactorTuple]

/-- Updating slot `i` of a unit-norm factor tuple by a unit vector preserves
`IsUnitFactorTuple`. -/
theorem IsUnitFactorTuple.update [DecidableEq ι] {φ : ∀ j, H j} (hφ : IsUnitFactorTuple φ)
    (i : ι) {ξ : H i} (hξ : IsNormalizedState ξ) :
    IsUnitFactorTuple (Function.update φ i ξ) := by
  intro j
  by_cases hj : j = i
  · subst hj
    simpa [IsUnitFactorTuple] using hξ
  · simpa [IsUnitFactorTuple, hj] using hφ j

/-- Existence of a unit-norm factor tuple whenever every subsystem Hilbert space is nontrivial. -/
theorem exists_isUnitFactorTuple [∀ i, NormedSpace ℝ (H i)] [∀ i, Nontrivial (H i)] :
    ∃ φ : ∀ i, H i, IsUnitFactorTuple φ := by
  have hex : ∀ i, ∃ v : H i, IsNormalizedState v :=
    fun i ↦ exists_isNormalizedState_of_nontrivial (H i)
  exact ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec⟩

end UnitFactors

/-! ### Multipartite overlaps and geometric measure of entanglement -/

section MultipartiteGME

variable {ι : Type*} [Fintype ι]
variable {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]

/-- A unit-norm factor tuple induces a normalized pure tensor `⨂ₜ[ℂ] i, φ i` in `⨂[ℂ] i, H i`. -/
theorem IsUnitFactorTuple.isNormalizedState_tprod {φ : ∀ i, H i} (hφ : IsUnitFactorTuple φ) :
    IsNormalizedState (⨂ₜ[ℂ] i, φ i) := by
  rw [isNormalizedState_iff]
  exact PiTensorProduct.norm_tprod_eq_one ((isUnitFactorTuple_iff φ).mp hφ)

/-- Absolute overlap `|⟨⨂_i φ_i, ψ⟩|` between a pure product tuple `φ` and a multipartite state
`ψ : ⨂[ℂ] i, H i`. -/
def productOverlap (ψ : ⨂[ℂ] i, H i) (φ : ∀ i, H i) : ℝ :=
  ‖⟪⨂ₜ[ℂ] i, φ i, ψ⟫_ℂ‖

theorem productOverlap_def (ψ : ⨂[ℂ] i, H i) (φ : ∀ i, H i) :
    productOverlap ψ φ = ‖⟪⨂ₜ[ℂ] i, φ i, ψ⟫_ℂ‖ := by
  rfl

@[simp]
theorem productOverlap_apply (ψ : ⨂[ℂ] i, H i) (φ : ∀ i, H i) :
    productOverlap ψ φ = ‖⟪⨂ₜ[ℂ] i, φ i, ψ⟫_ℂ‖ := by
  rfl

/-- Squared overlap `f(φ) = |⟨⨂_i φ_i, ψ⟩|^2` between `⨂ₜ[ℂ] i, φ i` and `ψ`. -/
def sqProductOverlap (ψ : ⨂[ℂ] i, H i) (φ : ∀ i, H i) : ℝ :=
  ‖⟪⨂ₜ[ℂ] i, φ i, ψ⟫_ℂ‖ ^ 2

theorem sqProductOverlap_def (ψ : ⨂[ℂ] i, H i) (φ : ∀ i, H i) :
    sqProductOverlap ψ φ = ‖⟪⨂ₜ[ℂ] i, φ i, ψ⟫_ℂ‖ ^ 2 := by
  rfl

@[simp]
theorem sqProductOverlap_eq_sq_productOverlap (ψ : ⨂[ℂ] i, H i) (φ : ∀ i, H i) :
    sqProductOverlap ψ φ = productOverlap ψ φ ^ 2 := by
  rfl

/-- `productOverlap ψ φ` is nonnegative for all `ψ` and `φ`. -/
theorem productOverlap_nonneg (ψ : ⨂[ℂ] i, H i) (φ : ∀ i, H i) :
    0 ≤ productOverlap ψ φ :=
  norm_nonneg _

/-- `sqProductOverlap ψ φ` is nonnegative for all `ψ` and `φ`. -/
theorem sqProductOverlap_nonneg (ψ : ⨂[ℂ] i, H i) (φ : ∀ i, H i) :
    0 ≤ sqProductOverlap ψ φ :=
  sq_nonneg _

/-- Cauchy--Schwarz bound `productOverlap ψ φ ≤ ‖ψ‖` for unit-norm factor tuples `φ`. -/
theorem productOverlap_le_norm (ψ : ⨂[ℂ] i, H i) {φ : ∀ i, H i} (hφ : IsUnitFactorTuple φ) :
    productOverlap ψ φ ≤ ‖ψ‖ := by
  have hnorm : ‖⨂ₜ[ℂ] i, φ i‖ = 1 :=
    (isNormalizedState_iff _).mp hφ.isNormalizedState_tprod
  calc
    ‖⟪⨂ₜ[ℂ] i, φ i, ψ⟫_ℂ‖ ≤ ‖⨂ₜ[ℂ] i, φ i‖ * ‖ψ‖ := norm_inner_le_norm _ _
    _ = 1 * ‖ψ‖ := by rw [hnorm]
    _ = ‖ψ‖ := one_mul _

/-- For normalized states `ψ` and unit-norm factor tuples `φ`, `productOverlap ψ φ ≤ 1`. -/
theorem productOverlap_le_one {ψ : ⨂[ℂ] i, H i} (hψ : IsNormalizedState ψ)
    {φ : ∀ i, H i} (hφ : IsUnitFactorTuple φ) :
    productOverlap ψ φ ≤ 1 := by
  have hle := productOverlap_le_norm ψ hφ
  rwa [(isNormalizedState_iff ψ).mp hψ] at hle

/-- For normalized states `ψ` and unit-norm factor tuples `φ`, `sqProductOverlap ψ φ ≤ 1`. -/
theorem sqProductOverlap_le_one {ψ : ⨂[ℂ] i, H i} (hψ : IsNormalizedState ψ)
    {φ : ∀ i, H i} (hφ : IsUnitFactorTuple φ) :
    sqProductOverlap ψ φ ≤ 1 := by
  rw [sqProductOverlap_eq_sq_productOverlap]
  have hle := productOverlap_le_one hψ hφ
  have hnn := productOverlap_nonneg ψ φ
  nlinarith

/-- Set of overlaps `{ |⟨⨂_i φ_i, ψ⟩| : ∀ i, ‖φ_i‖ = 1 }` over all normalized product states. -/
def separableOverlapSet (ψ : ⨂[ℂ] i, H i) : Set ℝ :=
  productOverlap ψ '' {φ | IsUnitFactorTuple φ}

theorem separableOverlapSet_def (ψ : ⨂[ℂ] i, H i) :
    separableOverlapSet ψ = productOverlap ψ '' {φ | IsUnitFactorTuple φ} := by
  rfl

@[simp]
theorem mem_separableOverlapSet_iff (ψ : ⨂[ℂ] i, H i) (r : ℝ) :
    r ∈ separableOverlapSet ψ ↔ ∃ φ : ∀ i, H i, IsUnitFactorTuple φ ∧ productOverlap ψ φ = r := by
  rfl

/-- `separableOverlapSet ψ` is bounded above by `‖ψ‖`. -/
theorem bddAbove_separableOverlapSet (ψ : ⨂[ℂ] i, H i) :
    BddAbove (separableOverlapSet ψ) := by
  refine ⟨‖ψ‖, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  exact productOverlap_le_norm ψ hφ

/-- `separableOverlapSet ψ` is nonempty whenever every subsystem space `H i` is nontrivial. -/
theorem nonempty_separableOverlapSet [∀ i, Nontrivial (H i)] (ψ : ⨂[ℂ] i, H i) :
    (separableOverlapSet ψ).Nonempty := by
  obtain ⟨φ, hφ⟩ := exists_isUnitFactorTuple (H := H)
  exact ⟨productOverlap ψ φ, φ, hφ, rfl⟩

/-- Maximum separable overlap `Λ_max(ψ) = sup_{∀ i, ‖φ_i‖ = 1} |⟨⨂_i φ_i, ψ⟩|`. -/
def maxProductOverlap (ψ : ⨂[ℂ] i, H i) : ℝ :=
  sSup (separableOverlapSet ψ)

theorem maxProductOverlap_def (ψ : ⨂[ℂ] i, H i) :
    maxProductOverlap ψ = sSup (separableOverlapSet ψ) := by
  rfl

/-- Geometric measure of entanglement `E_G(ψ) = 1 - Λ_max(ψ)^2`. -/
def geometricEntanglement (ψ : ⨂[ℂ] i, H i) : ℝ :=
  1 - maxProductOverlap ψ ^ 2

theorem geometricEntanglement_def (ψ : ⨂[ℂ] i, H i) :
    geometricEntanglement ψ = 1 - maxProductOverlap ψ ^ 2 := by
  rfl

@[simp]
theorem geometricEntanglement_eq (ψ : ⨂[ℂ] i, H i) :
    geometricEntanglement ψ = 1 - maxProductOverlap ψ ^ 2 := by
  rfl

/-- Every unit-norm factor tuple has overlap bounded above by `maxProductOverlap ψ`. -/
theorem productOverlap_le_maxProductOverlap (ψ : ⨂[ℂ] i, H i) {φ : ∀ i, H i}
    (hφ : IsUnitFactorTuple φ) :
    productOverlap ψ φ ≤ maxProductOverlap ψ :=
  le_csSup (bddAbove_separableOverlapSet ψ) ⟨φ, hφ, rfl⟩

/-- `maxProductOverlap ψ` is nonnegative when every subsystem space is nontrivial. -/
theorem maxProductOverlap_nonneg [∀ i, Nontrivial (H i)] (ψ : ⨂[ℂ] i, H i) :
    0 ≤ maxProductOverlap ψ := by
  obtain ⟨φ, hφ⟩ := exists_isUnitFactorTuple (H := H)
  exact (productOverlap_nonneg ψ φ).trans (productOverlap_le_maxProductOverlap ψ hφ)

/-- `maxProductOverlap ψ ≤ ‖ψ‖` when every subsystem space is nontrivial. -/
theorem maxProductOverlap_le_norm [∀ i, Nontrivial (H i)] (ψ : ⨂[ℂ] i, H i) :
    maxProductOverlap ψ ≤ ‖ψ‖ := by
  refine csSup_le (nonempty_separableOverlapSet ψ) ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact productOverlap_le_norm ψ hφ

/-- For a normalized state `ψ` on nontrivial subsystem spaces, `maxProductOverlap ψ ≤ 1`. -/
theorem maxProductOverlap_le_one [∀ i, Nontrivial (H i)] {ψ : ⨂[ℂ] i, H i}
    (hψ : IsNormalizedState ψ) :
    maxProductOverlap ψ ≤ 1 := by
  have hle := maxProductOverlap_le_norm ψ
  rwa [(isNormalizedState_iff ψ).mp hψ] at hle

/-- Nonnegativity `0 ≤ geometricEntanglement ψ` and upper bound `geometricEntanglement ψ ≤ 1` for
any normalized state `ψ` on nontrivial subsystem spaces. -/
theorem geometricEntanglement_mem_Icc [∀ i, Nontrivial (H i)] {ψ : ⨂[ℂ] i, H i}
    (hψ : IsNormalizedState ψ) :
    geometricEntanglement ψ ∈ Set.Icc 0 1 := by
  have h0 := maxProductOverlap_nonneg ψ
  have h1 := maxProductOverlap_le_one hψ
  refine ⟨?_, ?_⟩ <;> simp only [geometricEntanglement_eq] <;> nlinarith

/-- Predicate asserting that `φ` is a normalized factor tuple attaining `maxProductOverlap ψ`. -/
def IsClosestProductState (ψ : ⨂[ℂ] i, H i) (φ : ∀ i, H i) : Prop :=
  IsUnitFactorTuple φ ∧ productOverlap ψ φ = maxProductOverlap ψ

theorem isClosestProductState_def (ψ : ⨂[ℂ] i, H i) (φ : ∀ i, H i) :
    IsClosestProductState ψ φ = (IsUnitFactorTuple φ ∧ productOverlap ψ φ = maxProductOverlap ψ) :=
  by rfl

@[simp]
theorem isClosestProductState_iff (ψ : ⨂[ℂ] i, H i) (φ : ∀ i, H i) :
    IsClosestProductState ψ φ ↔
      IsUnitFactorTuple φ ∧ productOverlap ψ φ = maxProductOverlap ψ := by
  rfl

/-- Characterization of `maxProductOverlap ψ = Λ` by upper bound and attainment on a unit-norm
factor tuple. -/
theorem maxProductOverlap_eq_of_isUnitFactorTuple {ψ : ⨂[ℂ] i, H i} {φ : ∀ i, H i} {Λ : ℝ}
    (hφ : IsUnitFactorTuple φ) (hatt : productOverlap ψ φ = Λ)
    (hub : ∀ φ', IsUnitFactorTuple φ' → productOverlap ψ φ' ≤ Λ) :
    maxProductOverlap ψ = Λ := by
  apply le_antisymm
  · refine csSup_le ⟨productOverlap ψ φ, φ, hφ, rfl⟩ ?_
    rintro _ ⟨φ', hφ', rfl⟩
    exact hub φ' hφ'
  · rw [← hatt]
    exact productOverlap_le_maxProductOverlap ψ hφ

/-- Multipartite Lagrangian functional
`L(φ) = |⟨⨂_i φ_i, ψ⟩|^2 - ∑ i, λ_i (‖φ_i‖^2 - 1)`. -/
def multipartiteLagrangian (ψ : ⨂[ℂ] j, H j) (lam : ι → ℝ) (φ : ∀ j, H j) : ℝ :=
  sqProductOverlap ψ φ - ∑ i : ι, lam i * (‖φ i‖ ^ 2 - 1)

theorem multipartiteLagrangian_def (ψ : ⨂[ℂ] j, H j) (lam : ι → ℝ) (φ : ∀ j, H j) :
    multipartiteLagrangian ψ lam φ =
      sqProductOverlap ψ φ - ∑ i : ι, lam i * (‖φ i‖ ^ 2 - 1) := by
  rfl

@[simp]
theorem multipartiteLagrangian_apply (ψ : ⨂[ℂ] j, H j) (lam : ι → ℝ) (φ : ∀ j, H j) :
    multipartiteLagrangian ψ lam φ =
      sqProductOverlap ψ φ - ∑ i : ι, lam i * (‖φ i‖ ^ 2 - 1) := by
  rfl

end MultipartiteGME

/-! ### Bipartite overlap, Lagrangian functional, and reduced operators -/

section Bipartite

variable {HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
variable [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]

/-- Overlap `|⟨φ_A ⊗ₜ φ_B, ψ⟩|` of a bipartite state `ψ : HA ⊗[ℂ] HB` with `φ_A ⊗ₜ φ_B`. -/
def bipartiteOverlap (ψ : HA ⊗[ℂ] HB) (φA : HA) (φB : HB) : ℝ :=
  ‖⟪φA ⊗ₜ[ℂ] φB, ψ⟫_ℂ‖

theorem bipartiteOverlap_def (ψ : HA ⊗[ℂ] HB) (φA : HA) (φB : HB) :
    bipartiteOverlap ψ φA φB = ‖⟪φA ⊗ₜ[ℂ] φB, ψ⟫_ℂ‖ := by
  rfl

@[simp]
theorem bipartiteOverlap_apply (ψ : HA ⊗[ℂ] HB) (φA : HA) (φB : HB) :
    bipartiteOverlap ψ φA φB = ‖⟪φA ⊗ₜ[ℂ] φB, ψ⟫_ℂ‖ := by
  rfl

/-- Bipartite maximum product overlap `sup_{‖φ_A‖ = ‖φ_B‖ = 1} |⟨φ_A ⊗ₜ φ_B, ψ⟩|`. -/
def bipartiteMaxOverlap (ψ : HA ⊗[ℂ] HB) : ℝ :=
  sSup {r : ℝ | ∃ φA : HA, ∃ φB : HB,
    IsNormalizedState φA ∧ IsNormalizedState φB ∧ bipartiteOverlap ψ φA φB = r}

theorem bipartiteMaxOverlap_def (ψ : HA ⊗[ℂ] HB) :
    bipartiteMaxOverlap ψ =
      sSup {r : ℝ | ∃ φA : HA, ∃ φB : HB,
        IsNormalizedState φA ∧ IsNormalizedState φB ∧ bipartiteOverlap ψ φA φB = r} := by
  rfl

/-- Bipartite geometric measure of entanglement `1 - (bipartiteMaxOverlap ψ)^2`. -/
def bipartiteGeometricEntanglement (ψ : HA ⊗[ℂ] HB) : ℝ :=
  1 - bipartiteMaxOverlap ψ ^ 2

theorem bipartiteGeometricEntanglement_def (ψ : HA ⊗[ℂ] HB) :
    bipartiteGeometricEntanglement ψ = 1 - bipartiteMaxOverlap ψ ^ 2 := by
  rfl

@[simp]
theorem bipartiteGeometricEntanglement_eq (ψ : HA ⊗[ℂ] HB) :
    bipartiteGeometricEntanglement ψ = 1 - bipartiteMaxOverlap ψ ^ 2 := by
  rfl

/-- Bipartite Lagrangian functional
`L(φ_A, φ_B) = |⟨φ_A ⊗ₜ φ_B, ψ⟩|^2 - λ_A (‖φ_A‖^2 - 1) - λ_B (‖φ_B‖^2 - 1)`. -/
def bipartiteLagrangian (ψ : HA ⊗[ℂ] HB) (lamA lamB : ℝ) (φA : HA) (φB : HB) : ℝ :=
  ‖⟪φA ⊗ₜ[ℂ] φB, ψ⟫_ℂ‖ ^ 2 - lamA * (‖φA‖ ^ 2 - 1) - lamB * (‖φB‖ ^ 2 - 1)

theorem bipartiteLagrangian_def (ψ : HA ⊗[ℂ] HB) (lamA lamB : ℝ) (φA : HA) (φB : HB) :
    bipartiteLagrangian ψ lamA lamB φA φB =
      ‖⟪φA ⊗ₜ[ℂ] φB, ψ⟫_ℂ‖ ^ 2 - lamA * (‖φA‖ ^ 2 - 1) - lamB * (‖φB‖ ^ 2 - 1) := by
  rfl

@[simp]
theorem bipartiteLagrangian_apply (ψ : HA ⊗[ℂ] HB) (lamA lamB : ℝ) (φA : HA) (φB : HB) :
    bipartiteLagrangian ψ lamA lamB φA φB =
      ‖⟪φA ⊗ₜ[ℂ] φB, ψ⟫_ℂ‖ ^ 2 - lamA * (‖φA‖ ^ 2 - 1) - lamB * (‖φB‖ ^ 2 - 1) := by
  rfl

/-- Contraction `⟨φ_B | ψ⟩ : HA` of the second factor of `ψ : HA ⊗[ℂ] HB` against `φ_B : HB`,
characterized by `⟪ξ, bipartiteContractLeft ψ φ_B⟫_ℂ = ⟪ξ ⊗ₜ φ_B, ψ⟫_ℂ`. -/
def bipartiteContractLeft (ψ : HA ⊗[ℂ] HB) (φB : HB) : HA :=
  TensorProduct.lift
    { toFun := fun u ↦ (LinearMap.toSpanSingleton ℂ HA u).comp (innerₛₗ ℂ φB)
      map_add' := fun u₁ u₂ ↦ by ext w; simp
      map_smul' := fun c u ↦ by
        ext w
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.toSpanSingleton_apply,
          RingHom.id_apply, LinearMap.smul_apply]
        rw [smul_comm] } ψ

@[simp]
theorem bipartiteContractLeft_tmul (u : HA) (v φB : HB) :
    bipartiteContractLeft (u ⊗ₜ[ℂ] v) φB = ⟪φB, v⟫_ℂ • u := by
  simp [bipartiteContractLeft]

/-- Adjoint pairing identity `⟪ξ, bipartiteContractLeft ψ φB⟫_ℂ = ⟪ξ ⊗ₜ[ℂ] φB, ψ⟫_ℂ`. -/
theorem inner_bipartiteContractLeft (ψ : HA ⊗[ℂ] HB) (φB : HB) (ξ : HA) :
    ⟪ξ, bipartiteContractLeft ψ φB⟫_ℂ = ⟪ξ ⊗ₜ[ℂ] φB, ψ⟫_ℂ := by
  induction ψ using TensorProduct.inductionOn with
  | tmul u v =>
    rw [bipartiteContractLeft_tmul, inner_smul_right, TensorProduct.inner_tmul, mul_comm]
  | add x y ihx ihy =>
    simp only [bipartiteContractLeft, map_add] at ihx ihy ⊢
    rw [inner_add_right, inner_add_right, ihx, ihy]

/-- Contraction `⟨φ_A | ψ⟩ : HB` of the first factor of `ψ : HA ⊗[ℂ] HB` against `φ_A : HA`,
characterized by `⟪η, bipartiteContractRight ψ φ_A⟫_ℂ = ⟪φ_A ⊗ₜ η, ψ⟫_ℂ`. -/
def bipartiteContractRight (ψ : HA ⊗[ℂ] HB) (φA : HA) : HB :=
  bipartiteContractLeft (TensorProduct.comm ℂ HA HB ψ) φA

@[simp]
theorem bipartiteContractRight_tmul (u φA : HA) (v : HB) :
    bipartiteContractRight (u ⊗ₜ[ℂ] v) φA = ⟪φA, u⟫_ℂ • v := by
  simp [bipartiteContractRight]

/-- Adjoint pairing identity `⟪η, bipartiteContractRight ψ φA⟫_ℂ = ⟪φA ⊗ₜ[ℂ] η, ψ⟫_ℂ`. -/
theorem inner_bipartiteContractRight (ψ : HA ⊗[ℂ] HB) (φA : HA) (η : HB) :
    ⟪η, bipartiteContractRight ψ φA⟫_ℂ = ⟪φA ⊗ₜ[ℂ] η, ψ⟫_ℂ := by
  rw [bipartiteContractRight, inner_bipartiteContractLeft]
  induction ψ using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [TensorProduct.comm_tmul, TensorProduct.inner_tmul, mul_comm]
  | add x y ihx ihy =>
    rw [map_add, inner_add_right, inner_add_right, ihx, ihy]

/-- Positive semidefinite reduced operator `M_A(φ_B) = |⟨φ_B|ψ⟩⟩⟨⟨φ_B|ψ⟩|` on `HA`. -/
def reducedOpA (ψ : HA ⊗[ℂ] HB) (φB : HB) : HA →ₗ[ℂ] HA :=
  (rankOne ℂ (bipartiteContractLeft ψ φB) (bipartiteContractLeft ψ φB)).toLinearMap

theorem reducedOpA_def (ψ : HA ⊗[ℂ] HB) (φB : HB) :
    reducedOpA ψ φB =
      (rankOne ℂ (bipartiteContractLeft ψ φB) (bipartiteContractLeft ψ φB)).toLinearMap := by
  rfl

@[simp]
theorem reducedOpA_apply (ψ : HA ⊗[ℂ] HB) (φB : HB) (ξ : HA) :
    reducedOpA ψ φB ξ = ⟪bipartiteContractLeft ψ φB, ξ⟫_ℂ • bipartiteContractLeft ψ φB := by
  rfl

/-- Positive semidefinite reduced operator `M_B(φ_A) = |⟨φ_A|ψ⟩⟩⟨⟨φ_A|ψ⟩|` on `HB`. -/
def reducedOpB (ψ : HA ⊗[ℂ] HB) (φA : HA) : HB →ₗ[ℂ] HB :=
  (rankOne ℂ (bipartiteContractRight ψ φA) (bipartiteContractRight ψ φA)).toLinearMap

theorem reducedOpB_def (ψ : HA ⊗[ℂ] HB) (φA : HA) :
    reducedOpB ψ φA =
      (rankOne ℂ (bipartiteContractRight ψ φA) (bipartiteContractRight ψ φA)).toLinearMap := by
  rfl

@[simp]
theorem reducedOpB_apply (ψ : HA ⊗[ℂ] HB) (φA : HA) (η : HB) :
    reducedOpB ψ φA η = ⟪bipartiteContractRight ψ φA, η⟫_ℂ • bipartiteContractRight ψ φA := by
  rfl

/-- `reducedOpA ψ φB` is positive semidefinite (`LinearMap.IsPositive`). -/
theorem reducedOpA_isPositive (ψ : HA ⊗[ℂ] HB) (φB : HB) :
    (reducedOpA ψ φB).IsPositive :=
  (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
    (isPositive_rankOne_self (bipartiteContractLeft ψ φB))

/-- `reducedOpB ψ φA` is positive semidefinite (`LinearMap.IsPositive`). -/
theorem reducedOpB_isPositive (ψ : HA ⊗[ℂ] HB) (φA : HA) :
    (reducedOpB ψ φA).IsPositive :=
  (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
    (isPositive_rankOne_self (bipartiteContractRight ψ φA))

/-- Matrix element identity `⟪x, reducedOpA ψ φB y⟫_ℂ = ⟪x ⊗ₜ φB, ψ⟫_ℂ * ⟪ψ, y ⊗ₜ φB⟫_ℂ`. -/
theorem inner_reducedOpA_apply (ψ : HA ⊗[ℂ] HB) (φB : HB) (x y : HA) :
    ⟪x, reducedOpA ψ φB y⟫_ℂ = ⟪x ⊗ₜ[ℂ] φB, ψ⟫_ℂ * ⟪ψ, y ⊗ₜ[ℂ] φB⟫_ℂ := by
  have hy : ⟪bipartiteContractLeft ψ φB, y⟫_ℂ = ⟪ψ, y ⊗ₜ[ℂ] φB⟫_ℂ := by
    rw [← inner_conj_symm (bipartiteContractLeft ψ φB) y, inner_bipartiteContractLeft,
      inner_conj_symm]
  rw [reducedOpA_apply, inner_smul_right, inner_bipartiteContractLeft, hy, mul_comm]

/-- Matrix element identity `⟪x, reducedOpB ψ φA y⟫_ℂ = ⟪φA ⊗ₜ x, ψ⟫_ℂ * ⟪ψ, φA ⊗ₜ y⟫_ℂ`. -/
theorem inner_reducedOpB_apply (ψ : HA ⊗[ℂ] HB) (φA : HA) (x y : HB) :
    ⟪x, reducedOpB ψ φA y⟫_ℂ = ⟪φA ⊗ₜ[ℂ] x, ψ⟫_ℂ * ⟪ψ, φA ⊗ₜ[ℂ] y⟫_ℂ := by
  have hy : ⟪bipartiteContractRight ψ φA, y⟫_ℂ = ⟪ψ, φA ⊗ₜ[ℂ] y⟫_ℂ := by
    rw [← inner_conj_symm (bipartiteContractRight ψ φA) y, inner_bipartiteContractRight,
      inner_conj_symm]
  rw [reducedOpB_apply, inner_smul_right, inner_bipartiteContractRight, hy, mul_comm]

/-- Expectation identity `⟪φA, reducedOpA ψ φB φA⟫_ℂ = (‖⟪φA ⊗ₜ φB, ψ⟫_ℂ‖ ^ 2 : ℂ)`. -/
theorem inner_self_reducedOpA (ψ : HA ⊗[ℂ] HB) (φA : HA) (φB : HB) :
    ⟪φA, reducedOpA ψ φB φA⟫_ℂ = (‖⟪φA ⊗ₜ[ℂ] φB, ψ⟫_ℂ‖ ^ 2 : ℂ) := by
  rw [inner_reducedOpA_apply, ← inner_conj_symm ψ (φA ⊗ₜ[ℂ] φB), mul_comm, RCLike.conj_mul]
  norm_cast

/-- Expectation identity `⟪φB, reducedOpB ψ φA φB⟫_ℂ = (‖⟪φA ⊗ₜ φB, ψ⟫_ℂ‖ ^ 2 : ℂ)`. -/
theorem inner_self_reducedOpB (ψ : HA ⊗[ℂ] HB) (φA : HA) (φB : HB) :
    ⟪φB, reducedOpB ψ φA φB⟫_ℂ = (‖⟪φA ⊗ₜ[ℂ] φB, ψ⟫_ℂ‖ ^ 2 : ℂ) := by
  rw [inner_reducedOpB_apply, ← inner_conj_symm ψ (φA ⊗ₜ[ℂ] φB), mul_comm, RCLike.conj_mul]
  norm_cast

end Bipartite

section BipartiteFinTwoBridge

/-- Identification of the `Fin 2` multipartite maximum overlap with `bipartiteMaxOverlap` under
`PiTensorProduct.finTwoIsometry`. -/
theorem maxProductOverlap_finTwo_eq_bipartiteMaxOverlap {M : Fin 2 → Type*}
    [∀ i, NormedAddCommGroup (M i)] [∀ i, InnerProductSpace ℂ (M i)] (ψ : M 0 ⊗[ℂ] M 1) :
    maxProductOverlap ((PiTensorProduct.finTwoIsometry ℂ M).symm ψ) =
      bipartiteMaxOverlap ψ := by
  rw [maxProductOverlap_def, separableOverlapSet_def, bipartiteMaxOverlap_def]
  congr 1
  ext r
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨φ 0, φ 1, hφ 0, hφ 1, ?_⟩
    simp only [bipartiteOverlap_apply, productOverlap_apply]
    have hiso := (PiTensorProduct.finTwoIsometry ℂ M).inner_map_map
      (⨂ₜ[ℂ] i, φ i) ((PiTensorProduct.finTwoIsometry ℂ M).symm ψ)
    rw [PiTensorProduct.finTwoIsometry_tprod, LinearIsometryEquiv.apply_symm_apply] at hiso
    rw [hiso]
  · rintro ⟨φA, φB, hA, hB, rfl⟩
    let φ : ∀ i : Fin 2, M i := Fin.cases φA (Fin.cases φB finZeroElim)
    have hφ : IsUnitFactorTuple φ := by
      intro i
      refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ finZeroElim j) i
      · exact hA
      · exact hB
    refine ⟨φ, hφ, ?_⟩
    simp only [bipartiteOverlap_apply, productOverlap_apply]
    have hiso := (PiTensorProduct.finTwoIsometry ℂ M).inner_map_map
      (⨂ₜ[ℂ] i, φ i) ((PiTensorProduct.finTwoIsometry ℂ M).symm ψ)
    rw [PiTensorProduct.finTwoIsometry_tprod, LinearIsometryEquiv.apply_symm_apply] at hiso
    rw [← hiso]
    rfl

end BipartiteFinTwoBridge

/-! ### Multipartite partial contraction, reduced operators, stationarity, and fixed-point map -/

section MultipartiteOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]

/-- Partial contraction `|v_i⟩ = ⟨φ_{-i} | ψ⟩ ∈ H i` of `ψ : ⨂[ℂ] j, H j` against the
complementary factor tuple `(φ_j)_{j ≠ i}`. -/
def partialContraction (ψ : ⨂[ℂ] j, H j) (i : ι) (φ : ∀ j, H j) : H i :=
  PiTensorProduct.slotContract ℂ H i (fun j : ({i}ᶜ : Set ι) ↦ φ j) ψ

theorem partialContraction_def (ψ : ⨂[ℂ] j, H j) (i : ι) (φ : ∀ j, H j) :
    partialContraction ψ i φ =
      PiTensorProduct.slotContract ℂ H i (fun j : ({i}ᶜ : Set ι) ↦ φ j) ψ := by
  rfl

/-- Evaluating `partialContraction` on a pure tensor `⨂ₜ[ℂ] j, x j`. -/
@[simp]
theorem partialContraction_tprod (x : ∀ j, H j) (i : ι) (φ : ∀ j, H j) :
    partialContraction (⨂ₜ[ℂ] j, x j) i φ =
      (∏ j : ({i}ᶜ : Set ι), ⟪φ j, x j⟫_ℂ) • x i := by
  simp [partialContraction]

/-- Adjoint pairing identity `⟪ξ, partialContraction ψ i φ⟫_ℂ = ⟪⨂ₜ[ℂ] j, update φ i ξ j, ψ⟫_ℂ`. -/
theorem inner_partialContraction (ψ : ⨂[ℂ] j, H j) (i : ι) (φ : ∀ j, H j) (ξ : H i) :
    ⟪ξ, partialContraction ψ i φ⟫_ℂ = ⟪⨂ₜ[ℂ] j, Function.update φ i ξ j, ψ⟫_ℂ :=
  PiTensorProduct.inner_slotContract_restriction i φ ξ ψ

/-- Specializing `inner_partialContraction` at `ξ = φ i` recovers the full overlap `⟪⨂ₜ φ, ψ⟫_ℂ`. -/
@[simp]
theorem inner_self_partialContraction (ψ : ⨂[ℂ] j, H j) (i : ι) (φ : ∀ j, H j) :
    ⟪φ i, partialContraction ψ i φ⟫_ℂ = ⟪⨂ₜ[ℂ] j, φ j, ψ⟫_ℂ := by
  simpa using inner_partialContraction ψ i φ (φ i)

/-- `partialContraction ψ i φ` is independent of the `i`-th slot `φ i`. -/
theorem partialContraction_congr {ψ : ⨂[ℂ] j, H j} {i : ι} {φ₁ φ₂ : ∀ j, H j}
    (h : ∀ j, j ≠ i → φ₁ j = φ₂ j) :
    partialContraction ψ i φ₁ = partialContraction ψ i φ₂ := by
  have hsub : (fun j : ({i}ᶜ : Set ι) ↦ φ₁ j) = fun j : ({i}ᶜ : Set ι) ↦ φ₂ j := by
    ext j
    exact h j.1 j.2
  simp [partialContraction, hsub]

/-- Updating slot `i` of `φ` leaves `partialContraction ψ i` unchanged. -/
@[simp]
theorem partialContraction_update_self (ψ : ⨂[ℂ] j, H j) (i : ι) (φ : ∀ j, H j) (ξ : H i) :
    partialContraction ψ i (Function.update φ i ξ) = partialContraction ψ i φ :=
  partialContraction_congr fun _ hj ↦ Function.update_of_ne hj ξ φ

/-- Norm bound `‖partialContraction ψ i φ‖ ≤ ‖ψ‖` when `φ` is a unit-norm factor tuple. -/
theorem norm_partialContraction_le_norm (ψ : ⨂[ℂ] j, H j) (i : ι) {φ : ∀ j, H j}
    (hφ : IsUnitFactorTuple φ) :
    ‖partialContraction ψ i φ‖ ≤ ‖ψ‖ := by
  have hle := PiTensorProduct.norm_slotContract_le (𝕜 := ℂ) i (fun j : ({i}ᶜ : Set ι) ↦ φ j) ψ
  have hprod : (∏ j : ({i}ᶜ : Set ι), ‖φ j‖) = 1 :=
    Finset.prod_eq_one fun j _ ↦ (isNormalizedState_iff (φ j.1)).mp (hφ j.1)
  simpa [partialContraction, hprod] using hle

/-- Positive semidefinite reduced operator `M_i({φ_j}_{j ≠ i}) = |v_i⟩⟨v_i|` on subsystem `H i`,
where `v_i = partialContraction ψ i φ`. -/
def reducedOp (ψ : ⨂[ℂ] j, H j) (i : ι) (φ : ∀ j, H j) : H i →ₗ[ℂ] H i :=
  (rankOne ℂ (partialContraction ψ i φ) (partialContraction ψ i φ)).toLinearMap

theorem reducedOp_def (ψ : ⨂[ℂ] j, H j) (i : ι) (φ : ∀ j, H j) :
    reducedOp ψ i φ =
      (rankOne ℂ (partialContraction ψ i φ) (partialContraction ψ i φ)).toLinearMap := by
  rfl

@[simp]
theorem reducedOp_apply (ψ : ⨂[ℂ] j, H j) (i : ι) (φ : ∀ j, H j) (ξ : H i) :
    reducedOp ψ i φ ξ = ⟪partialContraction ψ i φ, ξ⟫_ℂ • partialContraction ψ i φ := by
  rfl

/-- `reducedOp ψ i φ` is independent of the `i`-th slot `φ i`. -/
theorem reducedOp_congr {ψ : ⨂[ℂ] j, H j} {i : ι} {φ₁ φ₂ : ∀ j, H j}
    (h : ∀ j, j ≠ i → φ₁ j = φ₂ j) :
    reducedOp ψ i φ₁ = reducedOp ψ i φ₂ := by
  rw [reducedOp_def, reducedOp_def, partialContraction_congr h]

@[simp]
theorem reducedOp_update_self (ψ : ⨂[ℂ] j, H j) (i : ι) (φ : ∀ j, H j) (ξ : H i) :
    reducedOp ψ i (Function.update φ i ξ) = reducedOp ψ i φ :=
  reducedOp_congr fun _ hj ↦ Function.update_of_ne hj ξ φ

/-- `reducedOp ψ i φ` is positive semidefinite (`LinearMap.IsPositive`). -/
theorem reducedOp_isPositive (ψ : ⨂[ℂ] j, H j) (i : ι) (φ : ∀ j, H j) :
    (reducedOp ψ i φ).IsPositive :=
  (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
    (isPositive_rankOne_self (partialContraction ψ i φ))

/-- `reducedOp ψ i φ` is symmetric (`LinearMap.IsSymmetric`). -/
theorem reducedOp_isSymmetric (ψ : ⨂[ℂ] j, H j) (i : ι) (φ : ∀ j, H j) :
    (reducedOp ψ i φ).IsSymmetric :=
  (reducedOp_isPositive ψ i φ).isSymmetric

/-- Matrix element identity for `reducedOp`:
`⟪x, reducedOp ψ i φ y⟫_ℂ = ⟪⨂ₜ update φ i x, ψ⟫_ℂ * ⟪ψ, ⨂ₜ update φ i y⟫_ℂ`. -/
theorem inner_reducedOp_apply (ψ : ⨂[ℂ] j, H j) (i : ι) (φ : ∀ j, H j) (x y : H i) :
    ⟪x, reducedOp ψ i φ y⟫_ℂ =
      ⟪⨂ₜ[ℂ] j, Function.update φ i x j, ψ⟫_ℂ * ⟪ψ, ⨂ₜ[ℂ] j, Function.update φ i y j⟫_ℂ := by
  have hy : ⟪partialContraction ψ i φ, y⟫_ℂ = ⟪ψ, ⨂ₜ[ℂ] j, Function.update φ i y j⟫_ℂ := by
    rw [← inner_conj_symm (partialContraction ψ i φ) y, inner_partialContraction, inner_conj_symm]
  rw [reducedOp_apply, inner_smul_right, inner_partialContraction, hy, mul_comm]

/-- Diagonal Rayleigh expectation identity
`⟪φ i, reducedOp ψ i φ (φ i)⟫_ℂ = (sqProductOverlap ψ φ : ℂ)`. -/
theorem inner_self_reducedOp (ψ : ⨂[ℂ] j, H j) (i : ι) (φ : ∀ j, H j) :
    ⟪φ i, reducedOp ψ i φ (φ i)⟫_ℂ = (sqProductOverlap ψ φ : ℂ) := by
  rw [inner_reducedOp_apply]
  simp only [Function.update_eq_self]
  rw [← inner_conj_symm ψ (⨂ₜ[ℂ] j, φ j), mul_comm, RCLike.conj_mul, sqProductOverlap_def]
  norm_cast

/-- Norm of `reducedOp ψ i φ (φ i)` equals `productOverlap ψ φ * ‖partialContraction ψ i φ‖`. -/
theorem norm_reducedOp_self (ψ : ⨂[ℂ] j, H j) (i : ι) (φ : ∀ j, H j) :
    ‖reducedOp ψ i φ (φ i)‖ = productOverlap ψ φ * ‖partialContraction ψ i φ‖ := by
  have hconj : ⟪partialContraction ψ i φ, φ i⟫_ℂ = starRingEnd ℂ ⟪⨂ₜ[ℂ] j, φ j, ψ⟫_ℂ := by
    rw [← inner_conj_symm (partialContraction ψ i φ) (φ i), inner_self_partialContraction]
  rw [reducedOp_apply, norm_smul, hconj, starRingEnd_apply, norm_star]
  rfl

/-- Coupled nonlinear eigenvalue system `M_i({φ_j}_{j ≠ i}) φ_i = λ_i φ_i` for all `i` with
block multipliers `lam : ι → ℝ`. -/
def IsBlockStationary (ψ : ⨂[ℂ] j, H j) (φ : ∀ j, H j) (lam : ι → ℝ) : Prop :=
  ∀ i, reducedOp ψ i φ (φ i) = (lam i : ℂ) • φ i

theorem isBlockStationary_def (ψ : ⨂[ℂ] j, H j) (φ : ∀ j, H j) (lam : ι → ℝ) :
    IsBlockStationary ψ φ lam = ∀ i, reducedOp ψ i φ (φ i) = (lam i : ℂ) • φ i := by
  rfl

@[simp]
theorem isBlockStationary_iff (ψ : ⨂[ℂ] j, H j) (φ : ∀ j, H j) (lam : ι → ℝ) :
    IsBlockStationary ψ φ lam ↔ ∀ i, reducedOp ψ i φ (φ i) = (lam i : ℂ) • φ i := by
  rfl

/-- Normalized stationary product state satisfying `‖φ_i‖ = 1` and
`M_i({φ_j}_{j ≠ i}) φ_i = Λ^2 φ_i` for every `i` with common multiplier
`Λ^2 = sqProductOverlap ψ φ`. -/
def IsStationaryProductState (ψ : ⨂[ℂ] j, H j) (φ : ∀ j, H j) : Prop :=
  IsUnitFactorTuple φ ∧ ∀ i, reducedOp ψ i φ (φ i) = (sqProductOverlap ψ φ : ℂ) • φ i

theorem isStationaryProductState_def (ψ : ⨂[ℂ] j, H j) (φ : ∀ j, H j) :
    IsStationaryProductState ψ φ =
      (IsUnitFactorTuple φ ∧ ∀ i, reducedOp ψ i φ (φ i) = (sqProductOverlap ψ φ : ℂ) • φ i) := by
  rfl

@[simp]
theorem isStationaryProductState_iff (ψ : ⨂[ℂ] j, H j) (φ : ∀ j, H j) :
    IsStationaryProductState ψ φ ↔
      IsUnitFactorTuple φ ∧ ∀ i, reducedOp ψ i φ (φ i) = (sqProductOverlap ψ φ : ℂ) • φ i := by
  rfl

/-- Normalized self-consistent fixed-point map
`F(φ)_i = M_i({φ_j}_{j ≠ i}) φ_i / ‖M_i({φ_j}_{j ≠ i}) φ_i‖` (with unit-preserving fallback `φ i`
when `M_i φ_i = 0`). -/
def fixedPointMap (ψ : ⨂[ℂ] j, H j) (φ : ∀ j, H j) (i : ι) : H i := by
  classical
  exact if reducedOp ψ i φ (φ i) = 0 then φ i
    else (‖reducedOp ψ i φ (φ i)‖⁻¹ : ℂ) • reducedOp ψ i φ (φ i)

/-- When `reducedOp ψ i φ (φ i) ≠ 0`, `fixedPointMap ψ φ i` is literally
`‖M_i φ_i‖⁻¹ • M_i φ_i`. -/
theorem fixedPointMap_apply_of_ne_zero {ψ : ⨂[ℂ] j, H j} {φ : ∀ j, H j} {i : ι}
    (h : reducedOp ψ i φ (φ i) ≠ 0) :
    fixedPointMap ψ φ i = (‖reducedOp ψ i φ (φ i)‖⁻¹ : ℂ) • reducedOp ψ i φ (φ i) := by
  classical
  simp only [fixedPointMap, ite_eq_right_iff]
  intro h0
  exact absurd h0 h

/-- When `reducedOp ψ i φ (φ i) = 0`, `fixedPointMap ψ φ i = φ i`. -/
theorem fixedPointMap_apply_of_eq_zero {ψ : ⨂[ℂ] j, H j} {φ : ∀ j, H j} {i : ι}
    (h : reducedOp ψ i φ (φ i) = 0) :
    fixedPointMap ψ φ i = φ i := by
  classical
  simp only [fixedPointMap, ite_eq_left_iff]
  intro hne
  exact absurd h hne

/-- `fixedPointMap ψ` preserves `IsUnitFactorTuple`. -/
theorem fixedPointMap_isUnitFactorTuple (ψ : ⨂[ℂ] j, H j) {φ : ∀ j, H j}
    (hφ : IsUnitFactorTuple φ) :
    IsUnitFactorTuple (fixedPointMap ψ φ) := by
  intro i
  by_cases h : reducedOp ψ i φ (φ i) = 0
  · rw [fixedPointMap_apply_of_eq_zero h]
    exact hφ i
  · rw [fixedPointMap_apply_of_ne_zero h, isNormalizedState_iff, norm_smul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

end MultipartiteOperators

end Papers.arxiv_2511_11300
