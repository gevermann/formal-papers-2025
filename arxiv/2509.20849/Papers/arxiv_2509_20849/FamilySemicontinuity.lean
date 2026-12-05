module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oleksandr V. Maslyuchenko, Ziemowit M. Wójcicki, "Classification of Lipschitz derivatives in terms
of semicontinuity and the Baire limit functions", arXiv:2509.20849 (v1),
https://arxiv.org/abs/2509.20849v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Semicontinuity with Respect to a Family of Sets

Countable set-family operators (`setFamilyCompl`, `setFamilySigma`, `setFamilyDelta`), low-level
Borel set classes (`openSets`, `closedSets`, `gDeltaSets`, `fSigmaSets`, `gDeltaSigmaSets`,
`fSigmaDeltaSets`), and semicontinuity of extended-real-valued functions `f : X → EReal` with
respect to an arbitrary family `𝒜 : Set (Set X)` of subsets of `X`.

## Main declarations

* `Papers.arxiv_2509_20849.setFamilyCompl`, `Papers.arxiv_2509_20849.setFamilySigma`,
  `Papers.arxiv_2509_20849.setFamilyDelta`: complement, countable-union, and
  countable-intersection operators on `Set (Set X)`, together with algebraic duality and
  idempotence identities `Papers.arxiv_2509_20849.setFamilyCompl_compl`,
  `Papers.arxiv_2509_20849.setFamilyCompl_sigma`,
  `Papers.arxiv_2509_20849.setFamilyCompl_delta`,
  `Papers.arxiv_2509_20849.setFamilyCompl_delta_compl`,
  `Papers.arxiv_2509_20849.setFamilySigma_sigma`, and
  `Papers.arxiv_2509_20849.setFamilyDelta_delta`.
* `Papers.arxiv_2509_20849.openSets`, `Papers.arxiv_2509_20849.closedSets`,
  `Papers.arxiv_2509_20849.gDeltaSets`, `Papers.arxiv_2509_20849.fSigmaSets`,
  `Papers.arxiv_2509_20849.gDeltaSigmaSets`, `Papers.arxiv_2509_20849.fSigmaDeltaSets`:
  topological Borel set families on a topological space `X`, linked to `IsOpen`, `IsClosed`, and
  `IsGδ`.
* `Papers.arxiv_2509_20849.FamilyUpperSemicontinuous`,
  `Papers.arxiv_2509_20849.FamilyLowerSemicontinuous`: `𝒜`-upper and `𝒜`-lower semicontinuity
  of `f : X → EReal`, with equivalence to `UpperSemicontinuous` and `LowerSemicontinuous` for
  `𝒜 = openSets X` and negation duality.
* `Papers.arxiv_2509_20849.FamilyUpperSemicontinuous.preimage_Ici_mem_compl`,
  `Papers.arxiv_2509_20849.FamilyUpperSemicontinuous.preimage_Iio_top_mem_sigma`,
  `Papers.arxiv_2509_20849.FamilyUpperSemicontinuous.preimage_top_mem_sigma_compl`,
  `Papers.arxiv_2509_20849.FamilyUpperSemicontinuous.preimage_bot_mem_delta`,
  `Papers.arxiv_2509_20849.FamilyUpperSemicontinuous.preimage_Ioi_bot_mem_delta_compl`,
  `Papers.arxiv_2509_20849.FamilyUpperSemicontinuous.familyLowerSemicontinuous_compl_sigma`:
  level-set and duality properties of `𝒜`-upper semicontinuous maps.
* `Papers.arxiv_2509_20849.familyLowerSemicontinuous_iSup_of_familyUpperSemicontinuous`:
  countable supremum of `𝒜`-upper semicontinuous functions is `(𝒜_c)_σ`-lower semicontinuous.
* `Papers.arxiv_2509_20849.FamilyLowerSemicontinuous.preimage_Iic_mem_compl`,
  `Papers.arxiv_2509_20849.FamilyLowerSemicontinuous.preimage_Ioi_bot_mem_sigma`,
  `Papers.arxiv_2509_20849.FamilyLowerSemicontinuous.preimage_bot_mem_sigma_compl`,
  `Papers.arxiv_2509_20849.FamilyLowerSemicontinuous.preimage_top_mem_delta`,
  `Papers.arxiv_2509_20849.FamilyLowerSemicontinuous.preimage_Iio_top_mem_delta_compl`,
  `Papers.arxiv_2509_20849.FamilyLowerSemicontinuous.familyUpperSemicontinuous_compl_sigma`:
  level-set and duality properties of `𝒜`-lower semicontinuous maps.
* `Papers.arxiv_2509_20849.familyUpperSemicontinuous_iInf_of_familyLowerSemicontinuous`:
  countable infimum of `𝒜`-lower semicontinuous functions is `(𝒜_c)_σ`-upper semicontinuous.
* `Papers.arxiv_2509_20849.upperSemicontinuous_coe_ennreal_iff`,
  `Papers.arxiv_2509_20849.lowerSemicontinuous_coe_ennreal_iff`,
  `Papers.arxiv_2509_20849.familyLowerSemicontinuous_coe_ennreal_iSup`,
  `Papers.arxiv_2509_20849.familyUpperSemicontinuous_coe_ennreal_iInf`: semicontinuity bridges
  for `ℝ≥0∞`-valued functions coerced to `EReal`.
* `Papers.arxiv_2509_20849.familyUpperSemicontinuous_fSigmaSets_indicator_Ico`,
  `Papers.arxiv_2509_20849.familyLowerSemicontinuous_fSigmaSets_indicator_Ico`,
  `Papers.arxiv_2509_20849.not_upperSemicontinuous_indicator_Ico`,
  `Papers.arxiv_2509_20849.not_lowerSemicontinuous_indicator_Ico`: concrete witness on `ℝ`
  separating `fSigmaSets`-semicontinuity from classical semicontinuity.

## Source correspondence

* Source preprint: Maslyuchenko–Wójcicki, `arXiv:2509.20849v1`, Section 4
  ("Semicontinuity with respect to a family of sets"):
  - Set-family operators `𝒜_c`, `𝒜_σ`, `𝒜_δ` and Borel classes `𝒢_δ`, `ℱ_σ`:
    `Papers.arxiv_2509_20849.setFamilyCompl`, `Papers.arxiv_2509_20849.setFamilySigma`,
    `Papers.arxiv_2509_20849.setFamilyDelta`, `Papers.arxiv_2509_20849.openSets`,
    `Papers.arxiv_2509_20849.closedSets`, `Papers.arxiv_2509_20849.gDeltaSets`,
    `Papers.arxiv_2509_20849.fSigmaSets`, `Papers.arxiv_2509_20849.gDeltaSigmaSets`,
    `Papers.arxiv_2509_20849.fSigmaDeltaSets`.
  - Definitions of `𝒜`-upper and `𝒜`-lower semicontinuity and negation duality:
    `Papers.arxiv_2509_20849.FamilyUpperSemicontinuous`,
    `Papers.arxiv_2509_20849.FamilyLowerSemicontinuous`,
    `Papers.arxiv_2509_20849.familyUpperSemicontinuous_neg_iff`,
    `Papers.arxiv_2509_20849.familyLowerSemicontinuous_neg_iff`.
  - `\label{prop:duality_A-upper_semicontinuity}`:
    `Papers.arxiv_2509_20849.FamilyUpperSemicontinuous.preimage_Ici_mem_compl`,
    `Papers.arxiv_2509_20849.FamilyUpperSemicontinuous.preimage_Iio_top_mem_sigma`,
    `Papers.arxiv_2509_20849.FamilyUpperSemicontinuous.preimage_top_mem_sigma_compl`,
    `Papers.arxiv_2509_20849.FamilyUpperSemicontinuous.preimage_bot_mem_delta`,
    `Papers.arxiv_2509_20849.FamilyUpperSemicontinuous.preimage_Ioi_bot_mem_delta_compl`,
    `Papers.arxiv_2509_20849.FamilyUpperSemicontinuous.familyLowerSemicontinuous_compl_sigma`.
  - `\label{prop:sup_of_A-upper_semicontinuous}`:
    `Papers.arxiv_2509_20849.familyLowerSemicontinuous_iSup_of_familyUpperSemicontinuous`.
  - `\label{prop:duality_A-lower_semicontinuity}`:
    `Papers.arxiv_2509_20849.FamilyLowerSemicontinuous.preimage_Iic_mem_compl`,
    `Papers.arxiv_2509_20849.FamilyLowerSemicontinuous.preimage_Ioi_bot_mem_sigma`,
    `Papers.arxiv_2509_20849.FamilyLowerSemicontinuous.preimage_bot_mem_sigma_compl`,
    `Papers.arxiv_2509_20849.FamilyLowerSemicontinuous.preimage_top_mem_delta`,
    `Papers.arxiv_2509_20849.FamilyLowerSemicontinuous.preimage_Iio_top_mem_delta_compl`,
    `Papers.arxiv_2509_20849.FamilyLowerSemicontinuous.familyUpperSemicontinuous_compl_sigma`.
  - `\label{prop:inf_of_A-lower_semicontinuous}`:
    `Papers.arxiv_2509_20849.familyUpperSemicontinuous_iInf_of_familyLowerSemicontinuous`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_20849

open Filter Set Topology
open scoped ENNReal

section SetFamilyOperators

variable {X : Type*}

/-- The family `𝒜_c = {S ⊆ X | Sᶜ ∈ 𝒜}` of complements of sets in `𝒜`. -/
def setFamilyCompl (𝒜 : Set (Set X)) : Set (Set X) :=
  {S | Sᶜ ∈ 𝒜}

/-- The family `𝒜_σ` of countable unions of sequences of sets in `𝒜`. -/
def setFamilySigma (𝒜 : Set (Set X)) : Set (Set X) :=
  {S | ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜) ∧ S = ⋃ n, A n}

/-- The family `𝒜_δ` of countable intersections of sequences of sets in `𝒜`. -/
def setFamilyDelta (𝒜 : Set (Set X)) : Set (Set X) :=
  {S | ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜) ∧ S = ⋂ n, A n}

/-- Definitional equality for `setFamilyCompl`. -/
theorem setFamilyCompl_def (𝒜 : Set (Set X)) :
    setFamilyCompl 𝒜 = {S | Sᶜ ∈ 𝒜} :=
  (rfl)

/-- Definitional equality for `setFamilySigma`. -/
theorem setFamilySigma_def (𝒜 : Set (Set X)) :
    setFamilySigma 𝒜 = {S | ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜) ∧ S = ⋃ n, A n} :=
  (rfl)

/-- Definitional equality for `setFamilyDelta`. -/
theorem setFamilyDelta_def (𝒜 : Set (Set X)) :
    setFamilyDelta 𝒜 = {S | ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜) ∧ S = ⋂ n, A n} :=
  (rfl)

@[simp, grind =]
theorem mem_setFamilyCompl_iff {𝒜 : Set (Set X)} {S : Set X} :
    S ∈ setFamilyCompl 𝒜 ↔ Sᶜ ∈ 𝒜 :=
  Iff.rfl

@[simp, grind =]
theorem mem_setFamilySigma_iff {𝒜 : Set (Set X)} {S : Set X} :
    S ∈ setFamilySigma 𝒜 ↔ ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜) ∧ S = ⋃ n, A n :=
  Iff.rfl

@[simp, grind =]
theorem mem_setFamilyDelta_iff {𝒜 : Set (Set X)} {S : Set X} :
    S ∈ setFamilyDelta 𝒜 ↔ ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜) ∧ S = ⋂ n, A n :=
  Iff.rfl

/-- Representation of `setFamilyCompl 𝒜` as `{univ \ A | A ∈ 𝒜}`. -/
theorem setFamilyCompl_eq_image_sdiff (𝒜 : Set (Set X)) :
    setFamilyCompl 𝒜 = (fun A ↦ Set.univ \ A) '' 𝒜 := by
  ext S
  simp only [mem_setFamilyCompl_iff, mem_image, ← compl_eq_univ_sdiff]
  exact ⟨fun h ↦ ⟨Sᶜ, h, compl_compl S⟩, by rintro ⟨A, hA, rfl⟩; simpa using hA⟩

/-- Double complement of a set family is the identity: `(𝒜_c)_c = 𝒜`. -/
@[simp]
theorem setFamilyCompl_compl (𝒜 : Set (Set X)) :
    setFamilyCompl (setFamilyCompl 𝒜) = 𝒜 := by
  ext S
  simp

/-- Monotonicity of `setFamilyCompl` with respect to inclusion of set families. -/
theorem setFamilyCompl_mono {𝒜 ℬ : Set (Set X)} (h : 𝒜 ⊆ ℬ) :
    setFamilyCompl 𝒜 ⊆ setFamilyCompl ℬ :=
  fun _ hS ↦ h hS

/-- Monotonicity of `setFamilySigma` with respect to inclusion of set families. -/
theorem setFamilySigma_mono {𝒜 ℬ : Set (Set X)} (h : 𝒜 ⊆ ℬ) :
    setFamilySigma 𝒜 ⊆ setFamilySigma ℬ := by
  rintro S ⟨A, hA, rfl⟩
  exact ⟨A, fun n ↦ h (hA n), rfl⟩

/-- Monotonicity of `setFamilyDelta` with respect to inclusion of set families. -/
theorem setFamilyDelta_mono {𝒜 ℬ : Set (Set X)} (h : 𝒜 ⊆ ℬ) :
    setFamilyDelta 𝒜 ⊆ setFamilyDelta ℬ := by
  rintro S ⟨A, hA, rfl⟩
  exact ⟨A, fun n ↦ h (hA n), rfl⟩

/-- Every set in `𝒜` belongs to `setFamilySigma 𝒜`. -/
theorem subset_setFamilySigma (𝒜 : Set (Set X)) :
    𝒜 ⊆ setFamilySigma 𝒜 :=
  fun S hS ↦ ⟨fun _ ↦ S, fun _ ↦ hS, (iUnion_const S).symm⟩

/-- Every set in `𝒜` belongs to `setFamilyDelta 𝒜`. -/
theorem subset_setFamilyDelta (𝒜 : Set (Set X)) :
    𝒜 ⊆ setFamilyDelta 𝒜 :=
  fun S hS ↦ ⟨fun _ ↦ S, fun _ ↦ hS, (iInter_const S).symm⟩

/-- A countable union of sets in `𝒜` belongs to `setFamilySigma 𝒜`. -/
theorem iUnion_mem_setFamilySigma {𝒜 : Set (Set X)} {A : ℕ → Set X}
    (hA : ∀ n, A n ∈ 𝒜) : (⋃ n, A n) ∈ setFamilySigma 𝒜 :=
  ⟨A, hA, rfl⟩

/-- A countable intersection of sets in `𝒜` belongs to `setFamilyDelta 𝒜`. -/
theorem iInter_mem_setFamilyDelta {𝒜 : Set (Set X)} {A : ℕ → Set X}
    (hA : ∀ n, A n ∈ 𝒜) : (⋂ n, A n) ∈ setFamilyDelta 𝒜 :=
  ⟨A, hA, rfl⟩

/-- De Morgan duality `(𝒜_σ)_c = (𝒜_c)_δ` between countable unions and intersections. -/
theorem setFamilyCompl_sigma (𝒜 : Set (Set X)) :
    setFamilyCompl (setFamilySigma 𝒜) = setFamilyDelta (setFamilyCompl 𝒜) := by
  ext S
  simp only [mem_setFamilyCompl_iff, mem_setFamilySigma_iff, mem_setFamilyDelta_iff]
  constructor
  · rintro ⟨A, hA, hEq⟩
    refine ⟨fun n ↦ (A n)ᶜ, ?_, ?_⟩
    · intro n
      simpa using hA n
    · rw [← compl_iUnion, ← hEq, compl_compl]
  · rintro ⟨A, hA, rfl⟩
    refine ⟨fun n ↦ (A n)ᶜ, hA, ?_⟩
    rw [compl_iInter]

/-- De Morgan duality `(𝒜_δ)_c = (𝒜_c)_σ` between countable intersections and unions. -/
theorem setFamilyCompl_delta (𝒜 : Set (Set X)) :
    setFamilyCompl (setFamilyDelta 𝒜) = setFamilySigma (setFamilyCompl 𝒜) := by
  rw [← setFamilyCompl_compl 𝒜, ← setFamilyCompl_sigma, setFamilyCompl_compl,
    setFamilyCompl_compl]

/-- Conjugation identity `((𝒜_c)_δ)_c = 𝒜_σ`. -/
theorem setFamilyCompl_delta_compl (𝒜 : Set (Set X)) :
    setFamilyCompl (setFamilyDelta (setFamilyCompl 𝒜)) = setFamilySigma 𝒜 := by
  rw [setFamilyCompl_delta, setFamilyCompl_compl]

/-- Idempotence of the countable-union operator: `(𝒜_σ)_σ = 𝒜_σ`. -/
@[simp]
theorem setFamilySigma_sigma (𝒜 : Set (Set X)) :
    setFamilySigma (setFamilySigma 𝒜) = setFamilySigma 𝒜 := by
  refine Subset.antisymm ?_ (subset_setFamilySigma _)
  rintro S ⟨B, hB, rfl⟩
  choose A hA_mem hB_eq using hB
  refine ⟨fun k ↦ A k.unpair.1 k.unpair.2, fun k ↦ hA_mem _ _, ?_⟩
  ext x
  simp only [mem_iUnion, hB_eq]
  constructor
  · rintro ⟨n, m, hx⟩
    exact ⟨Nat.pair n m, by simpa [Nat.unpair_pair] using hx⟩
  · rintro ⟨k, hx⟩
    exact ⟨k.unpair.1, k.unpair.2, hx⟩

/-- Idempotence of the countable-intersection operator: `(𝒜_δ)_δ = 𝒜_δ`. -/
@[simp]
theorem setFamilyDelta_delta (𝒜 : Set (Set X)) :
    setFamilyDelta (setFamilyDelta 𝒜) = setFamilyDelta 𝒜 := by
  rw [← setFamilyCompl_compl (setFamilyDelta (setFamilyDelta 𝒜)), setFamilyCompl_delta,
    setFamilyCompl_delta, setFamilySigma_sigma, ← setFamilyCompl_delta, setFamilyCompl_compl]

end SetFamilyOperators

section TopologicalBorelClasses

/-- The family `𝒯` of open subsets of a topological space `X`. -/
def openSets (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {U | IsOpen U}

/-- The family `𝒯_c` of closed subsets of a topological space `X`. -/
def closedSets (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  setFamilyCompl (openSets X)

/-- The Borel class `𝒢_δ = 𝒯_δ` of `G_δ`-subsets of a topological space `X`. -/
def gDeltaSets (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  setFamilyDelta (openSets X)

/-- The Borel class `ℱ_σ = (𝒯_c)_σ` of `F_σ`-subsets of a topological space `X`. -/
def fSigmaSets (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  setFamilySigma (closedSets X)

/-- The Borel class `𝒢_{δσ} = (𝒢_δ)_σ` of `G_{δσ}`-subsets of a topological space `X`. -/
def gDeltaSigmaSets (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  setFamilySigma (gDeltaSets X)

/-- The Borel class `ℱ_{σδ} = (ℱ_σ)_δ` of `F_{σδ}`-subsets of a topological space `X`. -/
def fSigmaDeltaSets (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  setFamilyDelta (fSigmaSets X)

section Lemmas

variable {X : Type*} [TopologicalSpace X]

/-- Definitional equality for `openSets`. -/
theorem openSets_def :
    openSets X = {U | IsOpen U} :=
  (rfl)

/-- Definitional equality for `closedSets`. -/
theorem closedSets_def :
    closedSets X = setFamilyCompl (openSets X) :=
  (rfl)

/-- Definitional equality for `gDeltaSets`. -/
theorem gDeltaSets_def :
    gDeltaSets X = setFamilyDelta (openSets X) :=
  (rfl)

/-- Definitional equality for `fSigmaSets`. -/
theorem fSigmaSets_def :
    fSigmaSets X = setFamilySigma (closedSets X) :=
  (rfl)

/-- Definitional equality for `gDeltaSigmaSets`. -/
theorem gDeltaSigmaSets_def :
    gDeltaSigmaSets X = setFamilySigma (gDeltaSets X) :=
  (rfl)

/-- Definitional equality for `fSigmaDeltaSets`. -/
theorem fSigmaDeltaSets_def :
    fSigmaDeltaSets X = setFamilyDelta (fSigmaSets X) :=
  (rfl)

@[simp, grind =]
theorem mem_openSets_iff {S : Set X} :
    S ∈ openSets X ↔ IsOpen S :=
  Iff.rfl

@[simp, grind =]
theorem mem_closedSets_iff {S : Set X} :
    S ∈ closedSets X ↔ IsClosed S := by
  rw [closedSets_def, mem_setFamilyCompl_iff, mem_openSets_iff, isOpen_compl_iff]

@[simp, grind =]
theorem mem_gDeltaSets_iff_isGδ {S : Set X} :
    S ∈ gDeltaSets X ↔ IsGδ S := by
  rw [gDeltaSets_def, mem_setFamilyDelta_iff, isGδ_iff_eq_iInter_nat]
  simp only [mem_openSets_iff]

@[simp, grind =]
theorem mem_fSigmaSets_iff {S : Set X} :
    S ∈ fSigmaSets X ↔ ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ S = ⋃ n, F n := by
  rw [fSigmaSets_def, mem_setFamilySigma_iff]
  simp only [mem_closedSets_iff]

/-- A subset belongs to `fSigmaSets X` if and only if its complement is a `G_δ`-set. -/
theorem mem_fSigmaSets_iff_isGδ_compl {S : Set X} :
    S ∈ fSigmaSets X ↔ IsGδ Sᶜ := by
  rw [← mem_gDeltaSets_iff_isGδ, ← mem_setFamilyCompl_iff, gDeltaSets_def,
    setFamilyCompl_delta, ← closedSets_def, ← fSigmaSets_def]

@[simp, grind =]
theorem mem_gDeltaSigmaSets_iff {S : Set X} :
    S ∈ gDeltaSigmaSets X ↔ ∃ A : ℕ → Set X, (∀ n, IsGδ (A n)) ∧ S = ⋃ n, A n := by
  rw [gDeltaSigmaSets_def, mem_setFamilySigma_iff]
  simp only [mem_gDeltaSets_iff_isGδ]

@[simp, grind =]
theorem mem_fSigmaDeltaSets_iff {S : Set X} :
    S ∈ fSigmaDeltaSets X ↔ ∃ A : ℕ → Set X, (∀ n, A n ∈ fSigmaSets X) ∧ S = ⋂ n, A n := by
  rw [fSigmaDeltaSets_def, mem_setFamilyDelta_iff]

/-- Complement duality `(ℱ_σ)_c = 𝒢_δ`. -/
@[simp]
theorem setFamilyCompl_fSigmaSets :
    setFamilyCompl (fSigmaSets X) = gDeltaSets X := by
  rw [fSigmaSets_def, closedSets_def, setFamilyCompl_sigma, setFamilyCompl_compl, gDeltaSets_def]

/-- Complement duality `(𝒢_δ)_c = ℱ_σ`. -/
@[simp]
theorem setFamilyCompl_gDeltaSets :
    setFamilyCompl (gDeltaSets X) = fSigmaSets X := by
  rw [← setFamilyCompl_fSigmaSets, setFamilyCompl_compl]

/-- Complement duality `(ℱ_{σδ})_c = 𝒢_{δσ}`. -/
@[simp]
theorem setFamilyCompl_fSigmaDeltaSets :
    setFamilyCompl (fSigmaDeltaSets X) = gDeltaSigmaSets X := by
  rw [fSigmaDeltaSets_def, setFamilyCompl_delta, setFamilyCompl_fSigmaSets, gDeltaSigmaSets_def]

/-- Complement duality `(𝒢_{δσ})_c = ℱ_{σδ}`. -/
@[simp]
theorem setFamilyCompl_gDeltaSigmaSets :
    setFamilyCompl (gDeltaSigmaSets X) = fSigmaDeltaSets X := by
  rw [← setFamilyCompl_fSigmaDeltaSets, setFamilyCompl_compl]

/-- Closure of `ℱ_σ` under countable unions: `(ℱ_σ)_σ = ℱ_σ`. -/
@[simp]
theorem setFamilySigma_fSigmaSets :
    setFamilySigma (fSigmaSets X) = fSigmaSets X := by
  rw [fSigmaSets_def, setFamilySigma_sigma]

/-- Closure of `𝒢_δ` under countable intersections: `(𝒢_δ)_δ = 𝒢_δ`. -/
@[simp]
theorem setFamilyDelta_gDeltaSets :
    setFamilyDelta (gDeltaSets X) = gDeltaSets X := by
  rw [gDeltaSets_def, setFamilyDelta_delta]

end Lemmas

end TopologicalBorelClasses

section FamilySemicontinuity

section GeneralSetFamily

variable {X : Type*} {𝒜 ℬ : Set (Set X)} {f : X → EReal}

/-- A function `f : X → EReal` is `𝒜`-upper semicontinuous if `f ⁻¹' [-∞, γ) ∈ 𝒜` for every
real threshold `γ : ℝ`. -/
def FamilyUpperSemicontinuous (𝒜 : Set (Set X)) (f : X → EReal) : Prop :=
  ∀ γ : ℝ, f ⁻¹' Set.Iio (γ : EReal) ∈ 𝒜

/-- A function `f : X → EReal` is `𝒜`-lower semicontinuous if `f ⁻¹' (γ, +∞] ∈ 𝒜` for every
real threshold `γ : ℝ`. -/
def FamilyLowerSemicontinuous (𝒜 : Set (Set X)) (f : X → EReal) : Prop :=
  ∀ γ : ℝ, f ⁻¹' Set.Ioi (γ : EReal) ∈ 𝒜

/-- Definitional equality for `FamilyUpperSemicontinuous`. -/
theorem familyUpperSemicontinuous_def (𝒜 : Set (Set X)) (f : X → EReal) :
    FamilyUpperSemicontinuous 𝒜 f = (∀ γ : ℝ, f ⁻¹' Set.Iio (γ : EReal) ∈ 𝒜) :=
  (rfl)

/-- Definitional equality for `FamilyLowerSemicontinuous`. -/
theorem familyLowerSemicontinuous_def (𝒜 : Set (Set X)) (f : X → EReal) :
    FamilyLowerSemicontinuous 𝒜 f = (∀ γ : ℝ, f ⁻¹' Set.Ioi (γ : EReal) ∈ 𝒜) :=
  (rfl)

@[simp, grind =]
theorem familyUpperSemicontinuous_iff :
    FamilyUpperSemicontinuous 𝒜 f ↔ ∀ γ : ℝ, f ⁻¹' Set.Iio (γ : EReal) ∈ 𝒜 :=
  Iff.rfl

@[simp, grind =]
theorem familyLowerSemicontinuous_iff :
    FamilyLowerSemicontinuous 𝒜 f ↔ ∀ γ : ℝ, f ⁻¹' Set.Ioi (γ : EReal) ∈ 𝒜 :=
  Iff.rfl

/-- Monotonicity of `FamilyUpperSemicontinuous` in the set family `𝒜`. -/
theorem FamilyUpperSemicontinuous.mono (hf : FamilyUpperSemicontinuous 𝒜 f) (h : 𝒜 ⊆ ℬ) :
    FamilyUpperSemicontinuous ℬ f :=
  fun γ ↦ h (hf γ)

/-- Monotonicity of `FamilyLowerSemicontinuous` in the set family `𝒜`. -/
theorem FamilyLowerSemicontinuous.mono (hf : FamilyLowerSemicontinuous 𝒜 f) (h : 𝒜 ⊆ ℬ) :
    FamilyLowerSemicontinuous ℬ f :=
  fun γ ↦ h (hf γ)

/-- Negation duality: `-f` is `𝒜`-upper semicontinuous if and only if `f` is `𝒜`-lower
semicontinuous. -/
theorem familyUpperSemicontinuous_neg_iff :
    FamilyUpperSemicontinuous 𝒜 (-f) ↔ FamilyLowerSemicontinuous 𝒜 f := by
  simp only [familyUpperSemicontinuous_iff, familyLowerSemicontinuous_iff]
  constructor
  · intro hf γ
    have hpre : f ⁻¹' Ioi (γ : EReal) = (-f) ⁻¹' Iio ((-γ : ℝ) : EReal) := by
      ext x; simp
    rw [hpre]
    exact hf (-γ)
  · intro hf γ
    have hpre : (-f) ⁻¹' Iio (γ : EReal) = f ⁻¹' Ioi ((-γ : ℝ) : EReal) := by
      ext x; simp [EReal.neg_lt_comm]
    rw [hpre]
    exact hf (-γ)

/-- Negation duality: `-f` is `𝒜`-lower semicontinuous if and only if `f` is `𝒜`-upper
semicontinuous. -/
theorem familyLowerSemicontinuous_neg_iff :
    FamilyLowerSemicontinuous 𝒜 (-f) ↔ FamilyUpperSemicontinuous 𝒜 f := by
  rw [← familyUpperSemicontinuous_neg_iff, neg_neg]

/-! ### Duality and countable extrema for `𝒜`-semicontinuous maps -/

/-- For an `𝒜`-upper semicontinuous map `f : X → EReal`, the closed upper level set
`f ⁻¹' [γ, +∞]` belongs to `setFamilyCompl 𝒜` for every `γ : ℝ`. -/
theorem FamilyUpperSemicontinuous.preimage_Ici_mem_compl
    (hf : FamilyUpperSemicontinuous 𝒜 f) (γ : ℝ) :
    f ⁻¹' Set.Ici (γ : EReal) ∈ setFamilyCompl 𝒜 := by
  rw [mem_setFamilyCompl_iff, ← preimage_compl, compl_Ici]
  exact hf γ

/-- For an `𝒜`-upper semicontinuous map `f : X → EReal`, the set `f ⁻¹' [-∞, +∞)` belongs to
`setFamilySigma 𝒜`. -/
theorem FamilyUpperSemicontinuous.preimage_Iio_top_mem_sigma
    (hf : FamilyUpperSemicontinuous 𝒜 f) :
    f ⁻¹' Set.Iio (⊤ : EReal) ∈ setFamilySigma 𝒜 := by
  refine ⟨fun n : ℕ ↦ f ⁻¹' Set.Iio ((n : ℝ) : EReal), fun n ↦ hf n, ?_⟩
  ext x
  simp only [mem_preimage, mem_Iio, mem_iUnion]
  constructor
  · intro hx
    rcases eq_or_ne (f x) ⊥ with hbot | hbot
    · exact ⟨0, by simp [hbot]⟩
    · lift f x to ℝ using ⟨hx.ne, hbot⟩ with r
      obtain ⟨n, hn⟩ := exists_nat_gt r
      exact ⟨n, EReal.coe_lt_coe_iff.mpr hn⟩
  · rintro ⟨n, hn⟩
    exact hn.trans (EReal.coe_lt_top n)

/-- For an `𝒜`-upper semicontinuous map `f : X → EReal`, the `+∞`-level set `f ⁻¹' {⊤}` belongs
to `setFamilyCompl (setFamilySigma 𝒜)`. -/
theorem FamilyUpperSemicontinuous.preimage_top_mem_sigma_compl
    (hf : FamilyUpperSemicontinuous 𝒜 f) :
    f ⁻¹' {(⊤ : EReal)} ∈ setFamilyCompl (setFamilySigma 𝒜) := by
  rw [mem_setFamilyCompl_iff]
  have hcompl : (f ⁻¹' {(⊤ : EReal)})ᶜ = f ⁻¹' Set.Iio (⊤ : EReal) := by
    ext x
    simp [lt_top_iff_ne_top]
  rw [hcompl]
  exact hf.preimage_Iio_top_mem_sigma

/-- For an `𝒜`-upper semicontinuous map `f : X → EReal`, the `-∞`-level set `f ⁻¹' {⊥}` belongs
to `setFamilyDelta 𝒜`. -/
theorem FamilyUpperSemicontinuous.preimage_bot_mem_delta
    (hf : FamilyUpperSemicontinuous 𝒜 f) :
    f ⁻¹' {(⊥ : EReal)} ∈ setFamilyDelta 𝒜 := by
  refine ⟨fun n : ℕ ↦ f ⁻¹' Set.Iio ((-(n : ℝ)) : EReal), fun n ↦ hf (-(n : ℝ)), ?_⟩
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_Iio]
  constructor
  · intro hx n
    rw [hx]
    exact EReal.bot_lt_coe _
  · intro hx
    by_contra hne
    have htop : f x ≠ ⊤ := (hx 0).ne_top
    lift f x to ℝ using ⟨htop, hne⟩ with r
    obtain ⟨n, hn⟩ := exists_nat_gt (-r)
    have hlt : r < -(n : ℝ) := EReal.coe_lt_coe_iff.mp (hx n)
    linarith

/-- For an `𝒜`-upper semicontinuous map `f : X → EReal`, the set `f ⁻¹' (-∞, +∞]` belongs to
`setFamilyCompl (setFamilyDelta 𝒜)`. -/
theorem FamilyUpperSemicontinuous.preimage_Ioi_bot_mem_delta_compl
    (hf : FamilyUpperSemicontinuous 𝒜 f) :
    f ⁻¹' Set.Ioi (⊥ : EReal) ∈ setFamilyCompl (setFamilyDelta 𝒜) := by
  rw [mem_setFamilyCompl_iff]
  have hcompl : (f ⁻¹' Set.Ioi (⊥ : EReal))ᶜ = f ⁻¹' {(⊥ : EReal)} := by
    ext x
    simp [bot_lt_iff_ne_bot]
  rw [hcompl]
  exact hf.preimage_bot_mem_delta

/-- Every `𝒜`-upper semicontinuous map `f : X → EReal` is `(𝒜_c)_σ`-lower semicontinuous. -/
theorem FamilyUpperSemicontinuous.familyLowerSemicontinuous_compl_sigma
    (hf : FamilyUpperSemicontinuous 𝒜 f) :
    FamilyLowerSemicontinuous (setFamilySigma (setFamilyCompl 𝒜)) f := by
  intro γ
  refine ⟨fun n : ℕ ↦ f ⁻¹' Set.Ici ((γ + 1 / ((n : ℝ) + 1) : ℝ) : EReal),
    fun n ↦ hf.preimage_Ici_mem_compl _, ?_⟩
  ext x
  simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_Ici]
  constructor
  · intro hx
    rcases eq_or_ne (f x) ⊤ with htop | htop
    · exact ⟨0, by simp [htop]⟩
    · have hbot : f x ≠ ⊥ := ((EReal.bot_lt_coe γ).trans hx).ne'
      lift f x to ℝ using ⟨htop, hbot⟩ with r
      have hpos : 0 < r - γ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hx)
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (r - γ))
      refine ⟨n, EReal.coe_le_coe_iff.mpr ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hstep : 1 / ((n : ℝ) + 1) < r - γ := by
        rw [div_lt_iff₀ hn_pos]
        have hmul : 1 < (r - γ) * (n : ℝ) := by
          have := (div_lt_iff₀ hpos).mp hn
          linarith
        linarith
      linarith
  · rintro ⟨n, hn⟩
    have hlt : (γ : EReal) < ((γ + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      rw [EReal.coe_lt_coe_iff]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    exact hlt.trans_le hn

/-- Pointwise countable supremum of `𝒜`-upper semicontinuous functions `X → EReal` is
`(𝒜_c)_σ`-lower semicontinuous. -/
theorem familyLowerSemicontinuous_iSup_of_familyUpperSemicontinuous
    {f : ℕ → X → EReal} (hf : ∀ n, FamilyUpperSemicontinuous 𝒜 (f n)) :
    FamilyLowerSemicontinuous (setFamilySigma (setFamilyCompl 𝒜)) (fun x ↦ ⨆ n, f n x) := by
  intro γ
  have hpre : (fun x ↦ ⨆ n, f n x) ⁻¹' Set.Ioi (γ : EReal) =
      ⋃ n, f n ⁻¹' Set.Ioi (γ : EReal) := by
    ext x
    simp [lt_iSup_iff]
  rw [hpre, ← setFamilySigma_sigma (setFamilyCompl 𝒜)]
  exact iUnion_mem_setFamilySigma fun n ↦ (hf n).familyLowerSemicontinuous_compl_sigma γ

/-- For an `𝒜`-lower semicontinuous map `f : X → EReal`, the closed lower level set
`f ⁻¹' [-∞, γ]` belongs to `setFamilyCompl 𝒜` for every `γ : ℝ`. -/
theorem FamilyLowerSemicontinuous.preimage_Iic_mem_compl
    (hf : FamilyLowerSemicontinuous 𝒜 f) (γ : ℝ) :
    f ⁻¹' Set.Iic (γ : EReal) ∈ setFamilyCompl 𝒜 := by
  have hneg : FamilyUpperSemicontinuous 𝒜 (-f) := familyUpperSemicontinuous_neg_iff.mpr hf
  have hpre : f ⁻¹' Set.Iic (γ : EReal) = (-f) ⁻¹' Set.Ici ((-γ : ℝ) : EReal) := by
    ext x; simp
  rw [hpre]
  exact hneg.preimage_Ici_mem_compl (-γ)

/-- For an `𝒜`-lower semicontinuous map `f : X → EReal`, the set `f ⁻¹' (-∞, +∞]` belongs to
`setFamilySigma 𝒜`. -/
theorem FamilyLowerSemicontinuous.preimage_Ioi_bot_mem_sigma
    (hf : FamilyLowerSemicontinuous 𝒜 f) :
    f ⁻¹' Set.Ioi (⊥ : EReal) ∈ setFamilySigma 𝒜 := by
  have hneg : FamilyUpperSemicontinuous 𝒜 (-f) := familyUpperSemicontinuous_neg_iff.mpr hf
  have hpre : f ⁻¹' Set.Ioi (⊥ : EReal) = (-f) ⁻¹' Set.Iio (⊤ : EReal) := by
    ext x
    simp [bot_lt_iff_ne_bot, lt_top_iff_ne_top]
  rw [hpre]
  exact hneg.preimage_Iio_top_mem_sigma

/-- For an `𝒜`-lower semicontinuous map `f : X → EReal`, the `-∞`-level set `f ⁻¹' {⊥}` belongs
to `setFamilyCompl (setFamilySigma 𝒜)`. -/
theorem FamilyLowerSemicontinuous.preimage_bot_mem_sigma_compl
    (hf : FamilyLowerSemicontinuous 𝒜 f) :
    f ⁻¹' {(⊥ : EReal)} ∈ setFamilyCompl (setFamilySigma 𝒜) := by
  have hneg : FamilyUpperSemicontinuous 𝒜 (-f) := familyUpperSemicontinuous_neg_iff.mpr hf
  have hpre : f ⁻¹' {(⊥ : EReal)} = (-f) ⁻¹' {(⊤ : EReal)} := by
    ext x
    simp
  rw [hpre]
  exact hneg.preimage_top_mem_sigma_compl

/-- For an `𝒜`-lower semicontinuous map `f : X → EReal`, the `+∞`-level set `f ⁻¹' {⊤}` belongs
to `setFamilyDelta 𝒜`. -/
theorem FamilyLowerSemicontinuous.preimage_top_mem_delta
    (hf : FamilyLowerSemicontinuous 𝒜 f) :
    f ⁻¹' {(⊤ : EReal)} ∈ setFamilyDelta 𝒜 := by
  have hneg : FamilyUpperSemicontinuous 𝒜 (-f) := familyUpperSemicontinuous_neg_iff.mpr hf
  have hpre : f ⁻¹' {(⊤ : EReal)} = (-f) ⁻¹' {(⊥ : EReal)} := by
    ext x
    simp
  rw [hpre]
  exact hneg.preimage_bot_mem_delta

/-- For an `𝒜`-lower semicontinuous map `f : X → EReal`, the set `f ⁻¹' [-∞, +∞)` belongs to
`setFamilyCompl (setFamilyDelta 𝒜)`. -/
theorem FamilyLowerSemicontinuous.preimage_Iio_top_mem_delta_compl
    (hf : FamilyLowerSemicontinuous 𝒜 f) :
    f ⁻¹' Set.Iio (⊤ : EReal) ∈ setFamilyCompl (setFamilyDelta 𝒜) := by
  have hneg : FamilyUpperSemicontinuous 𝒜 (-f) := familyUpperSemicontinuous_neg_iff.mpr hf
  have hpre : f ⁻¹' Set.Iio (⊤ : EReal) = (-f) ⁻¹' Set.Ioi (⊥ : EReal) := by
    ext x
    simp [bot_lt_iff_ne_bot, lt_top_iff_ne_top]
  rw [hpre]
  exact hneg.preimage_Ioi_bot_mem_delta_compl

/-- Every `𝒜`-lower semicontinuous map `f : X → EReal` is `(𝒜_c)_σ`-upper semicontinuous. -/
theorem FamilyLowerSemicontinuous.familyUpperSemicontinuous_compl_sigma
    (hf : FamilyLowerSemicontinuous 𝒜 f) :
    FamilyUpperSemicontinuous (setFamilySigma (setFamilyCompl 𝒜)) f := by
  rw [← familyLowerSemicontinuous_neg_iff]
  exact (familyUpperSemicontinuous_neg_iff.mpr hf).familyLowerSemicontinuous_compl_sigma

/-- Pointwise countable infimum of `𝒜`-lower semicontinuous functions `X → EReal` is
`(𝒜_c)_σ`-upper semicontinuous. -/
theorem familyUpperSemicontinuous_iInf_of_familyLowerSemicontinuous
    {f : ℕ → X → EReal} (hf : ∀ n, FamilyLowerSemicontinuous 𝒜 (f n)) :
    FamilyUpperSemicontinuous (setFamilySigma (setFamilyCompl 𝒜)) (fun x ↦ ⨅ n, f n x) := by
  rw [← familyLowerSemicontinuous_neg_iff]
  have hneg_iInf : -(fun x ↦ ⨅ n, f n x) = fun x ↦ ⨆ n, (-f n) x := by
    ext x
    exact EReal.negOrderIso.map_iInf (fun n ↦ f n x)
  rw [hneg_iInf]
  exact familyLowerSemicontinuous_iSup_of_familyUpperSemicontinuous
    fun n ↦ familyUpperSemicontinuous_neg_iff.mpr (hf n)

end GeneralSetFamily

section TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- `FamilyUpperSemicontinuous (openSets X) f` coincides with `UpperSemicontinuous f` for
`f : X → EReal`. -/
theorem familyUpperSemicontinuous_openSets_iff {f : X → EReal} :
    FamilyUpperSemicontinuous (openSets X) f ↔ UpperSemicontinuous f := by
  rw [familyUpperSemicontinuous_iff, upperSemicontinuous_iff_isOpen_preimage]
  simp only [mem_openSets_iff]
  constructor
  · intro hf y
    induction y with
    | bot =>
      have hempty : f ⁻¹' Set.Iio (⊥ : EReal) = ∅ := by ext x; simp
      rw [hempty]
      exact isOpen_empty
    | coe r => exact hf r
    | top =>
      have htop : f ⁻¹' Set.Iio (⊤ : EReal) = ⋃ n : ℕ, f ⁻¹' Set.Iio ((n : ℝ) : EReal) := by
        ext x
        simp only [mem_preimage, mem_Iio, mem_iUnion]
        constructor
        · intro hx
          rcases eq_or_ne (f x) ⊥ with hbot | hbot
          · exact ⟨0, by simp [hbot]⟩
          · lift f x to ℝ using ⟨hx.ne, hbot⟩ with r
            obtain ⟨n, hn⟩ := exists_nat_gt r
            exact ⟨n, EReal.coe_lt_coe_iff.mpr hn⟩
        · rintro ⟨n, hn⟩
          exact hn.trans (EReal.coe_lt_top n)
      rw [htop]
      exact isOpen_iUnion fun n ↦ hf n
  · exact fun hf γ ↦ hf γ

/-- `FamilyLowerSemicontinuous (openSets X) f` coincides with `LowerSemicontinuous f` for
`f : X → EReal`. -/
theorem familyLowerSemicontinuous_openSets_iff {f : X → EReal} :
    FamilyLowerSemicontinuous (openSets X) f ↔ LowerSemicontinuous f := by
  rw [familyLowerSemicontinuous_iff, lowerSemicontinuous_iff_isOpen_preimage]
  simp only [mem_openSets_iff]
  constructor
  · intro hf y
    induction y with
    | bot =>
      have hbot : f ⁻¹' Set.Ioi (⊥ : EReal) = ⋃ n : ℕ, f ⁻¹' Set.Ioi ((-(n : ℝ)) : EReal) := by
        ext x
        simp only [mem_preimage, mem_Ioi, mem_iUnion]
        constructor
        · intro hx
          rcases eq_or_ne (f x) ⊤ with htop | htop
          · exact ⟨0, by simp [htop]⟩
          · lift f x to ℝ using ⟨htop, hx.ne'⟩ with r
            obtain ⟨n, hn⟩ := exists_nat_gt (-r)
            refine ⟨n, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
        · rintro ⟨n, hn⟩
          exact (EReal.bot_lt_coe _).trans hn
      rw [hbot]
      exact isOpen_iUnion fun n ↦ hf (-(n : ℝ))
    | coe r => exact hf r
    | top =>
      have hempty : f ⁻¹' Set.Ioi (⊤ : EReal) = ∅ := by ext x; simp
      rw [hempty]
      exact isOpen_empty
  · exact fun hf γ ↦ hf γ

/-! ### Coercion bridges from `ℝ≥0∞` to `EReal` -/

/-- An `ℝ≥0∞`-valued function `f : X → ℝ≥0∞` is upper semicontinuous after coercion to `EReal`
if and only if `f` is upper semicontinuous. -/
theorem upperSemicontinuous_coe_ennreal_iff {f : X → ℝ≥0∞} :
    UpperSemicontinuous (fun x ↦ (f x : EReal)) ↔ UpperSemicontinuous f := by
  constructor
  · intro hf
    have hcomp := EReal.continuous_toENNReal.comp_upperSemicontinuous hf
      (fun _ _ h ↦ EReal.toENNReal_le_toENNReal h)
    simpa [Function.comp_def] using hcomp
  · intro hf
    exact continuous_coe_ennreal_ereal.comp_upperSemicontinuous hf
      EReal.coe_ennreal_strictMono.monotone

/-- An `ℝ≥0∞`-valued function `f : X → ℝ≥0∞` is lower semicontinuous after coercion to `EReal`
if and only if `f` is lower semicontinuous. -/
theorem lowerSemicontinuous_coe_ennreal_iff {f : X → ℝ≥0∞} :
    LowerSemicontinuous (fun x ↦ (f x : EReal)) ↔ LowerSemicontinuous f := by
  constructor
  · intro hf
    have hcomp := EReal.continuous_toENNReal.comp_lowerSemicontinuous hf
      (fun _ _ h ↦ EReal.toENNReal_le_toENNReal h)
    simpa [Function.comp_def] using hcomp
  · intro hf
    exact continuous_coe_ennreal_ereal.comp_lowerSemicontinuous hf
      EReal.coe_ennreal_strictMono.monotone

private lemma coe_ennreal_iSup_nat (f : ℕ → ℝ≥0∞) :
    ((⨆ n, f n : ℝ≥0∞) : EReal) = ⨆ n, (f n : EReal) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_iSup f n))
  rcases le_or_gt (⨆ n, (f n : EReal)) 0 with hle | hpos
  · have hfn : ∀ n, f n = 0 := by
      intro n
      have h1 : (f n : EReal) ≤ 0 := (le_iSup (fun m ↦ (f m : EReal)) n).trans hle
      exact nonpos_iff_eq_zero.mp (EReal.coe_ennreal_le_coe_ennreal_iff.mp h1)
    simp [hfn]
  · have hnonneg : (0 : EReal) ≤ ⨆ n, (f n : EReal) := hpos.le
    rw [← EReal.coe_toENNReal hnonneg, EReal.coe_ennreal_le_coe_ennreal_iff]
    refine iSup_le fun n ↦ ?_
    simpa using EReal.toENNReal_le_toENNReal (le_iSup (fun m ↦ (f m : EReal)) n)

private lemma coe_ennreal_iInf_nat (f : ℕ → ℝ≥0∞) :
    ((⨅ n, f n : ℝ≥0∞) : EReal) = ⨅ n, (f n : EReal) := by
  refine le_antisymm (le_iInf fun n ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf_le f n)) ?_
  have hnonneg : (0 : EReal) ≤ ⨅ n, (f n : EReal) :=
    le_iInf fun n ↦ EReal.coe_ennreal_nonneg (f n)
  rw [← EReal.coe_toENNReal hnonneg, EReal.coe_ennreal_le_coe_ennreal_iff]
  refine le_iInf fun n ↦ ?_
  simpa using EReal.toENNReal_le_toENNReal (iInf_le (fun m ↦ (f m : EReal)) n)

/-- Pointwise countable supremum of upper semicontinuous maps `X → ℝ≥0∞`, coerced to `EReal`, is
`fSigmaSets`-lower semicontinuous. -/
theorem familyLowerSemicontinuous_coe_ennreal_iSup
    {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, UpperSemicontinuous (f n)) :
    FamilyLowerSemicontinuous (fSigmaSets X) (fun x ↦ ((⨆ n, f n x : ℝ≥0∞) : EReal)) := by
  have heq : (fun x ↦ ((⨆ n, f n x : ℝ≥0∞) : EReal)) = fun x ↦ ⨆ n, (f n x : EReal) := by
    ext x
    exact coe_ennreal_iSup_nat (fun n ↦ f n x)
  rw [heq, fSigmaSets_def, closedSets_def]
  exact familyLowerSemicontinuous_iSup_of_familyUpperSemicontinuous fun n ↦
    familyUpperSemicontinuous_openSets_iff.mpr (upperSemicontinuous_coe_ennreal_iff.mpr (hf n))

/-- Pointwise countable infimum of lower semicontinuous maps `X → ℝ≥0∞`, coerced to `EReal`, is
`fSigmaSets`-upper semicontinuous. -/
theorem familyUpperSemicontinuous_coe_ennreal_iInf
    {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, LowerSemicontinuous (f n)) :
    FamilyUpperSemicontinuous (fSigmaSets X) (fun x ↦ ((⨅ n, f n x : ℝ≥0∞) : EReal)) := by
  have heq : (fun x ↦ ((⨅ n, f n x : ℝ≥0∞) : EReal)) = fun x ↦ ⨅ n, (f n x : EReal) := by
    ext x
    exact coe_ennreal_iInf_nat (fun n ↦ f n x)
  rw [heq, fSigmaSets_def, closedSets_def]
  exact familyUpperSemicontinuous_iInf_of_familyLowerSemicontinuous fun n ↦
    familyLowerSemicontinuous_openSets_iff.mpr (lowerSemicontinuous_coe_ennreal_iff.mpr (hf n))

end TopologicalSpace

section Witnesses

private lemma mem_fSigmaSets_Ico :
    Set.Ico (0 : ℝ) 1 ∈ fSigmaSets ℝ := by
  rw [mem_fSigmaSets_iff]
  refine ⟨fun n : ℕ ↦ Set.Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 2)), fun _ ↦ isClosed_Icc, ?_⟩
  ext x
  simp only [mem_Ico, mem_iUnion, mem_Icc]
  constructor
  · rintro ⟨hx0, hx1⟩
    have hpos : 0 < 1 - x := sub_pos.mpr hx1
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - x))
    refine ⟨n, hx0, ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlt : 1 / ((n : ℝ) + 2) < 1 - x := by
      rw [div_lt_iff₀ hn_pos]
      have hmul : 1 < (1 - x) * (n : ℝ) := by
        have := (div_lt_iff₀ hpos).mp hn
        linarith
      linarith
    linarith
  · rintro ⟨n, hx0, hxn⟩
    refine ⟨hx0, ?_⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith

private lemma mem_fSigmaSets_compl_Ico :
    (Set.Ico (0 : ℝ) 1)ᶜ ∈ fSigmaSets ℝ := by
  rw [mem_fSigmaSets_iff]
  refine ⟨fun n : ℕ ↦ Set.Iic (-(1 / ((n : ℝ) + 1))) ∪ Set.Ici (1 : ℝ),
    fun _ ↦ isClosed_Iic.union isClosed_Ici, ?_⟩
  ext x
  simp only [mem_compl_iff, mem_Ico, not_and_or, not_le, not_lt, mem_iUnion, mem_union,
    mem_Iic, mem_Ici]
  constructor
  · rintro (hx0 | hx1)
    · have hpos : 0 < -x := neg_pos.mpr hx0
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (-x))
      refine ⟨n, Or.inl ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlt : 1 / ((n : ℝ) + 1) < -x := by
        rw [div_lt_iff₀ hn_pos]
        have hmul : 1 < (-x) * (n : ℝ) := by
          have := (div_lt_iff₀ hpos).mp hn
          linarith
        linarith
      linarith
    · exact ⟨0, Or.inr hx1⟩
  · rintro ⟨n, hxn | hx1⟩
    · left
      have hneg : -(1 / ((n : ℝ) + 1)) < 0 := neg_neg_of_pos (by positivity)
      exact hxn.trans_lt hneg
    · exact Or.inr hx1

/-- The `EReal`-valued indicator of `[0, 1) ⊆ ℝ` is `fSigmaSets`-upper semicontinuous. -/
theorem familyUpperSemicontinuous_fSigmaSets_indicator_Ico :
    FamilyUpperSemicontinuous (fSigmaSets ℝ)
      (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : EReal))) := by
  intro γ
  by_cases h0 : γ ≤ 0
  · have hempty : Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : EReal)) ⁻¹'
        Set.Iio (γ : EReal) = ∅ := by
      ext x
      by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;> simp only [mem_preimage, mem_Iio, indicator_of_mem,
        indicator_of_notMem, hx, not_false_eq_true, mem_empty_iff_false, iff_false, not_lt]
      · exact (EReal.coe_le_coe_iff.mpr h0).trans zero_le_one
      · exact EReal.coe_le_coe_iff.mpr h0
    rw [hempty]
    exact subset_setFamilySigma _ (mem_closedSets_iff.mpr isClosed_empty)
  · push Not at h0
    by_cases h1 : γ ≤ 1
    · have hcompl : Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : EReal)) ⁻¹'
          Set.Iio (γ : EReal) = (Set.Ico (0 : ℝ) 1)ᶜ := by
        ext x
        by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
        · simp only [mem_preimage, mem_Iio, indicator_of_mem hx, mem_compl_iff, hx,
            not_true_eq_false, iff_false, not_lt]
          exact EReal.coe_le_coe_iff.mpr h1
        · simp only [mem_preimage, mem_Iio, indicator_of_notMem hx, mem_compl_iff, hx,
            not_false_eq_true, iff_true]
          exact EReal.coe_lt_coe_iff.mpr h0
      rw [hcompl]
      exact mem_fSigmaSets_compl_Ico
    · push Not at h1
      have huniv : Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : EReal)) ⁻¹'
          Set.Iio (γ : EReal) = Set.univ := by
        ext x
        by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;> simp only [mem_preimage, mem_Iio,
          indicator_of_mem, indicator_of_notMem, hx, not_false_eq_true, mem_univ, iff_true]
        · exact EReal.coe_lt_coe_iff.mpr h1
        · exact EReal.coe_lt_coe_iff.mpr h0
      rw [huniv]
      exact subset_setFamilySigma _ (mem_closedSets_iff.mpr isClosed_univ)

/-- The `EReal`-valued indicator of `[0, 1) ⊆ ℝ` is `fSigmaSets`-lower semicontinuous. -/
theorem familyLowerSemicontinuous_fSigmaSets_indicator_Ico :
    FamilyLowerSemicontinuous (fSigmaSets ℝ)
      (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : EReal))) := by
  intro γ
  by_cases h0 : γ < 0
  · have huniv : Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : EReal)) ⁻¹'
        Set.Ioi (γ : EReal) = Set.univ := by
      ext x
      by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;> simp only [mem_preimage, mem_Ioi,
        indicator_of_mem, indicator_of_notMem, hx, not_false_eq_true, mem_univ, iff_true]
      · exact (EReal.coe_lt_coe_iff.mpr h0).trans_le zero_le_one
      · exact EReal.coe_lt_coe_iff.mpr h0
    rw [huniv]
    exact subset_setFamilySigma _ (mem_closedSets_iff.mpr isClosed_univ)
  · push Not at h0
    by_cases h1 : γ < 1
    · have hself : Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : EReal)) ⁻¹'
          Set.Ioi (γ : EReal) = Set.Ico (0 : ℝ) 1 := by
        ext x
        by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;> simp only [mem_preimage, mem_Ioi,
          indicator_of_mem, indicator_of_notMem, hx, not_false_eq_true, iff_true, iff_false,
          not_lt]
        · exact EReal.coe_lt_coe_iff.mpr h1
        · exact EReal.coe_le_coe_iff.mpr h0
      rw [hself]
      exact mem_fSigmaSets_Ico
    · push Not at h1
      have hempty : Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : EReal)) ⁻¹'
          Set.Ioi (γ : EReal) = ∅ := by
        ext x
        by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;> simp only [mem_preimage, mem_Ioi,
          indicator_of_mem, indicator_of_notMem, hx, not_false_eq_true, mem_empty_iff_false,
          iff_false, not_lt]
        · exact EReal.coe_le_coe_iff.mpr h1
        · exact zero_le_one.trans (EReal.coe_le_coe_iff.mpr h1)
      rw [hempty]
      exact subset_setFamilySigma _ (mem_closedSets_iff.mpr isClosed_empty)

/-- The `EReal`-valued indicator of `[0, 1) ⊆ ℝ` is not classically upper semicontinuous. -/
theorem not_upperSemicontinuous_indicator_Ico :
    ¬ UpperSemicontinuous (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : EReal))) := by
  intro husc
  have hopen : IsOpen ((Set.Ico (0 : ℝ) 1)ᶜ) := by
    have hpre : Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : EReal)) ⁻¹'
        Set.Iio ((1 : ℝ) : EReal) = (Set.Ico (0 : ℝ) 1)ᶜ := by
      ext x; by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;> simp [hx]
    have h1 := husc.isOpen_preimage ((1 : ℝ) : EReal)
    rwa [hpre] at h1
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen 1 (by simp)
  let y : ℝ := max (1 / 2) (1 - r / 2)
  have hy_ball : y ∈ Metric.ball (1 : ℝ) r := by
    have hy_lt1 : y < 1 := max_lt (by norm_num) (by linarith)
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
    linarith [le_max_right (1 / 2) (1 - r / 2)]
  exact hsub hy_ball ⟨by linarith [le_max_left (1 / 2) (1 - r / 2)],
    max_lt (by norm_num) (by linarith)⟩

/-- The `EReal`-valued indicator of `[0, 1) ⊆ ℝ` is not classically lower semicontinuous. -/
theorem not_lowerSemicontinuous_indicator_Ico :
    ¬ LowerSemicontinuous (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : EReal))) := by
  intro hlsc
  have hopen : IsOpen (Set.Ico (0 : ℝ) 1) := by
    have hpre : Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : EReal)) ⁻¹'
        Set.Ioi ((0 : ℝ) : EReal) = Set.Ico (0 : ℝ) 1 := by
      ext x; by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;> simp [hx]
    have h0 := hlsc.isOpen_preimage ((0 : ℝ) : EReal)
    rwa [hpre] at h0
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen 0 (by simp)
  have hneg_ball : -r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (by linarith)]; linarith
  linarith [(hsub hneg_ball).1]

end Witnesses

end FamilySemicontinuity

end Papers.arxiv_2509_20849
