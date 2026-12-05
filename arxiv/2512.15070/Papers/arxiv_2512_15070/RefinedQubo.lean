module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander While, Chen Chen, "QUBO
   Formulations for MIP Symmetry Detection", arXiv:2512.15070 (v1),
   https://arxiv.org/abs/2512.15070v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15070.FullReducedQubo

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sparsity- and Attribute-Refined Reduced QUBO and QUBO-Plus Formulations

Sparsity- and attribute-refined index sets $\Pi$ and $\Sigma$, refined Reduced QUBO
($H_{\mathrm{Reduced}}$), and refined Reduced QUBO-Plus formulations for detecting MIP formulation
symmetries, together with exact equivalence between zero-energy solutions and attribute-preserving
formulation symmetry pairs.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2512_15070`:

- **Refined index sets and variable counts**:
  `MipProblem.piVarSetRefined`, `MipProblem.sigmaConSetRefined`,
  `MipProblem.piVarSetRefined_subset_piVarSet`,
  `MipProblem.sigmaConSetRefined_subset_sigmaConSet`,
  `MipProblem.qReducedRefined`, `MipProblem.qReducedRefined_le_qReduced`.
- **Refined zero-extension and restriction maps**:
  `MipProblem.extendPiVarRefined`, `MipProblem.extendSigmaConRefined`,
  `MipProblem.restrictPiVarRefined`, `MipProblem.restrictSigmaConRefined`.
- **Refined Reduced QUBO and symmetry characterizations**:
  `MipProblem.hReducedRefined`,
  `MipProblem.cor_reducedRefined_symmetry_of_eq_zero`,
  `MipProblem.isFormulationSymmetry_of_refined`,
  `MipProblem.isFormulationSymmetryPair_refined_eq_zero`,
  `MipProblem.cor_reducedRefined_exists_eq_zero_of_isFormulationSymmetry`,
  `MipProblem.cor_reducedRefined_sparsity_exists_eq_zero_of_isFormulationSymmetry`,
  `MipProblem.isLeast_hReducedRefined`.
- **Refined Reduced QUBO-Plus formulation and non-vacuity**:
  `MipProblem.IsReducedQuboPlusRefinedFeasible`,
  `MipProblem.hReducedQuboPlusRefinedObj`,
  `MipProblem.isReducedQuboPlusRefined_opt_iff`,
  `MipProblem.isLeast_hReducedQuboPlusRefinedObj`,
  `exists_refinedReducedQubo_nontrivial_symmetry`.

## Source correspondence

Formalizes sparsity and attribute refinement of $\Pi$ and $\Sigma$ (Section 2.1, lines 124–134),
the refined Reduced QUBO ($H_{\mathrm{Reduced}}$, Section 2.2), and the refined Reduced QUBO-Plus
formulation (Section 2.2.2) of `00ipco.tex` (`arXiv:2512.15070v1`). All
results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_15070

open scoped Matrix
open PaperLib

private lemma permMatrix_apply {ι : Type*} [DecidableEq ι] (π : Equiv.Perm ι) (i j : ι) :
    π.permMatrix ℝ i j = if π i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

namespace MipProblem

variable {m n : ℕ} (P : MipProblem m n)

/-- Sparsity- and attribute-refined set of reasonable variable index pairs `(j, j')` with
`j' ∈ P.rVarRefined varAttr j`. -/
noncomputable def piVarSetRefined {κ₁ : Type*} (varAttr : Fin n → κ₁) :
    Finset (Fin n × Fin n) :=
  @Finset.filter (Fin n × Fin n) (fun p ↦ p.2 ∈ P.rVarRefined varAttr p.1)
    (Classical.decPred _) Finset.univ

lemma piVarSetRefined_def {κ₁ : Type*} (varAttr : Fin n → κ₁) :
    P.piVarSetRefined varAttr =
      @Finset.filter (Fin n × Fin n) (fun p ↦ p.2 ∈ P.rVarRefined varAttr p.1)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_piVarSetRefined_iff {κ₁ : Type*} {varAttr : Fin n → κ₁} {p : Fin n × Fin n} :
    p ∈ P.piVarSetRefined varAttr ↔ p.2 ∈ P.rVarRefined varAttr p.1 := by
  simp [piVarSetRefined]

private lemma mem_rVarRefined_comm {κ₁ : Type*} {varAttr : Fin n → κ₁} {j j' : Fin n} :
    j' ∈ P.rVarRefined varAttr j ↔ j ∈ P.rVarRefined varAttr j' := by
  simp only [P.mem_rVarRefined_iff, eq_comm]

/-- Every sparsity- and attribute-refined variable pair belongs to `P.piVarSet`. -/
theorem piVarSetRefined_subset_piVarSet {κ₁ : Type*} (varAttr : Fin n → κ₁) :
    P.piVarSetRefined varAttr ⊆ P.piVarSet := by
  intro p hp
  rw [P.mem_piVarSet_iff]
  exact P.rVarRefined_subset_rVar varAttr p.1 (P.mem_piVarSetRefined_iff.mp hp)

/-- Sparsity- and attribute-refined set of reasonable constraint index pairs `(i, i')` with
`i' ∈ P.rConRefined conAttr i`. -/
noncomputable def sigmaConSetRefined {κ₂ : Type*} (conAttr : Fin m → κ₂) :
    Finset (Fin m × Fin m) :=
  @Finset.filter (Fin m × Fin m) (fun p ↦ p.2 ∈ P.rConRefined conAttr p.1)
    (Classical.decPred _) Finset.univ

lemma sigmaConSetRefined_def {κ₂ : Type*} (conAttr : Fin m → κ₂) :
    P.sigmaConSetRefined conAttr =
      @Finset.filter (Fin m × Fin m) (fun p ↦ p.2 ∈ P.rConRefined conAttr p.1)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_sigmaConSetRefined_iff {κ₂ : Type*} {conAttr : Fin m → κ₂} {p : Fin m × Fin m} :
    p ∈ P.sigmaConSetRefined conAttr ↔ p.2 ∈ P.rConRefined conAttr p.1 := by
  simp [sigmaConSetRefined]

private lemma mem_rConRefined_comm {κ₂ : Type*} {conAttr : Fin m → κ₂} {i i' : Fin m} :
    i' ∈ P.rConRefined conAttr i ↔ i ∈ P.rConRefined conAttr i' := by
  simp only [P.mem_rConRefined_iff, eq_comm]

/-- Every sparsity- and attribute-refined constraint pair belongs to `P.sigmaConSet`. -/
theorem sigmaConSetRefined_subset_sigmaConSet {κ₂ : Type*} (conAttr : Fin m → κ₂) :
    P.sigmaConSetRefined conAttr ⊆ P.sigmaConSet := by
  intro p hp
  rw [P.mem_sigmaConSet_iff]
  exact P.rConRefined_subset_rCon conAttr p.1 (P.mem_sigmaConSetRefined_iff.mp hp)

/-- Total number of binary decision variables in the sparsity- and attribute-refined Reduced
QUBO formulation. -/
noncomputable def qReducedRefined {κ₁ κ₂ : Type*} (varAttr : Fin n → κ₁)
    (conAttr : Fin m → κ₂) : ℕ :=
  (P.piVarSetRefined varAttr).card + (P.sigmaConSetRefined conAttr).card

lemma qReducedRefined_def {κ₁ κ₂ : Type*} (varAttr : Fin n → κ₁) (conAttr : Fin m → κ₂) :
    P.qReducedRefined varAttr conAttr =
      (P.piVarSetRefined varAttr).card + (P.sigmaConSetRefined conAttr).card := by rfl

/-- Sparsity and attribute refinement never increases the Reduced QUBO variable count. -/
theorem qReducedRefined_le_qReduced {κ₁ κ₂ : Type*} (varAttr : Fin n → κ₁)
    (conAttr : Fin m → κ₂) : P.qReducedRefined varAttr conAttr ≤ P.qReduced := by
  rw [P.qReducedRefined_def, P.qReduced_eq_card]
  exact Nat.add_le_add
    (Finset.card_le_card (P.piVarSetRefined_subset_piVarSet varAttr))
    (Finset.card_le_card (P.sigmaConSetRefined_subset_sigmaConSet conAttr))

/-- Zero-extension of refined reduced variable vector `πR : P.piVarSetRefined varAttr → ℝ` to an
`n × n` matrix by fixing entries outside `P.piVarSetRefined varAttr` to `0`. -/
noncomputable def extendPiVarRefined {κ₁ : Type*} (varAttr : Fin n → κ₁)
    (πR : P.piVarSetRefined varAttr → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j j' ↦ if h : (j, j') ∈ P.piVarSetRefined varAttr then πR ⟨(j, j'), h⟩ else 0

lemma extendPiVarRefined_def {κ₁ : Type*} (varAttr : Fin n → κ₁)
    (πR : P.piVarSetRefined varAttr → ℝ) :
    P.extendPiVarRefined varAttr πR =
      Matrix.of fun j j' ↦
        if h : (j, j') ∈ P.piVarSetRefined varAttr then πR ⟨(j, j'), h⟩ else 0 := by rfl

@[simp]
lemma extendPiVarRefined_apply {κ₁ : Type*} (varAttr : Fin n → κ₁)
    (πR : P.piVarSetRefined varAttr → ℝ) (j j' : Fin n) :
    P.extendPiVarRefined varAttr πR j j' =
      if h : (j, j') ∈ P.piVarSetRefined varAttr then πR ⟨(j, j'), h⟩ else 0 := by rfl

@[simp 1100]
theorem extendPiVarRefined_apply_of_mem {κ₁ : Type*} {varAttr : Fin n → κ₁}
    {πR : P.piVarSetRefined varAttr → ℝ} {j j' : Fin n}
    (h : (j, j') ∈ P.piVarSetRefined varAttr) :
    P.extendPiVarRefined varAttr πR j j' = πR ⟨(j, j'), h⟩ :=
  by simp [h]

/-- Zero-extension of refined reduced constraint vector `σR : P.sigmaConSetRefined conAttr → ℝ`
to an `m × m` matrix by fixing entries outside `P.sigmaConSetRefined conAttr` to `0`. -/
noncomputable def extendSigmaConRefined {κ₂ : Type*} (conAttr : Fin m → κ₂)
    (σR : P.sigmaConSetRefined conAttr → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i i' ↦ if h : (i, i') ∈ P.sigmaConSetRefined conAttr then σR ⟨(i, i'), h⟩ else 0

lemma extendSigmaConRefined_def {κ₂ : Type*} (conAttr : Fin m → κ₂)
    (σR : P.sigmaConSetRefined conAttr → ℝ) :
    P.extendSigmaConRefined conAttr σR =
      Matrix.of fun i i' ↦
        if h : (i, i') ∈ P.sigmaConSetRefined conAttr then σR ⟨(i, i'), h⟩ else 0 := by rfl

@[simp]
lemma extendSigmaConRefined_apply {κ₂ : Type*} (conAttr : Fin m → κ₂)
    (σR : P.sigmaConSetRefined conAttr → ℝ) (i i' : Fin m) :
    P.extendSigmaConRefined conAttr σR i i' =
      if h : (i, i') ∈ P.sigmaConSetRefined conAttr then σR ⟨(i, i'), h⟩ else 0 := by rfl

@[simp 1100]
theorem extendSigmaConRefined_apply_of_mem {κ₂ : Type*} {conAttr : Fin m → κ₂}
    {σR : P.sigmaConSetRefined conAttr → ℝ} {i i' : Fin m}
    (h : (i, i') ∈ P.sigmaConSetRefined conAttr) :
    P.extendSigmaConRefined conAttr σR i i' = σR ⟨(i, i'), h⟩ :=
  by simp [h]

/-- Restriction of an `n × n` variable matrix `π` to `P.piVarSetRefined varAttr`. -/
def restrictPiVarRefined {κ₁ : Type*} (varAttr : Fin n → κ₁)
    (π : Matrix (Fin n) (Fin n) ℝ) : P.piVarSetRefined varAttr → ℝ :=
  fun p ↦ π p.1.1 p.1.2

lemma restrictPiVarRefined_def {κ₁ : Type*} (varAttr : Fin n → κ₁)
    (π : Matrix (Fin n) (Fin n) ℝ) :
    P.restrictPiVarRefined varAttr π = fun p ↦ π p.1.1 p.1.2 := by rfl

@[simp]
lemma restrictPiVarRefined_apply {κ₁ : Type*} (varAttr : Fin n → κ₁)
    (π : Matrix (Fin n) (Fin n) ℝ) (p : P.piVarSetRefined varAttr) :
    P.restrictPiVarRefined varAttr π p = π p.1.1 p.1.2 := by rfl

/-- Restriction of an `m × m` constraint matrix `σ` to `P.sigmaConSetRefined conAttr`. -/
def restrictSigmaConRefined {κ₂ : Type*} (conAttr : Fin m → κ₂)
    (σ : Matrix (Fin m) (Fin m) ℝ) : P.sigmaConSetRefined conAttr → ℝ :=
  fun p ↦ σ p.1.1 p.1.2

lemma restrictSigmaConRefined_def {κ₂ : Type*} (conAttr : Fin m → κ₂)
    (σ : Matrix (Fin m) (Fin m) ℝ) :
    P.restrictSigmaConRefined conAttr σ = fun p ↦ σ p.1.1 p.1.2 := by rfl

@[simp]
lemma restrictSigmaConRefined_apply {κ₂ : Type*} (conAttr : Fin m → κ₂)
    (σ : Matrix (Fin m) (Fin m) ℝ) (p : P.sigmaConSetRefined conAttr) :
    P.restrictSigmaConRefined conAttr σ p = σ p.1.1 p.1.2 := by rfl

@[simp]
theorem restrictPiVarRefined_extendPiVarRefined {κ₁ : Type*} (varAttr : Fin n → κ₁)
    (πR : P.piVarSetRefined varAttr → ℝ) :
    P.restrictPiVarRefined varAttr (P.extendPiVarRefined varAttr πR) = πR := by
  ext ⟨⟨j, j'⟩, hp⟩; simp [hp]

@[simp]
theorem restrictSigmaConRefined_extendSigmaConRefined {κ₂ : Type*} (conAttr : Fin m → κ₂)
    (σR : P.sigmaConSetRefined conAttr → ℝ) :
    P.restrictSigmaConRefined conAttr (P.extendSigmaConRefined conAttr σR) = σR := by
  ext ⟨⟨i, i'⟩, hp⟩; simp [hp]

theorem extendPiVarRefined_restrictPiVarRefined_permMatrix {P : MipProblem m n} {κ₁ : Type*}
    {varAttr : Fin n → κ₁} {π₀ : Equiv.Perm (Fin n)}
    (hVar : ∀ j, π₀ j ∈ P.rVarRefined varAttr j) :
    P.extendPiVarRefined varAttr (P.restrictPiVarRefined varAttr (π₀.permMatrix ℝ)) =
      π₀.permMatrix ℝ := by
  ext j j'
  rw [P.extendPiVarRefined_apply]
  split_ifs with hmem
  · rfl
  · symm
    rw [permMatrix_apply]
    refine ite_eq_right_iff.mpr fun hEq ↦ False.elim (hmem ?_)
    rw [P.mem_piVarSetRefined_iff, ← hEq]
    exact hVar j

theorem extendSigmaConRefined_restrictSigmaConRefined_permMatrix {P : MipProblem m n}
    {κ₂ : Type*} {conAttr : Fin m → κ₂} {σ₀ : Equiv.Perm (Fin m)}
    (hCon : ∀ i, σ₀ i ∈ P.rConRefined conAttr i) :
    P.extendSigmaConRefined conAttr (P.restrictSigmaConRefined conAttr (σ₀.permMatrix ℝ)) =
      σ₀.permMatrix ℝ := by
  ext i i'
  rw [P.extendSigmaConRefined_apply]
  split_ifs with hmem
  · rfl
  · symm
    rw [permMatrix_apply]
    refine ite_eq_right_iff.mpr fun hEq ↦ False.elim (hmem ?_)
    rw [P.mem_sigmaConSetRefined_iff, ← hEq]
    exact hCon i

theorem isBinaryMatrix_extendPiVarRefined_iff {κ₁ : Type*} {varAttr : Fin n → κ₁}
    {πR : P.piVarSetRefined varAttr → ℝ} :
    UnitCommitment.IsBinaryMatrix (P.extendPiVarRefined varAttr πR) ↔
      UnitCommitment.IsBinaryVec πR := by
  rw [UnitCommitment.isBinaryMatrix_iff, UnitCommitment.isBinaryVec_iff]
  refine ⟨fun h ⟨⟨j, j'⟩, hp⟩ ↦ by simpa [hp] using h j j', fun h j j' ↦ ?_⟩
  rw [P.extendPiVarRefined_apply]; split_ifs with hp
  · exact h ⟨(j, j'), hp⟩
  · exact Or.inl rfl

theorem isBinaryMatrix_extendSigmaConRefined_iff {κ₂ : Type*} {conAttr : Fin m → κ₂}
    {σR : P.sigmaConSetRefined conAttr → ℝ} :
    UnitCommitment.IsBinaryMatrix (P.extendSigmaConRefined conAttr σR) ↔
      UnitCommitment.IsBinaryVec σR := by
  rw [UnitCommitment.isBinaryMatrix_iff, UnitCommitment.isBinaryVec_iff]
  refine ⟨fun h ⟨⟨i, i'⟩, hp⟩ ↦ by simpa [hp] using h i i', fun h i i' ↦ ?_⟩
  rw [P.extendSigmaConRefined_apply]; split_ifs with hp
  · exact h ⟨(i, i'), hp⟩
  · exact Or.inl rfl

theorem isBinaryVec_restrictPiVarRefined {P : MipProblem m n} {κ₁ : Type*}
    (varAttr : Fin n → κ₁) {π : Matrix (Fin n) (Fin n) ℝ}
    (h : UnitCommitment.IsBinaryMatrix π) :
    UnitCommitment.IsBinaryVec (P.restrictPiVarRefined varAttr π) := by
  rw [UnitCommitment.isBinaryVec_iff]; rw [UnitCommitment.isBinaryMatrix_iff] at h
  exact fun p ↦ h p.1.1 p.1.2

theorem isBinaryVec_restrictSigmaConRefined {P : MipProblem m n} {κ₂ : Type*}
    (conAttr : Fin m → κ₂) {σ : Matrix (Fin m) (Fin m) ℝ}
    (h : UnitCommitment.IsBinaryMatrix σ) :
    UnitCommitment.IsBinaryVec (P.restrictSigmaConRefined conAttr σ) := by
  rw [UnitCommitment.isBinaryVec_iff]; rw [UnitCommitment.isBinaryMatrix_iff] at h
  exact fun p ↦ h p.1.1 p.1.2

/-- Zero-extended refined reduced variable matrices automatically satisfy `P.hPi = 0`. -/
@[simp]
theorem hPi_extendPiVarRefined {κ₁ : Type*} (varAttr : Fin n → κ₁)
    (πR : P.piVarSetRefined varAttr → ℝ) : P.hPi (P.extendPiVarRefined varAttr πR) = 0 := by
  rw [P.hPi_eq_zero_iff]
  intro j j' hnot
  have hnotR : (j, j') ∉ P.piVarSetRefined varAttr :=
    fun hr ↦ hnot (P.piVarSetRefined_subset_piVarSet varAttr hr)
  simp [hnotR]

/-- Zero-extended refined reduced constraint matrices automatically satisfy `P.hSigma = 0`. -/
@[simp]
theorem hSigma_extendSigmaConRefined {κ₂ : Type*} (conAttr : Fin m → κ₂)
    (σR : P.sigmaConSetRefined conAttr → ℝ) :
    P.hSigma (P.extendSigmaConRefined conAttr σR) = 0 := by
  rw [P.hSigma_eq_zero_iff]
  intro i i' hnot
  have hnotR : (i, i') ∉ P.sigmaConSetRefined conAttr :=
    fun hr ↦ hnot (P.sigmaConSetRefined_subset_sigmaConSet conAttr hr)
  simp [hnotR]

/-- Row sum of `P.extendPiVarRefined varAttr πR` reduces to `P.rVarRefined varAttr j`. -/
theorem sum_row_extendPiVarRefined {κ₁ : Type*} (varAttr : Fin n → κ₁)
    (πR : P.piVarSetRefined varAttr → ℝ) (j : Fin n) :
    ∑ j' : Fin n, P.extendPiVarRefined varAttr πR j j' =
      ∑ j' ∈ P.rVarRefined varAttr j, P.extendPiVarRefined varAttr πR j j' := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j' _ hj' ↦ ?_
  have hnot : (j, j') ∉ P.piVarSetRefined varAttr := by rwa [P.mem_piVarSetRefined_iff]
  simp [hnot]

/-- Column sum of `P.extendPiVarRefined varAttr πR` reduces to `P.rVarRefined varAttr j'`. -/
theorem sum_col_extendPiVarRefined {κ₁ : Type*} (varAttr : Fin n → κ₁)
    (πR : P.piVarSetRefined varAttr → ℝ) (j' : Fin n) :
    ∑ j : Fin n, P.extendPiVarRefined varAttr πR j j' =
      ∑ j ∈ P.rVarRefined varAttr j', P.extendPiVarRefined varAttr πR j j' := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  have hnot : (j, j') ∉ P.piVarSetRefined varAttr := by
    rwa [P.mem_piVarSetRefined_iff, P.mem_rVarRefined_comm]
  simp [hnot]

/-- Row sum of `P.extendSigmaConRefined conAttr σR` reduces to `P.rConRefined conAttr i`. -/
theorem sum_row_extendSigmaConRefined {κ₂ : Type*} (conAttr : Fin m → κ₂)
    (σR : P.sigmaConSetRefined conAttr → ℝ) (i : Fin m) :
    ∑ i' : Fin m, P.extendSigmaConRefined conAttr σR i i' =
      ∑ i' ∈ P.rConRefined conAttr i, P.extendSigmaConRefined conAttr σR i i' := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i' _ hi' ↦ ?_
  have hnot : (i, i') ∉ P.sigmaConSetRefined conAttr := by rwa [P.mem_sigmaConSetRefined_iff]
  simp [hnot]

/-- Column sum of `P.extendSigmaConRefined conAttr σR` reduces to `P.rConRefined conAttr i'`.
-/
theorem sum_col_extendSigmaConRefined {κ₂ : Type*} (conAttr : Fin m → κ₂)
    (σR : P.sigmaConSetRefined conAttr → ℝ) (i' : Fin m) :
    ∑ i : Fin m, P.extendSigmaConRefined conAttr σR i i' =
      ∑ i ∈ P.rConRefined conAttr i', P.extendSigmaConRefined conAttr σR i i' := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  have hnot : (i, i') ∉ P.sigmaConSetRefined conAttr := by
    rwa [P.mem_sigmaConSetRefined_iff, P.mem_rConRefined_comm]
  simp [hnot]

/-- Sparsity- and attribute-refined Reduced QUBO objective evaluated on refined reduced variable
and constraint vectors via zero-extension outside `P.piVarSetRefined varAttr` and
`P.sigmaConSetRefined conAttr`. -/
noncomputable def hReducedRefined {κ₁ κ₂ : Type*} (varAttr : Fin n → κ₁)
    (conAttr : Fin m → κ₂) (πR : P.piVarSetRefined varAttr → ℝ)
    (σR : P.sigmaConSetRefined conAttr → ℝ) : ℝ :=
  P.hReducedMat (P.extendPiVarRefined varAttr πR) (P.extendSigmaConRefined conAttr σR)

lemma hReducedRefined_def {κ₁ κ₂ : Type*} (varAttr : Fin n → κ₁) (conAttr : Fin m → κ₂)
    (πR : P.piVarSetRefined varAttr → ℝ) (σR : P.sigmaConSetRefined conAttr → ℝ) :
    P.hReducedRefined varAttr conAttr πR σR =
      P.hReducedMat (P.extendPiVarRefined varAttr πR)
        (P.extendSigmaConRefined conAttr σR) := by rfl

/-- `P.hReducedRefined` coincides with `P.hFull` on zero-extended matrices. -/
theorem hReducedRefined_eq_hFull_extend {κ₁ κ₂ : Type*} (varAttr : Fin n → κ₁)
    (conAttr : Fin m → κ₂) (πR : P.piVarSetRefined varAttr → ℝ)
    (σR : P.sigmaConSetRefined conAttr → ℝ) :
    P.hReducedRefined varAttr conAttr πR σR =
      P.hFull (P.extendPiVarRefined varAttr πR) (P.extendSigmaConRefined conAttr σR) := by
  rw [P.hReducedRefined_def, P.hReducedMat_def, P.hFull_def,
    P.hPi_extendPiVarRefined, P.hSigma_extendSigmaConRefined]
  ring

/-- `P.hReducedRefined` is nonnegative on all binary refined reduced vectors `πR` and `σR`. -/
theorem hReducedRefined_nonneg_of_isBinary {P : MipProblem m n} {κ₁ κ₂ : Type*}
    {varAttr : Fin n → κ₁} {conAttr : Fin m → κ₂}
    {πR : P.piVarSetRefined varAttr → ℝ} {σR : P.sigmaConSetRefined conAttr → ℝ}
    (hπ : UnitCommitment.IsBinaryVec πR) (hσ : UnitCommitment.IsBinaryVec σR) :
    0 ≤ P.hReducedRefined varAttr conAttr πR σR := by
  rw [P.hReducedRefined_eq_hFull_extend]
  exact P.hFull_nonneg_of_isBinary (P.isBinaryMatrix_extendPiVarRefined_iff.mpr hπ)
    (P.isBinaryMatrix_extendSigmaConRefined_iff.mpr hσ)

/-- Restricting the identity matrices `(1, 1)` to refined sets achieves `P.hReducedRefined = 0`.
-/
theorem hReducedRefined_restrict_one_eq_zero {κ₁ κ₂ : Type*} (varAttr : Fin n → κ₁)
    (conAttr : Fin m → κ₂) :
    P.hReducedRefined varAttr conAttr (P.restrictPiVarRefined varAttr 1)
      (P.restrictSigmaConRefined conAttr 1) = 0 := by
  have hVar1 : ∀ j, (1 : Equiv.Perm (Fin n)) j ∈ P.rVarRefined varAttr j := fun j ↦ by simp
  have hCon1 : ∀ i, (1 : Equiv.Perm (Fin m)) i ∈ P.rConRefined conAttr i := fun i ↦ by simp
  have hExtPi : P.extendPiVarRefined varAttr (P.restrictPiVarRefined varAttr 1) = 1 := by
    rw [← Matrix.permMatrix_one (R := ℝ)]
    exact P.extendPiVarRefined_restrictPiVarRefined_permMatrix hVar1
  have hExtSig : P.extendSigmaConRefined conAttr (P.restrictSigmaConRefined conAttr 1) = 1 := by
    rw [← Matrix.permMatrix_one (R := ℝ)]
    exact P.extendSigmaConRefined_restrictSigmaConRefined_permMatrix hCon1
  rw [P.hReducedRefined_eq_hFull_extend, hExtPi, hExtSig, P.hFull_one_eq_zero]

/-- Every zero-energy binary solution `(πR, σR)` of the sparsity- and attribute-refined Reduced
QUBO zero-extends to permutation matrices `(π₀.permMatrix ℝ, σ₀.permMatrix ℝ)` for a formulation
symmetry pair `(π₀, σ₀)`. -/
theorem cor_reducedRefined_symmetry_of_eq_zero {P : MipProblem m n} {κ₁ κ₂ : Type*}
    {varAttr : Fin n → κ₁} {conAttr : Fin m → κ₂}
    {πR : P.piVarSetRefined varAttr → ℝ} {σR : P.sigmaConSetRefined conAttr → ℝ}
    (hπ : UnitCommitment.IsBinaryVec πR) (hσ : UnitCommitment.IsBinaryVec σR)
    (hZero : P.hReducedRefined varAttr conAttr πR σR = 0) :
    ∃ (π₀ : Equiv.Perm (Fin n)) (σ₀ : Equiv.Perm (Fin m)),
      P.extendPiVarRefined varAttr πR = π₀.permMatrix ℝ ∧
      P.extendSigmaConRefined conAttr σR = σ₀.permMatrix ℝ ∧
      P.IsFormulationSymmetryPair π₀ σ₀ := by
  rw [P.hReducedRefined_eq_hFull_extend] at hZero
  exact P.prop_full_symmetry_of_hFull_eq_zero
    (P.isBinaryMatrix_extendPiVarRefined_iff.mpr hπ)
    (P.isBinaryMatrix_extendSigmaConRefined_iff.mpr hσ) hZero

/-- Every zero-energy binary solution `(πR, σR)` of `P.hReducedRefined varAttr conAttr`
zero-extends to a formulation symmetry pair `(π₀, σ₀)` such that `π₀` is both a formulation
symmetry and a MIP symmetry of `P` and `(π₀, σ₀)` preserves `varAttr` and `conAttr`. -/
theorem isFormulationSymmetry_of_refined {P : MipProblem m n} {κ₁ κ₂ : Type*}
    {varAttr : Fin n → κ₁} {conAttr : Fin m → κ₂}
    {πR : P.piVarSetRefined varAttr → ℝ} {σR : P.sigmaConSetRefined conAttr → ℝ}
    (hπ : UnitCommitment.IsBinaryVec πR) (hσ : UnitCommitment.IsBinaryVec σR)
    (hZero : P.hReducedRefined varAttr conAttr πR σR = 0) :
    ∃ (π₀ : Equiv.Perm (Fin n)) (σ₀ : Equiv.Perm (Fin m)),
      P.extendPiVarRefined varAttr πR = π₀.permMatrix ℝ ∧
      P.extendSigmaConRefined conAttr σR = σ₀.permMatrix ℝ ∧
      P.IsFormulationSymmetryPair π₀ σ₀ ∧
      P.IsFormulationSymmetry π₀ ∧
      P.IsMipSymmetry π₀ ∧
      (∀ j, varAttr (π₀ j) = varAttr j) ∧
      (∀ i, conAttr (σ₀ i) = conAttr i) := by
  obtain ⟨π₀, σ₀, hExtPi, hExtSig, hPair⟩ :=
    P.cor_reducedRefined_symmetry_of_eq_zero hπ hσ hZero
  have hSym : P.IsFormulationSymmetry π₀ := P.isFormulationSymmetry_iff.mpr ⟨σ₀, hPair⟩
  refine ⟨π₀, σ₀, hExtPi, hExtSig, hPair, hSym, hSym.isMipSymmetry, fun j ↦ ?_, fun i ↦ ?_⟩
  · by_contra hNe
    have hNotMem : (j, π₀ j) ∉ P.piVarSetRefined varAttr := by
      rw [P.mem_piVarSetRefined_iff, P.mem_rVarRefined_iff]
      exact fun ⟨_, _, hEq⟩ ↦ hNe hEq
    have hEntry : P.extendPiVarRefined varAttr πR j (π₀ j) = 0 := by
      simp [hNotMem]
    have hPerm : (π₀.permMatrix ℝ) j (π₀ j) = 1 := by
      simp
    have hEq : P.extendPiVarRefined varAttr πR j (π₀ j) = (π₀.permMatrix ℝ) j (π₀ j) :=
      congr_fun (congr_fun hExtPi j) (π₀ j)
    linarith
  · by_contra hNe
    have hNotMem : (i, σ₀ i) ∉ P.sigmaConSetRefined conAttr := by
      rw [P.mem_sigmaConSetRefined_iff, P.mem_rConRefined_iff]
      exact fun ⟨_, _, hEq⟩ ↦ hNe hEq
    have hEntry : P.extendSigmaConRefined conAttr σR i (σ₀ i) = 0 := by
      simp [hNotMem]
    have hPerm : (σ₀.permMatrix ℝ) i (σ₀ i) = 1 := by
      simp
    have hEq :
        P.extendSigmaConRefined conAttr σR i (σ₀ i) = (σ₀.permMatrix ℝ) i (σ₀ i) :=
      congr_fun (congr_fun hExtSig i) (σ₀ i)
    linarith

/-- Whenever variable attributes `varAttr` and constraint attributes `conAttr` are preserved by
formulation symmetry pairs of `P` (including pure sparsity refinement `varAttr = fun _ ↦ ()`,
`conAttr = fun _ ↦ ()`), every variable formulation symmetry `π₀` admits a constraint permutation
`σ₀` whose restrictions to `P.piVarSetRefined varAttr` and `P.sigmaConSetRefined conAttr`
recover `(π₀.permMatrix ℝ, σ₀.permMatrix ℝ)` under zero-extension and achieve
`P.hReducedRefined = 0`. -/
theorem cor_reducedRefined_exists_eq_zero_of_isFormulationSymmetry {P : MipProblem m n}
    {κ₁ κ₂ : Type*} {varAttr : Fin n → κ₁} {conAttr : Fin m → κ₂}
    (hVarAttr : ∀ (π₀ : Equiv.Perm (Fin n)) (σ₀ : Equiv.Perm (Fin m)),
      P.IsFormulationSymmetryPair π₀ σ₀ → ∀ j, varAttr (π₀ j) = varAttr j)
    (hConAttr : ∀ (π₀ : Equiv.Perm (Fin n)) (σ₀ : Equiv.Perm (Fin m)),
      P.IsFormulationSymmetryPair π₀ σ₀ → ∀ i, conAttr (σ₀ i) = conAttr i)
    {π₀ : Equiv.Perm (Fin n)} (hSym : P.IsFormulationSymmetry π₀) :
    ∃ σ₀ : Equiv.Perm (Fin m),
      P.IsFormulationSymmetryPair π₀ σ₀ ∧
      P.extendPiVarRefined varAttr
        (P.restrictPiVarRefined varAttr (π₀.permMatrix ℝ)) = π₀.permMatrix ℝ ∧
      P.extendSigmaConRefined conAttr
        (P.restrictSigmaConRefined conAttr (σ₀.permMatrix ℝ)) = σ₀.permMatrix ℝ ∧
      P.hReducedRefined varAttr conAttr
        (P.restrictPiVarRefined varAttr (π₀.permMatrix ℝ))
        (P.restrictSigmaConRefined conAttr (σ₀.permMatrix ℝ)) = 0 := by
  obtain ⟨σ₀, hPair, hFullZero⟩ := P.prop_full_exists_hFull_eq_zero_of_isFormulationSymmetry hSym
  have hExtPi := P.extendPiVarRefined_restrictPiVarRefined_permMatrix
    (hPair.mem_rVarRefined (hVarAttr π₀ σ₀ hPair))
  have hExtSig := P.extendSigmaConRefined_restrictSigmaConRefined_permMatrix
    (hPair.mem_rConRefined (hConAttr π₀ σ₀ hPair))
  refine ⟨σ₀, hPair, hExtPi, hExtSig, ?_⟩
  rw [P.hReducedRefined_eq_hFull_extend, hExtPi, hExtSig, hFullZero]

/-- Pure sparsity refinement (`varAttr = fun _ ↦ ()`, `conAttr = fun _ ↦ ()`) preserves every
variable formulation symmetry `π₀` of `P`. -/
theorem cor_reducedRefined_sparsity_exists_eq_zero_of_isFormulationSymmetry
    {P : MipProblem m n} {π₀ : Equiv.Perm (Fin n)} (hSym : P.IsFormulationSymmetry π₀) :
    ∃ σ₀ : Equiv.Perm (Fin m),
      P.IsFormulationSymmetryPair π₀ σ₀ ∧
      P.extendPiVarRefined (fun _ : Fin n ↦ ())
        (P.restrictPiVarRefined (fun _ : Fin n ↦ ()) (π₀.permMatrix ℝ)) = π₀.permMatrix ℝ ∧
      P.extendSigmaConRefined (fun _ : Fin m ↦ ())
        (P.restrictSigmaConRefined (fun _ : Fin m ↦ ()) (σ₀.permMatrix ℝ)) = σ₀.permMatrix ℝ ∧
      P.hReducedRefined (fun _ : Fin n ↦ ()) (fun _ : Fin m ↦ ())
        (P.restrictPiVarRefined (fun _ : Fin n ↦ ()) (π₀.permMatrix ℝ))
        (P.restrictSigmaConRefined (fun _ : Fin m ↦ ()) (σ₀.permMatrix ℝ)) = 0 :=
  P.cor_reducedRefined_exists_eq_zero_of_isFormulationSymmetry
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) hSym

/-- The minimum binary objective value of `P.hReducedRefined varAttr conAttr` is `0`, attained by
restricting `(1, 1)`. -/
theorem isLeast_hReducedRefined {κ₁ κ₂ : Type*} (varAttr : Fin n → κ₁) (conAttr : Fin m → κ₂) :
    IsLeast
      {v : ℝ | ∃ (πR : P.piVarSetRefined varAttr → ℝ)
        (σR : P.sigmaConSetRefined conAttr → ℝ),
        UnitCommitment.IsBinaryVec πR ∧ UnitCommitment.IsBinaryVec σR ∧
        P.hReducedRefined varAttr conAttr πR σR = v}
      0 :=
  ⟨⟨P.restrictPiVarRefined varAttr 1, P.restrictSigmaConRefined conAttr 1,
      P.isBinaryVec_restrictPiVarRefined varAttr isBinaryMatrix_one,
      P.isBinaryVec_restrictSigmaConRefined conAttr isBinaryMatrix_one,
      P.hReducedRefined_restrict_one_eq_zero varAttr conAttr⟩,
    by rintro v ⟨πR, σR, hπ, hσ, rfl⟩; exact P.hReducedRefined_nonneg_of_isBinary hπ hσ⟩

/-- Feasibility predicate for the sparsity- and attribute-refined Reduced QUBO-Plus formulation:
binary refined vectors `(πR, σR)` satisfying the column-sum and row-sum linear constraints over
`P.rVarRefined varAttr` and `P.rConRefined conAttr`. -/
def IsReducedQuboPlusRefinedFeasible {κ₁ κ₂ : Type*} (varAttr : Fin n → κ₁)
    (conAttr : Fin m → κ₂) (πR : P.piVarSetRefined varAttr → ℝ)
    (σR : P.sigmaConSetRefined conAttr → ℝ) : Prop :=
  UnitCommitment.IsBinaryVec πR ∧ UnitCommitment.IsBinaryVec σR ∧
    (∀ j' : Fin n, ∑ j ∈ P.rVarRefined varAttr j', P.extendPiVarRefined varAttr πR j j' = 1) ∧
    (∀ j : Fin n, ∑ j' ∈ P.rVarRefined varAttr j, P.extendPiVarRefined varAttr πR j j' = 1) ∧
    (∀ i' : Fin m, ∑ i ∈ P.rConRefined conAttr i', P.extendSigmaConRefined conAttr σR i i' = 1) ∧
    ∀ i : Fin m, ∑ i' ∈ P.rConRefined conAttr i, P.extendSigmaConRefined conAttr σR i i' = 1

lemma isReducedQuboPlusRefinedFeasible_def {κ₁ κ₂ : Type*} (varAttr : Fin n → κ₁)
    (conAttr : Fin m → κ₂) (πR : P.piVarSetRefined varAttr → ℝ)
    (σR : P.sigmaConSetRefined conAttr → ℝ) :
    P.IsReducedQuboPlusRefinedFeasible varAttr conAttr πR σR =
      (UnitCommitment.IsBinaryVec πR ∧ UnitCommitment.IsBinaryVec σR ∧
        (∀ j' : Fin n,
          ∑ j ∈ P.rVarRefined varAttr j', P.extendPiVarRefined varAttr πR j j' = 1) ∧
        (∀ j : Fin n,
          ∑ j' ∈ P.rVarRefined varAttr j, P.extendPiVarRefined varAttr πR j j' = 1) ∧
        (∀ i' : Fin m,
          ∑ i ∈ P.rConRefined conAttr i', P.extendSigmaConRefined conAttr σR i i' = 1) ∧
        ∀ i : Fin m,
          ∑ i' ∈ P.rConRefined conAttr i, P.extendSigmaConRefined conAttr σR i i' = 1) := by rfl

@[simp, grind =]
lemma isReducedQuboPlusRefinedFeasible_iff {κ₁ κ₂ : Type*} {varAttr : Fin n → κ₁}
    {conAttr : Fin m → κ₂} {πR : P.piVarSetRefined varAttr → ℝ}
    {σR : P.sigmaConSetRefined conAttr → ℝ} :
    P.IsReducedQuboPlusRefinedFeasible varAttr conAttr πR σR ↔
      UnitCommitment.IsBinaryVec πR ∧ UnitCommitment.IsBinaryVec σR ∧
        (∀ j' : Fin n,
          ∑ j ∈ P.rVarRefined varAttr j', P.extendPiVarRefined varAttr πR j j' = 1) ∧
        (∀ j : Fin n,
          ∑ j' ∈ P.rVarRefined varAttr j, P.extendPiVarRefined varAttr πR j j' = 1) ∧
        (∀ i' : Fin m,
          ∑ i ∈ P.rConRefined conAttr i', P.extendSigmaConRefined conAttr σR i i' = 1) ∧
        ∀ i : Fin m,
          ∑ i' ∈ P.rConRefined conAttr i, P.extendSigmaConRefined conAttr σR i i' = 1 := by rfl

/-- Refined reduced vectors `(πR, σR)` are Refined Reduced QUBO-Plus feasible if and only if
their zero-extensions are Full QUBO-Plus feasible. -/
theorem isReducedQuboPlusRefinedFeasible_iff_full {κ₁ κ₂ : Type*} {varAttr : Fin n → κ₁}
    {conAttr : Fin m → κ₂} {πR : P.piVarSetRefined varAttr → ℝ}
    {σR : P.sigmaConSetRefined conAttr → ℝ} :
    P.IsReducedQuboPlusRefinedFeasible varAttr conAttr πR σR ↔
      IsFullQuboPlusFeasible (P.extendPiVarRefined varAttr πR)
        (P.extendSigmaConRefined conAttr σR) := by
  rw [P.isReducedQuboPlusRefinedFeasible_iff, isFullQuboPlusFeasible_iff]
  refine and_congr P.isBinaryMatrix_extendPiVarRefined_iff.symm
    (and_congr P.isBinaryMatrix_extendSigmaConRefined_iff.symm ?_)
  simp_rw [P.sum_col_extendPiVarRefined, P.sum_row_extendPiVarRefined,
    P.sum_col_extendSigmaConRefined, P.sum_row_extendSigmaConRefined]

/-- Objective of the sparsity- and attribute-refined Reduced QUBO-Plus formulation. -/
noncomputable def hReducedQuboPlusRefinedObj {κ₁ κ₂ : Type*} (varAttr : Fin n → κ₁)
    (conAttr : Fin m → κ₂) (πR : P.piVarSetRefined varAttr → ℝ)
    (σR : P.sigmaConSetRefined conAttr → ℝ) : ℝ :=
  P.hCoeff (P.extendPiVarRefined varAttr πR) (P.extendSigmaConRefined conAttr σR)

lemma hReducedQuboPlusRefinedObj_def {κ₁ κ₂ : Type*} (varAttr : Fin n → κ₁)
    (conAttr : Fin m → κ₂) (πR : P.piVarSetRefined varAttr → ℝ)
    (σR : P.sigmaConSetRefined conAttr → ℝ) :
    P.hReducedQuboPlusRefinedObj varAttr conAttr πR σR =
      P.hCoeff (P.extendPiVarRefined varAttr πR) (P.extendSigmaConRefined conAttr σR) := by rfl

/-- `P.hReducedQuboPlusRefinedObj` coincides with `P.hFullQuboPlusObj` on zero-extended matrices.
-/
theorem hReducedQuboPlusRefinedObj_eq_hFullQuboPlusObj_extend {κ₁ κ₂ : Type*}
    (varAttr : Fin n → κ₁) (conAttr : Fin m → κ₂) (πR : P.piVarSetRefined varAttr → ℝ)
    (σR : P.sigmaConSetRefined conAttr → ℝ) :
    P.hReducedQuboPlusRefinedObj varAttr conAttr πR σR =
      P.hFullQuboPlusObj (P.extendPiVarRefined varAttr πR)
        (P.extendSigmaConRefined conAttr σR) := by
  rw [P.hReducedQuboPlusRefinedObj_def, P.hFullQuboPlusObj_def,
    P.hPi_extendPiVarRefined, P.hSigma_extendSigmaConRefined]
  ring

/-- `P.hReducedQuboPlusRefinedObj` is nonnegative on every Refined Reduced QUBO-Plus feasible
pair `(πR, σR)`. -/
theorem hReducedQuboPlusRefinedObj_nonneg_of_feasible {P : MipProblem m n} {κ₁ κ₂ : Type*}
    {varAttr : Fin n → κ₁} {conAttr : Fin m → κ₂} {πR : P.piVarSetRefined varAttr → ℝ}
    {σR : P.sigmaConSetRefined conAttr → ℝ}
    (hFeas : P.IsReducedQuboPlusRefinedFeasible varAttr conAttr πR σR) :
    0 ≤ P.hReducedQuboPlusRefinedObj varAttr conAttr πR σR := by
  rw [P.hReducedQuboPlusRefinedObj_eq_hFullQuboPlusObj_extend]
  exact P.hFullQuboPlusObj_nonneg_of_feasible
    (P.isReducedQuboPlusRefinedFeasible_iff_full.mp hFeas)

/-- Zero-extension characterization of optimal solutions to the sparsity- and attribute-refined
Reduced QUBO-Plus formulation. -/
theorem isReducedQuboPlusRefined_opt_iff_extend {κ₁ κ₂ : Type*} {varAttr : Fin n → κ₁}
    {conAttr : Fin m → κ₂} {πR : P.piVarSetRefined varAttr → ℝ}
    {σR : P.sigmaConSetRefined conAttr → ℝ} :
    P.IsReducedQuboPlusRefinedFeasible varAttr conAttr πR σR ∧
        P.hReducedQuboPlusRefinedObj varAttr conAttr πR σR = 0 ↔
      ∃ (π₀ : Equiv.Perm (Fin n)) (σ₀ : Equiv.Perm (Fin m)),
        P.extendPiVarRefined varAttr πR = π₀.permMatrix ℝ ∧
        P.extendSigmaConRefined conAttr σR = σ₀.permMatrix ℝ ∧
        P.IsFormulationSymmetryPair π₀ σ₀ := by
  rw [P.isReducedQuboPlusRefinedFeasible_iff_full,
    P.hReducedQuboPlusRefinedObj_eq_hFullQuboPlusObj_extend, P.isFullQuboPlus_opt_iff]

/-- Any formulation symmetry pair `(π₀, σ₀)` of `P` that preserves `varAttr` and `conAttr`
restricts to a zero-energy solution of `P.hReducedRefined varAttr conAttr` and an optimal
feasible solution of `P.IsReducedQuboPlusRefinedFeasible varAttr conAttr`. -/
theorem isFormulationSymmetryPair_refined_eq_zero {P : MipProblem m n}
    {κ₁ κ₂ : Type*} {varAttr : Fin n → κ₁} {conAttr : Fin m → κ₂}
    {π₀ : Equiv.Perm (Fin n)} {σ₀ : Equiv.Perm (Fin m)}
    (hPair : P.IsFormulationSymmetryPair π₀ σ₀)
    (hVar : ∀ j, varAttr (π₀ j) = varAttr j)
    (hCon : ∀ i, conAttr (σ₀ i) = conAttr i) :
    P.extendPiVarRefined varAttr
        (P.restrictPiVarRefined varAttr (π₀.permMatrix ℝ)) = π₀.permMatrix ℝ ∧
      P.extendSigmaConRefined conAttr
        (P.restrictSigmaConRefined conAttr (σ₀.permMatrix ℝ)) = σ₀.permMatrix ℝ ∧
      P.hReducedRefined varAttr conAttr
        (P.restrictPiVarRefined varAttr (π₀.permMatrix ℝ))
        (P.restrictSigmaConRefined conAttr (σ₀.permMatrix ℝ)) = 0 ∧
      P.IsReducedQuboPlusRefinedFeasible varAttr conAttr
        (P.restrictPiVarRefined varAttr (π₀.permMatrix ℝ))
        (P.restrictSigmaConRefined conAttr (σ₀.permMatrix ℝ)) ∧
      P.hReducedQuboPlusRefinedObj varAttr conAttr
        (P.restrictPiVarRefined varAttr (π₀.permMatrix ℝ))
        (P.restrictSigmaConRefined conAttr (σ₀.permMatrix ℝ)) = 0 := by
  have hExtPi :=
    P.extendPiVarRefined_restrictPiVarRefined_permMatrix (hPair.mem_rVarRefined hVar)
  have hExtSig :=
    P.extendSigmaConRefined_restrictSigmaConRefined_permMatrix (hPair.mem_rConRefined hCon)
  have hFull0 : P.hFull (π₀.permMatrix ℝ) (σ₀.permMatrix ℝ) = 0 :=
    (P.hFull_permMatrix_eq_zero_iff π₀ σ₀).mpr hPair
  have hRed0 :
      P.hReducedRefined varAttr conAttr
        (P.restrictPiVarRefined varAttr (π₀.permMatrix ℝ))
        (P.restrictSigmaConRefined conAttr (σ₀.permMatrix ℝ)) = 0 := by
    rw [P.hReducedRefined_eq_hFull_extend, hExtPi, hExtSig, hFull0]
  have hOpt :=
    (P.isReducedQuboPlusRefined_opt_iff_extend (varAttr := varAttr) (conAttr := conAttr)).mpr
      ⟨π₀, σ₀, hExtPi, hExtSig, hPair⟩
  exact ⟨hExtPi, hExtSig, hRed0, hOpt.1, hOpt.2⟩

/-- Whenever variable attributes `varAttr` and constraint attributes `conAttr` are preserved by
formulation symmetry pairs of `P`, a refined reduced pair `(πR, σR)` is Refined Reduced
QUBO-Plus feasible with objective `0` if and only if `(πR, σR)` is the restriction of
`(π₀.permMatrix ℝ, σ₀.permMatrix ℝ)` for some formulation symmetry pair `(π₀, σ₀)` of `P`. -/
theorem isReducedQuboPlusRefined_opt_iff {κ₁ κ₂ : Type*} {varAttr : Fin n → κ₁}
    {conAttr : Fin m → κ₂}
    (hVarAttr : ∀ (π₀ : Equiv.Perm (Fin n)) (σ₀ : Equiv.Perm (Fin m)),
      P.IsFormulationSymmetryPair π₀ σ₀ → ∀ j, varAttr (π₀ j) = varAttr j)
    (hConAttr : ∀ (π₀ : Equiv.Perm (Fin n)) (σ₀ : Equiv.Perm (Fin m)),
      P.IsFormulationSymmetryPair π₀ σ₀ → ∀ i, conAttr (σ₀ i) = conAttr i)
    {πR : P.piVarSetRefined varAttr → ℝ} {σR : P.sigmaConSetRefined conAttr → ℝ} :
    P.IsReducedQuboPlusRefinedFeasible varAttr conAttr πR σR ∧
        P.hReducedQuboPlusRefinedObj varAttr conAttr πR σR = 0 ↔
      ∃ (π₀ : Equiv.Perm (Fin n)) (σ₀ : Equiv.Perm (Fin m)),
        πR = P.restrictPiVarRefined varAttr (π₀.permMatrix ℝ) ∧
        σR = P.restrictSigmaConRefined conAttr (σ₀.permMatrix ℝ) ∧
        P.IsFormulationSymmetryPair π₀ σ₀ := by
  rw [P.isReducedQuboPlusRefined_opt_iff_extend]
  refine ⟨?_, ?_⟩
  · rintro ⟨π₀, σ₀, hExtPi, hExtSig, hPair⟩
    refine ⟨π₀, σ₀, ?_, ?_, hPair⟩
    · rw [← hExtPi, P.restrictPiVarRefined_extendPiVarRefined]
    · rw [← hExtSig, P.restrictSigmaConRefined_extendSigmaConRefined]
  · rintro ⟨π₀, σ₀, rfl, rfl, hPair⟩
    exact ⟨π₀, σ₀,
      P.extendPiVarRefined_restrictPiVarRefined_permMatrix
        (hPair.mem_rVarRefined (hVarAttr π₀ σ₀ hPair)),
      P.extendSigmaConRefined_restrictSigmaConRefined_permMatrix
        (hPair.mem_rConRefined (hConAttr π₀ σ₀ hPair)),
      hPair⟩

/-- The minimum Refined Reduced QUBO-Plus objective value over feasible pairs is `0`, attained by
restricting `(1, 1)`. -/
theorem isLeast_hReducedQuboPlusRefinedObj {κ₁ κ₂ : Type*} (varAttr : Fin n → κ₁)
    (conAttr : Fin m → κ₂) :
    IsLeast
      {v : ℝ | ∃ (πR : P.piVarSetRefined varAttr → ℝ)
        (σR : P.sigmaConSetRefined conAttr → ℝ),
        P.IsReducedQuboPlusRefinedFeasible varAttr conAttr πR σR ∧
        P.hReducedQuboPlusRefinedObj varAttr conAttr πR σR = v}
      0 := by
  have hOpt1 :
      P.IsReducedQuboPlusRefinedFeasible varAttr conAttr
        (P.restrictPiVarRefined varAttr 1) (P.restrictSigmaConRefined conAttr 1) ∧
        P.hReducedQuboPlusRefinedObj varAttr conAttr
          (P.restrictPiVarRefined varAttr 1) (P.restrictSigmaConRefined conAttr 1) = 0 := by
    rw [P.isReducedQuboPlusRefined_opt_iff_extend]
    refine ⟨1, 1, ?_, ?_,
      P.isFormulationSymmetryPair_iff.mpr ⟨fun _ ↦ Iff.rfl, rfl, rfl, fun _ _ ↦ rfl⟩⟩
    · simpa [Matrix.permMatrix_one] using
        P.extendPiVarRefined_restrictPiVarRefined_permMatrix (varAttr := varAttr) (π₀ := 1)
          fun j ↦ by simp
    · simpa [Matrix.permMatrix_one] using
        P.extendSigmaConRefined_restrictSigmaConRefined_permMatrix (conAttr := conAttr) (σ₀ := 1)
          fun i ↦ by simp
  exact ⟨⟨P.restrictPiVarRefined varAttr 1, P.restrictSigmaConRefined conAttr 1, hOpt1⟩,
    by
      rintro v ⟨πR, σR, hFeas, rfl⟩
      exact P.hReducedQuboPlusRefinedObj_nonneg_of_feasible hFeas⟩

end MipProblem

/-- Non-vacuity witness for sparsity- and attribute-refined Reduced QUBO and Reduced QUBO-Plus:
there exists a mixed-integer `MipProblem 2 4` (`0 < P.numInt < 4`, nonempty feasible set),
nontrivial variable lower/upper bounds `varAttr : Fin 4 → ℝ × ℝ`, nontrivial constraint sense
`conAttr : Fin 2 → Bool`, and a nontrivial formulation symmetry `(π₀, σ₀)` (`π₀ ≠ 1`) preserving
`varAttr` and `conAttr` such that `P.qReducedRefined varAttr conAttr < P.qReduced`,
`P.hReducedRefined` vanishes, and `P.IsReducedQuboPlusRefinedFeasible` with zero objective holds. -/
theorem exists_refinedReducedQubo_nontrivial_symmetry :
    ∃ (P : MipProblem 2 4) (varAttr : Fin 4 → ℝ × ℝ) (conAttr : Fin 2 → Bool)
      (π₀ : Equiv.Perm (Fin 4)) (σ₀ : Equiv.Perm (Fin 2)),
      0 < P.numInt ∧ P.numInt < 4 ∧
      P.feasibleSet.Nonempty ∧
      (varAttr 0 ≠ varAttr 2 ∧ varAttr 2 ≠ varAttr 3) ∧
      (conAttr 0 ≠ conAttr 1) ∧
      π₀ ≠ 1 ∧
      P.IsFormulationSymmetryPair π₀ σ₀ ∧
      P.IsFormulationSymmetry π₀ ∧
      P.IsMipSymmetry π₀ ∧
      (∀ j, varAttr (π₀ j) = varAttr j) ∧
      (∀ i, conAttr (σ₀ i) = conAttr i) ∧
      P.qReducedRefined varAttr conAttr < P.qReduced ∧
      P.hReducedRefined varAttr conAttr
        (P.restrictPiVarRefined varAttr (π₀.permMatrix ℝ))
        (P.restrictSigmaConRefined conAttr (σ₀.permMatrix ℝ)) = 0 ∧
      P.IsReducedQuboPlusRefinedFeasible varAttr conAttr
        (P.restrictPiVarRefined varAttr (π₀.permMatrix ℝ))
        (P.restrictSigmaConRefined conAttr (σ₀.permMatrix ℝ)) ∧
      P.hReducedQuboPlusRefinedObj varAttr conAttr
        (P.restrictPiVarRefined varAttr (π₀.permMatrix ℝ))
        (P.restrictSigmaConRefined conAttr (σ₀.permMatrix ℝ)) = 0 := by
  let P : MipProblem 2 4 :=
    { numInt := 3
      numInt_le := by decide
      obj := ![1, 1, 1, 1]
      coeff := Matrix.of ![![1, 1, 1, 0], ![1, 1, 1, 0]]
      rhs := ![4, 4] }
  let varAttr : Fin 4 → ℝ × ℝ := ![(0, 10), (0, 10), (0, 5), (0, 8)]
  let conAttr : Fin 2 → Bool := ![true, false]
  let π₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let σ₀ : Equiv.Perm (Fin 2) := 1
  have hFeas : P.feasibleSet.Nonempty := by
    refine ⟨0, P.mem_feasibleSet_iff.mpr ⟨?_, fun j _ ↦ ⟨0, Int.cast_zero⟩⟩⟩
    rw [Matrix.mulVec_zero]
    intro i
    fin_cases i <;> norm_num [P]
  have hPair : P.IsFormulationSymmetryPair π₀ σ₀ := by
    refine P.isFormulationSymmetryPair_iff.mpr ⟨?_, ?_, rfl, ?_⟩
    · intro j; fin_cases j <;> decide
    · ext j; fin_cases j <;> rfl
    · intro i j; fin_cases i <;> fin_cases j <;> rfl
  have hVarAttr : ∀ j, varAttr (π₀ j) = varAttr j := fun j ↦ by
    fin_cases j <;> rfl
  have hConAttr : ∀ i, conAttr (σ₀ i) = conAttr i := fun _ ↦ rfl
  have hPiLt : (P.piVarSetRefined varAttr).card < P.piVarSet.card := by
    refine Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset (P.piVarSetRefined_subset_piVarSet varAttr)).mpr
        ⟨(0, 2), ?_, ?_⟩)
    · rw [P.mem_piVarSet_iff, P.mem_rVar_iff]; simp [P]
    · rw [P.mem_piVarSetRefined_iff, P.mem_rVarRefined_iff]
      rintro ⟨_, _, hAttr⟩
      simp [varAttr] at hAttr
  have hSigLt : (P.sigmaConSetRefined conAttr).card < P.sigmaConSet.card := by
    refine Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset (P.sigmaConSetRefined_subset_sigmaConSet conAttr)).mpr
        ⟨(0, 1), ?_, ?_⟩)
    · rw [P.mem_sigmaConSet_iff, P.mem_rCon_iff]; simp [P]
    · rw [P.mem_sigmaConSetRefined_iff, P.mem_rConRefined_iff]
      rintro ⟨_, _, hAttr⟩
      simp [conAttr] at hAttr
  have hqLt : P.qReducedRefined varAttr conAttr < P.qReduced := by
    rw [P.qReducedRefined_def, P.qReduced_eq_card]
    exact Nat.add_lt_add hPiLt hSigLt
  have hSym : P.IsFormulationSymmetry π₀ := P.isFormulationSymmetry_iff.mpr ⟨σ₀, hPair⟩
  obtain ⟨_, _, hRed0, hFeasQ, hObj0⟩ :=
    P.isFormulationSymmetryPair_refined_eq_zero hPair hVarAttr hConAttr
  exact ⟨P, varAttr, conAttr, π₀, σ₀, by decide, by decide, hFeas,
    ⟨fun h ↦ by simp [varAttr] at h, fun h ↦ by simp [varAttr] at h⟩,
    fun h ↦ by simp [conAttr] at h,
    fun h ↦ absurd (DFunLike.congr_fun h 0) (by decide),
    hPair, hSym, hSym.isMipSymmetry, hVarAttr, hConAttr, hqLt, hRed0, hFeasQ, hObj0⟩

end Papers.arxiv_2512_15070
end
