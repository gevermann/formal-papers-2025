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
# Variable-Class Decomposed Symmetry-Detecting QUBOs and QUBO-Plus Formulations

Decomposition of symmetry-detecting QUBO and QUBO-Plus formulations over a single reasonable
variable equivalence class `r(j)`, fixing variables outside `r(j)` to the identity while
detecting all formulation symmetries supported on `r(j)`.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2512_15070`:

- **Decomposed variable index set and exact variable count**:
  `MipProblem.piDecompSet`, `MipProblem.piDecompSet_subset_piVarSet`,
  `MipProblem.card_piDecompSet`, `MipProblem.qDecomp`, `MipProblem.qDecomp_eq_card`,
  `MipProblem.le_qDecomp`, `MipProblem.qDecomp_le_qReduced`.
- **Variable-fixing penalty, zero-extension, and decomposed QUBO Hamiltonian**:
  `MipProblem.hFixPenalty`, `MipProblem.hFixPenalty_eq_zero_iff`,
  `MipProblem.extendPiDecomp`, `MipProblem.restrictPiDecomp`, `MipProblem.hDecompMat`,
  `MipProblem.hDecomp`, `MipProblem.hDecomp_eq_hFull_add_hFixPenalty`,
  `MipProblem.hDecomp_nonneg_of_isBinary`, `MipProblem.hDecomp_identity_eq_zero`.
- **Decomposed QUBO symmetry equivalence**:
  `MipProblem.prop_decomp_symmetry_of_hDecomp_eq_zero`,
  `MipProblem.prop_decomp_exists_hDecomp_eq_zero_of_isFormulationSymmetry`,
  `MipProblem.hDecompMat_permMatrix_eq_zero_iff`.
- **QUBO-Plus Decomposition**:
  `MipProblem.decompQuboPlusConstraintCount`, `MipProblem.IsDecompQuboPlusFeasible`,
  `MipProblem.hDecompQuboPlusObj`, `MipProblem.isDecompQuboPlus_opt_iff`,
  `MipProblem.decompColSumSelfFilter`, `MipProblem.decompColSumSelfFilter_eq_univ_sum`,
  `exists_decompQubo_nontrivial_symmetry`.

## Source correspondence

Formalizes Section 2.3 (lines 296–328, QUBO Decomposition over $\Pi_j$, Proposition 3, and
QUBO-Plus Decomposition) of `00ipco.tex` (`arXiv:2512.15070v1`). All results are proved under
standard Lean axioms.

## Formalization notes

- Section 2.3 (`00ipco.tex`, line 323) writes the third linear constraint of QUBO-Plus
  Decomposition as $\sum_{i \in r(i)} \sigma_{i i'} = 1$ instead of
  $\sum_{i \in r(i')} \sigma_{i i'} = 1$; since $i \in r(i)$ holds for every $i$, the literal
  filter sums over all $i$ (`decompColSumSelfFilter_eq_univ_sum`), whereas
  `IsDecompQuboPlusFeasible` uses the restricted sum $\sum_{i \in r(i')} \sigma_{i i'} = 1$.
-/

public section

namespace Papers.arxiv_2512_15070

open scoped Matrix
open PaperLib

namespace MipProblem

variable {m n : ℕ} (P : MipProblem m n)

private lemma permMatrix_apply' {k : ℕ} (π : Equiv.Perm (Fin k)) (a b : Fin k) :
    π.permMatrix ℝ a b = if π a = b then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-! ### 1. Decomposed variable index set and exact variable count -/

/-- Upper bound `|r(j)| ≤ n` on the cardinality of each reasonable variable equivalence class. -/
theorem card_rVar_le (j : Fin n) : (P.rVar j).card ≤ n := by
  simpa using (P.rVar j).card_le_univ

/-- Decomposed variable index set $\Pi_j = \{(j', j'') : j', j'' \in r(j)\} \cup
\{(j', j') : j' \notin r(j)\}$ retaining the `r(j) × r(j)` block together with off-block diagonal
entries. -/
noncomputable def piDecompSet (j : Fin n) : Finset (Fin n × Fin n) :=
  @Finset.filter (Fin n × Fin n)
    (fun p ↦ (p.1 ∈ P.rVar j ∧ p.2 ∈ P.rVar j) ∨ (p.1 ∉ P.rVar j ∧ p.1 = p.2))
    (Classical.decPred _) Finset.univ

lemma piDecompSet_def (j : Fin n) :
    P.piDecompSet j =
      @Finset.filter (Fin n × Fin n)
        (fun p ↦ (p.1 ∈ P.rVar j ∧ p.2 ∈ P.rVar j) ∨ (p.1 ∉ P.rVar j ∧ p.1 = p.2))
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_piDecompSet_iff {j : Fin n} {p : Fin n × Fin n} :
    p ∈ P.piDecompSet j ↔
      (p.1 ∈ P.rVar j ∧ p.2 ∈ P.rVar j) ∨ (p.1 ∉ P.rVar j ∧ p.1 = p.2) := by
  simp [piDecompSet]

lemma diag_mem_piDecompSet (j j' : Fin n) : (j', j') ∈ P.piDecompSet j := by
  rw [P.mem_piDecompSet_iff]
  by_cases hj' : j' ∈ P.rVar j
  · exact Or.inl ⟨hj', hj'⟩
  · exact Or.inr ⟨hj', rfl⟩

lemma mem_piDecompSet_comm {j j' j'' : Fin n} :
    (j', j'') ∈ P.piDecompSet j ↔ (j'', j') ∈ P.piDecompSet j := by
  simp only [P.mem_piDecompSet_iff]
  refine ⟨?_, ?_⟩ <;> rintro (⟨h1, h2⟩ | ⟨hnot, hEq⟩)
  · exact Or.inl ⟨h2, h1⟩
  · subst hEq; exact Or.inr ⟨hnot, rfl⟩
  · exact Or.inl ⟨h2, h1⟩
  · subst hEq; exact Or.inr ⟨hnot, rfl⟩

/-- Every decomposed variable pair in `P.piDecompSet j` is a reasonable variable pair in
`P.piVarSet`. -/
theorem piDecompSet_subset_piVarSet (j : Fin n) : P.piDecompSet j ⊆ P.piVarSet := by
  intro ⟨j', j''⟩ hp
  simp only [P.mem_piDecompSet_iff] at hp
  rcases hp with ⟨hj', hj''⟩ | ⟨_, rfl⟩
  · rw [P.mem_piVarSet_iff, P.rVar_eq_of_mem hj']; exact hj''
  · exact P.diag_mem_piVarSet j'

/-- Exact cardinality `|Π_j| = |r(j)|^2 + (n - |r(j)|)` of the decomposed variable set. -/
theorem card_piDecompSet (j : Fin n) :
    (P.piDecompSet j).card = (P.rVar j).card ^ 2 + (n - (P.rVar j).card) := by
  let diagEmb : Fin n ↪ Fin n × Fin n :=
    ⟨fun j' ↦ (j', j'), fun a b h ↦ (Prod.ext_iff.mp h).1⟩
  have hUnion : P.piDecompSet j =
      P.rVar j ×ˢ P.rVar j ∪ ((P.rVar j)ᶜ).map diagEmb := by
    ext ⟨a, b⟩
    simp only [P.mem_piDecompSet_iff, Finset.mem_union, Finset.mem_product, Finset.mem_map,
      Finset.mem_compl]
    constructor
    · rintro (h | ⟨ha, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, ha, rfl⟩
    · rintro (h | ⟨c, hc, hcab⟩)
      · exact Or.inl h
      · rcases Prod.ext_iff.mp hcab with ⟨rfl, rfl⟩
        exact Or.inr ⟨hc, rfl⟩
  have hDisj : Disjoint (P.rVar j ×ˢ P.rVar j) (((P.rVar j)ᶜ).map diagEmb) := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    rcases Finset.mem_map.mp h2 with ⟨c, hc, hcab⟩
    have hca : c = a := (Prod.ext_iff.mp hcab).1
    exact Finset.mem_compl.mp hc (hca ▸ (Finset.mem_product.mp h1).1)
  rw [hUnion, Finset.card_union_of_disjoint hDisj, Finset.card_product, ← sq,
    Finset.card_map, Finset.card_compl, Fintype.card_fin]

/-- Total number `|r(j)|^2 + (n - |r(j)|) + μ` of binary decision variables in the QUBO
Decomposition over `Π_j`. -/
noncomputable def qDecomp (j : Fin n) : ℕ :=
  (P.rVar j).card ^ 2 + (n - (P.rVar j).card) + P.mu

lemma qDecomp_def (j : Fin n) :
    P.qDecomp j = (P.rVar j).card ^ 2 + (n - (P.rVar j).card) + P.mu := by rfl

/-- Characterization of `P.qDecomp j` as the sum of the cardinalities of `Π_j` and `Σ`. -/
theorem qDecomp_eq_card (j : Fin n) :
    P.qDecomp j = (P.piDecompSet j).card + P.sigmaConSet.card := by
  rw [P.qDecomp_def, P.card_piDecompSet, P.card_sigmaConSet]

/-- Lower bound `n + m ≤ P.qDecomp j` on the Decomposed QUBO variable count. -/
theorem le_qDecomp (j : Fin n) : n + m ≤ P.qDecomp j := by
  rw [P.qDecomp_def]
  have hle : (P.rVar j).card ≤ n := P.card_rVar_le j
  have hsq : (P.rVar j).card ≤ (P.rVar j).card ^ 2 := Nat.le_self_pow two_ne_zero _
  have hn : n ≤ (P.rVar j).card ^ 2 + (n - (P.rVar j).card) := by omega
  exact Nat.add_le_add hn P.le_mu

/-- Upper bound `P.qDecomp j ≤ P.qReduced` comparing Decomposed and Reduced QUBO variable counts.
-/
theorem qDecomp_le_qReduced (j : Fin n) : P.qDecomp j ≤ P.qReduced := by
  rw [P.qDecomp_eq_card, P.qReduced_eq_card]
  exact Nat.add_le_add_right (Finset.card_le_card (P.piDecompSet_subset_piVarSet j)) _

/-! ### 2. Variable-fixing penalty, zero-extension, and decomposed QUBO Hamiltonian -/

/-- Variable-fixing penalty $H_{F,j}(\pi) = \sum_{j' \notin r(j)} (1 - \pi_{j' j'})^2$ forcing
variables outside `r(j)` to remain fixed. -/
noncomputable def hFixPenalty (j : Fin n) (π : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ j' ∈ (P.rVar j)ᶜ, (1 - π j' j') ^ 2

lemma hFixPenalty_def (j : Fin n) (π : Matrix (Fin n) (Fin n) ℝ) :
    P.hFixPenalty j π = ∑ j' ∈ (P.rVar j)ᶜ, (1 - π j' j') ^ 2 := by rfl

theorem hFixPenalty_nonneg (j : Fin n) (π : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ P.hFixPenalty j π :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The variable-fixing penalty `P.hFixPenalty j π` vanishes iff `π j' j' = 1` for every variable
`j'` outside `P.rVar j`. -/
theorem hFixPenalty_eq_zero_iff (j : Fin n) (π : Matrix (Fin n) (Fin n) ℝ) :
    P.hFixPenalty j π = 0 ↔ ∀ j' ∉ P.rVar j, π j' j' = 1 := by
  rw [P.hFixPenalty_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_compl, sq_eq_zero_iff, sub_eq_zero, eq_comm (a := (1 : ℝ))]

theorem hFixPenalty_permMatrix_eq_zero_iff (j : Fin n) (π₀ : Equiv.Perm (Fin n)) :
    P.hFixPenalty j (π₀.permMatrix ℝ) = 0 ↔ ∀ j' ∉ P.rVar j, π₀ j' = j' := by
  rw [P.hFixPenalty_eq_zero_iff]
  refine forall_congr' fun j' ↦ imp_congr_right fun _ ↦ ?_
  rw [permMatrix_apply']
  split_ifs with hEq
  · simp [hEq]
  · simp [hEq]

/-- Zero-extension of decomposed variable vector `πD : P.piDecompSet j → ℝ` to an `n × n` matrix
by fixing entries outside `Π_j` to `0`. -/
noncomputable def extendPiDecomp (j : Fin n) (πD : P.piDecompSet j → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j' j'' ↦ if h : (j', j'') ∈ P.piDecompSet j then πD ⟨(j', j''), h⟩ else 0

lemma extendPiDecomp_def (j : Fin n) (πD : P.piDecompSet j → ℝ) :
    P.extendPiDecomp j πD =
      Matrix.of fun j' j'' ↦
        if h : (j', j'') ∈ P.piDecompSet j then πD ⟨(j', j''), h⟩ else 0 := by rfl

@[simp]
lemma extendPiDecomp_apply (j : Fin n) (πD : P.piDecompSet j → ℝ) (j' j'' : Fin n) :
    P.extendPiDecomp j πD j' j'' =
      if h : (j', j'') ∈ P.piDecompSet j then πD ⟨(j', j''), h⟩ else 0 := by rfl

/-- Restriction of an `n × n` variable matrix `π` to the decomposed variable set
`P.piDecompSet j`. -/
def restrictPiDecomp (j : Fin n) (π : Matrix (Fin n) (Fin n) ℝ) : P.piDecompSet j → ℝ :=
  fun p ↦ π p.1.1 p.1.2

lemma restrictPiDecomp_def (j : Fin n) (π : Matrix (Fin n) (Fin n) ℝ) :
    P.restrictPiDecomp j π = fun p ↦ π p.1.1 p.1.2 := by rfl

@[simp]
lemma restrictPiDecomp_apply (j : Fin n) (π : Matrix (Fin n) (Fin n) ℝ) (p : P.piDecompSet j) :
    P.restrictPiDecomp j π p = π p.1.1 p.1.2 := by rfl

@[simp]
theorem restrictPiDecomp_extendPiDecomp (j : Fin n) (πD : P.piDecompSet j → ℝ) :
    P.restrictPiDecomp j (P.extendPiDecomp j πD) = πD := by
  ext ⟨⟨j', j''⟩, hp⟩; simp [hp]

theorem isBinaryMatrix_extendPiDecomp_iff {j : Fin n} {πD : P.piDecompSet j → ℝ} :
    UnitCommitment.IsBinaryMatrix (P.extendPiDecomp j πD) ↔ UnitCommitment.IsBinaryVec πD := by
  rw [UnitCommitment.isBinaryMatrix_iff, UnitCommitment.isBinaryVec_iff]
  refine ⟨fun h ⟨⟨j', j''⟩, hp⟩ ↦ by simpa [hp] using h j' j'', fun h j' j'' ↦ ?_⟩
  rw [P.extendPiDecomp_apply]; split_ifs with hp
  · exact h ⟨(j', j''), hp⟩
  · exact Or.inl rfl

theorem isBinaryVec_restrictPiDecomp {P : MipProblem m n} (j : Fin n)
    {π : Matrix (Fin n) (Fin n) ℝ} (h : UnitCommitment.IsBinaryMatrix π) :
    UnitCommitment.IsBinaryVec (P.restrictPiDecomp j π) := by
  rw [UnitCommitment.isBinaryVec_iff]; rw [UnitCommitment.isBinaryMatrix_iff] at h
  exact fun p ↦ h p.1.1 p.1.2

/-- Because `P.piDecompSet j ⊆ P.piVarSet`, every zero-extended decomposed variable matrix
satisfies `P.hPi = 0`. -/
@[simp]
theorem hPi_extendPiDecomp (j : Fin n) (πD : P.piDecompSet j → ℝ) :
    P.hPi (P.extendPiDecomp j πD) = 0 := by
  rw [P.hPi_eq_zero_iff]
  intro j' j'' hnot
  have hnotD : (j', j'') ∉ P.piDecompSet j := fun hd ↦ hnot (P.piDecompSet_subset_piVarSet j hd)
  simp [hnotD]

/-- A permutation `π₀` mapping every variable inside its reasonable class and fixing all variables
outside `P.rVar j` is supported on `P.piDecompSet j`, so restricting and zero-extending its
permutation matrix recovers `π₀.permMatrix ℝ`. -/
theorem extendPiDecomp_restrictPiDecomp_permMatrix {P : MipProblem m n} {j : Fin n}
    {π₀ : Equiv.Perm (Fin n)} (hVar : ∀ k, π₀ k ∈ P.rVar k)
    (hFix : ∀ j' ∉ P.rVar j, π₀ j' = j') :
    P.extendPiDecomp j (P.restrictPiDecomp j (π₀.permMatrix ℝ)) = π₀.permMatrix ℝ := by
  ext j' j''
  rw [P.extendPiDecomp_apply]
  split_ifs with hmem
  · rfl
  · symm
    rw [permMatrix_apply']
    refine ite_eq_right_iff.mpr fun hEq ↦ False.elim (hmem ?_)
    rw [P.mem_piDecompSet_iff]
    by_cases hj' : j' ∈ P.rVar j
    · refine Or.inl ⟨hj', ?_⟩
      rw [← hEq, ← P.rVar_eq_of_mem hj']
      exact hVar j'
    · exact Or.inr ⟨hj', (hFix j' hj').symm.trans hEq⟩

@[simp]
theorem extendPiDecomp_restrictPiDecomp_one (j : Fin n) :
    P.extendPiDecomp j (P.restrictPiDecomp j 1) = 1 := by
  rw [← Matrix.permMatrix_one (R := ℝ)]
  exact P.extendPiDecomp_restrictPiDecomp_permMatrix P.mem_rVar_self (fun _ _ ↦ rfl)

/-- Matrix-level Decomposed QUBO sum $H_{B,\pi} + H_{B,\sigma} + H_A + H_{F,j}$. -/
noncomputable def hDecompMat (j : Fin n) (π : Matrix (Fin n) (Fin n) ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  hBMatrix π + hBMatrix σ + P.hCoeff π σ + P.hFixPenalty j π

lemma hDecompMat_def (j : Fin n) (π : Matrix (Fin n) (Fin n) ℝ) (σ : Matrix (Fin m) (Fin m) ℝ) :
    P.hDecompMat j π σ = hBMatrix π + hBMatrix σ + P.hCoeff π σ + P.hFixPenalty j π := by rfl

/-- Decomposed QUBO objective $H_{\mathrm{Decomp}}(\Pi_j, \Sigma)$ evaluated via zero-extension
outside $\Pi_j$ and $\Sigma$. -/
noncomputable def hDecomp (j : Fin n) (πD : P.piDecompSet j → ℝ) (σR : P.sigmaConSet → ℝ) : ℝ :=
  P.hDecompMat j (P.extendPiDecomp j πD) (P.extendSigmaCon σR)

lemma hDecomp_def (j : Fin n) (πD : P.piDecompSet j → ℝ) (σR : P.sigmaConSet → ℝ) :
    P.hDecomp j πD σR = P.hDecompMat j (P.extendPiDecomp j πD) (P.extendSigmaCon σR) := by rfl

/-- `P.hDecomp j πD σR` equals `P.hFull` on the zero-extended matrices plus the variable-fixing
penalty `P.hFixPenalty j`. -/
theorem hDecomp_eq_hFull_add_hFixPenalty (j : Fin n) (πD : P.piDecompSet j → ℝ)
    (σR : P.sigmaConSet → ℝ) :
    P.hDecomp j πD σR =
      P.hFull (P.extendPiDecomp j πD) (P.extendSigmaCon σR) +
        P.hFixPenalty j (P.extendPiDecomp j πD) := by
  rw [P.hDecomp_def, P.hDecompMat_def, P.hFull_def, P.hPi_extendPiDecomp, P.hSigma_extendSigmaCon]
  ring

/-- `P.hDecomp j πD σR` is nonnegative on all binary decision vectors `πD` and `σR`. -/
theorem hDecomp_nonneg_of_isBinary {P : MipProblem m n} {j : Fin n}
    {πD : P.piDecompSet j → ℝ} {σR : P.sigmaConSet → ℝ}
    (hπ : UnitCommitment.IsBinaryVec πD) (hσ : UnitCommitment.IsBinaryVec σR) :
    0 ≤ P.hDecomp j πD σR := by
  rw [P.hDecomp_eq_hFull_add_hFixPenalty]
  exact add_nonneg
    (P.hFull_nonneg_of_isBinary (P.isBinaryMatrix_extendPiDecomp_iff.mpr hπ)
      (P.isBinaryMatrix_extendSigmaCon_iff.mpr hσ))
    (P.hFixPenalty_nonneg j _)

/-- Restricting the identity matrices `(1, 1)` to `Π_j` and `Σ` achieves `P.hDecomp = 0`. -/
theorem hDecomp_identity_eq_zero (j : Fin n) :
    P.hDecomp j (P.restrictPiDecomp j 1) (P.restrictSigmaCon 1) = 0 := by
  have hSig1 : P.hSigma 1 = 0 := by
    rw [← Matrix.permMatrix_one (R := ℝ), P.hSigma_permMatrix_eq_zero_iff]
    exact P.mem_rCon_self
  have hFix1 : P.hFixPenalty j 1 = 0 := by
    rw [← Matrix.permMatrix_one (R := ℝ), P.hFixPenalty_permMatrix_eq_zero_iff]
    exact fun _ _ ↦ rfl
  rw [P.hDecomp_eq_hFull_add_hFixPenalty, P.extendPiDecomp_restrictPiDecomp_one,
    P.extendSigmaCon_restrictSigmaCon_of_hSigma_eq_zero hSig1, P.hFull_one_eq_zero, hFix1,
    add_zero]

/-! ### 3. Decomposed QUBO formulation symmetry characterization -/

/-- Every zero-energy binary solution `(πD, σR)` of the Decomposed QUBO over `Π_j` zero-extends to
permutation matrices of a formulation symmetry pair `(π₀, σ₀)` such that `π₀` fixes every variable
outside `P.rVar j`. -/
theorem prop_decomp_symmetry_of_hDecomp_eq_zero {P : MipProblem m n} {j : Fin n}
    {πD : P.piDecompSet j → ℝ} {σR : P.sigmaConSet → ℝ}
    (hπ : UnitCommitment.IsBinaryVec πD) (hσ : UnitCommitment.IsBinaryVec σR)
    (hZero : P.hDecomp j πD σR = 0) :
    ∃ (π₀ : Equiv.Perm (Fin n)) (σ₀ : Equiv.Perm (Fin m)),
      P.extendPiDecomp j πD = π₀.permMatrix ℝ ∧
      P.extendSigmaCon σR = σ₀.permMatrix ℝ ∧
      P.IsFormulationSymmetryPair π₀ σ₀ ∧
      ∀ j' ∉ P.rVar j, π₀ j' = j' := by
  rw [P.hDecomp_eq_hFull_add_hFixPenalty] at hZero
  have hBinPi := P.isBinaryMatrix_extendPiDecomp_iff.mpr hπ
  have hBinSig := P.isBinaryMatrix_extendSigmaCon_iff.mpr hσ
  have hFull0 : P.hFull (P.extendPiDecomp j πD) (P.extendSigmaCon σR) = 0 := by
    have h1 := P.hFull_nonneg_of_isBinary hBinPi hBinSig
    have h2 := P.hFixPenalty_nonneg j (P.extendPiDecomp j πD)
    linarith
  have hFix0 : P.hFixPenalty j (P.extendPiDecomp j πD) = 0 := by linarith
  obtain ⟨π₀, σ₀, hExtPi, hExtSig, hPair⟩ :=
    P.prop_full_symmetry_of_hFull_eq_zero hBinPi hBinSig hFull0
  rw [hExtPi] at hFix0
  exact ⟨π₀, σ₀, hExtPi, hExtSig, hPair, (P.hFixPenalty_permMatrix_eq_zero_iff j π₀).mp hFix0⟩

/-- Every zero-energy binary solution `(πD, σR)` of the Decomposed QUBO over `Π_j` yields a
variable formulation symmetry `π₀` fixing all variables outside `P.rVar j`. -/
theorem prop_decomp_isFormulationSymmetry_of_hDecomp_eq_zero {P : MipProblem m n} {j : Fin n}
    {πD : P.piDecompSet j → ℝ} {σR : P.sigmaConSet → ℝ}
    (hπ : UnitCommitment.IsBinaryVec πD) (hσ : UnitCommitment.IsBinaryVec σR)
    (hZero : P.hDecomp j πD σR = 0) :
    ∃ π₀ : Equiv.Perm (Fin n),
      P.extendPiDecomp j πD = π₀.permMatrix ℝ ∧
      P.IsFormulationSymmetry π₀ ∧
      ∀ j' ∉ P.rVar j, π₀ j' = j' := by
  obtain ⟨π₀, σ₀, hExtPi, _, hPair, hFix⟩ :=
    P.prop_decomp_symmetry_of_hDecomp_eq_zero hπ hσ hZero
  exact ⟨π₀, hExtPi, P.isFormulationSymmetry_iff.mpr ⟨σ₀, hPair⟩, hFix⟩

/-- Conversely, for every variable formulation symmetry `π₀` of `P` that fixes all variables
outside `P.rVar j`, there exists a constraint permutation `σ₀` whose restrictions to `Π_j` and `Σ`
recover `(π₀.permMatrix ℝ, σ₀.permMatrix ℝ)` and achieve `P.hDecomp = 0`. -/
theorem prop_decomp_exists_hDecomp_eq_zero_of_isFormulationSymmetry
    {P : MipProblem m n} {j : Fin n} {π₀ : Equiv.Perm (Fin n)}
    (hSym : P.IsFormulationSymmetry π₀) (hFix : ∀ j' ∉ P.rVar j, π₀ j' = j') :
    ∃ σ₀ : Equiv.Perm (Fin m),
      P.IsFormulationSymmetryPair π₀ σ₀ ∧
      P.extendPiDecomp j (P.restrictPiDecomp j (π₀.permMatrix ℝ)) = π₀.permMatrix ℝ ∧
      P.extendSigmaCon (P.restrictSigmaCon (σ₀.permMatrix ℝ)) = σ₀.permMatrix ℝ ∧
      P.hDecomp j (P.restrictPiDecomp j (π₀.permMatrix ℝ))
        (P.restrictSigmaCon (σ₀.permMatrix ℝ)) = 0 := by
  obtain ⟨σ₀, hPair, hFullZero⟩ := P.prop_full_exists_hFull_eq_zero_of_isFormulationSymmetry hSym
  have hExtPi := P.extendPiDecomp_restrictPiDecomp_permMatrix hPair.mem_rVar hFix
  have hExtSig := P.extendSigmaCon_restrictSigmaCon_of_hSigma_eq_zero
    ((P.hSigma_permMatrix_eq_zero_iff σ₀).mpr hPair.mem_rCon)
  have hFix0 : P.hFixPenalty j (π₀.permMatrix ℝ) = 0 :=
    (P.hFixPenalty_permMatrix_eq_zero_iff j π₀).mpr hFix
  refine ⟨σ₀, hPair, hExtPi, hExtSig, ?_⟩
  rw [P.hDecomp_eq_hFull_add_hFixPenalty, hExtPi, hExtSig, hFullZero, hFix0, add_zero]

/-- Matrix-level characterization of `P.hDecompMat = 0` on permutation matrices supported on
`P.piDecompSet j` and `P.sigmaConSet`. -/
theorem hDecompMat_permMatrix_eq_zero_iff {j : Fin n} {π₀ : Equiv.Perm (Fin n)}
    {σ₀ : Equiv.Perm (Fin m)} (hπSupp : ∀ k, (k, π₀ k) ∈ P.piDecompSet j)
    (hσSupp : ∀ i, σ₀ i ∈ P.rCon i) :
    P.hDecompMat j (π₀.permMatrix ℝ) (σ₀.permMatrix ℝ) = 0 ↔
      P.IsFormulationSymmetryPair π₀ σ₀ ∧ ∀ j' ∉ P.rVar j, π₀ j' = j' := by
  have hPi0 : P.hPi (π₀.permMatrix ℝ) = 0 :=
    (P.hPi_permMatrix_eq_zero_iff π₀).mpr fun k ↦
      P.mem_piVarSet_iff.mp (P.piDecompSet_subset_piVarSet j (hπSupp k))
  have hSig0 : P.hSigma (σ₀.permMatrix ℝ) = 0 :=
    (P.hSigma_permMatrix_eq_zero_iff σ₀).mpr hσSupp
  have hEq : P.hDecompMat j (π₀.permMatrix ℝ) (σ₀.permMatrix ℝ) =
      P.hFull (π₀.permMatrix ℝ) (σ₀.permMatrix ℝ) + P.hFixPenalty j (π₀.permMatrix ℝ) := by
    rw [P.hDecompMat_def, P.hFull_def, hPi0, hSig0]; ring
  rw [hEq, add_eq_zero_iff_of_nonneg
    (P.hFull_nonneg_of_isBinary (isBinaryMatrix_permMatrix π₀) (isBinaryMatrix_permMatrix σ₀))
    (P.hFixPenalty_nonneg j _),
    P.hFull_permMatrix_eq_zero_iff, P.hFixPenalty_permMatrix_eq_zero_iff]

/-! ### 4. QUBO-Plus Decomposition -/

/-- Total number `2 |r(j)| + 2 m + (n - |r(j)|)` of linear constraints in the QUBO-Plus
Decomposition over `Π_j`. -/
noncomputable def decompQuboPlusConstraintCount (j : Fin n) : ℕ :=
  2 * (P.rVar j).card + 2 * m + (n - (P.rVar j).card)

lemma decompQuboPlusConstraintCount_def (j : Fin n) :
    P.decompQuboPlusConstraintCount j =
      2 * (P.rVar j).card + 2 * m + (n - (P.rVar j).card) := by rfl

/-- Row sum of `P.extendPiDecomp j πD` at `j' ∈ P.rVar j` reduces to `P.rVar j`. -/
theorem sum_row_extendPiDecomp_of_mem {j : Fin n} (πD : P.piDecompSet j → ℝ)
    {j' : Fin n} (hj' : j' ∈ P.rVar j) :
    ∑ j'' : Fin n, P.extendPiDecomp j πD j' j'' =
      ∑ j'' ∈ P.rVar j, P.extendPiDecomp j πD j' j'' := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j'' _ hj'' ↦ ?_
  have hnot : (j', j'') ∉ P.piDecompSet j := by
    rw [P.mem_piDecompSet_iff]; push Not
    exact ⟨fun _ ↦ hj'', fun h ↦ absurd hj' h⟩
  simp [hnot]

/-- Column sum of `P.extendPiDecomp j πD` at `j'' ∈ P.rVar j` reduces to `P.rVar j`. -/
theorem sum_col_extendPiDecomp_of_mem {j : Fin n} (πD : P.piDecompSet j → ℝ)
    {j'' : Fin n} (hj'' : j'' ∈ P.rVar j) :
    ∑ j' : Fin n, P.extendPiDecomp j πD j' j'' =
      ∑ j' ∈ P.rVar j, P.extendPiDecomp j πD j' j'' := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j' _ hj' ↦ ?_
  have hnot : (j', j'') ∉ P.piDecompSet j := by
    simp only [P.mem_piDecompSet_iff]; push Not
    exact ⟨fun h ↦ absurd h hj', fun _ hEq ↦ hj' (hEq.symm ▸ hj'')⟩
  simp [hnot]

/-- Row sum of `P.extendPiDecomp j πD` at `j' ∉ P.rVar j` collapses to its diagonal entry. -/
theorem sum_row_extendPiDecomp_of_notMem {j : Fin n} (πD : P.piDecompSet j → ℝ)
    {j' : Fin n} (hj' : j' ∉ P.rVar j) :
    ∑ j'' : Fin n, P.extendPiDecomp j πD j' j'' = P.extendPiDecomp j πD j' j' := by
  refine Finset.sum_eq_single j' (fun j'' _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
  have hnot : (j', j'') ∉ P.piDecompSet j := by
    rw [P.mem_piDecompSet_iff]; push Not
    exact ⟨fun h ↦ absurd h hj', fun _ ↦ hne.symm⟩
  simp [hnot]

/-- Column sum of `P.extendPiDecomp j πD` at `j'' ∉ P.rVar j` collapses to its diagonal entry. -/
theorem sum_col_extendPiDecomp_of_notMem {j : Fin n} (πD : P.piDecompSet j → ℝ)
    {j'' : Fin n} (hj'' : j'' ∉ P.rVar j) :
    ∑ j' : Fin n, P.extendPiDecomp j πD j' j'' = P.extendPiDecomp j πD j'' j'' := by
  refine Finset.sum_eq_single j'' (fun j' _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
  have hnot : (j', j'') ∉ P.piDecompSet j := by
    rw [P.mem_piDecompSet_iff]; push Not
    exact ⟨fun _ ↦ hj'', fun _ ↦ hne⟩
  simp [hnot]

/-- Feasibility predicate for the QUBO-Plus Decomposition over `Π_j`: binary vectors `(πD, σR)`
satisfying block row/column sum constraints on `r(j)`, `Σ`-restricted row/column sum constraints
on `rCon`, and diagonal fixing outside `r(j)`. -/
def IsDecompQuboPlusFeasible (j : Fin n) (πD : P.piDecompSet j → ℝ)
    (σR : P.sigmaConSet → ℝ) : Prop :=
  UnitCommitment.IsBinaryVec πD ∧ UnitCommitment.IsBinaryVec σR ∧
    (∀ j'' ∈ P.rVar j, ∑ j' ∈ P.rVar j, P.extendPiDecomp j πD j' j'' = 1) ∧
    (∀ j' ∈ P.rVar j, ∑ j'' ∈ P.rVar j, P.extendPiDecomp j πD j' j'' = 1) ∧
    (∀ i' : Fin m, ∑ i ∈ P.rCon i', P.extendSigmaCon σR i i' = 1) ∧
    (∀ i : Fin m, ∑ i' ∈ P.rCon i, P.extendSigmaCon σR i i' = 1) ∧
    ∀ j' ∉ P.rVar j, P.extendPiDecomp j πD j' j' = 1

lemma isDecompQuboPlusFeasible_def (j : Fin n) (πD : P.piDecompSet j → ℝ)
    (σR : P.sigmaConSet → ℝ) :
    P.IsDecompQuboPlusFeasible j πD σR =
      (UnitCommitment.IsBinaryVec πD ∧ UnitCommitment.IsBinaryVec σR ∧
        (∀ j'' ∈ P.rVar j, ∑ j' ∈ P.rVar j, P.extendPiDecomp j πD j' j'' = 1) ∧
        (∀ j' ∈ P.rVar j, ∑ j'' ∈ P.rVar j, P.extendPiDecomp j πD j' j'' = 1) ∧
        (∀ i' : Fin m, ∑ i ∈ P.rCon i', P.extendSigmaCon σR i i' = 1) ∧
        (∀ i : Fin m, ∑ i' ∈ P.rCon i, P.extendSigmaCon σR i i' = 1) ∧
        ∀ j' ∉ P.rVar j, P.extendPiDecomp j πD j' j' = 1) := by rfl

@[simp, grind =]
lemma isDecompQuboPlusFeasible_iff {j : Fin n} {πD : P.piDecompSet j → ℝ}
    {σR : P.sigmaConSet → ℝ} :
    P.IsDecompQuboPlusFeasible j πD σR ↔
      UnitCommitment.IsBinaryVec πD ∧ UnitCommitment.IsBinaryVec σR ∧
        (∀ j'' ∈ P.rVar j, ∑ j' ∈ P.rVar j, P.extendPiDecomp j πD j' j'' = 1) ∧
        (∀ j' ∈ P.rVar j, ∑ j'' ∈ P.rVar j, P.extendPiDecomp j πD j' j'' = 1) ∧
        (∀ i' : Fin m, ∑ i ∈ P.rCon i', P.extendSigmaCon σR i i' = 1) ∧
        (∀ i : Fin m, ∑ i' ∈ P.rCon i, P.extendSigmaCon σR i i' = 1) ∧
        ∀ j' ∉ P.rVar j, P.extendPiDecomp j πD j' j' = 1 := by rfl

/-- Decomposed vectors `(πD, σR)` are QUBO-Plus Decomposition feasible if and only if their
zero-extensions are Full QUBO-Plus feasible and fix all diagonal entries outside `P.rVar j`. -/
theorem isDecompQuboPlusFeasible_iff_full {j : Fin n} {πD : P.piDecompSet j → ℝ}
    {σR : P.sigmaConSet → ℝ} :
    P.IsDecompQuboPlusFeasible j πD σR ↔
      IsFullQuboPlusFeasible (P.extendPiDecomp j πD) (P.extendSigmaCon σR) ∧
        ∀ j' ∉ P.rVar j, P.extendPiDecomp j πD j' j' = 1 := by
  rw [P.isDecompQuboPlusFeasible_iff, isFullQuboPlusFeasible_iff,
    P.isBinaryMatrix_extendPiDecomp_iff, P.isBinaryMatrix_extendSigmaCon_iff]
  simp_rw [P.sum_col_extendSigmaCon, P.sum_row_extendSigmaCon]
  constructor
  · rintro ⟨hπ, hσ, hColIn, hRowIn, hσCol, hσRow, hDiag⟩
    refine ⟨⟨hπ, hσ, fun j'' ↦ ?_, fun j' ↦ ?_, hσCol, hσRow⟩, hDiag⟩
    · by_cases hj'' : j'' ∈ P.rVar j
      · rw [P.sum_col_extendPiDecomp_of_mem πD hj'']; exact hColIn j'' hj''
      · rw [P.sum_col_extendPiDecomp_of_notMem πD hj'']; exact hDiag j'' hj''
    · by_cases hj' : j' ∈ P.rVar j
      · rw [P.sum_row_extendPiDecomp_of_mem πD hj']; exact hRowIn j' hj'
      · rw [P.sum_row_extendPiDecomp_of_notMem πD hj']; exact hDiag j' hj'
  · rintro ⟨⟨hπ, hσ, hCol, hRow, hσCol, hσRow⟩, hDiag⟩
    refine ⟨hπ, hσ, fun j'' hj'' ↦ ?_, fun j' hj' ↦ ?_, hσCol, hσRow, hDiag⟩
    · rw [← P.sum_col_extendPiDecomp_of_mem πD hj'']; exact hCol j''
    · rw [← P.sum_row_extendPiDecomp_of_mem πD hj']; exact hRow j'

/-- Objective $H_A(\mathrm{extendPiDecomp}_j(\Pi_j), \mathrm{extendSigmaCon}(\Sigma))$ of the
QUBO-Plus Decomposition over `Π_j`. -/
noncomputable def hDecompQuboPlusObj (j : Fin n) (πD : P.piDecompSet j → ℝ)
    (σR : P.sigmaConSet → ℝ) : ℝ :=
  P.hCoeff (P.extendPiDecomp j πD) (P.extendSigmaCon σR)

lemma hDecompQuboPlusObj_def (j : Fin n) (πD : P.piDecompSet j → ℝ) (σR : P.sigmaConSet → ℝ) :
    P.hDecompQuboPlusObj j πD σR =
      P.hCoeff (P.extendPiDecomp j πD) (P.extendSigmaCon σR) := by rfl

/-- `P.hDecompQuboPlusObj` coincides with `P.hFullQuboPlusObj` on zero-extended matrices. -/
theorem hDecompQuboPlusObj_eq_hFullQuboPlusObj_extend (j : Fin n) (πD : P.piDecompSet j → ℝ)
    (σR : P.sigmaConSet → ℝ) :
    P.hDecompQuboPlusObj j πD σR =
      P.hFullQuboPlusObj (P.extendPiDecomp j πD) (P.extendSigmaCon σR) := by
  rw [P.hDecompQuboPlusObj_def, P.hFullQuboPlusObj_def,
    P.hPi_extendPiDecomp, P.hSigma_extendSigmaCon]; ring

/-- `P.hDecompQuboPlusObj` is nonnegative on every QUBO-Plus Decomposition feasible pair. -/
theorem hDecompQuboPlusObj_nonneg_of_feasible {P : MipProblem m n} {j : Fin n}
    {πD : P.piDecompSet j → ℝ} {σR : P.sigmaConSet → ℝ}
    (hFeas : P.IsDecompQuboPlusFeasible j πD σR) : 0 ≤ P.hDecompQuboPlusObj j πD σR := by
  rw [P.hDecompQuboPlusObj_eq_hFullQuboPlusObj_extend]
  exact P.hFullQuboPlusObj_nonneg_of_feasible (P.isDecompQuboPlusFeasible_iff_full.mp hFeas).1

/-- A decomposed pair `(πD, σR)` is QUBO-Plus Decomposition feasible with objective `0` if and
only if its zero-extensions equal `(π₀.permMatrix ℝ, σ₀.permMatrix ℝ)` for a formulation symmetry
pair `(π₀, σ₀)` such that `π₀` fixes every variable outside `P.rVar j`. -/
theorem isDecompQuboPlus_opt_iff {j : Fin n} {πD : P.piDecompSet j → ℝ}
    {σR : P.sigmaConSet → ℝ} :
    P.IsDecompQuboPlusFeasible j πD σR ∧ P.hDecompQuboPlusObj j πD σR = 0 ↔
      ∃ (π₀ : Equiv.Perm (Fin n)) (σ₀ : Equiv.Perm (Fin m)),
        P.extendPiDecomp j πD = π₀.permMatrix ℝ ∧
        P.extendSigmaCon σR = σ₀.permMatrix ℝ ∧
        P.IsFormulationSymmetryPair π₀ σ₀ ∧
        ∀ j' ∉ P.rVar j, π₀ j' = j' := by
  rw [P.isDecompQuboPlusFeasible_iff_full, P.hDecompQuboPlusObj_eq_hFullQuboPlusObj_extend]
  constructor
  · rintro ⟨⟨hFullFeas, hDiag⟩, hObj⟩
    obtain ⟨π₀, σ₀, hExtPi, hExtSig, hPair⟩ := P.isFullQuboPlus_opt_iff.mp ⟨hFullFeas, hObj⟩
    refine ⟨π₀, σ₀, hExtPi, hExtSig, hPair, fun j' hj' ↦ ?_⟩
    have h1 : π₀.permMatrix ℝ j' j' = 1 := hExtPi ▸ hDiag j' hj'
    rw [permMatrix_apply'] at h1
    split_ifs at h1 with hEq
    · exact hEq
    · exfalso; norm_num at h1
  · rintro ⟨π₀, σ₀, hExtPi, hExtSig, hPair, hFix⟩
    obtain ⟨hFullFeas, hObj⟩ := P.isFullQuboPlus_opt_iff.mpr ⟨π₀, σ₀, hExtPi, hExtSig, hPair⟩
    refine ⟨⟨hFullFeas, fun j' hj' ↦ ?_⟩, hObj⟩
    rw [hExtPi, permMatrix_apply', ite_eq_left_iff.mpr fun hne ↦ absurd (hFix j' hj') hne]

/-- Literal self-filtered constraint column sum $\sum_{i \in r(i)} \sigma_{i i'}$ appearing in the
source display of QUBO-Plus Decomposition. -/
noncomputable def decompColSumSelfFilter (σ : Matrix (Fin m) (Fin m) ℝ) (i' : Fin m) : ℝ :=
  ∑ i : Fin m with i ∈ P.rCon i, σ i i'

lemma decompColSumSelfFilter_def (σ : Matrix (Fin m) (Fin m) ℝ) (i' : Fin m) :
    P.decompColSumSelfFilter σ i' = ∑ i : Fin m with i ∈ P.rCon i, σ i i' := by rfl

/-- Because `i ∈ P.rCon i` holds reflexively for every `i`, the literal self-filtered column sum
`P.decompColSumSelfFilter σ i'` equals the unrestricted column sum `∑ i : Fin m, σ i i'`. -/
theorem decompColSumSelfFilter_eq_univ_sum (σ : Matrix (Fin m) (Fin m) ℝ) (i' : Fin m) :
    P.decompColSumSelfFilter σ i' = ∑ i : Fin m, σ i i' := by
  rw [P.decompColSumSelfFilter_def,
    Finset.filter_true_of_mem fun i _ ↦ P.mem_rCon_self i]

end MipProblem

/-- Non-vacuity witness for Decomposed QUBO and QUBO-Plus Decomposition: there exists a
mixed-integer `MipProblem 1 3` (`0 < P.numInt < 3`, nonempty feasible set) and a nontrivial
formulation symmetry `π₀ ≠ 1` fixing all variables outside `P.rVar 0` such that restricting
`(π₀.permMatrix ℝ, 1)` to `(P.piDecompSet 0, P.sigmaConSet)` produces binary vectors achieving
`P.hDecomp 0 πD σR = 0`, `P.IsDecompQuboPlusFeasible 0 πD σR`, and
`P.hDecompQuboPlusObj 0 πD σR = 0`. -/
theorem exists_decompQubo_nontrivial_symmetry :
    ∃ (P : MipProblem 1 3) (πD : P.piDecompSet 0 → ℝ) (σR : P.sigmaConSet → ℝ)
      (π₀ : Equiv.Perm (Fin 3)),
      0 < P.numInt ∧ P.numInt < 3 ∧
      P.feasibleSet.Nonempty ∧
      π₀ ≠ 1 ∧
      UnitCommitment.IsBinaryVec πD ∧
      UnitCommitment.IsBinaryVec σR ∧
      P.extendPiDecomp 0 πD = π₀.permMatrix ℝ ∧
      P.hDecomp 0 πD σR = 0 ∧
      P.IsDecompQuboPlusFeasible 0 πD σR ∧
      P.hDecompQuboPlusObj 0 πD σR = 0 ∧
      P.IsFormulationSymmetry π₀ ∧
      P.IsMipSymmetry π₀ := by
  let P : MipProblem 1 3 :=
    { numInt := 2
      numInt_le := by decide
      obj := ![1, 1, 2]
      coeff := Matrix.of ![![1, 1, 1]]
      rhs := ![5] }
  let π₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hFeas : P.feasibleSet.Nonempty := by
    refine ⟨0, P.mem_feasibleSet_iff.mpr ⟨?_, fun j _ ↦ ⟨0, Int.cast_zero⟩⟩⟩
    rw [Matrix.mulVec_zero]
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    norm_num [P]
  have hSym : P.IsFormulationSymmetry π₀ := by
    refine P.isFormulationSymmetry_iff.mpr
      ⟨1, P.isFormulationSymmetryPair_iff.mpr ⟨?_, ?_, rfl, ?_⟩⟩
    · intro j; fin_cases j <;> decide
    · ext j; fin_cases j <;> rfl
    · intro i j
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      fin_cases j <;> rfl
  have hFix : ∀ j' ∉ P.rVar 0, π₀ j' = j' := by
    intro j' hj'
    rw [P.mem_rVar_iff] at hj'
    fin_cases j' <;> simp [P] at hj'; decide
  obtain ⟨σ₀, hPair, hExtPi, hExtSig, hDecomp0⟩ :=
    P.prop_decomp_exists_hDecomp_eq_zero_of_isFormulationSymmetry hSym hFix
  have hσ₀ : σ₀ = 1 := Subsingleton.elim σ₀ 1
  subst hσ₀
  let πD : P.piDecompSet 0 → ℝ := P.restrictPiDecomp 0 (π₀.permMatrix ℝ)
  let σR : P.sigmaConSet → ℝ := P.restrictSigmaCon 1
  have hBinPi : UnitCommitment.IsBinaryVec πD :=
    P.isBinaryVec_restrictPiDecomp 0 (isBinaryMatrix_permMatrix π₀)
  have hBinSig : UnitCommitment.IsBinaryVec σR :=
    P.isBinaryVec_restrictSigmaCon isBinaryMatrix_one
  have hExtSig' : P.extendSigmaCon σR = (1 : Equiv.Perm (Fin 1)).permMatrix ℝ := by
    simpa [σR] using hExtSig
  rw [Matrix.permMatrix_one] at hDecomp0
  have hQuboPlus : P.IsDecompQuboPlusFeasible 0 πD σR ∧ P.hDecompQuboPlusObj 0 πD σR = 0 :=
    P.isDecompQuboPlus_opt_iff.mpr ⟨π₀, 1, hExtPi, hExtSig', hPair, hFix⟩
  refine ⟨P, πD, σR, π₀, by decide, by decide, hFeas,
    fun h ↦ absurd (DFunLike.congr_fun h 0) (by decide),
    hBinPi, hBinSig, hExtPi, hDecomp0, hQuboPlus.1, hQuboPlus.2, hSym, hSym.isMipSymmetry⟩

end Papers.arxiv_2512_15070
end
