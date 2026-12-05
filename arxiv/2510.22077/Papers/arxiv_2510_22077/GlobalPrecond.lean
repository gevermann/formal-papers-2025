module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangan Li, Yashar Mehmani, "Preconditioning
   and Reduced-Order Modeling of Navier-Stokes Equations in Complex Porous Microstructures",
   arXiv:2510.22077, https://arxiv.org/abs/2510.22077. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.RestrictedSchwarz
public import Papers.arxiv_2510_22077.ColumnSumReduction
public import Papers.arxiv_2510_22077.MonolithicPrecond

/-!
# Prolongation, Non-Galerkin Restriction, Global Preconditioner `M_G`, and Projection Criterion

Formalizes the prolongation (`P`), non-Galerkin restriction (`R`), effective coarse-transfer
operators (`\hat{P}`, `\hat{R}`, `\check{A}`), global preconditioner inverse (`M_G⁻¹`), and the
general projection characterization underlying the contrast between elliptic and saddle-point
systems in `arXiv:2510.22077`.

## Main declarations

- **Prolongation & restriction**: `contractionMatrix`, `shapeVector`, `shapeMatrix`,
  `shapeMatrix_eq_zero_of_not_adj`, `card_active_primaryGrids_shapeMatrix_le`,
  `correctionVector`, `correctionMatrix`, `prolongationP`, `sparsityPattern`, `restrictionR`,
  `restrictionR_mulVec_inl`, `restrictionR_mulVec_inr`,
  `primaryBlockLump_mul_shapeMatrix_add_eq_zero`, `primaryBlockLump_mul_correctionMatrix`,
  `restrictionR_mul_reducedMatrix_mul_prolongationP`,
  `restrictionR_mul_reducedMatrix_mul_prolongationP_blocks₁₁`,
  `restrictionR_mul_reducedMatrix_mul_prolongationP_blocks₂₂`,
  `isUnit_restrictionR_mul_reducedMatrix_mul_prolongationP_iff`.
- **Effective operators & global preconditioner**: `effectiveProlongation`,
  `effectiveRestriction`, `transformedMatrix`, `effective_coarse_eq_reduced_coarse`,
  `globalPrecondInv`, `globalPrecondInv_effective_mulVec`.
- **Projection criterion**: `isIdempotent_petrovGalerkin_mul`,
  `isIdempotent_errorPropMatrix_petrovGalerkin`, `globalPrecondInv_mul_sq_sub`,
  `isIdempotent_globalPrecondInv_mul_iff`, `isIdempotent_errorPropMatrix_globalPrecondInv_iff`.

## Source correspondence

- `3_MultiPrecon.tex`:
  - `\label{eq:coarse_prob}`, `\label{eq:prolong_1}`–`\label{eq:prolong_2}`,
    `\label{eq:shape_func}`, `\label{eq:restrict_FVM}`: `contractionMatrix`, `shapeVector`,
    `shapeMatrix`, `correctionVector`, `correctionMatrix`, `prolongationP`, `sparsityPattern`,
    `restrictionR`, `restrictionR_mulVec_inl`, `restrictionR_mulVec_inr`,
    `restrictionR_mul_reducedMatrix_mul_prolongationP`.
  - `\label{eq:iMG}`, `\label{eq:iMG_PR}`: `effectiveProlongation`, `effectiveRestriction`,
    `transformedMatrix`, `effective_coarse_eq_reduced_coarse`, `globalPrecondInv`.
  - `\label{prp:project}` & Remark 1 (`3_MultiPrecon.tex:375-383`):
    `isIdempotent_petrovGalerkin_mul`, `isIdempotent_errorPropMatrix_petrovGalerkin`,
    `globalPrecondInv_mul_sq_sub`, `isIdempotent_globalPrecondInv_mul_iff`,
    `isIdempotent_errorPropMatrix_globalPrecondInv_iff`. (Concrete saddle-point non-projection
    and sharpness theorems are proved in `Papers.arxiv_2510_22077.StokesProjectionWitness` and
    `Papers.arxiv_2510_22077.StokesSharpnessWitness`.)

## Formalization notes

- `3_MultiPrecon.tex:379`: The exact algebraic criterion for `(M_G⁻¹ \hat{A})^2 = M_G⁻¹ \hat{A}`
  (under invertibility of `\hat{R} \check{A} \hat{P}`, injectivity of `\hat{P}`, and surjectivity
  of `\hat{R} \hat{A}`) is the coarse-projected equality
  `\hat{R} \check{A} \hat{P} = \hat{R} \hat{A} \hat{P}`
  (`isIdempotent_globalPrecondInv_mul_iff`), rather than `\mathcal{C} = \mathrm{id}` alone. See
  `Papers/arxiv-2510.22077/README.md`.
-/

public section

namespace Papers.arxiv_2510_22077

open Matrix

/-! ### 1. Prolongation `P` and Non-Galerkin Restriction `R` -/

section Contraction

variable {I_p R : Type*} {U_p : I_p → Type*} [DecidableEq I_p] [∀ i, DecidableEq (U_p i)]

/-- Contraction matrix `R^{p_i}_p` restricting a global primary-grid vector over
`Σ i : I_p, U_p i` to primary grid `i`. -/
def contractionMatrix [Semiring R] (i : I_p) :
    Matrix (U_p i) (Σ i' : I_p, U_p i') R :=
  Matrix.boolRestriction (Sigma.mk i)

/-- Definitional expansion of `contractionMatrix`. -/
theorem contractionMatrix_def [Semiring R] (i : I_p) :
    (contractionMatrix i : Matrix (U_p i) (Σ i' : I_p, U_p i') R) =
      Matrix.boolRestriction (Sigma.mk i) := by rfl

/-- Applying `contractionMatrix i` extracts the local primary-grid subvector on `p_i`. -/
@[simp] theorem contractionMatrix_mulVec [Fintype I_p] [∀ i, Fintype (U_p i)] [Semiring R]
    (i : I_p) (v : (Σ i' : I_p, U_p i') → R) (k : U_p i) :
    ((contractionMatrix i : Matrix (U_p i) (Σ i' : I_p, U_p i') R) *ᵥ v) k = v ⟨i, k⟩ :=
  Matrix.boolRestriction_mulVec (Sigma.mk i) v k

end Contraction

section ProlongationRestriction

variable {I_p I_c R : Type*} {U_p : I_p → Type*}

/-- Shape vector `p^{p_i}_{c_j}` on primary grid `i` associated with contact interface `j`,
parameterized by an interface-adjacency predicate `adj : I_p → I_c → Prop` (covering both PLMM
where each interface is shared by two primary grids and PNM where an interface may be shared by
more than two primary grids). -/
noncomputable def shapeVector [Fintype I_p] [DecidableEq I_p]
    [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)] [Fintype I_c] [DecidableEq I_c] [CommRing R]
    (A_M : Matrix ((Σ i : I_p, U_p i) ⊕ I_c) ((Σ i : I_p, U_p i) ⊕ I_c) R)
    (adj : I_p → I_c → Prop) [DecidableRel adj] (i : I_p) (j : I_c) : U_p i → R :=
  if adj i j then
    -(((A_M.toBlocks₁₁).blockDiagExtract i)⁻¹ *ᵥ
      ((contractionMatrix i * A_M.toBlocks₁₂) *ᵥ Pi.single j 1))
  else
    0

/-- Definitional expansion of `shapeVector`. -/
theorem shapeVector_def [Fintype I_p] [DecidableEq I_p]
    [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)] [Fintype I_c] [DecidableEq I_c] [CommRing R]
    (A_M : Matrix ((Σ i : I_p, U_p i) ⊕ I_c) ((Σ i : I_p, U_p i) ⊕ I_c) R)
    (adj : I_p → I_c → Prop) [DecidableRel adj] (i : I_p) (j : I_c) :
    shapeVector A_M adj i j =
      if adj i j then
        -(((A_M.toBlocks₁₁).blockDiagExtract i)⁻¹ *ᵥ
          ((contractionMatrix i * A_M.toBlocks₁₂) *ᵥ Pi.single j 1))
      else
        0 := by rfl

/-- Shape matrix `B` assembling all shape vectors `p^{p_i}_{c_j}` across primary grids and contact
interfaces. -/
noncomputable def shapeMatrix [Fintype I_p] [DecidableEq I_p]
    [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)] [Fintype I_c] [DecidableEq I_c] [CommRing R]
    (A_M : Matrix ((Σ i : I_p, U_p i) ⊕ I_c) ((Σ i : I_p, U_p i) ⊕ I_c) R)
    (adj : I_p → I_c → Prop) [DecidableRel adj] :
    Matrix (Σ i : I_p, U_p i) I_c R :=
  Matrix.of fun ⟨i, k⟩ j ↦ shapeVector A_M adj i j k

/-- Definitional expansion of `shapeMatrix`. -/
theorem shapeMatrix_def [Fintype I_p] [DecidableEq I_p]
    [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)] [Fintype I_c] [DecidableEq I_c] [CommRing R]
    (A_M : Matrix ((Σ i : I_p, U_p i) ⊕ I_c) ((Σ i : I_p, U_p i) ⊕ I_c) R)
    (adj : I_p → I_c → Prop) [DecidableRel adj] :
    shapeMatrix A_M adj = Matrix.of fun ⟨i, k⟩ j ↦ shapeVector A_M adj i j k := by rfl

@[simp] theorem shapeMatrix_apply [Fintype I_p] [DecidableEq I_p]
    [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)] [Fintype I_c] [DecidableEq I_c] [CommRing R]
    (A_M : Matrix ((Σ i : I_p, U_p i) ⊕ I_c) ((Σ i : I_p, U_p i) ⊕ I_c) R)
    (adj : I_p → I_c → Prop) [DecidableRel adj] (i : I_p) (k : U_p i) (j : I_c) :
    shapeMatrix A_M adj ⟨i, k⟩ j = shapeVector A_M adj i j k := by rfl

/-- Entries of the shape matrix `B` vanish outside the interface adjacency relation `adj`. -/
theorem shapeMatrix_eq_zero_of_not_adj [Fintype I_p] [DecidableEq I_p]
    [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)] [Fintype I_c] [DecidableEq I_c] [CommRing R]
    {A_M : Matrix ((Σ i : I_p, U_p i) ⊕ I_c) ((Σ i : I_p, U_p i) ⊕ I_c) R}
    {adj : I_p → I_c → Prop} [DecidableRel adj] {i : I_p} {k : U_p i} {j : I_c} (h : ¬ adj i j) :
    shapeMatrix A_M adj ⟨i, k⟩ j = 0 := by simp [shapeMatrix_apply, shapeVector_def, h]

/-- For each contact interface `j`, the number of primary grids `i` carrying at least one nonzero
entry in column `j` of the shape matrix `B` is at most the number of primary grids adjacent to
`j`. -/
theorem card_active_primaryGrids_shapeMatrix_le [Fintype I_p] [DecidableEq I_p]
    [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)] [Fintype I_c] [DecidableEq I_c]
    [CommRing R] [DecidableEq R]
    (A_M : Matrix ((Σ i : I_p, U_p i) ⊕ I_c) ((Σ i : I_p, U_p i) ⊕ I_c) R)
    (adj : I_p → I_c → Prop) [DecidableRel adj] (j : I_c) :
    (Finset.univ.filter fun i : I_p ↦ ∃ k : U_p i, shapeMatrix A_M adj ⟨i, k⟩ j ≠ 0).card ≤
      (Finset.univ.filter fun i : I_p ↦ adj i j).card := by
  refine Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
  rcases (Finset.mem_filter.mp hi).2 with ⟨k, hk⟩
  exact not_not.mp fun hnot ↦ hk (shapeMatrix_eq_zero_of_not_adj hnot)

/-- Correction vector `c^{p_i} = (\bar{A}^{p_i}_{p_i})⁻¹ b_B^{p_i}` on primary grid `i`. -/
noncomputable def correctionVector [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)] [CommRing R]
    (A_M : Matrix ((Σ i : I_p, U_p i) ⊕ I_c) ((Σ i : I_p, U_p i) ⊕ I_c) R)
    (b_B : ∀ i : I_p, U_p i → R) (i : I_p) : U_p i → R :=
  ((A_M.toBlocks₁₁).blockDiagExtract i)⁻¹ *ᵥ b_B i

/-- Definitional expansion of `correctionVector`. -/
theorem correctionVector_def [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)] [CommRing R]
    (A_M : Matrix ((Σ i : I_p, U_p i) ⊕ I_c) ((Σ i : I_p, U_p i) ⊕ I_c) R)
    (b_B : ∀ i : I_p, U_p i → R) (i : I_p) :
    correctionVector A_M b_B i = ((A_M.toBlocks₁₁).blockDiagExtract i)⁻¹ *ᵥ b_B i := by rfl

/-- Block-diagonal correction matrix `C = blockDiag(c^{p_1}, ..., c^{p_n})`. -/
noncomputable def correctionMatrix [DecidableEq I_p]
    [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)] [CommRing R]
    (A_M : Matrix ((Σ i : I_p, U_p i) ⊕ I_c) ((Σ i : I_p, U_p i) ⊕ I_c) R)
    (b_B : ∀ i : I_p, U_p i → R) :
    Matrix (Σ i : I_p, U_p i) I_p R :=
  Matrix.of fun ⟨i, k⟩ i' ↦ if i = i' then correctionVector A_M b_B i k else 0

/-- Definitional expansion of `correctionMatrix`. -/
theorem correctionMatrix_def [DecidableEq I_p]
    [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)] [CommRing R]
    (A_M : Matrix ((Σ i : I_p, U_p i) ⊕ I_c) ((Σ i : I_p, U_p i) ⊕ I_c) R)
    (b_B : ∀ i : I_p, U_p i → R) :
    correctionMatrix A_M b_B =
      Matrix.of fun ⟨i, k⟩ i' ↦ if i = i' then correctionVector A_M b_B i k else 0 := by rfl

@[simp] theorem correctionMatrix_apply [DecidableEq I_p]
    [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)] [CommRing R]
    (A_M : Matrix ((Σ i : I_p, U_p i) ⊕ I_c) ((Σ i : I_p, U_p i) ⊕ I_c) R)
    (b_B : ∀ i : I_p, U_p i → R) (i i' : I_p) (k : U_p i) :
    correctionMatrix A_M b_B ⟨i, k⟩ i' = if i = i' then correctionVector A_M b_B i k else 0 := by
  rfl

/-- Prolongation matrix `P = [[B, C], [I, 0]]` mapping coarse interface pressures `x^o` and
auxiliary primary-grid unknowns `y^o` to the reduced unknowns `x_M = (x^p, x^o)`. -/
noncomputable def prolongationP [Fintype I_p] [DecidableEq I_p]
    [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)] [Fintype I_c] [DecidableEq I_c] [CommRing R]
    (A_M : Matrix ((Σ i : I_p, U_p i) ⊕ I_c) ((Σ i : I_p, U_p i) ⊕ I_c) R)
    (adj : I_p → I_c → Prop) [DecidableRel adj] (b_B : ∀ i : I_p, U_p i → R) :
    Matrix ((Σ i : I_p, U_p i) ⊕ I_c) (I_c ⊕ I_p) R :=
  Matrix.fromBlocks (shapeMatrix A_M adj) (correctionMatrix A_M b_B) 1 0

/-- Definitional expansion of `prolongationP`. -/
theorem prolongationP_def [Fintype I_p] [DecidableEq I_p]
    [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)] [Fintype I_c] [DecidableEq I_c] [CommRing R]
    (A_M : Matrix ((Σ i : I_p, U_p i) ⊕ I_c) ((Σ i : I_p, U_p i) ⊕ I_c) R)
    (adj : I_p → I_c → Prop) [DecidableRel adj] (b_B : ∀ i : I_p, U_p i → R) :
    prolongationP A_M adj b_B =
      Matrix.fromBlocks (shapeMatrix A_M adj) (correctionMatrix A_M b_B) 1 0 := by rfl

/-- Entrywise nonzero sparsity-pattern indicator `\Pi(M)` with `(\Pi M) i j = 1` if `M i j ≠ 0`
and `0` otherwise. -/
noncomputable def sparsityPattern {m n : Type*} [Zero R] [One R] (M : Matrix m n R) :
    Matrix m n R := by
  classical
  exact Matrix.of fun i j ↦ if M i j ≠ 0 then 1 else 0

/-- Definitional expansion of `sparsityPattern`. -/
theorem sparsityPattern_def {m n : Type*} [Zero R] [One R] (M : Matrix m n R) :
    sparsityPattern M = by
      classical
      exact Matrix.of fun i j ↦ if M i j ≠ 0 then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `sparsityPattern` at a nonzero entry. -/
@[simp] theorem sparsityPattern_apply_of_ne_zero {m n : Type*} [Zero R] [One R]
    {M : Matrix m n R} {i : m} {j : n} (h : M i j ≠ 0) :
    sparsityPattern M i j = 1 := by
  classical
  change (if M i j ≠ 0 then (1 : R) else 0) = 1
  simp [h]

/-- Entrywise evaluation of `sparsityPattern` at a zero entry. -/
@[simp] theorem sparsityPattern_apply_of_eq_zero {m n : Type*} [Zero R] [One R]
    {M : Matrix m n R} {i : m} {j : n} (h : M i j = 0) :
    sparsityPattern M i j = 0 := by
  classical
  change (if M i j ≠ 0 then (1 : R) else 0) = 0
  simp [h]

/-- Entrywise evaluation of `sparsityPattern` when equality on `R` is decidable. -/
theorem sparsityPattern_apply {m n : Type*} [Zero R] [One R] [DecidableEq R]
    (M : Matrix m n R) (i : m) (j : n) :
    sparsityPattern M i j = if M i j ≠ 0 then 1 else 0 := by
  by_cases h : M i j = 0
  · simp [h]
  · simp [h]

/-- Non-Galerkin restriction matrix `R = [[0, I], [\Pi(Cᵀ), 0]]` imposing weak integrated mass
conservation on contact interfaces and primary grids. -/
noncomputable def restrictionR [DecidableEq I_p]
    [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)] [DecidableEq I_c] [CommRing R]
    (A_M : Matrix ((Σ i : I_p, U_p i) ⊕ I_c) ((Σ i : I_p, U_p i) ⊕ I_c) R)
    (b_B : ∀ i : I_p, U_p i → R) :
    Matrix (I_c ⊕ I_p) ((Σ i : I_p, U_p i) ⊕ I_c) R :=
  Matrix.fromBlocks 0 1 (sparsityPattern (correctionMatrix A_M b_B)ᵀ) 0

/-- Definitional expansion of `restrictionR`. -/
theorem restrictionR_def [DecidableEq I_p]
    [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)] [DecidableEq I_c] [CommRing R]
    (A_M : Matrix ((Σ i : I_p, U_p i) ⊕ I_c) ((Σ i : I_p, U_p i) ⊕ I_c) R)
    (b_B : ∀ i : I_p, U_p i → R) :
    restrictionR A_M b_B =
      Matrix.fromBlocks 0 1 (sparsityPattern (correctionMatrix A_M b_B)ᵀ) 0 := by rfl

/-- Left-multiplying by `restrictionR` leaves the contact-interface components unchanged. -/
@[simp] theorem restrictionR_mulVec_inl [Fintype I_p] [DecidableEq I_p]
    [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)] [Fintype I_c] [DecidableEq I_c] [CommRing R]
    (A_M : Matrix ((Σ i : I_p, U_p i) ⊕ I_c) ((Σ i : I_p, U_p i) ⊕ I_c) R)
    (b_B : ∀ i : I_p, U_p i → R)
    (v : ((Σ i : I_p, U_p i) ⊕ I_c) → R) (j : I_c) :
    (restrictionR A_M b_B *ᵥ v) (Sum.inl j) = v (Sum.inr j) := by
  rw [restrictionR_def, fromBlocks_mulVec]
  simp

/-- Left-multiplying by `restrictionR` restricts each primary-grid component `i` to the sum over
`U_p i` weighted by the nonzero sparsity indicator of `correctionVector A_M b_B i`. -/
theorem restrictionR_mulVec_inr [Fintype I_p] [DecidableEq I_p]
    [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)] [Fintype I_c] [DecidableEq I_c]
    [CommRing R] [DecidableEq R]
    (A_M : Matrix ((Σ i : I_p, U_p i) ⊕ I_c) ((Σ i : I_p, U_p i) ⊕ I_c) R)
    (b_B : ∀ i : I_p, U_p i → R)
    (v : ((Σ i : I_p, U_p i) ⊕ I_c) → R) (i : I_p) :
    (restrictionR A_M b_B *ᵥ v) (Sum.inr i) =
      ∑ k : U_p i, (if correctionVector A_M b_B i k ≠ 0 then 1 else 0) * v (Sum.inl ⟨i, k⟩) := by
  rw [restrictionR_def, fromBlocks_mulVec]
  simp only [Sum.elim_inr, zero_mulVec, add_zero, mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [sparsityPattern_apply, transpose_apply]
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [transpose_apply, hi']
  · intro h; exact (h (Finset.mem_univ i)).elim

end ProlongationRestriction

section CoarseBlockStructure

variable {I_p I_c FIdx R : Type*}
  {U_p : I_p → Type*} {U_c : I_c → Type*}
  [Fintype I_p] [DecidableEq I_p] [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)]
  [Fintype I_c] [DecidableEq I_c] [∀ j, Fintype (U_c j)] [∀ j, DecidableEq (U_c j)]
  [Fintype FIdx]

/-- When the primary-interface coupling block respects `adj` (vanishing off adjacent pairs) and
each local primary-grid matrix `\bar{A}^{p_i}_{p_i}` is invertible, the shape matrix `B` satisfies
the exact local equilibrium `\bar{A}^p_p * B + \bar{A}^p_c = 0`. -/
theorem primaryBlockLump_mul_shapeMatrix_add_eq_zero [CommRing R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R)
    (adj : I_p → I_c → Prop) [DecidableRel adj]
    (hadj : ∀ i j k, ¬ adj i j → (reducedMatrix A).toBlocks₁₂ ⟨i, k⟩ j = 0)
    (hloc : ∀ i : I_p, IsUnit (primaryLocalBlock (reduceStep1PC A).toBlocks₁₁ i)) :
    (reducedMatrix A).toBlocks₁₁ * shapeMatrix (reducedMatrix A) adj +
      (reducedMatrix A).toBlocks₁₂ = 0 := by
  have hblk : ∀ i : I_p,
      ((reducedMatrix A).toBlocks₁₁).blockDiagExtract i =
        primaryLocalBlock (reduceStep1PC A).toBlocks₁₁ i := fun i ↦ by
    rw [reducedMatrix_toBlocks₁₁, primaryBlockLump_blockDiagExtract]
  ext ⟨i, k⟩ j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, reducedMatrix_toBlocks₁₁,
    Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp only [primaryBlockLump_def, Matrix.blockDiagonal'_apply, ↓reduceDIte, cast_eq,
      shapeMatrix_apply, shapeVector_def, hblk]
    by_cases h : adj i j
    · simp only [h, ↓reduceIte, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      have hdet : IsUnit (primaryLocalBlock (reduceStep1PC A).toBlocks₁₁ i).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (hloc i)
      have hmv : (primaryLocalBlock (reduceStep1PC A).toBlocks₁₁ i *ᵥ
          ((primaryLocalBlock (reduceStep1PC A).toBlocks₁₁ i)⁻¹ *ᵥ
            ((contractionMatrix i * (reducedMatrix A).toBlocks₁₂) *ᵥ Pi.single j 1))) k =
          (reducedMatrix A).toBlocks₁₂ ⟨i, k⟩ j := by
        rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec,
          ← mulVec_mulVec, contractionMatrix_mulVec, mulVec_single]
        simp
      have hsum : ∑ l : U_p i,
          primaryLocalBlock (reduceStep1PC A).toBlocks₁₁ i k l *
            ((primaryLocalBlock (reduceStep1PC A).toBlocks₁₁ i)⁻¹ *ᵥ
              ((contractionMatrix i * (reducedMatrix A).toBlocks₁₂) *ᵥ Pi.single j 1)) l =
          (reducedMatrix A).toBlocks₁₂ ⟨i, k⟩ j := by
        simpa [mulVec, dotProduct] using hmv
      rw [hsum, neg_add_cancel]
    · simp only [h, ↓reduceIte, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
      exact hadj i j k h
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [primaryBlockLump_def, Matrix.blockDiagonal'_apply, Ne.symm hi']
  · intro h; exact (h (Finset.mem_univ i)).elim

/-- **Block-upper-triangular Schur-complement structure of `A^o = R A_M P`**: when primary-interface
coupling respects `adj` and every local primary block `\bar{A}^{p_i}_{p_i}` is invertible, the
`(2,1)` block of `R A_M P` vanishes and the `(1,1)` block equals the exact reduced Schur complement
`\bar{A}^c_c + \bar{A}^c_p B`. -/
theorem restrictionR_mul_reducedMatrix_mul_prolongationP [CommRing R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R)
    (adj : I_p → I_c → Prop) [DecidableRel adj] (b_B : ∀ i : I_p, U_p i → R)
    (hadj : ∀ i j k, ¬ adj i j → (reducedMatrix A).toBlocks₁₂ ⟨i, k⟩ j = 0)
    (hloc : ∀ i : I_p, IsUnit (primaryLocalBlock (reduceStep1PC A).toBlocks₁₁ i)) :
    let A_M := reducedMatrix A
    let B := shapeMatrix A_M adj
    let C := correctionMatrix A_M b_B
    restrictionR A_M b_B * A_M * prolongationP A_M adj b_B =
      Matrix.fromBlocks
        (A_M.toBlocks₂₁ * B + A_M.toBlocks₂₂)
        (A_M.toBlocks₂₁ * C)
        0
        (sparsityPattern Cᵀ * (A_M.toBlocks₁₁ * C)) := by
  intro A_M B C
  have h11 : A_M.toBlocks₁₁ * B + A_M.toBlocks₁₂ = 0 :=
    primaryBlockLump_mul_shapeMatrix_add_eq_zero A adj hadj hloc
  have hAM : A_M =
      Matrix.fromBlocks A_M.toBlocks₁₁ A_M.toBlocks₁₂ A_M.toBlocks₂₁ A_M.toBlocks₂₂ :=
    (fromBlocks_toBlocks A_M).symm
  rw [restrictionR_def, prolongationP_def]
  conv_lhs => arg 1; arg 2; rw [hAM]
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  have h21 : sparsityPattern Cᵀ * A_M.toBlocks₁₁ * B + sparsityPattern Cᵀ * A_M.toBlocks₁₂ = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_add, h11, Matrix.mul_zero]
  rw [h21, Matrix.mul_assoc]

/-- When each local primary-grid matrix `\bar{A}^{p_i}_{p_i}` is invertible, multiplying
`\bar{A}^p_p` on the right by the correction matrix `C` recovers the block-diagonal right-hand side
`b_B^{p_i}` (`\bar{A}^p_p C = blockDiag(b_B^{p_1}, ..., b_B^{p_n})`). -/
theorem primaryBlockLump_mul_correctionMatrix [CommRing R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R)
    (b_B : ∀ i : I_p, U_p i → R)
    (hloc : ∀ i : I_p, IsUnit (primaryLocalBlock (reduceStep1PC A).toBlocks₁₁ i)) :
    let A_M := reducedMatrix A
    A_M.toBlocks₁₁ * correctionMatrix A_M b_B =
      Matrix.of fun ⟨i, k⟩ (i' : I_p) ↦ if i = i' then b_B i k else 0 := by
  intro A_M
  ext ⟨i, k⟩ i'
  rw [Matrix.mul_apply, Matrix.of_apply, reducedMatrix_toBlocks₁₁, Fintype.sum_sigma]
  refine (Finset.sum_eq_single i
    (fun j _ hj ↦ Finset.sum_eq_zero fun l _ ↦ by
      simp [primaryBlockLump_def, Matrix.blockDiagonal'_apply, Ne.symm hj])
    (fun h ↦ (h (Finset.mem_univ i)).elim)).trans ?_
  simp only [primaryBlockLump_def, Matrix.blockDiagonal'_apply, ↓reduceDIte, cast_eq,
    correctionMatrix_apply]
  by_cases hii' : i = i'
  · subst hii'
    simp only [↓reduceIte, correctionVector_def]
    rw [show (A_M.toBlocks₁₁).blockDiagExtract i =
        primaryLocalBlock (reduceStep1PC A).toBlocks₁₁ i from by
      dsimp only [A_M]; rw [reducedMatrix_toBlocks₁₁, primaryBlockLump_blockDiagExtract]]
    simpa [mulVec, dotProduct] using congr_fun (by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hloc i)),
        one_mulVec] :
      primaryLocalBlock (reduceStep1PC A).toBlocks₁₁ i *ᵥ
        ((primaryLocalBlock (reduceStep1PC A).toBlocks₁₁ i)⁻¹ *ᵥ b_B i) = b_B i) k
  · simp [hii']

/-- Exact diagonal evaluation of the `(2,2)` block of `A^o = R A_M P`:
`(R A_M P)_{22} = diag_i (∑_k 1_{c^{p_i}_k ≠ 0} b_B^{p_i}_k)`. -/
theorem restrictionR_mul_reducedMatrix_mul_prolongationP_blocks₂₂ [CommRing R] [DecidableEq R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R)
    (adj : I_p → I_c → Prop) [DecidableRel adj] (b_B : ∀ i : I_p, U_p i → R)
    (hadj : ∀ i j k, ¬ adj i j → (reducedMatrix A).toBlocks₁₂ ⟨i, k⟩ j = 0)
    (hloc : ∀ i : I_p, IsUnit (primaryLocalBlock (reduceStep1PC A).toBlocks₁₁ i)) :
    let A_M := reducedMatrix A
    (restrictionR A_M b_B * A_M * prolongationP A_M adj b_B).toBlocks₂₂ =
      Matrix.diagonal fun i : I_p ↦
        ∑ k : U_p i, (if correctionVector A_M b_B i k ≠ 0 then (1 : R) else 0) * b_B i k := by
  intro A_M
  have hprod := restrictionR_mul_reducedMatrix_mul_prolongationP A adj b_B hadj hloc
  have hmul := primaryBlockLump_mul_correctionMatrix A b_B hloc
  dsimp only at hprod hmul
  rw [show (restrictionR A_M b_B * A_M * prolongationP A_M adj b_B).toBlocks₂₂ =
      sparsityPattern (correctionMatrix A_M b_B)ᵀ * (A_M.toBlocks₁₁ * correctionMatrix A_M b_B)
    from by rw [hprod]; rfl, hmul]
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply, Fintype.sum_sigma]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    exact (Finset.sum_eq_single i
      (fun i' _ hi' ↦ Finset.sum_eq_zero fun k _ ↦ by simp [transpose_apply, hi'])
      (fun h ↦ (h (Finset.mem_univ i)).elim)).trans
      (Finset.sum_congr rfl fun k _ ↦ by simp [sparsityPattern_apply, transpose_apply])
  · simp only [hij, ↓reduceIte]
    exact Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun k _ ↦ by
      by_cases hi' : i' = j <;> simp [transpose_apply, *, Ne.symm hij]

/-- Exact Schur-complement evaluation of the `(1,1)` block of `A^o = R A_M P`:
`(R A_M P)_{11} = \bar{A}^c_c - \bar{A}^c_p (\bar{A}^p_p)⁻¹ \bar{A}^p_c`. -/
theorem restrictionR_mul_reducedMatrix_mul_prolongationP_blocks₁₁ [CommRing R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R)
    (adj : I_p → I_c → Prop) [DecidableRel adj] (b_B : ∀ i : I_p, U_p i → R)
    (hadj : ∀ i j k, ¬ adj i j → (reducedMatrix A).toBlocks₁₂ ⟨i, k⟩ j = 0)
    (hloc : ∀ i : I_p, IsUnit (primaryLocalBlock (reduceStep1PC A).toBlocks₁₁ i)) :
    let A_M := reducedMatrix A
    (restrictionR A_M b_B * A_M * prolongationP A_M adj b_B).toBlocks₁₁ =
      A_M.toBlocks₂₂ - A_M.toBlocks₂₁ * A_M.toBlocks₁₁⁻¹ * A_M.toBlocks₁₂ := by
  intro A_M
  have hprod := restrictionR_mul_reducedMatrix_mul_prolongationP A adj b_B hadj hloc
  dsimp only at hprod
  have h11 : (restrictionR A_M b_B * A_M * prolongationP A_M adj b_B).toBlocks₁₁ =
      A_M.toBlocks₂₁ * shapeMatrix A_M adj + A_M.toBlocks₂₂ := by
    rw [hprod]
    rfl
  have heq : A_M.toBlocks₁₁ * shapeMatrix A_M adj + A_M.toBlocks₁₂ = 0 :=
    primaryBlockLump_mul_shapeMatrix_add_eq_zero A adj hadj hloc
  have hunit11 : IsUnit A_M.toBlocks₁₁ := by
    dsimp only [A_M]
    rw [reducedMatrix_toBlocks₁₁, isUnit_primaryBlockLump_iff]
    exact hloc
  have hdet11 : IsUnit A_M.toBlocks₁₁.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit11
  have hB : shapeMatrix A_M adj = -(A_M.toBlocks₁₁⁻¹ * A_M.toBlocks₁₂) := by
    calc shapeMatrix A_M adj
        = (A_M.toBlocks₁₁⁻¹ * A_M.toBlocks₁₁) * shapeMatrix A_M adj := by
          rw [Matrix.nonsing_inv_mul _ hdet11, Matrix.one_mul]
      _ = A_M.toBlocks₁₁⁻¹ * (A_M.toBlocks₁₁ * shapeMatrix A_M adj) := by
          rw [Matrix.mul_assoc]
      _ = A_M.toBlocks₁₁⁻¹ * (-A_M.toBlocks₁₂) := by
          rw [eq_neg_of_add_eq_zero_left heq]
      _ = -(A_M.toBlocks₁₁⁻¹ * A_M.toBlocks₁₂) := Matrix.mul_neg _ _
  rw [h11, hB, Matrix.mul_neg, ← Matrix.mul_assoc, add_comm, ← sub_eq_add_neg]

/-- **Invertibility characterization of the reduced coarse matrix `A^o = R A_M P`**:
`R A_M P` is invertible if and only if both the Schur complement
`\bar{A}^c_c - \bar{A}^c_p (\bar{A}^p_p)⁻¹ \bar{A}^p_c` is invertible and every primary-grid
correction weight `∑_k 1_{c^{p_i}_k ≠ 0} b_B^{p_i}_k` is a unit. -/
theorem isUnit_restrictionR_mul_reducedMatrix_mul_prolongationP_iff [CommRing R] [DecidableEq R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R)
    (adj : I_p → I_c → Prop) [DecidableRel adj] (b_B : ∀ i : I_p, U_p i → R)
    (hadj : ∀ i j k, ¬ adj i j → (reducedMatrix A).toBlocks₁₂ ⟨i, k⟩ j = 0)
    (hloc : ∀ i : I_p, IsUnit (primaryLocalBlock (reduceStep1PC A).toBlocks₁₁ i)) :
    let A_M := reducedMatrix A
    IsUnit (restrictionR A_M b_B * A_M * prolongationP A_M adj b_B) ↔
      IsUnit (A_M.toBlocks₂₂ - A_M.toBlocks₂₁ * A_M.toBlocks₁₁⁻¹ * A_M.toBlocks₁₂) ∧
        ∀ i : I_p,
          IsUnit (∑ k : U_p i,
            (if correctionVector A_M b_B i k ≠ 0 then (1 : R) else 0) * b_B i k) := by
  intro A_M
  have hprod := restrictionR_mul_reducedMatrix_mul_prolongationP A adj b_B hadj hloc
  have h11 := restrictionR_mul_reducedMatrix_mul_prolongationP_blocks₁₁ A adj b_B hadj hloc
  have h22 := restrictionR_mul_reducedMatrix_mul_prolongationP_blocks₂₂ A adj b_B hadj hloc
  dsimp only at hprod h11 h22
  have h11' : A_M.toBlocks₂₁ * shapeMatrix A_M adj + A_M.toBlocks₂₂ =
      A_M.toBlocks₂₂ - A_M.toBlocks₂₁ * A_M.toBlocks₁₁⁻¹ * A_M.toBlocks₁₂ := by
    rw [← h11, hprod]
    rfl
  have h22' : sparsityPattern (correctionMatrix A_M b_B)ᵀ *
        (A_M.toBlocks₁₁ * correctionMatrix A_M b_B) =
      Matrix.diagonal fun i : I_p ↦
        ∑ k : U_p i, (if correctionVector A_M b_B i k ≠ 0 then (1 : R) else 0) * b_B i k := by
    rw [← h22, hprod]
    rfl
  have hM : restrictionR A_M b_B * A_M * prolongationP A_M adj b_B =
      Matrix.fromBlocks
        (A_M.toBlocks₂₂ - A_M.toBlocks₂₁ * A_M.toBlocks₁₁⁻¹ * A_M.toBlocks₁₂)
        (A_M.toBlocks₂₁ * correctionMatrix A_M b_B)
        0
        (Matrix.diagonal fun i : I_p ↦
          ∑ k : U_p i,
            (if correctionVector A_M b_B i k ≠ 0 then (1 : R) else 0) * b_B i k) := by
    rw [hprod, h11', h22']
  rw [Matrix.isUnit_iff_isUnit_det, hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal,
    IsUnit.mul_iff, Matrix.isUnit_iff_isUnit_det, IsUnit.prod_iff]
  simp only [Finset.mem_univ, forall_true_left]

end CoarseBlockStructure

/-! ### 2. Effective Operators `\hat{P}`, `\hat{R}`, `\check{A}` and Compact Representation -/

section EffectiveOperators

variable {Fine I_p I_c FIdx R : Type*}
  {U_p : I_p → Type*} {U_c : I_c → Type*}

/-- Effective prolongation matrix `\hat{P} = W Q_full P`. -/
noncomputable def effectiveProlongation
    [Fintype I_p] [DecidableEq I_p] [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)]
    [Fintype I_c] [∀ j, Fintype (U_c j)] [Fintype FIdx] [Semiring R]
    (W : Matrix Fine (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R)
    (P : Matrix ((Σ i : I_p, U_p i) ⊕ I_c) (I_c ⊕ I_p) R) :
    Matrix Fine (I_c ⊕ I_p) R :=
  W * reductionQFull (I_p := I_p) (I_c := I_c) (U_p := U_p) (U_c := U_c) (FIdx := FIdx) * P

/-- Definitional expansion of `effectiveProlongation`. -/
theorem effectiveProlongation_def
    [Fintype I_p] [DecidableEq I_p] [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)]
    [Fintype I_c] [∀ j, Fintype (U_c j)] [Fintype FIdx] [Semiring R]
    (W : Matrix Fine (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R)
    (P : Matrix ((Σ i : I_p, U_p i) ⊕ I_c) (I_c ⊕ I_p) R) :
    effectiveProlongation W P =
      W * reductionQFull (I_p := I_p) (I_c := I_c) (U_p := U_p) (U_c := U_c) (FIdx := FIdx) * P :=
  by rfl

/-- Effective restriction matrix `\hat{R} = R Q_fullᵀ Wᵀ`. -/
noncomputable def effectiveRestriction
    [Fintype I_p] [DecidableEq I_p] [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)]
    [Fintype I_c] [∀ j, Fintype (U_c j)] [Fintype FIdx] [Semiring R]
    (W : Matrix Fine (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R)
    (R_mat : Matrix (I_c ⊕ I_p) ((Σ i : I_p, U_p i) ⊕ I_c) R) :
    Matrix (I_c ⊕ I_p) Fine R :=
  R_mat * (reductionQFull (I_p := I_p) (I_c := I_c) (U_p := U_p) (U_c := U_c) (FIdx := FIdx))ᵀ * Wᵀ

/-- Definitional expansion of `effectiveRestriction`. -/
theorem effectiveRestriction_def
    [Fintype I_p] [DecidableEq I_p] [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)]
    [Fintype I_c] [∀ j, Fintype (U_c j)] [Fintype FIdx] [Semiring R]
    (W : Matrix Fine (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R)
    (R_mat : Matrix (I_c ⊕ I_p) ((Σ i : I_p, U_p i) ⊕ I_c) R) :
    effectiveRestriction W R_mat =
      R_mat *
        (reductionQFull (I_p := I_p) (I_c := I_c) (U_p := U_p) (U_c := U_c) (FIdx := FIdx))ᵀ *
        Wᵀ := by rfl

/-- Transformed fine-scale operator `\check{A} = W \mathcal{C}(Wᵀ \hat{A} W) Wᵀ`. -/
def transformedMatrix
    [Fintype Fine] [Fintype I_p] [DecidableEq I_p] [∀ i, Fintype (U_p i)]
    [∀ i, DecidableEq (U_p i)] [Fintype I_c] [DecidableEq I_c] [∀ j, Fintype (U_c j)]
    [∀ j, DecidableEq (U_c j)] [Fintype FIdx] [CommSemiring R]
    (W : Matrix Fine (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R)
    (A_hat : Matrix Fine Fine R) : Matrix Fine Fine R :=
  W * colSumClosureOp (Wᵀ * A_hat * W) * Wᵀ

/-- Definitional expansion of `transformedMatrix`. -/
theorem transformedMatrix_def
    [Fintype Fine] [Fintype I_p] [DecidableEq I_p] [∀ i, Fintype (U_p i)]
    [∀ i, DecidableEq (U_p i)] [Fintype I_c] [DecidableEq I_c] [∀ j, Fintype (U_c j)]
    [∀ j, DecidableEq (U_c j)] [Fintype FIdx] [CommSemiring R]
    (W : Matrix Fine (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R)
    (A_hat : Matrix Fine Fine R) :
    transformedMatrix W A_hat = W * colSumClosureOp (Wᵀ * A_hat * W) * Wᵀ := by rfl

/-- **Consistency of the compact representation**: when `Wᵀ * W = 1`, the effective coarse matrix
`\hat{R} \check{A} \hat{P}` equals the reduced coarse matrix `A^o = R A_M P`. -/
theorem effective_coarse_eq_reduced_coarse
    [Fintype Fine] [Fintype I_p] [DecidableEq I_p] [∀ i, Fintype (U_p i)]
    [∀ i, DecidableEq (U_p i)] [Fintype I_c] [DecidableEq I_c] [∀ j, Fintype (U_c j)]
    [∀ j, DecidableEq (U_c j)] [Fintype FIdx] [DecidableEq FIdx] [CommSemiring R]
    {W : Matrix Fine (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R}
    (hWtW : Wᵀ * W = 1)
    (A_hat : Matrix Fine Fine R)
    (P : Matrix ((Σ i : I_p, U_p i) ⊕ I_c) (I_c ⊕ I_p) R)
    (R_mat : Matrix (I_c ⊕ I_p) ((Σ i : I_p, U_p i) ⊕ I_c) R) :
    Matrix.amgCoarseMatrix (effectiveRestriction W R_mat) (transformedMatrix W A_hat)
        (effectiveProlongation W P) =
      R_mat * reducedMatrix (Wᵀ * A_hat * W) * P := by
  let Qf : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      ((Σ i : I_p, U_p i) ⊕ I_c) R := reductionQFull
  rw [Matrix.amgCoarseMatrix_def, effectiveRestriction_def, transformedMatrix_def,
    effectiveProlongation_def]
  change (R_mat * Qfᵀ * Wᵀ) * (W * colSumClosureOp (Wᵀ * A_hat * W) * Wᵀ) * (W * Qf * P) =
    R_mat * reducedMatrix (Wᵀ * A_hat * W) * P
  calc (R_mat * Qfᵀ * Wᵀ) * (W * colSumClosureOp (Wᵀ * A_hat * W) * Wᵀ) * (W * Qf * P)
      = R_mat * Qfᵀ * (Wᵀ * W) * colSumClosureOp (Wᵀ * A_hat * W) * (Wᵀ * W) * Qf * P := by
        simp only [Matrix.mul_assoc]
    _ = R_mat * (Qfᵀ * colSumClosureOp (Wᵀ * A_hat * W) * Qf) * P := by
        rw [hWtW, Matrix.mul_one, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = R_mat * reducedMatrix (Wᵀ * A_hat * W) * P := by
        rw [reductionQFull_transpose_mul_colSumClosureOp_mul]

end EffectiveOperators

/-! ### 3. General Projection Characterization (Proposition `prp:project` & Remark 1) -/

section ProjectionCriterion

variable {Fine Coarse R : Type*} [Fintype Fine]
  [Fintype Coarse] [DecidableEq Coarse] [CommRing R]

/-- Global preconditioner inverse `M_G⁻¹ = \hat{P} (\hat{R} \check{A} \hat{P})⁻¹ \hat{R}`
expressed directly via `Matrix.amgCoarseCorrection`. -/
noncomputable def globalPrecondInv (R_hat : Matrix Coarse Fine R) (A_check : Matrix Fine Fine R)
    (P_hat : Matrix Fine Coarse R) : Matrix Fine Fine R :=
  Matrix.amgCoarseCorrection R_hat A_check P_hat

/-- Definitional expansion of `globalPrecondInv`. -/
theorem globalPrecondInv_def (R_hat : Matrix Coarse Fine R) (A_check : Matrix Fine Fine R)
    (P_hat : Matrix Fine Coarse R) :
    globalPrecondInv R_hat A_check P_hat = Matrix.amgCoarseCorrection R_hat A_check P_hat := by rfl

/-- Action of the global preconditioner inverse
`M_G⁻¹ = \hat{P} (\hat{R} \check{A} \hat{P})⁻¹ \hat{R}` on a fine-scale vector `\hat{b}` when
`Wᵀ * W = 1`: `M_G⁻¹ \hat{b} = W Q_full P (R A_M P)⁻¹ R Q_fullᵀ Wᵀ \hat{b}`. -/
theorem globalPrecondInv_effective_mulVec {I_p I_c FIdx : Type*}
    {U_p : I_p → Type*} {U_c : I_c → Type*} [Fintype I_p] [DecidableEq I_p]
    [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)] [Fintype I_c] [DecidableEq I_c]
    [∀ j, Fintype (U_c j)] [∀ j, DecidableEq (U_c j)] [Fintype FIdx] [DecidableEq FIdx]
    {W : Matrix Fine (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R}
    (hWtW : Wᵀ * W = 1) (A_hat : Matrix Fine Fine R)
    (P : Matrix ((Σ i : I_p, U_p i) ⊕ I_c) (I_c ⊕ I_p) R)
    (R_mat : Matrix (I_c ⊕ I_p) ((Σ i : I_p, U_p i) ⊕ I_c) R) (b_hat : Fine → R) :
    let R_hat := effectiveRestriction W R_mat
    let P_hat := effectiveProlongation W P
    let A_check := transformedMatrix W A_hat
    let Qf : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      ((Σ i : I_p, U_p i) ⊕ I_c) R := reductionQFull
    globalPrecondInv R_hat A_check P_hat *ᵥ b_hat =
      W *ᵥ (Qf *ᵥ (P *ᵥ ((R_mat * reducedMatrix (Wᵀ * A_hat * W) * P)⁻¹ *ᵥ
        (R_mat *ᵥ (Qfᵀ *ᵥ (Wᵀ *ᵥ b_hat)))))) := by
  intro R_hat P_hat A_check Qf
  rw [globalPrecondInv_def, Matrix.amgCoarseCorrection_def,
    effective_coarse_eq_reduced_coarse hWtW A_hat P R_mat]
  simp only [P_hat, R_hat, effectiveProlongation_def, effectiveRestriction_def, Qf,
    mulVec_mulVec, Matrix.mul_assoc]

/-- **Elliptic / Remark-1 projection property**: when `\check{A} = \hat{A}` and
`\hat{R} \hat{A} \hat{P}` is invertible, the matrix `M_G⁻¹ \hat{A}` is a projection (idempotent). -/
theorem isIdempotent_petrovGalerkin_mul {R_hat : Matrix Coarse Fine R}
    {A_hat : Matrix Fine Fine R} {P_hat : Matrix Fine Coarse R}
    (hAc : IsUnit (Matrix.amgCoarseMatrix R_hat A_hat P_hat)) :
    (globalPrecondInv R_hat A_hat P_hat * A_hat) *
        (globalPrecondInv R_hat A_hat P_hat * A_hat) =
      globalPrecondInv R_hat A_hat P_hat * A_hat := by
  have hdet : IsUnit (Matrix.amgCoarseMatrix R_hat A_hat P_hat).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hAc
  rw [globalPrecondInv_def, Matrix.amgCoarseCorrection_def]
  calc (P_hat * (Matrix.amgCoarseMatrix R_hat A_hat P_hat)⁻¹ * R_hat * A_hat) *
        (P_hat * (Matrix.amgCoarseMatrix R_hat A_hat P_hat)⁻¹ * R_hat * A_hat)
      = P_hat * ((Matrix.amgCoarseMatrix R_hat A_hat P_hat)⁻¹ *
          Matrix.amgCoarseMatrix R_hat A_hat P_hat) *
          (Matrix.amgCoarseMatrix R_hat A_hat P_hat)⁻¹ * R_hat * A_hat := by
        rw [Matrix.amgCoarseMatrix_def]; simp only [Matrix.mul_assoc]
    _ = P_hat * (Matrix.amgCoarseMatrix R_hat A_hat P_hat)⁻¹ * R_hat * A_hat := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- When `\check{A} = \hat{A}` and `\hat{R} \hat{A} \hat{P}` is invertible, the error-propagation
matrix `E_G = I - M_G⁻¹ \hat{A}` is also a projection (idempotent). -/
theorem isIdempotent_errorPropMatrix_petrovGalerkin [DecidableEq Fine]
    {R_hat : Matrix Coarse Fine R} {A_hat : Matrix Fine Fine R} {P_hat : Matrix Fine Coarse R}
    (hAc : IsUnit (Matrix.amgCoarseMatrix R_hat A_hat P_hat)) :
    errorPropMatrix A_hat (globalPrecondInv R_hat A_hat P_hat) *
        errorPropMatrix A_hat (globalPrecondInv R_hat A_hat P_hat) =
      errorPropMatrix A_hat (globalPrecondInv R_hat A_hat P_hat) := by
  have hE : errorPropMatrix A_hat (globalPrecondInv R_hat A_hat P_hat) =
      Matrix.amgErrorPropagation R_hat A_hat P_hat := by
    rw [errorPropMatrix_def, globalPrecondInv_def, Matrix.amgErrorPropagation_def]
  rw [hE]
  exact Matrix.amgErrorPropagation_mul_self hAc

/-- **Exact idempotence defect formula for general `\check{A}`**:
`(M_G⁻¹ \hat{A})^2 - M_G⁻¹ \hat{A} =
 \hat{P} (\hat{R} \check{A} \hat{P})⁻¹ (\hat{R}(\hat{A} - \check{A})\hat{P})
 (\hat{R} \check{A} \hat{P})⁻¹ \hat{R} \hat{A}`. -/
theorem globalPrecondInv_mul_sq_sub {R_hat : Matrix Coarse Fine R}
    {A_hat A_check : Matrix Fine Fine R} {P_hat : Matrix Fine Coarse R}
    (hAc : IsUnit (Matrix.amgCoarseMatrix R_hat A_check P_hat)) :
    let MG_inv := globalPrecondInv R_hat A_check P_hat
    let Ac := Matrix.amgCoarseMatrix R_hat A_check P_hat
    (MG_inv * A_hat) * (MG_inv * A_hat) - MG_inv * A_hat =
      P_hat * Ac⁻¹ * (R_hat * (A_hat - A_check) * P_hat) * Ac⁻¹ * R_hat * A_hat := by
  intro MG_inv Ac
  have hdet : IsUnit Ac.det := (Matrix.isUnit_iff_isUnit_det _).mp hAc
  have hdiff : R_hat * (A_hat - A_check) * P_hat =
      R_hat * A_hat * P_hat - Ac := by
    dsimp only [Ac]
    rw [Matrix.amgCoarseMatrix_def, Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul]
  have h1 : P_hat * Ac⁻¹ * (R_hat * A_hat * P_hat) * Ac⁻¹ * R_hat * A_hat =
      (MG_inv * A_hat) * (MG_inv * A_hat) := by
    simp only [MG_inv, Ac, globalPrecondInv_def, Matrix.amgCoarseCorrection_def, Matrix.mul_assoc]
  have h2 : P_hat * Ac⁻¹ * Ac * Ac⁻¹ * R_hat * A_hat = MG_inv * A_hat := by
    rw [Matrix.mul_assoc P_hat Ac⁻¹ Ac, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
    simp only [MG_inv, Ac, globalPrecondInv_def, Matrix.amgCoarseCorrection_def, Matrix.mul_assoc]
  rw [h1, h2]

/-- **Necessary and sufficient projection criterion**: assuming `\hat{R} \check{A} \hat{P}` is
invertible, `\hat{P}` has full column rank (`Injective P_hat.mulVec`), and `\hat{R} \hat{A}` has
full row rank (`Surjective (R_hat * A_hat).mulVec`), the matrix `M_G⁻¹ \hat{A}` is a projection
if and only if `\hat{R} \check{A} \hat{P} = \hat{R} \hat{A} \hat{P}`. -/
theorem isIdempotent_globalPrecondInv_mul_iff {R_hat : Matrix Coarse Fine R}
    {A_hat A_check : Matrix Fine Fine R} {P_hat : Matrix Fine Coarse R}
    (hAc : IsUnit (Matrix.amgCoarseMatrix R_hat A_check P_hat))
    (hP : Function.Injective P_hat.mulVec)
    (hRA : Function.Surjective (R_hat * A_hat).mulVec) :
    let MG_inv := globalPrecondInv R_hat A_check P_hat
    (MG_inv * A_hat) * (MG_inv * A_hat) = MG_inv * A_hat ↔
      Matrix.amgCoarseMatrix R_hat A_check P_hat = Matrix.amgCoarseMatrix R_hat A_hat P_hat := by
  intro MG_inv
  set Ac := Matrix.amgCoarseMatrix R_hat A_check P_hat with hAc_def
  have hdet : IsUnit Ac.det := (Matrix.isUnit_iff_isUnit_det _).mp hAc
  constructor
  · intro hidem
    have hzero : P_hat * Ac⁻¹ * (R_hat * (A_hat - A_check) * P_hat) * Ac⁻¹ * R_hat * A_hat = 0 := by
      rw [← globalPrecondInv_mul_sq_sub hAc, hidem, sub_self]
    have hD : Ac⁻¹ * (R_hat * (A_hat - A_check) * P_hat) * Ac⁻¹ = 0 := by
      ext i j
      obtain ⟨v, hv⟩ := hRA (Pi.single j 1)
      have hvec : P_hat *ᵥ ((Ac⁻¹ * (R_hat * (A_hat - A_check) * P_hat) * Ac⁻¹) *ᵥ
          ((R_hat * A_hat) *ᵥ v)) = P_hat *ᵥ 0 := by
        rw [mulVec_zero, mulVec_mulVec, mulVec_mulVec]
        have hassoc :
            P_hat * (Ac⁻¹ * (R_hat * (A_hat - A_check) * P_hat) * Ac⁻¹) * (R_hat * A_hat) =
              P_hat * Ac⁻¹ * (R_hat * (A_hat - A_check) * P_hat) * Ac⁻¹ * R_hat * A_hat := by
          simp only [Matrix.mul_assoc]
        rw [hassoc, hzero, zero_mulVec]
      have hinj := congr_fun (hP hvec) i
      rw [hv, mulVec_single] at hinj
      simpa using hinj
    have hdiff0 : R_hat * (A_hat - A_check) * P_hat = 0 := by
      calc R_hat * (A_hat - A_check) * P_hat
          = (Ac * Ac⁻¹) * (R_hat * (A_hat - A_check) * P_hat) * (Ac⁻¹ * Ac) := by
            rw [Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet,
              Matrix.one_mul, Matrix.mul_one]
        _ = Ac * (Ac⁻¹ * (R_hat * (A_hat - A_check) * P_hat) * Ac⁻¹) * Ac := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hD, Matrix.mul_zero, Matrix.zero_mul]
    have hsub : Matrix.amgCoarseMatrix R_hat A_hat P_hat - Ac = 0 := by
      rw [hAc_def, Matrix.amgCoarseMatrix_def, Matrix.amgCoarseMatrix_def, ← Matrix.sub_mul,
        ← Matrix.mul_sub]
      exact hdiff0
    exact (sub_eq_zero.mp hsub).symm
  · intro heq
    have hdiff0 : R_hat * (A_hat - A_check) * P_hat = 0 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.amgCoarseMatrix_def,
        ← Matrix.amgCoarseMatrix_def, ← hAc_def, heq, sub_self]
    have hsub : (MG_inv * A_hat) * (MG_inv * A_hat) - MG_inv * A_hat = 0 := by
      rw [globalPrecondInv_mul_sq_sub hAc, hdiff0]
      simp
    exact sub_eq_zero.mp hsub

/-- **Error-propagation projection criterion**: assuming `\hat{R} \check{A} \hat{P}` is
invertible, `\hat{P}` has full column rank (`Injective P_hat.mulVec`), and `\hat{R} \hat{A}` has
full row rank (`Surjective (R_hat * A_hat).mulVec`), the global error-propagation matrix
`E_G = I - M_G⁻¹ \hat{A}` is a projection if and only if
`\hat{R} \check{A} \hat{P} = \hat{R} \hat{A} \hat{P}`. -/
theorem isIdempotent_errorPropMatrix_globalPrecondInv_iff [DecidableEq Fine]
    {R_hat : Matrix Coarse Fine R} {A_hat A_check : Matrix Fine Fine R}
    {P_hat : Matrix Fine Coarse R}
    (hAc : IsUnit (Matrix.amgCoarseMatrix R_hat A_check P_hat))
    (hP : Function.Injective P_hat.mulVec)
    (hRA : Function.Surjective (R_hat * A_hat).mulVec) :
    let EG := errorPropMatrix A_hat (globalPrecondInv R_hat A_check P_hat)
    EG * EG = EG ↔
      Matrix.amgCoarseMatrix R_hat A_check P_hat = Matrix.amgCoarseMatrix R_hat A_hat P_hat := by
  intro EG
  set X := globalPrecondInv R_hat A_check P_hat * A_hat
  have hEG : EG = 1 - X := errorPropMatrix_def A_hat _
  have hidem : (1 - X) * (1 - X) = 1 - X ↔ X * X = X := by
    constructor
    · intro h
      have hexp : (1 - X) * (1 - X) = 1 - X - X + X * X := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]
        abel
      rw [hexp] at h
      have hsub := congr_arg (fun M ↦ M - (1 - X)) h
      have h0 : X * X - X = 0 := by
        simpa only [sub_self] using
          (show X * X - X = (1 - X - X + X * X) - (1 - X) by abel).trans hsub
      exact sub_eq_zero.mp h0
    · intro h
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, h]
      abel
  rw [hEG, hidem]
  exact isIdempotent_globalPrecondInv_mul_iff hAc hP hRA

end ProjectionCriterion

end Papers.arxiv_2510_22077
