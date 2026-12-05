module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunghyun Lee, "Multispecies totally
   asymmetric simple exclusion process with long-range swap", arXiv:2509.00830 (v1),
   https://arxiv.org/abs/2509.00830v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00830.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Three-Particle Interaction Algebra and Master Equation Reducibility

This module formalizes the two-particle and three-particle master equations, the Kronecker
representation of three-particle interaction operators, the braid, nilpotency, inverse, and
triple-vanishing identities for $\mathbf{B}_i$ and $\mathbf{B}'_i$, and two-particle reducibility
at the two- and three-particle levels from Eunghyun Lee, *Multispecies totally asymmetric simple
exclusion process with long-range swap* (`arXiv:2509.00830v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_00830.word3LeftEquiv`, `Papers.arxiv_2509_00830.word3RightEquiv`:
  equivalences identifying length-3 species words with `(α × α) × α` and `α × (α × α)`, plus
  Kronecker bridges for `matBOp 3 N R` and `matB'Op 3 N R`.
* `Papers.arxiv_2509_00830.threeParticle_braid_matB_matB'`: the three-particle braid identity
  $\mathbf{B}'_1 \mathbf{B}'_2 \mathbf{B}_1 = \mathbf{B}_2 \mathbf{B}'_1 \mathbf{B}'_2$.
* `Papers.arxiv_2509_00830.threeParticle_matB_matB'_nilpotent_sq`,
  `Papers.arxiv_2509_00830.threeParticle_isUnit_one_sub_matB_matB'`,
  `Papers.arxiv_2509_00830.threeParticle_inv_one_sub_matB_matB'`: square-nilpotency of
  $\mathbf{B}_2 \mathbf{B}'_1$, invertibility of $\mathbf{I} - \mathbf{B}_2 \mathbf{B}'_1$, and
  $(\mathbf{I} - \mathbf{B}_2 \mathbf{B}'_1)^{-1} = \mathbf{I} + \mathbf{B}_2 \mathbf{B}'_1$.
* `Papers.arxiv_2509_00830.threeParticle_triple_vanish`: vanishing of the four alternating
  triple products of $\mathbf{B}_1, \mathbf{B}_2, \mathbf{B}'_1, \mathbf{B}'_2$.
* `Papers.arxiv_2509_00830.HasMatrixDerivAt`,
  `Papers.arxiv_2509_00830.twoParticle_reducibility`,
  `Papers.arxiv_2509_00830.threeParticle_reducibility`,
  `Papers.arxiv_2509_00830.threeParticle_reducibility_three_species`: entrywise matrix time
  derivatives and two-particle reducibility for two- and three-particle master equations.

## Source correspondence

* Section 2.3 (`\eqref{931pm810}`, `\eqref{1005pm810}`, `\eqref{350pm811}`, `\eqref{4201000pm726}`,
  `Multispecies_totally_asymmetric_exclusion_process_with_long_range_swap.tex:775-824`):
  `twoParticleFreeODE`, `twoParticleBC`, `twoParticleMasterEqSep`, `twoParticleMasterEqAdj`,
  `twoParticle_reducibility`, `twoParticle_reducibility_two_species`.
* Section 3.1.1 (`\label{1152pm822}`, `\eqref{422-628-pm}`, `\eqref{1133am812}`,
  `\eqref{1134am812}`, `\eqref{1135am812}`, `\eqref{838pm814}`, `\eqref{129pm813}`,
  `Multispecies_totally_asymmetric_exclusion_process_with_long_range_swap.tex:859-1029`):
  Kronecker bridges, `threeParticleJumpTwoOp`, `threeParticleSwapOp`,
  `threeParticleMasterEqSep`, `threeParticleMasterEqAdjLeft`, `threeParticleMasterEqAdjRight`,
  `threeParticleMasterEqCluster`.
* Lemma 3.1 (`\label{1219am812}`, `\eqref{1224am812}`, lines 1032–1059):
  `threeParticle_braid_matB_matB'`.
* Lemma 3.2 (`\label{1159an812}`, `\eqref{547pm815}`, `\eqref{645pm813}`, `\eqref{453pm812}`,
  lines 1061–1125): `threeParticle_matB_matB'_nilpotent_sq`,
  `threeParticle_isUnit_one_sub_matB_matB'`, `threeParticle_inv_one_sub_matB_matB'`.
* Corollary 3.3 (`\label{646pm813}`, lines 1127–1142): `threeParticle_triple_vanish`.
* Proposition 3.4 (`\label{1158am812}`, `\eqref{1153am812}`–`\eqref{547pm812}`, lines 1146–1208):
  `threeParticleFreeODE`, `threeParticleBC₁`, `threeParticleBC₂`, `threeParticle_reducibility`,
  `threeParticle_reducibility_three_species`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_00830

open Matrix TauCeti.BraidGroup
open scoped Kronecker

/-! ### Explicit Kronecker representations of three-particle operators -/

/-- Equivalence identifying `(α × α) × α` with length-3 words `Fin 3 → α`, matching `M ⊗ₖ I`. -/
def word3LeftEquiv (α : Type*) : (α × α) × α ≃ (Fin 3 → α) where
  toFun p := ![p.1.1, p.1.2, p.2]
  invFun w := ((w 0, w 1), w 2)
  left_inv p := by rcases p with ⟨⟨a, b⟩, c⟩; rfl
  right_inv w := by funext k; fin_cases k <;> rfl

/-- Equivalence identifying `α × (α × α)` with length-3 words `Fin 3 → α`, matching `I ⊗ₖ M`. -/
def word3RightEquiv (α : Type*) : α × (α × α) ≃ (Fin 3 → α) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun w := (w 0, (w 1, w 2))
  left_inv p := by rcases p with ⟨a, ⟨b, c⟩⟩; rfl
  right_inv w := by funext k; fin_cases k <;> rfl

@[simp] theorem word3LeftEquiv_apply (α : Type*) (a b c : α) :
    word3LeftEquiv α ((a, b), c) = ![a, b, c] := by rfl

@[simp] theorem word3LeftEquiv_symm_apply (α : Type*) (w : Fin 3 → α) :
    (word3LeftEquiv α).symm w = ((w 0, w 1), w 2) := by rfl

@[simp] theorem word3RightEquiv_apply (α : Type*) (a b c : α) :
    word3RightEquiv α (a, (b, c)) = ![a, b, c] := by rfl

@[simp] theorem word3RightEquiv_symm_apply (α : Type*) (w : Fin 3 → α) :
    (word3RightEquiv α).symm w = (w 0, (w 1, w 2)) := by rfl

private theorem strand_three_zero : strand (0 : Fin (3 - 1)) = (0 : Fin 3) := by
  ext; rw [val_strand]; rfl

private theorem strandSucc_three_zero : strandSucc (0 : Fin (3 - 1)) = (1 : Fin 3) := by
  ext; rw [val_strandSucc]; rfl

private theorem strand_three_one : strand (1 : Fin (3 - 1)) = (1 : Fin 3) := by
  ext; rw [val_strand]; rfl

private theorem strandSucc_three_one : strandSucc (1 : Fin (3 - 1)) = (2 : Fin 3) := by
  ext; rw [val_strandSucc]; rfl

private theorem forall_fin3_ne_01_iff {α : Type*} (π ν : Fin 3 → α) :
    (∀ k : Fin 3, k ≠ 0 → k ≠ 1 → π k = ν k) ↔ π 2 = ν 2 :=
  ⟨fun h ↦ h 2 (by decide) (by decide), fun h k hk0 hk1 ↦ by
    fin_cases k; exacts [absurd rfl hk0, absurd rfl hk1, h]⟩

private theorem forall_fin3_ne_12_iff {α : Type*} (π ν : Fin 3 → α) :
    (∀ k : Fin 3, k ≠ 1 → k ≠ 2 → π k = ν k) ↔ π 0 = ν 0 :=
  ⟨fun h ↦ h 0 (by decide) (by decide), fun h k hk1 hk2 ↦ by
    fin_cases k; exacts [h, absurd rfl hk1, absurd rfl hk2]⟩

/-- Entrywise formula for a two-site operator on the first two particles of a 3-particle word. -/
theorem twoSiteOp_three_zero_apply {N : ℕ} {R : Type*} [MulZeroOneClass R]
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) R) (π ν : Word 3 N) :
    twoSiteOp 3 (0 : Fin (3 - 1)) M π ν = if π 2 = ν 2 then M (π 0, π 1) (ν 0, ν 1) else 0 := by
  simp only [twoSiteOp_apply, strand_three_zero, strandSucc_three_zero, forall_fin3_ne_01_iff]

/-- Entrywise formula for a two-site operator on the last two particles of a 3-particle word. -/
theorem twoSiteOp_three_one_apply {N : ℕ} {R : Type*} [MulZeroOneClass R]
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) R) (π ν : Word 3 N) :
    twoSiteOp 3 (1 : Fin (3 - 1)) M π ν = if π 0 = ν 0 then M (π 1, π 2) (ν 1, ν 2) else 0 := by
  simp only [twoSiteOp_apply, strand_three_one, strandSucc_three_one, forall_fin3_ne_12_iff]

/-- Identification of the first three-particle two-site operator with `M ⊗ₖ I`. -/
theorem twoSiteOp_three_zero_eq_kronecker {N : ℕ} {R : Type*} [MulZeroOneClass R]
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) R) :
    twoSiteOp 3 (0 : Fin (3 - 1)) M =
      Matrix.reindex (word3LeftEquiv (Fin N)) (word3LeftEquiv (Fin N))
        (M ⊗ₖ (1 : Matrix (Fin N) (Fin N) R)) := by
  ext π ν
  rw [twoSiteOp_three_zero_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kronecker_apply, word3LeftEquiv_symm_apply, word3LeftEquiv_symm_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- Identification of the second three-particle two-site operator with `I ⊗ₖ M`. -/
theorem twoSiteOp_three_one_eq_kronecker {N : ℕ} {R : Type*} [MulZeroOneClass R]
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) R) :
    twoSiteOp 3 (1 : Fin (3 - 1)) M =
      Matrix.reindex (word3RightEquiv (Fin N)) (word3RightEquiv (Fin N))
        ((1 : Matrix (Fin N) (Fin N) R) ⊗ₖ M) := by
  ext π ν
  rw [twoSiteOp_three_one_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kronecker_apply, word3RightEquiv_symm_apply, word3RightEquiv_symm_apply,
    Matrix.one_apply]
  split_ifs <;> simp

/-- Kronecker representation $\mathbf{B}_1 = \mathbf{B} \otimes \mathbf{I}$ for three particles. -/
theorem matBOp_three_zero_eq_kronecker (N : ℕ) (R : Type*) [MulZeroOneClass R] :
    matBOp 3 N R 0 =
      Matrix.reindex (word3LeftEquiv (Fin N)) (word3LeftEquiv (Fin N))
        (matB N R ⊗ₖ (1 : Matrix (Fin N) (Fin N) R)) := by
  rw [matBOp_def, twoSiteOp_three_zero_eq_kronecker]

/-- Kronecker representation $\mathbf{B}'_1 = \mathbf{B}' \otimes \mathbf{I}$ for three
particles. -/
theorem matB'Op_three_zero_eq_kronecker (N : ℕ) (R : Type*) [MulZeroOneClass R] :
    matB'Op 3 N R 0 =
      Matrix.reindex (word3LeftEquiv (Fin N)) (word3LeftEquiv (Fin N))
        (matB' N R ⊗ₖ (1 : Matrix (Fin N) (Fin N) R)) := by
  rw [matB'Op_def, twoSiteOp_three_zero_eq_kronecker]

/-- Kronecker representation $\mathbf{B}_2 = \mathbf{I} \otimes \mathbf{B}$ for three particles. -/
theorem matBOp_three_one_eq_kronecker (N : ℕ) (R : Type*) [MulZeroOneClass R] :
    matBOp 3 N R 1 =
      Matrix.reindex (word3RightEquiv (Fin N)) (word3RightEquiv (Fin N))
        ((1 : Matrix (Fin N) (Fin N) R) ⊗ₖ matB N R) := by
  rw [matBOp_def, twoSiteOp_three_one_eq_kronecker]

/-- Kronecker representation $\mathbf{B}'_2 = \mathbf{I} \otimes \mathbf{B}'$ for three
particles. -/
theorem matB'Op_three_one_eq_kronecker (N : ℕ) (R : Type*) [MulZeroOneClass R] :
    matB'Op 3 N R 1 =
      Matrix.reindex (word3RightEquiv (Fin N)) (word3RightEquiv (Fin N))
        ((1 : Matrix (Fin N) (Fin N) R) ⊗ₖ matB' N R) := by
  rw [matB'Op_def, twoSiteOp_three_one_eq_kronecker]

/-- Bridge between 1-indexed `matBNat 3 N R 1` and `matBOp 3 N R 0`. -/
theorem matBNat_three_one (N : ℕ) (R : Type*) [Mul R] [Zero R] [One R] :
    matBNat 3 N R 1 = matBOp 3 N R 0 :=
  matBNat_eq_matBOp R (by omega) (by omega)

/-- Bridge between 1-indexed `matBNat 3 N R 2` and `matBOp 3 N R 1`. -/
theorem matBNat_three_two (N : ℕ) (R : Type*) [Mul R] [Zero R] [One R] :
    matBNat 3 N R 2 = matBOp 3 N R 1 :=
  matBNat_eq_matBOp R (by omega) (by omega)

/-- Bridge between 1-indexed `matB'Nat 3 N R 1` and `matB'Op 3 N R 0`. -/
theorem matB'Nat_three_one (N : ℕ) (R : Type*) [Mul R] [Zero R] [One R] :
    matB'Nat 3 N R 1 = matB'Op 3 N R 0 :=
  matB'Nat_eq_matB'Op R (by omega) (by omega)

/-- Bridge between 1-indexed `matB'Nat 3 N R 2` and `matB'Op 3 N R 1`. -/
theorem matB'Nat_three_two (N : ℕ) (R : Type*) [Mul R] [Zero R] [One R] :
    matB'Nat 3 N R 2 = matB'Op 3 N R 1 :=
  matB'Nat_eq_matB'Op R (by omega) (by omega)

/-! ### Explicit ket actions on length-3 species words -/

private theorem word3_comp_transposition_zero {α : Type*} (ν : Fin 3 → α) :
    ν ∘ transposition (0 : Fin (3 - 1)) = ![ν 1, ν 0, ν 2] := by
  funext k
  fin_cases k
  · change ν ((transposition (0 : Fin (3 - 1))) (0 : Fin 3)) = ν 1
    rw [← strand_three_zero, transposition_apply_strand, strandSucc_three_zero]
  · change ν ((transposition (0 : Fin (3 - 1))) (1 : Fin 3)) = ν 0
    rw [← strandSucc_three_zero, transposition_apply_strandSucc, strand_three_zero]
  · change ν ((transposition (0 : Fin (3 - 1))) (2 : Fin 3)) = ν 2
    rw [transposition_eq_swap, strand_three_zero, strandSucc_three_zero,
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]

private theorem word3_comp_transposition_one {α : Type*} (ν : Fin 3 → α) :
    ν ∘ transposition (1 : Fin (3 - 1)) = ![ν 0, ν 2, ν 1] := by
  funext k
  fin_cases k
  · change ν ((transposition (1 : Fin (3 - 1))) (0 : Fin 3)) = ν 0
    rw [transposition_eq_swap, strand_three_one, strandSucc_three_one,
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  · change ν ((transposition (1 : Fin (3 - 1))) (1 : Fin 3)) = ν 2
    rw [← strand_three_one, transposition_apply_strand, strandSucc_three_one]
  · change ν ((transposition (1 : Fin (3 - 1))) (2 : Fin 3)) = ν 1
    rw [← strandSucc_three_one, transposition_apply_strandSucc, strand_three_one]

/-- Explicit ket action of $\mathbf{B} \otimes \mathbf{I}$ on a three-particle basis state. -/
theorem matBOp_three_zero_mulVec_ket {N : ℕ} (R : Type*) [Semiring R] (ν : Word 3 N) :
    matBOp 3 N R 0 *ᵥ ket R ν = if ν 0 ≤ ν 1 then ket R ![ν 1, ν 0, ν 2] else 0 := by
  rw [matBOp_mulVec_ket, strand_three_zero, strandSucc_three_zero, word3_comp_transposition_zero]

/-- Explicit ket action of $\mathbf{B}' \otimes \mathbf{I}$ on a three-particle basis state. -/
theorem matB'Op_three_zero_mulVec_ket {N : ℕ} (R : Type*) [Semiring R] (ν : Word 3 N) :
    matB'Op 3 N R 0 *ᵥ ket R ν = if ν 1 < ν 0 then ket R ![ν 1, ν 0, ν 2] else 0 := by
  rw [matB'Op_mulVec_ket, strand_three_zero, strandSucc_three_zero, word3_comp_transposition_zero]

/-- Explicit ket action of $\mathbf{I} \otimes \mathbf{B}$ on a three-particle basis state. -/
theorem matBOp_three_one_mulVec_ket {N : ℕ} (R : Type*) [Semiring R] (ν : Word 3 N) :
    matBOp 3 N R 1 *ᵥ ket R ν = if ν 1 ≤ ν 2 then ket R ![ν 0, ν 2, ν 1] else 0 := by
  rw [matBOp_mulVec_ket, strand_three_one, strandSucc_three_one, word3_comp_transposition_one]

/-- Explicit ket action of $\mathbf{I} \otimes \mathbf{B}'$ on a three-particle basis state. -/
theorem matB'Op_three_one_mulVec_ket {N : ℕ} (R : Type*) [Semiring R] (ν : Word 3 N) :
    matB'Op 3 N R 1 *ᵥ ket R ν = if ν 2 < ν 1 then ket R ![ν 0, ν 2, ν 1] else 0 := by
  rw [matB'Op_mulVec_ket, strand_three_one, strandSucc_three_one, word3_comp_transposition_one]

/-! ### Braid relation, nilpotency, inverse formula, and triple vanishing -/

/-- Three-particle braid identity relating $(\mathbf{B}' \otimes \mathbf{I})
(\mathbf{I} \otimes \mathbf{B}')(\mathbf{B} \otimes \mathbf{I})$ and
$(\mathbf{I} \otimes \mathbf{B})(\mathbf{B}' \otimes \mathbf{I})
(\mathbf{I} \otimes \mathbf{B}')$. -/
theorem threeParticle_braid_matB_matB' (N : ℕ) (R : Type*) [Semiring R] :
    matB'Op 3 N R 0 * matB'Op 3 N R 1 * matBOp 3 N R 0 =
      matBOp 3 N R 1 * matB'Op 3 N R 0 * matB'Op 3 N R 1 := by
  apply matrix_ext_ket
  intro ν
  simp only [← Matrix.mulVec_mulVec]
  rw [matBOp_three_zero_mulVec_ket, matB'Op_three_one_mulVec_ket]
  by_cases h01 : ν 0 ≤ ν 1
  · by_cases h20 : ν 2 < ν 0
    · have h21 : ν 2 < ν 1 := lt_of_lt_of_le h20 h01
      simp only [h01, h21, ↓reduceIte]
      rw [matB'Op_three_one_mulVec_ket, matB'Op_three_zero_mulVec_ket]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, h20, ↓reduceIte]
      rw [matB'Op_three_zero_mulVec_ket, matBOp_three_one_mulVec_ket]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, h21, h01, ↓reduceIte]
    · simp only [h01, ↓reduceIte]
      rw [matB'Op_three_one_mulVec_ket]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, h20, ↓reduceIte, Matrix.mulVec_zero]
      split_ifs with h21
      · rw [matB'Op_three_zero_mulVec_ket]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h20, ↓reduceIte, Matrix.mulVec_zero]
      · simp only [Matrix.mulVec_zero]
  · simp only [h01, ↓reduceIte, Matrix.mulVec_zero]
    split_ifs with h21
    · rw [matB'Op_three_zero_mulVec_ket]
      split_ifs with h20
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h20 ⊢
        rw [matBOp_three_one_mulVec_ket]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, h01, ↓reduceIte]
      · simp only [Matrix.mulVec_zero]
    · simp only [Matrix.mulVec_zero]

/-- Vanishing of $(\mathbf{B}' \otimes \mathbf{I})(\mathbf{I} \otimes \mathbf{B})
(\mathbf{B}' \otimes \mathbf{I})$ on every three-particle basis ket. -/
theorem threeParticle_matB'_matB_matB'_mulVec_ket (N : ℕ) (R : Type*) [Semiring R]
    (ν : Word 3 N) :
    (matB'Op 3 N R 0 * matBOp 3 N R 1 * matB'Op 3 N R 0) *ᵥ ket R ν = 0 := by
  simp only [← Matrix.mulVec_mulVec]
  rw [matB'Op_three_zero_mulVec_ket]
  split_ifs with h10
  · rw [matBOp_three_one_mulVec_ket]
    split_ifs with h02
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at h02 ⊢
      rw [matB'Op_three_zero_mulVec_ket]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero,
        not_lt.mpr (le_of_lt (lt_of_lt_of_le h10 h02)), ↓reduceIte]
    · simp only [Matrix.mulVec_zero]
  · simp only [Matrix.mulVec_zero]

/-- Vanishing of $(\mathbf{B}' \otimes \mathbf{I})(\mathbf{I} \otimes \mathbf{B})
(\mathbf{B}' \otimes \mathbf{I})$. -/
theorem threeParticle_matB'_matB_matB'_eq_zero (N : ℕ) (R : Type*) [Semiring R] :
    matB'Op 3 N R 0 * matBOp 3 N R 1 * matB'Op 3 N R 0 = 0 :=
  matrix_ext_ket fun ν ↦ by rw [threeParticle_matB'_matB_matB'_mulVec_ket, Matrix.zero_mulVec]

private theorem vec3_zero {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := by rfl

private theorem vec3_one {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := by rfl

private theorem vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := by rfl

/-- Vanishing of $(\mathbf{I} \otimes \mathbf{B})(\mathbf{B}' \otimes \mathbf{I})
(\mathbf{I} \otimes \mathbf{B})$. -/
theorem threeParticle_matB_matB'_matB_eq_zero (N : ℕ) (R : Type*) [Semiring R] :
    matBOp 3 N R 1 * matB'Op 3 N R 0 * matBOp 3 N R 1 = 0 := by
  refine matrix_ext_ket fun ν ↦ ?_
  simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  rw [matBOp_three_one_mulVec_ket]
  split_ifs with h12
  · rw [matB'Op_three_zero_mulVec_ket]
    split_ifs with h20
    · simp only [vec3_zero, vec3_one, vec3_two] at h20 ⊢
      rw [matBOp_three_one_mulVec_ket]
      split_ifs with h01
      · simp only [vec3_one, vec3_two] at h01
        exact absurd h01 (not_le.mpr (lt_of_le_of_lt h12 h20))
      · rfl
    · simp only [Matrix.mulVec_zero]
  · simp only [Matrix.mulVec_zero]

/-- Vanishing of $(\mathbf{I} \otimes \mathbf{B}')(\mathbf{B} \otimes \mathbf{I})
(\mathbf{I} \otimes \mathbf{B}')$. -/
theorem threeParticle_matB'1_matB0_matB'1_eq_zero (N : ℕ) (R : Type*) [Semiring R] :
    matB'Op 3 N R 1 * matBOp 3 N R 0 * matB'Op 3 N R 1 = 0 := by
  refine matrix_ext_ket fun ν ↦ ?_
  simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  rw [matB'Op_three_one_mulVec_ket]
  split_ifs with h21
  · rw [matBOp_three_zero_mulVec_ket]
    split_ifs with h02
    · simp only [vec3_zero, vec3_one, vec3_two] at h02 ⊢
      rw [matB'Op_three_one_mulVec_ket]
      split_ifs with h10
      · simp only [vec3_one, vec3_two] at h10
        exact absurd h10 (not_lt.mpr (le_of_lt (lt_of_le_of_lt h02 h21)))
      · rfl
    · simp only [Matrix.mulVec_zero]
  · simp only [Matrix.mulVec_zero]

/-- Vanishing of $(\mathbf{B} \otimes \mathbf{I})(\mathbf{I} \otimes \mathbf{B}')
(\mathbf{B} \otimes \mathbf{I})$. -/
theorem threeParticle_matB0_matB'1_matB0_eq_zero (N : ℕ) (R : Type*) [Semiring R] :
    matBOp 3 N R 0 * matB'Op 3 N R 1 * matBOp 3 N R 0 = 0 := by
  refine matrix_ext_ket fun ν ↦ ?_
  simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  rw [matBOp_three_zero_mulVec_ket]
  split_ifs with h01
  · rw [matB'Op_three_one_mulVec_ket]
    split_ifs with h20
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at h20 ⊢
      rw [matBOp_three_zero_mulVec_ket]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero,
        not_le.mpr (lt_of_lt_of_le h20 h01), ↓reduceIte]
    · simp only [Matrix.mulVec_zero]
  · simp only [Matrix.mulVec_zero]

/-- Combined vanishing of the four alternating three-particle triple products. -/
theorem threeParticle_triple_vanish (N : ℕ) (R : Type*) [Semiring R] :
    matBOp 3 N R 1 * matB'Op 3 N R 0 * matBOp 3 N R 1 = 0 ∧
      matB'Op 3 N R 1 * matBOp 3 N R 0 * matB'Op 3 N R 1 = 0 ∧
      matB'Op 3 N R 0 * matBOp 3 N R 1 * matB'Op 3 N R 0 = 0 ∧
      matBOp 3 N R 0 * matB'Op 3 N R 1 * matBOp 3 N R 0 = 0 :=
  ⟨threeParticle_matB_matB'_matB_eq_zero N R,
    threeParticle_matB'1_matB0_matB'1_eq_zero N R,
    threeParticle_matB'_matB_matB'_eq_zero N R,
    threeParticle_matB0_matB'1_matB0_eq_zero N R⟩

/-- Square-nilpotency of $(\mathbf{I} \otimes \mathbf{B})(\mathbf{B}' \otimes \mathbf{I})$. -/
theorem threeParticle_matB_matB'_nilpotent_sq (N : ℕ) (R : Type*) [Semiring R] :
    (matBOp 3 N R 1 * matB'Op 3 N R 0) ^ 2 = 0 := by
  rw [sq]
  calc
    matBOp 3 N R 1 * matB'Op 3 N R 0 * (matBOp 3 N R 1 * matB'Op 3 N R 0)
      = matBOp 3 N R 1 * (matB'Op 3 N R 0 * matBOp 3 N R 1 * matB'Op 3 N R 0) := by
          simp only [Matrix.mul_assoc]
    _ = matBOp 3 N R 1 * 0 := by rw [threeParticle_matB'_matB_matB'_eq_zero]
    _ = 0 := Matrix.mul_zero _

private theorem one_sub_mul_one_add_of_sq_zero {α : Type*} [Ring α] {x : α} (hx : x ^ 2 = 0) :
    (1 - x) * (1 + x) = 1 := by
  have hxx : x * x = 0 := by simpa only [sq] using hx
  simp only [sub_mul, mul_add, one_mul, mul_one, hxx]
  abel

private theorem one_add_mul_one_sub_of_sq_zero {α : Type*} [Ring α] {x : α} (hx : x ^ 2 = 0) :
    (1 + x) * (1 - x) = 1 := by
  have hxx : x * x = 0 := by simpa only [sq] using hx
  simp only [add_mul, mul_sub, one_mul, mul_one, hxx]
  abel

/-- Invertibility of $\mathbf{I}^{\otimes 3} - (\mathbf{I} \otimes \mathbf{B})
(\mathbf{B}' \otimes \mathbf{I})$. -/
theorem threeParticle_isUnit_one_sub_matB_matB' (N : ℕ) (R : Type*) [Ring R] :
    IsUnit (1 - matBOp 3 N R 1 * matB'Op 3 N R 0) := by
  have hsq := threeParticle_matB_matB'_nilpotent_sq N R
  exact ⟨⟨1 - matBOp 3 N R 1 * matB'Op 3 N R 0, 1 + matBOp 3 N R 1 * matB'Op 3 N R 0,
    one_sub_mul_one_add_of_sq_zero hsq, one_add_mul_one_sub_of_sq_zero hsq⟩, rfl⟩

/-- Explicit inverse formula
$(\mathbf{I}^{\otimes 3} - (\mathbf{I} \otimes \mathbf{B})(\mathbf{B}' \otimes \mathbf{I}))^{-1} =
\mathbf{I}^{\otimes 3} + (\mathbf{I} \otimes \mathbf{B})(\mathbf{B}' \otimes \mathbf{I})$. -/
theorem threeParticle_inv_one_sub_matB_matB' (N : ℕ) (R : Type*) [CommRing R] :
    (1 - matBOp 3 N R 1 * matB'Op 3 N R 0)⁻¹ = 1 + matBOp 3 N R 1 * matB'Op 3 N R 0 :=
  Matrix.inv_eq_right_inv
    (one_sub_mul_one_add_of_sq_zero (threeParticle_matB_matB'_nilpotent_sq N R))

/-! ### Entrywise time-derivative predicate and two-particle reducibility -/

/-- Entrywise time-derivative $\frac{d}{dt}\mathbf{F}(t) = \mathbf{G}$ for complex matrix-valued
functions of $t \in \mathbb{R}$. -/
def HasMatrixDerivAt {α β : Type*} (F : ℝ → Matrix α β ℂ) (G : Matrix α β ℂ) (t : ℝ) : Prop :=
  ∀ π ν, HasDerivAt (fun s ↦ F s π ν) (G π ν) t

@[simp] theorem hasMatrixDerivAt_iff {α β : Type*} (F : ℝ → Matrix α β ℂ) (G : Matrix α β ℂ)
    (t : ℝ) : HasMatrixDerivAt F G t ↔ ∀ π ν, HasDerivAt (fun s ↦ F s π ν) (G π ν) t := Iff.rfl

/-- Rewriting the derivative matrix of a `HasMatrixDerivAt` witness along a matrix equality. -/
theorem HasMatrixDerivAt.congr_deriv {α β : Type*} {F : ℝ → Matrix α β ℂ}
    {G₁ G₂ : Matrix α β ℂ} {t : ℝ} (h : HasMatrixDerivAt F G₁ t) (hG : G₁ = G₂) :
    HasMatrixDerivAt F G₂ t := by
  rwa [← hG]

/-- Free two-particle evolution ODE on $\mathbb{Z}^2 \times \mathbb{R}$. -/
def twoParticleFreeODE {N : ℕ}
    (U : ℤ → ℤ → ℝ → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) : Prop :=
  ∀ (x₁ x₂ : ℤ) (t : ℝ),
    HasMatrixDerivAt (fun s ↦ U x₁ x₂ s)
      (U (x₁ - 1) x₂ t + U x₁ (x₂ - 1) t - (2 : ℂ) • U x₁ x₂ t) t

/-- Two-particle pairwise boundary condition on the diagonal $x_1 = x_2$. -/
def twoParticleBC {N : ℕ}
    (U : ℤ → ℤ → ℝ → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) : Prop :=
  ∀ (x : ℤ) (t : ℝ), U x x t = matB N ℂ * U (x - 1) x t + matB' N ℂ * U x (x + 1) t

/-- Two-particle master equation for separated positions $x_1 < x_2 - 1$. -/
def twoParticleMasterEqSep {N : ℕ}
    (U : ℤ → ℤ → ℝ → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (x₁ x₂ : ℤ) (t : ℝ) : Prop :=
  HasMatrixDerivAt (fun s ↦ U x₁ x₂ s)
    (U (x₁ - 1) x₂ t + U x₁ (x₂ - 1) t - (2 : ℂ) • U x₁ x₂ t) t

/-- Two-particle master equation for adjacent positions $(x, x + 1)$. -/
def twoParticleMasterEqAdj {N : ℕ}
    (U : ℤ → ℤ → ℝ → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (x : ℤ) (t : ℝ) : Prop :=
  HasMatrixDerivAt (fun s ↦ U x (x + 1) s)
    (U (x - 1) (x + 1) t + matB N ℂ * U (x - 1) x t + matB' N ℂ * U x (x + 1) t -
      (2 : ℂ) • U x (x + 1) t) t

@[simp] theorem twoParticleFreeODE_iff {N : ℕ}
    (U : ℤ → ℤ → ℝ → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    twoParticleFreeODE U ↔ ∀ (x₁ x₂ : ℤ) (t : ℝ), HasMatrixDerivAt (fun s ↦ U x₁ x₂ s)
      (U (x₁ - 1) x₂ t + U x₁ (x₂ - 1) t - (2 : ℂ) • U x₁ x₂ t) t := Iff.rfl

@[simp] theorem twoParticleBC_iff {N : ℕ}
    (U : ℤ → ℤ → ℝ → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    twoParticleBC U ↔ ∀ (x : ℤ) (t : ℝ),
      U x x t = matB N ℂ * U (x - 1) x t + matB' N ℂ * U x (x + 1) t := Iff.rfl

@[simp] theorem twoParticleMasterEqSep_iff {N : ℕ}
    (U : ℤ → ℤ → ℝ → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (x₁ x₂ : ℤ) (t : ℝ) :
    twoParticleMasterEqSep U x₁ x₂ t ↔ HasMatrixDerivAt (fun s ↦ U x₁ x₂ s)
      (U (x₁ - 1) x₂ t + U x₁ (x₂ - 1) t - (2 : ℂ) • U x₁ x₂ t) t := Iff.rfl

@[simp] theorem twoParticleMasterEqAdj_iff {N : ℕ}
    (U : ℤ → ℤ → ℝ → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (x : ℤ) (t : ℝ) :
    twoParticleMasterEqAdj U x t ↔ HasMatrixDerivAt (fun s ↦ U x (x + 1) s)
      (U (x - 1) (x + 1) t + matB N ℂ * U (x - 1) x t + matB' N ℂ * U x (x + 1) t -
        (2 : ℂ) • U x (x + 1) t) t := Iff.rfl

/-- Two-particle reducibility: any solution of the free two-particle ODE and pairwise boundary
condition satisfies both separated and adjacent two-particle master equations. -/
theorem twoParticle_reducibility {N : ℕ}
    (U : ℤ → ℤ → ℝ → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
    (hfree : twoParticleFreeODE U) (hbc : twoParticleBC U) (x₁ x₂ : ℤ) (t : ℝ) :
    (x₁ < x₂ - 1 → twoParticleMasterEqSep U x₁ x₂ t) ∧
      (x₂ = x₁ + 1 → twoParticleMasterEqAdj U x₁ t) := by
  refine ⟨fun _ ↦ hfree x₁ x₂ t, fun _ ↦ ?_⟩
  exact (hfree x₁ (x₁ + 1) t).congr_deriv <|
    twoParticle_reducibility_adjacent U
      (fun a b s ↦ U (a - 1) b s + U a (b - 1) s - (2 : ℂ) • U a b s) (fun _ _ _ ↦ rfl) hbc x₁ t

/-- Specialization of two-particle reducibility to $N = 2$ ($4 \times 4$ matrices). -/
theorem twoParticle_reducibility_two_species
    (U : ℤ → ℤ → ℝ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hfree : twoParticleFreeODE U) (hbc : twoParticleBC U) (x₁ x₂ : ℤ) (t : ℝ) :
    (x₁ < x₂ - 1 → twoParticleMasterEqSep U x₁ x₂ t) ∧
      (x₂ = x₁ + 1 → twoParticleMasterEqAdj U x₁ t) :=
  twoParticle_reducibility U hfree hbc x₁ x₂ t

/-! ### Three-particle master equations and two-particle reducibility -/

/-- Two-step forward jump matrix $(\mathbf{I} \otimes \mathbf{B})(\mathbf{B} \otimes \mathbf{I})$
for a three-particle adjacent cluster. -/
def threeParticleJumpTwoOp (N : ℕ) (R : Type*) [Semiring R] : Matrix (Word 3 N) (Word 3 N) R :=
  matBOp 3 N R 1 * matBOp 3 N R 0

theorem threeParticleJumpTwoOp_def (N : ℕ) (R : Type*) [Semiring R] :
    threeParticleJumpTwoOp N R = matBOp 3 N R 1 * matBOp 3 N R 0 := by rfl

/-- Same-position species-interchange matrix
$(\mathbf{B}' \otimes \mathbf{I}) + (\mathbf{I} \otimes \mathbf{B}') +
(\mathbf{B}' \otimes \mathbf{I})(\mathbf{I} \otimes \mathbf{B}')(\mathbf{B} \otimes \mathbf{I})$
for a three-particle adjacent cluster. -/
def threeParticleSwapOp (N : ℕ) (R : Type*) [Semiring R] : Matrix (Word 3 N) (Word 3 N) R :=
  matB'Op 3 N R 0 + matB'Op 3 N R 1 + matB'Op 3 N R 0 * matB'Op 3 N R 1 * matBOp 3 N R 0

theorem threeParticleSwapOp_def (N : ℕ) (R : Type*) [Semiring R] :
    threeParticleSwapOp N R =
      matB'Op 3 N R 0 + matB'Op 3 N R 1 + matB'Op 3 N R 0 * matB'Op 3 N R 1 * matBOp 3 N R 0 := by
  rfl

/-- Free three-particle evolution ODE on $\mathbb{Z}^3 \times \mathbb{R}$. -/
def threeParticleFreeODE {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) : Prop :=
  ∀ (X : PosVec 3) (t : ℝ),
    HasMatrixDerivAt (fun s ↦ U X s)
      (U (shiftLeftAt X 0) t + U (shiftLeftAt X 1) t + U (shiftLeftAt X 2) t -
        (3 : ℂ) • U X t) t

/-- First three-particle pairwise boundary condition on $x_1 = x_2$. -/
def threeParticleBC₁ {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) : Prop :=
  ∀ (x x' : ℤ) (t : ℝ),
    U ![x, x, x'] t = matBOp 3 N ℂ 0 * U ![x - 1, x, x'] t + matB'Op 3 N ℂ 0 * U ![x, x + 1, x'] t

/-- Second three-particle pairwise boundary condition on $x_2 = x_3$. -/
def threeParticleBC₂ {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) : Prop :=
  ∀ (x' x : ℤ) (t : ℝ),
    U ![x', x, x] t = matBOp 3 N ℂ 1 * U ![x', x - 1, x] t + matB'Op 3 N ℂ 1 * U ![x', x, x + 1] t

/-- Three-particle master equation for well-separated positions $x_1 < x_2 - 1$, $x_2 < x_3 - 1$. -/
def threeParticleMasterEqSep {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) (X : PosVec 3) (t : ℝ) : Prop :=
  HasMatrixDerivAt (fun s ↦ U X s)
    (U ![X 0 - 1, X 1, X 2] t + U ![X 0, X 1 - 1, X 2] t + U ![X 0, X 1, X 2 - 1] t -
      (3 : ℂ) • U X t) t

/-- Three-particle master equation when the first two particles are adjacent ($x_2 = x_1 + 1$)
and separated from the third ($x_2 < x_3 - 1$). -/
def threeParticleMasterEqAdjLeft {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) (X : PosVec 3) (t : ℝ) : Prop :=
  HasMatrixDerivAt (fun s ↦ U X s)
    (U ![X 0 - 1, X 0 + 1, X 2] t + U ![X 0, X 0 + 1, X 2 - 1] t +
      matBOp 3 N ℂ 0 * U ![X 0 - 1, X 0, X 2] t + matB'Op 3 N ℂ 0 * U ![X 0, X 0 + 1, X 2] t -
      (3 : ℂ) • U X t) t

/-- Three-particle master equation when the last two particles are adjacent ($x_3 = x_2 + 1$)
and separated from the first ($x_1 < x_2 - 1$). -/
def threeParticleMasterEqAdjRight {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) (X : PosVec 3) (t : ℝ) : Prop :=
  HasMatrixDerivAt (fun s ↦ U X s)
    (U ![X 0 - 1, X 1, X 1 + 1] t + U ![X 0, X 1 - 1, X 1 + 1] t +
      matBOp 3 N ℂ 1 * U ![X 0, X 1 - 1, X 1] t + matB'Op 3 N ℂ 1 * U ![X 0, X 1, X 1 + 1] t -
      (3 : ℂ) • U X t) t

/-- Three-particle master equation for a fully adjacent cluster $(x, x + 1, x + 2)$. -/
def threeParticleMasterEqCluster {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) (X : PosVec 3) (t : ℝ) : Prop :=
  HasMatrixDerivAt (fun s ↦ U X s)
    (U ![X 0 - 1, X 0 + 1, X 0 + 2] t + matBOp 3 N ℂ 0 * U ![X 0 - 1, X 0, X 0 + 2] t +
      threeParticleJumpTwoOp N ℂ * U ![X 0 - 1, X 0, X 0 + 1] t +
      threeParticleSwapOp N ℂ * U ![X 0, X 0 + 1, X 0 + 2] t - (3 : ℂ) • U X t) t

@[simp] theorem threeParticleFreeODE_iff {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) :
    threeParticleFreeODE U ↔ ∀ (X : PosVec 3) (t : ℝ), HasMatrixDerivAt (fun s ↦ U X s)
      (U (shiftLeftAt X 0) t + U (shiftLeftAt X 1) t + U (shiftLeftAt X 2) t -
        (3 : ℂ) • U X t) t := Iff.rfl

@[simp] theorem threeParticleBC₁_iff {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) :
    threeParticleBC₁ U ↔ ∀ (x x' : ℤ) (t : ℝ), U ![x, x, x'] t =
      matBOp 3 N ℂ 0 * U ![x - 1, x, x'] t + matB'Op 3 N ℂ 0 * U ![x, x + 1, x'] t := Iff.rfl

@[simp] theorem threeParticleBC₂_iff {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) :
    threeParticleBC₂ U ↔ ∀ (x' x : ℤ) (t : ℝ), U ![x', x, x] t =
      matBOp 3 N ℂ 1 * U ![x', x - 1, x] t + matB'Op 3 N ℂ 1 * U ![x', x, x + 1] t := Iff.rfl

@[simp] theorem threeParticleMasterEqSep_iff {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) (X : PosVec 3) (t : ℝ) :
    threeParticleMasterEqSep U X t ↔ HasMatrixDerivAt (fun s ↦ U X s)
      (U ![X 0 - 1, X 1, X 2] t + U ![X 0, X 1 - 1, X 2] t + U ![X 0, X 1, X 2 - 1] t -
        (3 : ℂ) • U X t) t := Iff.rfl

@[simp] theorem threeParticleMasterEqAdjLeft_iff {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) (X : PosVec 3) (t : ℝ) :
    threeParticleMasterEqAdjLeft U X t ↔ HasMatrixDerivAt (fun s ↦ U X s)
      (U ![X 0 - 1, X 0 + 1, X 2] t + U ![X 0, X 0 + 1, X 2 - 1] t +
        matBOp 3 N ℂ 0 * U ![X 0 - 1, X 0, X 2] t + matB'Op 3 N ℂ 0 * U ![X 0, X 0 + 1, X 2] t -
        (3 : ℂ) • U X t) t := Iff.rfl

@[simp] theorem threeParticleMasterEqAdjRight_iff {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) (X : PosVec 3) (t : ℝ) :
    threeParticleMasterEqAdjRight U X t ↔ HasMatrixDerivAt (fun s ↦ U X s)
      (U ![X 0 - 1, X 1, X 1 + 1] t + U ![X 0, X 1 - 1, X 1 + 1] t +
        matBOp 3 N ℂ 1 * U ![X 0, X 1 - 1, X 1] t + matB'Op 3 N ℂ 1 * U ![X 0, X 1, X 1 + 1] t -
        (3 : ℂ) • U X t) t := Iff.rfl

@[simp] theorem threeParticleMasterEqCluster_iff {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ) (X : PosVec 3) (t : ℝ) :
    threeParticleMasterEqCluster U X t ↔ HasMatrixDerivAt (fun s ↦ U X s)
      (U ![X 0 - 1, X 0 + 1, X 0 + 2] t + matBOp 3 N ℂ 0 * U ![X 0 - 1, X 0, X 0 + 2] t +
        threeParticleJumpTwoOp N ℂ * U ![X 0 - 1, X 0, X 0 + 1] t +
        threeParticleSwapOp N ℂ * U ![X 0, X 0 + 1, X 0 + 2] t - (3 : ℂ) • U X t) t := Iff.rfl

private theorem shiftLeftAt_three_zero (X : PosVec 3) :
    shiftLeftAt X 0 = ![X 0 - 1, X 1, X 2] := by funext k; fin_cases k <;> simp

private theorem shiftLeftAt_three_one (X : PosVec 3) :
    shiftLeftAt X 1 = ![X 0, X 1 - 1, X 2] := by funext k; fin_cases k <;> simp

private theorem shiftLeftAt_three_two (X : PosVec 3) :
    shiftLeftAt X 2 = ![X 0, X 1, X 2 - 1] := by funext k; fin_cases k <;> simp

/-- Cluster boundary reduction: expressing $\mathbf{U}(x, x + 1, x + 1; t)$ in terms of ordered
configurations via the pairwise boundary conditions, braid identity, inverse identity, and
triple vanishing. -/
theorem threeParticle_cluster_bc_reduction {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ)
    (hbc₁ : threeParticleBC₁ U) (hbc₂ : threeParticleBC₂ U) (x : ℤ) (t : ℝ) :
    U ![x, x + 1, x + 1] t =
      threeParticleJumpTwoOp N ℂ * U ![x - 1, x, x + 1] t +
        matB'Op 3 N ℂ 1 * U ![x, x + 1, x + 2] t +
        matB'Op 3 N ℂ 0 * matB'Op 3 N ℂ 1 * matBOp 3 N ℂ 0 * U ![x, x + 1, x + 2] t := by
  set B₀ := matBOp 3 N ℂ 0
  set B₁ := matBOp 3 N ℂ 1
  set B'₀ := matB'Op 3 N ℂ 0
  set B'₁ := matB'Op 3 N ℂ 1
  have h537 : U ![x, x + 1, x + 1] t =
      B₁ * U ![x, x, x + 1] t + B'₁ * U ![x, x + 1, x + 2] t := by
    have h := hbc₂ x (x + 1) t
    have hsub : (x + 1) - 1 = x := by omega
    have hadd : (x + 1) + 1 = x + 2 := by omega
    rwa [hsub, hadd] at h
  have h538 : U ![x, x + 1, x + 1] t =
      B₁ * (B₀ * U ![x - 1, x, x + 1] t + B'₀ * U ![x, x + 1, x + 1] t) +
        B'₁ * U ![x, x + 1, x + 2] t :=
    h537.trans (by rw [hbc₁ x (x + 1) t])
  have hlin : (1 - B₁ * B'₀) * U ![x, x + 1, x + 1] t =
      B₁ * B₀ * U ![x - 1, x, x + 1] t + B'₁ * U ![x, x + 1, x + 2] t := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    calc
      U ![x, x + 1, x + 1] t - B₁ * B'₀ * U ![x, x + 1, x + 1] t
        = B₁ * (B₀ * U ![x - 1, x, x + 1] t + B'₀ * U ![x, x + 1, x + 1] t) +
            B'₁ * U ![x, x + 1, x + 2] t - B₁ * B'₀ * U ![x, x + 1, x + 1] t := by rw [← h538]
      _ = B₁ * B₀ * U ![x - 1, x, x + 1] t + B'₁ * U ![x, x + 1, x + 2] t := by
          rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]; abel
  have hinv_eq : (1 - B₁ * B'₀)⁻¹ = 1 + B₁ * B'₀ :=
    threeParticle_inv_one_sub_matB_matB' N ℂ
  have hinv_mul : (1 - B₁ * B'₀)⁻¹ * (1 - B₁ * B'₀) = 1 := by
    rw [hinv_eq]
    exact one_add_mul_one_sub_of_sq_zero (threeParticle_matB_matB'_nilpotent_sq N ℂ)
  have hsolve : U ![x, x + 1, x + 1] t =
      (1 + B₁ * B'₀) * (B₁ * B₀ * U ![x - 1, x, x + 1] t + B'₁ * U ![x, x + 1, x + 2] t) := by
    calc
      U ![x, x + 1, x + 1] t = 1 * U ![x, x + 1, x + 1] t := (Matrix.one_mul _).symm
      _ = ((1 - B₁ * B'₀)⁻¹ * (1 - B₁ * B'₀)) * U ![x, x + 1, x + 1] t := by rw [hinv_mul]
      _ = (1 - B₁ * B'₀)⁻¹ * ((1 - B₁ * B'₀) * U ![x, x + 1, x + 1] t) := Matrix.mul_assoc _ _ _
      _ = (1 + B₁ * B'₀) *
            (B₁ * B₀ * U ![x - 1, x, x + 1] t + B'₁ * U ![x, x + 1, x + 2] t) := by
          rw [hlin, hinv_eq]
  have hterm1 : (1 + B₁ * B'₀) * (B₁ * B₀) = B₁ * B₀ := by
    rw [Matrix.add_mul, Matrix.one_mul, ← Matrix.mul_assoc,
      threeParticle_matB_matB'_matB_eq_zero N ℂ, Matrix.zero_mul, add_zero]
  have hterm2 : (1 + B₁ * B'₀) * B'₁ = B'₁ + B'₀ * B'₁ * B₀ := by
    rw [Matrix.add_mul, Matrix.one_mul, threeParticle_braid_matB_matB' N ℂ]
  rw [hsolve, Matrix.mul_add, ← Matrix.mul_assoc, hterm1, ← Matrix.mul_assoc, hterm2,
    Matrix.add_mul, threeParticleJumpTwoOp_def, add_assoc]

/-- Three-particle two-particle reducibility: any solution of the three-particle free evolution
ODE and the two pairwise boundary conditions satisfies all four three-particle master equations
for their respective position configurations. -/
theorem threeParticle_reducibility {N : ℕ}
    (U : PosVec 3 → ℝ → Matrix (Word 3 N) (Word 3 N) ℂ)
    (hfree : threeParticleFreeODE U) (hbc₁ : threeParticleBC₁ U) (hbc₂ : threeParticleBC₂ U)
    (X : PosVec 3) (t : ℝ) :
    (X 0 < X 1 - 1 ∧ X 1 < X 2 - 1 → threeParticleMasterEqSep U X t) ∧
      (X 1 = X 0 + 1 ∧ X 1 < X 2 - 1 → threeParticleMasterEqAdjLeft U X t) ∧
      (X 0 < X 1 - 1 ∧ X 2 = X 1 + 1 → threeParticleMasterEqAdjRight U X t) ∧
      (X 1 = X 0 + 1 ∧ X 2 = X 1 + 1 → threeParticleMasterEqCluster U X t) := by
  have hbase : HasMatrixDerivAt (fun s ↦ U X s)
      (U ![X 0 - 1, X 1, X 2] t + U ![X 0, X 1 - 1, X 2] t + U ![X 0, X 1, X 2 - 1] t -
        (3 : ℂ) • U X t) t := by
    simpa only [shiftLeftAt_three_zero, shiftLeftAt_three_one, shiftLeftAt_three_two] using
      hfree X t
  refine ⟨fun _ ↦ hbase, ?_, ?_, ?_⟩
  · rintro ⟨h1, _⟩
    have h1sub : X 1 - 1 = X 0 := by omega
    refine hbase.congr_deriv ?_
    rw [h1sub, h1, hbc₁ (X 0) (X 2) t]
    abel
  · rintro ⟨_, h2⟩
    have h2sub : X 2 - 1 = X 1 := by omega
    refine hbase.congr_deriv ?_
    rw [h2sub, h2, hbc₂ (X 0) (X 1) t]
    abel
  · rintro ⟨h1, h2⟩
    have h1sub : X 1 - 1 = X 0 := by omega
    have h2' : X 2 = X 0 + 2 := by omega
    have h2sub : X 2 - 1 = X 0 + 1 := by omega
    refine hbase.congr_deriv ?_
    rw [h1sub, h2sub, h1, h2', hbc₁ (X 0) (X 0 + 2) t,
      threeParticle_cluster_bc_reduction U hbc₁ hbc₂ (X 0) t, threeParticleSwapOp_def,
      Matrix.add_mul, Matrix.add_mul]
    abel

/-- Cardinality verification that length-3 words on $3$ species index $27 \times 27$ matrices. -/
theorem card_word_three_three : Fintype.card (Word 3 3) = 27 := by
  simp

/-- Specialization of three-particle reducibility to $N = 3$ ($27 \times 27$ matrices). -/
theorem threeParticle_reducibility_three_species
    (U : PosVec 3 → ℝ → Matrix (Word 3 3) (Word 3 3) ℂ)
    (hfree : threeParticleFreeODE U) (hbc₁ : threeParticleBC₁ U) (hbc₂ : threeParticleBC₂ U)
    (X : PosVec 3) (t : ℝ) :
    (X 0 < X 1 - 1 ∧ X 1 < X 2 - 1 → threeParticleMasterEqSep U X t) ∧
      (X 1 = X 0 + 1 ∧ X 1 < X 2 - 1 → threeParticleMasterEqAdjLeft U X t) ∧
      (X 0 < X 1 - 1 ∧ X 2 = X 1 + 1 → threeParticleMasterEqAdjRight U X t) ∧
      (X 1 = X 0 + 1 ∧ X 2 = X 1 + 1 → threeParticleMasterEqCluster U X t) :=
  threeParticle_reducibility U hfree hbc₁ hbc₂ X t

end Papers.arxiv_2509_00830
