module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonidas Gkimisis, Igor Pontes Duff, Pawan
   Goyal, Peter Benner, "On the representation of energy-preserving quadratic operators with
   application to Operator Inference", arXiv:2503.10824, https://arxiv.org/abs/2503.10824.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2503_10824.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vectorized Kronecker Constraint Matrices for Appendix A (`𝒜`, `ℬ`, `𝒞`)

This module formalizes the column-major vectorization `vectMat` / `unvectMat`, basis
Kronecker-product identities, index-set decompositions (`ℳ₁`, `ℳ₂`, `EnergyTriple`,
`ReducedSymTriple`, `SkewIndex`), and constraint matrices `𝒜`, `ℬ`, and `𝒞` from Appendix A of
`example.tex` (`arXiv:2503.10824`).

## Main declarations

- `vectMat` and `unvectMat`: column-major vectorization `H_vect` and its inverse.
- `stdBasis`, `kronecker_basis_mulVec_vectMat`, and `kronecker_skew_mulVec_vectMat`: basis
  Kronecker-product identities for quadratic equivalence (`\eqref{eq:equvi_H}`) and skew-symmetry.
- `DiagTriple`, `OffDiagSymTriple`, `EnergyTriple`, `ReducedSymTriple`, `SkewIndex`: constraint
  index sets and exact cardinality formulas.
- `matA`, `matB`, `embedReduced`, and `matC`: constraint matrices `𝒜`, `ℬ`, `𝒞` with
  characterizations `isQuadEquiv_iff_matA_mulVec` and `hasSkewSymmetricBlocks_iff_matC_mulVec`.

## Source correspondence

- `example.tex` (`arXiv:2503.10824`), Appendix A, equations
  `\eqref{eq:skew_symmetric_H}`–`\eqref{eq:SystemEP}` and line 545.

## Formalization Notes

None.
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2503_10824

section VectorizationAndBasisKronecker

variable {n : ℕ} {R : Type*}

/-- Column-major vectorization `H_vect` of `H : Matrix (Fin n) (Fin n × Fin n) R`, placing entry
`H k (i, j)` at index `((i, j), k)`. -/
def vectMat (H : Matrix (Fin n) (Fin n × Fin n) R) : (Fin n × Fin n) × Fin n → R :=
  fun p ↦ H p.2 p.1

/-- Definitional unfolding of `vectMat`. -/
theorem vectMat_def (H : Matrix (Fin n) (Fin n × Fin n) R) :
    vectMat H = fun p ↦ H p.2 p.1 := by
  unfold vectMat; rfl

/-- Entry access for `vectMat H`. -/
@[simp]
theorem vectMat_apply (H : Matrix (Fin n) (Fin n × Fin n) R) (p : (Fin n × Fin n) × Fin n) :
    vectMat H p = H p.2 p.1 := by
  unfold vectMat; rfl

/-- Inverse of column-major vectorization, assembling `v : (Fin n × Fin n) × Fin n → R` back
into `Matrix (Fin n) (Fin n × Fin n) R`. -/
def unvectMat (v : (Fin n × Fin n) × Fin n → R) : Matrix (Fin n) (Fin n × Fin n) R :=
  Matrix.of fun k p ↦ v (p, k)

/-- Definitional unfolding of `unvectMat`. -/
theorem unvectMat_def (v : (Fin n × Fin n) × Fin n → R) :
    unvectMat v = Matrix.of fun k p ↦ v (p, k) := by
  unfold unvectMat; rfl

/-- Entry access for `unvectMat v`. -/
@[simp]
theorem unvectMat_apply (v : (Fin n × Fin n) × Fin n → R) (k : Fin n) (p : Fin n × Fin n) :
    unvectMat v k p = v (p, k) := by
  unfold unvectMat; rfl

/-- `vectMat` is a left inverse to `unvectMat`. -/
@[simp]
theorem vectMat_unvectMat (v : (Fin n × Fin n) × Fin n → R) :
    vectMat (unvectMat v) = v := by
  ext ⟨p, k⟩
  simp

/-- `unvectMat` is a left inverse to `vectMat`. -/
@[simp]
theorem unvectMat_vectMat (H : Matrix (Fin n) (Fin n × Fin n) R) :
    unvectMat (vectMat H) = H := by
  ext k p
  simp

/-- Standard `i`-th basis vector `eᵢ : Fin n → R`. -/
def stdBasis [Zero R] [One R] (i : Fin n) : Fin n → R :=
  Pi.single i 1

/-- Definitional unfolding of `stdBasis`. -/
theorem stdBasis_def [Zero R] [One R] (i : Fin n) :
    stdBasis (R := R) i = Pi.single i 1 := by
  unfold stdBasis; rfl

/-- Diagonal evaluation of `stdBasis`. -/
@[simp]
theorem stdBasis_apply_self [Zero R] [One R] (i : Fin n) :
    stdBasis (R := R) i i = 1 := by
  simp [stdBasis_def]

/-- Off-diagonal evaluation of `stdBasis`. -/
theorem stdBasis_apply_ne [Zero R] [One R] {i j : Fin n} (h : j ≠ i) :
    stdBasis (R := R) i j = 0 := by
  simp [stdBasis_def, h]

/-- Paired cyclic-sum form `\eqref{eq:energy_preserving_appendix}` of `IsCyclicSumZero`. -/
theorem isCyclicSumZero_iff_paired [AddCommMonoid R] (H : Matrix (Fin n) (Fin n × Fin n) R) :
    IsCyclicSumZero H ↔
      ∀ i j k : Fin n,
        (H k (i, j) + H k (j, i)) + (H j (i, k) + H j (k, i)) +
          (H i (j, k) + H i (k, j)) = 0 := by
  rw [isCyclicSumZero_def]
  refine forall₃_congr fun i j k ↦ ?_
  constructor <;> intro h <;>
    simpa only [add_assoc, add_left_comm, add_comm] using h

/-- Basis Kronecker-product identity (line 481 of Appendix A):
`((eᵢᵀ ⊗ eⱼᵀ + eⱼᵀ ⊗ eᵢᵀ) ⊗ eₖᵀ) H_vect = H k (i, j) + H k (j, i)`. -/
theorem kronecker_basis_mulVec_vectMat [CommRing R]
    (H : Matrix (Fin n) (Fin n × Fin n) R) (i j k : Fin n) :
    (((Matrix.replicateRow (Fin 1) (stdBasis (R := R) i) ⊗ₖ
        Matrix.replicateRow (Fin 1) (stdBasis j) +
        Matrix.replicateRow (Fin 1) (stdBasis j) ⊗ₖ
        Matrix.replicateRow (Fin 1) (stdBasis i)) ⊗ₖ
      Matrix.replicateRow (Fin 1) (stdBasis k)) *ᵥ vectMat H) ((0, 0), 0) =
      H k (i, j) + H k (j, i) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.add_apply, Matrix.replicateRow_apply, vectMat_apply]
  have hc : ∀ a b : Fin n,
      (∑ c : Fin n,
        (stdBasis (R := R) i a * stdBasis j b + stdBasis j a * stdBasis i b) *
          stdBasis k c * H c (a, b)) =
        (stdBasis (R := R) i a * stdBasis j b + stdBasis j a * stdBasis i b) * H k (a, b) := by
    intro a b
    rw [Finset.sum_eq_single k]
    · simp
    · intro c _ hck
      rw [stdBasis_apply_ne hck, mul_zero, zero_mul]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  simp_rw [hc, add_mul, Finset.sum_add_distrib]
  have h1 : (∑ a : Fin n, ∑ b : Fin n, stdBasis (R := R) i a * stdBasis j b * H k (a, b)) =
      H k (i, j) := by
    have hb : ∀ a : Fin n,
        (∑ b : Fin n, stdBasis (R := R) i a * stdBasis j b * H k (a, b)) =
          stdBasis (R := R) i a * H k (a, j) := by
      intro a
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj
        rw [stdBasis_apply_ne hbj, mul_zero, zero_mul]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    simp_rw [hb]
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ hai
      rw [stdBasis_apply_ne hai, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h2 : (∑ a : Fin n, ∑ b : Fin n, stdBasis (R := R) j a * stdBasis i b * H k (a, b)) =
      H k (j, i) := by
    have hb : ∀ a : Fin n,
        (∑ b : Fin n, stdBasis (R := R) j a * stdBasis i b * H k (a, b)) =
          stdBasis (R := R) j a * H k (a, i) := by
      intro a
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi
        rw [stdBasis_apply_ne hbi, mul_zero, zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp_rw [hb]
    rw [Finset.sum_eq_single j]
    · simp
    · intro a _ haj
      rw [stdBasis_apply_ne haj, zero_mul]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [h1, h2]

/-- Skew-symmetry Kronecker-product identity (line 545 of Appendix A):
`((eₖᵀ ⊗ (eᵢᵀ ⊗ eⱼᵀ + eⱼᵀ ⊗ eᵢᵀ)) *ᵥ vectMat H) (0, (0, 0)) = H j (k, i) + H i (k, j)`. -/
theorem kronecker_skew_mulVec_vectMat [CommRing R]
    (H : Matrix (Fin n) (Fin n × Fin n) R) (i j k : Fin n) :
    ((Matrix.replicateRow (Fin 1) (stdBasis (R := R) k) ⊗ₖ
        (Matrix.replicateRow (Fin 1) (stdBasis i) ⊗ₖ
          Matrix.replicateRow (Fin 1) (stdBasis j) +
         Matrix.replicateRow (Fin 1) (stdBasis j) ⊗ₖ
          Matrix.replicateRow (Fin 1) (stdBasis i))) *ᵥ
        fun q : Fin n × Fin n × Fin n ↦ vectMat H ((q.1, q.2.1), q.2.2)) (0, (0, 0)) =
      H j (k, i) + H i (k, j) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.add_apply, Matrix.replicateRow_apply, vectMat_apply]
  have ha : ∀ b c : Fin n,
      (∑ a : Fin n,
        stdBasis (R := R) k a * (stdBasis i b * stdBasis j c + stdBasis j b * stdBasis i c) *
          H c (a, b)) =
        (stdBasis (R := R) i b * stdBasis j c + stdBasis j b * stdBasis i c) * H c (k, b) := by
    intro b c
    rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro a _ hak
      rw [stdBasis_apply_ne hak, zero_mul, zero_mul]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [Finset.sum_comm]
  have hinner : ∀ b : Fin n,
      (∑ a : Fin n, ∑ c : Fin n,
        stdBasis (R := R) k a * (stdBasis i b * stdBasis j c + stdBasis j b * stdBasis i c) *
          H c (a, b)) =
        (∑ c : Fin n, stdBasis (R := R) i b * stdBasis j c * H c (k, b)) +
        (∑ c : Fin n, stdBasis (R := R) j b * stdBasis i c * H c (k, b)) := by
    intro b
    rw [Finset.sum_comm]
    simp_rw [ha, add_mul, Finset.sum_add_distrib]
  simp_rw [hinner, Finset.sum_add_distrib]
  have h1 : (∑ b : Fin n, ∑ c : Fin n, stdBasis (R := R) i b * stdBasis j c * H c (k, b)) =
      H j (k, i) := by
    have hc : ∀ b : Fin n,
        (∑ c : Fin n, stdBasis (R := R) i b * stdBasis j c * H c (k, b)) =
          stdBasis (R := R) i b * H j (k, b) := by
      intro b
      rw [Finset.sum_eq_single j]
      · simp
      · intro c _ hcj
        rw [stdBasis_apply_ne hcj, mul_zero, zero_mul]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    simp_rw [hc]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi
      rw [stdBasis_apply_ne hbi, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h2 : (∑ b : Fin n, ∑ c : Fin n, stdBasis (R := R) j b * stdBasis i c * H c (k, b)) =
      H i (k, j) := by
    have hc : ∀ b : Fin n,
        (∑ c : Fin n, stdBasis (R := R) j b * stdBasis i c * H c (k, b)) =
          stdBasis (R := R) j b * H i (k, b) := by
      intro b
      rw [Finset.sum_eq_single i]
      · simp
      · intro c _ hci
        rw [stdBasis_apply_ne hci, mul_zero, zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp_rw [hc]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      rw [stdBasis_apply_ne hbj, zero_mul]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [h1, h2]

end VectorizationAndBasisKronecker

section IndexSetsAndCardinalities

/-- Diagonal index set `ℳ₁ = {(i, j, k) | i = j = k}`. -/
abbrev DiagTriple (n : ℕ) :=
  {t : Fin n × Fin n × Fin n // t.1 = t.2.1 ∧ t.2.1 = t.2.2}

/-- Cardinality `|ℳ₁| = n`. -/
@[simp]
theorem card_diagTriple (n : ℕ) : Fintype.card (DiagTriple n) = n := by
  refine (Fintype.card_of_bijective
    (f := fun i : Fin n ↦ (⟨(i, i, i), rfl, rfl⟩ : DiagTriple n)) ⟨?_, ?_⟩).symm.trans
    (Fintype.card_fin n)
  · intro a b hab
    exact congr_arg (fun t : DiagTriple n ↦ t.1.1) hab
  · rintro ⟨⟨a, b, c⟩, h⟩
    rcases h with ⟨h1, h2⟩
    dsimp only at h1 h2
    subst h1; subst h2
    exact ⟨a, rfl⟩

/-- Off-diagonal symmetric-pair triple index set
`ℳ₂ = {((i, j), k) | i ≤ j ∧ ¬(i = j ∧ j = k)}`. -/
abbrev OffDiagSymTriple (n : ℕ) :=
  {p : (Fin n × Fin n) × Fin n // p.1.1 ≤ p.1.2 ∧ ¬(p.1.1 = p.1.2 ∧ p.1.2 = p.2)}

private abbrev SymPair (n : ℕ) :=
  {q : Fin n × Fin n // q.1 ≤ q.2}

private abbrev StrictPair (n : ℕ) :=
  {q : Fin n × Fin n // q.1 < q.2}

private theorem two_mul_card_symPair (n : ℕ) :
    2 * Fintype.card (SymPair n) = n * (n + 1) := by
  have hbij : Fintype.card (SymPair n ⊕ SymPair n) = Fintype.card ((Fin n × Fin n) ⊕ Fin n) := by
    refine Fintype.card_of_bijective
      (f := fun s : SymPair n ⊕ SymPair n ↦ match s with
        | Sum.inl q => Sum.inl q.1
        | Sum.inr q => if q.1.1 = q.1.2 then Sum.inr q.1.1 else Sum.inl (q.1.2, q.1.1))
      ⟨?_, ?_⟩
    · intro s₁ s₂ hs
      rcases s₁ with ⟨⟨i₁, j₁⟩, h₁⟩ | ⟨⟨i₁, j₁⟩, h₁⟩ <;>
      rcases s₂ with ⟨⟨i₂, j₂⟩, h₂⟩ | ⟨⟨i₂, j₂⟩, h₂⟩ <;>
      dsimp only at hs h₁ h₂
      · simp only [Sum.inl.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩; rfl
      · split_ifs at hs with he₂
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩
        exact absurd (le_antisymm h₁ h₂).symm he₂
      · split_ifs at hs with he₁
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩
        exact absurd (le_antisymm h₁ h₂) he₁
      · split_ifs at hs with he₁ he₂
        · simp only [Sum.inr.injEq] at hs
          subst he₁; subst he₂; subst hs; rfl
        · simp only [Sum.inl.injEq, Prod.mk.injEq] at hs
          rcases hs with ⟨rfl, rfl⟩; rfl
    · rintro (⟨i, j⟩ | i)
      · by_cases hij : i ≤ j
        · exact ⟨Sum.inl ⟨(i, j), hij⟩, rfl⟩
        · have hji : j < i := not_le.mp hij
          refine ⟨Sum.inr ⟨(j, i), le_of_lt hji⟩, ?_⟩
          simp [ne_of_lt hji]
      · exact ⟨Sum.inr ⟨(i, i), le_rfl⟩, by simp⟩
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hbij
  linarith

private theorem two_mul_card_strictPair (n : ℕ) :
    2 * Fintype.card (StrictPair n) = n * (n - 1) := by
  have hsym := two_mul_card_symPair n
  have hsplit : Fintype.card (StrictPair n) + n = Fintype.card (SymPair n) := by
    have hbij := Fintype.card_of_bijective
      (f := fun s : StrictPair n ⊕ Fin n ↦ match s with
        | Sum.inl q => (⟨q.1, le_of_lt q.2⟩ : SymPair n)
        | Sum.inr i => ⟨(i, i), le_rfl⟩)
      ⟨?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_fin] at hbij
      exact hbij
    · intro s₁ s₂ hs
      rcases s₁ with ⟨⟨i₁, j₁⟩, h₁⟩ | i₁ <;>
      rcases s₂ with ⟨⟨i₂, j₂⟩, h₂⟩ | i₂ <;>
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at hs
      · rcases hs with ⟨rfl, rfl⟩; rfl
      · rcases hs with ⟨rfl, rfl⟩; exact absurd h₁ (lt_irrefl _)
      · rcases hs with ⟨rfl, rfl⟩; exact absurd h₂ (lt_irrefl _)
      · rcases hs with ⟨rfl, _⟩; rfl
    · rintro ⟨⟨i, j⟩, hij⟩
      rcases lt_or_eq_of_le hij with hlt | heq
      · exact ⟨Sum.inl ⟨(i, j), hlt⟩, rfl⟩
      · dsimp only at heq
        subst heq
        exact ⟨Sum.inr i, rfl⟩
  cases n with
  | zero =>
    norm_num at hsym hsplit ⊢
  | succ m =>
    have : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [this]
    linarith

/-- Cardinality `|ℳ₂| = n²(n + 1)/2 - n`, written `2 |ℳ₂| + 2n = n²(n + 1)`. -/
theorem card_offDiagSymTriple (n : ℕ) :
    2 * Fintype.card (OffDiagSymTriple n) + 2 * n = n ^ 2 * (n + 1) := by
  have hsplit : Fintype.card (OffDiagSymTriple n) + Fintype.card (DiagTriple n) =
      Fintype.card (SymPair n × Fin n) := by
    rw [← Fintype.card_sum]
    refine Fintype.card_of_bijective
      (f := fun s : OffDiagSymTriple n ⊕ DiagTriple n ↦ match s with
        | Sum.inl p => ((⟨p.1.1, p.2.1⟩ : SymPair n), p.1.2)
        | Sum.inr t => (⟨(t.1.1, t.1.2.1), le_of_eq t.2.1⟩, t.1.2.2))
      ⟨?_, ?_⟩
    · intro s₁ s₂ hs
      rcases s₁ with ⟨⟨⟨i₁, j₁⟩, k₁⟩, hle₁, hne₁⟩ | ⟨⟨i₁, j₁, k₁⟩, h1⟩ <;>
      rcases s₂ with ⟨⟨⟨i₂, j₂⟩, k₂⟩, hle₂, hne₂⟩ | ⟨⟨i₂, j₂, k₂⟩, g1⟩ <;>
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at hs
      · rcases hs with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
      · rcases hs with ⟨⟨rfl, rfl⟩, rfl⟩; exact absurd g1 hne₁
      · rcases hs with ⟨⟨rfl, rfl⟩, rfl⟩; exact absurd h1 hne₂
      · rcases hs with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
    · rintro ⟨⟨⟨i, j⟩, hij⟩, k⟩
      by_cases heq : i = j ∧ j = k
      · exact ⟨Sum.inr ⟨(i, j, k), heq⟩, rfl⟩
      · exact ⟨Sum.inl ⟨((i, j), k), hij, heq⟩, rfl⟩
  rw [card_diagTriple, Fintype.card_prod, Fintype.card_fin] at hsplit
  have hsym := two_mul_card_symPair n
  have hmul : 2 * (Fintype.card (OffDiagSymTriple n) + n) = 2 * Fintype.card (SymPair n) * n := by
    linarith
  rw [hsym] at hmul
  calc 2 * Fintype.card (OffDiagSymTriple n) + 2 * n
      = 2 * (Fintype.card (OffDiagSymTriple n) + n) := by ring
    _ = n * (n + 1) * n := hmul
    _ = n ^ 2 * (n + 1) := by ring

/-- Index set for the linearly independent energy-preservation equations `ℬ H_vect = 0`:
sorted triples `i ≤ j ≤ k` excluding the diagonal `i = j = k`. -/
abbrev EnergyTriple (n : ℕ) :=
  {t : Fin n × Fin n × Fin n // t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ ¬(t.1 = t.2.1 ∧ t.2.1 = t.2.2)}

private def energyEquiv (n : ℕ) :
    StrictPair n ⊕ StrictPair n ⊕ FreeTriple n ≃ EnergyTriple n where
  toFun
    | Sum.inl q => ⟨(q.1.1, q.1.1, q.1.2), le_rfl, le_of_lt q.2, fun h ↦ ne_of_lt q.2 h.2⟩
    | Sum.inr (Sum.inl q) =>
        ⟨(q.1.1, q.1.2, q.1.2), le_of_lt q.2, le_rfl, fun h ↦ ne_of_lt q.2 h.1⟩
    | Sum.inr (Sum.inr t) =>
        ⟨t.1, le_of_lt t.2.1, le_of_lt t.2.2, fun h ↦ ne_of_lt t.2.1 h.1⟩
  invFun t :=
    if h1 : t.1.1 = t.1.2.1 then
      Sum.inl ⟨(t.1.1, t.1.2.2),
        lt_of_le_of_ne (h1 ▸ t.2.2.1) fun h2 : t.1.1 = t.1.2.2 ↦ t.2.2.2 ⟨h1, h1.symm.trans h2⟩⟩
    else if h2 : t.1.2.1 = t.1.2.2 then
      have hab : t.1.1 ≤ t.1.2.1 := t.2.1
      Sum.inr (Sum.inl ⟨(t.1.1, t.1.2.1), lt_of_le_of_ne hab h1⟩)
    else
      have hab : t.1.1 ≤ t.1.2.1 := t.2.1
      have hbc : t.1.2.1 ≤ t.1.2.2 := t.2.2.1
      Sum.inr (Sum.inr ⟨t.1, lt_of_le_of_ne hab h1, lt_of_le_of_ne hbc h2⟩)
  left_inv s := by
    rcases s with ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b, c⟩, hab, hbc⟩
    · simp
    · simp [ne_of_lt hab]
    · simp [ne_of_lt hab, ne_of_lt hbc]
  right_inv t := by
    rcases t with ⟨⟨a, b, c⟩, hab, hbc, hne⟩
    dsimp only
    split_ifs with h1 h2
    · subst h1; rfl
    · subst h2; rfl
    · rfl

private theorem six_mul_choose_three_eq_mul (n : ℕ) :
    6 * Nat.choose n 3 = n * (n - 1) * (n - 2) := by
  have h := six_mul_choose_three n
  rcases n with _ | _ | m
  · norm_num
  · decide
  · have hm1 : m + 2 - 1 = m + 1 := by omega
    have hm2 : m + 2 - 2 = m := by omega
    rw [hm1, hm2]
    linarith

/-- Row count of `ℬ` (line 522 of Appendix A):
`6 |EnergyTriple n| = 6 n(n - 1) + n(n - 1)(n - 2)`. -/
theorem card_energyTriple (n : ℕ) :
    6 * Fintype.card (EnergyTriple n) = 6 * n * (n - 1) + n * (n - 1) * (n - 2) := by
  rw [← Fintype.card_congr (energyEquiv n), Fintype.card_sum, Fintype.card_sum, card_freeTriple]
  have h2 := two_mul_card_strictPair n
  have h3 := six_mul_choose_three_eq_mul n
  linarith

/-- Reduced index set for `𝒜₁` in `\eqref{eq:constraint_1}`, retaining `n(n + 1)(n - 1) / 3`
independent equivalence equations after eliminating `ℬ`. -/
abbrev ReducedSymTriple (n : ℕ) :=
  {p : (Fin n × Fin n) × Fin n //
    (p.1.1 < p.1.2 ∧ p.2 = p.1.1) ∨
    (p.1.1 < p.1.2 ∧ p.2 = p.1.2) ∨
    (p.1.1 < p.1.2 ∧ p.1.2 < p.2) ∨
    (p.1.2 < p.1.1 ∧ p.1.1 < p.2)}

private def reducedEquiv (n : ℕ) :
    StrictPair n ⊕ StrictPair n ⊕ FreeTriple n ⊕ FreeTriple n ≃ ReducedSymTriple n where
  toFun
    | Sum.inl q => ⟨((q.1.1, q.1.2), q.1.1), Or.inl ⟨q.2, rfl⟩⟩
    | Sum.inr (Sum.inl q) => ⟨((q.1.1, q.1.2), q.1.2), Or.inr (Or.inl ⟨q.2, rfl⟩)⟩
    | Sum.inr (Sum.inr (Sum.inl t)) =>
        ⟨((t.1.1, t.1.2.1), t.1.2.2), Or.inr (Or.inr (Or.inl ⟨t.2.1, t.2.2⟩))⟩
    | Sum.inr (Sum.inr (Sum.inr t)) =>
        ⟨((t.1.2.1, t.1.1), t.1.2.2), Or.inr (Or.inr (Or.inr ⟨t.2.1, t.2.2⟩))⟩
  invFun p :=
    if h1 : p.1.1.1 < p.1.1.2 ∧ p.1.2 = p.1.1.1 then
      Sum.inl ⟨p.1.1, h1.1⟩
    else if h2 : p.1.1.1 < p.1.1.2 ∧ p.1.2 = p.1.1.2 then
      Sum.inr (Sum.inl ⟨p.1.1, h2.1⟩)
    else if h3 : p.1.1.1 < p.1.1.2 ∧ p.1.1.2 < p.1.2 then
      Sum.inr (Sum.inr (Sum.inl ⟨(p.1.1.1, p.1.1.2, p.1.2), h3.1, h3.2⟩))
    else
      Sum.inr (Sum.inr (Sum.inr ⟨(p.1.1.2, p.1.1.1, p.1.2),
        by rcases p.2 with h | h | h | h <;> [exact absurd h h1; exact absurd h h2;
          exact absurd h h3; exact h.1],
        by rcases p.2 with h | h | h | h <;> [exact absurd h h1; exact absurd h h2;
          exact absurd h h3; exact h.2]⟩))
  left_inv s := by
    rcases s with ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩ |
      ⟨⟨a, b, c⟩, hab, hbc⟩ | ⟨⟨a, b, c⟩, hab, hbc⟩
    · simp [hab]
    · simp [hab, ne_of_gt hab]
    · simp [hab, hbc, ne_of_gt hbc, ne_of_gt (lt_trans hab hbc)]
    · simp [lt_asymm hab]
  right_inv p := by
    rcases p with ⟨⟨⟨i, j⟩, k⟩, hp⟩
    dsimp only
    split_ifs with h1 h2 h3
    · rcases h1 with ⟨_, rfl⟩; rfl
    · rcases h2 with ⟨_, rfl⟩; rfl
    · rfl
    · rcases hp with h | h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact absurd h h3
      · rfl

/-- Row count of `𝒜₁` (line 537 of Appendix A):
`3 |ReducedSymTriple n| = n(n + 1)(n - 1)`. -/
theorem card_reducedSymTriple (n : ℕ) :
    3 * Fintype.card (ReducedSymTriple n) = n * (n + 1) * (n - 1) := by
  rw [← Fintype.card_congr (reducedEquiv n), Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
    card_freeTriple]
  have h2 := two_mul_card_strictPair n
  have h3 := six_mul_choose_three_eq_mul n
  rcases n with _ | _ | m
  · have hs0 : Fintype.card (StrictPair 0) = 0 := Fintype.card_eq_zero
    norm_num [hs0]
  · have hs1 : Fintype.card (StrictPair 1) = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun ⟨⟨a, b⟩, hab⟩ ↦ by omega⟩
    have hc1 : Nat.choose 1 3 = 0 := by decide
    norm_num [hs1, hc1]
  · have hm1 : m + 2 - 1 = m + 1 := by omega
    have hm2 : m + 2 - 2 = m := by omega
    rw [hm1] at h2 h3 ⊢
    rw [hm2] at h3
    have hpoly :
        3 * ((m + 2) * (m + 1)) + ((m + 2) * (m + 1) * m) = (m + 2) * (m + 2 + 1) * (m + 1) := by
      ring
    linarith

/-- Row index type for skew-symmetry constraints `𝒞 H_vect = 0` (`Fin n × {p // p.1 ≤ p.2}`). -/
abbrev SkewIndex (n : ℕ) :=
  Fin n × {p : Fin n × Fin n // p.1 ≤ p.2}

/-- Row count of `𝒞` (line 539 of Appendix A): `2 |SkewIndex n| = n²(n + 1)`. -/
theorem card_skewIndex (n : ℕ) :
    2 * Fintype.card (SkewIndex n) = n ^ 2 * (n + 1) := by
  rw [Fintype.card_prod, Fintype.card_fin]
  have hsym := two_mul_card_symPair n
  calc 2 * (n * Fintype.card (SymPair n))
      = n * (2 * Fintype.card (SymPair n)) := by ring
    _ = n * (n * (n + 1)) := by rw [hsym]
    _ = n ^ 2 * (n + 1) := by ring

end IndexSetsAndCardinalities

section ConstraintMatricesAndElimination

variable {n : ℕ} {R : Type*}

private def rowPair [Zero R] [One R] [Add R] (p : (Fin n × Fin n) × Fin n)
    (c : (Fin n × Fin n) × Fin n) : R :=
  (if c = p then 1 else 0) + (if c = ((p.1.2, p.1.1), p.2) then 1 else 0)

private lemma rowPair_swap [Zero R] [One R] [AddCommMagma R] (i j k : Fin n)
    (c : (Fin n × Fin n) × Fin n) :
    rowPair (R := R) ((j, i), k) c = rowPair ((i, j), k) c := by
  unfold rowPair
  exact add_comm _ _

/-- Quadratic-equivalence constraint matrix `𝒜` (`\eqref{eq:equvi_H_Aform}`), whose row
`p = ((i, j), k) ∈ OffDiagSymTriple n` maps `v` to `v ((i, j), k) + v ((j, i), k)`. -/
def matA [Zero R] [One R] [Add R] :
    Matrix (OffDiagSymTriple n) ((Fin n × Fin n) × Fin n) R :=
  Matrix.of fun p c ↦ rowPair p.1 c

/-- Definitional unfolding of `matA`. -/
theorem matA_def [Zero R] [One R] [Add R] :
    matA (n := n) (R := R) = Matrix.of fun p c ↦
      (if c = p.1 then 1 else 0) + (if c = ((p.1.1.2, p.1.1.1), p.1.2) then 1 else 0) := by
  unfold matA rowPair; rfl

/-- Entry access for `matA`. -/
@[simp]
theorem matA_apply [Zero R] [One R] [Add R]
    (p : OffDiagSymTriple n) (c : (Fin n × Fin n) × Fin n) :
    matA (R := R) p c =
      (if c = p.1 then 1 else 0) + (if c = ((p.1.1.2, p.1.1.1), p.1.2) then 1 else 0) := by
  unfold matA rowPair; rfl

/-- Matrix-vector product `(matA *ᵥ v) p = v ((i, j), k) + v ((j, i), k)`. -/
@[simp]
theorem matA_mulVec [Semiring R]
    (v : (Fin n × Fin n) × Fin n → R) (p : OffDiagSymTriple n) :
    (matA (R := R) *ᵥ v) p = v p.1 + v ((p.1.1.2, p.1.1.1), p.1.2) := by
  simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]

/-- For energy-preserving operators (`IsCyclicSumZero`), quadratic equivalence `\eqref{equiv}` is
captured by `𝒜 H_vect = 𝒜 H'_vect` (`\eqref{eq:equvi_H_Aform}`). -/
theorem isQuadEquiv_iff_matA_mulVec [CommRing R] [IsDomain R] [NeZero (6 : R)]
    {H H' : Matrix (Fin n) (Fin n × Fin n) R}
    (hH : IsCyclicSumZero H) (hH' : IsCyclicSumZero H') :
    IsQuadEquiv H H' ↔ matA *ᵥ vectMat H = matA *ᵥ vectMat H' := by
  have h2 : NeZero (2 : R) := ⟨fun h0 ↦ NeZero.ne (6 : R) (by
    calc (6 : R) = 3 * 2 := by norm_num
      _ = 0 := by rw [h0, mul_zero])⟩
  rw [isQuadEquiv_iff_dualPerm]
  constructor
  · intro hperm
    ext ⟨⟨⟨i, j⟩, k⟩, _⟩
    simp only [matA_mulVec, vectMat_apply]
    exact (hperm i j k).symm
  · intro hmat i j k
    by_cases heq : i = j ∧ j = k
    · rcases heq with ⟨rfl, rfl⟩
      rw [isCyclicSumZero_def] at hH hH'
      have h61 : (6 : R) * H i (i, i) = 0 := by
        calc (6 : R) * H i (i, i)
            = H i (i, i) + H i (i, i) + H i (i, i) +
              H i (i, i) + H i (i, i) + H i (i, i) := by ring
          _ = 0 := hH i i i
      have h62 : (6 : R) * H' i (i, i) = 0 := by
        calc (6 : R) * H' i (i, i)
            = H' i (i, i) + H' i (i, i) + H' i (i, i) +
              H' i (i, i) + H' i (i, i) + H' i (i, i) := by ring
          _ = 0 := hH' i i i
      have h01 : H i (i, i) = 0 := (mul_eq_zero.mp h61).resolve_left (NeZero.ne 6)
      have h02 : H' i (i, i) = 0 := (mul_eq_zero.mp h62).resolve_left (NeZero.ne 6)
      rw [h01, h02]
    · rcases le_total i j with hij | hji
      · let hp : OffDiagSymTriple n := ⟨((i, j), k), hij, heq⟩
        have hrow := congr_fun hmat hp
        simp only [hp, matA_mulVec, vectMat_apply] at hrow
        exact hrow.symm
      · have hne' : ¬(j = i ∧ i = k) := fun h ↦ heq ⟨h.1.symm, h.1.trans h.2⟩
        let hp : OffDiagSymTriple n := ⟨((j, i), k), hji, hne'⟩
        have hrow := congr_fun hmat hp
        simp only [hp, matA_mulVec, vectMat_apply] at hrow
        rw [add_comm (H' k (i, j)), add_comm (H k (i, j))]
        exact hrow.symm

/-- Energy-preservation constraint matrix `ℬ` (`\eqref{eq:SystemEP}`), whose row
`t = (i, j, k) ∈ EnergyTriple n` sums the six cyclic-permutation entries of `v`. -/
def matB [Zero R] [One R] [Add R] :
    Matrix (EnergyTriple n) ((Fin n × Fin n) × Fin n) R :=
  Matrix.of fun t c ↦
    rowPair ((t.1.1, t.1.2.1), t.1.2.2) c +
    rowPair ((t.1.1, t.1.2.2), t.1.2.1) c +
    rowPair ((t.1.2.1, t.1.2.2), t.1.1) c

/-- Definitional unfolding of `matB`. -/
theorem matB_def [Zero R] [One R] [AddSemigroup R] :
    matB (n := n) (R := R) = Matrix.of fun t c ↦
      (if c = ((t.1.1, t.1.2.1), t.1.2.2) then 1 else 0) +
      (if c = ((t.1.2.1, t.1.1), t.1.2.2) then 1 else 0) +
      (if c = ((t.1.1, t.1.2.2), t.1.2.1) then 1 else 0) +
      (if c = ((t.1.2.2, t.1.1), t.1.2.1) then 1 else 0) +
      (if c = ((t.1.2.1, t.1.2.2), t.1.1) then 1 else 0) +
      (if c = ((t.1.2.2, t.1.2.1), t.1.1) then 1 else 0) := by
  unfold matB rowPair
  ext t c
  simp only [Matrix.of_apply, add_assoc]

/-- Entry access for `matB`. -/
@[simp]
theorem matB_apply [Zero R] [One R] [AddSemigroup R]
    (t : EnergyTriple n) (c : (Fin n × Fin n) × Fin n) :
    matB (R := R) t c =
      (if c = ((t.1.1, t.1.2.1), t.1.2.2) then 1 else 0) +
      (if c = ((t.1.2.1, t.1.1), t.1.2.2) then 1 else 0) +
      (if c = ((t.1.1, t.1.2.2), t.1.2.1) then 1 else 0) +
      (if c = ((t.1.2.2, t.1.1), t.1.2.1) then 1 else 0) +
      (if c = ((t.1.2.1, t.1.2.2), t.1.1) then 1 else 0) +
      (if c = ((t.1.2.2, t.1.2.1), t.1.1) then 1 else 0) := by
  rw [matB_def, Matrix.of_apply]

/-- Matrix-vector product `(matB *ᵥ v) t`. -/
@[simp]
theorem matB_mulVec [Semiring R]
    (v : (Fin n × Fin n) × Fin n → R) (t : EnergyTriple n) :
    (matB (R := R) *ᵥ v) t =
      v ((t.1.1, t.1.2.1), t.1.2.2) + v ((t.1.2.1, t.1.1), t.1.2.2) +
      v ((t.1.1, t.1.2.2), t.1.2.1) + v ((t.1.2.2, t.1.1), t.1.2.1) +
      v ((t.1.2.1, t.1.2.2), t.1.1) + v ((t.1.2.2, t.1.2.1), t.1.1) := by
  simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]

/-- Any `IsCyclicSumZero` operator satisfies `ℬ H_vect = 0`. -/
theorem IsCyclicSumZero.matB_mulVec_eq_zero [Semiring R]
    {H : Matrix (Fin n) (Fin n × Fin n) R} (hH : IsCyclicSumZero H) :
    matB *ᵥ vectMat H = 0 := by
  rw [isCyclicSumZero_def] at hH
  ext ⟨⟨i, j, k⟩, _⟩
  simp only [matB_mulVec, vectMat_apply, Pi.zero_apply]
  have hc := hH i j k
  calc H k (i, j) + H k (j, i) + H j (i, k) + H j (k, i) + H i (j, k) + H i (k, j)
      = H j (i, k) + H k (i, j) + H i (j, k) + H k (j, i) + H i (k, j) + H j (k, i) := by
        simp only [add_assoc, add_left_comm, add_comm]
    _ = 0 := hc

/-- Embedding of `ReducedSymTriple n` into `OffDiagSymTriple n` selecting the retained rows
of `𝒜`. -/
def embedReduced (p : ReducedSymTriple n) : OffDiagSymTriple n :=
  if h : p.1.1.1 ≤ p.1.1.2 then
    ⟨p.1, h, fun heq ↦ by
      rcases p.2 with h1 | h1 | h1 | h1
      · exact ne_of_lt h1.1 heq.1
      · exact ne_of_lt h1.1 heq.1
      · exact ne_of_lt h1.1 heq.1
      · exact not_le_of_gt h1.1 h⟩
  else
    ⟨((p.1.1.1, p.1.2), p.1.1.2),
      by rcases p.2 with h1 | h1 | h1 | h1
         · exact absurd (le_of_lt h1.1) h
         · exact absurd (le_of_lt h1.1) h
         · exact absurd (le_of_lt h1.1) h
         · exact le_of_lt h1.2,
      fun heq ↦ by
        rcases p.2 with h1 | h1 | h1 | h1
        · exact absurd (le_of_lt h1.1) h
        · exact absurd (le_of_lt h1.1) h
        · exact absurd (le_of_lt h1.1) h
        · exact ne_of_lt h1.2 heq.1⟩

/-- Underlying triple of `embedReduced p` when `p.1.1.1 ≤ p.1.1.2`. -/
@[simp]
theorem embedReduced_val_of_le {p : ReducedSymTriple n} (h : p.1.1.1 ≤ p.1.1.2) :
    (embedReduced p).1 = p.1 := by
  unfold embedReduced
  simp [h]

/-- Underlying triple of `embedReduced p` when `¬p.1.1.1 ≤ p.1.1.2`. -/
@[simp]
theorem embedReduced_val_of_not_le {p : ReducedSymTriple n} (h : ¬p.1.1.1 ≤ p.1.1.2) :
    (embedReduced p).1 = ((p.1.1.1, p.1.2), p.1.1.2) := by
  unfold embedReduced
  simp [h]


/-- Block skew-symmetry constraint matrix `𝒞` (line 545 of Appendix A), whose row
`(k, (i, j)) ∈ SkewIndex n` maps `v` to `v ((k, i), j) + v ((k, j), i)`. -/
def matC [Zero R] [One R] [Add R] :
    Matrix (SkewIndex n) ((Fin n × Fin n) × Fin n) R :=
  Matrix.of fun s c ↦
    (if c = ((s.1, s.2.1.1), s.2.1.2) then 1 else 0) +
    (if c = ((s.1, s.2.1.2), s.2.1.1) then 1 else 0)

/-- Definitional unfolding of `matC`. -/
theorem matC_def [Zero R] [One R] [Add R] :
    matC (n := n) (R := R) = Matrix.of fun s c ↦
      (if c = ((s.1, s.2.1.1), s.2.1.2) then 1 else 0) +
      (if c = ((s.1, s.2.1.2), s.2.1.1) then 1 else 0) := by
  unfold matC; rfl

/-- Entry access for `matC`. -/
@[simp]
theorem matC_apply [Zero R] [One R] [Add R]
    (s : SkewIndex n) (c : (Fin n × Fin n) × Fin n) :
    matC (R := R) s c =
      (if c = ((s.1, s.2.1.1), s.2.1.2) then 1 else 0) +
      (if c = ((s.1, s.2.1.2), s.2.1.1) then 1 else 0) := by
  unfold matC; rfl

/-- Matrix-vector product `(matC *ᵥ v) (k, (i, j)) = v ((k, i), j) + v ((k, j), i)`. -/
@[simp]
theorem matC_mulVec [Semiring R]
    (v : (Fin n × Fin n) × Fin n → R) (s : SkewIndex n) :
    (matC (R := R) *ᵥ v) s = v ((s.1, s.2.1.1), s.2.1.2) + v ((s.1, s.2.1.2), s.2.1.1) := by
  simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]

/-- Characterization of block skew-symmetry `\eqref{eq:skew_symmetric_H}` as `𝒞 H_vect = 0`. -/
theorem hasSkewSymmetricBlocks_iff_matC_mulVec [CommRing R]
    {H : Matrix (Fin n) (Fin n × Fin n) R} :
    HasSkewSymmetricBlocks H ↔ matC *ᵥ vectMat H = 0 := by
  rw [hasSkewSymmetricBlocks_iff]
  constructor
  · intro hskew
    ext ⟨k, ⟨⟨i, j⟩, _⟩⟩
    simp only [matC_mulVec, vectMat_apply, Pi.zero_apply]
    rw [hskew k j i]
    abel
  · intro hC i j k
    rcases le_total j k with hjk | hkj
    · have hrow := congr_fun hC (i, ⟨(j, k), hjk⟩)
      simp only [matC_mulVec, vectMat_apply, Pi.zero_apply] at hrow
      exact eq_neg_of_add_eq_zero_left hrow
    · have hrow := congr_fun hC (i, ⟨(k, j), hkj⟩)
      simp only [matC_mulVec, vectMat_apply, Pi.zero_apply] at hrow
      exact eq_neg_of_add_eq_zero_right hrow


end ConstraintMatricesAndElimination

end Papers.arxiv_2503_10824
