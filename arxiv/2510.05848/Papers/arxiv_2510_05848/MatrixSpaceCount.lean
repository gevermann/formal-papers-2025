module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Civino and Valerio Fedele,
   "Classification of small binary bibraces via bilinear maps", arXiv:2510.05848 (v1),
   https://arxiv.org/abs/2510.05848v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.Matrix.SkewTracePairing
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Binary Skew-Symmetric Matrix Spaces and Structure Enumeration

This module develops the linear-algebraic and enumerative theory of binary skew-symmetric
(zero-diagonal symmetric) matrix spaces over $\mathbb{F}_2 = \mathrm{ZMod}\,2$, their horizontal
concatenations, joint radicals, nondegenerate subspaces, and exact structure counts up to
dimension $8$:

1. **Binary skew-symmetric matrix space $\Lambda_m$**: `AltMatrixF2` specializes
   `Matrix.altMatrixSubmodule (Fin m) (ZMod 2)` with elementary basis matrices
   `stdAltBasisF2` ($E_{ij} = e_{ij} + e_{ji}$), strict-upper coordinate isomorphism
   `altMatrixF2StrictUpperEquiv`, dimension $\binom{m}{2}$ (`finrank_altMatrixF2`),
   and cardinality $2^{\binom{m}{2}}$ (`natCard_altMatrixF2`).
2. **Horizontal concatenation and joint radicals**: `altHorizConcat` and
   `altSeqRadical` satisfy the rank-radical complementarity law
   `rank_altHorizConcat_add_finrank_radical`, the full-rank nondegeneracy equivalence
   `rank_altHorizConcat_eq_iff_radical_eq_bot`, the span-radical identity
   `altSubspaceRadical_span_range` for `altSubspaceRadical` and
   `IsNondegenerateAltSubspace`, and the pairwise rank identity
   `rank_altHorizConcat_pair_eq_triple` for triples $(B_1, B_2, B_1 + B_2)$.
3. **Structure counting and radical partition**: `sCount`, `tCount`, and
   `nondegAltSubspaceCount` satisfy the Gaussian binomial and product formulas
   (`tCount_eq_qBinom`, `tCount_mul_prod_eq_prod`, `tCount_eq_div_prod`),
   the **Radical Partition Theorem** `sum_qBinom_mul_sCount`, small-rank and odd-dimension
   vanishing laws (`sCount_zero_left`, `sCount_one_left`, `sCount_two_left`,
   `sCount_one_right_of_odd`), and the nondegenerate subspace-dimension decomposition
   `sCount_eq_sum_nondegAltSubspaceCount`.
4. **Computable recurrence and exact enumerations up to dimension $8$**: `sCountRec`
   provides a computable recurrence mirror (`sCount_eq_sCountRec`), yielding exact
   evaluations of all $18$ admissible $(t_{m,d}, s_{m,d})$ parameter pairs for $3 \le m + d \le 8$,
   the counts `nondegAltSubspaceCount` for $3 \le m \le 6$ including the $168{,}732{,}256$
   nondegenerate planes in $\Lambda_6$ (`nondegAltSubspaceCount_six_two`), and the total
   nontrivial operation counts $105$ in dimension $4$ and $117{,}833{,}335{,}446{,}015 \in
   (2^{46}, 2^{47})$ in dimension $8$ (`nontrivialStructureCount_four`,
   `nontrivialStructureCount_eight`, `nontrivialStructureCount_eight_bounds`).

## Main declarations

* **Binary skew-symmetric matrices $\Lambda_m$**: `AltMatrixF2`, `stdAltBasisF2`,
  `coe_stdAltBasisF2`, `transpose_coe_altMatrixF2`,
  `altMatrixF2StrictUpperEquiv`, `finrank_altMatrixF2`,
  `natCard_altMatrixF2`.
* **Horizontal concatenation & joint radicals**: `altHorizConcat`, `altSeqRadical`,
  `ker_mulVecLin_transpose_altHorizConcat`,
  `rank_altHorizConcat_add_finrank_radical`,
  `rank_altHorizConcat_eq_iff_radical_eq_bot`, `altSubspaceRadical`,
  `IsNondegenerateAltSubspace`, `altSubspaceRadical_span_range`,
  `rank_altHorizConcat_pair_eq_triple`.
* **Counting functions & structural identities**: `sCount`, `tCount`,
  `nondegAltSubspaceCount`, `tCount_eq_qBinom`,
  `prod_two_pow_sub_two_pow_pos`, `tCount_mul_prod_eq_prod`,
  `tCount_eq_div_prod`, `sum_qBinom_mul_sCount`, `sCount_zero_left`,
  `sCount_one_left`, `sCount_two_left`, `sCount_one_right_of_odd`,
  `sCount_eq_sum_nondegAltSubspaceCount`.
* **Computable mirror & exact enumerations**: `sCountRec`, `sCount_eq_sCountRec`,
  `nontrivialStructureCount`, `nontrivialStructureCount_four`,
  `nontrivialStructureCount_eight`, `nontrivialStructureCount_eight_bounds`,
  `nondegAltSubspaceCount_six_two`,
  `six_mul_nondegAltSubspaceCount_six_two_add_three_mul_six_one`, and all $18$ parameter
  evaluations `tCount_*` / `sCount_*`.

## Source correspondence

Corresponds to `SmallBibracesClassification.tex` (`arXiv:2510.05848`
v1):
* Section 1 (Introduction, lines 57–68): `nontrivialStructureCount`,
  `nontrivialStructureCount_four`, `nontrivialStructureCount_eight`,
  `nontrivialStructureCount_eight_bounds`.
* Section 2.1 (Representation via skew-symmetric matrices and bilinear maps, lines 136–164):
  `AltMatrixF2`, `finrank_altMatrixF2`, `natCard_altMatrixF2`,
  `altHorizConcat`, `altSeqRadical`,
  `rank_altHorizConcat_add_finrank_radical`,
  `rank_altHorizConcat_eq_iff_radical_eq_bot`.
* Section 3 (`\label{sect:count}`, lines 165–231, Table `\label{tab:num}`): `sCount`,
  `tCount`, `tCount_eq_qBinom`, `tCount_mul_prod_eq_prod`,
  `tCount_eq_div_prod`, `sum_qBinom_mul_sCount`, `sCount_one_right_of_odd`,
  `sCountRec`, `sCount_eq_sCountRec`, and all $18$ `tCount_*` /
  `sCount_*` row theorems.
* Section 3.1 (Primitive binary alternating algebras, lines 283–286): `stdAltBasisF2`,
  `coe_stdAltBasisF2`.
* Section 3.3 (Binary alternating algebras with $2$-dimensional annihilator, lines 426–431,
  Table `\label{tab:nondeg}`): `altSubspaceRadical`, `IsNondegenerateAltSubspace`,
  `nondegAltSubspaceCount`, `rank_altHorizConcat_pair_eq_triple`,
  `sCount_eq_sum_nondegAltSubspaceCount`, `nondegAltSubspaceCount_six_one`,
  `nondegAltSubspaceCount_six_two`,
  `six_mul_nondegAltSubspaceCount_six_two_add_three_mul_six_one`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2510_05848

open Matrix

/-! ### 1. Binary Skew-Symmetric Matrix Space $\Lambda_m$ -/

/-- The $\mathbb{F}_2$-vector space $\Lambda_m$ of $m \times m$ alternating (zero-diagonal
symmetric) matrices over $\mathrm{ZMod}\,2$, defined as a specialization of
`Matrix.altMatrixSubmodule`. -/
abbrev AltMatrixF2 (m : ℕ) : Submodule (ZMod 2) (Matrix (Fin m) (Fin m) (ZMod 2)) :=
  altMatrixSubmodule (Fin m) (ZMod 2)

private lemma zmod_two_neg_eq_self (x : ZMod 2) : -x = x := by
  revert x; decide

private lemma matrix_zmod_two_neg_eq_self {ι κ : Type*} (M : Matrix ι κ (ZMod 2)) : -M = M := by
  ext i j
  exact zmod_two_neg_eq_self (M i j)

/-- Every matrix $B \in \Lambda_m$ over $\mathbb{F}_2$ is symmetric: $B^{\mathsf{T}} = B$. -/
@[simp]
theorem transpose_coe_altMatrixF2 {m : ℕ} (B : AltMatrixF2 m) : B.1ᵀ = B.1 := by
  rw [(mem_altMatrixSubmodule_iff.mp B.2).1, matrix_zmod_two_neg_eq_self]

/-- Every matrix $B \in \Lambda_m$ has zero diagonal: $B_{i,i} = 0$. -/
@[simp]
theorem coe_altMatrixF2_diag {m : ℕ} (B : AltMatrixF2 m) (i : Fin m) : B.1 i i = 0 :=
  (mem_altMatrixSubmodule_iff.mp B.2).2 i

/-- Off-diagonal symmetry $B_{j,i} = B_{i,j}$ for $B \in \Lambda_m$ over $\mathbb{F}_2$. -/
theorem coe_altMatrixF2_symm {m : ℕ} (B : AltMatrixF2 m) (i j : Fin m) : B.1 j i = B.1 i j := by
  simpa only [transpose_apply] using congrFun (congrFun (transpose_coe_altMatrixF2 B) i) j

/-- The elementary binary skew-symmetric matrix $E_{ij} = e_{ij} + e_{ji} \in \Lambda_m$ for
$i, j \in \mathrm{Fin}\,m$. -/
def stdAltBasisF2 {m : ℕ} (i j : Fin m) : AltMatrixF2 m :=
  altBasisMatrixSubmodule i j

/-- Definitional unfolding of `Matrix.stdAltBasisF2` in terms of `Matrix.altBasisMatrixSubmodule`.
-/
theorem stdAltBasisF2_def {m : ℕ} (i j : Fin m) :
    stdAltBasisF2 i j = (altBasisMatrixSubmodule i j : AltMatrixF2 m) :=
  rfl

/-- Over $\mathbb{F}_2$, the underlying matrix of `Matrix.stdAltBasisF2 i j` equals the sum of
elementary matrix units $e_{ij} + e_{ji}$. -/
@[simp, grind =]
theorem coe_stdAltBasisF2 {m : ℕ} (i j : Fin m) :
    (stdAltBasisF2 i j).1 = Matrix.single i j 1 + Matrix.single j i 1 := by
  rw [stdAltBasisF2_def, coe_altBasisMatrixSubmodule, altBasisMatrix_def, sub_eq_add_neg,
    matrix_zmod_two_neg_eq_self]

@[simp]
theorem stdAltBasisF2_self {m : ℕ} (i : Fin m) : stdAltBasisF2 i i = 0 :=
  altBasisMatrixSubmodule_self i

/-- Symmetry `stdAltBasisF2 j i = stdAltBasisF2 i j` over $\mathbb{F}_2$. -/
theorem stdAltBasisF2_swap {m : ℕ} (i j : Fin m) : stdAltBasisF2 j i = stdAltBasisF2 i j := by
  apply Subtype.ext
  rw [coe_stdAltBasisF2, coe_stdAltBasisF2, add_comm]

/-- Canonical $\mathbb{F}_2$-linear equivalence between $\Lambda_m$ (`Matrix.AltMatrixF2 m`) and
strict-upper-triangular coordinate functions $\{p : \mathrm{Fin}\,m \times \mathrm{Fin}\,m \mid
p_1 < p_2\} \to \mathrm{ZMod}\,2$, sending $B$ to $(i, j) \mapsto B_{i,j}$. -/
def altMatrixF2StrictUpperEquiv (m : ℕ) :
    AltMatrixF2 m ≃ₗ[ZMod 2] ({p : Fin m × Fin m // p.1 < p.2} → ZMod 2) where
  toFun B p := B.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨Matrix.ofStrictUpper f,
      mem_altMatrixSubmodule_iff.mpr
        ⟨Matrix.transpose_ofStrictUpper f, Matrix.ofStrictUpper_apply_diag f⟩⟩
  left_inv B := Subtype.ext <| by
    have hB := mem_altMatrixSubmodule_iff.mp B.2
    exact Matrix.ext_of_lt_of_transpose_eq_neg
      (Matrix.transpose_ofStrictUpper _) hB.1
      (Matrix.ofStrictUpper_apply_diag _) hB.2
      fun i j hij ↦ Matrix.ofStrictUpper_apply_of_lt _ ⟨(i, j), hij⟩
  right_inv f := funext (Matrix.ofStrictUpper_apply_of_lt f)

@[simp, grind =]
theorem altMatrixF2StrictUpperEquiv_apply {m : ℕ} (B : AltMatrixF2 m)
    (p : {p : Fin m × Fin m // p.1 < p.2}) :
    altMatrixF2StrictUpperEquiv m B p = B.1 p.1.1 p.1.2 :=
  rfl

@[simp, grind =]
theorem coe_altMatrixF2StrictUpperEquiv_symm_apply {m : ℕ}
    (f : {p : Fin m × Fin m // p.1 < p.2} → ZMod 2) :
    ((altMatrixF2StrictUpperEquiv m).symm f : Matrix (Fin m) (Fin m) (ZMod 2)) =
      Matrix.ofStrictUpper f :=
  rfl

/-- The $\mathbb{F}_2$-dimension of the binary skew-symmetric matrix space $\Lambda_m$ is
$\binom{m}{2}$. -/
theorem finrank_altMatrixF2 (m : ℕ) :
    Module.finrank (ZMod 2) (AltMatrixF2 m) = m.choose 2 := by
  rw [(altMatrixF2StrictUpperEquiv m).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

/-- The cardinality of the binary skew-symmetric matrix space $\Lambda_m$ is $2^{\binom{m}{2}}$. -/
theorem natCard_altMatrixF2 (m : ℕ) :
    Nat.card (AltMatrixF2 m) = 2 ^ m.choose 2 := by
  rw [Nat.card_congr (altMatrixF2StrictUpperEquiv m).toEquiv, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_product_filter_lt,
    Fintype.card_fin]

/-! ### 2. Horizontal Concatenation, Joint Radical, and Nondegenerate Subspaces -/

/-- Horizontal concatenation $[B_1 \mid \dots \mid B_d]$ of a $d$-tuple of binary skew-symmetric
$m \times m$ matrices, represented as an $m \times (\mathrm{Fin}\,d \times \mathrm{Fin}\,m)$ matrix
over $\mathbb{F}_2$. -/
def altHorizConcat {m d : ℕ} (B : Fin d → AltMatrixF2 m) :
    Matrix (Fin m) (Fin d × Fin m) (ZMod 2) :=
  fun i p ↦ (B p.1).1 i p.2

/-- Definitional equation for `Matrix.altHorizConcat`. -/
theorem altHorizConcat_def {m d : ℕ} (B : Fin d → AltMatrixF2 m) :
    altHorizConcat B = fun i (p : Fin d × Fin m) ↦ (B p.1).1 i p.2 :=
  rfl

@[simp, grind =]
theorem altHorizConcat_apply {m d : ℕ} (B : Fin d → AltMatrixF2 m) (i : Fin m)
    (p : Fin d × Fin m) :
    altHorizConcat B i p = (B p.1).1 i p.2 :=
  rfl

/-- The joint radical $\bigcap_{k=1}^d \ker(B_k) \le \mathbb{F}_2^m$ of a $d$-tuple of binary
skew-symmetric matrices $B : \mathrm{Fin}\,d \to \Lambda_m$. -/
def altSeqRadical {m d : ℕ} (B : Fin d → AltMatrixF2 m) :
    Submodule (ZMod 2) (Fin m → ZMod 2) :=
  ⨅ k : Fin d, LinearMap.ker (Matrix.mulVecLin (B k).1)

/-- Definitional equation for `Matrix.altSeqRadical`. -/
theorem altSeqRadical_def {m d : ℕ} (B : Fin d → AltMatrixF2 m) :
    altSeqRadical B = ⨅ k : Fin d, LinearMap.ker (Matrix.mulVecLin (B k).1) :=
  rfl

@[simp, grind =]
theorem mem_altSeqRadical_iff {m d : ℕ} {B : Fin d → AltMatrixF2 m} {v : Fin m → ZMod 2} :
    v ∈ altSeqRadical B ↔ ∀ k : Fin d, (B k).1 *ᵥ v = 0 := by
  simp [altSeqRadical_def, Submodule.mem_iInf, LinearMap.mem_ker]

/-- The kernel of left multiplication by the transpose `(altHorizConcat B)ᵀ` coincides with the
joint radical `Matrix.altSeqRadical B`. -/
theorem ker_mulVecLin_transpose_altHorizConcat {m d : ℕ} (B : Fin d → AltMatrixF2 m) :
    LinearMap.ker (Matrix.mulVecLin (altHorizConcat B)ᵀ) = altSeqRadical B := by
  ext v
  simp only [LinearMap.mem_ker, mulVecLin_apply, mem_altSeqRadical_iff, funext_iff, Prod.forall,
    Pi.zero_apply, mulVec, dotProduct, transpose_apply, altHorizConcat_apply]
  refine forall_congr' fun k ↦ forall_congr' fun j ↦ ?_
  have hsymm : ∑ i : Fin m, (B k).1 i j * v i = ∑ i : Fin m, (B k).1 j i * v i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [coe_altMatrixF2_symm (B k) i j]
  rw [hsymm]

@[simp]
theorem ker_vecMulLinear_altHorizConcat {m d : ℕ} (B : Fin d → AltMatrixF2 m) :
    LinearMap.ker (Matrix.vecMulLinear (altHorizConcat B)) = altSeqRadical B := by
  rw [← Matrix.mulVecLin_transpose, ker_mulVecLin_transpose_altHorizConcat]

/-- Rank-radical complementarity for horizontal concatenation of binary skew-symmetric matrices:
$\mathrm{rank}([B_1 \mid \dots \mid B_d]) + \dim_{\mathbb{F}_2} \mathrm{rad}(B_1, \dots, B_d) = m$.
-/
theorem rank_altHorizConcat_add_finrank_radical {m d : ℕ} (B : Fin d → AltMatrixF2 m) :
    (altHorizConcat B).rank + Module.finrank (ZMod 2) (altSeqRadical B) = m := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (altHorizConcat B)ᵀ)
  change (altHorizConcat B)ᵀ.rank + _ = _ at h
  rwa [Matrix.rank_transpose, ker_mulVecLin_transpose_altHorizConcat, Module.finrank_fin_fun] at h

/-- The horizontal concatenation $[B_1 \mid \dots \mid B_d]$ has full rank $m$ if and only if the
joint radical `Matrix.altSeqRadical B` is trivial ($\bot$). -/
theorem rank_altHorizConcat_eq_iff_radical_eq_bot {m d : ℕ} (B : Fin d → AltMatrixF2 m) :
    (altHorizConcat B).rank = m ↔ altSeqRadical B = ⊥ := by
  have h := rank_altHorizConcat_add_finrank_radical B
  rw [← Submodule.finrank_eq_zero (R := ZMod 2)]
  omega

/-- The joint radical $\bigcap_{B \in \mathcal{B}} \ker(B) \le \mathbb{F}_2^m$ of a subspace
$\mathcal{B} \le \Lambda_m$ of binary skew-symmetric matrices. -/
def altSubspaceRadical {m : ℕ} (ℬ : Submodule (ZMod 2) (AltMatrixF2 m)) :
    Submodule (ZMod 2) (Fin m → ZMod 2) :=
  ⨅ B ∈ ℬ, LinearMap.ker (Matrix.mulVecLin B.1)

/-- Definitional equation for `Matrix.altSubspaceRadical`. -/
theorem altSubspaceRadical_def {m : ℕ} (ℬ : Submodule (ZMod 2) (AltMatrixF2 m)) :
    altSubspaceRadical ℬ = ⨅ B ∈ ℬ, LinearMap.ker (Matrix.mulVecLin B.1) :=
  rfl

@[simp, grind =]
theorem mem_altSubspaceRadical_iff {m : ℕ} {ℬ : Submodule (ZMod 2) (AltMatrixF2 m)}
    {v : Fin m → ZMod 2} :
    v ∈ altSubspaceRadical ℬ ↔ ∀ B ∈ ℬ, B.1 *ᵥ v = 0 := by
  simp [altSubspaceRadical_def, Submodule.mem_iInf, LinearMap.mem_ker]

/-- A subspace $\mathcal{B} \le \Lambda_m$ of binary skew-symmetric matrices is nondegenerate when
its joint radical `Matrix.altSubspaceRadical ℬ` is trivial ($\bot$). -/
def IsNondegenerateAltSubspace {m : ℕ} (ℬ : Submodule (ZMod 2) (AltMatrixF2 m)) : Prop :=
  altSubspaceRadical ℬ = ⊥

/-- Definitional equation for `Matrix.IsNondegenerateAltSubspace`. -/
theorem isNondegenerateAltSubspace_def {m : ℕ} (ℬ : Submodule (ZMod 2) (AltMatrixF2 m)) :
    IsNondegenerateAltSubspace ℬ = (altSubspaceRadical ℬ = ⊥) :=
  rfl

@[simp, grind =]
theorem isNondegenerateAltSubspace_iff {m : ℕ} {ℬ : Submodule (ZMod 2) (AltMatrixF2 m)} :
    IsNondegenerateAltSubspace ℬ ↔ altSubspaceRadical ℬ = ⊥ :=
  Iff.rfl

/-- The joint radical of the subspace spanned by a finite sequence $B_1, \dots, B_d \in \Lambda_m$
coincides with the sequence radical `Matrix.altSeqRadical B`. -/
@[simp]
theorem altSubspaceRadical_span_range {m d : ℕ} (B : Fin d → AltMatrixF2 m) :
    altSubspaceRadical (Submodule.span (ZMod 2) (Set.range B)) = altSeqRadical B := by
  ext v
  simp only [mem_altSubspaceRadical_iff, mem_altSeqRadical_iff]
  refine ⟨fun h k ↦ h (B k) (Submodule.subset_span (Set.mem_range_self k)), fun hv M hM ↦ ?_⟩
  refine Submodule.span_induction (fun N hN ↦ ?_) ?_ (fun N₁ N₂ _ _ h₁ h₂ ↦ ?_)
    (fun c N _ hN ↦ ?_) hM
  · obtain ⟨k, rfl⟩ := hN
    exact hv k
  · simp
  · rw [Submodule.coe_add, Matrix.add_mulVec, h₁, h₂, add_zero]
  · rw [SetLike.val_smul, Matrix.smul_mulVec, hN, smul_zero]

/-- The subspace spanned by $B_1, \dots, B_d \in \Lambda_m$ is nondegenerate if and only if the
horizontal concatenation $[B_1 \mid \dots \mid B_d]$ has full rank $m$. -/
theorem isNondegenerateAltSubspace_span_range_iff {m d : ℕ} (B : Fin d → AltMatrixF2 m) :
    IsNondegenerateAltSubspace (Submodule.span (ZMod 2) (Set.range B)) ↔
      (altHorizConcat B).rank = m := by
  rw [isNondegenerateAltSubspace_iff, altSubspaceRadical_span_range,
    rank_altHorizConcat_eq_iff_radical_eq_bot]

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ k, P k) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ k ↦ by fin_cases k <;> assumption⟩

/-- For any two binary skew-symmetric matrices $B_1, B_2 \in \Lambda_m$ and the triple
$S = (B_1, B_2, B_1 + B_2)$, the horizontal concatenation of any two distinct entries $(S_i, S_j)$
($i \ne j$) has the same rank as the horizontal concatenation of all three $(B_1, B_2, B_1 + B_2)$.
-/
theorem rank_altHorizConcat_pair_eq_triple {m : ℕ} (B₁ B₂ : AltMatrixF2 m) {i j : Fin 3}
    (hij : i ≠ j) :
    (altHorizConcat ![![B₁, B₂, B₁ + B₂] i, ![B₁, B₂, B₁ + B₂] j]).rank =
      (altHorizConcat ![B₁, B₂, B₁ + B₂]).rank := by
  have hself : ∀ M : AltMatrixF2 m, M + M = 0 := fun M ↦ Subtype.ext <| by
    ext a b
    exact eq_neg_iff_add_eq_zero.mp (zmod_two_neg_eq_self (M.1 a b)).symm
  have hB2 : B₂ = B₁ + (B₁ + B₂) := by rw [← add_assoc, hself B₁, zero_add]
  have hB1 : B₁ = (B₁ + B₂) + B₂ := by rw [add_assoc, hself B₂, add_zero]
  have hrad : altSeqRadical ![![B₁, B₂, B₁ + B₂] i, ![B₁, B₂, B₁ + B₂] j] =
      altSeqRadical ![B₁, B₂, B₁ + B₂] := by
    ext v
    have hadd : ∀ {X Y : AltMatrixF2 m}, X.1 *ᵥ v = 0 → Y.1 *ᵥ v = 0 → (X + Y).1 *ᵥ v = 0 :=
      fun hX hY ↦ by rw [Submodule.coe_add, Matrix.add_mulVec, hX, hY, add_zero]
    simp only [mem_altSeqRadical_iff, Fin.forall_fin_two, forall_fin_three, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨fun ⟨ha, hb⟩ ↦ ⟨ha, hb, hadd ha hb⟩, fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩⟩
    · exact ⟨fun ⟨ha, hc⟩ ↦ ⟨ha, hB2 ▸ hadd ha hc, hc⟩, fun ⟨ha, _, hc⟩ ↦ ⟨ha, hc⟩⟩
    · exact ⟨fun ⟨hb, ha⟩ ↦ ⟨ha, hb, hadd ha hb⟩, fun ⟨ha, hb, _⟩ ↦ ⟨hb, ha⟩⟩
    · exact absurd rfl hij
    · exact ⟨fun ⟨hb, hc⟩ ↦ ⟨hB1 ▸ hadd hc hb, hb, hc⟩, fun ⟨_, hb, hc⟩ ↦ ⟨hb, hc⟩⟩
    · exact ⟨fun ⟨hc, ha⟩ ↦ ⟨ha, hB2 ▸ hadd ha hc, hc⟩, fun ⟨ha, _, hc⟩ ↦ ⟨hc, ha⟩⟩
    · exact ⟨fun ⟨hc, hb⟩ ↦ ⟨hB1 ▸ hadd hc hb, hb, hc⟩, fun ⟨_, hb, hc⟩ ↦ ⟨hc, hb⟩⟩
    · exact absurd rfl hij
  have h1 := rank_altHorizConcat_add_finrank_radical ![![B₁, B₂, B₁ + B₂] i, ![B₁, B₂, B₁ + B₂] j]
  have h2 := rank_altHorizConcat_add_finrank_radical ![B₁, B₂, B₁ + B₂]
  rw [hrad] at h1
  omega

/-! ### 3. Counting Functions, Radical Partition Theorem, and Subspace Decomposition -/

/-- The count $s_{m,d}$ of ordered $d$-tuples $(B_1, \dots, B_d) \in \Lambda_m^d$ whose horizontal
concatenation $[B_1 \mid \dots \mid B_d]$ has full rank $m$. -/
noncomputable def sCount (m d : ℕ) : ℕ :=
  Nat.card {B : Fin d → AltMatrixF2 m // (altHorizConcat B).rank = m}

/-- Definitional equation for `Matrix.sCount`. -/
theorem sCount_def (m d : ℕ) :
    sCount m d = Nat.card {B : Fin d → AltMatrixF2 m // (altHorizConcat B).rank = m} :=
  rfl

/-- The count $t_{m,d}$ of $d$-dimensional subspaces of $\mathbb{F}_2^{m+d}$. -/
noncomputable def tCount (m d : ℕ) : ℕ :=
  Nat.card {W : Submodule (ZMod 2) (Fin (m + d) → ZMod 2) // Module.finrank (ZMod 2) W = d}

/-- Definitional equation for `Matrix.tCount`. -/
theorem tCount_def (m d : ℕ) :
    tCount m d =
      Nat.card {W : Submodule (ZMod 2) (Fin (m + d) → ZMod 2) // Module.finrank (ZMod 2) W = d} :=
  rfl

/-- The number of $k$-dimensional nondegenerate subspaces $\mathcal{B} \le \Lambda_m$. -/
noncomputable def nondegAltSubspaceCount (m k : ℕ) : ℕ :=
  Nat.card {ℬ : Submodule (ZMod 2) (AltMatrixF2 m) //
    Module.finrank (ZMod 2) ℬ = k ∧ IsNondegenerateAltSubspace ℬ}

/-- Definitional equation for `Matrix.nondegAltSubspaceCount`. -/
theorem nondegAltSubspaceCount_def (m k : ℕ) :
    nondegAltSubspaceCount m k =
      Nat.card {ℬ : Submodule (ZMod 2) (AltMatrixF2 m) //
        Module.finrank (ZMod 2) ℬ = k ∧ IsNondegenerateAltSubspace ℬ} :=
  rfl

/-- The subspace count $t_{m,d}$ equals the Gaussian $2$-binomial coefficient $\binom{m+d}{d}_2$. -/
theorem tCount_eq_qBinom (m d : ℕ) : tCount m d = qBinom 2 (m + d) d := by
  rw [tCount_def, Submodule.natCard_finrank_eq, Nat.card_zmod, Module.finrank_fin_fun]

/-- Strict positivity of the denominator $\prod_{i=0}^{d-1} (2^d - 2^i)$ in the Gaussian product
formula. -/
theorem prod_two_pow_sub_two_pow_pos (d : ℕ) :
    0 < ∏ i ∈ Finset.range d, (2 ^ d - 2 ^ i) :=
  Finset.prod_pos fun _ hi ↦
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) (Finset.mem_range.mp hi))

private lemma qBinom_two_mul_prod_eq_prod {n d : ℕ} (hd : d ≤ n) :
    qBinom 2 n d * ∏ i ∈ Finset.range d, (2 ^ d - 2 ^ i) =
      ∏ i ∈ Finset.range d, (2 ^ n - 2 ^ i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hprod :
        ∏ i ∈ Finset.range (d + 1), (2 ^ (d + 1) - 2 ^ i) =
          (2 ^ (d + 1) - 1) * 2 ^ d * ∏ i ∈ Finset.range d, (2 ^ d - 2 ^ i) := by
      rw [Finset.prod_range_succ', pow_zero]
      have hfactor :
          ∏ i ∈ Finset.range d, (2 ^ (d + 1) - 2 ^ (i + 1)) =
            2 ^ d * ∏ i ∈ Finset.range d, (2 ^ d - 2 ^ i) := by
        have hstep :
            ∏ i ∈ Finset.range d, (2 ^ (d + 1) - 2 ^ (i + 1)) =
              ∏ i ∈ Finset.range d, (2 * (2 ^ d - 2 ^ i)) :=
          Finset.prod_congr rfl fun i _ ↦ by
            rw [pow_succ', pow_succ', ← Nat.mul_sub_left_distrib]
        rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [hfactor]
      ring
    have hpow_sub : 2 ^ d * (2 ^ (n - d) - 1) = 2 ^ n - 2 ^ d := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le (Nat.le_of_succ_le hd)]
    calc qBinom 2 n (d + 1) * ∏ i ∈ Finset.range (d + 1), (2 ^ (d + 1) - 2 ^ i)
        = (qBinom 2 n (d + 1) * (2 ^ (d + 1) - 1)) * 2 ^ d *
            ∏ i ∈ Finset.range d, (2 ^ d - 2 ^ i) := by
          rw [hprod]
          ring
      _ = (qBinom 2 n d * ∏ i ∈ Finset.range d, (2 ^ d - 2 ^ i)) *
            (2 ^ d * (2 ^ (n - d) - 1)) := by
          rw [qBinom_mul_pow_sub_one 2 n d]
          ring
      _ = (∏ i ∈ Finset.range d, (2 ^ n - 2 ^ i)) * (2 ^ n - 2 ^ d) := by
          rw [ih (Nat.le_of_succ_le hd), hpow_sub]
      _ = ∏ i ∈ Finset.range (d + 1), (2 ^ n - 2 ^ i) := (Finset.prod_range_succ _ d).symm

/-- Multiplicative Gaussian product identity for $t_{m,d}$:
$t_{m,d} \prod_{i=0}^{d-1} (2^d - 2^i) = \prod_{i=0}^{d-1} (2^{m+d} - 2^i)$. -/
theorem tCount_mul_prod_eq_prod (m d : ℕ) :
    tCount m d * ∏ i ∈ Finset.range d, (2 ^ d - 2 ^ i) =
      ∏ i ∈ Finset.range d, (2 ^ (m + d) - 2 ^ i) := by
  rw [tCount_eq_qBinom]
  exact qBinom_two_mul_prod_eq_prod (Nat.le_add_left d m)

/-- Explicit quotient product formula for $t_{m,d}$:
$t_{m,d} = \bigl(\prod_{i=0}^{d-1} (2^{m+d} - 2^i)\bigr) / \bigl(\prod_{i=0}^{d-1}
(2^d - 2^i)\bigr)$. -/
theorem tCount_eq_div_prod (m d : ℕ) :
    tCount m d =
      (∏ i ∈ Finset.range d, (2 ^ (m + d) - 2 ^ i)) /
        (∏ i ∈ Finset.range d, (2 ^ d - 2 ^ i)) := by
  rw [← tCount_mul_prod_eq_prod, Nat.mul_div_cancel _ (prod_two_pow_sub_two_pow_pos d)]

private lemma altMatrix_congr_recover {m k : ℕ}
    {P : Matrix (Fin k) (Fin m) (ZMod 2)} {S : Matrix (Fin m) (Fin k) (ZMod 2)}
    (hPS : P * S = 1) {U : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (hker : ∀ v, P *ᵥ v = 0 ↔ v ∈ U)
    {M : AltMatrixF2 m} (hM : ∀ u ∈ U, M.1 *ᵥ u = 0) :
    Pᵀ * (Sᵀ * M.1 * S) * P = M.1 := by
  have hMSP : M.1 * S * P = M.1 := by
    ext i j
    have hdiff : Pi.single j 1 - (S * P) *ᵥ Pi.single j 1 ∈ U := by
      rw [← hker, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPS,
        Matrix.one_mul, sub_self]
    have h0 := hM _ hdiff
    rw [Matrix.mulVec_sub, sub_eq_zero, Matrix.mulVec_mulVec, ← Matrix.mul_assoc] at h0
    have hi := congrFun h0 i
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hi.symm
  have hPTSM : Pᵀ * Sᵀ * M.1 = M.1 := by
    have htr := congrArg Matrix.transpose hMSP
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, transpose_coe_altMatrixF2 M,
      ← Matrix.mul_assoc] at htr
  calc Pᵀ * (Sᵀ * M.1 * S) * P
      = (Pᵀ * Sᵀ * M.1) * S * P := by simp only [Matrix.mul_assoc]
    _ = M.1 * S * P := by rw [hPTSM]
    _ = M.1 := hMSP

private lemma exists_proj_matrices_of_finrank {m r : ℕ}
    {U : Submodule (ZMod 2) (Fin m → ZMod 2)} (hU : Module.finrank (ZMod 2) U = r) :
    ∃ (P : Matrix (Fin (m - r)) (Fin m) (ZMod 2)) (S : Matrix (Fin m) (Fin (m - r)) (ZMod 2)),
      P * S = 1 ∧ ∀ v, P *ᵥ v = 0 ↔ v ∈ U := by
  have hquot : Module.finrank (ZMod 2) ((Fin m → ZMod 2) ⧸ U) =
      Module.finrank (ZMod 2) (Fin (m - r) → ZMod 2) := by
    have h := Submodule.finrank_quotient_add_finrank U
    rw [Module.finrank_fin_fun, hU] at h
    rw [Module.finrank_fin_fun]
    omega
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hquot
  let π : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin (m - r) → ZMod 2) := e.toLinearMap.comp U.mkQ
  have hπ_surj : Function.Surjective π := e.surjective.comp (Submodule.mkQ_surjective U)
  obtain ⟨σ, hπσ⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ_surj)
  refine ⟨LinearMap.toMatrix' π, LinearMap.toMatrix' σ, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hπσ, LinearMap.toMatrix'_id]
  · intro v
    rw [LinearMap.toMatrix'_mulVec, ← LinearMap.mem_ker]
    change v ∈ LinearMap.ker (e.toLinearMap.comp U.mkQ) ↔ v ∈ U
    rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]

private lemma natCard_altSeqRadical_eq {m r : ℕ} (d : ℕ)
    {U : Submodule (ZMod 2) (Fin m → ZMod 2)} (hU : Module.finrank (ZMod 2) U = r) :
    Nat.card {B : Fin d → AltMatrixF2 m // altSeqRadical B = U} = sCount (m - r) d := by
  obtain ⟨P, S, hPS, hker⟩ := exists_proj_matrices_of_finrank hU
  have hmulVec_iff : ∀ (N : AltMatrixF2 (m - r)) (w : Fin m → ZMod 2),
      (Pᵀ * N.1 * P) *ᵥ w = 0 ↔ N.1 *ᵥ (P *ᵥ w) = 0 := by
    intro N w
    refine ⟨fun hw ↦ ?_, fun hw ↦ by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]⟩
    have hST := congrArg (Sᵀ *ᵥ ·) hw
    have hmat : Sᵀ * (Pᵀ * N.1 * P) = N.1 * P := by
      calc Sᵀ * (Pᵀ * N.1 * P)
          = (P * S)ᵀ * N.1 * P := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = N.1 * P := by rw [hPS, Matrix.transpose_one, Matrix.one_mul]
    rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec] at hST
  have hpull_rad : ∀ B' : {B' : Fin d → AltMatrixF2 (m - r) // altSeqRadical B' = ⊥},
      altSeqRadical (fun i ↦ ⟨Pᵀ * (B'.1 i).1 * P,
        transpose_mul_mul_mem_altMatrixSubmodule (B'.1 i).2 P⟩) = U := by
    intro B'
    ext w
    simp only [mem_altSeqRadical_iff, hmulVec_iff]
    rw [← mem_altSeqRadical_iff, B'.2, Submodule.mem_bot, hker]
  have hpush_rad : ∀ B : {B : Fin d → AltMatrixF2 m // altSeqRadical B = U},
      altSeqRadical (fun i ↦ ⟨Sᵀ * (B.1 i).1 * S,
        transpose_mul_mul_mem_altMatrixSubmodule (B.1 i).2 S⟩) = ⊥ := by
    intro B
    have hrec : ∀ k, Pᵀ * (Sᵀ * (B.1 k).1 * S) * P = (B.1 k).1 := fun k ↦
      altMatrix_congr_recover hPS hker fun u hu ↦
        (mem_altSeqRadical_iff.mp (B.2.symm ▸ hu)) k
    ext z
    simp only [mem_altSeqRadical_iff, Submodule.mem_bot]
    refine ⟨fun hz ↦ ?_, fun hz k ↦ by rw [hz, Matrix.mulVec_zero]⟩
    have hPSz : P *ᵥ (S *ᵥ z) = z := by rw [Matrix.mulVec_mulVec, hPS, Matrix.one_mulVec]
    have hSz : S *ᵥ z ∈ altSeqRadical B.1 := by
      rw [mem_altSeqRadical_iff]
      intro k
      let Nk : AltMatrixF2 (m - r) :=
        ⟨Sᵀ * (B.1 k).1 * S, transpose_mul_mul_mem_altMatrixSubmodule (B.1 k).2 S⟩
      rw [← hrec k, hmulVec_iff Nk, hPSz]
      exact hz k
    rw [B.2, ← hker, hPSz] at hSz
    exact hSz
  have hsCount :
      sCount (m - r) d = Nat.card {B' : Fin d → AltMatrixF2 (m - r) // altSeqRadical B' = ⊥} := by
    rw [sCount_def]
    exact Nat.card_congr
      (Equiv.subtypeEquivRight fun B' ↦ rank_altHorizConcat_eq_iff_radical_eq_bot B')
  rw [hsCount]
  exact Nat.card_congr
    { toFun := fun B ↦
        ⟨fun i ↦ ⟨Sᵀ * (B.1 i).1 * S, transpose_mul_mul_mem_altMatrixSubmodule (B.1 i).2 S⟩,
          hpush_rad B⟩
      invFun := fun B' ↦
        ⟨fun i ↦ ⟨Pᵀ * (B'.1 i).1 * P, transpose_mul_mul_mem_altMatrixSubmodule (B'.1 i).2 P⟩,
          hpull_rad B'⟩
      left_inv := fun B ↦ by
        ext1; funext k; apply Subtype.ext
        exact altMatrix_congr_recover hPS hker fun u hu ↦
          (mem_altSeqRadical_iff.mp (B.2.symm ▸ hu)) k
      right_inv := fun B' ↦ by
        ext1; funext k; apply Subtype.ext
        calc Sᵀ * (Pᵀ * (B'.1 k).1 * P) * S
            = (P * S)ᵀ * (B'.1 k).1 * (P * S) := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = (B'.1 k).1 := by rw [hPS, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] }

/-- **Radical Partition Theorem**: partitioning all $2^{d \binom{m}{2}}$ tuples in $\Lambda_m^d$ by
their joint radical $U \le \mathbb{F}_2^m$ and its dimension $r = \dim_{\mathbb{F}_2} U$ yields
$\sum_{r=0}^m \binom{m}{r}_2 s_{m-r, d} = 2^{d \binom{m}{2}}$. -/
theorem sum_qBinom_mul_sCount (m d : ℕ) :
    ∑ r ∈ Finset.range (m + 1), qBinom 2 m r * sCount (m - r) d = 2 ^ (d * m.choose 2) := by
  classical
  have htot : (Finset.univ : Finset (Fin d → AltMatrixF2 m)).card = 2 ^ (d * m.choose 2) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      natCard_altMatrixF2, ← pow_mul, mul_comm]
  rw [← htot]
  have hpart1 :
      (Finset.univ : Finset (Fin d → AltMatrixF2 m)) =
        (Finset.range (m + 1)).biUnion fun r ↦
          (Finset.univ.filter fun U : Submodule (ZMod 2) (Fin m → ZMod 2) ↦
            Module.finrank (ZMod 2) U = r).biUnion fun U ↦
            Finset.univ.filter fun B : Fin d → AltMatrixF2 m ↦ altSeqRadical B = U := by
    ext B
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, true_and,
      true_iff]
    refine ⟨Module.finrank (ZMod 2) (altSeqRadical B), ?_, altSeqRadical B, rfl, rfl⟩
    have hle := Submodule.finrank_le (altSeqRadical B)
    rw [Module.finrank_fin_fun] at hle
    omega
  have hdisj1 :
      (↑(Finset.range (m + 1)) : Set ℕ).PairwiseDisjoint fun r ↦
        (Finset.univ.filter fun U : Submodule (ZMod 2) (Fin m → ZMod 2) ↦
          Module.finrank (ZMod 2) U = r).biUnion fun U ↦
          Finset.univ.filter fun B : Fin d → AltMatrixF2 m ↦ altSeqRadical B = U := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun B hB₁ hB₂ ↦ ?_
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hB₁ hB₂
    obtain ⟨U₁, hU₁, hBU₁⟩ := hB₁
    obtain ⟨U₂, hU₂, hBU₂⟩ := hB₂
    exact hne (hU₁ ▸ hBU₁ ▸ hBU₂.symm ▸ hU₂)
  rw [hpart1, Finset.card_biUnion hdisj1]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hdisj2 :
      (↑(Finset.univ.filter fun U : Submodule (ZMod 2) (Fin m → ZMod 2) ↦
          Module.finrank (ZMod 2) U = r) :
        Set (Submodule (ZMod 2) (Fin m → ZMod 2))).PairwiseDisjoint fun U ↦
          Finset.univ.filter fun B : Fin d → AltMatrixF2 m ↦ altSeqRadical B = U := by
    intro U₁ _ U₂ _ hne
    refine Finset.disjoint_left.mpr fun B hB₁ hB₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB₁ hB₂
    exact hne (hB₁.symm.trans hB₂)
  rw [Finset.card_biUnion hdisj2]
  have hfiber :
      ∑ U ∈ Finset.univ.filter (fun U : Submodule (ZMod 2) (Fin m → ZMod 2) ↦
          Module.finrank (ZMod 2) U = r),
        (Finset.univ.filter fun B : Fin d → AltMatrixF2 m ↦ altSeqRadical B = U).card =
      ∑ _U ∈ Finset.univ.filter (fun U : Submodule (ZMod 2) (Fin m → ZMod 2) ↦
          Module.finrank (ZMod 2) U = r), sCount (m - r) d := by
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, natCard_altSeqRadical_eq d hU]
  rw [hfiber, Finset.sum_const, smul_eq_mul, Submodule.card_finrank_eq r, ZMod.card,
    Module.finrank_fin_fun]

/-- At $m = 0$, the unique empty tuple of $0 \times 0$ skew-symmetric matrices has rank $0$:
$s_{0,d} = 1$. -/
@[simp]
theorem sCount_zero_left (d : ℕ) : sCount 0 d = 1 := by
  simpa using sum_qBinom_mul_sCount 0 d

/-- At $m = 1$, every $1 \times 1$ alternating matrix is zero, so no horizontal concatenation can
have rank $1$: $s_{1,d} = 0$. -/
@[simp]
theorem sCount_one_left (d : ℕ) : sCount 1 d = 0 := by
  have h := sum_qBinom_mul_sCount 1 d
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self] at h
  have hc : Nat.choose 1 2 = 0 := rfl
  rw [qBinom_zero_right, one_mul, qBinom_self, one_mul, sCount_zero_left, hc, mul_zero,
    pow_zero] at h
  omega

/-- At $m = 2$, $\Lambda_2$ is $1$-dimensional and a $d$-tuple has rank $2$ if and only if at least
one entry is nonzero: $s_{2,d} = 2^d - 1$. -/
theorem sCount_two_left (d : ℕ) : sCount 2 d = 2 ^ d - 1 := by
  have h := sum_qBinom_mul_sCount 2 d
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self] at h
  have hsub : 2 - 1 = 1 := rfl
  have hc : Nat.choose 2 2 = 1 := rfl
  rw [hsub, qBinom_zero_right, one_mul, sCount_one_left, mul_zero, qBinom_self, one_mul,
    sCount_zero_left, hc, mul_one] at h
  have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  omega

/-- For odd $m$ and $d = 1$, no single $m \times m$ alternating matrix over $\mathbb{F}_2$ has full
rank $m$: $s_{m,1} = 0$. -/
theorem sCount_one_right_of_odd {m : ℕ} (hm : Odd m) : sCount m 1 = 0 := by
  rw [sCount_def]
  have : IsEmpty {B : Fin 1 → AltMatrixF2 m // (altHorizConcat B).rank = m} := ⟨fun ⟨B, hB⟩ ↦ by
    have hrad : altSeqRadical B = ⊥ := (rank_altHorizConcat_eq_iff_radical_eq_bot B).mp hB
    let Φ : LinearMap.BilinForm (ZMod 2) (Fin m → ZMod 2) := Matrix.toBilin' (B 0).1
    have hAlt : Φ.IsAlt := mem_altMatrixSubmodule_iff_isAlt_toBilin'.mp (B 0).2
    have hnd : Φ.Nondegenerate := by
      refine hAlt.isRefl.nondegenerate_iff_separatingLeft.mpr fun v hv ↦ ?_
      have hmul : (B 0).1 *ᵥ v = 0 := by
        ext i
        have hi := hv (Pi.single i 1)
        have hsymm : Φ (Pi.single i 1) v = -Φ v (Pi.single i 1) :=
          (hAlt.neg_eq v (Pi.single i 1)).symm
        rw [hi, neg_zero] at hsymm
        simpa only [Φ, Matrix.toBilin'_apply', single_dotProduct, one_mul, Pi.zero_apply]
          using hsymm
      have hmem : v ∈ altSeqRadical B := by
        rw [mem_altSeqRadical_iff, Fin.forall_fin_one]
        exact hmul
      rwa [hrad, Submodule.mem_bot] at hmem
    have heven : Even (Module.finrank (ZMod 2) (Fin m → ZMod 2)) := hAlt.even_finrank hnd
    rw [Module.finrank_fin_fun] at heven
    exact (Nat.not_even_iff_odd.mpr hm) heven⟩
  exact Nat.card_of_isEmpty

private lemma nonempty_altSubspace_equiv_fin {m k : ℕ}
    {ℬ : Submodule (ZMod 2) (AltMatrixF2 m)} (hℬ : Module.finrank (ZMod 2) ℬ = k) :
    Nonempty (ℬ ≃ₗ[ZMod 2] (Fin k → ZMod 2)) := by
  let eAmb := altMatrixF2StrictUpperEquiv m
  let ℬ' : Submodule (ZMod 2) ({p : Fin m × Fin m // p.1 < p.2} → ZMod 2) :=
    ℬ.map eAmb.toLinearMap
  have hℬ' : Module.finrank (ZMod 2) ℬ' = Module.finrank (ZMod 2) (Fin k → ZMod 2) := by
    rw [Module.finrank_fin_fun, ← hℬ]
    exact (eAmb.submoduleMap ℬ).symm.finrank_eq
  obtain ⟨e'⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hℬ'
  exact ⟨(eAmb.submoduleMap ℬ).trans e'⟩

private lemma natCard_span_range_eq_subspace {m d k : ℕ}
    {ℬ : Submodule (ZMod 2) (AltMatrixF2 m)} (hℬ : Module.finrank (ZMod 2) ℬ = k) (hkd : k ≤ d) :
    Nat.card {B : Fin d → AltMatrixF2 m // Submodule.span (ZMod 2) (Set.range B) = ℬ} =
      ∏ i ∈ Finset.range k, (2 ^ d - 2 ^ i) := by
  have hcard1 :
      Nat.card {B : Fin d → AltMatrixF2 m // Submodule.span (ZMod 2) (Set.range B) = ℬ} =
        Nat.card {B' : Fin d → ℬ // Submodule.span (ZMod 2) (Set.range B') = ⊤} :=
    Nat.card_congr
      { toFun := fun B ↦
          ⟨fun i ↦ ⟨B.1 i, by
              have hmem : B.1 i ∈ Submodule.span (ZMod 2) (Set.range B.1) :=
                Submodule.subset_span (Set.mem_range_self i)
              rwa [B.2] at hmem⟩, by
            apply Submodule.map_injective_of_injective ℬ.injective_subtype
            rw [Submodule.map_top, Submodule.range_subtype, LinearMap.map_span, ← Set.range_comp]
            exact B.2⟩
        invFun := fun B' ↦
          ⟨fun i ↦ (B'.1 i).1, by
            have hmap := congrArg (Submodule.map ℬ.subtype) B'.2
            rw [Submodule.map_top, Submodule.range_subtype, LinearMap.map_span, ← Set.range_comp]
              at hmap
            exact hmap⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  obtain ⟨eLin⟩ := nonempty_altSubspace_equiv_fin hℬ
  have hcard2 :
      Nat.card {B' : Fin d → ℬ // Submodule.span (ZMod 2) (Set.range B') = ⊤} =
        Nat.card {C : Fin d → (Fin k → ZMod 2) // Submodule.span (ZMod 2) (Set.range C) = ⊤} :=
    Nat.card_congr
      { toFun := fun B' ↦
          ⟨fun i ↦ eLin (B'.1 i), by
            have hrng : Set.range (fun i ↦ eLin (B'.1 i)) = eLin.toLinearMap '' Set.range B'.1 :=
              Set.range_comp eLin.toLinearMap B'.1
            rw [hrng, ← LinearMap.map_span, B'.2, Submodule.map_top, LinearEquiv.range]⟩
        invFun := fun C ↦
          ⟨fun i ↦ eLin.symm (C.1 i), by
            have hrng :
                Set.range (fun i ↦ eLin.symm (C.1 i)) = eLin.symm.toLinearMap '' Set.range C.1 :=
              Set.range_comp eLin.symm.toLinearMap C.1
            rw [hrng, ← LinearMap.map_span, C.2, Submodule.map_top, LinearEquiv.range]⟩
        left_inv := fun B' ↦ by ext1; funext i; exact eLin.symm_apply_apply (B'.1 i)
        right_inv := fun C ↦ by ext1; funext i; exact eLin.apply_symm_apply (C.1 i) }
  have hspan_iff_li : ∀ C : Fin d → (Fin k → ZMod 2),
      Submodule.span (ZMod 2) (Set.range C) = ⊤ ↔ LinearIndependent (ZMod 2) (fun j i ↦ C i j) := by
    intro C
    have htop : Submodule.span (ZMod 2) (Set.range C) = ⊤ ↔
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range C)) = k :=
      ⟨fun h ↦ by rw [h, finrank_top, Module.finrank_fin_fun],
        fun h ↦ Submodule.eq_top_of_finrank_eq (by rw [h, Module.finrank_fin_fun])⟩
    have hrow1 : (Matrix.of C).row = C := rfl
    have hrow2 : (Matrix.of C)ᵀ.row = (fun j i ↦ C i j) := rfl
    rw [htop, ← hrow1, ← Matrix.rank_eq_finrank_span_row (Matrix.of C),
      ← Matrix.rank_transpose (Matrix.of C), Matrix.rank_eq_finrank_span_row (Matrix.of C)ᵀ,
      hrow2, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, eq_comm]
    rfl
  have hcard3 :
      Nat.card {C : Fin d → (Fin k → ZMod 2) // Submodule.span (ZMod 2) (Set.range C) = ⊤} =
        Nat.card {s : Fin k → (Fin d → ZMod 2) // LinearIndependent (ZMod 2) s} :=
    Nat.card_congr
      { toFun := fun C ↦ ⟨fun j i ↦ C.1 i j, (hspan_iff_li C.1).mp C.2⟩
        invFun := fun s ↦ ⟨fun i j ↦ s.1 j i, (hspan_iff_li fun i j ↦ s.1 j i).mpr s.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcard1, hcard2, hcard3,
    card_linearIndependent (K := ZMod 2) (V := Fin d → ZMod 2)
      (by rwa [Module.finrank_fin_fun]),
    ZMod.card, Module.finrank_fin_fun,
    Fin.prod_univ_eq_prod_range (fun j ↦ 2 ^ d - 2 ^ j) k]

/-- **Subspace-Dimension Decomposition**: for $m > 0$ and any $d \in \mathbb{N}$, partitioning
full-rank $d$-tuples in $\Lambda_m^d$ by the subspace $\mathcal{B} = \langle B_1, \dots, B_d
\rangle \le \Lambda_m$ and its dimension $k = \dim_{\mathbb{F}_2} \mathcal{B}$ gives
$s_{m,d} = \sum_{k=1}^d \mathrm{nondegAltSubspaceCount}(m, k) \prod_{i=0}^{k-1} (2^d - 2^i)$. -/
theorem sCount_eq_sum_nondegAltSubspaceCount {m : ℕ} (hm : 0 < m) (d : ℕ) :
    sCount m d =
      ∑ k ∈ Finset.Icc 1 d,
        nondegAltSubspaceCount m k * ∏ i ∈ Finset.range k, (2 ^ d - 2 ^ i) := by
  classical
  have hs :
      sCount m d =
        (Finset.univ.filter fun B : Fin d → AltMatrixF2 m ↦ altSeqRadical B = ⊥).card := by
    rw [sCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext B
    simp [rank_altHorizConcat_eq_iff_radical_eq_bot]
  rw [hs]
  have hpart1 :
      (Finset.univ.filter fun B : Fin d → AltMatrixF2 m ↦ altSeqRadical B = ⊥) =
        (Finset.Icc 1 d).biUnion fun k ↦
          (Finset.univ.filter fun ℬ : Submodule (ZMod 2) (AltMatrixF2 m) ↦
            Module.finrank (ZMod 2) ℬ = k ∧ IsNondegenerateAltSubspace ℬ).biUnion fun ℬ ↦
            Finset.univ.filter fun B : Fin d → AltMatrixF2 m ↦
              Submodule.span (ZMod 2) (Set.range B) = ℬ := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    refine ⟨fun hrad ↦ ?_, ?_⟩
    · set ℬ := Submodule.span (ZMod 2) (Set.range B)
      have hnd : IsNondegenerateAltSubspace ℬ := by
        rw [isNondegenerateAltSubspace_iff, altSubspaceRadical_span_range]
        exact hrad
      have hkd : Module.finrank (ZMod 2) ℬ ≤ d :=
        (finrank_range_le_card (R := ZMod 2) B).trans_eq (Fintype.card_fin d)
      have hk1 : 1 ≤ Module.finrank (ZMod 2) ℬ := by
        by_contra h0
        have hbot : ℬ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        have hB0 : ∀ i, B i = 0 := fun i ↦ by
          have hi : B i ∈ ℬ := Submodule.subset_span (Set.mem_range_self i)
          rw [hbot] at hi
          exact (Submodule.mem_bot (R := ZMod 2)).mp hi
        let v0 : Fin m → ZMod 2 := Pi.single ⟨0, hm⟩ 1
        have hv0 : v0 ∈ altSeqRadical B := by
          rw [mem_altSeqRadical_iff]
          intro k
          rw [hB0 k, Submodule.coe_zero, Matrix.zero_mulVec]
        rw [hrad, Submodule.mem_bot] at hv0
        have h10 : (1 : ZMod 2) = 0 := by simpa [v0] using congrFun hv0 ⟨0, hm⟩
        exact one_ne_zero h10
      exact ⟨Module.finrank (ZMod 2) ℬ, ⟨hk1, hkd⟩, ℬ, ⟨rfl, hnd⟩, rfl⟩
    · rintro ⟨k, _, ℬ, ⟨_, hnd⟩, hspan⟩
      rw [← altSubspaceRadical_span_range, hspan]
      exact hnd
  have hdisj1 :
      (↑(Finset.Icc 1 d) : Set ℕ).PairwiseDisjoint fun k ↦
        (Finset.univ.filter fun ℬ : Submodule (ZMod 2) (AltMatrixF2 m) ↦
          Module.finrank (ZMod 2) ℬ = k ∧ IsNondegenerateAltSubspace ℬ).biUnion fun ℬ ↦
          Finset.univ.filter fun B : Fin d → AltMatrixF2 m ↦
            Submodule.span (ZMod 2) (Set.range B) = ℬ := by
    intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun B hB₁ hB₂ ↦ ?_
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hB₁ hB₂
    obtain ⟨ℬ₁, ⟨hk₁, _⟩, hB₁⟩ := hB₁
    obtain ⟨ℬ₂, ⟨hk₂, _⟩, hB₂⟩ := hB₂
    exact hne (hk₁ ▸ hB₁ ▸ hB₂.symm ▸ hk₂)
  rw [hpart1, Finset.card_biUnion hdisj1]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
  have hdisj2 :
      (↑(Finset.univ.filter fun ℬ : Submodule (ZMod 2) (AltMatrixF2 m) ↦
          Module.finrank (ZMod 2) ℬ = k ∧ IsNondegenerateAltSubspace ℬ) :
        Set (Submodule (ZMod 2) (AltMatrixF2 m))).PairwiseDisjoint fun ℬ ↦
          Finset.univ.filter fun B : Fin d → AltMatrixF2 m ↦
            Submodule.span (ZMod 2) (Set.range B) = ℬ := by
    intro ℬ₁ _ ℬ₂ _ hne
    refine Finset.disjoint_left.mpr fun B hB₁ hB₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB₁ hB₂
    exact hne (hB₁.symm.trans hB₂)
  rw [Finset.card_biUnion hdisj2]
  have hfiber :
      ∑ ℬ ∈ Finset.univ.filter (fun ℬ : Submodule (ZMod 2) (AltMatrixF2 m) ↦
          Module.finrank (ZMod 2) ℬ = k ∧ IsNondegenerateAltSubspace ℬ),
        (Finset.univ.filter fun B : Fin d → AltMatrixF2 m ↦
          Submodule.span (ZMod 2) (Set.range B) = ℬ).card =
      ∑ _ℬ ∈ Finset.univ.filter (fun ℬ : Submodule (ZMod 2) (AltMatrixF2 m) ↦
          Module.finrank (ZMod 2) ℬ = k ∧ IsNondegenerateAltSubspace ℬ),
        ∏ i ∈ Finset.range k, (2 ^ d - 2 ^ i) := by
    refine Finset.sum_congr rfl fun ℬ hℬ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℬ
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      natCard_span_range_eq_subspace hℬ.1 hkd]
  rw [hfiber, Finset.sum_const, smul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    ← nondegAltSubspaceCount_def]

/-! ### 4. Computable Mirror, Exact Parameter Evaluations, and Cryptographic Block Counts -/

/-- Computable recurrence mirror for `Matrix.sCount`, evaluating $s_{m,d}$ via the radical
partition recurrence $s_{0,d} = 1$ and
$s_{m+1,d} = 2^{d \binom{m+1}{2}} - \sum_{r=0}^m \binom{m+1}{r+1}_2 s_{m-r, d}$. -/
def sCountRec (m d : ℕ) : ℕ :=
  (Nat.rec (motive := fun _ ↦ ℕ → ℕ) (fun _ ↦ 1)
    (fun a prev k ↦
      if k = a + 1 then
        2 ^ (d * (a + 1).choose 2) -
          ∑ r ∈ Finset.range (a + 1), qBinom 2 (a + 1) (r + 1) * prev (a - r)
      else
        prev k) m) m

/-- Evaluation of `Matrix.sCountRec` at $m = 0$. -/
@[simp]
theorem sCountRec_zero (d : ℕ) : sCountRec 0 d = 1 :=
  rfl

private lemma sCountRecAux_eq_sCount (d m : ℕ) :
    ∀ k ≤ m,
      (Nat.rec (motive := fun _ ↦ ℕ → ℕ) (fun _ ↦ 1)
        (fun a prev k ↦
          if k = a + 1 then
            2 ^ (d * (a + 1).choose 2) -
              ∑ r ∈ Finset.range (a + 1), qBinom 2 (a + 1) (r + 1) * prev (a - r)
          else
            prev k) m) k = sCount k d := by
  induction m with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    exact (sCount_zero_left d).symm
  | succ m ih =>
    intro k hk
    dsimp only
    rcases Nat.of_le_succ hk with hkm | rfl
    · rw [ite_eq_right (by omega)]
      exact ih k hkm
    · rw [ite_eq_left rfl]
      have hcongr :
          (∑ r ∈ Finset.range (m + 1),
              qBinom 2 (m + 1) (r + 1) *
                (Nat.rec (motive := fun _ ↦ ℕ → ℕ) (fun _ ↦ 1)
                  (fun a prev k ↦
                    if k = a + 1 then
                      2 ^ (d * (a + 1).choose 2) -
                        ∑ r ∈ Finset.range (a + 1), qBinom 2 (a + 1) (r + 1) * prev (a - r)
                    else
                      prev k) m) (m - r)) =
            ∑ r ∈ Finset.range (m + 1), qBinom 2 (m + 1) (r + 1) * sCount (m - r) d :=
        Finset.sum_congr rfl fun r _ ↦ by rw [ih (m - r) (Nat.sub_le m r)]
      have hsum := sum_qBinom_mul_sCount (m + 1) d
      rw [Finset.sum_range_succ', qBinom_zero_right, one_mul, Nat.sub_zero] at hsum
      have hsub :
          (∑ k ∈ Finset.range (m + 1), qBinom 2 (m + 1) (k + 1) * sCount (m + 1 - (k + 1)) d) =
            ∑ r ∈ Finset.range (m + 1), qBinom 2 (m + 1) (r + 1) * sCount (m - r) d :=
        Finset.sum_congr rfl fun r _ ↦ by rw [Nat.succ_sub_succ_eq_sub]
      rw [hsub] at hsum
      rw [hcongr, ← hsum]
      exact Nat.add_sub_cancel_left _ _

/-- Exact equality `Matrix.sCount m d = Matrix.sCountRec m d` for all $m, d \in \mathbb{N}$. -/
theorem sCount_eq_sCountRec (m d : ℕ) : sCount m d = sCountRec m d :=
  (sCountRecAux_eq_sCount d m m le_rfl).symm

/-- Explicit radical-partition step recurrence for `Matrix.sCountRec`. -/
theorem sCountRec_succ (m d : ℕ) :
    sCountRec (m + 1) d =
      2 ^ (d * (m + 1).choose 2) -
        ∑ r ∈ Finset.range (m + 1), qBinom 2 (m + 1) (r + 1) * sCountRec (m - r) d := by
  simp only [← sCount_eq_sCountRec]
  have hsum := sum_qBinom_mul_sCount (m + 1) d
  rw [Finset.sum_range_succ', qBinom_zero_right, one_mul, Nat.sub_zero] at hsum
  have hsub :
      (∑ k ∈ Finset.range (m + 1), qBinom 2 (m + 1) (k + 1) * sCount (m + 1 - (k + 1)) d) =
        ∑ r ∈ Finset.range (m + 1), qBinom 2 (m + 1) (r + 1) * sCount (m - r) d :=
    Finset.sum_congr rfl fun r _ ↦ by rw [Nat.succ_sub_succ_eq_sub]
  rw [hsub] at hsum
  rw [← hsum]
  exact (Nat.add_sub_cancel_left _ _).symm

section ParameterEvaluations

private lemma eval_tCount (m d : ℕ) :
    tCount m d =
      (∏ i ∈ Finset.range d, (2 ^ (m + d) - 2 ^ i)) /
        (∏ i ∈ Finset.range d, (2 ^ d - 2 ^ i)) :=
  tCount_eq_div_prod m d

private lemma qBinom_two_eq_tCount {n k : ℕ} (hk : k ≤ n) :
    qBinom 2 n k = tCount (n - k) k := by
  rw [tCount_eq_qBinom, Nat.sub_add_cancel hk]

/-- Subspace count $t_{2,1} = 7$ ($n = 3$). -/
theorem tCount_two_one : tCount 2 1 = 7 := by
  rw [eval_tCount]; norm_num [Finset.prod_range_succ]

/-- Full-rank skew-symmetric sequence count $s_{2,1} = 1$ ($n = 3$). -/
theorem sCount_two_one : sCount 2 1 = 1 := by
  rw [sCount_two_left]; norm_num

/-- Subspace count $t_{2,2} = 35$ ($n = 4$). -/
theorem tCount_two_two : tCount 2 2 = 35 := by
  rw [eval_tCount]; norm_num [Finset.prod_range_succ]

/-- Full-rank skew-symmetric sequence count $s_{2,2} = 3$ ($n = 4$). -/
theorem sCount_two_two : sCount 2 2 = 3 := by
  rw [sCount_two_left]; norm_num

/-- Subspace count $t_{4,1} = 31$ ($n = 5$). -/
theorem tCount_four_one : tCount 4 1 = 31 := by
  rw [eval_tCount]; norm_num [Finset.prod_range_succ]

/-- Subspace count $t_{3,2} = 155$ ($n = 5$). -/
theorem tCount_three_two : tCount 3 2 = 155 := by
  rw [eval_tCount]; norm_num [Finset.prod_range_succ]

/-- Subspace count $t_{2,3} = 155$ ($n = 5$). -/
theorem tCount_two_three : tCount 2 3 = 155 := by
  rw [eval_tCount]; norm_num [Finset.prod_range_succ]

/-- Full-rank skew-symmetric sequence count $s_{2,3} = 7$ ($n = 5$). -/
theorem sCount_two_three : sCount 2 3 = 7 := by
  rw [sCount_two_left]; norm_num

/-- Subspace count $t_{4,2} = 651$ ($n = 6$). -/
theorem tCount_four_two : tCount 4 2 = 651 := by
  rw [eval_tCount]; norm_num [Finset.prod_range_succ]

/-- Subspace count $t_{3,3} = 1395$ ($n = 6$). -/
theorem tCount_three_three : tCount 3 3 = 1395 := by
  rw [eval_tCount]; norm_num [Finset.prod_range_succ]

/-- Subspace count $t_{2,4} = 651$ ($n = 6$). -/
theorem tCount_two_four : tCount 2 4 = 651 := by
  rw [eval_tCount]; norm_num [Finset.prod_range_succ]

/-- Full-rank skew-symmetric sequence count $s_{2,4} = 15$ ($n = 6$). -/
theorem sCount_two_four : sCount 2 4 = 15 := by
  rw [sCount_two_left]; norm_num

/-- Subspace count $t_{6,1} = 127$ ($n = 7$). -/
theorem tCount_six_one : tCount 6 1 = 127 := by
  rw [eval_tCount]; norm_num [Finset.prod_range_succ]

/-- Subspace count $t_{5,2} = 2667$ ($n = 7$). -/
theorem tCount_five_two : tCount 5 2 = 2667 := by
  rw [eval_tCount]; norm_num [Finset.prod_range_succ]

/-- Subspace count $t_{4,3} = 11811$ ($n = 7$). -/
theorem tCount_four_three : tCount 4 3 = 11811 := by
  rw [eval_tCount]; norm_num [Finset.prod_range_succ]

/-- Subspace count $t_{3,4} = 11811$ ($n = 7$). -/
theorem tCount_three_four : tCount 3 4 = 11811 := by
  rw [eval_tCount]; norm_num [Finset.prod_range_succ]

/-- Subspace count $t_{2,5} = 2667$ ($n = 7$). -/
theorem tCount_two_five : tCount 2 5 = 2667 := by
  rw [eval_tCount]; norm_num [Finset.prod_range_succ]

/-- Full-rank skew-symmetric sequence count $s_{2,5} = 31$ ($n = 7$). -/
theorem sCount_two_five : sCount 2 5 = 31 := by
  rw [sCount_two_left]; norm_num

/-- Subspace count $t_{6,2} = 10795$ ($n = 8$). -/
theorem tCount_six_two : tCount 6 2 = 10795 := by
  rw [eval_tCount]; norm_num [Finset.prod_range_succ]

/-- Subspace count $t_{5,3} = 97155$ ($n = 8$). -/
theorem tCount_five_three : tCount 5 3 = 97155 := by
  rw [eval_tCount]; norm_num [Finset.prod_range_succ]

/-- Subspace count $t_{4,4} = 200787$ ($n = 8$). -/
theorem tCount_four_four : tCount 4 4 = 200787 := by
  rw [eval_tCount]; norm_num [Finset.prod_range_succ]

/-- Subspace count $t_{3,5} = 97155$ ($n = 8$). -/
theorem tCount_three_five : tCount 3 5 = 97155 := by
  rw [eval_tCount]; norm_num [Finset.prod_range_succ]

/-- Subspace count $t_{2,6} = 10795$ ($n = 8$). -/
theorem tCount_two_six : tCount 2 6 = 10795 := by
  rw [eval_tCount]; norm_num [Finset.prod_range_succ]

/-- Full-rank skew-symmetric sequence count $s_{2,6} = 63$ ($n = 8$). -/
theorem sCount_two_six : sCount 2 6 = 63 := by
  rw [sCount_two_left]; norm_num

private lemma sCount_three_eq (d : ℕ) :
    sCount 3 d = 2 ^ (d * 3) - (7 * sCount 2 d + 1) := by
  have h := sum_qBinom_mul_sCount 3 d
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self] at h
  have h31 : 3 - 1 = 2 := rfl
  have h32 : 3 - 2 = 1 := rfl
  have hc : Nat.choose 3 2 = 3 := rfl
  rw [h31, h32, qBinom_zero_right, one_mul, qBinom_self, one_mul, sCount_one_left, mul_zero,
    sCount_zero_left, qBinom_two_eq_tCount (by decide : 1 ≤ 3), tCount_two_one, hc] at h
  omega

private lemma sCount_four_eq (d : ℕ) :
    sCount 4 d = 2 ^ (d * 6) - (15 * sCount 3 d + 35 * sCount 2 d + 1) := by
  have h := sum_qBinom_mul_sCount 4 d
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self] at h
  have h41 : 4 - 1 = 3 := rfl
  have h42 : 4 - 2 = 2 := rfl
  have h43 : 4 - 3 = 1 := rfl
  have hc : Nat.choose 4 2 = 6 := rfl
  have hq41 : qBinom 2 4 1 = 15 := by
    rw [qBinom_two_eq_tCount (by decide), eval_tCount]; norm_num [Finset.prod_range_succ]
  rw [h41, h42, h43, qBinom_zero_right, one_mul, qBinom_self, one_mul, sCount_one_left, mul_zero,
    sCount_zero_left, hq41, qBinom_two_eq_tCount (by decide : 2 ≤ 4), tCount_two_two, hc] at h
  omega

private lemma sCount_five_eq (d : ℕ) :
    sCount 5 d = 2 ^ (d * 10) - (31 * sCount 4 d + 155 * sCount 3 d + 155 * sCount 2 d + 1) := by
  have h := sum_qBinom_mul_sCount 5 d
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self] at h
  have h51 : 5 - 1 = 4 := rfl
  have h52 : 5 - 2 = 3 := rfl
  have h53 : 5 - 3 = 2 := rfl
  have h54 : 5 - 4 = 1 := rfl
  have hc : Nat.choose 5 2 = 10 := rfl
  rw [h51, h52, h53, h54, qBinom_zero_right, one_mul, qBinom_self, one_mul, sCount_one_left,
    mul_zero, sCount_zero_left, qBinom_two_eq_tCount (by decide : 1 ≤ 5), tCount_four_one,
    qBinom_two_eq_tCount (by decide : 2 ≤ 5), tCount_three_two,
    qBinom_two_eq_tCount (by decide : 3 ≤ 5), tCount_two_three, hc] at h
  omega

private lemma sCount_six_eq (d : ℕ) :
    sCount 6 d =
      2 ^ (d * 15) -
        (63 * sCount 5 d + 651 * sCount 4 d + 1395 * sCount 3 d + 651 * sCount 2 d + 1) := by
  have h := sum_qBinom_mul_sCount 6 d
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self] at h
  have h61 : 6 - 1 = 5 := rfl
  have h62 : 6 - 2 = 4 := rfl
  have h63 : 6 - 3 = 3 := rfl
  have h64 : 6 - 4 = 2 := rfl
  have h65 : 6 - 5 = 1 := rfl
  have hc : Nat.choose 6 2 = 15 := rfl
  have hq61 : qBinom 2 6 1 = 63 := by
    rw [qBinom_two_eq_tCount (by decide), eval_tCount]; norm_num [Finset.prod_range_succ]
  rw [h61, h62, h63, h64, h65, qBinom_zero_right, one_mul, qBinom_self, one_mul, sCount_one_left,
    mul_zero, sCount_zero_left, hq61, qBinom_two_eq_tCount (by decide : 2 ≤ 6), tCount_four_two,
    qBinom_two_eq_tCount (by decide : 3 ≤ 6), tCount_three_three,
    qBinom_two_eq_tCount (by decide : 4 ≤ 6), tCount_two_four, hc] at h
  omega

/-- Full-rank skew-symmetric sequence count $s_{3,2} = 42$ ($n = 5$). -/
theorem sCount_three_two : sCount 3 2 = 42 := by
  rw [sCount_three_eq, sCount_two_two]; norm_num

/-- Full-rank skew-symmetric sequence count $s_{3,3} = 462$ ($n = 6$). -/
theorem sCount_three_three : sCount 3 3 = 462 := by
  rw [sCount_three_eq, sCount_two_three]; norm_num

/-- Full-rank skew-symmetric sequence count $s_{3,4} = 3990$ ($n = 7$). -/
theorem sCount_three_four : sCount 3 4 = 3990 := by
  rw [sCount_three_eq, sCount_two_four]; norm_num

/-- Full-rank skew-symmetric sequence count $s_{3,5} = 32550$ ($n = 8$). -/
theorem sCount_three_five : sCount 3 5 = 32550 := by
  rw [sCount_three_eq, sCount_two_five]; norm_num

/-- Full-rank skew-symmetric sequence count $s_{4,1} = 28$ ($n = 5$). -/
theorem sCount_four_one : sCount 4 1 = 28 := by
  rw [sCount_four_eq, sCount_one_right_of_odd (⟨1, rfl⟩ : Odd 3), sCount_two_one]; norm_num

/-- Full-rank skew-symmetric sequence count $s_{4,2} = 3360$ ($n = 6$). -/
theorem sCount_four_two : sCount 4 2 = 3360 := by
  rw [sCount_four_eq, sCount_three_two, sCount_two_two]; norm_num

/-- Full-rank skew-symmetric sequence count $s_{4,3} = 254968$ ($n = 7$). -/
theorem sCount_four_three : sCount 4 3 = 254968 := by
  rw [sCount_four_eq, sCount_three_three, sCount_two_three]; norm_num

/-- Full-rank skew-symmetric sequence count $s_{4,4} = 16716840$ ($n = 8$). -/
theorem sCount_four_four : sCount 4 4 = 16716840 := by
  rw [sCount_four_eq, sCount_three_four, sCount_two_four]; norm_num

/-- Full-rank skew-symmetric sequence count $s_{5,2} = 937440$ ($n = 7$). -/
theorem sCount_five_two : sCount 5 2 = 937440 := by
  rw [sCount_five_eq, sCount_four_two, sCount_three_two, sCount_two_two]; norm_num

/-- Full-rank skew-symmetric sequence count $s_{5,3} = 1065765120$ ($n = 8$). -/
theorem sCount_five_three : sCount 5 3 = 1065765120 := by
  rw [sCount_five_eq, sCount_four_three, sCount_three_three, sCount_two_three]; norm_num

/-- Full-rank skew-symmetric sequence count $s_{6,1} = 13888$ ($n = 7$). -/
theorem sCount_six_one : sCount 6 1 = 13888 := by
  rw [sCount_six_eq, sCount_one_right_of_odd (⟨2, rfl⟩ : Odd 5), sCount_four_one,
    sCount_one_right_of_odd (⟨1, rfl⟩ : Odd 3), sCount_two_one]
  norm_num

/-- Full-rank skew-symmetric sequence count $s_{6,2} = 1012435200$ ($n = 8$). -/
theorem sCount_six_two : sCount 6 2 = 1012435200 := by
  rw [sCount_six_eq, sCount_five_two, sCount_four_two, sCount_three_two, sCount_two_two]; norm_num

end ParameterEvaluations

section NondegSubspaceEvaluations

/-- For $m > 0$, $s_{m,1}$ equals the number of $1$-dimensional nondegenerate subspaces of
$\Lambda_m$. -/
theorem sCount_one_right_eq_nondegAltSubspaceCount {m : ℕ} (hm : 0 < m) :
    sCount m 1 = nondegAltSubspaceCount m 1 := by
  rw [sCount_eq_sum_nondegAltSubspaceCount hm 1]
  have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  have hp1 : ∏ i ∈ Finset.range 1, (2 ^ 1 - 2 ^ i) = 1 := by norm_num [Finset.prod_range_succ]
  rw [hIcc, Finset.sum_singleton, hp1, mul_one]

/-- For $m > 0$, $s_{m,2} = 3 \cdot \mathrm{nondegAltSubspaceCount}(m, 1) +
6 \cdot \mathrm{nondegAltSubspaceCount}(m, 2)$. -/
theorem sCount_two_right_eq_nondegAltSubspaceCount {m : ℕ} (hm : 0 < m) :
    sCount m 2 = 3 * nondegAltSubspaceCount m 1 + 6 * nondegAltSubspaceCount m 2 := by
  rw [sCount_eq_sum_nondegAltSubspaceCount hm 2]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have hp1 : ∏ i ∈ Finset.range 1, (2 ^ 2 - 2 ^ i) = 3 := by norm_num [Finset.prod_range_succ]
  have hp2 : ∏ i ∈ Finset.range 2, (2 ^ 2 - 2 ^ i) = 6 := by norm_num [Finset.prod_range_succ]
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton, hp1, hp2]
  ring

/-- For $m > 0$, $s_{m,3} = 7 \cdot \mathrm{nondegAltSubspaceCount}(m, 1) +
42 \cdot \mathrm{nondegAltSubspaceCount}(m, 2) +
168 \cdot \mathrm{nondegAltSubspaceCount}(m, 3)$. -/
theorem sCount_three_right_eq_nondegAltSubspaceCount {m : ℕ} (hm : 0 < m) :
    sCount m 3 =
      7 * nondegAltSubspaceCount m 1 + 42 * nondegAltSubspaceCount m 2 +
        168 * nondegAltSubspaceCount m 3 := by
  rw [sCount_eq_sum_nondegAltSubspaceCount hm 3]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hp1 : ∏ i ∈ Finset.range 1, (2 ^ 3 - 2 ^ i) = 7 := by norm_num [Finset.prod_range_succ]
  have hp2 : ∏ i ∈ Finset.range 2, (2 ^ 3 - 2 ^ i) = 42 := by norm_num [Finset.prod_range_succ]
  have hp3 : ∏ i ∈ Finset.range 3, (2 ^ 3 - 2 ^ i) = 168 := by norm_num [Finset.prod_range_succ]
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    hp1, hp2, hp3]
  ring

/-- For $m > 0$, $s_{m,4} = 15 \cdot \mathrm{nondegAltSubspaceCount}(m, 1) +
210 \cdot \mathrm{nondegAltSubspaceCount}(m, 2) +
2520 \cdot \mathrm{nondegAltSubspaceCount}(m, 3) +
20160 \cdot \mathrm{nondegAltSubspaceCount}(m, 4)$. -/
theorem sCount_four_right_eq_nondegAltSubspaceCount {m : ℕ} (hm : 0 < m) :
    sCount m 4 =
      15 * nondegAltSubspaceCount m 1 + 210 * nondegAltSubspaceCount m 2 +
        2520 * nondegAltSubspaceCount m 3 + 20160 * nondegAltSubspaceCount m 4 := by
  rw [sCount_eq_sum_nondegAltSubspaceCount hm 4]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have hp1 : ∏ i ∈ Finset.range 1, (2 ^ 4 - 2 ^ i) = 15 := by norm_num [Finset.prod_range_succ]
  have hp2 : ∏ i ∈ Finset.range 2, (2 ^ 4 - 2 ^ i) = 210 := by norm_num [Finset.prod_range_succ]
  have hp3 : ∏ i ∈ Finset.range 3, (2 ^ 4 - 2 ^ i) = 2520 := by norm_num [Finset.prod_range_succ]
  have hp4 : ∏ i ∈ Finset.range 4, (2 ^ 4 - 2 ^ i) = 20160 := by norm_num [Finset.prod_range_succ]
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, hp1, hp2, hp3, hp4]
  ring

/-- There are no $1$-dimensional nondegenerate subspaces in $\Lambda_3$. -/
theorem nondegAltSubspaceCount_three_one : nondegAltSubspaceCount 3 1 = 0 := by
  rw [← sCount_one_right_eq_nondegAltSubspaceCount (by decide)]
  exact sCount_one_right_of_odd ⟨1, rfl⟩

/-- Every $2$-dimensional subspace of $\Lambda_3$ is nondegenerate, giving $7$ nondegenerate planes.
-/
theorem nondegAltSubspaceCount_three_two : nondegAltSubspaceCount 3 2 = 7 := by
  have h := sCount_two_right_eq_nondegAltSubspaceCount (by decide : 0 < 3)
  rw [sCount_three_two, nondegAltSubspaceCount_three_one] at h
  omega

/-- The unique $3$-dimensional subspace $\Lambda_3$ itself is nondegenerate. -/
theorem nondegAltSubspaceCount_three_three : nondegAltSubspaceCount 3 3 = 1 := by
  have h := sCount_three_right_eq_nondegAltSubspaceCount (by decide : 0 < 3)
  rw [sCount_three_three, nondegAltSubspaceCount_three_one, nondegAltSubspaceCount_three_two] at h
  omega

/-- There are $28$ nondegenerate $1$-dimensional subspaces in $\Lambda_4$. -/
theorem nondegAltSubspaceCount_four_one : nondegAltSubspaceCount 4 1 = 28 := by
  rw [← sCount_one_right_eq_nondegAltSubspaceCount (by decide), sCount_four_one]

/-- There are $546$ nondegenerate $2$-dimensional subspaces in $\Lambda_4$. -/
theorem nondegAltSubspaceCount_four_two : nondegAltSubspaceCount 4 2 = 546 := by
  have h := sCount_two_right_eq_nondegAltSubspaceCount (by decide : 0 < 4)
  rw [sCount_four_two, nondegAltSubspaceCount_four_one] at h
  omega

/-- There are $1380$ nondegenerate $3$-dimensional subspaces in $\Lambda_4$. -/
theorem nondegAltSubspaceCount_four_three : nondegAltSubspaceCount 4 3 = 1380 := by
  have h := sCount_three_right_eq_nondegAltSubspaceCount (by decide : 0 < 4)
  rw [sCount_four_three, nondegAltSubspaceCount_four_one, nondegAltSubspaceCount_four_two] at h
  omega

/-- All $651$ subspaces of dimension $4$ in $\Lambda_4$ are nondegenerate. -/
theorem nondegAltSubspaceCount_four_four : nondegAltSubspaceCount 4 4 = 651 := by
  have h := sCount_four_right_eq_nondegAltSubspaceCount (by decide : 0 < 4)
  rw [sCount_four_four, nondegAltSubspaceCount_four_one, nondegAltSubspaceCount_four_two,
    nondegAltSubspaceCount_four_three] at h
  omega

/-- There are no $1$-dimensional nondegenerate subspaces in $\Lambda_5$. -/
theorem nondegAltSubspaceCount_five_one : nondegAltSubspaceCount 5 1 = 0 := by
  rw [← sCount_one_right_eq_nondegAltSubspaceCount (by decide)]
  exact sCount_one_right_of_odd ⟨2, rfl⟩

/-- There are $156{,}240$ nondegenerate $2$-dimensional subspaces in $\Lambda_5$. -/
theorem nondegAltSubspaceCount_five_two : nondegAltSubspaceCount 5 2 = 156240 := by
  have h := sCount_two_right_eq_nondegAltSubspaceCount (by decide : 0 < 5)
  rw [sCount_five_two, nondegAltSubspaceCount_five_one] at h
  omega

/-- There are $6{,}304{,}780$ nondegenerate $3$-dimensional subspaces in $\Lambda_5$. -/
theorem nondegAltSubspaceCount_five_three : nondegAltSubspaceCount 5 3 = 6304780 := by
  have h := sCount_three_right_eq_nondegAltSubspaceCount (by decide : 0 < 5)
  rw [sCount_five_three, nondegAltSubspaceCount_five_one, nondegAltSubspaceCount_five_two] at h
  omega

/-- There are $13{,}888$ invertible ($1$-dimensional nondegenerate) binary skew-symmetric matrices
in $\Lambda_6$. -/
theorem nondegAltSubspaceCount_six_one : nondegAltSubspaceCount 6 1 = 13888 := by
  rw [← sCount_one_right_eq_nondegAltSubspaceCount (by decide), sCount_six_one]

/-- There are $168{,}732{,}256$ nondegenerate $2$-dimensional subspaces in $\Lambda_6$. -/
theorem nondegAltSubspaceCount_six_two : nondegAltSubspaceCount 6 2 = 168732256 := by
  have h := sCount_two_right_eq_nondegAltSubspaceCount (by decide : 0 < 6)
  rw [sCount_six_two, nondegAltSubspaceCount_six_one] at h
  omega

/-- Decomposition of $s_{6,2} = 1{,}012{,}435{,}200$ into the $6 \times 168{,}732{,}256 =
1{,}012{,}393{,}536$ ordered bases of nondegenerate $2$-dimensional subspaces of $\Lambda_6$ plus
the $3 \times 13{,}888 = 41{,}664$ rank-$6$ length-$2$ sequences $(B, 0), (0, B), (B, B)$ spanning a
$1$-dimensional subspace. -/
theorem six_mul_nondegAltSubspaceCount_six_two_add_three_mul_six_one :
    6 * nondegAltSubspaceCount 6 2 + 3 * nondegAltSubspaceCount 6 1 = 1012435200 := by
  rw [nondegAltSubspaceCount_six_two, nondegAltSubspaceCount_six_one]

end NondegSubspaceEvaluations

section NontrivialStructureCounts

/-- Total number of nontrivial binary alternating algebra (equivalently, nontrivial binary bibrace)
operations on an $n$-dimensional $\mathbb{F}_2$-vector space, summed over admissible annihilator
dimensions $1 \le d \le n - 2$:
$\sum_{d=1}^{n-2} t_{n-d, d} \cdot s_{n-d, d}$. -/
noncomputable def nontrivialStructureCount (n : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 (n - 2), tCount (n - d) d * sCount (n - d) d

/-- Definitional equation for `Matrix.nontrivialStructureCount`. -/
theorem nontrivialStructureCount_def (n : ℕ) :
    nontrivialStructureCount n =
      ∑ d ∈ Finset.Icc 1 (n - 2), tCount (n - d) d * sCount (n - d) d :=
  rfl

/-- Computable expression for `Matrix.nontrivialStructureCount` via `qBinom` and
`Matrix.sCountRec`. -/
theorem nontrivialStructureCount_eq_sum_sCountRec (n : ℕ) :
    nontrivialStructureCount n =
      ∑ d ∈ Finset.Icc 1 (n - 2), qBinom 2 n d * sCountRec (n - d) d := by
  rw [nontrivialStructureCount_def]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdn : d ≤ n := by
    have hle := (Finset.mem_Icc.mp hd).2
    omega
  rw [tCount_eq_qBinom, Nat.sub_add_cancel hdn, sCount_eq_sCountRec]

/-- On $4$-bit blocks ($n = 4$), there are exactly $105$ nontrivial binary bibrace operations. -/
theorem nontrivialStructureCount_four : nontrivialStructureCount 4 = 105 := by
  rw [nontrivialStructureCount_def]
  have hIcc : Finset.Icc 1 (4 - 2) = {1, 2} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton,
    show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl,
    sCount_one_right_of_odd (⟨1, rfl⟩ : Odd 3), mul_zero, zero_add, tCount_two_two, sCount_two_two]

/-- On $8$-bit blocks ($n = 8$), there are exactly $117{,}833{,}335{,}446{,}015$ nontrivial binary
bibrace operations. -/
theorem nontrivialStructureCount_eight : nontrivialStructureCount 8 = 117833335446015 := by
  rw [nontrivialStructureCount_def]
  have hIcc : Finset.Icc 1 (8 - 2) = {1, 2, 3, 4, 5, 6} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    show 8 - 1 = 7 from rfl, show 8 - 2 = 6 from rfl, show 8 - 3 = 5 from rfl,
    show 8 - 4 = 4 from rfl, show 8 - 5 = 3 from rfl, show 8 - 6 = 2 from rfl,
    sCount_one_right_of_odd (⟨3, rfl⟩ : Odd 7), mul_zero, zero_add,
    tCount_six_two, sCount_six_two, tCount_five_three, sCount_five_three,
    tCount_four_four, sCount_four_four, tCount_three_five, sCount_three_five,
    tCount_two_six, sCount_two_six]
  norm_num

/-- Entropy bounds for $8$-bit binary bibrace operations:
$2^{46} < \mathrm{nontrivialStructureCount}(8) < 2^{47}$. -/
theorem nontrivialStructureCount_eight_bounds :
    2 ^ 46 < nontrivialStructureCount 8 ∧ nontrivialStructureCount 8 < 2 ^ 47 := by
  rw [nontrivialStructureCount_eight]
  norm_num

end NontrivialStructureCounts

end Papers.arxiv_2510_05848
