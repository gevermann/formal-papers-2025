module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, Leonardo De Novellis,
   "Identifying Kronecker product factorizations", arXiv:2510.25292,
   https://arxiv.org/abs/2510.25292, DOI: https://doi.org/10.1016/j.laa.2026.07.016. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25292.UniquenessAndProb
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.LinearAlgebra.Matrix.Rank
import PaperLib.Algebra.ContinuedFractions.Multiplicity
import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
import PaperLib.LinearAlgebra.SemiTensorProduct.Basic
import Mathlib.Data.Nat.Factors

/-!
# Linear-Index Algorithm, Combining Factorizations, Branches, and Maximal Matrices

Formalizes Section 3 of
`Article.tex` (`arXiv:2510.25292`) under standard Lean axioms.

## Main declarations

* Linear index & Van Loan (`Article.tex:410-505`): `linIndex`, `invLinIndex`, `splitPairSet`,
  `equivalency_cartesian`, `vanLoanRearrange`,
  `pairFactorization_iff_exists_vecMulVec`, `hasPairFactorization_iff_vanLoan_vecMulVec`,
  `pairFactorization_field_iff_vanLoan_rank_le_one`, `exMatrixDiag3`, `exMatrixBlockL`.
* Combining factorizations (`Article.tex:512-604`): `twoFact_to_threeFact`,
  `twoFact_to_threeFact_field`, `cor_fact1`, `cor_fact2`.
* Branches & primality (`Article.tex:605-718`): `mem_branchesFrom_iff`, `mem_branchesOf_iff`,
  `hasFactorization_sizesOfBranch`, `primality_1_right`, `primality_1_left`,
  `erratum_primality1_proper_divisor`, `erratum_primality1_zero_matrix`,
  `exists_branch_of_isPrimeFactorization`, `maximal_mat_theorem`, `cor_primality_2`,
  `erratum_zero_matrix_branch_incomplete`, `factorization_length_le_sum_exponents`.

## Source correspondence & errata

Formalizes `Article.tex` (`arXiv:2510.25292`), L410–718.
`Article.tex:650-653` omits `n₂' < n₂` (resp. `n₁' < n₁`) and `A ≠ 0` (witnessed by
`erratum_primality1_proper_divisor` and `erratum_primality1_zero_matrix`), and `Article.tex:691`
requires `A ≠ 0` (`erratum_zero_matrix_branch_incomplete`); `primality_1_right`,
`primality_1_left`, and `exists_branch_of_isPrimeFactorization` prove the repaired claims.
-/

public section

namespace Papers.arxiv_2510_25292

open Matrix PaperLib.Matrix

section LinearIndexAndVanLoan

/-- Column-major 1-based linear index `1 + j * n + i` (`Article.tex:415`). -/
def linIndex (n : ℕ) (i j : Fin n) : ℕ := 1 + (j : ℕ) * n + (i : ℕ)

theorem linIndex_def (n : ℕ) (i j : Fin n) :
    linIndex n i j = 1 + (j : ℕ) * n + (i : ℕ) := by rfl

/-- Bounds `1 ≤ linIndex n i j ≤ n * n`. -/
theorem linIndex_bounds {n : ℕ} (i j : Fin n) : 1 ≤ linIndex n i j ∧ linIndex n i j ≤ n * n := by
  rw [linIndex_def]; have h2 : ((j : ℕ) + 1) * n ≤ n * n := Nat.mul_le_mul_right n j.isLt
  rw [Nat.add_mul, Nat.one_mul] at h2; exact ⟨by omega, by have := i.isLt; omega⟩

/-- Inverse of `linIndex n` via Euclidean division (`Article.tex:415`). -/
def invLinIndex (n : ℕ) (hn : 0 < n) (l : ℕ) : Fin n × Fin n :=
  (⟨(l - 1) % n, Nat.mod_lt _ hn⟩, ⟨((l - 1) / n) % n, Nat.mod_lt _ hn⟩)

theorem invLinIndex_def (n : ℕ) (hn : 0 < n) (l : ℕ) : invLinIndex n hn l =
    (⟨(l - 1) % n, Nat.mod_lt _ hn⟩, ⟨((l - 1) / n) % n, Nat.mod_lt _ hn⟩) := by rfl

/-- Left inverse property of `invLinIndex` on `linIndex`. -/
@[simp] theorem invLinIndex_linIndex {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    invLinIndex n hn (linIndex n i j) = (i, j) := by
  rw [invLinIndex_def, linIndex_def]
  have hsub : 1 + (j : ℕ) * n + (i : ℕ) - 1 = (i : ℕ) + n * (j : ℕ) := by
    rw [Nat.mul_comm (j : ℕ) n]; omega
  ext <;> simp [hsub, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt]

/-- Right inverse property of `invLinIndex` on `{1, ..., n * n}`. -/
theorem linIndex_invLinIndex {n : ℕ} (hn : 0 < n) {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ n * n) :
    linIndex n (invLinIndex n hn l).1 (invLinIndex n hn l).2 = l := by
  rw [linIndex_def, invLinIndex_def]
  have hdiv : (l - 1) / n < n := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
  have hm : (l - 1) / n * n + (l - 1) % n = l - 1 := by
    simpa [Nat.mul_comm] using Nat.div_add_mod (l - 1) n
  simp only [Nat.mod_eq_of_lt hdiv]; omega

/-- Injectivity of `linIndex n` on `Fin n × Fin n`. -/
theorem linIndex_injective {n : ℕ} :
    Function.Injective (fun p : Fin n × Fin n ↦ linIndex n p.1 p.2) := fun p _ hpq ↦ by
  simpa [invLinIndex_linIndex] using congrArg (invLinIndex n p.1.pos) hpq

private theorem divNat_finProdFinEquiv {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).divNat = i :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, j))

private theorem modNat_finProdFinEquiv {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).modNat = j :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, j))

private theorem finCongr_div_mod {n n₁ n₂ : ℕ} (h : n₁ * n₂ = n) (k : Fin n) : finCongr h
    (finProdFinEquiv (((finCongr h).symm k).divNat, ((finCongr h).symm k).modNat)) = k :=
  (finCongr h).symm.injective (Fin.ext (by simp [finProdFinEquiv, Nat.mod_add_div]))

private theorem bool_mul_eq_one_iff {a b : BoolSemifield} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  rcases BoolSemifield.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases BoolSemifield.eq_zero_or_eq_one b with rfl | rfl <;> decide

private theorem bool_eq_iff_one {a b : BoolSemifield} : a = b ↔ (a = 1 ↔ b = 1) := by
  rcases BoolSemifield.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases BoolSemifield.eq_zero_or_eq_one b with rfl | rfl <;> decide

/-- Split linear-index pair set `S = {(l₁^k, l₂^k)}` for `A` along `n₁ * n₂ = n`
(`Article.tex:421-424`). -/
noncomputable def splitPairSet {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield)
    (n₁ n₂ : ℕ) (h : n₁ * n₂ = n) : Finset (ℕ × ℕ) :=
  (sparsityPattern A).image fun p ↦
    (linIndex n₁ ((finCongr h).symm p.1).divNat ((finCongr h).symm p.2).divNat,
     linIndex n₂ ((finCongr h).symm p.1).modNat ((finCongr h).symm p.2).modNat)

theorem splitPairSet_def {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield) (n₁ n₂ : ℕ)
    (h : n₁ * n₂ = n) : splitPairSet A n₁ n₂ h = (sparsityPattern A).image fun p ↦
      (linIndex n₁ ((finCongr h).symm p.1).divNat ((finCongr h).symm p.2).divNat,
       linIndex n₂ ((finCongr h).symm p.1).modNat ((finCongr h).symm p.2).modNat) := by rfl

@[simp] theorem mem_splitPairSet_iff {n n₁ n₂ : ℕ}
    {A : Matrix (Fin n) (Fin n) BoolSemifield} {h : n₁ * n₂ = n} {q : ℕ × ℕ} :
    q ∈ splitPairSet A n₁ n₂ h ↔ ∃ i j : Fin n, A i j ≠ 0 ∧
      q = (linIndex n₁ ((finCongr h).symm i).divNat ((finCongr h).symm j).divNat,
           linIndex n₂ ((finCongr h).symm i).modNat ((finCongr h).symm j).modNat) := by
  rw [splitPairSet_def]; simp [mem_sparsityPattern_iff, eq_comm]

private theorem mem_splitPairSet_pair_iff {n n₁ n₂ : ℕ}
    (A : Matrix (Fin n) (Fin n) BoolSemifield) (h : n₁ * n₂ = n) (i₁ j₁ : Fin n₁)
    (i₂ j₂ : Fin n₂) :
    (linIndex n₁ i₁ j₁, linIndex n₂ i₂ j₂) ∈ splitPairSet A n₁ n₂ h ↔
      A (finCongr h (finProdFinEquiv (i₁, i₂))) (finCongr h (finProdFinEquiv (j₁, j₂))) = 1 := by
  rw [mem_splitPairSet_iff]
  refine ⟨fun ⟨i, j, hnz, hq⟩ ↦ ?_, fun h1 ↦ ⟨_, _, h1 ▸ one_ne_zero,
    by simp [divNat_finProdFinEquiv, modNat_finProdFinEquiv]⟩⟩
  obtain ⟨hi₁, hj₁⟩ := Prod.mk.inj (@linIndex_injective n₁ (i₁, j₁)
    (((finCongr h).symm i).divNat, ((finCongr h).symm j).divNat) (Prod.ext_iff.mp hq).1)
  obtain ⟨hi₂, hj₂⟩ := Prod.mk.inj (@linIndex_injective n₂ (i₂, j₂)
    (((finCongr h).symm i).modNat, ((finCongr h).symm j).modNat) (Prod.ext_iff.mp hq).2)
  rw [hi₁, hj₁, hi₂, hj₂, finCongr_div_mod h i, finCongr_div_mod h j]
  exact BoolSemifield.ne_zero_iff_eq_one.mp hnz

private theorem mem_image_invLinIndex_iff {m : ℕ} (hm : 0 < m) {S : Finset ℕ}
    (hB : ∀ l ∈ S, 1 ≤ l ∧ l ≤ m * m) (i j : Fin m) :
    (i, j) ∈ S.image (invLinIndex m hm) ↔ linIndex m i j ∈ S := by
  simp only [Finset.mem_image]
  refine ⟨fun ⟨l, hl, heq⟩ ↦ ?_, fun hl ↦ ⟨linIndex m i j, hl, invLinIndex_linIndex hm i j⟩⟩
  have hlin := congrArg (fun p : Fin m × Fin m ↦ linIndex m p.1 p.2) heq
  rw [linIndex_invLinIndex hm (hB l hl).1 (hB l hl).2] at hlin; rwa [← hlin]

private theorem sum_basisMatrix_apply_eq_one_iff {m : ℕ} (I : Finset (Fin m × Fin m))
    (i j : Fin m) : (∑ p ∈ I, basisMatrix p.1 p.2) i j = 1 ↔ (i, j) ∈ I := by
  rw [Matrix.sum_apply]
  have h0 : ∀ p ∈ I, p ≠ (i, j) → basisMatrix p.1 p.2 i j = 0 := fun p _ hp ↦ by
    simp [basisMatrix_apply, show ¬(p.1 = i ∧ p.2 = j) from fun ⟨a, b⟩ ↦ hp (Prod.ext a b)]
  by_cases hm : (i, j) ∈ I
  · rw [Finset.sum_eq_single (i, j) h0 (fun h ↦ absurd hm h)]; simp [hm]
  · rw [Finset.sum_eq_zero fun p hp ↦ h0 p hp (fun h ↦ hm (h ▸ hp))]; simp [hm]

/-- Cartesian-product characterization of `(n₁, n₂)`-factorizability (`\label{lem: equivalency}`,
`Article.tex:426-444`). -/
theorem equivalency_cartesian {n n₁ n₂ : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (h : n₁ * n₂ = n) :
    HasPairFactorization A n₁ n₂ ↔ ∃ S₁ S₂ : Finset ℕ, splitPairSet A n₁ n₂ h = S₁ ×ˢ S₂ := by
  constructor
  · intro hfac; rcases (hasPairFactorization_def A n₁ n₂).mp hfac with ⟨_, A₁, A₂, hA⟩
    refine ⟨(sparsityPattern A₁).image (fun p ↦ linIndex n₁ p.1 p.2),
      (sparsityPattern A₂).image (fun p ↦ linIndex n₂ p.1 p.2), Finset.ext fun ⟨l₁, l₂⟩ ↦ ?_⟩
    simp only [mem_splitPairSet_iff, Finset.mem_product, Finset.mem_image,
      mem_sparsityPattern_iff, Prod.exists]
    refine ⟨fun ⟨i, j, hnz, hq⟩ ↦ ?_, fun ⟨⟨i₁, j₁, h1, hl₁⟩, ⟨i₂, j₂, h2, hl₂⟩⟩ ↦ ?_⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      rw [hA, Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerReindex_apply] at hnz
      obtain ⟨h1, h2⟩ := bool_mul_eq_one_iff.mp (BoolSemifield.ne_zero_iff_eq_one.mp hnz)
      exact ⟨⟨_, _, h1 ▸ one_ne_zero, rfl⟩, ⟨_, _, h2 ▸ one_ne_zero, rfl⟩⟩
    · subst hl₁; subst hl₂
      refine ⟨finCongr h (finProdFinEquiv (i₁, i₂)), finCongr h (finProdFinEquiv (j₁, j₂)),
        ?_, by simp [divNat_finProdFinEquiv, modNat_finProdFinEquiv]⟩
      rw [hA, Matrix.reindex_apply, Matrix.submatrix_apply]
      change kroneckerReindex A₁ A₂ (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) ≠ 0
      rw [kroneckerReindex_apply_finProdFinEquiv, BoolSemifield.ne_zero_iff_eq_one.mp h1,
        BoolSemifield.ne_zero_iff_eq_one.mp h2, mul_one]; exact one_ne_zero
  · rintro ⟨S₁, S₂, hS⟩; by_cases hne : S₁.Nonempty ∧ S₂.Nonempty
    · obtain ⟨⟨l₁₀, hl₁₀⟩, ⟨l₂₀, hl₂₀⟩⟩ := hne
      have hS₁_b : ∀ l₁ ∈ S₁, 1 ≤ l₁ ∧ l₁ ≤ n₁ * n₁ := fun l₁ hl₁ ↦ by
        have hm : (l₁, l₂₀) ∈ splitPairSet A n₁ n₂ h := hS ▸ Finset.mem_product.mpr ⟨hl₁, hl₂₀⟩
        rcases mem_splitPairSet_iff.mp hm with ⟨_, _, _, hq⟩
        rw [(Prod.mk.inj hq).1]; exact linIndex_bounds _ _
      have hS₂_b : ∀ l₂ ∈ S₂, 1 ≤ l₂ ∧ l₂ ≤ n₂ * n₂ := fun l₂ hl₂ ↦ by
        have hm : (l₁₀, l₂) ∈ splitPairSet A n₁ n₂ h := hS ▸ Finset.mem_product.mpr ⟨hl₁₀, hl₂⟩
        rcases mem_splitPairSet_iff.mp hm with ⟨_, _, _, hq⟩
        rw [(Prod.mk.inj hq).2]; exact linIndex_bounds _ _
      refine (hasPairFactorization_def _ _ _).mpr ⟨h,
        ∑ p ∈ S₁.image (invLinIndex n₁ hn₁), basisMatrix p.1 p.2,
        ∑ p ∈ S₂.image (invLinIndex n₂ hn₂), basisMatrix p.1 p.2, Matrix.ext fun i j ↦ ?_⟩
      have hmemp : (linIndex n₁ ((finCongr h).symm i).divNat ((finCongr h).symm j).divNat,
          linIndex n₂ ((finCongr h).symm i).modNat ((finCongr h).symm j).modNat) ∈ S₁ ×ˢ S₂ ↔ _ :=
        Finset.mem_product
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerReindex_apply, bool_eq_iff_one,
        bool_mul_eq_one_iff, sum_basisMatrix_apply_eq_one_iff,
        mem_image_invLinIndex_iff hn₁ hS₁_b, sum_basisMatrix_apply_eq_one_iff,
        mem_image_invLinIndex_iff hn₂ hS₂_b, ← hmemp, ← hS, mem_splitPairSet_pair_iff,
        finCongr_div_mod h i, finCongr_div_mod h j]
    · have hSe : splitPairSet A n₁ n₂ h = ∅ := (not_and_or.mp hne).elim
        (fun h1 ↦ by simpa [Finset.not_nonempty_iff_eq_empty.mp h1] using hS)
        (fun h2 ↦ by simpa [Finset.not_nonempty_iff_eq_empty.mp h2] using hS)
      rw [splitPairSet_def, Finset.image_eq_empty] at hSe
      have hA0 : A = 0 := Matrix.ext fun i j ↦ by
        rw [Matrix.zero_apply]; by_contra h0
        simpa [hSe] using (mem_sparsityPattern_iff (X := A) (p := (i, j))).mpr h0
      exact (hasPairFactorization_def _ _ _).mpr ⟨h, 0, 0, by rw [hA0]; simp⟩

/-- Van Loan's rearrangement matrix `\mathcal{R}(A)` (`Article.tex:502-504`), ordering the
`n₁²` row indices by column-major block `(j₁, i₁)` and `n₂²` column indices by `(j₂, i₂)`. -/
def vanLoanRearrange {n : ℕ} {α : Type*} (A : Matrix (Fin n) (Fin n) α)
    (n₁ n₂ : ℕ) (h : n₁ * n₂ = n) : Matrix (Fin (n₁ * n₁)) (Fin (n₂ * n₂)) α :=
  Matrix.of fun r c ↦ A (finCongr h (finProdFinEquiv (r.modNat, c.modNat)))
    (finCongr h (finProdFinEquiv (r.divNat, c.divNat)))

theorem vanLoanRearrange_def {n : ℕ} {α : Type*} (A : Matrix (Fin n) (Fin n) α)
    (n₁ n₂ : ℕ) (h : n₁ * n₂ = n) : vanLoanRearrange A n₁ n₂ h = Matrix.of fun r c ↦
      A (finCongr h (finProdFinEquiv (r.modNat, c.modNat)))
        (finCongr h (finProdFinEquiv (r.divNat, c.divNat))) := by rfl

@[simp] theorem vanLoanRearrange_apply {n : ℕ} {α : Type*} (A : Matrix (Fin n) (Fin n) α)
    (n₁ n₂ : ℕ) (h : n₁ * n₂ = n) (r : Fin (n₁ * n₁)) (c : Fin (n₂ * n₂)) :
    vanLoanRearrange A n₁ n₂ h r c = A (finCongr h (finProdFinEquiv (r.modNat, c.modNat)))
      (finCongr h (finProdFinEquiv (r.divNat, c.divNat))) := by rfl

/-- Nonzero positions of `vanLoanRearrange` vs `splitPairSet` (`Article.tex:503`). -/
theorem vanLoanRearrange_ne_zero_iff_mem_splitPairSet {n n₁ n₂ : ℕ}
    (A : Matrix (Fin n) (Fin n) BoolSemifield) (h : n₁ * n₂ = n)
    (r : Fin (n₁ * n₁)) (c : Fin (n₂ * n₂)) :
    vanLoanRearrange A n₁ n₂ h r c ≠ 0 ↔
      ((r : ℕ) + 1, (c : ℕ) + 1) ∈ splitPairSet A n₁ n₂ h := by
  have hr : (r : ℕ) + 1 = linIndex n₁ r.modNat r.divNat := by
    rw [linIndex_def]; have := Nat.div_add_mod' (r : ℕ) n₁; dsimp [Fin.divNat, Fin.modNat]; omega
  have hc : (c : ℕ) + 1 = linIndex n₂ c.modNat c.divNat := by
    rw [linIndex_def]; have := Nat.div_add_mod' (c : ℕ) n₂; dsimp [Fin.divNat, Fin.modNat]; omega
  rw [vanLoanRearrange_apply, hr, hc, mem_splitPairSet_pair_iff, BoolSemifield.ne_zero_iff_eq_one]

/-- Over any multiplicative type `α`, `A` factors as `A₁ ⊗ A₂` iff `vanLoanRearrange A n₁ n₂ h`
is an outer product `Matrix.vecMulVec u v`. -/
theorem pairFactorization_iff_exists_vecMulVec {n n₁ n₂ : ℕ} {α : Type*} [Mul α]
    (A : Matrix (Fin n) (Fin n) α) (h : n₁ * n₂ = n) :
    (∃ (A₁ : Matrix (Fin n₁) (Fin n₁) α) (A₂ : Matrix (Fin n₂) (Fin n₂) α),
        A = Matrix.reindex (finCongr h) (finCongr h) (kroneckerReindex A₁ A₂)) ↔
      ∃ (u : Fin (n₁ * n₁) → α) (v : Fin (n₂ * n₂) → α),
        vanLoanRearrange A n₁ n₂ h = Matrix.vecMulVec u v := by
  constructor
  · rintro ⟨A₁, A₂, rfl⟩
    refine ⟨fun r ↦ A₁ r.modNat r.divNat, fun c ↦ A₂ c.modNat c.divNat, Matrix.ext fun r c ↦ ?_⟩
    rw [vanLoanRearrange_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, kroneckerReindex_apply_finProdFinEquiv,
      Matrix.vecMulVec_apply]
  · rintro ⟨u, v, huv⟩
    refine ⟨Matrix.of fun i₁ j₁ ↦ u (finProdFinEquiv (j₁, i₁)),
      Matrix.of fun i₂ j₂ ↦ v (finProdFinEquiv (j₂, i₂)), Matrix.ext fun i j ↦ ?_⟩
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerReindex_apply]
    let i' := (finCongr h).symm i; let j' := (finCongr h).symm j
    have hpt := congrArg (fun M : Matrix (Fin (n₁ * n₁)) (Fin (n₂ * n₂)) α ↦
      M (finProdFinEquiv (j'.divNat, i'.divNat)) (finProdFinEquiv (j'.modNat, i'.modNat))) huv
    rw [vanLoanRearrange_apply, Matrix.vecMulVec_apply, divNat_finProdFinEquiv,
      modNat_finProdFinEquiv, divNat_finProdFinEquiv, modNat_finProdFinEquiv,
      finCongr_div_mod h i, finCongr_div_mod h j] at hpt
    simpa only [Matrix.of_apply] using hpt

/-- Van Loan outer-product characterization of `HasPairFactorization` (`Article.tex:502-504`). -/
theorem hasPairFactorization_iff_vanLoan_vecMulVec {n n₁ n₂ : ℕ}
    (A : Matrix (Fin n) (Fin n) BoolSemifield) (h : n₁ * n₂ = n) :
    HasPairFactorization A n₁ n₂ ↔
      ∃ (u : Fin (n₁ * n₁) → BoolSemifield) (v : Fin (n₂ * n₂) → BoolSemifield),
        vanLoanRearrange A n₁ n₂ h = Matrix.vecMulVec u v := by
  rw [hasPairFactorization_def, ← pairFactorization_iff_exists_vecMulVec A h]
  exact ⟨fun ⟨_, A₁, A₂, hA⟩ ↦ ⟨A₁, A₂, hA⟩, fun ⟨A₁, A₂, hA⟩ ↦ ⟨h, A₁, A₂, hA⟩⟩

/-- Over any field `𝕜`, `X` admits a Kronecker factorization of sizes `(n₁, n₂)` iff its Van Loan
rearrangement `\mathcal{R}(X)` has rank at most `1` (`Article.tex:502-504`). -/
theorem pairFactorization_field_iff_vanLoan_rank_le_one {𝕜 : Type*} [Field 𝕜]
    {n n₁ n₂ : ℕ} (X : Matrix (Fin n) (Fin n) 𝕜) (h : n₁ * n₂ = n) :
    (∃ (X₁ : Matrix (Fin n₁) (Fin n₁) 𝕜) (X₂ : Matrix (Fin n₂) (Fin n₂) 𝕜),
        X = Matrix.reindex (finCongr h) (finCongr h) (kroneckerReindex X₁ X₂)) ↔
      (vanLoanRearrange X n₁ n₂ h).rank ≤ 1 := by
  rw [pairFactorization_iff_exists_vecMulVec, Matrix.rank_le_one_iff_exists_vecMulVec]

/-- Worked `4 × 4` non-factorizable example `diag(1, 1, 1, 0)` (`Article.tex:448-472`). -/
def exMatrixDiag3 : Matrix (Fin 4) (Fin 4) BoolSemifield :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0]]

theorem exMatrixDiag3_splitPairSet :
    splitPairSet exMatrixDiag3 2 2 (by decide : 2 * 2 = 4) = {(1, 1), (1, 4), (4, 1)} := by
  ext ⟨a, b⟩; rw [mem_splitPairSet_iff]; refine ⟨fun ⟨i, j, _, _⟩ ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [exMatrixDiag3, linIndex], fun hm ↦ ?_⟩
  rcases by simpa using hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨0, 0, by decide, by decide⟩, ⟨1, 1, by decide, by decide⟩,
    ⟨2, 2, by decide, by decide⟩]

theorem exMatrixDiag3_not_cartesian : ¬ ∃ S₁ S₂ : Finset ℕ,
    splitPairSet exMatrixDiag3 2 2 (by decide : 2 * 2 = 4) = S₁ ×ˢ S₂ := by
  rintro ⟨S₁, S₂, hS⟩; rw [exMatrixDiag3_splitPairSet] at hS
  have h44 : (4, 4) ∈ S₁ ×ˢ S₂ := Finset.mem_product.mpr
    ⟨(Finset.mem_product.mp (hS ▸ by simp : (4, 1) ∈ S₁ ×ˢ S₂)).1,
     (Finset.mem_product.mp (hS ▸ by simp : (1, 4) ∈ S₁ ×ˢ S₂)).2⟩
  simp [← hS] at h44

theorem exMatrixDiag3_not_hasPairFactorization : ¬ HasPairFactorization exMatrixDiag3 2 2 :=
  fun hf ↦ exMatrixDiag3_not_cartesian
    ((equivalency_cartesian exMatrixDiag3 (by decide) (by decide) (by decide)).mp hf)

theorem exMatrixDiag3_isPrime : IsPrimeMatrix exMatrixDiag3 := by
  rw [isPrimeMatrix_def, isDecomposable_iff_exists_pair]
  have hcp : compatiblePairs 4 = {(2, 2)} := by rw [compatiblePairs_def]; decide
  simpa [hcp] using exMatrixDiag3_not_hasPairFactorization

/-- Worked `4 × 4` factorizable example `[[1,0,0,0],[1,1,0,0],[0,0,0,0],[0,0,0,0]]`
(`Article.tex:473-498`). -/
def exMatrixBlockL : Matrix (Fin 4) (Fin 4) BoolSemifield :=
  Matrix.of ![![1, 0, 0, 0], ![1, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]

theorem exMatrixBlockL_splitPairSet : splitPairSet exMatrixBlockL 2 2 (by decide : 2 * 2 = 4) =
    ({1} : Finset ℕ) ×ˢ ({1, 2, 4} : Finset ℕ) := by
  ext ⟨a, b⟩; rw [mem_splitPairSet_iff, Finset.mem_product]; refine ⟨fun ⟨i, j, _, _⟩ ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [exMatrixBlockL, linIndex], fun ⟨ha, hb⟩ ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb; subst ha
  rcases hb with rfl | rfl | rfl
  exacts [⟨0, 0, by decide, by decide⟩, ⟨1, 0, by decide, by decide⟩,
    ⟨1, 1, by decide, by decide⟩]

theorem exMatrixBlockL_factorization :
    let A₁ : Matrix (Fin 2) (Fin 2) BoolSemifield := basisMatrix 0 0
    let A₂ : Matrix (Fin 2) (Fin 2) BoolSemifield := Matrix.of ![![1, 0], ![1, 1]]
    HasPairFactorization exMatrixBlockL 2 2 ∧
      exMatrixBlockL = Matrix.reindex (finCongr (by decide : 2 * 2 = 4))
        (finCongr (by decide : 2 * 2 = 4)) (kroneckerReindex A₁ A₂) ∧
      sparsityPattern A₁ = {(0, 0)} ∧ sparsityPattern A₂ = {(0, 0), (1, 0), (1, 1)} := by
  intro A₁ A₂
  have heq : exMatrixBlockL = Matrix.reindex (finCongr (by decide : 2 * 2 = 4))
      (finCongr (by decide : 2 * 2 = 4)) (kroneckerReindex A₁ A₂) := by
    ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerReindex_apply,
      A₁, basisMatrix_apply, exMatrixBlockL, A₂, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨(hasPairFactorization_def _ _ _).mpr ⟨by decide, A₁, A₂, heq⟩, heq, ?_, ?_⟩ <;>
    [ext ⟨i, j⟩; ext ⟨i, j⟩] <;> fin_cases i <;> fin_cases j <;>
      simp [A₁, A₂, basisMatrix_apply, mem_sparsityPattern_iff]

end LinearIndexAndVanLoan

section CombiningFactorizations

private theorem reindex_kroneckerReindex_right' {α : Type*} [Mul α] {m k₁ k₂ n : ℕ}
    (hk : k₁ = k₂) (hm : m * k₁ = n) (hm' : m * k₂ = n)
    (B : Matrix (Fin m) (Fin m) α) (R : Matrix (Fin k₁) (Fin k₁) α) :
    Matrix.reindex (finCongr hm) (finCongr hm) (kroneckerReindex B R) =
      Matrix.reindex (finCongr hm') (finCongr hm')
        (kroneckerReindex B (Matrix.reindex (finCongr hk) (finCongr hk) R)) := by
  subst hk; rw [reindex_finCongr_rfl]

private theorem reindex_kroneckerReindex_left' {α : Type*} [Mul α] {m₁ m₂ k n : ℕ}
    (hm : m₁ = m₂) (hk : m₁ * k = n) (hk' : m₂ * k = n)
    (B : Matrix (Fin m₁) (Fin m₁) α) (R : Matrix (Fin k) (Fin k) α) :
    Matrix.reindex (finCongr hk) (finCongr hk) (kroneckerReindex B R) =
      Matrix.reindex (finCongr hk') (finCongr hk')
        (kroneckerReindex (Matrix.reindex (finCongr hm) (finCongr hm) B) R) := by
  subst hm; rw [reindex_finCongr_rfl]

private theorem reindex_kroneckerReindex_assoc_right {α : Type*} [Semigroup α] {m n p k : ℕ}
    (hk₁ : m * (n * p) = k) (hk₂ : (m * n) * p = k) (A : Matrix (Fin m) (Fin m) α)
    (B : Matrix (Fin n) (Fin n) α) (C : Matrix (Fin p) (Fin p) α) :
    Matrix.reindex (finCongr hk₁) (finCongr hk₁) (kroneckerReindex A (kroneckerReindex B C)) =
      Matrix.reindex (finCongr hk₂) (finCongr hk₂)
        (kroneckerReindex (kroneckerReindex A B) C) := by
  subst hk₁; rw [reindex_finCongr_rfl, ← Matrix.kroneckerReindex_assoc A B C]

private theorem isFactorization_append_iff {n : ℕ} {α : Type*} [Semiring α]
    (A : Matrix (Fin n) (Fin n) α) (fs₁ fs₂ : List (Σ m : ℕ, Matrix (Fin m) (Fin m) α)) :
    IsFactorization A (fs₁ ++ fs₂) ↔ ∃ h : kronDim fs₁ * kronDim fs₂ = n,
      A = Matrix.reindex (finCongr h) (finCongr h)
        (kroneckerReindex (kronProd fs₁) (kronProd fs₂)) := by
  rw [isFactorization_def]; refine ⟨fun ⟨hd, hA⟩ ↦ ⟨(kronDim_append fs₁ fs₂).symm.trans hd,
    ?_⟩, fun ⟨hm, hA⟩ ↦ ⟨(kronDim_append fs₁ fs₂).trans hm, ?_⟩⟩ <;>
    rw [hA, ← kronProd_append fs₁ fs₂, reindex_finCongr_trans]

private theorem twoFact_to_threeFact_step {α : Type*} [DivisionSemiring α] {n l p r : ℕ}
    {A : Matrix (Fin n) (Fin n) α} (hA : A ≠ 0) {h₁ : l * (p * r) = n}
    {A₁ : Matrix (Fin l) (Fin l) α} {A₂ : Matrix (Fin (p * r)) (Fin (p * r)) α}
    (hA₁ : A = Matrix.reindex (finCongr h₁) (finCongr h₁) (kroneckerReindex A₁ A₂))
    {h₂ : (p * l) * r = n} {B₁ : Matrix (Fin (p * l)) (Fin (p * l)) α}
    {B₂ : Matrix (Fin r) (Fin r) α}
    (hA₂ : A = Matrix.reindex (finCongr h₂) (finCongr h₂) (kroneckerReindex B₁ B₂)) :
    ∃ P : Matrix (Fin p) (Fin p) α, A₂ = kroneckerReindex P B₂ := by
  obtain ⟨i₁₀, j₁₀, h10⟩ : ∃ i₁₀ j₁₀ : Fin l, A₁ i₁₀ j₁₀ ≠ 0 := by_contra fun h ↦ hA (by
    push Not at h; rw [hA₁, show A₁ = 0 from Matrix.ext h, kroneckerReindex_zero_left]; rfl)
  let k : Fin l × Fin p → Fin (p * l) := fun q ↦ finCongr (Nat.mul_comm l p) (finProdFinEquiv q)
  refine ⟨Matrix.of fun i₂ j₂ ↦ (A₁ i₁₀ j₁₀)⁻¹ * B₁ (k (i₁₀, i₂)) (k (j₁₀, j₂)),
    Matrix.ext fun rc cc ↦ ?_⟩
  rcases finProdFinEquiv.surjective rc with ⟨⟨i₂, i₃⟩, rfl⟩
  rcases finProdFinEquiv.surjective cc with ⟨⟨j₂, j₃⟩, rfl⟩
  have hidx (a : Fin l) (b : Fin p) (c : Fin r) : (finCongr h₂).symm (finCongr h₁
      (finProdFinEquiv (a, finProdFinEquiv (b, c)))) = finProdFinEquiv (k (a, b), c) :=
    Fin.ext (by simp [k, finCongr, finProdFinEquiv]; ring)
  have hpt := congrArg (fun M : Matrix (Fin n) (Fin n) α ↦
    M (finCongr h₁ (finProdFinEquiv (i₁₀, finProdFinEquiv (i₂, i₃))))
      (finCongr h₁ (finProdFinEquiv (j₁₀, finProdFinEquiv (j₂, j₃))))) (hA₁.symm.trans hA₂)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    hidx, kroneckerReindex_apply_finProdFinEquiv] at hpt
  rw [kroneckerReindex_apply_finProdFinEquiv, Matrix.of_apply,
    ← inv_mul_cancel_left₀ h10 (A₂ _ _), hpt, mul_assoc]

private theorem reindex_kronProd_three {α : Type*} [MulZeroOneClass α] {l p r : ℕ}
    (X₁ : Matrix (Fin l) (Fin l) α) (P : Matrix (Fin p) (Fin p) α)
    (X₃ : Matrix (Fin r) (Fin r) α) :
    Matrix.reindex (finCongr (show kronDim [⟨l, X₁⟩, ⟨p, P⟩, ⟨r, X₃⟩] = l * (p * r) by simp))
      (finCongr (show kronDim [⟨l, X₁⟩, ⟨p, P⟩, ⟨r, X₃⟩] = l * (p * r) by simp))
      (kronProd [⟨l, X₁⟩, ⟨p, P⟩, ⟨r, X₃⟩]) = kroneckerReindex X₁ (kroneckerReindex P X₃) := by
  have h2 : p * kronDim [⟨r, X₃⟩] = p * r := congrArg (p * ·) (Nat.mul_one r)
  rw [kronProd_cons, kronProd_cons]
  refine (reindex_kroneckerReindex_right' h2 _ rfl X₁ _).trans ?_
  rw [reindex_finCongr_rfl]; exact congrArg (kroneckerReindex X₁)
    ((reindex_kroneckerReindex_right' (Nat.mul_one r) h2 rfl P _).trans
      (by rw [reindex_finCongr_rfl, kronProd_singleton]))

private theorem twoFact_to_threeFact_divisionSemiring {α : Type*} [DivisionSemiring α]
    {n l p r : ℕ} (A : Matrix (Fin n) (Fin n) α) :
    ((∃ (h₁ : l * (p * r) = n) (A₁ : Matrix (Fin l) (Fin l) α)
        (A₂ : Matrix (Fin (p * r)) (Fin (p * r)) α),
        A = Matrix.reindex (finCongr h₁) (finCongr h₁) (kroneckerReindex A₁ A₂)) ∧
      (∃ (h₂ : (p * l) * r = n) (B₁ : Matrix (Fin (p * l)) (Fin (p * l)) α)
        (B₂ : Matrix (Fin r) (Fin r) α),
        A = Matrix.reindex (finCongr h₂) (finCongr h₂) (kroneckerReindex B₁ B₂))) ↔
      ∃ fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) α),
        fs.map Sigma.fst = [l, p, r] ∧ IsFactorization A fs := by
  constructor
  · rintro ⟨⟨h₁, A₁, A₂, hA₁⟩, ⟨h₂, B₁, B₂, hA₂⟩⟩; by_cases hA : A = 0
    · refine ⟨[⟨l, 0⟩, ⟨p, 0⟩, ⟨r, 0⟩], rfl, (isFactorization_def _ _).mpr ⟨by simpa, ?_⟩⟩
      rw [hA, kronProd_cons, kroneckerReindex_zero_left]; rfl
    · obtain ⟨P, hP⟩ := twoFact_to_threeFact_step hA hA₁ hA₂
      refine ⟨[⟨l, A₁⟩, ⟨p, P⟩, ⟨r, B₂⟩], rfl, (isFactorization_def _ _).mpr ⟨by simpa, ?_⟩⟩
      rw [hA₁, hP, ← reindex_kronProd_three A₁ P B₂, reindex_finCongr_trans]
  · rintro ⟨fs, hmap, hfs⟩
    rcases List.length_eq_three.mp (by simpa using congrArg List.length hmap)
      with ⟨⟨m₁, X₁⟩, ⟨m₂, P⟩, ⟨m₃, X₃⟩, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ : m₁ = l ∧ m₂ = p ∧ m₃ = r := by simpa using hmap
    obtain ⟨hdim, hA⟩ := (isFactorization_def _ _).mp hfs
    have h₁ : m₁ * (m₂ * m₃) = n := by simpa using hdim
    have hA' : A = Matrix.reindex (finCongr h₁) (finCongr h₁)
        (kroneckerReindex X₁ (kroneckerReindex P X₃)) := by
      rw [hA, ← reindex_kronProd_three X₁ P X₃, reindex_finCongr_trans]
    refine ⟨⟨h₁, X₁, kroneckerReindex P X₃, hA'⟩, by rw [← h₁]; ring, Matrix.reindex
      (finCongr (Nat.mul_comm m₁ m₂)) (finCongr (Nat.mul_comm m₁ m₂))
      (kroneckerReindex X₁ P), X₃, ?_⟩
    rw [hA', reindex_kroneckerReindex_assoc_right h₁ (by rw [← h₁]; ring)]
    exact reindex_kroneckerReindex_left' (Nat.mul_comm m₁ m₂) _ _ (kroneckerReindex X₁ P) X₃

/-- Combining two length-2 binary factorizations `(l, p * r)` and `(p * l, r)` into a length-3
factorization `(l, p, r)` (`\label{lem: 2fact_2_to_1fact_3}`, `Article.tex:512-541`). -/
theorem twoFact_to_threeFact {n l p r : ℕ}
    (A : Matrix (Fin n) (Fin n) BoolSemifield) :
    (HasPairFactorization A l (p * r) ∧ HasPairFactorization A (p * l) r) ↔
      HasFactorization A [l, p, r] := by
  rw [hasPairFactorization_def, hasPairFactorization_def, hasFactorization_def]
  exact twoFact_to_threeFact_divisionSemiring A

/-- Field-valued version of `twoFact_to_threeFact` (`Article.tex:543-545`). -/
theorem twoFact_to_threeFact_field {𝕜 : Type*} [Field 𝕜] {n l p r : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    ((∃ (h₁ : l * (p * r) = n) (A₁ : Matrix (Fin l) (Fin l) 𝕜)
        (A₂ : Matrix (Fin (p * r)) (Fin (p * r)) 𝕜),
        A = Matrix.reindex (finCongr h₁) (finCongr h₁) (kroneckerReindex A₁ A₂)) ∧
      (∃ (h₂ : (p * l) * r = n) (B₁ : Matrix (Fin (p * l)) (Fin (p * l)) 𝕜)
        (B₂ : Matrix (Fin r) (Fin r) 𝕜),
        A = Matrix.reindex (finCongr h₂) (finCongr h₂) (kroneckerReindex B₁ B₂))) ↔
      ∃ fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) 𝕜),
        fs.map Sigma.fst = [l, p, r] ∧ IsFactorization A fs :=
  twoFact_to_threeFact_divisionSemiring A

private theorem list_map_fst_take_drop {α : Type*} {β : α → Type*}
    {fs : List (Σ a : α, β a)} {ns₁ ns₂ : List α} (h : fs.map Sigma.fst = ns₁ ++ ns₂) :
    (fs.take ns₁.length).map Sigma.fst = ns₁ ∧ (fs.drop ns₁.length).map Sigma.fst = ns₂ :=
  ⟨by rw [List.map_take, h, List.take_left], by rw [List.map_drop, h, List.drop_left]⟩

private theorem kronProd_eq_zero_of_mem_zero {α : Type*} [Semiring α] :
    ∀ {fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) α)}, (∃ f ∈ fs, f.2 = 0) → kronProd fs = 0
  | [], h => by simp at h
  | _ :: _, ⟨f, hf, hf0⟩ => (List.mem_cons.mp hf).elim
      (fun he ↦ by subst he; rw [kronProd_cons, hf0, kroneckerReindex_zero_left]; rfl)
      (fun hm ↦ by rw [kronProd_cons, kronProd_eq_zero_of_mem_zero ⟨f, hm, hf0⟩,
        kroneckerReindex_zero_right]; rfl)

private theorem reindex_kroneckerReindex_three {α : Type*} [Mul α] {l l' p r r' n : ℕ}
    (hl : l = l') (hr : r = r') (h : l' * (p * r') = n) (h' : l * (p * r) = n)
    (A : Matrix (Fin l) (Fin l) α) (P : Matrix (Fin p) (Fin p) α)
    (B : Matrix (Fin r) (Fin r) α) :
    Matrix.reindex (finCongr h) (finCongr h)
      (kroneckerReindex (Matrix.reindex (finCongr hl) (finCongr hl) A)
        (kroneckerReindex P (Matrix.reindex (finCongr hr) (finCongr hr) B))) =
      Matrix.reindex (finCongr h') (finCongr h') (kroneckerReindex A (kroneckerReindex P B)) := by
  subst hl; subst hr; simp only [reindex_finCongr_rfl]

private theorem isFactorization_snoc_iff {n m : ℕ} {α : Type*} [Semiring α]
    (A : Matrix (Fin n) (Fin n) α) (fs : List (Σ k : ℕ, Matrix (Fin k) (Fin k) α))
    (R : Matrix (Fin m) (Fin m) α) :
    IsFactorization A (fs ++ [⟨m, R⟩]) ↔ ∃ h : kronDim fs * m = n,
      A = Matrix.reindex (finCongr h) (finCongr h) (kroneckerReindex (kronProd fs) R) := by
  rw [isFactorization_append_iff]
  refine ⟨fun ⟨hm, hA⟩ ↦ ⟨by simpa using hm, hA.trans ((reindex_kroneckerReindex_right'
      (Nat.mul_one m) hm (by simpa using hm) _ _).trans (by rw [kronProd_singleton]))⟩,
    fun ⟨hm, hA⟩ ↦ ⟨by simpa using hm, hA.trans ((reindex_kroneckerReindex_right'
      (Nat.mul_one m) (by simpa using hm) hm _ _).trans (by rw [kronProd_singleton])).symm⟩⟩

private theorem isFactorization_cons_iff {n m : ℕ} {α : Type*} [Semiring α]
    (A : Matrix (Fin n) (Fin n) α) (L : Matrix (Fin m) (Fin m) α)
    (fs : List (Σ k : ℕ, Matrix (Fin k) (Fin k) α)) :
    IsFactorization A (⟨m, L⟩ :: fs) ↔ ∃ h : m * kronDim fs = n,
      A = Matrix.reindex (finCongr h) (finCongr h) (kroneckerReindex L (kronProd fs)) := by
  rw [isFactorization_def, kronProd_cons]; rfl

/-- Combining a `(q + 1)`-factorization `(ls, p * ∏ rs)` and an `(s + 1)`-factorization
`(p * ∏ ls, rs)` into `(ls, p, rs)` (`\label{cor: cor_fact1}`, `Article.tex:549-567`). -/
theorem cor_fact1 {n p : ℕ} {ls rs : List ℕ}
    (A : Matrix (Fin n) (Fin n) BoolSemifield) :
    (HasFactorization A (ls ++ [p * rs.prod]) ∧ HasFactorization A ((p * ls.prod) :: rs)) ↔
      HasFactorization A (ls ++ [p] ++ rs) := by
  rw [hasFactorization_def, hasFactorization_def, hasFactorization_def]; constructor
  · rintro ⟨⟨fs₁, hmap₁, hfs₁⟩, ⟨fs₂, hmap₂, hfs₂⟩⟩
    obtain ⟨hmapL, hmapR⟩ := list_map_fst_take_drop hmap₁; let fsL := fs₁.take ls.length
    obtain ⟨⟨mR, R⟩, htail⟩ := List.length_eq_one_iff.mp
      (show (fs₁.drop ls.length).length = 1 by simpa using congrArg List.length hmapR)
    obtain rfl : mR = p * rs.prod := by simpa [htail] using hmapR
    rcases fs₂ with _ | ⟨⟨mL, L⟩, fsR⟩; · simp at hmap₂
    obtain ⟨rfl, hmapRs⟩ : mL = p * ls.prod ∧ fsR.map Sigma.fst = rs := by simpa using hmap₂
    have hsplit₁ : fsL ++ [⟨p * rs.prod, R⟩] = fs₁ := by
      simpa [fsL, htail] using List.take_append_drop ls.length fs₁
    have hdimL : kronDim fsL = ls.prod := by rw [kronDim_eq_prod, hmapL]
    have hdimR : kronDim fsR = rs.prod := by rw [kronDim_eq_prod, hmapRs]
    have h₁ : ls.prod * (p * rs.prod) = n := by
      rw [← (isFactorization_def _ _).mp hfs₁ |>.1, kronDim_eq_prod, hmap₁]; simp
    by_cases hA : A = 0
    · refine ⟨ls.map (⟨·, 0⟩) ++ (⟨p, 0⟩ :: rs.map (⟨·, 0⟩)), by simp [Function.comp_def],
        (isFactorization_def _ _).mpr ⟨by simpa [kronDim_eq_prod, Function.comp_def] using h₁,
          by rw [hA, kronProd_eq_zero_of_mem_zero ⟨⟨p, 0⟩, by simp, rfl⟩]; rfl⟩⟩
    · obtain ⟨hdim₁, eqA1⟩ := (isFactorization_snoc_iff A fsL R).mp (hsplit₁.symm ▸ hfs₁)
      have eqA1' := eqA1.trans (reindex_kroneckerReindex_left' hdimL hdim₁ h₁ (kronProd fsL) R)
      obtain ⟨hdim₂, eqA2⟩ := (isFactorization_cons_iff A L fsR).mp hfs₂
      obtain ⟨P, hP⟩ := twoFact_to_threeFact_step hA eqA1' (eqA2.trans
        (reindex_kroneckerReindex_right' hdimR hdim₂ (by rw [← h₁]; ring) L (kronProd fsR)))
      refine ⟨fsL ++ (⟨p, P⟩ :: fsR), by simp [fsL, hmapL, hmapRs],
        (isFactorization_append_iff _ _ _).mpr ⟨?_, ?_⟩⟩
      · change kronDim fsL * (p * kronDim fsR) = n; rw [hdimL, hdimR]; exact h₁
      · rw [kronProd_cons, eqA1', hP]
        exact reindex_kroneckerReindex_three hdimL hdimR h₁ _ (kronProd fsL) P (kronProd fsR)
  · rintro ⟨fs, hmap, hfs⟩; rw [List.append_assoc] at hmap
    obtain ⟨hmapL, hmapPR⟩ := list_map_fst_take_drop hmap; let fsL := fs.take ls.length
    rcases htail : fs.drop ls.length with _ | ⟨⟨mP, P⟩, fsR⟩; · simp [htail] at hmapPR
    obtain ⟨rfl, hmapR⟩ : mP = p ∧ fsR.map Sigma.fst = rs := by simpa [htail] using hmapPR
    have hsplit : fsL ++ (⟨mP, P⟩ :: fsR) = fs := by
      simpa [fsL, htail] using List.take_append_drop ls.length fs
    obtain ⟨hdim, eqA⟩ := (isFactorization_append_iff A fsL _).mp (hsplit.symm ▸ hfs)
    have hdimL : kronDim fsL = ls.prod := by rw [kronDim_eq_prod, hmapL]
    have hdimR : kronDim fsR = rs.prod := by rw [kronDim_eq_prod, hmapR]
    have hdimT : kronDim (⟨mP, P⟩ :: fsR) = mP * rs.prod := congrArg (mP * ·) hdimR
    obtain ⟨hdim2', eqA2⟩ := (isFactorization_append_iff A (fsL ++ [⟨mP, P⟩]) fsR).mp
      (by simpa [List.append_assoc] using hsplit.symm ▸ hfs)
    have hdimL' : kronDim (fsL ++ [⟨mP, P⟩]) = mP * ls.prod := by
      rw [kronDim_append, hdimL, kronDim_eq_prod]; simp [Nat.mul_comm]
    exact ⟨⟨fsL ++ [⟨mP * rs.prod, _⟩], by simp [fsL, hmapL], (isFactorization_snoc_iff _ _ _).mpr
      ⟨hdimT ▸ hdim, eqA.trans (reindex_kroneckerReindex_right' hdimT hdim _ _ _)⟩⟩,
      ⟨⟨mP * ls.prod, _⟩ :: fsR, by simp [hmapR], (isFactorization_cons_iff _ _ _).mpr
        ⟨by rw [hdimR, ← hdim, hdimL, hdimT]; ring,
          eqA2.trans (reindex_kroneckerReindex_left' hdimL' hdim2' _ _ _)⟩⟩⟩

private theorem hasPairFactorization_congr {n m₁ m₁' m₂ m₂' : ℕ}
    {A : Matrix (Fin n) (Fin n) BoolSemifield} (h₁ : m₁ = m₁') (h₂ : m₂ = m₂') :
    HasPairFactorization A m₁ m₂ ↔ HasPairFactorization A m₁' m₂' := by subst h₁; subst h₂; rfl

/-- Combining `q + 1` binary factorizations (`\label{cor: cor_fact2}`, `Article.tex:571-603`). -/
theorem cor_fact2 {n l r : ℕ} {ps : List ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield) :
    (∀ k : Fin (ps.length + 1),
        HasPairFactorization A (l * (ps.take k).prod) ((ps.drop k).prod * r)) ↔
      HasFactorization A ([l] ++ ps ++ [r]) := by
  constructor
  · intro hall; induction ps generalizing l with
    | nil => exact (hasFactorization_pair_iff A l r).mpr (by simpa using hall 0)
    | cons p qs ih =>
      have hleft : HasFactorization A ([l] ++ [p * (qs ++ [r]).prod]) := by
        simpa [List.prod_append, mul_assoc] using (hasFactorization_pair_iff A l
          (p * (qs.prod * r))).mpr (by simpa [mul_assoc] using hall 0)
      have hright : HasFactorization A ((p * [l].prod) :: (qs ++ [r])) := by
        rw [show (p * [l].prod) :: (qs ++ [r]) = [l * p] ++ qs ++ [r] by simp [Nat.mul_comm]]
        exact ih fun k ↦ by
          simpa [List.take_succ_cons, List.drop_succ_cons, mul_assoc] using hall k.succ
      simpa [List.append_assoc] using (cor_fact1 A).mp ⟨hleft, hright⟩
  · intro hfac k; rcases (hasFactorization_def _ _).mp hfac with ⟨fs, hmap, hfs⟩
    obtain ⟨hdim, eqA⟩ := (isFactorization_append_iff A (fs.take (k.1 + 1))
      (fs.drop (k.1 + 1))).mp ((List.take_append_drop (k.1 + 1) fs).symm ▸ hfs)
    have hlen : (k : ℕ) ≤ ps.length := Nat.lt_succ_iff.mp k.isLt
    exact (hasPairFactorization_congr
      (by simp [kronDim_eq_prod, hmap, List.take_succ_cons, List.take_append_of_le_length hlen])
      (by simp [kronDim_eq_prod, hmap, List.drop_succ_cons,
        List.drop_append_of_le_length hlen])).mp
      ((hasPairFactorization_def _ _ _).mpr ⟨hdim, kronProd _, kronProd _, eqA⟩)

end CombiningFactorizations

section BranchesAndPrimality

private theorem exists_dvd_mem_minimalByDvd {X : Finset ℕ} {x : ℕ} (hx : x ∈ X) :
    ∃ y ∈ minimalByDvd X, y ∣ x := by
  let S := (X.erase 0).filter (· ∣ x); by_cases hS : S.Nonempty
  · obtain ⟨⟨hm0, hmX⟩, hmx⟩ := by
      simpa only [S, Finset.mem_filter, Finset.mem_erase] using Finset.min'_mem S hS
    refine ⟨S.min' hS, mem_minimalByDvd_iff.mpr ⟨hmX, fun z hz hzm ↦ le_antisymm
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hzm) (Finset.min'_le S z (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨fun h0 ↦ by subst h0; rw [zero_dvd_iff] at hzm; exact hm0 hzm,
          hz⟩, hzm.trans hmx⟩))⟩, hmx⟩
  · have hmem : ∀ {y}, y ≠ 0 → y ∈ X → y ∣ x → False := fun {y} hy0 hyX hyd ↦
      hS ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy0, hyX⟩, hyd⟩⟩
    obtain rfl : x = 0 := by by_contra h0; exact hmem h0 hx dvd_rfl
    exact ⟨0, mem_minimalByDvd_iff.mpr ⟨hx, fun z hz _ ↦ by
      by_contra hz0; exact hmem hz0 hz (dvd_zero z)⟩, dvd_rfl⟩

/-- `minimalByDvd X` is empty iff `X` is empty. -/
theorem minimalByDvd_eq_empty_iff {X : Finset ℕ} : minimalByDvd X = ∅ ↔ X = ∅ := by
  refine ⟨fun h ↦ Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_,
    fun h ↦ by subst h; simp [minimalByDvd_def]⟩
  obtain ⟨y, hy, _⟩ := exists_dvd_mem_minimalByDvd hx; rw [h] at hy; simp at hy

private theorem strictMultiples_card_lt' {L : Finset ℕ} {cur x : ℕ}
    (hx : x ∈ strictMultiples L cur) :
    (strictMultiples L x).card < (strictMultiples L cur).card := by
  rw [mem_strictMultiples_iff] at hx
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun y hy ↦ ?_).mpr
    ⟨x, by simp [hx.1, hx.2.1, hx.2.2], by simp⟩)
  rw [mem_strictMultiples_iff] at hy ⊢; exact ⟨hy.1, hx.2.1.trans hy.2.1, hx.2.2.trans hy.2.2⟩

/-- Correctness of `branchesFrom` against `IsBranchSuffix` (`Article.tex:611-621`). -/
theorem mem_branchesFrom_iff {L : Finset ℕ} {cur : ℕ} (hcur : cur ∈ L) {b : List ℕ} :
    b ∈ branchesFrom L cur ↔ IsBranchSuffix L cur b := by
  induction hk : (strictMultiples L cur).card using Nat.strong_induction_on
      generalizing cur b with
  | _ k ih =>
    rw [branchesFrom_eq]; dsimp only
    by_cases hnext : minimalByDvd (strictMultiples L cur) = ∅
    · simp only [hnext, ↓reduceIte, Finset.mem_singleton]
      exact ⟨(· ▸ IsBranchSuffix.single hcur (minimalByDvd_eq_empty_iff.mp hnext)),
        fun hbs ↦ by cases hbs with | single => rfl | cons _ hx _ => simp [hnext] at hx⟩
    · simp only [hnext, ↓reduceIte, Finset.mem_biUnion, Finset.mem_map]
      refine ⟨fun ⟨x, hx, t, ht, hb⟩ ↦ ?_, fun hbs ↦ ?_⟩
      · subst hb; have hxm := (mem_minimalByDvd_iff.mp hx).1
        exact IsBranchSuffix.cons hcur hx ((ih _ (hk ▸ strictMultiples_card_lt' hxm)
          (mem_strictMultiples_iff.mp hxm).1 rfl).mp ht)
      · cases hbs with
        | single _ he => exact absurd (minimalByDvd_eq_empty_iff.mpr he) hnext
        | @cons _ x bs _ hx hbs' =>
          have hxm := (mem_minimalByDvd_iff.mp hx).1
          exact ⟨x, hx, bs, (ih _ (hk ▸ strictMultiples_card_lt' hxm)
            (mem_strictMultiples_iff.mp hxm).1 rfl).mpr hbs', rfl⟩

/-- Correctness of `branchesOf L` against the inductive branch relation `IsBranch L`. -/
theorem mem_branchesOf_iff {L : Finset ℕ} {b : List ℕ} : b ∈ branchesOf L ↔ IsBranch L b := by
  rw [branchesOf_def, isBranch_def, Finset.mem_biUnion]; exact exists_congr fun _ ↦
    and_congr_right fun hl₀ ↦ mem_branchesFrom_iff (mem_minimalByDvd_iff.mp hl₀).1

private def branchRatios (prev : ℕ) : List ℕ → List ℕ
  | [] => [] | x :: xs => (x / prev) :: branchRatios x xs

private def branchLast (prev : ℕ) : List ℕ → ℕ
  | [] => prev | x :: xs => branchLast x xs

private theorem leftIndices_dvd_and_pair {n x : ℕ}
    {A : Matrix (Fin n) (Fin n) BoolSemifield} (hx : x ∈ leftIndices A) :
    x ∣ n ∧ 1 < x ∧ x < n ∧ HasPairFactorization A x (n / x) := by
  rcases mem_leftIndices_iff.mp hx with ⟨r, hr⟩
  rcases mem_factorPairs_iff.mp hr with ⟨hcp, hfac⟩
  rcases mem_compatiblePairs_iff.mp hcp with ⟨hmul, h1, h2⟩
  exact ⟨⟨r, hmul.symm⟩, h1, hmul ▸ lt_mul_of_one_lt_right (by omega) h2,
    (show n / x = r by rw [← hmul]; exact Nat.mul_div_right r (by omega)) ▸ hfac⟩

private theorem leftIndices_bounds {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield)
    {x : ℕ} (hx : x ∈ leftIndices A) : x ∣ n ∧ 1 < x ∧ x < n :=
  let ⟨a, b, c, _⟩ := leftIndices_dvd_and_pair hx; ⟨a, b, c⟩

private theorem one_lt_div_of_dvd_lt {a b : ℕ} (hd : a ∣ b) (hlt : a < b) : 1 < b / a := by
  by_contra hle; push Not at hle; have := Nat.mul_le_mul_left a hle
  rw [Nat.mul_div_cancel' hd] at this; omega

private theorem isBranchSuffix_eq_cons_tail {L : Finset ℕ} {x : ℕ} {bs : List ℕ}
    (hbs : IsBranchSuffix L x bs) : bs = x :: bs.tail := by cases hbs <;> rfl

private theorem branch_chain_props {n : ℕ} {L : Finset ℕ}
    (hL : ∀ x ∈ L, x ∣ n ∧ 1 < x ∧ x < n) {cur : ℕ} {b : List ℕ}
    (hb : IsBranchSuffix L cur b) :
    (b = cur :: b.tail) ∧
    (sizesStep n cur b.tail = branchRatios cur b.tail ++ [n / branchLast cur b.tail]) ∧
    (∀ m ∈ sizesStep n cur b.tail, 1 < m) ∧
    (branchLast cur b.tail ∈ L ∧ strictMultiples L (branchLast cur b.tail) = ∅) ∧
    (∀ k ≤ (branchRatios cur b.tail).length, ∃ d ∈ L,
      cur * ((branchRatios cur b.tail).take k).prod = d ∧
      ((branchRatios cur b.tail).drop k).prod * (n / branchLast cur b.tail) = n / d) := by
  induction hb with
  | @single cur hcur hempty =>
    obtain ⟨hdvd, _, hlt⟩ := hL cur hcur
    exact ⟨rfl, by simp [sizesStep_nil, branchRatios, branchLast], fun m hm ↦
      (by simpa [sizesStep_nil] using hm : m = n / cur) ▸ one_lt_div_of_dvd_lt hdvd hlt,
      ⟨hcur, hempty⟩,
      fun _ _ ↦ ⟨cur, hcur, by simp [branchRatios], by simp [branchRatios, branchLast]⟩⟩
  | @cons cur x bs hcur hx hbs ih =>
    obtain ⟨hbs_eq, hstep, hgt, hlast, hks⟩ := ih; obtain ⟨hdvd, _, _⟩ := hL cur hcur
    obtain ⟨hx_mem, hcx_dvd, hcx_lt⟩ := mem_strictMultiples_iff.mp (mem_minimalByDvd_iff.mp hx).1
    refine ⟨rfl, by rw [List.tail_cons, hbs_eq, sizesStep_cons, branchRatios, branchLast,
        List.cons_append, hstep], fun m hm ↦ ?_,
      by rw [List.tail_cons, hbs_eq, branchLast]; exact hlast, fun k hk ↦ ?_⟩
    · rw [List.tail_cons, hbs_eq, sizesStep_cons, List.mem_cons] at hm
      exact hm.elim (· ▸ one_lt_div_of_dvd_lt hcx_dvd hcx_lt) (hgt m)
    · rw [List.tail_cons, hbs_eq] at hk ⊢; cases k with
      | zero =>
        obtain ⟨d₀, _, hd0, hdrop0⟩ := hks 0 (Nat.zero_le _)
        simp only [List.take_zero, List.prod_nil, mul_one, List.drop_zero] at hd0 hdrop0
        rw [← hd0] at hdrop0
        refine ⟨cur, hcur, by simp, Nat.mul_left_cancel (by omega : 0 < cur) ?_⟩
        rw [branchRatios, branchLast, List.drop_zero, List.prod_cons, mul_assoc, hdrop0,
          ← mul_assoc, Nat.mul_div_cancel' hcx_dvd, Nat.mul_div_cancel' (hL x hx_mem).1,
          Nat.mul_div_cancel' hdvd]
      | succ k' =>
        obtain ⟨d, hdL, htake, hdrop⟩ := hks k' (by simpa [branchRatios] using hk)
        exact ⟨d, hdL, by rw [branchRatios, List.take_succ_cons, List.prod_cons, ← mul_assoc,
          Nat.mul_div_cancel' hcx_dvd, htake],
          by rwa [branchRatios, branchLast, List.drop_succ_cons]⟩

/-- Every branch `b ∈ branchesOf (leftIndices A)` yields a factorization `sizesOfBranch n b` of
length `> 1` with factor sizes `> 1` (`Article.tex:611-621`). -/
theorem hasFactorization_sizesOfBranch {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield)
    {b : List ℕ} (hb : b ∈ branchesOf (leftIndices A)) :
    HasFactorization A (sizesOfBranch n b) ∧
      1 < (sizesOfBranch n b).length ∧ ∀ m ∈ sizesOfBranch n b, 1 < m := by
  obtain ⟨l₀, hl₀, hbs⟩ := (isBranch_def _ _).mp (mem_branchesOf_iff.mp hb)
  obtain ⟨hb_eq, hstep, hgt, _, hks⟩ := branch_chain_props (fun _ ↦ leftIndices_bounds A) hbs
  have hl₀_gt := (leftIndices_bounds A (mem_minimalByDvd_iff.mp hl₀).1).2.1
  have hcomb := (cor_fact2 (l := l₀) (r := n / branchLast l₀ b.tail)
    (ps := branchRatios l₀ b.tail) A).mp fun k ↦ by
      obtain ⟨d, hdL, htake, hdrop⟩ := hks k.1 (Nat.lt_succ_iff.mp k.isLt)
      rw [htake, hdrop]; exact (leftIndices_dvd_and_pair hdL).2.2.2
  have hsizes : sizesOfBranch n b =
      [l₀] ++ branchRatios l₀ b.tail ++ [n / branchLast l₀ b.tail] := by
    conv_lhs =>
      rw [hb_eq, sizesOfBranch_cons, hstep, ← List.singleton_append, ← List.append_assoc]
  refine ⟨hsizes ▸ hcomb, by rw [hsizes]; simp, fun m hm ↦ ?_⟩
  rw [hb_eq, sizesOfBranch_cons, List.mem_cons] at hm; exact hm.elim (· ▸ hl₀_gt) (hgt m)

private theorem kroneckerReindex_split_left {n l p r : ℕ}
    {A : Matrix (Fin n) (Fin n) BoolSemifield} (hA : A ≠ 0)
    {h₁ : l * (p * r) = n} {B₁ : Matrix (Fin l) (Fin l) BoolSemifield}
    {B₂ : Matrix (Fin (p * r)) (Fin (p * r)) BoolSemifield}
    (eqB : A = Matrix.reindex (finCongr h₁) (finCongr h₁) (kroneckerReindex B₁ B₂))
    {h₂ : (l * p) * r = n} {A₁ : Matrix (Fin (l * p)) (Fin (l * p)) BoolSemifield}
    {A₂ : Matrix (Fin r) (Fin r) BoolSemifield}
    (eqA : A = Matrix.reindex (finCongr h₂) (finCongr h₂) (kroneckerReindex A₁ A₂)) :
    ∃ P : Matrix (Fin p) (Fin p) BoolSemifield, A₁ = kroneckerReindex B₁ P := by
  obtain ⟨i₃₀, j₃₀, h30⟩ : ∃ i₃₀ j₃₀ : Fin r, A₂ i₃₀ j₃₀ = 1 := by_contra fun h ↦ by
    push Not at h; exact hA (by rw [eqA, show A₂ = 0 from Matrix.ext fun i j ↦
      BoolSemifield.ne_one_iff_eq_zero.mp (h i j), kroneckerReindex_zero_right]; rfl)
  refine ⟨Matrix.of fun i₂ j₂ ↦ B₂ (finProdFinEquiv (i₂, i₃₀)) (finProdFinEquiv (j₂, j₃₀)),
    Matrix.ext fun rc cc ↦ ?_⟩
  rcases finProdFinEquiv.surjective rc with ⟨⟨i₁, i₂⟩, rfl⟩
  rcases finProdFinEquiv.surjective cc with ⟨⟨j₁, j₂⟩, rfl⟩
  have hidx (a : Fin l) (b : Fin p) (c : Fin r) :
      (finCongr h₁).symm (finCongr h₂ (finProdFinEquiv (finProdFinEquiv (a, b), c))) =
        finProdFinEquiv (a, finProdFinEquiv (b, c)) :=
    Fin.ext (by simp [finCongr, finProdFinEquiv]; ring)
  have hpt := congrArg (fun M : Matrix (Fin n) (Fin n) BoolSemifield ↦
    M (finCongr h₂ (finProdFinEquiv (finProdFinEquiv (i₁, i₂), i₃₀)))
      (finCongr h₂ (finProdFinEquiv (finProdFinEquiv (j₁, j₂), j₃₀)))) (eqA.symm.trans eqB)
  simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, hidx,
    kroneckerReindex_apply_finProdFinEquiv, h30, mul_one, Matrix.of_apply] using hpt

/-- Repaired right-factor primality (`\label{lem: primality_1}`, `Article.tex:650-670`). -/
theorem primality_1_right {n n₁ n₂ : ℕ} {A : Matrix (Fin n) (Fin n) BoolSemifield}
    (hA : A ≠ 0) (hp : (n₁, n₂) ∈ compatiblePairs n) (h : n₁ * n₂ = n)
    {A₁ : Matrix (Fin n₁) (Fin n₁) BoolSemifield}
    {A₂ : Matrix (Fin n₂) (Fin n₂) BoolSemifield}
    (eqA : A = Matrix.reindex (finCongr h) (finCongr h) (kroneckerReindex A₁ A₂)) :
    IsDecomposable A₂ ↔
      ∃ n₁' n₂', (n₁', n₂') ∈ compatiblePairs n ∧ HasPairFactorization A n₁' n₂' ∧
        n₂' ∣ n₂ ∧ n₂' < n₂ := by
  obtain ⟨_, hn₁, _⟩ := mem_compatiblePairs_iff.mp hp; constructor
  · rintro hdec; rcases (isDecomposable_iff_exists_pair A₂).mp hdec with ⟨⟨p, n₂'⟩, hpn₂, hpair⟩
    obtain ⟨hp_mul, hp1, hn2'1⟩ := mem_compatiblePairs_iff.mp hpn₂
    rcases (hasPairFactorization_def A₂ p n₂').mp hpair with ⟨hp_mul', P, B₂, eqA₂⟩
    have hmul' : (n₁ * p) * n₂' = n := by rw [mul_assoc, hp_mul, h]
    refine ⟨n₁ * p, n₂', mem_compatiblePairs_iff.mpr ⟨hmul', by nlinarith, hn2'1⟩,
      (hasPairFactorization_def _ _ _).mpr ⟨hmul', kroneckerReindex A₁ P, B₂, ?_⟩,
      ⟨p, by rw [← hp_mul, Nat.mul_comm]⟩, hp_mul ▸ lt_mul_of_one_lt_left (by omega) hp1⟩
    rw [eqA, eqA₂, ← reindex_kroneckerReindex_right' hp_mul' (by rw [hp_mul', h]) h A₁ _]
    exact reindex_kroneckerReindex_assoc_right _ hmul' A₁ P B₂
  · rintro ⟨n₁', n₂', hp', hpair, hdvd, hlt⟩
    obtain ⟨hmul', _, hn2'⟩ := mem_compatiblePairs_iff.mp hp'
    let p := n₂ / n₂'
    have hp_mul : p * n₂' = n₂ := Nat.div_mul_cancel hdvd
    have hn1'_eq : n₁' = p * n₁ :=
      Nat.mul_right_cancel (by omega : 0 < n₂') (by rw [hmul', ← h, ← hp_mul]; ring)
    subst hn1'_eq
    rcases (hasPairFactorization_def A (p * n₁) n₂').mp hpair with ⟨_, _, B₂, eqB⟩
    obtain ⟨P, hP⟩ := twoFact_to_threeFact_step hA
      (eqA.trans (reindex_kroneckerReindex_right' hp_mul.symm h (by rw [hp_mul, h]) A₁ A₂)) eqB
    exact (isDecomposable_iff_exists_pair A₂).mpr ⟨(p, n₂'), mem_compatiblePairs_iff.mpr
      ⟨hp_mul, one_lt_div_of_dvd_lt hdvd hlt, hn2'⟩, (hasPairFactorization_def _ _ _).mpr
      ⟨hp_mul, P, B₂, by rw [← hP, reindex_finCongr_trans, reindex_finCongr_rfl]⟩⟩

/-- Repaired left-factor primality (`\label{lem: primality_1}`, `Article.tex:650-670`). -/
theorem primality_1_left {n n₁ n₂ : ℕ} {A : Matrix (Fin n) (Fin n) BoolSemifield}
    (hA : A ≠ 0) (hp : (n₁, n₂) ∈ compatiblePairs n) (h : n₁ * n₂ = n)
    {A₁ : Matrix (Fin n₁) (Fin n₁) BoolSemifield}
    {A₂ : Matrix (Fin n₂) (Fin n₂) BoolSemifield}
    (eqA : A = Matrix.reindex (finCongr h) (finCongr h) (kroneckerReindex A₁ A₂)) :
    IsDecomposable A₁ ↔
      ∃ n₁' n₂', (n₁', n₂') ∈ compatiblePairs n ∧ HasPairFactorization A n₁' n₂' ∧
        n₁' ∣ n₁ ∧ n₁' < n₁ := by
  obtain ⟨_, _, hn₂⟩ := mem_compatiblePairs_iff.mp hp; constructor
  · rintro hdec; rcases (isDecomposable_iff_exists_pair A₁).mp hdec with ⟨⟨n₁', p⟩, hpn₁, hpair⟩
    obtain ⟨hp_mul, hn1'1, hp1⟩ := mem_compatiblePairs_iff.mp hpn₁
    rcases (hasPairFactorization_def A₁ n₁' p).mp hpair with ⟨hp_mul', B₁, P, eqA₁⟩
    have hmul' : n₁' * (p * n₂) = n := by rw [← mul_assoc, hp_mul, h]
    refine ⟨n₁', p * n₂, mem_compatiblePairs_iff.mpr ⟨hmul', hn1'1, by nlinarith⟩,
      (hasPairFactorization_def _ _ _).mpr ⟨hmul', B₁, kroneckerReindex P A₂, ?_⟩,
      ⟨p, hp_mul.symm⟩, hp_mul ▸ lt_mul_of_one_lt_right (by omega) hp1⟩
    rw [eqA, eqA₁, ← reindex_kroneckerReindex_left' hp_mul' (by rw [hp_mul', h]) h _ A₂]
    exact (reindex_kroneckerReindex_assoc_right hmul' _ B₁ P A₂).symm
  · rintro ⟨n₁', n₂', hp', hpair, hdvd, hlt⟩
    obtain ⟨hmul', hn1', _⟩ := mem_compatiblePairs_iff.mp hp'
    let p := n₁ / n₁'
    have hp_mul : n₁' * p = n₁ := Nat.mul_div_cancel' hdvd
    have hn2'_eq : n₂' = p * n₂ :=
      Nat.mul_left_cancel (by omega : 0 < n₁') (by rw [hmul', ← h, ← hp_mul]; ring)
    subst hn2'_eq
    rcases (hasPairFactorization_def A n₁' (p * n₂)).mp hpair with ⟨_, B₁, _, eqB⟩
    obtain ⟨P, hP⟩ := kroneckerReindex_split_left hA eqB
      (eqA.trans (reindex_kroneckerReindex_left' hp_mul.symm h (by rw [hp_mul, h]) A₁ A₂))
    exact (isDecomposable_iff_exists_pair A₁).mpr ⟨(n₁', p), mem_compatiblePairs_iff.mpr
      ⟨hp_mul, hn1', one_lt_div_of_dvd_lt hdvd hlt⟩, (hasPairFactorization_def _ _ _).mpr
      ⟨hp_mul, B₁, P, by rw [← hP, reindex_finCongr_trans, reindex_finCongr_rfl]⟩⟩

/-- Erratum witness 1 for `Article.tex:650-653`: `I₆ = I₂ ⊗ I₃` has prime right factor `I₃`
(`3.Prime`), yet `(2, 3) ∈ factorPairs I₆` satisfies `3 ∣ 3`, refuting the unguarded lemma. -/
theorem erratum_primality1_proper_divisor :
    let A : Matrix (Fin 6) (Fin 6) BoolSemifield := 1
    let A₁ : Matrix (Fin 2) (Fin 2) BoolSemifield := 1
    let A₂ : Matrix (Fin 3) (Fin 3) BoolSemifield := 1
    A ≠ 0 ∧ (2, 3) ∈ compatiblePairs 6 ∧
      A = Matrix.reindex (finCongr (by decide : 2 * 3 = 6))
        (finCongr (by decide : 2 * 3 = 6)) (kroneckerReindex A₁ A₂) ∧
      IsPrimeMatrix A₂ ∧ ∃ n₁' n₂', (n₁', n₂') ∈ factorPairs A ∧ n₂' ∣ 3 := by
  have eqA : (1 : Matrix (Fin 6) (Fin 6) BoolSemifield) = Matrix.reindex
      (finCongr (by decide : 2 * 3 = 6)) (finCongr (by decide : 2 * 3 = 6))
      (kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) BoolSemifield) 1) := by
    rw [kroneckerReindex_one_one]; ext i j; simp [Matrix.one_apply]
  exact ⟨one_ne_zero, by rw [mem_compatiblePairs_iff]; decide, eqA,
    isPrimeMatrix_of_prime (by decide : Nat.Prime 3) 1, 2, 3, mem_factorPairs_iff.mpr
      ⟨by rw [mem_compatiblePairs_iff]; decide,
        (hasPairFactorization_def _ _ _).mpr ⟨by decide, 1, 1, eqA⟩⟩, dvd_refl 3⟩

/-- Erratum witness 2 for `Article.tex:650-653`: `0₁₂ = 0₃ ⊗ diag(1, 1, 1, 0)₄` has prime
right factor `exMatrixDiag3`, yet `(6, 2) ∈ factorPairs 0₁₂` has `2 ∣ 4`, `2 < 4`. -/
theorem erratum_primality1_zero_matrix :
    let A : Matrix (Fin 12) (Fin 12) BoolSemifield := 0
    let A₁ : Matrix (Fin 3) (Fin 3) BoolSemifield := 0
    (3, 4) ∈ compatiblePairs 12 ∧
      A = Matrix.reindex (finCongr (by decide : 3 * 4 = 12))
        (finCongr (by decide : 3 * 4 = 12)) (kroneckerReindex A₁ exMatrixDiag3) ∧
      IsPrimeMatrix exMatrixDiag3 ∧
      ∃ n₁' n₂', (n₁', n₂') ∈ factorPairs A ∧ n₂' ∣ 4 ∧ n₂' < 4 :=
  ⟨by rw [mem_compatiblePairs_iff]; decide, by rw [kroneckerReindex_zero_left]; rfl,
    exMatrixDiag3_isPrime, 6, 2, mem_factorPairs_iff.mpr ⟨by rw [mem_compatiblePairs_iff]; decide,
      (hasPairFactorization_def _ _ _).mpr ⟨by decide, 0, 0,
        by rw [kroneckerReindex_zero_left]; rfl⟩⟩, by decide, by decide⟩

private theorem one_lt_list_prod {l : List ℕ} (hne : l ≠ []) (hgt : ∀ x ∈ l, 1 < x) :
    1 < l.prod := by
  rcases l with _ | ⟨x, xs⟩; · exact absurd rfl hne
  rw [List.prod_cons]; exact lt_of_lt_of_le (hgt x (by simp)) (Nat.le_mul_of_pos_right _
    (List.prod_pos fun y hy ↦ Nat.zero_lt_one.trans (hgt y (by simp [hy]))))

private theorem one_lt_kronDim_of_ne_nil {α : Type*}
    {fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) α)} (hne : fs ≠ []) (hgt : ∀ f ∈ fs, 1 < f.1) :
    1 < kronDim fs :=
  kronDim_eq_prod fs ▸ one_lt_list_prod (by simp [hne]) fun m hm ↦
    let ⟨f, hf, he⟩ := List.mem_map.mp hm; he ▸ hgt f hf

private theorem list_snoc_inj {α : Type*} {u₁ u₂ : List α} {a₁ a₂ : α}
    (h : u₁ ++ [a₁] = u₂ ++ [a₂]) : u₁ = u₂ ∧ a₁ = a₂ := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons.injEq] at hr; exact ⟨List.reverse_inj.mp hr.2, hr.1⟩

private theorem mul_prod_sizesStep {n : ℕ} {L : Finset ℕ} (hL : ∀ x ∈ L, x ∣ n)
    {cur : ℕ} {b : List ℕ} (hbs : IsBranchSuffix L cur b) :
    cur * (sizesStep n cur b.tail).prod = n := by
  induction hbs with
  | @single cur hcur _ => simpa [sizesStep_nil] using Nat.mul_div_cancel' (hL cur hcur)
  | @cons cur x bs _ hx hbs' _ =>
    have hcx := (mem_strictMultiples_iff.mp (mem_minimalByDvd_iff.mp hx).1).2.1
    rwa [List.tail_cons, isBranchSuffix_eq_cons_tail hbs', sizesStep_cons, List.prod_cons,
      ← mul_assoc, Nat.mul_div_cancel' hcx]

private theorem branchLast_eq_mul_prod {L : Finset ℕ} {cur : ℕ} {b : List ℕ}
    (hbs : IsBranchSuffix L cur b) :
    cur * (branchRatios cur b.tail).prod = branchLast cur b.tail := by
  induction hbs with
  | single => simp [branchRatios, branchLast]
  | @cons cur x bs _ hx hbs' _ =>
    have hcx := (mem_strictMultiples_iff.mp (mem_minimalByDvd_iff.mp hx).1).2.1
    rwa [List.tail_cons, isBranchSuffix_eq_cons_tail hbs', branchRatios, List.prod_cons,
      ← mul_assoc, Nat.mul_div_cancel' hcx]

private theorem branch_mid_split {n : ℕ} {L : Finset ℕ} (hL : ∀ x ∈ L, x ∣ n)
    {cur : ℕ} {b : List ℕ} (hbs : IsBranchSuffix L cur b)
    {u v : List ℕ} {m : ℕ} (hv : v ≠ []) (hsp : sizesStep n cur b.tail = u ++ m :: v) :
    ∃ c y, c ∈ L ∧ y ∈ minimalByDvd (strictMultiples L c) ∧
      cur * u.prod = c ∧ c * m = y ∧ y * v.prod = n := by
  induction hbs generalizing u with
  | single =>
    simp only [List.tail_cons, sizesStep_nil] at hsp
    rcases v with _ | ⟨_, _⟩
    · exact absurd rfl hv
    · cases u <;> simp at hsp
  | @cons cur x bs hcur hx hbs' ih =>
    have hbe := isBranchSuffix_eq_cons_tail hbs'
    have hcx := (mem_strictMultiples_iff.mp (mem_minimalByDvd_iff.mp hx).1).2.1
    rw [List.tail_cons, hbe, sizesStep_cons] at hsp; cases u with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hsp; obtain ⟨rfl, rfl⟩ := hsp
      exact ⟨cur, x, hcur, hx, by simp, Nat.mul_div_cancel' hcx, mul_prod_sizesStep hL hbs'⟩
    | cons w u' =>
      simp only [List.cons_append, List.cons.injEq] at hsp; obtain ⟨rfl, hsp'⟩ := hsp
      obtain ⟨c, y, hc, hy, hcu, hcm, hyv⟩ := ih (hbe ▸ hsp')
      exact ⟨c, y, hc, hy, by rwa [List.prod_cons, ← mul_assoc, Nat.mul_div_cancel' hcx],
        hcm, hyv⟩

private theorem hasPairFactorization_split_mid {n c mf r a d : ℕ}
    {A : Matrix (Fin n) (Fin n) BoolSemifield}
    {fsL fsR : List (Σ m : ℕ, Matrix (Fin m) (Fin m) BoolSemifield)}
    (hc : kronDim fsL = c) (hr : kronDim fsR = r) (had : a * d = mf)
    (htot : (c * a) * (d * r) = n) {F : Matrix (Fin mf) (Fin mf) BoolSemifield}
    {P₁ : Matrix (Fin a) (Fin a) BoolSemifield} {P₂ : Matrix (Fin d) (Fin d) BoolSemifield}
    (hdim : kronDim fsL * kronDim (⟨mf, F⟩ :: fsR) = n)
    (eqA : A = Matrix.reindex (finCongr hdim) (finCongr hdim)
      (kroneckerReindex (kronProd fsL) (kronProd (⟨mf, F⟩ :: fsR))))
    (eqF : F = Matrix.reindex (finCongr had) (finCongr had) (kroneckerReindex P₁ P₂)) :
    HasPairFactorization A (c * a) (d * r) := by
  subst hc hr had hdim; rw [reindex_finCongr_rfl] at eqA eqF
  refine (hasPairFactorization_def _ _ _).mpr ⟨htot, kroneckerReindex (kronProd fsL) P₁,
    kroneckerReindex P₂ (kronProd fsR), ?_⟩
  have h1 : (a * d) * kronDim fsR = a * (d * kronDim fsR) := mul_assoc _ _ _
  have hmid := (reindex_kroneckerReindex_assoc_right h1.symm rfl P₁ P₂ (kronProd fsR)).symm
  rw [reindex_finCongr_rfl, ← eqF] at hmid
  have hL := (reindex_finCongr_rfl rfl (kroneckerReindex (kronProd fsL) _)).symm.trans
    (reindex_kroneckerReindex_right' h1.symm (congrArg (kronDim fsL * ·) h1.symm) rfl
      (kronProd fsL) (kroneckerReindex P₁ (kroneckerReindex P₂ (kronProd fsR)))).symm
  exact eqA.trans ((congrArg (kroneckerReindex (kronProd fsL))
    ((kronProd_cons F fsR).trans hmid)).trans
    (hL.trans (reindex_kroneckerReindex_assoc_right _ htot (kronProd fsL) P₁ _)))

private theorem compatiblePair_of_dvd {n x : ℕ} (hd : x ∣ n) (h1 : 1 < x) (hlt : x < n) :
    (x, n / x) ∈ compatiblePairs n := mem_compatiblePairs_iff.mpr
  ⟨Nat.mul_div_cancel' hd, h1, by rw [Nat.lt_div_iff_mul_lt' hd, mul_one]; exact hlt⟩

private def branchFromSizes (acc : ℕ) : List ℕ → List ℕ
  | [] | [_] => []
  | x :: y :: zs => (acc * x) :: branchFromSizes (acc * x) (y :: zs)

private theorem sizesStep_branchFromSizes {n : ℕ} :
    ∀ (ns : List ℕ) (acc : ℕ), 0 < acc → (∀ m ∈ ns, 0 < m) → acc * ns.prod = n →
      1 ≤ ns.length → sizesStep n acc (branchFromSizes acc ns) = ns
  | [], _, _, _, _, h => by simp at h
  | [y], acc, ha, _, hm, _ => by
    simp [branchFromSizes, sizesStep_nil, show n / acc = y by rw [← hm]; simp [ha]]
  | x :: y :: zs, acc, ha, hp, hm, _ => by
    simp only [branchFromSizes, sizesStep_cons, Nat.mul_div_cancel_left _ ha,
      sizesStep_branchFromSizes (y :: zs) (acc * x) (Nat.mul_pos ha (hp x (by simp)))
        (fun m hm ↦ hp m (by simp [hm])) (by simpa [List.prod_cons, mul_assoc] using hm)
        (by simp)]

private theorem sizesOfBranch_branchFromSizes {n : ℕ} {ns : List ℕ}
    (hpos : ∀ m ∈ ns, 0 < m) (hmul : ns.prod = n) (hlen : 1 < ns.length) :
    sizesOfBranch n (branchFromSizes 1 ns) = ns := by
  rcases ns with _ | ⟨x, _ | ⟨y, zs⟩⟩ <;> [simp at hlen; simp at hlen;
    simp [branchFromSizes, sizesOfBranch_cons, sizesStep_branchFromSizes (y :: zs) x
      (hpos x (by simp)) (fun m hm ↦ hpos m (by simp [hm])) (by simpa using hmul)]]

private theorem sizesStep_ne_nil (n prev : ℕ) (t : List ℕ) : sizesStep n prev t ≠ [] := by
  cases t <;> simp [sizesStep_nil, sizesStep_cons]

private theorem branchFromSizes_sizesStep {n : ℕ} {L : Finset ℕ} {cur : ℕ} {b : List ℕ}
    (hbs : IsBranchSuffix L cur b) : branchFromSizes cur (sizesStep n cur b.tail) = b.tail := by
  induction hbs with
  | single => simp [sizesStep_nil, branchFromSizes]
  | @cons cur x bs _ hx hbs' ih =>
    have hbe := isBranchSuffix_eq_cons_tail hbs'
    have hcx := (mem_strictMultiples_iff.mp (mem_minimalByDvd_iff.mp hx).1).2.1
    rw [List.tail_cons, hbe, sizesStep_cons]
    rcases hs : sizesStep n x bs.tail with _ | ⟨y, ys⟩ <;>
      [exact absurd hs (sizesStep_ne_nil _ _ _);
       rw [branchFromSizes, Nat.mul_div_cancel' hcx, ← hs, ih, hbe]]

private theorem branchFromSizes_sizesOfBranch {n : ℕ} {L : Finset ℕ} {b : List ℕ}
    (hb : IsBranch L b) : branchFromSizes 1 (sizesOfBranch n b) = b := by
  rcases (isBranch_def _ _).mp hb with ⟨l₀, _, hbs⟩
  have hbe := isBranchSuffix_eq_cons_tail hbs; rw [hbe, sizesOfBranch_cons]
  rcases hs : sizesStep n l₀ b.tail with _ | ⟨y, ys⟩ <;>
    [exact absurd hs (sizesStep_ne_nil _ _ _);
     rw [branchFromSizes, one_mul, ← hs, branchFromSizes_sizesStep hbs, ← hbe]]

private theorem head_mem_of_isBranchSuffix {L : Finset ℕ} {cur : ℕ} {b : List ℕ}
    (h : IsBranchSuffix L cur b) : cur ∈ L := by cases h <;> assumption

private theorem isBranchSuffix_of_prime_tail {n : ℕ} {A : Matrix (Fin n) (Fin n) BoolSemifield}
    (hA : A ≠ 0) : ∀ (tl pref : List (Σ m : ℕ, Matrix (Fin m) (Fin m) BoolSemifield)),
      pref ≠ [] → tl ≠ [] → (∀ f ∈ pref, 1 < f.1) →
      (∀ f ∈ tl, 1 < f.1 ∧ IsPrimeMatrix f.2) → IsFactorization A (pref ++ tl) →
      IsBranchSuffix (leftIndices A) (kronDim pref)
        (kronDim pref :: branchFromSizes (kronDim pref) (tl.map Sigma.fst))
  | [], _, _, htl, _, _, _ => absurd rfl htl
  | [⟨mf, F⟩], pref, hpref, _, hpref_gt, htl_pr, hfac => by
    have hpref1 := one_lt_kronDim_of_ne_nil hpref hpref_gt
    obtain ⟨hdim, eqA⟩ := (isFactorization_snoc_iff A pref F).mp hfac
    have hcp : (kronDim pref, mf) ∈ compatiblePairs n :=
      mem_compatiblePairs_iff.mpr ⟨hdim, hpref1, (htl_pr ⟨mf, F⟩ (by simp)).1⟩
    refine IsBranchSuffix.single (mem_leftIndices_iff.mpr ⟨mf, mem_factorPairs_iff.mpr
      ⟨hcp, (hasPairFactorization_def _ _ _).mpr ⟨hdim, _, _, eqA⟩⟩⟩)
      (Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_)
    obtain ⟨hyL, hdy, hdy_lt⟩ := mem_strictMultiples_iff.mp hy
    obtain ⟨hy_dvd, h1y, hyn, hpair_y⟩ := leftIndices_dvd_and_pair hyL
    let k := y / kronDim pref
    have hmul_ny : k * (n / y) = mf := Nat.mul_left_cancel (Nat.zero_lt_one.trans hpref1)
      (by rw [← mul_assoc, Nat.mul_div_cancel' hdy, Nat.mul_div_cancel' hy_dvd, ← hdim])
    exact (isPrimeMatrix_def F).mp (htl_pr ⟨mf, F⟩ (by simp)).2 ((primality_1_right hA hcp hdim
      eqA).mpr ⟨y, n / y, compatiblePair_of_dvd hy_dvd h1y hyn, hpair_y,
      ⟨k, by rw [← hmul_ny, Nat.mul_comm]⟩, hmul_ny ▸ lt_mul_of_one_lt_left
        (Nat.zero_lt_one.trans (one_lt_div_of_dvd_lt hy_dvd hyn))
        (one_lt_div_of_dvd_lt hdy hdy_lt)⟩)
  | ⟨mn, Mn⟩ :: nxt₂ :: rest, pref, hpref, _, hpref_gt, htl_pr, hfac => by
    have hpref1 := one_lt_kronDim_of_ne_nil hpref hpref_gt
    have hmn1 := (htl_pr ⟨mn, Mn⟩ (by simp)).1
    have ih := isBranchSuffix_of_prime_tail hA (nxt₂ :: rest) (pref ++ [⟨mn, Mn⟩]) (by simp)
      (by simp) (fun f hf ↦ (List.mem_append.mp hf).elim (hpref_gt f) fun h ↦
        (List.mem_singleton.mp h) ▸ hmn1)
      (fun f hf ↦ htl_pr f (by simp [hf])) (by simpa using hfac)
    have hdim_p : kronDim (pref ++ [⟨mn, Mn⟩]) = kronDim pref * mn := by rw [kronDim_append]; simp
    obtain ⟨hdim, eqA⟩ := (isFactorization_append_iff A pref (⟨mn, Mn⟩ :: nxt₂ :: rest)).mp hfac
    have hcur : kronDim pref ∈ leftIndices A := mem_leftIndices_iff.mpr
      ⟨kronDim (⟨mn, Mn⟩ :: nxt₂ :: rest), mem_factorPairs_iff.mpr ⟨mem_compatiblePairs_iff.mpr
        ⟨hdim, hpref1, one_lt_kronDim_of_ne_nil (by simp) fun f hf ↦ (htl_pr f hf).1⟩,
        (hasPairFactorization_def _ _ _).mpr ⟨hdim, kronProd pref, kronProd _, eqA⟩⟩⟩
    have hx_sm : kronDim pref * mn ∈ strictMultiples (leftIndices A) (kronDim pref) :=
      mem_strictMultiples_iff.mpr ⟨hdim_p ▸ head_mem_of_isBranchSuffix ih, ⟨mn, rfl⟩,
        lt_mul_of_one_lt_right (Nat.zero_lt_one.trans hpref1) hmn1⟩
    refine IsBranchSuffix.cons hcur (mem_minimalByDvd_iff.mpr ⟨hx_sm, fun y hy hyd ↦ ?_⟩)
      (by simp only [List.map_cons] at ih ⊢; rwa [branchFromSizes, ← hdim_p])
    by_contra hne; obtain ⟨hyL, hcy, hcy_lt⟩ := mem_strictMultiples_iff.mp hy
    have hlt_yx : y < kronDim pref * mn := lt_of_le_of_ne (Nat.le_of_dvd (by nlinarith) hyd) hne
    let k₁ := y / kronDim pref; let k₂ := (kronDim pref * mn) / y
    have hck₁ := Nat.mul_div_cancel' hcy; have hyk₂ := Nat.mul_div_cancel' hyd
    have hk : k₁ * k₂ = mn :=
      Nat.mul_left_cancel (Nat.zero_lt_one.trans hpref1) (by rw [← mul_assoc, hck₁, hyk₂])
    have hdim_pt : kronDim pref * (mn * kronDim (nxt₂ :: rest)) = n := hdim
    have hny_eq : n / y = k₂ * kronDim (nxt₂ :: rest) := Nat.mul_left_cancel (by omega : 0 < y)
      (by rw [Nat.mul_div_cancel' (leftIndices_dvd_and_pair hyL).1, ← hdim_pt,
        ← mul_assoc (kronDim pref), ← hyk₂, mul_assoc])
    obtain ⟨_, _, B₂, eqB⟩ := (hasPairFactorization_def A _ _).mp
      (show HasPairFactorization A (k₁ * kronDim pref) (k₂ * kronDim (nxt₂ :: rest)) by
        rw [Nat.mul_comm k₁, hck₁, ← hny_eq]; exact (leftIndices_dvd_and_pair hyL).2.2.2)
    have hnr : mn * kronDim (nxt₂ :: rest) = k₁ * (k₂ * kronDim (nxt₂ :: rest)) := by
      rw [← mul_assoc, hk]
    have h1 : kronDim pref * (k₁ * (k₂ * kronDim (nxt₂ :: rest))) = n := hnr ▸ hdim_pt
    let A₂ := Matrix.reindex (finCongr hnr) (finCongr hnr)
      (kroneckerReindex Mn (kronProd (nxt₂ :: rest)))
    have eqA' : A = Matrix.reindex (finCongr h1) (finCongr h1)
        (kroneckerReindex (kronProd pref) A₂) := by
      rw [eqA, kronProd_cons]; exact reindex_kroneckerReindex_right' hnr hdim_pt h1 _ _
    obtain ⟨P, _⟩ := twoFact_to_threeFact_step hA eqA' eqB
    obtain ⟨P₂, hP₂⟩ := kroneckerReindex_split_left
      (fun h0 ↦ hA (by rw [eqA', h0, kroneckerReindex_zero_right]; rfl))
      (by rwa [reindex_finCongr_rfl] : A₂ = Matrix.reindex (finCongr rfl) (finCongr rfl) _)
      (reindex_kroneckerReindex_left' hk.symm hnr (mul_assoc k₁ k₂ _) Mn _)
    exact (isPrimeMatrix_def Mn).mp (htl_pr ⟨mn, Mn⟩ (by simp)).2
      ((isDecomposable_iff_exists_pair Mn).mpr ⟨(k₁, k₂), mem_compatiblePairs_iff.mpr
        ⟨hk, one_lt_div_of_dvd_lt hcy hcy_lt, one_lt_div_of_dvd_lt hyd hlt_yx⟩,
        (hasPairFactorization_def _ _ _).mpr ⟨hk, P, P₂,
          by rw [← hP₂, reindex_finCongr_trans, reindex_finCongr_rfl]⟩⟩)

/-- Completeness of branch enumeration (`Article.tex:691`): every prime factorization of
nonzero `A` matches `sizesOfBranch n b` for some `b ∈ branchesOf (leftIndices A)`. -/
theorem exists_branch_of_isPrimeFactorization {n : ℕ} {A : Matrix (Fin n) (Fin n) BoolSemifield}
    (hA : A ≠ 0) {fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) BoolSemifield)}
    (hp : IsPrimeFactorization A fs) :
    ∃ b ∈ branchesOf (leftIndices A), fs.map Sigma.fst = sizesOfBranch n b := by
  obtain ⟨hlen, hfs, hfacs⟩ := (isPrimeFactorization_def A fs).mp hp
  rcases fs with _ | ⟨⟨mf₀, F₀⟩, _ | ⟨f₁, rest⟩⟩ <;> [simp at hlen; simp at hlen; skip]
  let ns := (⟨mf₀, F₀⟩ :: f₁ :: rest).map Sigma.fst; let b := branchFromSizes 1 ns
  have hprod : ns.prod = n := by
    rw [← kronDim_eq_prod]; exact (isFactorization_def A _).mp hfs |>.1
  have hbs' : IsBranchSuffix (leftIndices A) mf₀ b := by
    simpa [b, ns, branchFromSizes] using isBranchSuffix_of_prime_tail hA (f₁ :: rest) [⟨mf₀, F₀⟩]
      (by simp) (by simp) (fun g hg ↦ (List.mem_singleton.mp hg) ▸ (hfacs _ (by simp)).1)
      (fun g hg ↦ hfacs g (by simp [hg])) (by simpa using hfs)
  have hf₀_min : mf₀ ∈ minimalByDvd (leftIndices A) := by
    refine mem_minimalByDvd_iff.mpr ⟨head_mem_of_isBranchSuffix hbs', fun y hy hyd ↦ ?_⟩
    by_contra hne
    have hlt : y < mf₀ := lt_of_le_of_ne
      (Nat.le_of_dvd (Nat.zero_lt_one.trans (hfacs ⟨mf₀, F₀⟩ (by simp)).1) hyd) hne
    obtain ⟨yd, y1, yn, hpair_y⟩ := leftIndices_dvd_and_pair hy
    obtain ⟨hdim, eqA⟩ := (isFactorization_cons_iff A F₀ (f₁ :: rest)).mp hfs
    have hR1 : 1 < kronDim (f₁ :: rest) :=
      one_lt_kronDim_of_ne_nil (by simp) fun g hg ↦ (hfacs g (by simp [hg])).1
    exact (isPrimeMatrix_def F₀).mp (hfacs ⟨mf₀, F₀⟩ (by simp)).2
      ((primality_1_left hA (mem_compatiblePairs_iff.mpr ⟨hdim, (hfacs ⟨mf₀, F₀⟩ (by simp)).1,
        hR1⟩) hdim eqA).mpr ⟨y, n / y, compatiblePair_of_dvd yd y1 yn, hpair_y, hyd, hlt⟩)
  exact ⟨b, mem_branchesOf_iff.mpr ((isBranch_def _ _).mpr ⟨mf₀, hf₀_min, hbs'⟩),
    (sizesOfBranch_branchFromSizes (fun m hm ↦ let ⟨g, hg, he⟩ := List.mem_map.mp hm
      he ▸ Nat.zero_lt_one.trans (hfacs g hg).1) hprod (by simp)).symm⟩

private theorem maximal_leftIndices_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) BoolSemifield}
    (hmax : IsMaximalMatrix A) (x : ℕ) : x ∈ leftIndices A ↔ 1 < x ∧ x < n ∧ x ∣ n :=
  ⟨fun hx ↦ let ⟨hd, h1, hlt, _⟩ := leftIndices_dvd_and_pair hx; ⟨h1, hlt, hd⟩,
   fun ⟨h1, hlt, hd⟩ ↦ let hcp := compatiblePair_of_dvd hd h1 hlt
     mem_leftIndices_iff.mpr ⟨n / x, mem_factorPairs_iff.mpr
       ⟨hcp, ((isMaximalMatrix_def A).mp hmax).2 _ hcp⟩⟩⟩

private theorem prime_of_minimalByDvd_maximal {n l₀ : ℕ} {L : Finset ℕ}
    (hL : ∀ x, x ∈ L ↔ 1 < x ∧ x < n ∧ x ∣ n) (hl₀ : l₀ ∈ minimalByDvd L) : Nat.Prime l₀ := by
  obtain ⟨hl1, hl_lt, hl_dvd⟩ := (hL l₀).mp (mem_minimalByDvd_iff.mp hl₀).1
  refine Nat.prime_def_lt.mpr ⟨hl1, fun d hd_lt hd_dvd ↦ by_contra fun _ ↦ ?_⟩
  have := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
  have := (mem_minimalByDvd_iff.mp hl₀).2 d ((hL d).mpr
    ⟨by omega, hd_lt.trans hl_lt, hd_dvd.trans hl_dvd⟩) hd_dvd; omega

private theorem prime_quot_of_no_strict_multiple {n cur x : ℕ} {L : Finset ℕ}
    (hL : ∀ z, z ∈ L ↔ 1 < z ∧ z < n ∧ z ∣ n) (hc1 : 1 < cur) (hcx : cur ∣ x)
    (hcx_lt : cur < x) (hx_le : x ≤ n) (hx_dvd : x ∣ n)
    (hno : ∀ y ∈ L, cur ∣ y → cur < y → y < x → ¬ (y ∣ x)) : Nat.Prime (x / cur) := by
  refine Nat.prime_def_lt.mpr ⟨one_lt_div_of_dvd_lt hcx hcx_lt, fun d hd_lt ⟨k, hk⟩ ↦ ?_⟩
  by_contra _; have : d ≠ 0 := fun h0 ↦ by subst h0; simp at hk; omega
  have hd2 : 2 ≤ d := by omega
  have hyx : cur * d ∣ x := ⟨k, by rw [mul_assoc, ← hk, Nat.mul_div_cancel' hcx]⟩
  have hyx_lt := (Nat.mul_lt_mul_of_pos_left hd_lt (by omega)).trans_eq (Nat.mul_div_cancel' hcx)
  exact hno (cur * d) ((hL _).mpr ⟨by nlinarith, lt_of_lt_of_le hyx_lt hx_le,
    hyx.trans hx_dvd⟩) ⟨d, rfl⟩ (lt_mul_of_one_lt_right (by omega) hd2) hyx_lt hyx

private theorem prime_mem_sizesStep_of_maximal {n cur : ℕ} {L : Finset ℕ}
    (hL : ∀ x, x ∈ L ↔ 1 < x ∧ x < n ∧ x ∣ n) {b : List ℕ}
    (hbs : IsBranchSuffix L cur b) : ∀ m ∈ sizesStep n cur b.tail, Nat.Prime m := by
  induction hbs with
  | @single cur hcur hempty =>
    intro m hm; simp only [List.tail_cons, sizesStep_nil, List.mem_singleton] at hm; subst hm
    obtain ⟨hc1, hcn, hcd⟩ := (hL cur).mp hcur
    exact prime_quot_of_no_strict_multiple hL hc1 hcd hcn le_rfl (dvd_refl n) fun y hy hcy hlt
      _ _ ↦ by simpa [hempty] using mem_strictMultiples_iff.mpr ⟨hy, hcy, hlt⟩
  | @cons cur x bs hcur hx hbs' ih =>
    intro m hm; rw [List.tail_cons, isBranchSuffix_eq_cons_tail hbs', sizesStep_cons,
      List.mem_cons] at hm
    rcases hm with rfl | hm'
    · obtain ⟨hx_sm, hmin⟩ := mem_minimalByDvd_iff.mp hx
      obtain ⟨hxL, hcx, hcx_lt⟩ := mem_strictMultiples_iff.mp hx_sm
      exact prime_quot_of_no_strict_multiple hL ((hL cur).mp hcur).1 hcx hcx_lt
        ((hL x).mp hxL).2.1.le ((hL x).mp hxL).2.2 fun y hyL hcy hlt _ hyx ↦
          by have := hmin y (mem_strictMultiples_iff.mpr ⟨hyL, hcy, hlt⟩) hyx; omega
    · exact ih m hm'

private theorem eq_mul_prime_of_strictMultiple {L : Finset ℕ} {acc q y : ℕ}
    (hacc : 0 < acc) (hq : Nat.Prime q) (hy : y ∈ strictMultiples L acc) (hyd : y ∣ acc * q) :
    y = acc * q := by
  obtain ⟨_, hdy, hlt⟩ := mem_strictMultiples_iff.mp hy
  have hda := Nat.mul_div_cancel' hdy; have hd1 := one_lt_div_of_dvd_lt hdy hlt
  have hdvd : y / acc ∣ q :=
    let ⟨k, hk⟩ := hyd; ⟨k, Nat.mul_left_cancel hacc (by rw [← mul_assoc, hda, hk])⟩
  exact (hq.eq_one_or_self_of_dvd _ hdvd).elim (fun _ ↦ by omega)
    fun h ↦ hda.symm.trans (congrArg (acc * ·) h)

private theorem isBranch_branchFromSizes_of_maximal {n : ℕ} {L : Finset ℕ}
    (hL : ∀ x, x ∈ L ↔ 1 < x ∧ x < n ∧ x ∣ n) :
    ∀ (u : List ℕ) {acc : ℕ}, 1 < acc → u ≠ [] → (∀ q ∈ u, Nat.Prime q) → acc * u.prod = n →
      IsBranchSuffix L acc (acc :: branchFromSizes acc u)
  | [], _, _, hu, _, _ => absurd rfl hu
  | [q], acc, hacc, _, hq_pr, hmul => by
    have hq1 := (hq_pr q (by simp)).one_lt; simp only [List.prod_singleton] at hmul
    refine IsBranchSuffix.single ((hL acc).mpr ⟨hacc, by nlinarith, ⟨q, hmul.symm⟩⟩)
      (Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_)
    have ⟨_, _, hyd⟩ := (hL y).mp (mem_strictMultiples_iff.mp hy).1
    have := eq_mul_prime_of_strictMultiple (by omega) (hq_pr q (by simp)) hy (hmul.symm ▸ hyd)
    omega
  | q :: r :: ws, acc, hacc, _, hpr, hmul => by
    have hq_pr := hpr q (by simp)
    have hrws := one_lt_list_prod (by simp : r :: ws ≠ [])
      fun p hp ↦ (hpr p (by simp [hp])).one_lt
    have hmul' : (acc * q) * (r :: ws).prod = n := by simpa [List.prod_cons, mul_assoc] using hmul
    have hx_L : acc * q ∈ L := (hL (acc * q)).mpr ⟨by nlinarith [hq_pr.one_lt],
      by rw [← hmul']; nlinarith [hq_pr.one_lt, hrws], ⟨_, hmul'.symm⟩⟩
    have hx_min : acc * q ∈ minimalByDvd (strictMultiples L acc) := mem_minimalByDvd_iff.mpr
      ⟨mem_strictMultiples_iff.mpr ⟨hx_L, ⟨q, rfl⟩, lt_mul_of_one_lt_right (by omega)
        hq_pr.one_lt⟩, fun y hy hyd ↦ eq_mul_prime_of_strictMultiple (by omega) hq_pr hy hyd⟩
    have hqr : 1 < q * (r :: ws).prod := by nlinarith [hq_pr.one_lt, hrws]
    rw [branchFromSizes]; exact IsBranchSuffix.cons ((hL acc).mpr
      ⟨hacc, by rw [← hmul']; nlinarith [hqr], ⟨_, hmul.symm⟩⟩) hx_min
      (isBranch_branchFromSizes_of_maximal hL (r :: ws) (by nlinarith [hq_pr.one_lt]) (by simp)
        (fun p hp ↦ hpr p (List.mem_cons_of_mem q hp)) hmul')

private theorem sum_factorization_eq_length_primeFactorsList (n : ℕ) :
    ∑ p ∈ n.primeFactors, n.factorization p = n.primeFactorsList.length := by
  by_cases hn : n = 0; · subst hn; simp
  rw [← show (n.primeFactorsList : Multiset ℕ).toFinset = n.primeFactors from by
    ext p; simp [Nat.mem_primeFactors, hn]]
  simpa [Multiset.coe_count, Nat.primeFactorsList_count_eq] using
    (Multiset.toFinset_sum_count_eq (n.primeFactorsList : Multiset ℕ))

/-- Maximal matrix theorem (`\label{th: maximal_mat}`, `Article.tex:693-715`): for decomposable
maximal `A`, branches produce prime factorizations of `n` with multiplicities `n.factorization p`,
and the branch count equals `Nat.multinomial n.primeFactors (fun p ↦ n.factorization p)`. -/
theorem maximal_mat_theorem {n : ℕ} {A : Matrix (Fin n) (Fin n) BoolSemifield}
    (hmax : IsMaximalMatrix A) :
    (∀ b ∈ branchesOf (leftIndices A),
      (∀ m ∈ sizesOfBranch n b, m ∈ n.primeFactors) ∧
      (sizesOfBranch n b).length = ∑ p ∈ n.primeFactors, n.factorization p ∧
      ∀ p ∈ n.primeFactors, (sizesOfBranch n b).count p = n.factorization p) ∧
    (branchesOf (leftIndices A)).card =
      Nat.multinomial n.primeFactors (fun p ↦ n.factorization p) := by
  obtain ⟨⟨a, b₀⟩, hcp₀, _⟩ :=
    (isDecomposable_iff_exists_pair A).mp ((isMaximalMatrix_def A).mp hmax).1
  obtain ⟨hmul0, ha1, hb1⟩ := mem_compatiblePairs_iff.mp hcp₀
  have hn0 : n ≠ 0 := by nlinarith
  have hL := maximal_leftIndices_iff hmax
  have hmem_pf : ∀ x ∈ n.primeFactorsList, x ∈ n.primeFactors := fun x hx ↦
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactorsList hx,
      (Nat.mem_primeFactorsList hn0).mp hx |>.2, hn0⟩
  have hbranch_perm : ∀ b ∈ branchesOf (leftIndices A),
      (sizesOfBranch n b).Perm n.primeFactorsList := fun b hb ↦ by
    obtain ⟨l₀, hl₀, hbs⟩ := (isBranch_def _ _).mp (mem_branchesOf_iff.mp hb)
    have hbe := isBranchSuffix_eq_cons_tail hbs
    refine Nat.primeFactorsList_unique (by
      rw [hbe, sizesOfBranch_cons, List.prod_cons]
      exact mul_prod_sizesStep (fun _ hx ↦ ((hL _).mp hx).2.2) hbs) fun m hm ↦ ?_
    rw [hbe, sizesOfBranch_cons, List.mem_cons] at hm
    exact hm.elim (· ▸ prime_of_minimalByDvd_maximal hL hl₀)
      (prime_mem_sizesStep_of_maximal hL hbs m)
  refine ⟨fun b hb ↦ have hperm := hbranch_perm b hb; ⟨fun _ hm ↦ hmem_pf _ (hperm.subset hm),
    by rw [sum_factorization_eq_length_primeFactorsList, hperm.length_eq],
    fun p _ ↦ by rw [hperm.count_eq, Nat.primeFactorsList_count_eq]⟩, ?_⟩
  rw [← GenContFract.card_wordPerms_eq_multinomial hmem_pf
    (fun _ _ ↦ Nat.primeFactorsList_count_eq)]
  refine Finset.card_bij (fun b _ ↦ sizesOfBranch n b)
    (fun b hb ↦ GenContFract.mem_wordPerms.mpr (hbranch_perm b hb)) (fun b₁ hb₁ b₂ hb₂ heq ↦ by
      rw [← branchFromSizes_sizesOfBranch (n := n) (mem_branchesOf_iff.mp hb₁),
        ← branchFromSizes_sizesOfBranch (n := n) (mem_branchesOf_iff.mp hb₂), heq]) fun w hw ↦ ?_
  have hperm := GenContFract.mem_wordPerms.mp hw
  have hpr : ∀ q ∈ w, Nat.Prime q :=
    fun q hq ↦ Nat.prime_of_mem_primeFactorsList (hperm.subset hq)
  have hprod : w.prod = n := hperm.prod_eq.trans (Nat.prod_primeFactorsList hn0)
  rcases w with _ | ⟨p₀, _ | ⟨p₁, ws⟩⟩
  · simp only [List.prod_nil] at hprod; nlinarith
  · simp only [List.prod_singleton] at hprod
    rcases (hpr p₀ (by simp)).eq_one_or_self_of_dvd a ⟨b₀, (hprod ▸ hmul0).symm⟩ with _ | rfl <;>
      nlinarith
  have hp₀_pr := hpr p₀ (by simp)
  have htail_prod := one_lt_list_prod (by simp : p₁ :: ws ≠ [])
    fun q hq ↦ (hpr q (by simp [hq])).one_lt
  have hp₀_L : p₀ ∈ leftIndices A := (hL p₀).mpr ⟨hp₀_pr.one_lt,
    by rw [List.prod_cons] at hprod; nlinarith [hp₀_pr.one_lt, htail_prod],
    ⟨_, by simpa using hprod.symm⟩⟩
  have hp₀_min : p₀ ∈ minimalByDvd (leftIndices A) := mem_minimalByDvd_iff.mpr
    ⟨hp₀_L, fun y hy hyd ↦ (hp₀_pr.eq_one_or_self_of_dvd y hyd).elim
      (fun _ ↦ by have := (hL y).mp hy |>.1; omega) id⟩
  have hbs : IsBranchSuffix (leftIndices A) p₀ (branchFromSizes 1 (p₀ :: p₁ :: ws)) := by
    simpa [branchFromSizes] using isBranch_branchFromSizes_of_maximal hL (p₁ :: ws)
      hp₀_pr.one_lt (by simp) (fun q hq ↦ hpr q (List.mem_cons_of_mem p₀ hq))
      (by simpa [List.prod_cons] using hprod)
  exact ⟨branchFromSizes 1 (p₀ :: p₁ :: ws), mem_branchesOf_iff.mpr ((isBranch_def _ _).mpr
    ⟨p₀, hp₀_min, hbs⟩), sizesOfBranch_branchFromSizes (fun q hq ↦ (hpr q hq).pos)
    hprod (by simp)⟩

/-- Every factorization realized by a branch of `branchesOf (leftIndices A)` is prime
(`\label{cor: primality_2}`, `Article.tex:683-689`). -/
theorem cor_primality_2 {n : ℕ} {A : Matrix (Fin n) (Fin n) BoolSemifield}
    {b : List ℕ} (hb : b ∈ branchesOf (leftIndices A))
    {fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) BoolSemifield)}
    (hmap : fs.map Sigma.fst = sizesOfBranch n b) (hfs : IsFactorization A fs) :
    IsPrimeFactorization A fs := by
  obtain ⟨hfac_b, hlen_b, hgt_b⟩ := hasFactorization_sizesOfBranch A hb
  have hlen : 1 < fs.length := by rw [← List.length_map Sigma.fst, hmap]; exact hlen_b
  have hgt_f : ∀ f ∈ fs, 1 < f.1 := fun f hf ↦ hgt_b f.1 (hmap ▸ List.mem_map_of_mem hf)
  rw [isPrimeFactorization_def]
  refine ⟨hlen, hfs, fun ⟨mf, F⟩ hf ↦ ⟨hgt_f ⟨mf, F⟩ hf, ?_⟩⟩
  by_cases hA : A = 0
  · have hpair : ∀ p ∈ compatiblePairs n, HasPairFactorization A p.1 p.2 := fun p hp ↦
      (hasPairFactorization_def A p.1 p.2).mpr
        ⟨(mem_compatiblePairs_iff.mp hp).1, 0, 0, by rw [hA, kroneckerReindex_zero_left]; rfl⟩
    have hmax : IsMaximalMatrix A := (isMaximalMatrix_def A).mpr
      ⟨(isDecomposable_def A).mpr ⟨sizesOfBranch n b, hlen_b, hgt_b, hfac_b⟩, hpair⟩
    have hmf_pf := ((maximal_mat_theorem hmax).1 b hb).1 mf (hmap ▸ List.mem_map_of_mem hf)
    exact isPrimeMatrix_of_prime (Nat.prime_of_mem_primeFactors hmf_pf) F
  · refine (isPrimeMatrix_def F).mpr fun hdec ↦ ?_
    rcases List.append_of_mem hf with ⟨fsL, fsR, hsplit⟩
    obtain ⟨l₀, hl₀, hbs⟩ := (isBranch_def _ _).mp (mem_branchesOf_iff.mp hb)
    obtain ⟨hb_eq, hstep, _, hlast, _⟩ := branch_chain_props (fun _ ↦ leftIndices_bounds A) hbs
    cases fsL with
    | nil =>
      rw [List.nil_append] at hsplit
      have hm := hmap; rw [hsplit, List.map_cons, hb_eq, sizesOfBranch_cons] at hm
      have hf1 : mf = l₀ := (List.cons.inj hm).1
      obtain ⟨hdim, eqA⟩ := (isFactorization_cons_iff A F fsR).mp (hsplit ▸ hfs)
      have hR1 : 1 < kronDim fsR := one_lt_kronDim_of_ne_nil
        (fun h0 ↦ by simp [hsplit, h0] at hlen) fun x hx ↦ hgt_f x (hsplit ▸ by simp [hx])
      obtain ⟨n₁', n₂', hp', hpair', hdvd, _⟩ := (primality_1_left hA
        (mem_compatiblePairs_iff.mpr ⟨hdim, hgt_f ⟨mf, F⟩ hf, hR1⟩) hdim eqA).mp hdec
      have := (mem_minimalByDvd_iff.mp hl₀).2 n₁'
        (mem_leftIndices_iff.mpr ⟨n₂', mem_factorPairs_iff.mpr ⟨hp', hpair'⟩⟩) (hf1 ▸ hdvd)
      omega
    | cons g fsL' =>
      let fsL := g :: fsL'; cases fsR with
      | nil =>
        have hm := hmap
        rw [hsplit, List.map_append, List.map_singleton, hb_eq, sizesOfBranch_cons, hstep] at hm
        have hdimL : kronDim fsL = branchLast l₀ b.tail := by
          rw [kronDim_eq_prod, (list_snoc_inj (hm.trans List.cons_append.symm)).1, List.prod_cons]
          exact branchLast_eq_mul_prod hbs
        obtain ⟨hdim, eqA⟩ := (isFactorization_snoc_iff A fsL F).mp (hsplit ▸ hfs)
        have hL1 := one_lt_kronDim_of_ne_nil (by simp)
          fun x hx ↦ hgt_f x (hsplit ▸ List.mem_append_left _ hx)
        obtain ⟨n₁', n₂', hp', hpair', hdvd, hlt⟩ := (primality_1_right hA
          (mem_compatiblePairs_iff.mpr ⟨hdim, hL1, hgt_f ⟨mf, F⟩ hf⟩) hdim eqA).mp hdec
        obtain ⟨hmul', _, _⟩ := mem_compatiblePairs_iff.mp hp'; let k := mf / n₂'
        have hn1_eq : n₁' = kronDim fsL * k := Nat.mul_right_cancel (by omega : 0 < n₂')
          (by rw [hmul', ← hdim, ← Nat.div_mul_cancel hdvd]; ring)
        have hsm := mem_strictMultiples_iff.mpr ⟨mem_leftIndices_iff.mpr ⟨n₂',
          mem_factorPairs_iff.mpr ⟨hp', hpair'⟩⟩, ⟨k, hn1_eq⟩, hn1_eq ▸
            lt_mul_of_one_lt_right (Nat.zero_lt_one.trans hL1) (one_lt_div_of_dvd_lt hdvd hlt)⟩
        rw [hdimL, hlast.2] at hsm; simp at hsm
      | cons g' fsR' =>
        let fsR := g' :: fsR'; have hm := hmap
        rw [hsplit, List.cons_append, List.map_cons, List.map_append, List.map_cons, hb_eq,
          sizesOfBranch_cons, List.cons.injEq] at hm; dsimp only at hm
        obtain ⟨c, y, hcL, hy, hcu, hcy, hyv⟩ := branch_mid_split
          (fun _ hx ↦ (leftIndices_bounds A hx).1) hbs (by simp) hm.2.symm
        have hdimL : kronDim fsL = c := by
          rw [kronDim_eq_prod, List.map_cons, List.prod_cons, hm.1, hcu]
        rcases (isDecomposable_iff_exists_pair F).mp hdec with ⟨⟨a, d⟩, had_cp, had_pair⟩
        obtain ⟨_, ha1, hd1⟩ := mem_compatiblePairs_iff.mp had_cp
        obtain ⟨had_mul', _, _, eqF⟩ := (hasPairFactorization_def F a d).mp had_pair
        obtain ⟨hdim, eqA⟩ := (isFactorization_append_iff A fsL (⟨mf, F⟩ :: fsR)).mp (hsplit ▸ hfs)
        have hc1 := (leftIndices_bounds A hcL).2.1
        have hr0 : 0 < kronDim fsR := Nat.zero_lt_one.trans (one_lt_kronDim_of_ne_nil (by simp)
          fun x hx ↦ hgt_f x (hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx)))
        have htot : (c * a) * (d * kronDim fsR) = n := by
          rw [← hyv, ← kronDim_eq_prod fsR, ← hcy, ← had_mul']; ring
        have heq := (mem_minimalByDvd_iff.mp hy).2 (c * a) (mem_strictMultiples_iff.mpr
          ⟨mem_leftIndices_iff.mpr ⟨d * kronDim fsR, mem_factorPairs_iff.mpr
            ⟨mem_compatiblePairs_iff.mpr ⟨htot, by nlinarith, by nlinarith⟩,
              hasPairFactorization_split_mid hdimL rfl had_mul' htot hdim eqA eqF⟩⟩,
            ⟨a, rfl⟩, lt_mul_of_one_lt_right (by omega) ha1⟩)
          ⟨d, by rw [← hcy, ← had_mul', mul_assoc]⟩
        have : a = a * d := Nat.mul_left_cancel (by omega : 0 < c)
          (heq.trans (by rw [← hcy, ← had_mul'])); nlinarith

/-- Erratum witness for `Article.tex:691`: `0₁₂` has a prime length-2 factorization
`0₃ ⊗ exMatrixDiag3` with factor sizes `[3, 4]`, whereas every branch of
`branchesOf (leftIndices 0₁₂)` has `3` factors (`A ≠ 0` is required for completeness). -/
theorem erratum_zero_matrix_branch_incomplete :
    let A : Matrix (Fin 12) (Fin 12) BoolSemifield := 0
    let fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) BoolSemifield) :=
      [⟨3, (0 : Matrix (Fin 3) (Fin 3) BoolSemifield)⟩, ⟨4, exMatrixDiag3⟩]
    IsPrimeFactorization A fs ∧ fs.map Sigma.fst = [3, 4] ∧
      ¬ ∃ b ∈ branchesOf (leftIndices A), fs.map Sigma.fst = sizesOfBranch 12 b := by
  intro A fs
  have hpair : ∀ p ∈ compatiblePairs 12, HasPairFactorization A p.1 p.2 := fun p hp ↦
    (hasPairFactorization_def A p.1 p.2).mpr
      ⟨(mem_compatiblePairs_iff.mp hp).1, 0, 0, by simp [A]⟩
  have hmax : IsMaximalMatrix A := (isMaximalMatrix_def A).mpr
    ⟨(isDecomposable_iff_exists_pair A).mpr
      ⟨(2, 6), by rw [mem_compatiblePairs_iff]; decide, hpair (2, 6)
        (by rw [mem_compatiblePairs_iff]; decide)⟩, hpair⟩
  have hfac : IsFactorization A fs := (isFactorization_def A fs).mpr
    ⟨by simp [fs], by
      dsimp [A, fs]; rw [kronProd_cons, kroneckerReindex_zero_left]
      exact Matrix.ext fun _ _ ↦ rfl⟩
  have hprime : IsPrimeFactorization A fs := by
    rw [isPrimeFactorization_def]
    refine ⟨by simp [fs], hfac, fun f hf ↦ ?_⟩
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨by decide, isPrimeMatrix_of_prime (by decide : Nat.Prime 3) _⟩
    · exact ⟨by decide, exMatrixDiag3_isPrime⟩
  refine ⟨hprime, rfl, ?_⟩
  rintro ⟨b, hb, heq⟩
  have hlen := (maximal_mat_theorem hmax).1 b hb |>.2.1
  have hlen2 : (sizesOfBranch 12 b).length = 2 := by rw [← heq]; simp [fs]
  have hperm := Nat.primeFactorsList_unique (by decide : [2, 2, 3].prod = 12) (fun q hq ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide)
  rw [sum_factorization_eq_length_primeFactorsList, ← hperm.length_eq] at hlen
  simp only [List.length_cons, List.length_nil] at hlen
  omega

private theorem flatMap_primeFactorsList_prod :
    ∀ ns : List ℕ, (∀ m ∈ ns, 0 < m) → (ns.flatMap Nat.primeFactorsList).prod = ns.prod
  | [], _ => rfl
  | m :: ms, hp => by
    rw [List.flatMap_cons, List.prod_append, List.prod_cons,
      Nat.prod_primeFactorsList (hp m (by simp)).ne',
      flatMap_primeFactorsList_prod ms fun x hx ↦ hp x (by simp [hx])]

private theorem length_le_flatMap_primeFactorsList :
    ∀ ns : List ℕ, (∀ m ∈ ns, 1 < m) → ns.length ≤ (ns.flatMap Nat.primeFactorsList).length
  | [], _ => le_rfl
  | m :: ms, hgt => by
    have hpos : 0 < m.primeFactorsList.length := List.length_pos_iff.mpr
      (mt (Nat.primeFactorsList_eq_nil m).mp (by have := hgt m (by simp); omega))
    have := length_le_flatMap_primeFactorsList ms fun x hx ↦ hgt x (by simp [hx])
    rw [List.flatMap_cons, List.length_append, List.length_cons]; omega

/-- Factorization length bound (`Article.tex:717`): for any `A` and decomposition `ns` with
sizes `> 1`, `ns.length ≤ ∑ p ∈ n.primeFactors, n.factorization p`. -/
theorem factorization_length_le_sum_exponents {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield)
    {ns : List ℕ} (hgt : ∀ m ∈ ns, 1 < m) (hfac : HasFactorization A ns) :
    ns.length ≤ ∑ p ∈ n.primeFactors, n.factorization p := by
  obtain ⟨fs, hmap, hfs⟩ := (hasFactorization_def A ns).mp hfac
  have hflat_prod : (ns.flatMap Nat.primeFactorsList).prod = n :=
    (flatMap_primeFactorsList_prod ns fun m hm ↦ Nat.zero_lt_one.trans (hgt m hm)).trans
      (by rw [← hmap, ← kronDim_eq_prod]; exact (isFactorization_def A _).mp hfs |>.1)
  have hperm := Nat.primeFactorsList_unique hflat_prod fun p hp ↦
    let ⟨_, _, hpm⟩ := List.mem_flatMap.mp hp; Nat.prime_of_mem_primeFactorsList hpm
  rw [sum_factorization_eq_length_primeFactorsList, ← hperm.length_eq]
  exact length_le_flatMap_primeFactorsList ns hgt

end BranchesAndPrimality

end Papers.arxiv_2510_25292
