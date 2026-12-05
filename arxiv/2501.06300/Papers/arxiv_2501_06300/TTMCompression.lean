module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
José Ramón Pareja Monturiol, Alejandro Pozas-Kerstjens, and David Pérez-García,
"Tensorization of neural networks for improved privacy and interpretability",
arXiv:2501.06300 (v3; SciPost Phys. Core 8, 095 (2025), DOI: 10.21468/SciPostPhysCore.8.4.095),
https://arxiv.org/abs/2501.06300. Original paper copyright (c) 2025-2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases

/-!
# Tensor Train Matrix (TTM) Compression and Contraction Complexity

Formalization of four-way Tensor Train Matrix (TTM / Matrix Product Operator) decompositions,
matrix evaluation via lateral slice chains, left-to-right sequential vector contraction and its
exact agreement with matrix-vector multiplication, parameter and full-vector contraction operation
counts, the exact `768 × 3072` BERT Base linear-layer compression vs. contraction complexity
comparison, uniform TTM contraction complexity bounds, and non-degenerate TTM witnesses, proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2501.06300».TTMDecomposition`,
  `Papers.«arxiv-2501.06300».TTMDecomposition.ttmSlice`,
  `Papers.«arxiv-2501.06300».TTMDecomposition.ttmPrefixMat`,
  `Papers.«arxiv-2501.06300».TTMDecomposition.ttmMatrix`,
  `Papers.«arxiv-2501.06300».TTMDecomposition.ttmContractStep`,
  `Papers.«arxiv-2501.06300».TTMDecomposition.ttmContractVec`,
  `Papers.«arxiv-2501.06300».TTMDecomposition.ttmContractVec_eq_mulVec`.
* `Papers.«arxiv-2501.06300».ttmParamCount`,
  `Papers.«arxiv-2501.06300».ttmFullVecContractionOps`,
  `Papers.«arxiv-2501.06300».ttmFullVecContractionOps_uniform_le`.
* `Papers.«arxiv-2501.06300».bertDIn`, `Papers.«arxiv-2501.06300».bertDOut`,
  `Papers.«arxiv-2501.06300».bertRank`, `Papers.«arxiv-2501.06300».bert_ttm_compression_vs_ops`,
  `Papers.«arxiv-2501.06300».exists_bert_ttmDecomposition_witness`,
  `Papers.«arxiv-2501.06300».exists_rank_two_ttmDecomposition_witness`.

## Source correspondence

Corresponds to `tensorization.tex` (`arXiv:2501.06300v3`, SciPost
Phys. Core 8, 095 (2025)), Section 5.2 (BERT Base linear layer and
Remark 5.2): `TTMDecomposition`, `TTMDecomposition.ttmSlice`, `TTMDecomposition.ttmPrefixMat`,
`TTMDecomposition.ttmMatrix`, `TTMDecomposition.ttmContractStep`,
`TTMDecomposition.ttmContractVec`, `TTMDecomposition.ttmContractVec_eq_mulVec`, `ttmParamCount`,
`ttmFullVecContractionOps`, `bertDIn`, `bertDOut`, `bertRank`, `bert_ttm_compression_vs_ops`,
`ttmFullVecContractionOps_uniform_le`, `exists_bert_ttmDecomposition_witness`,
`exists_rank_two_ttmDecomposition_witness`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2501_06300

/-! ### 1. Tensor Train Matrix (TTM) Decomposition and Sequential Vector Contraction -/

section TTMCompression

/-- An `n`-mode Tensor Train Matrix (TTM / Matrix Product Operator) decomposition with input mode
dimensions `dIn`, output mode dimensions `dOut`, bond ranks `r : Fin (n + 1) → ℕ`, and entries in
`R`. -/
@[ext]
structure TTMDecomposition (n : ℕ) (dIn dOut : Fin n → ℕ) (r : Fin (n + 1) → ℕ)
    (R : Type*) where
  /-- The `n` four-way TTM cores `G_k(α_{k-1}, x_k, y_k, α_k)`. -/
  cores : (k : Fin n) → Fin (r k.castSucc) → Fin (dIn k) → Fin (dOut k) → Fin (r k.succ) → R

namespace TTMDecomposition

section Eval

variable {n : ℕ} {dIn dOut : Fin n → ℕ} {r : Fin (n + 1) → ℕ} {R : Type*}

/-- Lateral `r_k × r_{k+1}` matrix slice of core `k` at input mode index `i` and output index `j`.
-/
def ttmSlice (T : TTMDecomposition n dIn dOut r R) (k : Fin n) (i : Fin (dIn k))
    (j : Fin (dOut k)) :
    Matrix (Fin (r ⟨k.1, Nat.lt_succ_of_le k.2.le⟩)) (Fin (r ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)) R :=
  Matrix.of fun α β ↦ T.cores k α i j β

/-- Definitional expansion of `TTMDecomposition.ttmSlice`. -/
theorem ttmSlice_def (T : TTMDecomposition n dIn dOut r R) (k : Fin n) (i : Fin (dIn k))
    (j : Fin (dOut k)) :
    T.ttmSlice k i j = Matrix.of fun α β ↦ T.cores k α i j β := rfl

/-- Entrywise evaluation of `TTMDecomposition.ttmSlice`. -/
@[simp, grind =] theorem ttmSlice_apply (T : TTMDecomposition n dIn dOut r R) (k : Fin n)
    (i : Fin (dIn k)) (j : Fin (dOut k))
    (α : Fin (r ⟨k.1, Nat.lt_succ_of_le k.2.le⟩))
    (β : Fin (r ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)) :
    T.ttmSlice k i j α β = T.cores k α i j β := rfl

variable [Semiring R]

/-- Left-prefix matrix chain `G_0[:, x_0, y_0, :] * ⋯ * G_{k-1}[:, x_{k-1}, y_{k-1}, :]` for
`k ≤ n`. -/
def ttmPrefixMat (T : TTMDecomposition n dIn dOut r R) :
    (k : ℕ) → (hk : k ≤ n) → ((p : Fin n) → Fin (dIn p)) → ((p : Fin n) → Fin (dOut p)) →
      Matrix (Fin (r ⟨0, Nat.zero_lt_succ n⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) R
  | 0, _, _, _ => 1
  | k + 1, hk, x, y =>
      T.ttmPrefixMat k (Nat.le_of_succ_le hk) x y * T.ttmSlice ⟨k, hk⟩ (x ⟨k, hk⟩) (y ⟨k, hk⟩)

/-- Base case `k = 0` of `TTMDecomposition.ttmPrefixMat`. -/
@[simp, grind =] theorem ttmPrefixMat_zero (T : TTMDecomposition n dIn dOut r R) (h₀ : 0 ≤ n)
    (x : (p : Fin n) → Fin (dIn p)) (y : (p : Fin n) → Fin (dOut p)) :
    T.ttmPrefixMat 0 h₀ x y = 1 := rfl

/-- Step equation `k + 1` of `TTMDecomposition.ttmPrefixMat`. -/
@[simp, grind =] theorem ttmPrefixMat_succ (T : TTMDecomposition n dIn dOut r R) (k : ℕ)
    (hk : k + 1 ≤ n) (x : (p : Fin n) → Fin (dIn p)) (y : (p : Fin n) → Fin (dOut p)) :
    T.ttmPrefixMat (k + 1) hk x y =
      T.ttmPrefixMat k (Nat.le_of_succ_le hk) x y *
        T.ttmSlice ⟨k, hk⟩ (x ⟨k, hk⟩) (y ⟨k, hk⟩) := rfl

/-- The full `((p : Fin n) → Fin (dOut p)) × ((p : Fin n) → Fin (dIn p))` matrix represented by a
Tensor Train Matrix `T`. -/
def ttmMatrix [NeZero (r 0)] [NeZero (r (Fin.last n))] (T : TTMDecomposition n dIn dOut r R) :
    Matrix ((p : Fin n) → Fin (dOut p)) ((p : Fin n) → Fin (dIn p)) R :=
  Matrix.of fun y x ↦
    T.ttmPrefixMat n le_rfl x y ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last n))⟩

/-- Definitional expansion of `TTMDecomposition.ttmMatrix`. -/
theorem ttmMatrix_def [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTMDecomposition n dIn dOut r R) :
    T.ttmMatrix = Matrix.of fun y x ↦
      T.ttmPrefixMat n le_rfl x y ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last n))⟩ := rfl

/-- Entrywise evaluation of `TTMDecomposition.ttmMatrix`. -/
@[simp, grind =] theorem ttmMatrix_apply [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTMDecomposition n dIn dOut r R) (y : (p : Fin n) → Fin (dOut p))
    (x : (p : Fin n) → Fin (dIn p)) :
    T.ttmMatrix y x =
      T.ttmPrefixMat n le_rfl x y ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last n))⟩ := rfl

end Eval

section SequentialContraction

variable {n : ℕ} {dIn dOut : Fin n → ℕ} {r : Fin (n + 1) → ℕ} {R : Type*} [CommSemiring R]

/-- Intermediate tensor after left-to-right contraction of the first `k` cores of a TTM with a full
input vector `v`, indexed by the remaining input indices `x` (used on `p ≥ k`), output indices `y`
(used on `p < k`), and the `k`-th right bond index `β`. -/
def ttmContractStep [NeZero (r 0)] (T : TTMDecomposition n dIn dOut r R)
    (v : ((p : Fin n) → Fin (dIn p)) → R) :
    (k : ℕ) → (hk : k ≤ n) →
      ((p : Fin n) → Fin (dOut p)) → ((p : Fin n) → Fin (dIn p)) →
      Fin (r ⟨k, Nat.lt_succ_of_le hk⟩) → R
  | 0, _, _, x, β => if β.1 = 0 then v x else 0
  | k + 1, hk, y, x, β =>
      ∑ α : Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
        ∑ i : Fin (dIn ⟨k, hk⟩),
          T.ttmContractStep v k (Nat.le_of_succ_le hk) y (Function.update x ⟨k, hk⟩ i) α *
            T.ttmSlice ⟨k, hk⟩ i (y ⟨k, hk⟩) α β

/-- Left-to-right sequential contraction of a TTM `T` with a full input vector `v`. -/
noncomputable def ttmContractVec [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTMDecomposition n dIn dOut r R)
    (v : ((p : Fin n) → Fin (dIn p)) → R)
    (y : (p : Fin n) → Fin (dOut p)) : R :=
  @dite R (Nonempty ((p : Fin n) → Fin (dIn p))) (Classical.propDecidable _)
    (fun h ↦ T.ttmContractStep v n le_rfl y h.some ⟨0, NeZero.pos (r (Fin.last n))⟩)
    (fun _ ↦ 0)

/-- Definitional expansion of `TTMDecomposition.ttmContractVec`. -/
theorem ttmContractVec_def [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTMDecomposition n dIn dOut r R)
    (v : ((p : Fin n) → Fin (dIn p)) → R)
    (y : (p : Fin n) → Fin (dOut p)) :
    T.ttmContractVec v y =
      @dite R (Nonempty ((p : Fin n) → Fin (dIn p))) (Classical.propDecidable _)
        (fun h ↦ T.ttmContractStep v n le_rfl y h.some ⟨0, NeZero.pos (r (Fin.last n))⟩)
        (fun _ ↦ 0) := rfl

private lemma ttmPrefixMat_eq_of_eq_lt (T : TTMDecomposition n dIn dOut r R) (k : ℕ) (hk : k ≤ n)
    {x₁ x₂ : (p : Fin n) → Fin (dIn p)} (y : (p : Fin n) → Fin (dOut p))
    (h : ∀ p : Fin n, p.1 < k → x₁ p = x₂ p) :
    T.ttmPrefixMat k hk x₁ y = T.ttmPrefixMat k hk x₂ y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ttmPrefixMat_succ, ttmPrefixMat_succ,
      ih (Nat.le_of_succ_le hk) (fun p hp ↦ h p (Nat.lt_succ_of_lt hp)),
      h ⟨k, hk⟩ (Nat.lt_succ_self k)]

private lemma ttmContractStep_eq_sum [NeZero (r 0)] (T : TTMDecomposition n dIn dOut r R)
    (v : ((p : Fin n) → Fin (dIn p)) → R) (k : ℕ) (hk : k ≤ n)
    (y : (p : Fin n) → Fin (dOut p)) (x : (p : Fin n) → Fin (dIn p))
    (β : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) :
    T.ttmContractStep v k hk y x β =
      ∑ x' ∈ Finset.univ.filter (fun z : (p : Fin n) → Fin (dIn p) ↦
          ∀ p : Fin n, k ≤ p.1 → z p = x p),
        T.ttmPrefixMat k hk x' y ⟨0, NeZero.pos (r 0)⟩ β * v x' := by
  induction k generalizing x with
  | zero =>
    have hfilt :
        Finset.univ.filter (fun z : (p : Fin n) → Fin (dIn p) ↦
            ∀ p : Fin n, 0 ≤ p.1 → z p = x p) = {x} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Nat.zero_le, forall_const]
      exact ⟨fun h ↦ funext h, fun h p ↦ congr_fun h p⟩
    rw [hfilt, Finset.sum_singleton, ttmPrefixMat_zero]
    simp only [ttmContractStep, Matrix.one_apply, Fin.ext_iff]
    split_ifs with h1 h2 h3
    · simp
    · exact (h2 h1.symm).elim
    · exact (h1 h3.symm).elim
    · simp
  | succ k ih =>
    simp only [ttmContractStep]
    have hstep :
        ∑ α : Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
          ∑ i : Fin (dIn ⟨k, hk⟩),
            T.ttmContractStep v k (Nat.le_of_succ_le hk) y (Function.update x ⟨k, hk⟩ i) α *
              T.ttmSlice ⟨k, hk⟩ i (y ⟨k, hk⟩) α β =
        ∑ i : Fin (dIn ⟨k, hk⟩),
          ∑ x' ∈ Finset.univ.filter (fun z : (p : Fin n) → Fin (dIn p) ↦
              ∀ p : Fin n, k ≤ p.1 → z p = Function.update x ⟨k, hk⟩ i p),
            T.ttmPrefixMat (k + 1) hk x' y ⟨0, NeZero.pos (r 0)⟩ β * v x' := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [ih (Nat.le_of_succ_le hk) (Function.update x ⟨k, hk⟩ i), Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' hx' ↦ ?_
      have hxk : x' ⟨k, hk⟩ = i := by
        have hmem := (Finset.mem_filter.mp hx').2 ⟨k, hk⟩ le_rfl
        simpa using hmem
      rw [ttmPrefixMat_succ, Matrix.mul_apply, Finset.sum_mul, hxk]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      ring
    rw [hstep]
    let S : Fin (dIn ⟨k, hk⟩) → Finset ((p : Fin n) → Fin (dIn p)) := fun i ↦
      Finset.univ.filter (fun z : (p : Fin n) → Fin (dIn p) ↦
        ∀ p : Fin n, k ≤ p.1 → z p = Function.update x ⟨k, hk⟩ i p)
    have hdisj :
        Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (dIn ⟨k, hk⟩)))) S :=
      fun i _ j _ hij ↦ Finset.disjoint_left.2 fun z hzi hzj ↦ by
        have hi : z ⟨k, hk⟩ = i := by simpa using (Finset.mem_filter.mp hzi).2 ⟨k, hk⟩ le_rfl
        have hj : z ⟨k, hk⟩ = j := by simpa using (Finset.mem_filter.mp hzj).2 ⟨k, hk⟩ le_rfl
        exact hij (hi.symm.trans hj)
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter]
    constructor
    · rintro ⟨i, hi⟩ p hp
      have hne : p ≠ ⟨k, hk⟩ := fun h ↦ by
        have hval : p.1 = k := congr_arg Fin.val h
        omega
      have hEq := hi p (Nat.le_of_succ_le hp)
      simpa [Function.update, hne] using hEq
    · intro hz
      refine ⟨z ⟨k, hk⟩, fun p hp ↦ ?_⟩
      by_cases hpk : p = ⟨k, hk⟩
      · subst hpk; simp
      · have hgt : k + 1 ≤ p.1 := by
          have : p.1 ≠ k := fun h ↦ hpk (Fin.ext h)
          omega
        simpa [Function.update, hpk] using hz p hgt

/-- Left-to-right sequential vector contraction of a TTM equals standard matrix-vector
multiplication `T.ttmMatrix *ᵥ v`. -/
theorem ttmContractVec_eq_mulVec [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTMDecomposition n dIn dOut r R)
    (v : ((p : Fin n) → Fin (dIn p)) → R) :
    T.ttmContractVec v = T.ttmMatrix *ᵥ v := by
  classical
  ext y
  rw [ttmContractVec_def]
  split_ifs with hne
  · rw [ttmContractStep_eq_sum]
    have hfilt :
        Finset.univ.filter (fun z : (p : Fin n) → Fin (dIn p) ↦
            ∀ p : Fin n, n ≤ p.1 → z p = hne.some p) = Finset.univ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro p hp
      exact (Nat.not_lt.mpr hp p.2).elim
    rw [hfilt]
    simp [Matrix.mulVec, dotProduct, ttmMatrix_apply]
  · simp only [Matrix.mulVec, dotProduct]
    have _ : IsEmpty ((p : Fin n) → Fin (dIn p)) := not_nonempty_iff.mp hne
    simp

end SequentialContraction

end TTMDecomposition

/-! ### 2. Parameter vs. Contraction Complexity and BERT Base Layer Analysis -/

/-- Total scalar parameter count `∑_k r_k * dIn_k * dOut_k * r_{k+1}` of a TTM decomposition. -/
def ttmParamCount (n : ℕ) (dIn dOut : Fin n → ℕ) (r : Fin (n + 1) → ℕ) : ℕ :=
  ∑ k : Fin n, r k.castSucc * dIn k * dOut k * r k.succ

/-- Definitional expansion of `ttmParamCount`. -/
theorem ttmParamCount_def (n : ℕ) (dIn dOut : Fin n → ℕ) (r : Fin (n + 1) → ℕ) :
    ttmParamCount n dIn dOut r =
      ∑ k : Fin n, r k.castSucc * dIn k * dOut k * r k.succ := rfl

/-- Evaluation of `ttmParamCount`. -/
@[simp, grind =] theorem ttmParamCount_apply (n : ℕ) (dIn dOut : Fin n → ℕ)
    (r : Fin (n + 1) → ℕ) :
    ttmParamCount n dIn dOut r =
      ∑ k : Fin n, r k.castSucc * dIn k * dOut k * r k.succ := rfl

/-- Left-to-right full-vector contraction operation count of a TTM with input dimensions `dIn`,
output dimensions `dOut`, and bond ranks `r`: at step `k`, the intermediate tensor has shape
`(∏_{j < k} dOut_j) × (∏_{j ≥ k} dIn_j) × r_k`, and contracting with core `k` (of size
`r_k × dIn_k × dOut_k × r_{k+1}`) performs
`(∏_{j ≤ k} dOut_j) * (∏_{j ≥ k} dIn_j) * r_k * r_{k+1}` multiply-add operations. -/
def ttmFullVecContractionOps (n : ℕ) (dIn dOut : Fin n → ℕ) (r : Fin (n + 1) → ℕ) : ℕ :=
  ∑ k : Fin n,
    (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k.1), dOut j) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ k.1 ≤ j.1), dIn j) *
    r k.castSucc * r k.succ

/-- Definitional expansion of `ttmFullVecContractionOps`. -/
theorem ttmFullVecContractionOps_def (n : ℕ) (dIn dOut : Fin n → ℕ) (r : Fin (n + 1) → ℕ) :
    ttmFullVecContractionOps n dIn dOut r =
      ∑ k : Fin n,
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k.1), dOut j) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ k.1 ≤ j.1), dIn j) *
        r k.castSucc * r k.succ := rfl

/-- Evaluation of `ttmFullVecContractionOps`. -/
@[simp, grind =] theorem ttmFullVecContractionOps_apply (n : ℕ) (dIn dOut : Fin n → ℕ)
    (r : Fin (n + 1) → ℕ) :
    ttmFullVecContractionOps n dIn dOut r =
      ∑ k : Fin n,
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k.1), dOut j) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ k.1 ≤ j.1), dIn j) *
        r k.castSucc * r k.succ := rfl

/-- Input mode factorization `d^{in} = (1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1)` of a `768 × 3072`
BERT Base linear layer. -/
def bertDIn : Fin 11 → ℕ :=
  ![1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1]

/-- Output mode factorization `d^{out} = (2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3)` of a `768 × 3072`
BERT Base linear layer. -/
def bertDOut : Fin 11 → ℕ :=
  ![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]

/-- Uniform interior bond rank `r = 10` (with unit boundary ranks `r_0 = r_{11} = 1`) for the
BERT Base TTM layer example. -/
def bertRank : Fin 12 → ℕ :=
  fun k ↦ if k.1 = 0 ∨ k.1 = 11 then 1 else 10

/-- Definitional expansion of `bertDIn`. -/
theorem bertDIn_def : bertDIn = ![1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1] := rfl

/-- Definitional expansion of `bertDOut`. -/
theorem bertDOut_def : bertDOut = ![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] := rfl

/-- Definitional expansion of `bertRank`. -/
theorem bertRank_def : bertRank = fun k ↦ if k.1 = 0 ∨ k.1 = 11 then 1 else 10 := rfl

/-- Evaluation of `bertRank`. -/
@[simp, grind =] theorem bertRank_apply (k : Fin 12) :
    bertRank k = if k.1 = 0 ∨ k.1 = 11 then 1 else 10 := rfl

/-- **Exact BERT Base linear-layer compression vs. contraction trade-off**:
the `768 × 3072` matrix has `2,359,296` entries; its rank-`10` TTM factorization stores only
`3,850` parameters (a `> 99.8%` reduction), yet left-to-right contraction with a full input vector
requires `2,810,880 > 2,359,296` operations. -/
theorem bert_ttm_compression_vs_ops :
    (∏ k : Fin 11, bertDIn k) = 768 ∧
    (∏ k : Fin 11, bertDOut k) = 3072 ∧
    768 * 3072 = 2359296 ∧
    ttmParamCount 11 bertDIn bertDOut bertRank = 3850 ∧
    3850 * 1000 < 2 * 2359296 ∧
    ttmFullVecContractionOps 11 bertDIn bertDOut bertRank = 2810880 ∧
    2359296 < 2810880 := by
  refine ⟨?_, ?_, by norm_num, ?_, by norm_num, ?_, by norm_num⟩
  · decide
  · decide
  · decide
  · decide

/-- **Uniform TTM contraction complexity bound**: when all input and output mode dimensions equal
`d` and all bond ranks satisfy `r k ≤ R`, full-vector TTM contraction requires at most
`n * d ^ (n + 1) * R ^ 2` operations. -/
theorem ttmFullVecContractionOps_uniform_le {n d R : ℕ} {r : Fin (n + 1) → ℕ}
    (hr : ∀ k : Fin (n + 1), r k ≤ R) :
    ttmFullVecContractionOps n (fun _ ↦ d) (fun _ ↦ d) r ≤ n * d ^ (n + 1) * R ^ 2 := by
  rw [ttmFullVecContractionOps_def]
  calc ∑ k : Fin n,
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k.1), d) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ k.1 ≤ j.1), d) *
        r k.castSucc * r k.succ
      ≤ ∑ k : Fin n, d ^ (n + 1) * R ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hcard_le :
            (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k.1)).card = k.1 + 1 := by
          have heq :
              (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k.1)).map
                ⟨Fin.val, Fin.val_injective⟩ = Finset.range (k.1 + 1) := by
            ext a
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk, Finset.mem_range]
            constructor
            · rintro ⟨j, hj, rfl⟩; omega
            · intro ha
              have ha_lt : a < n := lt_of_lt_of_le ha (Nat.succ_le_of_lt k.2)
              have ha_le : a ≤ k.1 := Nat.lt_succ_iff.mp ha
              exact ⟨⟨a, ha_lt⟩, ha_le, rfl⟩
          rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, heq, Finset.card_range]
        have hcard_ge :
            (Finset.univ.filter (fun j : Fin n ↦ k.1 ≤ j.1)).card = n - k.1 := by
          have heq :
              (Finset.univ.filter (fun j : Fin n ↦ k.1 ≤ j.1)).map
                ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico k.1 n := by
            ext a
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk, Finset.mem_Ico]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact ⟨hj, j.2⟩
            · rintro ⟨h1, h2⟩; exact ⟨⟨a, h2⟩, h1, rfl⟩
          rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, heq, Nat.card_Ico]
        rw [Finset.prod_const, Finset.prod_const, hcard_le, hcard_ge, ← pow_add,
          show k.1 + 1 + (n - k.1) = n + 1 by have := k.2; omega]
        calc d ^ (n + 1) * r k.castSucc * r k.succ
            = d ^ (n + 1) * (r k.castSucc * r k.succ) := by ring
          _ ≤ d ^ (n + 1) * (R * R) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (hr k.castSucc) (hr k.succ))
          _ = d ^ (n + 1) * R ^ 2 := by ring
    _ = n * d ^ (n + 1) * R ^ 2 := by
        simp [Finset.sum_const, smul_eq_mul, mul_assoc]

/-- Non-degenerate BERT Base `11`-mode TTM witness whose represented `3072 × 768` matrix is
nonzero, whose core-index sigma type has cardinality `ttmParamCount 11 bertDIn bertDOut bertRank`,
and whose sequential vector contraction agrees with matrix-vector multiplication. -/
theorem exists_bert_ttmDecomposition_witness :
    have : NeZero (bertRank 0) := ⟨by decide⟩
    have : NeZero (bertRank (Fin.last 11)) := ⟨by decide⟩
    ∃ T : TTMDecomposition 11 bertDIn bertDOut bertRank ℝ,
      T.ttmMatrix ≠ 0 ∧
      Fintype.card ((k : Fin 11) × Fin (bertRank k.castSucc) × Fin (bertDIn k) ×
        Fin (bertDOut k) × Fin (bertRank k.succ)) =
        ttmParamCount 11 bertDIn bertDOut bertRank ∧
      ∀ v, T.ttmContractVec v = T.ttmMatrix *ᵥ v := by
  extract_lets
  have hdIn : ∀ p : Fin 11, 0 < bertDIn p := by decide
  have hdOut : ∀ p : Fin 11, 0 < bertDOut p := by decide
  have hr : ∀ p : Fin 12, 0 < bertRank p := by decide
  let T : TTMDecomposition 11 bertDIn bertDOut bertRank ℝ :=
    ⟨fun _ α i j β ↦ if α.1 = 0 ∧ β.1 = 0 ∧ i.1 = 0 ∧ j.1 = 0 then 1 else 0⟩
  let x₀ : (p : Fin 11) → Fin (bertDIn p) := fun p ↦ ⟨0, hdIn p⟩
  let y₀ : (p : Fin 11) → Fin (bertDOut p) := fun p ↦ ⟨0, hdOut p⟩
  have hpre : ∀ (m : ℕ) (hm : m ≤ 11) (β : Fin (bertRank ⟨m, Nat.lt_succ_of_le hm⟩)),
      T.ttmPrefixMat m hm x₀ y₀ ⟨0, hr 0⟩ β = if β.1 = 0 then 1 else 0 := by
    intro m hm; induction m with
    | zero =>
      intro β; rw [TTMDecomposition.ttmPrefixMat_zero, Matrix.one_apply]
      split_ifs with h1 h2 h3
      · rfl
      · exact (h2 (congr_arg Fin.val h1).symm).elim
      · exact (h1 (Fin.ext h3.symm)).elim
      · rfl
    | succ m ih =>
      intro β; rw [TTMDecomposition.ttmPrefixMat_succ, Matrix.mul_apply]
      let α₀ : Fin (bertRank ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) := ⟨0, hr _⟩
      rw [Finset.sum_eq_single α₀]
      · rw [ih (Nat.le_of_succ_le hm) α₀]
        change (1 : ℝ) * (if α₀.1 = 0 ∧ β.1 = 0 ∧ (x₀ _).1 = 0 ∧ (y₀ _).1 = 0 then 1 else 0) = _
        simp [α₀, x₀, y₀]
      · intro α _ hα
        rw [ih (Nat.le_of_succ_le hm) α]
        have hα0 : α.1 ≠ 0 := fun h ↦ hα (Fin.ext h)
        simp [hα0]
      · exact fun h ↦ (h (Finset.mem_univ α₀)).elim
  refine ⟨T, fun h0 ↦ ?_, ?_, fun v ↦ T.ttmContractVec_eq_mulVec v⟩
  · have h1 : T.ttmMatrix y₀ x₀ = 1 := by
      simpa [TTMDecomposition.ttmMatrix_apply] using hpre 11 le_rfl ⟨0, hr (Fin.last 11)⟩
    rw [h0] at h1; norm_num at h1
  · simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, ttmParamCount_def,
      mul_assoc]

/-- Non-degenerate `3`-mode TTM witness with mode dimensions `(2, 2, 2)` and bond ranks
`(1, 2, 2, 1)` whose represented `8 × 8` matrix has rank `2` and whose sequential vector
contraction agrees with matrix-vector multiplication. -/
theorem exists_rank_two_ttmDecomposition_witness :
    have : NeZero ((![1, 2, 2, 1] : Fin 4 → ℕ) 0) := ⟨by decide⟩
    have : NeZero ((![1, 2, 2, 1] : Fin 4 → ℕ) (Fin.last 3)) := ⟨by decide⟩
    ∃ T : TTMDecomposition 3 ![2, 2, 2] ![2, 2, 2] ![1, 2, 2, 1] ℝ,
      T.ttmMatrix.rank = 2 ∧ ∀ v, T.ttmContractVec v = T.ttmMatrix *ᵥ v := by
  let emb : Fin 2 → ((p : Fin 3) → Fin ((![2, 2, 2] : Fin 3 → ℕ) p)) :=
    ![fun p ↦ ⟨0, by fin_cases p <;> decide⟩, fun p ↦ ⟨1, by fin_cases p <;> decide⟩]
  let B₀ := Matrix.of fun y (b : Fin 2) ↦ if y = emb b then (1 : ℕ) else 0
  let C₀ := Matrix.of fun (b : Fin 2) x ↦ if x = emb b then (1 : ℕ) else 0
  let T₀ : TTMDecomposition 3 ![2, 2, 2] ![2, 2, 2] ![1, 2, 2, 1] ℕ :=
    ⟨fun k α i j β ↦ if i.1 = j.1 ∧ (k.1 = 0 ∨ α.1 = i.1) ∧ (k.1 = 2 ∨ β.1 = i.1) then 1 else 0⟩
  have hBC₀ : ∀ y x, T₀.ttmPrefixMat 3 le_rfl x y ⟨0, by decide⟩ ⟨0, by decide⟩ = (B₀ * C₀) y x :=
    by decide
  have hCB₀ : C₀ * B₀ = 1 := by decide
  extract_lets
  let T : TTMDecomposition 3 ![2, 2, 2] ![2, 2, 2] ![1, 2, 2, 1] ℝ :=
    ⟨fun k α i j β ↦ (T₀.cores k α i j β : ℝ)⟩
  let B := B₀.map (Nat.cast : ℕ → ℝ); let C := C₀.map (Nat.cast : ℕ → ℝ)
  have hcast : ∀ (m : ℕ) (hm : m ≤ 3) x y α β,
      T.ttmPrefixMat m hm x y α β = (T₀.ttmPrefixMat m hm x y α β : ℝ) := by
    intro m hm x y; induction m with
    | zero =>
      intro α β; rw [TTMDecomposition.ttmPrefixMat_zero, TTMDecomposition.ttmPrefixMat_zero,
        Matrix.one_apply, Matrix.one_apply]; split_ifs <;> norm_num
    | succ m ih =>
      intro α β; rw [TTMDecomposition.ttmPrefixMat_succ, TTMDecomposition.ttmPrefixMat_succ,
        Matrix.mul_apply, Matrix.mul_apply, Nat.cast_sum]
      exact Finset.sum_congr rfl fun γ _ ↦ by rw [Nat.cast_mul, ih (Nat.le_of_succ_le hm)]; rfl
  have hBC : T.ttmMatrix = B * C := by
    ext y x; rw [TTMDecomposition.ttmMatrix_apply, hcast 3 le_rfl, hBC₀]
    simp [B, C, Matrix.mul_apply]
  have hCB : C * B = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b; simpa [B, C, Matrix.mul_apply, Matrix.one_apply] using
      congr_arg (Nat.cast : ℕ → ℝ) (congr_fun (congr_fun hCB₀ a) b)
  refine ⟨T, le_antisymm ?_ ?_, fun v ↦ T.ttmContractVec_eq_mulVec v⟩
  · rw [hBC]; exact (Matrix.rank_mul_le_left B C).trans
      (B.rank_le_card_width.trans_eq (Fintype.card_fin 2))
  · have h1 : C * T.ttmMatrix * B = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hBC, ← Matrix.mul_assoc, hCB, Matrix.one_mul, hCB]
    calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by rw [Matrix.rank_one, Fintype.card_fin]
      _ = (C * T.ttmMatrix * B).rank := by rw [h1]
      _ ≤ T.ttmMatrix.rank :=
        (Matrix.rank_mul_le_left _ B).trans (Matrix.rank_mul_le_right C T.ttmMatrix)

end TTMCompression

end Papers.arxiv_2501_06300
