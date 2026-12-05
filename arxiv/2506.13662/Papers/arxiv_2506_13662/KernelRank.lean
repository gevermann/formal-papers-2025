module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rinaldo B. Schinazi, "An elementary proof of
existence and uniqueness of stationary distributions for irreducible Markov chains",
arXiv:2506.13662 (v1), https://arxiv.org/abs/2506.13662. Original paper copyright (c) 2025
Rinaldo B. Schinazi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Kernel and Rank Structure of Irreducible Row-Stochastic Matrices

This module formalizes the linear-algebraic steps (Section 2, Hypothesis (3), and Section 3,
Steps 1 and 2) of Rinaldo B. Schinazi, *An elementary proof of existence and uniqueness of
stationary distributions for irreducible Markov chains* (`arXiv:2506.13662v1`).

Given a finite state space `ι` and a row-stochastic matrix `P : Matrix ι ι ℝ` that is irreducible,
we prove purely by elementary matrix algebra, finite-sum extremality, and rank-nullity (without
invoking Perron–Frobenius theory) that:
1. Entrywise positivity of `P ^ k` corresponds to strictly positive walk products along finite
   state sequences, and for row-stochastic matrices on a finite state space, irreducibility
   (`∃ k ≥ 1, 0 < (P ^ k) i j`) is equivalent to existence of a natural-number power `k : ℕ` with
   `0 < (P ^ k) i j`.
2. A column vector belongs to `LinearMap.ker (P - 1).mulVecLin` if and only if all of its entries
   are equal, so when `ι` is nonempty `LinearMap.ker (P - 1).mulVecLin` is spanned by `1` and has
   dimension `1` (whereas when `ι` is empty, `LinearMap.ker (P - 1).mulVecLin` has dimension `0`).
3. Consequently `P - 1` and `(P - 1)ᵀ` have rank `Fintype.card ι - 1`, and the space
   `LinearMap.ker (P - 1).vecMulLinear` of row-vector solutions to `v ᵥ* P = v` is linearly
   equivalent to `LinearMap.ker (P - 1)ᵀ.mulVecLin` and has dimension `1`.

## Main declarations

* `Papers.«arxiv-2506.13662».pow_apply_pos_iff_exists_walk_seq`: `(P ^ k) i j > 0` iff there is a
  walk sequence `s : Fin (k + 1) → ι` from `i` to `j` with strictly positive transition product.
* `Papers.«arxiv-2506.13662».isIrreducible_iff_exists_ge_one_pow_pos`: irreducibility of a
  nonnegative real matrix is equivalent to `∀ i j, ∃ k ≥ 1, 0 < (P ^ k) i j`.
* `Papers.«arxiv-2506.13662».isIrreducible_iff_exists_nat_pow_pos_of_mem_rowStochastic` and
  `Papers.«arxiv-2506.13662».isIrreducible_iff_exists_nat_pow_pos_of_isStochasticMatrix`: for a
  row-stochastic matrix on a finite state space, irreducibility is equivalent to
  `∀ i j, ∃ k : ℕ, 0 < (P ^ k) i j`.
* `Papers.«arxiv-2506.13662».mem_ker_sub_one_mulVecLin_iff`: membership in
  `LinearMap.ker (P - 1).mulVecLin` iff `P *ᵥ w = w`.
* `Papers.«arxiv-2506.13662».mem_ker_sub_one_mulVecLin_of_forall_eq`: any constant vector lies in
  `LinearMap.ker (P - 1).mulVecLin` when rows sum to `1`.
* `Papers.«arxiv-2506.13662».eq_of_mulVec_eq_self_of_forall_le_of_pos` and
  `Papers.«arxiv-2506.13662».eq_of_mulVec_eq_self_of_forall_le_of_walk_seq`: propagation of a
  global maximum of a harmonic column vector `P *ᵥ w = w` across single positive transitions and
  positive walks.
* `Papers.«arxiv-2506.13662».mem_ker_sub_one_mulVecLin_iff_forall_eq`,
  `Papers.«arxiv-2506.13662».ker_sub_one_mulVecLin_eq_span_one`,
  `Papers.«arxiv-2506.13662».finrank_ker_sub_one_mulVecLin_eq_one`, and
  `Papers.«arxiv-2506.13662».finrank_ker_sub_one_mulVecLin_of_isEmpty`: Step 1 characterization,
  dimension `1` of `LinearMap.ker (P - 1).mulVecLin` on nonempty finite state spaces, and
  sharpness (`dimension 0` when `IsEmpty ι`).
* `Papers.«arxiv-2506.13662».rank_sub_one_add_one_eq_card`,
  `Papers.«arxiv-2506.13662».rank_sub_one_eq_card_sub_one`,
  `Papers.«arxiv-2506.13662».rank_transpose_sub_one_eq_card_sub_one`,
  `Papers.«arxiv-2506.13662».mem_ker_transpose_sub_one_mulVecLin_iff`,
  `Papers.«arxiv-2506.13662».finrank_ker_transpose_sub_one_mulVecLin_eq_one`: rank `n - 1` of
  `P - 1` and `(P - 1)ᵀ`, kernel characterization, and dimension `1` of
  `LinearMap.ker (P - 1)ᵀ.mulVecLin`.
* `Papers.«arxiv-2506.13662».vecMul_eq_self_iff_transpose_mulVec_eq_self`,
  `Papers.«arxiv-2506.13662».mem_ker_sub_one_vecMulLinear_iff`,
  `Papers.«arxiv-2506.13662».mem_ker_sub_one_vecMulLinear_iff_isStationaryMeasure`,
  `Papers.«arxiv-2506.13662».kerSubOneVecMulLinearEquivKerTranspose`
  (`Papers.«arxiv-2506.13662».kerSubOneVecMulLinearEquivKerTranspose_def`,
  `Papers.«arxiv-2506.13662».kerSubOneVecMulLinearEquivKerTranspose_apply`,
  `Papers.«arxiv-2506.13662».kerSubOneVecMulLinearEquivKerTranspose_symm_apply`),
  `Papers.«arxiv-2506.13662».finrank_ker_sub_one_vecMulLinear_eq_one`, and
  `Papers.«arxiv-2506.13662».finrank_ker_sub_one_vecMulLinear_eq_one_of_isStochasticMatrix`: Step 2
  equivalence and dimension `1` of the space of row vectors satisfying `v ᵥ* P = v`
  (`ProbabilityTheory.IsStationaryMeasure P v`).

## Source correspondence

* Section 2, Hypothesis (3), and Section 3, Step 1 (walk expansion):
  `pow_apply_pos_iff_exists_walk_seq`, `isIrreducible_iff_exists_ge_one_pow_pos`,
  `isIrreducible_iff_exists_nat_pow_pos_of_mem_rowStochastic`,
  `isIrreducible_iff_exists_nat_pow_pos_of_isStochasticMatrix`.
* Section 3, Step 1 (kernel of `P - I` consists of constant column vectors and has dimension `1`):
  `mem_ker_sub_one_mulVecLin_iff`, `mem_ker_sub_one_mulVecLin_of_forall_eq`,
  `eq_of_mulVec_eq_self_of_forall_le_of_pos`, `eq_of_mulVec_eq_self_of_forall_le_of_walk_seq`,
  `mem_ker_sub_one_mulVecLin_iff_forall_eq`, `ker_sub_one_mulVecLin_eq_span_one`,
  `finrank_ker_sub_one_mulVecLin_eq_one`, `finrank_ker_sub_one_mulVecLin_of_isEmpty`.
* Section 3, Step 2 (rank of `P - I` and `(P - I)ᵀ`, and dimension `1` of `{v | vP = v}`):
  `rank_sub_one_add_one_eq_card`, `rank_sub_one_eq_card_sub_one`,
  `rank_transpose_sub_one_eq_card_sub_one`, `mem_ker_transpose_sub_one_mulVecLin_iff`,
  `finrank_ker_transpose_sub_one_mulVecLin_eq_one`,
  `vecMul_eq_self_iff_transpose_mulVec_eq_self`, `mem_ker_sub_one_vecMulLinear_iff`,
  `mem_ker_sub_one_vecMulLinear_iff_isStationaryMeasure`,
  `kerSubOneVecMulLinearEquivKerTranspose`, `finrank_ker_sub_one_vecMulLinear_eq_one`,
  `finrank_ker_sub_one_vecMulLinear_eq_one_of_isStochasticMatrix`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_13662

open Matrix ProbabilityTheory

private lemma mul_pos_iff_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a * b ↔ 0 < a ∧ 0 < b := by
  refine ⟨fun hab ↦ ⟨?_, ?_⟩, fun ⟨ha', hb'⟩ ↦ mul_pos ha' hb'⟩
  · by_contra! h
    rw [le_antisymm h ha, zero_mul] at hab
    exact lt_irrefl 0 hab
  · by_contra! h
    rw [le_antisymm h hb, mul_zero] at hab
    exact lt_irrefl 0 hab

private lemma prod_walk_succ {ι : Type*} {P : Matrix ι ι ℝ} {n : ℕ} (s : Fin (n + 2) → ι) :
    (∏ m : Fin (n + 1), P (s m.castSucc) (s m.succ)) =
      (∏ m : Fin n, P (s m.castSucc.castSucc) (s m.succ.castSucc)) *
        P (s (Fin.last n).castSucc) (s (Fin.last (n + 1))) := by
  rw [Fin.prod_univ_castSucc]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun m _ ↦ ?_) ?_
  · exact congrArg₂ (fun x y ↦ P x y) rfl (congrArg s (Fin.succ_castSucc m))
  · exact congrArg₂ (fun x y ↦ P x y) rfl (congrArg s (Fin.succ_last n))

/-! ### Walk-product characterization of matrix powers and irreducibility -/

/-- For a square matrix `P` on a finite state space `ι` with nonnegative real entries, the
`(i, j)`-entry of `P ^ k` is strictly positive if and only if there exists a state sequence
`s : Fin (k + 1) → ι` from `i` to `j` whose product of consecutive transition entries is strictly
positive. -/
theorem pow_apply_pos_iff_exists_walk_seq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : ∀ i j, 0 ≤ P i j) (k : ℕ) (i j : ι) :
    0 < (P ^ k) i j ↔
      ∃ s : Fin (k + 1) → ι,
        s 0 = i ∧ s (Fin.last k) = j ∧ 0 < ∏ m : Fin k, P (s m.castSucc) (s m.succ) := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Fin.last_zero, Finset.univ_eq_empty, Finset.prod_empty, zero_lt_one,
      and_true]
    refine ⟨fun h ↦ ?_, ?_⟩
    · by_cases hij : i = j
      · exact ⟨fun _ ↦ i, rfl, hij⟩
      · simp [hij] at h
    · rintro ⟨s, rfl, rfl⟩
      simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply,
      Finset.sum_pos_iff_of_nonneg fun l _ ↦ mul_nonneg (pow_apply_nonneg hP n i l) (hP l j)]
    constructor
    · rintro ⟨l, -, hl⟩
      obtain ⟨hpow, hstep⟩ := (mul_pos_iff_of_nonneg (pow_apply_nonneg hP n i l) (hP l j)).mp hl
      obtain ⟨s', hs'0, hs'last, hprod⟩ := (ih i l).mp hpow
      let s : Fin (n + 2) → ι := Fin.lastCases j s'
      refine ⟨s, ?_, Fin.lastCases_last, ?_⟩
      · exact (Fin.lastCases_castSucc (n := n + 1) (0 : Fin (n + 1))).trans hs'0
      · rw [prod_walk_succ s]
        have hinit :
            (∏ m : Fin n, P (s m.castSucc.castSucc) (s m.succ.castSucc)) =
              ∏ m : Fin n, P (s' m.castSucc) (s' m.succ) :=
          Finset.prod_congr rfl fun m _ ↦ congrArg₂ (fun x y ↦ P x y)
            (Fin.lastCases_castSucc m.castSucc) (Fin.lastCases_castSucc m.succ)
        have hlast : P (s (Fin.last n).castSucc) (s (Fin.last (n + 1))) = P l j :=
          congrArg₂ (fun x y ↦ P x y)
            ((Fin.lastCases_castSucc (Fin.last n)).trans hs'last) Fin.lastCases_last
        rw [hinit, hlast]
        exact mul_pos hprod hstep
    · rintro ⟨s, hs0, hslast, hprod⟩
      rw [prod_walk_succ s, hslast] at hprod
      let s' : Fin (n + 1) → ι := fun m ↦ s m.castSucc
      have hinit_nonneg : 0 ≤ ∏ m : Fin n, P (s' m.castSucc) (s' m.succ) :=
        Finset.prod_nonneg fun m _ ↦ hP _ _
      obtain ⟨hprod', hstep⟩ :=
        (mul_pos_iff_of_nonneg hinit_nonneg (hP (s' (Fin.last n)) j)).mp hprod
      have hpow : 0 < (P ^ n) i (s' (Fin.last n)) :=
        (ih i (s' (Fin.last n))).mpr ⟨s', hs0, rfl, hprod'⟩
      exact ⟨s' (Fin.last n), Finset.mem_univ _, mul_pos hpow hstep⟩

/-- A square matrix `P` on a finite state space with nonnegative real entries is irreducible if and
only if for every pair of states `i` and `j` there exists a natural number `k ≥ 1` such that
`0 < (P ^ k) i j`. -/
theorem isIrreducible_iff_exists_ge_one_pow_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : ∀ i j, 0 ≤ P i j) :
    P.IsIrreducible ↔ ∀ i j : ι, ∃ k ≥ 1, 0 < (P ^ k) i j := by
  simpa only [ge_iff_le, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero] using
    isIrreducible_iff_exists_pow_pos hP

/-- For a row-stochastic matrix `P` on a finite state space, irreducibility is equivalent to the
existence, for every pair of states `i` and `j`, of a natural number `k : ℕ` with
`0 < (P ^ k) i j`. -/
theorem isIrreducible_iff_exists_nat_pow_pos_of_mem_rowStochastic {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) :
    P.IsIrreducible ↔ ∀ i j : ι, ∃ k : ℕ, 0 < (P ^ k) i j := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp only [isIrreducible_iff_exists_ge_one_pow_pos hP.1, IsEmpty.forall_iff]
  · rw [isIrreducible_iff_exists_ge_one_pow_pos hP.1]
    refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
    · obtain ⟨k, _, hk⟩ := h i j
      exact ⟨k, hk⟩
    · rcases ne_or_eq i j with hij | rfl
      · obtain ⟨k, hk⟩ := h i j
        rcases eq_or_ne k 0 with rfl | hk0
        · simp [hij] at hk
        · exact ⟨k, Nat.one_le_iff_ne_zero.mpr hk0, hk⟩
      · have hcard : 0 < Fintype.card ι := Fintype.card_pos
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hcard) with hlt | heq
        · obtain ⟨m, hmi⟩ := Fintype.exists_ne_of_one_lt_card hlt i
          obtain ⟨k₁, hk₁⟩ := h i m
          have hk₁0 : k₁ ≠ 0 := by
            rintro rfl
            simp [hmi.symm] at hk₁
          obtain ⟨k₂, hk₂⟩ := h m i
          have hk₂0 : k₂ ≠ 0 := by
            rintro rfl
            simp [hmi] at hk₂
          refine ⟨k₁ + k₂, by omega, ?_⟩
          rw [pow_add, Matrix.mul_apply]
          exact (Finset.sum_pos_iff_of_nonneg fun x _ ↦
            mul_nonneg (pow_apply_nonneg hP.1 k₁ i x) (pow_apply_nonneg hP.1 k₂ x i)).mpr
            ⟨m, Finset.mem_univ m, mul_pos hk₁ hk₂⟩
        · refine ⟨1, le_rfl, ?_⟩
          have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp heq.symm.le
          have hsum := sum_row_of_mem_rowStochastic hP i
          rw [Fintype.sum_subsingleton _ i] at hsum
          simp [pow_one, hsum]

/-- For a row-stochastic matrix `P` in the sense of `ProbabilityTheory.IsStochasticMatrix`,
irreducibility is equivalent to the existence, for every pair of states `i` and `j`, of a natural
number `k : ℕ` with `0 < (P ^ k) i j`. -/
theorem isIrreducible_iff_exists_nat_pow_pos_of_isStochasticMatrix {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : IsStochasticMatrix P) :
    P.IsIrreducible ↔ ∀ i j : ι, ∃ k : ℕ, 0 < (P ^ k) i j :=
  isIrreducible_iff_exists_nat_pow_pos_of_mem_rowStochastic
    ((isStochasticMatrix_iff_mem_rowStochastic P).mp hP)

/-! ### Step 1: Kernel of `P - 1` on column vectors -/

/-- A column vector `w` lies in the kernel of `(P - 1).mulVecLin` if and only if `P *ᵥ w = w`. -/
theorem mem_ker_sub_one_mulVecLin_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {w : ι → ℝ} :
    w ∈ LinearMap.ker (P - 1).mulVecLin ↔ P *ᵥ w = w := by
  rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]

/-- If every row of `P` sums to `1`, then any column vector with all entries equal belongs to
`LinearMap.ker (P - 1).mulVecLin`. -/
theorem mem_ker_sub_one_mulVecLin_of_forall_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hrow : ∀ i, ∑ j, P i j = 1) {w : ι → ℝ} (hw : ∀ i j, w i = w j) :
    w ∈ LinearMap.ker (P - 1).mulVecLin := by
  rw [mem_ker_sub_one_mulVecLin_iff]
  ext i
  calc
    (P *ᵥ w) i = ∑ j, P i j * w j := rfl
    _ = ∑ j, P i j * w i := Finset.sum_congr rfl fun j _ ↦ by rw [hw j i]
    _ = (∑ j, P i j) * w i := (Finset.sum_mul Finset.univ (P i) (w i)).symm
    _ = w i := by rw [hrow i, one_mul]

/-- If `P` is row-stochastic, `P *ᵥ w = w`, `w` attains its maximum at `i₀`, and `0 < P i₀ i₁`,
then `w i₁ = w i₀`. -/
theorem eq_of_mulVec_eq_self_of_forall_le_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) {w : ι → ℝ} (hw : P *ᵥ w = w) {i₀ i₁ : ι}
    (hmax : ∀ l, w l ≤ w i₀) (hpos : 0 < P i₀ i₁) :
    w i₁ = w i₀ := by
  by_contra hne
  have hlt : w i₁ < w i₀ := lt_of_le_of_ne (hmax i₁) hne
  have hstrict : w i₀ < w i₀ :=
    calc
      w i₀ = (P *ᵥ w) i₀ := (congr_fun hw i₀).symm
      _ = ∑ l, P i₀ l * w l := rfl
      _ = P i₀ i₁ * w i₁ + ∑ l ∈ Finset.univ.erase i₁, P i₀ l * w l :=
        (Finset.add_sum_erase Finset.univ (fun l ↦ P i₀ l * w l) (Finset.mem_univ i₁)).symm
      _ < P i₀ i₁ * w i₀ + ∑ l ∈ Finset.univ.erase i₁, P i₀ l * w l :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt hpos) le_rfl
      _ ≤ P i₀ i₁ * w i₀ + ∑ l ∈ Finset.univ.erase i₁, P i₀ l * w i₀ :=
        add_le_add le_rfl (Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_left (hmax l) (nonneg_of_mem_rowStochastic hP))
      _ = (P i₀ i₁ + ∑ l ∈ Finset.univ.erase i₁, P i₀ l) * w i₀ := by
        rw [← Finset.sum_mul, add_mul]
      _ = (∑ l, P i₀ l) * w i₀ := by
        rw [Finset.add_sum_erase Finset.univ (P i₀) (Finset.mem_univ i₁)]
      _ = w i₀ := by rw [sum_row_of_mem_rowStochastic hP i₀, one_mul]
  exact lt_irrefl (w i₀) hstrict

/-- If `P` is row-stochastic, `P *ᵥ w = w`, and `s : Fin (k + 1) → ι` is a walk starting at a
maximizer `s 0` of `w` with strictly positive transition product, then
`w (s (Fin.last k)) = w (s 0)`. -/
theorem eq_of_mulVec_eq_self_of_forall_le_of_walk_seq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) {w : ι → ℝ} (hw : P *ᵥ w = w) {k : ℕ}
    {s : Fin (k + 1) → ι} (hmax : ∀ l, w l ≤ w (s 0))
    (hprod : 0 < ∏ m : Fin k, P (s m.castSucc) (s m.succ)) :
    w (s (Fin.last k)) = w (s 0) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [prod_walk_succ s] at hprod
    let s' : Fin (n + 1) → ι := fun m ↦ s m.castSucc
    have hinit_nonneg : 0 ≤ ∏ m : Fin n, P (s' m.castSucc) (s' m.succ) :=
      Finset.prod_nonneg fun m _ ↦ nonneg_of_mem_rowStochastic hP
    obtain ⟨hprod_init, hpos_last⟩ :=
      (mul_pos_iff_of_nonneg hinit_nonneg (nonneg_of_mem_rowStochastic hP)).mp hprod
    have hpenult : w (s' (Fin.last n)) = w (s 0) := ih hmax hprod_init
    have hmax' : ∀ l, w l ≤ w (s (Fin.last n).castSucc) := fun l ↦ by
      simpa only [s', hpenult] using hmax l
    exact (eq_of_mulVec_eq_self_of_forall_le_of_pos hP hw hmax' hpos_last).trans hpenult

/-- For an irreducible row-stochastic matrix `P`, a column vector `w` belongs to
`LinearMap.ker (P - 1).mulVecLin` if and only if all entries of `w` are equal. -/
theorem mem_ker_sub_one_mulVecLin_iff_forall_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) {w : ι → ℝ} :
    w ∈ LinearMap.ker (P - 1).mulVecLin ↔ ∀ i j : ι, w i = w j := by
  refine ⟨fun hw i j ↦ ?_,
    mem_ker_sub_one_mulVecLin_of_forall_eq (sum_row_of_mem_rowStochastic hP)⟩
  rw [mem_ker_sub_one_mulVecLin_iff] at hw
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ w ⟨i, Finset.mem_univ i⟩
  have hmax : ∀ l, w l ≤ w i₀ := fun l ↦ hi₀ l (Finset.mem_univ l)
  have heq : ∀ x : ι, w x = w i₀ := fun x ↦ by
    obtain ⟨k, -, hk⟩ := (isIrreducible_iff_exists_ge_one_pow_pos hP.1).mp hirr i₀ x
    obtain ⟨s, hs0, hslast, hprod⟩ := (pow_apply_pos_iff_exists_walk_seq hP.1 k i₀ x).mp hk
    have hmax_s : ∀ l, w l ≤ w (s 0) := by simpa only [hs0] using hmax
    simpa only [hslast, hs0] using
      eq_of_mulVec_eq_self_of_forall_le_of_walk_seq hP hw hmax_s hprod
  exact (heq i).trans (heq j).symm

/-- For an irreducible row-stochastic matrix `P` on a nonempty finite state space, the kernel of
`(P - 1).mulVecLin` is the `ℝ`-span of the all-ones vector `1`. -/
theorem ker_sub_one_mulVecLin_eq_span_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) :
    LinearMap.ker (P - 1).mulVecLin = Submodule.span ℝ {(1 : ι → ℝ)} := by
  ext w
  rw [mem_ker_sub_one_mulVecLin_iff_forall_eq hP hirr, Submodule.mem_span_singleton]
  refine ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨w i₀, funext fun i ↦ by simp [hw i i₀]⟩
  · rintro ⟨c, rfl⟩ i j
    simp

/-- For an irreducible row-stochastic matrix `P` on a nonempty finite state space, the kernel of
`(P - 1).mulVecLin` is one-dimensional. -/
theorem finrank_ker_sub_one_mulVecLin_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) :
    Module.finrank ℝ (LinearMap.ker (P - 1).mulVecLin) = 1 := by
  rw [ker_sub_one_mulVecLin_eq_span_one hP hirr]
  exact finrank_span_singleton (one_ne_zero : (1 : ι → ℝ) ≠ 0)

/-- When the finite state space `ι` is empty, `LinearMap.ker (P - 1).mulVecLin` has dimension
`0`, showing that `[Nonempty ι]` is sharp in Step 1 and Step 2. -/
theorem finrank_ker_sub_one_mulVecLin_of_isEmpty {ι : Type*} [Fintype ι] [DecidableEq ι]
    [IsEmpty ι] (P : Matrix ι ι ℝ) :
    Module.finrank ℝ (LinearMap.ker (P - 1).mulVecLin) = 0 :=
  Module.finrank_zero_of_subsingleton

/-! ### Step 2: Rank of `P - 1`, transpose rank, and row-vector stationary space -/

/-- For an irreducible row-stochastic matrix `P` on a nonempty finite state space `ι`,
`(P - 1).rank + 1 = Fintype.card ι`. -/
theorem rank_sub_one_add_one_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) :
    (P - 1).rank + 1 = Fintype.card ι := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (P - 1).mulVecLin
  rw [Module.finrank_pi ℝ, finrank_ker_sub_one_mulVecLin_eq_one hP hirr] at hrn
  exact hrn

/-- For an irreducible row-stochastic matrix `P` on a nonempty finite state space `ι`, the matrix
`P - 1` has rank `Fintype.card ι - 1`. -/
theorem rank_sub_one_eq_card_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) :
    (P - 1).rank = Fintype.card ι - 1 := by
  have h := rank_sub_one_add_one_eq_card hP hirr
  omega

/-- For an irreducible row-stochastic matrix `P` on a nonempty finite state space `ι`, the
transpose `(P - 1)ᵀ` has rank `Fintype.card ι - 1`. -/
theorem rank_transpose_sub_one_eq_card_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) :
    (P - 1)ᵀ.rank = Fintype.card ι - 1 := by
  rw [Matrix.rank_transpose, rank_sub_one_eq_card_sub_one hP hirr]

/-- A column vector `v` lies in the kernel of `(P - 1)ᵀ.mulVecLin` if and only if
`Pᵀ *ᵥ v = v`. -/
theorem mem_ker_transpose_sub_one_mulVecLin_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {v : ι → ℝ} :
    v ∈ LinearMap.ker (P - 1)ᵀ.mulVecLin ↔ Pᵀ *ᵥ v = v := by
  rw [transpose_sub, transpose_one, mem_ker_sub_one_mulVecLin_iff]

/-- For an irreducible row-stochastic matrix `P` on a nonempty finite state space `ι`, the kernel
of `(P - 1)ᵀ.mulVecLin` is one-dimensional. -/
theorem finrank_ker_transpose_sub_one_mulVecLin_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) :
    Module.finrank ℝ (LinearMap.ker (P - 1)ᵀ.mulVecLin) = 1 := by
  have hrn : (P - 1)ᵀ.rank + Module.finrank ℝ (LinearMap.ker (P - 1)ᵀ.mulVecLin) =
      Fintype.card ι := by
    have h := LinearMap.finrank_range_add_finrank_ker (P - 1)ᵀ.mulVecLin
    rw [Module.finrank_pi ℝ] at h
    exact h
  have hrank := rank_transpose_sub_one_eq_card_sub_one hP hirr
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  omega

/-- A row vector `v` satisfies `v ᵥ* P = v` if and only if `Pᵀ *ᵥ v = v`. -/
theorem vecMul_eq_self_iff_transpose_mulVec_eq_self {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} {v : ι → ℝ} :
    v ᵥ* P = v ↔ Pᵀ *ᵥ v = v := by
  rw [mulVec_transpose]

/-- A row vector `v` belongs to `LinearMap.ker (P - 1).vecMulLinear` if and only if `v ᵥ* P = v`. -/
theorem mem_ker_sub_one_vecMulLinear_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {v : ι → ℝ} :
    v ∈ LinearMap.ker (P - 1).vecMulLinear ↔ v ᵥ* P = v := by
  rw [LinearMap.mem_ker, vecMulLinear_apply, vecMul_sub, vecMul_one, sub_eq_zero]

/-- A row vector `v` belongs to `LinearMap.ker (P - 1).vecMulLinear` if and only if `v` is a
stationary measure for `P` in the sense of `ProbabilityTheory.IsStationaryMeasure`. -/
theorem mem_ker_sub_one_vecMulLinear_iff_isStationaryMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Matrix ι ι ℝ} {v : ι → ℝ} :
    v ∈ LinearMap.ker (P - 1).vecMulLinear ↔ IsStationaryMeasure P v := by
  rw [mem_ker_sub_one_vecMulLinear_iff, isStationaryMeasure_iff]

/-- Linear equivalence between the space `LinearMap.ker (P - 1).vecMulLinear` of row vectors
satisfying `v ᵥ* P = v` and the column-vector kernel `LinearMap.ker (P - 1)ᵀ.mulVecLin`. -/
@[expose] def kerSubOneVecMulLinearEquivKerTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) :
    LinearMap.ker (P - 1).vecMulLinear ≃ₗ[ℝ] LinearMap.ker (P - 1)ᵀ.mulVecLin where
  toFun v := ⟨v.1, by
    rw [transpose_sub, transpose_one, mem_ker_sub_one_mulVecLin_iff,
      ← vecMul_eq_self_iff_transpose_mulVec_eq_self]
    exact mem_ker_sub_one_vecMulLinear_iff.mp v.2⟩
  invFun := fun ⟨w, hw⟩ ↦ ⟨w, by
    rw [transpose_sub, transpose_one, mem_ker_sub_one_mulVecLin_iff,
      ← vecMul_eq_self_iff_transpose_mulVec_eq_self] at hw
    exact mem_ker_sub_one_vecMulLinear_iff.mpr hw⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation formula for `kerSubOneVecMulLinearEquivKerTranspose` on subtype elements. -/
theorem kerSubOneVecMulLinearEquivKerTranspose_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (v : LinearMap.ker (P - 1).vecMulLinear) :
    kerSubOneVecMulLinearEquivKerTranspose P v =
      ⟨v.1, by
        rw [transpose_sub, transpose_one, mem_ker_sub_one_mulVecLin_iff,
          ← vecMul_eq_self_iff_transpose_mulVec_eq_self]
        exact mem_ker_sub_one_vecMulLinear_iff.mp v.2⟩ :=
  rfl

/-- Applying `kerSubOneVecMulLinearEquivKerTranspose` preserves the underlying vector. -/
@[simp, grind =]
theorem kerSubOneVecMulLinearEquivKerTranspose_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (v : LinearMap.ker (P - 1).vecMulLinear) :
    (kerSubOneVecMulLinearEquivKerTranspose P v : ι → ℝ) = v :=
  rfl

/-- Applying `(kerSubOneVecMulLinearEquivKerTranspose P).symm` preserves the underlying vector. -/
@[simp, grind =]
theorem kerSubOneVecMulLinearEquivKerTranspose_symm_apply {ι : Type*} [Fintype ι]
    [DecidableEq ι] (P : Matrix ι ι ℝ) (v : LinearMap.ker (P - 1)ᵀ.mulVecLin) :
    ((kerSubOneVecMulLinearEquivKerTranspose P).symm v : ι → ℝ) = v :=
  rfl

/-- For an irreducible row-stochastic matrix `P` on a nonempty finite state space `ι`, the space
`LinearMap.ker (P - 1).vecMulLinear` of row vectors `v` satisfying `v ᵥ* P = v` is
one-dimensional. -/
theorem finrank_ker_sub_one_vecMulLinear_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) :
    Module.finrank ℝ (LinearMap.ker (P - 1).vecMulLinear) = 1 := by
  rw [(kerSubOneVecMulLinearEquivKerTranspose P).finrank_eq,
    finrank_ker_transpose_sub_one_mulVecLin_eq_one hP hirr]

/-- For an irreducible matrix `P` satisfying `ProbabilityTheory.IsStochasticMatrix P` on a
nonempty finite state space `ι`, the space `LinearMap.ker (P - 1).vecMulLinear` of stationary row
vectors is one-dimensional. -/
theorem finrank_ker_sub_one_vecMulLinear_eq_one_of_isStochasticMatrix {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {P : Matrix ι ι ℝ} (hP : IsStochasticMatrix P)
    (hirr : P.IsIrreducible) :
    Module.finrank ℝ (LinearMap.ker (P - 1).vecMulLinear) = 1 :=
  finrank_ker_sub_one_vecMulLinear_eq_one ((isStochasticMatrix_iff_mem_rowStochastic P).mp hP) hirr

end Papers.arxiv_2506_13662
