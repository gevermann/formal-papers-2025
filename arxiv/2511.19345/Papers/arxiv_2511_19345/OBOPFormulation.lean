module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan A. Aledo, Concepción Domínguez, Juan
   de Dios Jaime-Alcántara, Mercedes Landete, "An optimization-based approach to ranking
   aggregation with weak order outputs", arXiv:2511.19345, https://arxiv.org/abs/2511.19345.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19345.BucketOrder
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Optimal Bucket Order Problem and Exact MILP Formulation

This module formalizes bucket matrices, input pair order matrices (including empirical voter
proportion matrices from incomplete strict rankings), the `L₁` matrix distance `D(B, C)` of the
Optimal Bucket Order Problem (`Sec:OBOP`), the pairwise reduction of Proposition 1
(`eq:objetivo_valor_absoluto_red`), the exact mixed-integer linear programming formulation
(`mod:OBOP`), the scaling invariance of Remark 1, the exact affine-linearization of `D(B, C)` on
binary feasible weak orders, and the lazy-constraint branch-and-cut exactness of §5.1.

## Main declarations

* `Papers.arxiv_2511_19345.BucketOrder.bucketMatrix`,
  `Papers.arxiv_2511_19345.weakOrderBucketMatrix`: `{0, 1/2, 1}` bucket matrices.
* `Papers.arxiv_2511_19345.IsPairOrderMatrix`,
  `Papers.arxiv_2511_19345.pairwiseCountMatrix`,
  `Papers.arxiv_2511_19345.empiricalPairOrderMatrix`: input pair order matrices and empirical
  voter proportion construction.
* `Papers.arxiv_2511_19345.obopDist`,
  `Papers.arxiv_2511_19345.obopObjectiveUpperSum`,
  `Papers.arxiv_2511_19345.obopDist_eq_obopObjectiveUpperSum`: `D(B, C)` and Proposition 1.
* `Papers.arxiv_2511_19345.obopLinearForm`,
  `Papers.arxiv_2511_19345.obopDist_eq_obopLinearForm`: exact affine-linearization on binary
  weak-order matrices.
* `Papers.arxiv_2511_19345.IsOBOPMILPFeasible`,
  `Papers.arxiv_2511_19345.obopMILPObj`,
  `Papers.arxiv_2511_19345.isOBOPMILPOptimal_iff`: exactness of MILP `mod:OBOP` and Remark 1.
* `Papers.arxiv_2511_19345.IsLazyOBOPFeasible`,
  `Papers.arxiv_2511_19345.lazy_branch_and_cut_certifies_optimal`: §5.1 lazy-constraint exactness.

## Source correspondence

* `arXiv:2511.19345`, `main.tex` §3 (`\label{Sec:OBOP}`, Proposition 1
  `\label{eq:objetivo_valor_absoluto_red}`, model `\label{mod:OBOP}`, Remark 1 L456–458).
* `arXiv:2511.19345`, `main.tex` §5.1 (L982) and §5.2 (`\label{subsec:testing_obop_variants}`,
  L1090–1098).

## Formalization Notes

None in the sections covered by this module.
-/

namespace Papers.arxiv_2511_19345

open scoped BigOperators Finset

public section

/-! ### Bucket matrices, pair order matrices, and empirical voter matrices -/

/-- Bucket matrix `B = (b_{rs})` of a bucket order, taking values `1` when `r` precedes `s`,
`1 / 2` when `r` and `s` are tied, and `0` when `s` precedes `r`. -/
noncomputable def BucketOrder.bucketMatrix {n : ℕ} (B : BucketOrder n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r s ↦
    if B.bucketIdx r < B.bucketIdx s then 1
    else if B.bucketIdx r = B.bucketIdx s then 1 / 2
    else 0

@[simp]
theorem BucketOrder.bucketMatrix_apply {n : ℕ} (B : BucketOrder n) (r s : Fin n) :
    B.bucketMatrix r s =
      if B.bucketIdx r < B.bucketIdx s then 1
      else if B.bucketIdx r = B.bucketIdx s then 1 / 2
      else 0 := by rfl

theorem BucketOrder.bucketMatrix_diag {n : ℕ} (B : BucketOrder n) (r : Fin n) :
    B.bucketMatrix r r = 1 / 2 := by
  simp

theorem BucketOrder.bucketMatrix_add_symm {n : ℕ} (B : BucketOrder n) (r s : Fin n) :
    B.bucketMatrix r s + B.bucketMatrix s r = 1 := by
  simp only [bucketMatrix_apply]
  rcases lt_trichotomy (B.bucketIdx r) (B.bucketIdx s) with hlt | heq | hgt
  · have hnotlt : ¬ B.bucketIdx s < B.bucketIdx r := not_lt.2 hlt.le
    have hne : B.bucketIdx s ≠ B.bucketIdx r := hlt.ne'
    simp [hlt, hnotlt, hne]
  · simp [heq]; ring
  · have hnotlt : ¬ B.bucketIdx r < B.bucketIdx s := not_lt.2 hgt.le
    have hne : B.bucketIdx r ≠ B.bucketIdx s := hgt.ne'
    simp [hgt, hnotlt, hne]

/-- Direct bucket matrix read off a precedence-or-tie matrix `x`, setting `1 / 2` on the diagonal,
`1` if `x r s = 1 ∧ x s r = 0`, `1 / 2` if `x r s = 1 ∧ x s r = 1`, and `0` otherwise. -/
noncomputable def weakOrderBucketMatrix {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r s ↦
    if r = s then 1 / 2
    else if x r s = 1 ∧ x s r = 0 then 1
    else if x r s = 1 ∧ x s r = 1 then 1 / 2
    else 0

theorem weakOrderBucketMatrix_def {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) (r s : Fin n) :
    weakOrderBucketMatrix x r s =
      if r = s then 1 / 2
      else if x r s = 1 ∧ x s r = 0 then 1
      else if x r s = 1 ∧ x s r = 1 then 1 / 2
      else 0 := by rfl

@[simp]
theorem weakOrderBucketMatrix_diag {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) (r : Fin n) :
    weakOrderBucketMatrix x r r = 1 / 2 := by
  simp [weakOrderBucketMatrix_def]

/-- On any feasible weak-order matrix `x`, `weakOrderBucketMatrix x` coincides with the bucket
matrix of `BucketOrder.ofWeakOrderFeasible hx`. -/
@[simp]
theorem BucketOrder.bucketMatrix_ofWeakOrderFeasible {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsWeakOrderFeasible x) :
    (BucketOrder.ofWeakOrderFeasible hx).bucketMatrix = weakOrderBucketMatrix x := by
  ext r s
  by_cases hrs : r = s
  · subst hrs; simp
  · rw [bucketMatrix_apply, weakOrderBucketMatrix_def]
    simp only [hrs, ↓reduceIte]
    have hlt_iff := bucketIdx_ofWeakOrderFeasible_lt_iff hx r s
    have heq_iff := bucketIdx_ofWeakOrderFeasible_eq_iff hx r s
    rw [weakOrderRel_of_ne_iff hrs, weakOrderRel_of_ne_iff (Ne.symm hrs)] at hlt_iff heq_iff
    rcases hx.trichotomy hrs with ⟨h1, h0⟩ | ⟨h1, h1'⟩ | ⟨h0, h1⟩
    · have hlt : (BucketOrder.ofWeakOrderFeasible hx).bucketIdx r <
          (BucketOrder.ofWeakOrderFeasible hx).bucketIdx s :=
        hlt_iff.2 ⟨h1, by simp [h0]⟩
      simp [hlt, h1, h0]
    · have heq : (BucketOrder.ofWeakOrderFeasible hx).bucketIdx r =
          (BucketOrder.ofWeakOrderFeasible hx).bucketIdx s :=
        heq_iff.2 ⟨h1, h1'⟩
      simp [heq, h1, h1']
    · have hnotlt : ¬ (BucketOrder.ofWeakOrderFeasible hx).bucketIdx r <
          (BucketOrder.ofWeakOrderFeasible hx).bucketIdx s := by
        rw [hlt_iff]; simp [h0]
      have hne : (BucketOrder.ofWeakOrderFeasible hx).bucketIdx r ≠
          (BucketOrder.ofWeakOrderFeasible hx).bucketIdx s := by
        rw [Ne, heq_iff]; simp [h0]
      simp [hnotlt, hne, h0]

@[simp]
theorem BucketOrder.weakOrderBucketMatrix_toWeakOrderMatrix {n : ℕ} (B : BucketOrder n) :
    weakOrderBucketMatrix B.toWeakOrderMatrix = B.bucketMatrix := by
  rw [← BucketOrder.bucketMatrix_ofWeakOrderFeasible B.isWeakOrderFeasible_toWeakOrderMatrix,
    BucketOrder.ofWeakOrderFeasible_toWeakOrderMatrix]

/-- Input pair order matrix predicate: `c_{rr} = 1 / 2`, `0 ≤ c_{rs} ≤ 1`, and `c_{rs} + c_{sr} = 1`
for all `r ≠ s`. -/
def IsPairOrderMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ r : Fin n, C r r = 1 / 2) ∧
    (∀ r s : Fin n, 0 ≤ C r s ∧ C r s ≤ 1) ∧
    (∀ r s : Fin n, r ≠ s → C r s + C s r = 1)

theorem isPairOrderMatrix_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    IsPairOrderMatrix C =
      ((∀ r : Fin n, C r r = 1 / 2) ∧
        (∀ r s : Fin n, 0 ≤ C r s ∧ C r s ≤ 1) ∧
        (∀ r s : Fin n, r ≠ s → C r s + C s r = 1)) := by rfl

@[simp]
theorem isPairOrderMatrix_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} :
    IsPairOrderMatrix C ↔
      (∀ r : Fin n, C r r = 1 / 2) ∧
        (∀ r s : Fin n, 0 ≤ C r s ∧ C r s ≤ 1) ∧
        (∀ r s : Fin n, r ≠ s → C r s + C s r = 1) := Iff.rfl

theorem IsPairOrderMatrix.diag {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsPairOrderMatrix C) (r : Fin n) : C r r = 1 / 2 := hC.1 r

theorem IsPairOrderMatrix.nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsPairOrderMatrix C) (r s : Fin n) : 0 ≤ C r s := (hC.2.1 r s).1

theorem IsPairOrderMatrix.le_one {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsPairOrderMatrix C) (r s : Fin n) : C r s ≤ 1 := (hC.2.1 r s).2

/-- Reciprocal sum `C r s + C s r = 1` holds for all `(r, s)` in a pair order matrix. -/
theorem IsPairOrderMatrix.add_symm {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsPairOrderMatrix C) (r s : Fin n) : C r s + C s r = 1 := by
  by_cases hrs : r = s
  · subst hrs; rw [hC.diag r]; ring
  · exact hC.2.2 r s hrs

/-- Every bucket matrix is a pair order matrix. -/
theorem BucketOrder.isPairOrderMatrix_bucketMatrix {n : ℕ} (B : BucketOrder n) :
    IsPairOrderMatrix B.bucketMatrix := by
  refine ⟨B.bucketMatrix_diag, ?_, fun r s _ ↦ B.bucketMatrix_add_symm r s⟩
  intro r s
  simp only [bucketMatrix_apply]
  split_ifs <;> constructor <;> norm_num

/-- Not every pair order matrix is a bucket matrix: a 3-item Condorcet cycle has off-diagonal
entries in `{0, 1}` and satisfies `IsPairOrderMatrix` while violating transitivity. -/
theorem exists_isPairOrderMatrix_not_bucketMatrix :
    ∃ C : Matrix (Fin 3) (Fin 3) ℝ,
      IsPairOrderMatrix C ∧ ∀ B : BucketOrder 3, B.bucketMatrix ≠ C := by
  let C : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun r s ↦
      if r = s then 1 / 2
      else if (r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 2) ∨ (r = 2 ∧ s = 0) then 1
      else 0
  refine ⟨C, ?_, ?_⟩
  · refine ⟨fun r ↦ by simp [C], fun r s ↦ ?_, fun r s hrs ↦ ?_⟩
    · dsimp [C]; split_ifs <;> constructor <;> norm_num
    · fin_cases r <;> fin_cases s <;> simp_all [C]
  · intro B hBC
    have h01 : B.bucketMatrix 0 1 = 1 := by rw [hBC]; norm_num [C]
    have h12 : B.bucketMatrix 1 2 = 1 := by rw [hBC]; norm_num [C]
    have h20 : B.bucketMatrix 2 0 = 1 := by rw [hBC]; norm_num [C]
    have hlt01 : B.bucketIdx 0 < B.bucketIdx 1 := by
      rw [BucketOrder.bucketMatrix_apply] at h01
      split_ifs at h01 with h1 h2 <;> norm_num at h01
      exact h1
    have hlt12 : B.bucketIdx 1 < B.bucketIdx 2 := by
      rw [BucketOrder.bucketMatrix_apply] at h12
      split_ifs at h12 with h1 h2 <;> norm_num at h12
      exact h1
    have hlt20 : B.bucketIdx 2 < B.bucketIdx 0 := by
      rw [BucketOrder.bucketMatrix_apply] at h20
      split_ifs at h20 with h1 h2 <;> norm_num at h20
      exact h1
    exact lt_irrefl _ ((hlt01.trans hlt12).trans hlt20)

/-- Pairwise comparison count matrix `A = (a_{rs})` from `m` voter preference relations `P v`,
where `a_{rs}` counts voters ranking item `r` strictly ahead of item `s`. -/
noncomputable def pairwiseCountMatrix {n m : ℕ} (P : Fin m → Fin n → Fin n → Prop) :
    Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun r s ↦ by
    classical
    exact #(Finset.univ.filter fun v : Fin m ↦ P v r s)

theorem pairwiseCountMatrix_diag_eq_zero {n m : ℕ} (P : Fin m → Fin n → Fin n → Prop)
    [∀ v, Std.Irrefl (P v)] (r : Fin n) :
    pairwiseCountMatrix P r r = 0 := by
  classical
  simp [pairwiseCountMatrix, irrefl_of (P _)]

/-- Empirical pair order matrix `C` constructed from pairwise strict-preference voter counts
`A : Matrix (Fin n) (Fin n) ℕ`, setting `a_{rs} / (a_{rs} + a_{sr})` when `a_{rs} + a_{sr} ≠ 0`
and `1 / 2` otherwise. -/
noncomputable def empiricalPairOrderMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r s ↦
    if A r s + A s r = 0 then 1 / 2
    else (A r s : ℝ) / ((A r s : ℝ) + (A s r : ℝ))

theorem empiricalPairOrderMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (r s : Fin n) :
    empiricalPairOrderMatrix A r s =
      if A r s + A s r = 0 then 1 / 2
      else (A r s : ℝ) / ((A r s : ℝ) + (A s r : ℝ)) := by rfl

/-- When no voter ranks an item strictly ahead of itself (`∀ r, A r r = 0`), the empirical
pairwise proportion matrix is a valid pair order matrix. -/
theorem isPairOrderMatrix_empiricalPairOrderMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (hdiag : ∀ r : Fin n, A r r = 0) :
    IsPairOrderMatrix (empiricalPairOrderMatrix A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    simp [empiricalPairOrderMatrix_def, hdiag r]
  · intro r s
    rw [empiricalPairOrderMatrix_def]
    split_ifs with h0
    · constructor <;> norm_num
    · have hpos : (0 : ℝ) < (A r s : ℝ) + (A s r : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero h0
      have hnum_nonneg : (0 : ℝ) ≤ (A r s : ℝ) := Nat.cast_nonneg _
      have hnum_le : (A r s : ℝ) ≤ (A r s : ℝ) + (A s r : ℝ) := by
        have : (0 : ℝ) ≤ (A s r : ℝ) := Nat.cast_nonneg _
        linarith
      exact ⟨div_nonneg hnum_nonneg hpos.le, (div_le_one hpos).2 hnum_le⟩
  · intro r s _
    rw [empiricalPairOrderMatrix_def, empiricalPairOrderMatrix_def, Nat.add_comm (A s r) (A r s)]
    split_ifs with h0
    · ring
    · have hne : ((A r s : ℝ) + (A s r : ℝ)) ≠ 0 := by
        exact_mod_cast h0
      rw [add_comm (A s r : ℝ) (A r s : ℝ), ← add_div, div_self hne]

/-- Every profile of irreflexive (e.g. strict partial) voter rankings induces a valid empirical
pair order matrix. -/
theorem isPairOrderMatrix_empiricalPairOrderMatrix_pairwiseCount {n m : ℕ}
    (P : Fin m → Fin n → Fin n → Prop) [∀ v, Std.Irrefl (P v)] :
    IsPairOrderMatrix (empiricalPairOrderMatrix (pairwiseCountMatrix P)) :=
  isPairOrderMatrix_empiricalPairOrderMatrix (pairwiseCountMatrix P)
    (pairwiseCountMatrix_diag_eq_zero P)

/-! ### OBOP distance and Proposition 1 -/

/-- Objective distance `D(B, C) = ∑_r ∑_s |B_{rs} - C_{rs}|` of the Optimal Bucket Order Problem. -/
def obopDist {n : ℕ} (B C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ r : Fin n, ∑ s : Fin n, |B r s - C r s|

theorem obopDist_def {n : ℕ} (B C : Matrix (Fin n) (Fin n) ℝ) :
    obopDist B C = ∑ r : Fin n, ∑ s : Fin n, |B r s - C r s| := by rfl

theorem obopDist_nonneg {n : ℕ} (B C : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ obopDist B C :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp]
theorem obopDist_self {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : obopDist B B = 0 := by
  simp [obopDist_def]

theorem obopDist_comm {n : ℕ} (B C : Matrix (Fin n) (Fin n) ℝ) :
    obopDist B C = obopDist C B := by
  simp only [obopDist_def, abs_sub_comm]

/-- First identity of Proposition 1: for any feasible weak-order matrix `x` and `r ≠ s`,
the induced bucket matrix entry satisfies `b_{rs} = (x_{rs} - x_{sr} + 1) / 2`. -/
theorem weakOrderBucketMatrix_eq_half_sub_add_one {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsWeakOrderFeasible x) {r s : Fin n} (hrs : r ≠ s) :
    weakOrderBucketMatrix x r s = (x r s - x s r + 1) / 2 := by
  rw [weakOrderBucketMatrix_def]
  simp only [hrs, ↓reduceIte]
  rcases hx.trichotomy hrs with ⟨h1, h0⟩ | ⟨h1, h1'⟩ | ⟨h0, h1⟩
  · simp [h1, h0]
  · simp [h1, h1']
  · simp [h0, h1]

/-- Bucket-order specialization of Proposition 1's entrywise formula: for `r ≠ s`,
`B.bucketMatrix r s = (B.toWeakOrderMatrix r s - B.toWeakOrderMatrix s r + 1) / 2`. -/
theorem BucketOrder.bucketMatrix_eq_half_sub_add_one {n : ℕ} (B : BucketOrder n) {r s : Fin n}
    (hrs : r ≠ s) :
    B.bucketMatrix r s = (B.toWeakOrderMatrix r s - B.toWeakOrderMatrix s r + 1) / 2 := by
  rw [← B.weakOrderBucketMatrix_toWeakOrderMatrix]
  exact weakOrderBucketMatrix_eq_half_sub_add_one B.isWeakOrderFeasible_toWeakOrderMatrix hrs

/-- Reduced upper-triangular OBOP objective `2 ∑_{r < s} |(x_{rs} - x_{sr} + 1) / 2 - c_{rs}|`. -/
noncomputable def obopObjectiveUpperSum {n : ℕ} (C x : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  2 * ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·), |(x r s - x s r + 1) / 2 - C r s|

theorem obopObjectiveUpperSum_def {n : ℕ} (C x : Matrix (Fin n) (Fin n) ℝ) :
    obopObjectiveUpperSum C x =
      2 * ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·), |(x r s - x s r + 1) / 2 - C r s| := by
  rfl

private lemma double_sum_symm_offDiag {n : ℕ} (g : Fin n → Fin n → ℝ)
    (hdiag : ∀ r : Fin n, g r r = 0) (hsym : ∀ r s : Fin n, r ≠ s → g s r = g r s) :
    (∑ r : Fin n, ∑ s : Fin n, g r s) =
      2 * ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·), g r s := by
  have hsplit : ∀ r : Fin n,
      (∑ s : Fin n, g r s) =
        (∑ s ∈ Finset.univ.filter (r < ·), g r s) +
          (∑ s ∈ Finset.univ.filter (· < r), g r s) := by
    intro r
    have hdisj : Disjoint (Finset.univ.filter (r < ·)) (Finset.univ.filter (· < r)) := by
      rw [Finset.disjoint_filter]
      exact fun _ _ h1 h2 ↦ lt_asymm h1 h2
    rw [← Finset.sum_union hdisj]
    have hunion : Finset.univ.filter (r < ·) ∪ Finset.univ.filter (· < r) =
        Finset.univ.erase r := by
      ext s
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true, ne_eq]
      exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun hne ↦ (lt_or_gt_of_ne hne).symm⟩
    rw [hunion, ← Finset.add_sum_erase _ _ (Finset.mem_univ r), hdiag r, zero_add]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (· < r), g r s) =
      ∑ s : Fin n, ∑ r ∈ Finset.univ.filter (s < ·), g s r := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂
      simp only [Sigma.mk.injEq] at heq
      exact Sigma.ext (eq_of_heq heq.2) (heq_of_eq heq.1)
    · intro q hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq ⊢
      exact hq
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      exact (hsym p.1 p.2 (ne_of_gt hp)).symm
  rw [hswap]
  ring

/-- Proposition 1 (`eq:objetivo_valor_absoluto_red`): for any feasible solution `x` of model
`mod:empates` and any pair order matrix `C`, the OBOP distance `D(B, C)` of the induced bucket
matrix equals `2 ∑_{r < s} |(x_{rs} - x_{sr} + 1) / 2 - C_{rs}|`. -/
theorem obopDist_eq_obopObjectiveUpperSum {n : ℕ} {C x : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsPairOrderMatrix C) (hx : IsWeakOrderFeasible x) :
    obopDist (BucketOrder.ofWeakOrderFeasible hx).bucketMatrix C = obopObjectiveUpperSum C x := by
  let B := (BucketOrder.ofWeakOrderFeasible hx).bucketMatrix
  have hB : IsPairOrderMatrix B :=
    (BucketOrder.ofWeakOrderFeasible hx).isPairOrderMatrix_bucketMatrix
  rw [obopDist_def]
  have hsum := double_sum_symm_offDiag (fun r s ↦ |B r s - C r s|)
    (fun r ↦ by simp [B, hC.diag r])
    (fun r s hrs ↦ by
      have hBs : B s r = 1 - B r s := by linarith [hB.add_symm r s]
      have hCs : C s r = 1 - C r s := by linarith [hC.add_symm r s]
      rw [hBs, hCs]
      have hsub : 1 - B r s - (1 - C r s) = -(B r s - C r s) := by ring
      rw [hsub, abs_neg])
  rw [hsum, obopObjectiveUpperSum_def]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  have hrs : r ≠ s := ne_of_lt (Finset.mem_filter.1 hs).2
  have hBeq : B r s = weakOrderBucketMatrix x r s := by
    simp [B]
  rw [hBeq, weakOrderBucketMatrix_eq_half_sub_add_one hx hrs]

/-- Specialization of Proposition 1 to `B.toWeakOrderMatrix`. -/
theorem BucketOrder.obopDist_eq_obopObjectiveUpperSum {n : ℕ} (B : BucketOrder n)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsPairOrderMatrix C) :
    obopDist B.bucketMatrix C = obopObjectiveUpperSum C B.toWeakOrderMatrix := by
  have h := Papers.arxiv_2511_19345.obopDist_eq_obopObjectiveUpperSum hC
    B.isWeakOrderFeasible_toWeakOrderMatrix
  simpa using h

/-! ### Exact affine-linearization of `D(B, C)` on binary weak-order matrices -/

/-- Exact affine-linear expression in the off-diagonal variables `x` coinciding with `D(B, C)` on
every feasible binary weak-order matrix when `C` is a pair order matrix. -/
noncomputable def obopLinearForm {n : ℕ} (C x : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·),
    ((2 * (1 - C r s) - 2 * |1 / 2 - C r s|) * (1 - x s r) +
      (2 * C r s - 2 * |1 / 2 - C r s|) * (1 - x r s) +
      2 * |1 / 2 - C r s|)

theorem obopLinearForm_def {n : ℕ} (C x : Matrix (Fin n) (Fin n) ℝ) :
    obopLinearForm C x =
      ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·),
        ((2 * (1 - C r s) - 2 * |1 / 2 - C r s|) * (1 - x s r) +
          (2 * C r s - 2 * |1 / 2 - C r s|) * (1 - x r s) +
          2 * |1 / 2 - C r s|) := by rfl

/-- On any feasible binary weak-order matrix `x` and pair order matrix `C`, `obopDist` equals the
purely affine-linear form `obopLinearForm C x`. -/
theorem obopDist_eq_obopLinearForm {n : ℕ} {C x : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsPairOrderMatrix C) (hx : IsWeakOrderFeasible x) :
    obopDist (BucketOrder.ofWeakOrderFeasible hx).bucketMatrix C = obopLinearForm C x := by
  rw [obopDist_eq_obopObjectiveUpperSum hC hx, obopObjectiveUpperSum_def, obopLinearForm_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hrs : r ≠ s := ne_of_lt (Finset.mem_filter.1 hs).2
  have hc0 : 0 ≤ C r s := hC.nonneg r s
  have hc1 : C r s ≤ 1 := hC.le_one r s
  rcases hx.trichotomy hrs with ⟨h1, h0⟩ | ⟨h1, h1'⟩ | ⟨h0, h1⟩
  · rw [h1, h0]
    have habs : |(1 - 0 + 1) / 2 - C r s| = 1 - C r s := by
      have : (1 - 0 + 1) / 2 - C r s = 1 - C r s := by ring
      rw [this, abs_of_nonneg (by linarith)]
    rw [habs]; ring
  · rw [h1, h1']
    have hmid : (1 - 1 + 1 : ℝ) / 2 = 1 / 2 := by norm_num
    rw [hmid]; ring
  · rw [h0, h1]
    have habs : |(0 - 1 + 1) / 2 - C r s| = C r s := by
      have : (0 - 1 + 1) / 2 - C r s = -C r s := by ring
      rw [this, abs_neg, abs_of_nonneg hc0]
    rw [habs]; ring

/-- Bucket-order specialization of `obopDist_eq_obopLinearForm`. -/
theorem BucketOrder.obopDist_eq_obopLinearForm {n : ℕ} (B : BucketOrder n)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsPairOrderMatrix C) :
    obopDist B.bucketMatrix C = obopLinearForm C B.toWeakOrderMatrix := by
  have h := Papers.arxiv_2511_19345.obopDist_eq_obopLinearForm hC
    B.isWeakOrderFeasible_toWeakOrderMatrix
  simpa using h

/-! ### Exact mixed-integer linear programming formulation `mod:OBOP` and Remark 1 -/

/-- Auxiliary absolute-deviation linearization inequalities `eq:lin1_1` and `eq:lin2_1`:
`d_{rs} ≥ (x_{rs} - x_{sr} + 1) / 2 - c_{rs}` and `d_{rs} ≥ c_{rs} - (x_{rs} - x_{sr} + 1) / 2`
for all `r < s`. -/
def HasOBOPDevBounds {n : ℕ} (C x d : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ r s : Fin n, r < s → (x r s - x s r + 1) / 2 - C r s ≤ d r s) ∧
    (∀ r s : Fin n, r < s → C r s - (x r s - x s r + 1) / 2 ≤ d r s)

theorem hasOBOPDevBounds_def {n : ℕ} (C x d : Matrix (Fin n) (Fin n) ℝ) :
    HasOBOPDevBounds C x d =
      ((∀ r s : Fin n, r < s → (x r s - x s r + 1) / 2 - C r s ≤ d r s) ∧
        (∀ r s : Fin n, r < s → C r s - (x r s - x s r + 1) / 2 ≤ d r s)) := by rfl

@[simp]
theorem hasOBOPDevBounds_iff {n : ℕ} {C x d : Matrix (Fin n) (Fin n) ℝ} :
    HasOBOPDevBounds C x d ↔
      ∀ r s : Fin n, r < s → |(x r s - x s r + 1) / 2 - C r s| ≤ d r s := by
  simp only [hasOBOPDevBounds_def, abs_sub_le_iff]
  exact ⟨fun ⟨h1, h2⟩ r s hrs ↦ ⟨h1 r s hrs, h2 r s hrs⟩,
    fun h ↦ ⟨fun r s hrs ↦ (h r s hrs).1, fun r s hrs ↦ (h r s hrs).2⟩⟩

/-- Feasibility predicate of the exact MILP formulation `mod:OBOP`. -/
def IsOBOPMILPFeasible {n : ℕ} (C x d : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsWeakOrderFeasible x ∧ HasOBOPDevBounds C x d

theorem isOBOPMILPFeasible_def {n : ℕ} (C x d : Matrix (Fin n) (Fin n) ℝ) :
    IsOBOPMILPFeasible C x d = (IsWeakOrderFeasible x ∧ HasOBOPDevBounds C x d) := by rfl

@[simp]
theorem isOBOPMILPFeasible_iff {n : ℕ} {C x d : Matrix (Fin n) (Fin n) ℝ} :
    IsOBOPMILPFeasible C x d ↔ IsWeakOrderFeasible x ∧ HasOBOPDevBounds C x d := Iff.rfl

theorem IsOBOPMILPFeasible.weakOrderFeasible {n : ℕ} {C x d : Matrix (Fin n) (Fin n) ℝ}
    (h : IsOBOPMILPFeasible C x d) : IsWeakOrderFeasible x := h.1

theorem IsOBOPMILPFeasible.devBounds {n : ℕ} {C x d : Matrix (Fin n) (Fin n) ℝ}
    (h : IsOBOPMILPFeasible C x d) : HasOBOPDevBounds C x d := h.2

/-- Linearized MILP objective `2 ∑_{r < s} d_{rs}` (`eq:obj_OBOP`). -/
def obopMILPObj {n : ℕ} (d : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  2 * ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·), d r s

theorem obopMILPObj_def {n : ℕ} (d : Matrix (Fin n) (Fin n) ℝ) :
    obopMILPObj d = 2 * ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·), d r s := by rfl

/-- Canonical tight deviation matrix `d_{rs} = |(x_{rs} - x_{sr} + 1) / 2 - C_{rs}|`. -/
noncomputable def tightOBOPDev {n : ℕ} (C x : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r s ↦ |(x r s - x s r + 1) / 2 - C r s|

@[simp]
theorem tightOBOPDev_apply {n : ℕ} (C x : Matrix (Fin n) (Fin n) ℝ) (r s : Fin n) :
    tightOBOPDev C x r s = |(x r s - x s r + 1) / 2 - C r s| := by rfl

theorem hasOBOPDevBounds_tightOBOPDev {n : ℕ} (C x : Matrix (Fin n) (Fin n) ℝ) :
    HasOBOPDevBounds C x (tightOBOPDev C x) := by
  rw [hasOBOPDevBounds_iff]
  intro r s _
  simp

theorem obopMILPObj_tightOBOPDev {n : ℕ} (C x : Matrix (Fin n) (Fin n) ℝ) :
    obopMILPObj (tightOBOPDev C x) = obopObjectiveUpperSum C x := by
  simp [obopMILPObj_def, obopObjectiveUpperSum_def]

/-- Every feasible `(x, d)` of `mod:OBOP` upper-bounds `D(B, C)` of the induced bucket order. -/
theorem obopDist_le_obopMILPObj {n : ℕ} {C x d : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsPairOrderMatrix C) (hfeas : IsOBOPMILPFeasible C x d) :
    obopDist (BucketOrder.ofWeakOrderFeasible hfeas.weakOrderFeasible).bucketMatrix C ≤
      obopMILPObj d := by
  rw [obopDist_eq_obopObjectiveUpperSum hC hfeas.weakOrderFeasible, obopObjectiveUpperSum_def,
    obopMILPObj_def]
  have hbound := hasOBOPDevBounds_iff.1 hfeas.devBounds
  have hsum :
      (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·), |(x r s - x s r + 1) / 2 - C r s|) ≤
        ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·), d r s :=
    Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s hs ↦
      hbound r s (Finset.mem_filter.1 hs).2
  linarith

/-- Every bucket order `B` lifts via `(B.toWeakOrderMatrix, tightOBOPDev C B.toWeakOrderMatrix)` to
a feasible solution of `mod:OBOP` attaining `obopMILPObj = D(B.bucketMatrix, C)`. -/
theorem BucketOrder.isOBOPMILPFeasible_toWeakOrderMatrix {n : ℕ} (B : BucketOrder n)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    IsOBOPMILPFeasible C B.toWeakOrderMatrix (tightOBOPDev C B.toWeakOrderMatrix) :=
  ⟨B.isWeakOrderFeasible_toWeakOrderMatrix, hasOBOPDevBounds_tightOBOPDev C B.toWeakOrderMatrix⟩

theorem BucketOrder.obopMILPObj_tightOBOPDev_toWeakOrderMatrix {n : ℕ} (B : BucketOrder n)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsPairOrderMatrix C) :
    obopMILPObj (tightOBOPDev C B.toWeakOrderMatrix) = obopDist B.bucketMatrix C := by
  rw [obopMILPObj_tightOBOPDev, B.obopDist_eq_obopObjectiveUpperSum hC]

/-- Global optimality predicate for the MILP `mod:OBOP`. -/
def IsOBOPMILPOptimal {n : ℕ} (C x d : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsOBOPMILPFeasible C x d ∧
    ∀ x' d' : Matrix (Fin n) (Fin n) ℝ,
      IsOBOPMILPFeasible C x' d' → obopMILPObj d ≤ obopMILPObj d'

theorem isOBOPMILPOptimal_def {n : ℕ} (C x d : Matrix (Fin n) (Fin n) ℝ) :
    IsOBOPMILPOptimal C x d =
      (IsOBOPMILPFeasible C x d ∧
        ∀ x' d' : Matrix (Fin n) (Fin n) ℝ,
          IsOBOPMILPFeasible C x' d' → obopMILPObj d ≤ obopMILPObj d') := by rfl

/-- Global optimality predicate for a bucket order `B` in the Optimal Bucket Order Problem. -/
def IsOBOPOptimal {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (B : BucketOrder n) : Prop :=
  ∀ B' : BucketOrder n, obopDist B.bucketMatrix C ≤ obopDist B'.bucketMatrix C

theorem isOBOPOptimal_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (B : BucketOrder n) :
    IsOBOPOptimal C B =
      (∀ B' : BucketOrder n, obopDist B.bucketMatrix C ≤ obopDist B'.bucketMatrix C) := by rfl

@[simp]
theorem isOBOPOptimal_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {B : BucketOrder n} :
    IsOBOPOptimal C B ↔
      ∀ B' : BucketOrder n, obopDist B.bucketMatrix C ≤ obopDist B'.bucketMatrix C := Iff.rfl

/-- Exactness of `mod:OBOP`: `(x, d)` is an optimal solution of `mod:OBOP` if and only if `x` is
weak-order feasible, its induced bucket order solves OBOP optimally, and `d_{rs}` equals the exact
absolute deviation `|(x_{rs} - x_{sr} + 1) / 2 - C_{rs}|` on every upper-triangular pair `r < s`. -/
theorem isOBOPMILPOptimal_iff {n : ℕ} {C x d : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsPairOrderMatrix C) :
    IsOBOPMILPOptimal C x d ↔
      ∃ hx : IsWeakOrderFeasible x,
        IsOBOPOptimal C (BucketOrder.ofWeakOrderFeasible hx) ∧
          ∀ r s : Fin n, r < s → d r s = |(x r s - x s r + 1) / 2 - C r s| := by
  constructor
  · rintro ⟨hfeas, hopt⟩
    refine ⟨hfeas.weakOrderFeasible, ?_, ?_⟩
    · intro B'
      have hlo := obopDist_le_obopMILPObj hC hfeas
      have hhi := hopt B'.toWeakOrderMatrix (tightOBOPDev C B'.toWeakOrderMatrix)
        (B'.isOBOPMILPFeasible_toWeakOrderMatrix C)
      rw [B'.obopMILPObj_tightOBOPDev_toWeakOrderMatrix hC] at hhi
      exact le_trans hlo hhi
    · have htight_feas : IsOBOPMILPFeasible C x (tightOBOPDev C x) :=
        ⟨hfeas.weakOrderFeasible, hasOBOPDevBounds_tightOBOPDev C x⟩
      have hle_tight := hopt x (tightOBOPDev C x) htight_feas
      have hbound := hasOBOPDevBounds_iff.1 hfeas.devBounds
      intro r₀ s₀ hrs₀
      by_contra hne
      have hlt₀ : tightOBOPDev C x r₀ s₀ < d r₀ s₀ :=
        lt_of_le_of_ne (hbound r₀ s₀ hrs₀) (Ne.symm hne)
      have hinner_lt :
          (∑ s ∈ Finset.univ.filter (r₀ < ·), tightOBOPDev C x r₀ s) <
            ∑ s ∈ Finset.univ.filter (r₀ < ·), d r₀ s :=
        Finset.sum_lt_sum
          (fun s hs ↦ hbound r₀ s (Finset.mem_filter.1 hs).2)
          ⟨s₀, Finset.mem_filter.2 ⟨Finset.mem_univ s₀, hrs₀⟩, hlt₀⟩
      have houter_lt :
          (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·), tightOBOPDev C x r s) <
            ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·), d r s :=
        Finset.sum_lt_sum
          (fun r _ ↦ Finset.sum_le_sum fun s hs ↦ hbound r s (Finset.mem_filter.1 hs).2)
          ⟨r₀, Finset.mem_univ r₀, hinner_lt⟩
      rw [obopMILPObj_def, obopMILPObj_def] at hle_tight
      linarith
  · rintro ⟨hx, hBopt, hd_eq⟩
    have hd : HasOBOPDevBounds C x d := by
      rw [hasOBOPDevBounds_iff]
      intro r s hrs
      rw [hd_eq r s hrs]
    refine ⟨⟨hx, hd⟩, fun x' d' hfeas' ↦ ?_⟩
    have hval : obopMILPObj d = obopDist (BucketOrder.ofWeakOrderFeasible hx).bucketMatrix C := by
      rw [obopDist_eq_obopObjectiveUpperSum hC hx, obopMILPObj_def, obopObjectiveUpperSum_def]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
      exact hd_eq r s (Finset.mem_filter.1 hs).2
    rw [hval]
    exact le_trans (hBopt (BucketOrder.ofWeakOrderFeasible hfeas'.weakOrderFeasible))
      (obopDist_le_obopMILPObj hC hfeas')

/-- Unscaled MILP objective `∑_{r < s} d_{rs}` discussed in Remark 1. -/
def obopUnscaledMILPObj {n : ℕ} (d : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·), d r s

theorem obopMILPObj_eq_two_mul_unscaled {n : ℕ} (d : Matrix (Fin n) (Fin n) ℝ) :
    obopMILPObj d = 2 * obopUnscaledMILPObj d := by rfl

/-- Remark 1: omitting the factor `2` in `eq:obj_OBOP` leaves the set of optimal MILP solutions
unchanged. -/
theorem isOBOPMILPOptimal_iff_unscaled {n : ℕ} (C x d : Matrix (Fin n) (Fin n) ℝ) :
    IsOBOPMILPOptimal C x d ↔
      IsOBOPMILPFeasible C x d ∧
        ∀ x' d' : Matrix (Fin n) (Fin n) ℝ,
          IsOBOPMILPFeasible C x' d' → obopUnscaledMILPObj d ≤ obopUnscaledMILPObj d' := by
  simp only [IsOBOPMILPOptimal, obopMILPObj_eq_two_mul_unscaled]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### Section 5.1: Static vs. lazy-constraint branch-and-cut exactness -/

/-- Initial transitivity-triple filter `c_{rs} ≥ 0.25 ∧ c_{st} ≥ 0.25 ∧ c_{tr} ≥ 0.25` seeded into
the lazy-constraint implementation of `mod:OBOP`. -/
def IsInitialLazyTriple {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r s t : Fin n) : Prop :=
  r ≠ s ∧ s ≠ t ∧ t ≠ r ∧ 1 / 4 ≤ C r s ∧ 1 / 4 ≤ C s t ∧ 1 / 4 ≤ C t r

@[simp]
theorem isInitialLazyTriple_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {r s t : Fin n} :
    IsInitialLazyTriple C r s t ↔
      r ≠ s ∧ s ≠ t ∧ t ≠ r ∧ 1 / 4 ≤ C r s ∧ 1 / 4 ≤ C s t ∧ 1 / 4 ≤ C t r := Iff.rfl

/-- Feasibility over a dynamic subset `cuts` of transitivity triples together with the initial
lazy triples `IsInitialLazyTriple C`. -/
def IsLazyOBOPFeasible {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (cuts : Set (Fin n × Fin n × Fin n)) (x d : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  HasWeakOrderComparability x ∧
    HasOffDiagBinary x ∧
    HasOBOPDevBounds C x d ∧
    (∀ r s t : Fin n, IsInitialLazyTriple C r s t → x r s + x s t ≤ 1 + x r t) ∧
    (∀ r s t : Fin n, (r, s, t) ∈ cuts → r ≠ s → s ≠ t → t ≠ r → x r s + x s t ≤ 1 + x r t)

@[simp]
theorem isLazyOBOPFeasible_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {cuts : Set (Fin n × Fin n × Fin n)} {x d : Matrix (Fin n) (Fin n) ℝ} :
    IsLazyOBOPFeasible C cuts x d ↔
      HasWeakOrderComparability x ∧
        HasOffDiagBinary x ∧
        HasOBOPDevBounds C x d ∧
        (∀ r s t : Fin n, IsInitialLazyTriple C r s t → x r s + x s t ≤ 1 + x r t) ∧
        (∀ r s t : Fin n, (r, s, t) ∈ cuts → r ≠ s → s ≠ t → t ≠ r → x r s + x s t ≤ 1 + x r t) :=
  Iff.rfl

/-- Every feasible solution of the static `mod:OBOP` is feasible for every lazy-cut relaxation. -/
theorem IsOBOPMILPFeasible.isLazyOBOPFeasible {n : ℕ} {C x d : Matrix (Fin n) (Fin n) ℝ}
    (h : IsOBOPMILPFeasible C x d) (cuts : Set (Fin n × Fin n × Fin n)) :
    IsLazyOBOPFeasible C cuts x d :=
  ⟨h.1.comparability, h.1.binary, h.2,
    fun r s t hinit ↦
      hasWeakOrderTransitivity_iff.1 h.1.transitivity r s t hinit.1 hinit.2.1 hinit.2.2.1,
    fun r s t _ hrs hst htr ↦
      hasWeakOrderTransitivity_iff.1 h.1.transitivity r s t hrs hst htr⟩

/-- Exactness of the lazy-constraint branch-and-cut implementation (§5.1): if `(x, d)` minimizes
`obopMILPObj` over `IsLazyOBOPFeasible C cuts` and violates no remaining transitivity inequality,
then `(x, d)` is globally optimal for the full static MILP `mod:OBOP`. -/
theorem lazy_branch_and_cut_certifies_optimal {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {cuts : Set (Fin n × Fin n × Fin n)} {x d : Matrix (Fin n) (Fin n) ℝ}
    (hlazy : IsLazyOBOPFeasible C cuts x d)
    (hno_viol : ¬ ∃ r s t : Fin n, r ≠ s ∧ s ≠ t ∧ t ≠ r ∧ 1 + x r t < x r s + x s t)
    (hopt : ∀ x' d' : Matrix (Fin n) (Fin n) ℝ,
      IsLazyOBOPFeasible C cuts x' d' → obopMILPObj d ≤ obopMILPObj d') :
    IsOBOPMILPOptimal C x d := by
  have htrans : HasWeakOrderTransitivity x := by
    rw [hasWeakOrderTransitivity_iff]
    intro r s t hrs hst htr
    by_contra hlt
    exact hno_viol ⟨r, s, t, hrs, hst, htr, not_le.1 hlt⟩
  refine ⟨⟨isWeakOrderFeasible_iff.2 ⟨hlazy.1, htrans, hlazy.2.1⟩, hlazy.2.2.1⟩,
    fun x' d' hfeas' ↦ ?_⟩
  exact hopt x' d' (hfeas'.isLazyOBOPFeasible cuts)

end

end Papers.arxiv_2511_19345
