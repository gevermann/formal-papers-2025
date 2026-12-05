module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hangli Ge, Xiaojie Yang, Jinyu Chen,
   Francesco Flammini, and Noboru Koshizuka, "A Traffic Evacuation Model for Enhancing Resilience
   During Railway Disruption", arXiv:2503.05078v1, https://arxiv.org/abs/2503.05078v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Matrix

/-!
# Traffic Evacuation Matrix Constraints and Polyhedral Feasibility

This module formalizes the column-vector inputs, traffic evacuation matrix constraints, capacity
constraint analysis, feasibility characterization, and polyhedral topological properties for the
railway disruption traffic evacuation model of Hangli Ge, Xiaojie Yang, Jinyu Chen, Francesco
Flammini, and Noboru Koshizuka (`arXiv:2503.05078v1`, Sections III-A, III-C, and III-D) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_05078.onesCol`, `Papers.arxiv_2503_05078.colOfVec`,
  `Papers.arxiv_2503_05078.blockedCol`, `Papers.arxiv_2503_05078.IsBinaryCol`,
  `Papers.arxiv_2503_05078.EntrywiseLE`: all-ones column vector
  $\bm{J} \in \mathbb{R}^{n \times 1}$, column-vector embedding, blocked-station indicator column
  $\bm{\hat{J}}$, binary column predicate, and entrywise matrix order.
* `Papers.arxiv_2503_05078.IsFlowConserved`, `Papers.arxiv_2503_05078.isFlowConserved_iff_row_sum`,
  `Papers.arxiv_2503_05078.row_sum_eq_of_blocked`,
  `Papers.arxiv_2503_05078.row_sum_eq_zero_of_normal`: Constraint (1)
  ($\bm{\hat{J}} \odot \bm{Y} = \bm{K}\bm{J}$) and its row-sum characterizations.
* `Papers.arxiv_2503_05078.IsZeroDiag`, `Papers.arxiv_2503_05078.IsStatusConsistent`,
  `Papers.arxiv_2503_05078.isZeroDiag_and_isStatusConsistent_iff`,
  `Papers.arxiv_2503_05078.apply_nonneg_of_status`,
  `Papers.arxiv_2503_05078.apply_eq_zero_of_normal_left`,
  `Papers.arxiv_2503_05078.apply_eq_zero_of_blocked_right`,
  `Papers.arxiv_2503_05078.apply_eq_zero_of_normal_normal`,
  `Papers.arxiv_2503_05078.apply_eq_zero_of_blocked_blocked`,
  `Papers.arxiv_2503_05078.sum_normal_eq_of_blocked`: Constraints (3) and (4) and their bipartite
  support equivalence from blocked origins to normal target stations.
* `Papers.arxiv_2503_05078.IsCapacityFeasibleLiteral`,
  `Papers.arxiv_2503_05078.transpose_mul_onesCol_sub_eq_zero`,
  `Papers.arxiv_2503_05078.isCapacityFeasibleLiteral_iff_independent`: literal Equation (7) and
  proof that $\bm{K}^{\top}(\bm{J} - \bm{\hat{J}}) = 0$ under Constraints (3)–(4), making the
  literal matrix inequality independent of $\bm{K}$.
* `Papers.arxiv_2503_05078.IsCapacityFeasible`,
  `Papers.arxiv_2503_05078.transpose_mul_Jhat_eq_transpose_mul_onesCol`,
  `Papers.arxiv_2503_05078.isCapacityFeasible_iff_mul_onesCol`,
  `Papers.arxiv_2503_05078.isCapacityFeasible_iff_hadamard_onesCol`,
  `Papers.arxiv_2503_05078.isCapacityFeasible_iff_volume_le`,
  `Papers.arxiv_2503_05078.isCapacityFeasible_iff_inflow_le_spare`: repaired capacity constraint
  replacing $\bm{K}^{\top}(\bm{J} - \bm{\hat{J}})$ by $\bm{K}^{\top}\bm{\hat{J}}$ (equivalently
  $\bm{K}^{\top}\bm{J}$ or $(\bm{K}^{\top}\bm{J}) \odot (\bm{J} - \bm{\hat{J}})$) and matching
  $y_j + \sum_i k_{i,j} \le x_j y_j$ on normal stations.
* `Papers.arxiv_2503_05078.IsEvacuationFeasible`, `Papers.arxiv_2503_05078.evacuationFeasibleSet`,
  `Papers.arxiv_2503_05078.isCapacityFeasibleLiteral_overload_witness`,
  `Papers.arxiv_2503_05078.nonempty_evacuationFeasibleSet_iff`,
  `Papers.arxiv_2503_05078.entry_bounds_of_isEvacuationFeasible`,
  `Papers.arxiv_2503_05078.convex_evacuationFeasibleSet`,
  `Papers.arxiv_2503_05078.isClosed_evacuationFeasibleSet`,
  `Papers.arxiv_2503_05078.isCompact_evacuationFeasibleSet`: combined evacuation feasibility,
  explicit three-station overload witness for literal Equation (7), exact supply–capacity
  nonemptiness criterion, entrywise bounds, convexity, closedness, and compactness.

## Source correspondence

* Section III-A (`conference_101719.tex`, lines 197–208):
  `Papers.arxiv_2503_05078.onesCol`, `Papers.arxiv_2503_05078.colOfVec`,
  `Papers.arxiv_2503_05078.blockedCol`, `Papers.arxiv_2503_05078.IsBinaryCol`,
  `Papers.arxiv_2503_05078.EntrywiseLE`.
* Section III-C & Section III-D, Constraint (1) (lines 279–295, Equations 4–5):
  `Papers.arxiv_2503_05078.IsFlowConserved`, `Papers.arxiv_2503_05078.isFlowConserved_iff_row_sum`,
  `Papers.arxiv_2503_05078.row_sum_eq_of_blocked`,
  `Papers.arxiv_2503_05078.row_sum_eq_zero_of_normal`,
  `Papers.arxiv_2503_05078.sum_normal_eq_of_blocked`.
* Section III-D, Constraint (2) (lines 296–312, Equations 6–7):
  `Papers.arxiv_2503_05078.IsCapacityFeasibleLiteral`,
  `Papers.arxiv_2503_05078.IsCapacityFeasible`,
  `Papers.arxiv_2503_05078.isCapacityFeasible_iff_volume_le`,
  `Papers.arxiv_2503_05078.isCapacityFeasible_iff_inflow_le_spare`.
* Section III-D, Constraints (3) and (4) (lines 313–333, Equations 8–9):
  `Papers.arxiv_2503_05078.IsZeroDiag`, `Papers.arxiv_2503_05078.IsStatusConsistent`,
  `Papers.arxiv_2503_05078.isZeroDiag_and_isStatusConsistent_iff`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2503_05078

/-! ### Section III-A: Column Vectors, Blocked-Station Indicators, and Entrywise Order -/

/-- All-ones column vector $\bm{J} \in \mathbb{R}^{n \times 1}$ (`conference_101719.tex`,
Section III-A, line 207). -/
def onesCol (n : ℕ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of 1

/-- Unfolding lemma for `Papers.arxiv_2503_05078.onesCol`. -/
theorem onesCol_def (n : ℕ) : onesCol n = Matrix.of 1 := by
  rfl

/-- Every entry of `Papers.arxiv_2503_05078.onesCol` is `1`. -/
@[simp, grind =]
theorem onesCol_apply (n : ℕ) (i : Fin n) (j : Fin 1) : onesCol n i j = 1 := by
  rfl

/-- Outer product identity $\bm{J}\bm{J}^{\top} = \bm{1}_{n \times n}$ for the all-ones column
vector. -/
theorem onesCol_mul_transpose (n : ℕ) :
    onesCol n * (onesCol n)ᵀ = Matrix.of 1 := by
  ext i j
  simp [Matrix.mul_apply]

/-- Column matrix $\bm{V} \in \mathbb{R}^{n \times 1}$ associated to a station-indexed vector
$v : \mathrm{Fin}\,n \to \mathbb{R}$. -/
def colOfVec {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ v i

/-- Unfolding lemma for `Papers.arxiv_2503_05078.colOfVec`. -/
theorem colOfVec_def {n : ℕ} (v : Fin n → ℝ) :
    colOfVec v = Matrix.of fun i _ ↦ v i := by
  rfl

/-- Entry evaluation of `Papers.arxiv_2503_05078.colOfVec`. -/
@[simp, grind =]
theorem colOfVec_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) (j : Fin 1) :
    colOfVec v i j = v i := by
  rfl

/-- Blocked-station indicator column $\bm{\hat{J}} \in \mathbb{R}^{n \times 1}$ taking value $1$ on
blocked stations $B$ and $0$ on normal stations (`conference_101719.tex`, Section III-A,
line 207). -/
def blockedCol {n : ℕ} (B : Finset (Fin n)) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i ∈ B then 1 else 0

/-- Unfolding lemma for `Papers.arxiv_2503_05078.blockedCol`. -/
theorem blockedCol_def {n : ℕ} (B : Finset (Fin n)) :
    blockedCol B = Matrix.of fun i _ ↦ if i ∈ B then 1 else 0 := by
  rfl

/-- Entry evaluation of `Papers.arxiv_2503_05078.blockedCol`. -/
@[simp, grind =]
theorem blockedCol_apply {n : ℕ} (B : Finset (Fin n)) (i : Fin n) (j : Fin 1) :
    blockedCol B i j = if i ∈ B then 1 else 0 := by
  rfl

/-- Predicate stating that a column matrix $\bm{\hat{J}} \in \mathbb{R}^{n \times 1}$ has binary
entries in $\{0, 1\}$, indicating normal ($0$) vs. blocked ($1$) station status
(`conference_101719.tex`, Section III-A, line 207). -/
def IsBinaryCol {n : ℕ} (Jhat : Matrix (Fin n) (Fin 1) ℝ) : Prop :=
  ∀ i, Jhat i 0 = 0 ∨ Jhat i 0 = 1

/-- Unfolding lemma for `Papers.arxiv_2503_05078.IsBinaryCol`. -/
theorem isBinaryCol_def {n : ℕ} (Jhat : Matrix (Fin n) (Fin 1) ℝ) :
    IsBinaryCol Jhat ↔ ∀ i, Jhat i 0 = 0 ∨ Jhat i 0 = 1 := by
  rfl

/-- Every `blockedCol B` is a binary status column. -/
@[simp]
theorem isBinaryCol_blockedCol {n : ℕ} (B : Finset (Fin n)) :
    IsBinaryCol (blockedCol B) := by
  intro i
  by_cases hi : i ∈ B <;> simp [hi]

/-- Every binary status column $\bm{\hat{J}} \in \{0, 1\}^{n \times 1}$ arises as `blockedCol B`
for a subset $B$ of stations. -/
theorem exists_finset_blockedCol_of_isBinaryCol {n : ℕ}
    {Jhat : Matrix (Fin n) (Fin 1) ℝ} (hJ : IsBinaryCol Jhat) :
    ∃ B : Finset (Fin n), Jhat = blockedCol B := by
  classical
  refine ⟨Finset.univ.filter fun i ↦ Jhat i 0 = 1, ?_⟩
  ext i c
  fin_cases c
  rcases hJ i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Entrywise inequality $A \le B$ on real matrices (`conference_101719.tex`, Equation 7). -/
def EntrywiseLE {m n : Type*} (A B : Matrix m n ℝ) : Prop :=
  ∀ i j, A i j ≤ B i j

/-- Unfolding lemma for `Papers.arxiv_2503_05078.EntrywiseLE`. -/
theorem entrywiseLE_def {m n : Type*} (A B : Matrix m n ℝ) :
    EntrywiseLE A B ↔ ∀ i j, A i j ≤ B i j := by
  rfl

/-- Entrywise characterization of `Papers.arxiv_2503_05078.EntrywiseLE`. -/
@[simp, grind =]
theorem entrywiseLE_iff {m n : Type*} (A B : Matrix m n ℝ) :
    EntrywiseLE A B ↔ ∀ i j, A i j ≤ B i j := by
  rfl

/-! ### Constraint (1): Flow Conservation (`conference_101719.tex`, Equations 4 & 5) -/

/-- Constraint (1) (equality / flow conservation constraint): $\bm{\hat{J}} \odot \bm{Y} =
\bm{K}\bm{J}$ (`conference_101719.tex`, Section III-D, Equation 5, lines 289–294). -/
def IsFlowConserved {n : ℕ} (Jhat Y : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Jhat ⊙ Y = K * onesCol n

/-- Unfolding lemma for `Papers.arxiv_2503_05078.IsFlowConserved`. -/
theorem isFlowConserved_def {n : ℕ} (Jhat Y : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    IsFlowConserved Jhat Y K ↔ Jhat ⊙ Y = K * onesCol n := by
  rfl

/-- Row-sum characterization of Constraint (1): $\sum_j k_{i,j} = \hat{j}_{i,0} y_i$ for every
station $i$. -/
@[simp, grind =]
theorem isFlowConserved_iff_row_sum {n : ℕ} (Jhat Y : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    IsFlowConserved Jhat Y K ↔ ∀ i, ∑ j, K i j = Jhat i 0 * Y i 0 := by
  rw [isFlowConserved_def, ← Matrix.ext_iff]
  constructor
  · intro h i
    have hi := h i 0
    simpa [Matrix.mul_apply, eq_comm] using hi
  · intro h i c
    fin_cases c
    simpa [Matrix.mul_apply, eq_comm] using h i

/-- At any blocked station ($\hat{j}_{i,0} = 1$), Constraint (1) forces the total outgoing
evacuated flow $\sum_j k_{i,j}$ to equal the passenger demand $y_i$. -/
theorem row_sum_eq_of_blocked {n : ℕ} {Jhat Y : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hF : IsFlowConserved Jhat Y K) {i : Fin n}
    (hi : Jhat i 0 = 1) :
    ∑ j, K i j = Y i 0 := by
  have h := isFlowConserved_iff_row_sum Jhat Y K |>.mp hF i
  simpa [hi] using h

/-- At any normal station ($\hat{j}_{i,0} = 0$), Constraint (1) forces the net row sum
$\sum_j k_{i,j}$ to vanish. -/
theorem row_sum_eq_zero_of_normal {n : ℕ} {Jhat Y : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hF : IsFlowConserved Jhat Y K) {i : Fin n}
    (hi : Jhat i 0 = 0) :
    ∑ j, K i j = 0 := by
  have h := isFlowConserved_iff_row_sum Jhat Y K |>.mp hF i
  simpa [hi] using h

/-! ### Constraints (3) & (4): Diagonal and Station-Status Constraints (Equation 9) -/

/-- Constraint (3) (diagonal constraint): $k_{i,i} = 0$ for every station $i$
(`conference_101719.tex`, Section III-D, Equation 8, lines 313–319). -/
def IsZeroDiag {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i, K i i = 0

/-- Unfolding lemma for `Papers.arxiv_2503_05078.IsZeroDiag`. -/
theorem isZeroDiag_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    IsZeroDiag K ↔ ∀ i, K i i = 0 := by
  rfl

/-- Constraint (4) (row/column constraints depending on $\bm{\hat{J}}$): for $i \neq j$, normal
stations ($\hat{j}_{i,0} = 0$) allow nonnegative inflow and zero outflow, whereas blocked stations
($\hat{j}_{i,0} = 1$) allow nonnegative outflow and zero inflow (`conference_101719.tex`,
Section III-D, Equation 9, lines 321–333). -/
def IsStatusConsistent {n : ℕ} (Jhat : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, i ≠ j →
    (Jhat i 0 = 0 → 0 ≤ K j i ∧ K i j = 0) ∧
    (Jhat i 0 = 1 → 0 ≤ K i j ∧ K j i = 0)

/-- Unfolding lemma for `Papers.arxiv_2503_05078.IsStatusConsistent`. -/
theorem isStatusConsistent_def {n : ℕ} (Jhat : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    IsStatusConsistent Jhat K ↔
      ∀ i j, i ≠ j →
        (Jhat i 0 = 0 → 0 ≤ K j i ∧ K i j = 0) ∧
        (Jhat i 0 = 1 → 0 ≤ K i j ∧ K j i = 0) := by
  rfl

/-- Bipartite support equivalence for Constraints (3) and (4): for binary $\bm{\hat{J}}$, zero
diagonal together with `IsStatusConsistent` is equivalent to entrywise nonnegativity of $\bm{K}$,
vanishing of rows indexed by normal stations, and vanishing of columns indexed by blocked
stations. -/
theorem isZeroDiag_and_isStatusConsistent_iff {n : ℕ} {Jhat : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hJ : IsBinaryCol Jhat) :
    IsZeroDiag K ∧ IsStatusConsistent Jhat K ↔
      (∀ i j, 0 ≤ K i j) ∧
      (∀ i j, Jhat i 0 = 0 → K i j = 0) ∧
      (∀ i j, Jhat j 0 = 1 → K i j = 0) := by
  constructor
  · rintro ⟨hD, hS⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      by_cases hij : i = j
      · subst hij
        simp [hD i]
      · rcases hJ i with hi0 | hi1
        · exact ((hS i j hij).1 hi0).2 ▸ le_rfl
        · exact ((hS i j hij).2 hi1).1
    · intro i j hi0
      by_cases hij : i = j
      · subst hij
        exact hD i
      · exact ((hS i j hij).1 hi0).2
    · intro i j hj1
      by_cases hij : i = j
      · subst hij
        exact hD i
      · exact ((hS j i (Ne.symm hij)).2 hj1).2
  · rintro ⟨hnonneg, hnorm, hblk⟩
    refine ⟨?_, ?_⟩
    · intro i
      rcases hJ i with hi0 | hi1
      · exact hnorm i i hi0
      · exact hblk i i hi1
    · intro i j _
      exact ⟨fun hi0 ↦ ⟨hnonneg j i, hnorm i j hi0⟩, fun hi1 ↦ ⟨hnonneg i j, hblk j i hi1⟩⟩

/-- Under binary status and Constraints (3)–(4), every entry of $\bm{K}$ is nonnegative. -/
theorem apply_nonneg_of_status {n : ℕ} {Jhat : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hJ : IsBinaryCol Jhat) (hD : IsZeroDiag K)
    (hS : IsStatusConsistent Jhat K) (i j : Fin n) :
    0 ≤ K i j :=
  ((isZeroDiag_and_isStatusConsistent_iff hJ).mp ⟨hD, hS⟩).1 i j

/-- Under Constraints (3)–(4), normal stations have zero outgoing flow to all stations. -/
theorem apply_eq_zero_of_normal_left {n : ℕ} {Jhat : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hD : IsZeroDiag K)
    (hS : IsStatusConsistent Jhat K) {i : Fin n} (hi : Jhat i 0 = 0) (j : Fin n) :
    K i j = 0 := by
  by_cases hij : i = j
  · exact hij ▸ hD i
  · exact ((hS i j hij).1 hi).2

/-- Under Constraints (3)–(4), blocked stations receive zero incoming flow from all stations. -/
theorem apply_eq_zero_of_blocked_right {n : ℕ} {Jhat : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hD : IsZeroDiag K)
    (hS : IsStatusConsistent Jhat K) (i : Fin n) {j : Fin n} (hj : Jhat j 0 = 1) :
    K i j = 0 := by
  by_cases hij : i = j
  · exact hij ▸ hD i
  · exact ((hS j i (Ne.symm hij)).2 hj).2

/-- Under Constraints (3)–(4), both directions of flow between two normal stations vanish. -/
theorem apply_eq_zero_of_normal_normal {n : ℕ} {Jhat : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hD : IsZeroDiag K)
    (hS : IsStatusConsistent Jhat K) {i j : Fin n} (hi : Jhat i 0 = 0) (hj : Jhat j 0 = 0) :
    K i j = 0 ∧ K j i = 0 :=
  ⟨apply_eq_zero_of_normal_left hD hS hi j, apply_eq_zero_of_normal_left hD hS hj i⟩

/-- Under Constraints (3)–(4), both directions of flow between two blocked stations vanish. -/
theorem apply_eq_zero_of_blocked_blocked {n : ℕ} {Jhat : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hD : IsZeroDiag K)
    (hS : IsStatusConsistent Jhat K) {i j : Fin n} (hi : Jhat i 0 = 1) (hj : Jhat j 0 = 1) :
    K i j = 0 ∧ K j i = 0 :=
  ⟨apply_eq_zero_of_blocked_right hD hS i hj, apply_eq_zero_of_blocked_right hD hS j hi⟩

/-- Under Constraints (1), (3), and (4) with binary $\bm{\hat{J}}$, the outgoing passenger flow
from any blocked station $i$ ($\hat{j}_{i,0} = 1$) summed strictly over normal target stations
($\hat{j}_{j,0} = 0$) equals $y_i$, reconciling Equation (4) (`conference_101719.tex`, line 285). -/
theorem sum_normal_eq_of_blocked {n : ℕ} {Jhat Y : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hJ : IsBinaryCol Jhat) (hF : IsFlowConserved Jhat Y K)
    (hD : IsZeroDiag K) (hS : IsStatusConsistent Jhat K) {i : Fin n} (hi : Jhat i 0 = 1) :
    (∑ j with Jhat j 0 = 0, K i j) = Y i 0 := by
  rw [← row_sum_eq_of_blocked hF hi]
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro j _ hj
  rw [Finset.mem_filter] at hj
  rcases hJ j with hj0 | hj1
  · exact absurd ⟨Finset.mem_univ j, hj0⟩ hj
  · exact apply_eq_zero_of_blocked_right hD hS i hj1

/-! ### Constraint (2): Capacity Constraint Analysis (Equation 7) -/

/-- Literal Equation (7) capacity constraint (`conference_101719.tex`, Equation 7,
lines 303–310):
$\bm{Y} \odot (\bm{J} - \bm{\hat{J}}) + \bm{K}^{\top}(\bm{J} - \bm{\hat{J}}) \le
\bm{X} \odot \bm{Y} \odot (\bm{J} - \bm{\hat{J}})$. -/
def IsCapacityFeasibleLiteral {n : ℕ} (Jhat Y X : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  EntrywiseLE (Y ⊙ (onesCol n - Jhat) + Kᵀ * (onesCol n - Jhat))
    (X ⊙ Y ⊙ (onesCol n - Jhat))

/-- Unfolding lemma for `Papers.arxiv_2503_05078.IsCapacityFeasibleLiteral`. -/
theorem isCapacityFeasibleLiteral_def {n : ℕ} (Jhat Y X : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    IsCapacityFeasibleLiteral Jhat Y X K ↔
      EntrywiseLE (Y ⊙ (onesCol n - Jhat) + Kᵀ * (onesCol n - Jhat))
        (X ⊙ Y ⊙ (onesCol n - Jhat)) := by
  rfl

/-- Algebraic degeneracy of literal Equation (7): for binary $\bm{\hat{J}}$, Constraints (3) and
(4) force $\bm{K}^{\top}(\bm{J} - \bm{\hat{J}}) = 0$ identically because $(1 - \hat{j}_{i,0})$ is
nonzero only at normal stations ($\hat{j}_{i,0} = 0$), where outgoing entries $k_{i,j}$ vanish. -/
theorem transpose_mul_onesCol_sub_eq_zero {n : ℕ} {Jhat : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hJ : IsBinaryCol Jhat) (hD : IsZeroDiag K)
    (hS : IsStatusConsistent Jhat K) :
    Kᵀ * (onesCol n - Jhat) = 0 := by
  ext j c
  fin_cases c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, onesCol_apply,
    Matrix.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases hJ i with hi0 | hi1
  · simp [apply_eq_zero_of_normal_left hD hS hi0 j]
  · simp [hi1]

/-- Under binary status and Constraints (3)–(4), literal Equation (7) reduces to
$\forall j,\ \hat{j}_{j,0} = 0 \to y_j \le x_j y_j$, which is completely independent of the
evacuation matrix $\bm{K}$. -/
theorem isCapacityFeasibleLiteral_iff_independent {n : ℕ}
    {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsBinaryCol Jhat) (hD : IsZeroDiag K) (hS : IsStatusConsistent Jhat K) :
    IsCapacityFeasibleLiteral Jhat Y X K ↔
      ∀ j, Jhat j 0 = 0 → Y j 0 ≤ X j 0 * Y j 0 := by
  rw [isCapacityFeasibleLiteral_def, transpose_mul_onesCol_sub_eq_zero hJ hD hS, add_zero,
    entrywiseLE_iff]
  constructor
  · intro h j hj0
    have hj := h j 0
    simpa [hj0] using hj
  · intro h j c
    fin_cases c
    rcases hJ j with hj0 | hj1
    · simpa [hj0] using h j hj0
    · simp [hj1]

/-- Repaired capacity constraint (`conference_101719.tex`, Equations 6 & 7 repaired):
$\bm{Y} \odot (\bm{J} - \bm{\hat{J}}) + \bm{K}^{\top}\bm{\hat{J}} \le
\bm{X} \odot \bm{Y} \odot (\bm{J} - \bm{\hat{J}})$, where $\bm{K}^{\top}\bm{\hat{J}}$ aggregates
evacuated inflows from blocked origin stations. -/
def IsCapacityFeasible {n : ℕ} (Jhat Y X : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  EntrywiseLE (Y ⊙ (onesCol n - Jhat) + Kᵀ * Jhat)
    (X ⊙ Y ⊙ (onesCol n - Jhat))

/-- Unfolding lemma for `Papers.arxiv_2503_05078.IsCapacityFeasible`. -/
theorem isCapacityFeasible_def {n : ℕ} (Jhat Y X : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    IsCapacityFeasible Jhat Y X K ↔
      EntrywiseLE (Y ⊙ (onesCol n - Jhat) + Kᵀ * Jhat)
        (X ⊙ Y ⊙ (onesCol n - Jhat)) := by
  rfl

/-- Under binary status and Constraints (3)–(4), $\bm{K}^{\top}\bm{\hat{J}} = \bm{K}^{\top}\bm{J}$
and $(\bm{K}^{\top}\bm{J}) \odot (\bm{J} - \bm{\hat{J}}) = \bm{K}^{\top}\bm{J}$, since normal rows
and blocked columns of $\bm{K}$ vanish. -/
theorem transpose_mul_Jhat_eq_transpose_mul_onesCol {n : ℕ} {Jhat : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hJ : IsBinaryCol Jhat) (hD : IsZeroDiag K)
    (hS : IsStatusConsistent Jhat K) :
    Kᵀ * Jhat = Kᵀ * onesCol n ∧
      (Kᵀ * onesCol n) ⊙ (onesCol n - Jhat) = Kᵀ * onesCol n := by
  have hsub := transpose_mul_onesCol_sub_eq_zero hJ hD hS
  rw [Matrix.mul_sub, sub_eq_zero] at hsub
  refine ⟨hsub.symm, ?_⟩
  ext j c
  fin_cases c
  simp only [Matrix.hadamard_apply, Matrix.mul_apply, Matrix.transpose_apply, onesCol_apply,
    Matrix.sub_apply, mul_one]
  rcases hJ j with hj0 | hj1
  · simp [hj0]
  · have hsum : ∑ i, K i j = 0 :=
      Finset.sum_eq_zero fun i _ ↦ apply_eq_zero_of_blocked_right hD hS i hj1
    simp [hj1, hsum]

/-- Equivalence of `IsCapacityFeasible` with replacing $\bm{K}^{\top}\bm{\hat{J}}$ by
$\bm{K}^{\top}\bm{J}$ under binary status and Constraints (3)–(4). -/
theorem isCapacityFeasible_iff_mul_onesCol {n : ℕ} {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hJ : IsBinaryCol Jhat) (hD : IsZeroDiag K)
    (hS : IsStatusConsistent Jhat K) :
    IsCapacityFeasible Jhat Y X K ↔
      EntrywiseLE (Y ⊙ (onesCol n - Jhat) + Kᵀ * onesCol n)
        (X ⊙ Y ⊙ (onesCol n - Jhat)) := by
  rw [isCapacityFeasible_def, (transpose_mul_Jhat_eq_transpose_mul_onesCol hJ hD hS).1]

/-- Equivalence of `IsCapacityFeasible` with masking total inflows on normal stations via
$(\bm{K}^{\top}\bm{J}) \odot (\bm{J} - \bm{\hat{J}})$ under binary status and Constraints
(3)–(4). -/
theorem isCapacityFeasible_iff_hadamard_onesCol {n : ℕ} {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hJ : IsBinaryCol Jhat) (hD : IsZeroDiag K)
    (hS : IsStatusConsistent Jhat K) :
    IsCapacityFeasible Jhat Y X K ↔
      EntrywiseLE (Y ⊙ (onesCol n - Jhat) + (Kᵀ * onesCol n) ⊙ (onesCol n - Jhat))
        (X ⊙ Y ⊙ (onesCol n - Jhat)) := by
  have h := transpose_mul_Jhat_eq_transpose_mul_onesCol hJ hD hS
  rw [isCapacityFeasible_def, h.1]
  nth_rw 1 [← h.2]

/-- Coordinatewise characterization of `IsCapacityFeasible` matching Equation (6)
(`conference_101719.tex`, line 300): for every normal station $j$ ($\hat{j}_{j,0} = 0$), original
passenger count plus total evacuated inflow satisfies $y_j + \sum_i k_{i,j} \le x_j y_j$. -/
theorem isCapacityFeasible_iff_volume_le {n : ℕ} {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hJ : IsBinaryCol Jhat) (hD : IsZeroDiag K)
    (hS : IsStatusConsistent Jhat K) :
    IsCapacityFeasible Jhat Y X K ↔
      ∀ j, Jhat j 0 = 0 → Y j 0 + ∑ i, K i j ≤ X j 0 * Y j 0 := by
  rw [isCapacityFeasible_iff_hadamard_onesCol hJ hD hS, entrywiseLE_iff]
  constructor
  · intro h j hj0
    have hj := h j 0
    simpa [Matrix.mul_apply, hj0] using hj
  · intro h j c
    fin_cases c
    rcases hJ j with hj0 | hj1
    · simpa [Matrix.mul_apply, hj0] using h j hj0
    · simp [hj1]

/-- Spare-capacity characterization of `IsCapacityFeasible`: at each normal station $j$, total
incoming evacuated passengers $\sum_i k_{i,j}$ cannot exceed spare capacity $(x_j - 1) y_j$. -/
theorem isCapacityFeasible_iff_inflow_le_spare {n : ℕ} {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hJ : IsBinaryCol Jhat) (hD : IsZeroDiag K)
    (hS : IsStatusConsistent Jhat K) :
    IsCapacityFeasible Jhat Y X K ↔
      ∀ j, Jhat j 0 = 0 → ∑ i, K i j ≤ (X j 0 - 1) * Y j 0 := by
  rw [isCapacityFeasible_iff_volume_le hJ hD hS]
  refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linarith

/-! ### Combined Evacuation Feasibility, Overload Witness, Nonemptiness, and Compactness -/

/-- Combined evacuation feasibility predicate requiring Constraints (1), (2) (repaired), (3), and
(4) (`conference_101719.tex`, Section III-D & Equation 14). -/
def IsEvacuationFeasible {n : ℕ} (Jhat Y X : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsFlowConserved Jhat Y K ∧ IsCapacityFeasible Jhat Y X K ∧
    IsZeroDiag K ∧ IsStatusConsistent Jhat K

/-- Unfolding lemma for `Papers.arxiv_2503_05078.IsEvacuationFeasible`. -/
theorem isEvacuationFeasible_def {n : ℕ} (Jhat Y X : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    IsEvacuationFeasible Jhat Y X K ↔
      IsFlowConserved Jhat Y K ∧ IsCapacityFeasible Jhat Y X K ∧
        IsZeroDiag K ∧ IsStatusConsistent Jhat K := by
  rfl

/-- Polyhedral feasible set of traffic evacuation matrices $\bm{K} \in \mathbb{R}^{n \times n}$
satisfying `IsEvacuationFeasible Jhat Y X K`. -/
def evacuationFeasibleSet {n : ℕ} (Jhat Y X : Matrix (Fin n) (Fin 1) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {K | IsEvacuationFeasible Jhat Y X K}

/-- Unfolding lemma for `Papers.arxiv_2503_05078.evacuationFeasibleSet`. -/
theorem evacuationFeasibleSet_def {n : ℕ} (Jhat Y X : Matrix (Fin n) (Fin 1) ℝ) :
    evacuationFeasibleSet Jhat Y X = {K | IsEvacuationFeasible Jhat Y X K} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2503_05078.evacuationFeasibleSet`. -/
@[simp, grind =]
theorem mem_evacuationFeasibleSet_iff {n : ℕ} (Jhat Y X : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    K ∈ evacuationFeasibleSet Jhat Y X ↔ IsEvacuationFeasible Jhat Y X K := by
  rfl

/-- Physical three-station witness on `Fin 3` (`Jhat = blockedCol {0}`, `Y = ![100, 10, 200]`,
`X = ![1.5, 1.5, 1.5]`, matching the paper's capacity ratio $1.5$ in Section IV-B) showing that
`K_over` (`K_over 0 1 = 100`) satisfies Constraints (1), (3), (4), and literal Equation (7)
`IsCapacityFeasibleLiteral`, while overloading station `1` ($10 + 100 = 110 > 1.5 \times 10 = 15$)
and failing `IsCapacityFeasible`, whereas `K_ok` (`K_ok 0 1 = 5`, `K_ok 0 2 = 95`) satisfies full
repaired feasibility `IsEvacuationFeasible`. -/
theorem isCapacityFeasibleLiteral_overload_witness :
    let Jhat : Matrix (Fin 3) (Fin 1) ℝ := blockedCol {0}
    let Y : Matrix (Fin 3) (Fin 1) ℝ := colOfVec ![100, 10, 200]
    let X : Matrix (Fin 3) (Fin 1) ℝ := colOfVec ![1.5, 1.5, 1.5]
    let K_over : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 100 else 0
    let K_ok : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then 5 else if i = 0 ∧ j = 2 then 95 else 0
    (∀ i, 0 < Y i 0) ∧ (∀ i, 1 < X i 0) ∧
      IsFlowConserved Jhat Y K_over ∧
      IsZeroDiag K_over ∧
      IsStatusConsistent Jhat K_over ∧
      IsCapacityFeasibleLiteral Jhat Y X K_over ∧
      X 1 0 * Y 1 0 < Y 1 0 + ∑ i, K_over i 1 ∧
      ¬ IsCapacityFeasible Jhat Y X K_over ∧
      IsEvacuationFeasible Jhat Y X K_ok := by
  dsimp only
  set Jhat : Matrix (Fin 3) (Fin 1) ℝ := blockedCol {0}
  set Y : Matrix (Fin 3) (Fin 1) ℝ := colOfVec ![100, 10, 200]
  set X : Matrix (Fin 3) (Fin 1) ℝ := colOfVec ![1.5, 1.5, 1.5]
  set K_over : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 100 else 0
  set K_ok : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 5 else if i = 0 ∧ j = 2 then 95 else 0
  have hJ : IsBinaryCol Jhat := isBinaryCol_blockedCol {0}
  have hYpos : ∀ i, 0 < Y i 0 := by
    intro i
    fin_cases i <;> norm_num [Y]
  have hXgt : ∀ i, 1 < X i 0 := by
    intro i
    fin_cases i <;> norm_num [X]
  have hF_over : IsFlowConserved Jhat Y K_over := by
    rw [isFlowConserved_iff_row_sum]
    intro i
    fin_cases i <;> norm_num [Fin.sum_univ_three, Jhat, Y, K_over]
  have hDS_over : IsZeroDiag K_over ∧ IsStatusConsistent Jhat K_over := by
    rw [isZeroDiag_and_isStatusConsistent_iff hJ]
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [K_over]
    · intro i j hi0
      fin_cases i <;> fin_cases j <;> simp_all [Jhat, K_over]
    · intro i j hj1
      fin_cases i <;> fin_cases j <;> simp_all [Jhat, K_over]
  have hLit_over : IsCapacityFeasibleLiteral Jhat Y X K_over := by
    rw [isCapacityFeasibleLiteral_iff_independent hJ hDS_over.1 hDS_over.2]
    intro j _
    fin_cases j <;> norm_num [Y, X]
  have hoverload : X 1 0 * Y 1 0 < Y 1 0 + ∑ i, K_over i 1 := by
    norm_num [Fin.sum_univ_three, X, Y, K_over]
  have hnotCap : ¬ IsCapacityFeasible Jhat Y X K_over := by
    rw [isCapacityFeasible_iff_volume_le hJ hDS_over.1 hDS_over.2]
    intro hcap
    have h1 : Y 1 0 + ∑ i, K_over i 1 ≤ X 1 0 * Y 1 0 := hcap 1 (by simp [Jhat])
    linarith
  have hDS_ok : IsZeroDiag K_ok ∧ IsStatusConsistent Jhat K_ok := by
    rw [isZeroDiag_and_isStatusConsistent_iff hJ]
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [K_ok]
    · intro i j hi0
      fin_cases i <;> fin_cases j <;> simp_all [Jhat, K_ok]
    · intro i j hj1
      fin_cases i <;> fin_cases j <;> simp_all [Jhat, K_ok]
  have hF_ok : IsFlowConserved Jhat Y K_ok := by
    rw [isFlowConserved_iff_row_sum]
    intro i
    fin_cases i <;> norm_num [Fin.sum_univ_three, Jhat, Y, K_ok]
  have hCap_ok : IsCapacityFeasible Jhat Y X K_ok := by
    rw [isCapacityFeasible_iff_volume_le hJ hDS_ok.1 hDS_ok.2]
    intro j hj0
    fin_cases j
    · norm_num [Jhat] at hj0
    · norm_num [Fin.sum_univ_three, Y, X, K_ok]
    · norm_num [Fin.sum_univ_three, Y, X, K_ok]
  exact ⟨hYpos, hXgt, hF_over, hDS_over.1, hDS_over.2, hLit_over, hoverload, hnotCap,
    hF_ok, hCap_ok, hDS_ok.1, hDS_ok.2⟩

/-- Necessary and sufficient supply–capacity criterion for evacuation feasibility: when
$\bm{\hat{J}}$ is binary, $y_i \ge 0$, and $x_j \ge 1$, a feasible evacuation matrix exists if and
only if total passenger demand at blocked stations does not exceed total spare capacity across
normal stations. -/
theorem nonempty_evacuationFeasibleSet_iff {n : ℕ} {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ}
    (hJ : IsBinaryCol Jhat) (hY : ∀ i, 0 ≤ Y i 0) (hX : ∀ j, 1 ≤ X j 0) :
    (evacuationFeasibleSet Jhat Y X).Nonempty ↔
      (∑ i with Jhat i 0 = 1, Y i 0) ≤
        ∑ j with Jhat j 0 = 0, (X j 0 - 1) * Y j 0 := by
  classical
  set B : Finset (Fin n) := Finset.univ.filter fun i ↦ Jhat i 0 = 1
  set N : Finset (Fin n) := Finset.univ.filter fun j ↦ Jhat j 0 = 0
  set D : ℝ := ∑ i ∈ B, Y i 0
  set S : ℝ := ∑ j ∈ N, (X j 0 - 1) * Y j 0
  constructor
  · rintro ⟨K, hF, hC, hD, hS⟩
    calc
      D = ∑ i ∈ B, ∑ j ∈ N, K i j := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact (sum_normal_eq_of_blocked hJ hF hD hS (Finset.mem_filter.mp hi).2).symm
      _ = ∑ j ∈ N, ∑ i ∈ B, K i j := Finset.sum_comm
      _ ≤ ∑ j ∈ N, ∑ i, K i j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ apply_nonneg_of_status hJ hD hS i j
      _ ≤ S := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        exact (isCapacityFeasible_iff_inflow_le_spare hJ hD hS).mp hC j
          (Finset.mem_filter.mp hj).2
  · intro hDS_le
    have hspare_nonneg : ∀ j, 0 ≤ (X j 0 - 1) * Y j 0 := fun j ↦
      mul_nonneg (sub_nonneg.mpr (hX j)) (hY j)
    have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ hY i
    rcases eq_or_lt_of_le hD_nonneg with hD0 | hDpos
    · refine ⟨0, ?_⟩
      have hY_blk_zero : ∀ i ∈ B, Y i 0 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hY i).mp hD0.symm
      have hDS0 : IsZeroDiag (0 : Matrix (Fin n) (Fin n) ℝ) ∧
          IsStatusConsistent Jhat (0 : Matrix (Fin n) (Fin n) ℝ) := by
        rw [isZeroDiag_and_isStatusConsistent_iff hJ]
        simp
      refine ⟨?_, ?_, hDS0.1, hDS0.2⟩
      · rw [isFlowConserved_iff_row_sum]
        intro i
        rcases hJ i with hi0 | hi1
        · simp [hi0]
        · have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1⟩
          simp [hi1, hY_blk_zero i hiB]
      · rw [isCapacityFeasible_iff_inflow_le_spare hJ hDS0.1 hDS0.2]
        intro j _
        simpa using hspare_nonneg j
    · have hSpos : 0 < S := lt_of_lt_of_le hDpos hDS_le
      let K : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
        if Jhat i 0 = 1 ∧ Jhat j 0 = 0 then Y i 0 * ((X j 0 - 1) * Y j 0) / S else 0
      refine ⟨K, ?_⟩
      have hDS : IsZeroDiag K ∧ IsStatusConsistent Jhat K := by
        rw [isZeroDiag_and_isStatusConsistent_iff hJ]
        refine ⟨?_, ?_, ?_⟩
        · intro i j
          dsimp [K]
          split_ifs
          · exact div_nonneg (mul_nonneg (hY i) (hspare_nonneg j)) hSpos.le
          · exact le_rfl
        · intro i j hi0
          rcases hJ i with _ | hi1
          · simp [K, hi0]
          · linarith
        · intro i j hj1
          simp [K, hj1]
      refine ⟨?_, ?_, hDS.1, hDS.2⟩
      · rw [isFlowConserved_iff_row_sum]
        intro i
        rcases hJ i with hi0 | hi1
        · simp [K, hi0]
        · have hrow : (∑ j, K i j) = ∑ j ∈ N, Y i 0 * ((X j 0 - 1) * Y j 0) / S := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [K, hi1]
          rw [hrow]
          have hcalc : (∑ j ∈ N, Y i 0 * ((X j 0 - 1) * Y j 0) / S) =
              (Y i 0 / S) * ∑ j ∈ N, (X j 0 - 1) * Y j 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          rw [hcalc]
          change (Y i 0 / S) * S = Jhat i 0 * Y i 0
          rw [hi1, one_mul, div_mul_cancel₀ _ hSpos.ne']
      · rw [isCapacityFeasible_iff_inflow_le_spare hJ hDS.1 hDS.2]
        intro j hj0
        have hcol : (∑ i, K i j) = ∑ i ∈ B, Y i 0 * ((X j 0 - 1) * Y j 0) / S := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [K, hj0]
        rw [hcol]
        have hcalc : (∑ i ∈ B, Y i 0 * ((X j 0 - 1) * Y j 0) / S) =
            (D / S) * ((X j 0 - 1) * Y j 0) := by
          change (∑ i ∈ B, Y i 0 * ((X j 0 - 1) * Y j 0) / S) =
            ((∑ i ∈ B, Y i 0) / S) * ((X j 0 - 1) * Y j 0)
          rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hcalc]
        have hfrac : D / S ≤ 1 := (div_le_one hSpos).mpr hDS_le
        nlinarith [hspare_nonneg j]

/-- Entrywise bounds $0 \le k_{i,j} \le y_i$ for every feasible traffic evacuation matrix $\bm{K}$
when $\bm{\hat{J}}$ is binary and $y_i \ge 0$. -/
theorem entry_bounds_of_isEvacuationFeasible {n : ℕ} {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hJ : IsBinaryCol Jhat) (hY : ∀ i, 0 ≤ Y i 0)
    (hK : IsEvacuationFeasible Jhat Y X K) (i j : Fin n) :
    0 ≤ K i j ∧ K i j ≤ Y i 0 := by
  rcases hK with ⟨hF, _, hD, hS⟩
  have hnonneg : ∀ a b, 0 ≤ K a b := apply_nonneg_of_status hJ hD hS
  refine ⟨hnonneg i j, ?_⟩
  rcases hJ i with hi0 | hi1
  · rw [apply_eq_zero_of_normal_left hD hS hi0 j]
    exact hY i
  · calc
      K i j ≤ ∑ b, K i b :=
        Finset.single_le_sum (fun b _ ↦ hnonneg i b) (Finset.mem_univ j)
      _ = Y i 0 := row_sum_eq_of_blocked hF hi1

/-- The feasible set `evacuationFeasibleSet Jhat Y X` is convex for any binary status column
$\bm{\hat{J}}$. -/
theorem convex_evacuationFeasibleSet {n : ℕ} {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ}
    (hJ : IsBinaryCol Jhat) :
    Convex ℝ (evacuationFeasibleSet Jhat Y X) := by
  intro K₁ hK₁ K₂ hK₂ a b ha hb hab
  rcases hK₁ with ⟨hF₁, hC₁, hD₁, hS₁⟩
  rcases hK₂ with ⟨hF₂, hC₂, hD₂, hS₂⟩
  have hDS₁ := (isZeroDiag_and_isStatusConsistent_iff hJ).mp ⟨hD₁, hS₁⟩
  have hDS₂ := (isZeroDiag_and_isStatusConsistent_iff hJ).mp ⟨hD₂, hS₂⟩
  have hDS : IsZeroDiag (a • K₁ + b • K₂) ∧ IsStatusConsistent Jhat (a • K₁ + b • K₂) := by
    rw [isZeroDiag_and_isStatusConsistent_iff hJ]
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      exact add_nonneg (mul_nonneg ha (hDS₁.1 i j)) (mul_nonneg hb (hDS₂.1 i j))
    · intro i j hi0
      simp [hDS₁.2.1 i j hi0, hDS₂.2.1 i j hi0]
    · intro i j hj1
      simp [hDS₁.2.2 i j hj1, hDS₂.2.2 i j hj1]
  refine ⟨?_, ?_, hDS.1, hDS.2⟩
  · rw [isFlowConserved_def] at hF₁ hF₂ ⊢
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, ← hF₁, ← hF₂, ← add_smul, hab, one_smul]
  · rw [isCapacityFeasible_def, entrywiseLE_iff] at hC₁ hC₂ ⊢
    intro j c
    have h1 := hC₁ j c
    have h2 := hC₂ j c
    simp only [Matrix.add_apply, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
    calc
      (Y ⊙ (onesCol n - Jhat)) j c + (a * (K₁ᵀ * Jhat) j c + b * (K₂ᵀ * Jhat) j c)
        = a * ((Y ⊙ (onesCol n - Jhat)) j c + (K₁ᵀ * Jhat) j c) +
            b * ((Y ⊙ (onesCol n - Jhat)) j c + (K₂ᵀ * Jhat) j c) := by
          linear_combination -hab * (Y ⊙ (onesCol n - Jhat)) j c
      _ ≤ a * (X ⊙ Y ⊙ (onesCol n - Jhat)) j c + b * (X ⊙ Y ⊙ (onesCol n - Jhat)) j c :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      _ = (X ⊙ Y ⊙ (onesCol n - Jhat)) j c := by
          linear_combination hab * (X ⊙ Y ⊙ (onesCol n - Jhat)) j c

/-- The feasible set `evacuationFeasibleSet Jhat Y X` is closed in $\mathbb{R}^{n \times n}$. -/
theorem isClosed_evacuationFeasibleSet {n : ℕ} (Jhat Y X : Matrix (Fin n) (Fin 1) ℝ) :
    IsClosed (evacuationFeasibleSet Jhat Y X) := by
  have hclosed_flow : IsClosed {K : Matrix (Fin n) (Fin n) ℝ | IsFlowConserved Jhat Y K} := by
    simp only [isFlowConserved_iff_row_sum]
    have h_eq : {K : Matrix (Fin n) (Fin n) ℝ | ∀ i, ∑ j, K i j = Jhat i 0 * Y i 0} =
        ⋂ i : Fin n, {K | ∑ j, K i j = Jhat i 0 * Y i 0} := by
      ext K
      simp
    rw [h_eq]
    refine isClosed_iInter fun i ↦ isClosed_eq ?_ continuous_const
    exact continuous_finsetSum _ fun j _ ↦ continuous_id.matrix_elem i j
  have hclosed_cap : IsClosed {K : Matrix (Fin n) (Fin n) ℝ | IsCapacityFeasible Jhat Y X K} := by
    simp only [isCapacityFeasible_def, entrywiseLE_iff]
    have h_eq : {K : Matrix (Fin n) (Fin n) ℝ |
        ∀ i c, (Y ⊙ (onesCol n - Jhat) + Kᵀ * Jhat) i c ≤
          (X ⊙ Y ⊙ (onesCol n - Jhat)) i c} =
        ⋂ i : Fin n, ⋂ c : Fin 1,
          {K | (Y ⊙ (onesCol n - Jhat) + Kᵀ * Jhat) i c ≤
            (X ⊙ Y ⊙ (onesCol n - Jhat)) i c} := by
      ext K
      simp
    rw [h_eq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun c ↦ isClosed_le ?_ continuous_const
    have hcont_mat : Continuous fun K : Matrix (Fin n) (Fin n) ℝ ↦
        Y ⊙ (onesCol n - Jhat) + Kᵀ * Jhat :=
      continuous_const.add (continuous_id.matrix_transpose.matrix_mul continuous_const)
    exact hcont_mat.matrix_elem i c
  have hclosed_diag : IsClosed {K : Matrix (Fin n) (Fin n) ℝ | IsZeroDiag K} := by
    have h_eq : {K : Matrix (Fin n) (Fin n) ℝ | IsZeroDiag K} =
        ⋂ i : Fin n, {K | K i i = 0} := by
      ext K
      simp [isZeroDiag_def]
    rw [h_eq]
    exact isClosed_iInter fun i ↦
      isClosed_eq (continuous_id.matrix_elem i i) continuous_const
  have hclosed_status : IsClosed {K : Matrix (Fin n) (Fin n) ℝ | IsStatusConsistent Jhat K} := by
    have h_eq : {K : Matrix (Fin n) (Fin n) ℝ | IsStatusConsistent Jhat K} =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j),
          ({K | Jhat i 0 = 0 → 0 ≤ K j i ∧ K i j = 0} ∩
           {K | Jhat i 0 = 1 → 0 ≤ K i j ∧ K j i = 0}) := by
      ext K
      simp [isStatusConsistent_def]
    rw [h_eq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
    refine IsClosed.inter ?_ ?_
    · by_cases hi0 : Jhat i 0 = 0
      · simp only [hi0, forall_true_left]
        exact (isClosed_le continuous_const (continuous_id.matrix_elem j i)).inter
          (isClosed_eq (continuous_id.matrix_elem i j) continuous_const)
      · simp [hi0]
    · by_cases hi1 : Jhat i 0 = 1
      · simp only [hi1, forall_true_left]
        exact (isClosed_le continuous_const (continuous_id.matrix_elem i j)).inter
          (isClosed_eq (continuous_id.matrix_elem j i) continuous_const)
      · simp [hi1]
  have h_all : evacuationFeasibleSet Jhat Y X =
      {K | IsFlowConserved Jhat Y K} ∩
        ({K | IsCapacityFeasible Jhat Y X K} ∩
          ({K | IsZeroDiag K} ∩ {K | IsStatusConsistent Jhat K})) := by
    ext K
    simp [isEvacuationFeasible_def]
  rw [h_all]
  exact hclosed_flow.inter (hclosed_cap.inter (hclosed_diag.inter hclosed_status))

/-- When $\bm{\hat{J}}$ is binary and passenger counts are nonnegative ($y_i \ge 0$), the feasible
set `evacuationFeasibleSet Jhat Y X` is compact in $\mathbb{R}^{n \times n}$. -/
theorem isCompact_evacuationFeasibleSet {n : ℕ} {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ}
    (hJ : IsBinaryCol Jhat) (hY : ∀ i, 0 ≤ Y i 0) :
    IsCompact (evacuationFeasibleSet Jhat Y X) := by
  let M : ℝ := ∑ i : Fin n, Y i 0
  have hbox_compact : IsCompact ((Set.Icc 0 M).matrix : Set (Matrix (Fin n) (Fin n) ℝ)) :=
    isCompact_Icc.matrix
  refine hbox_compact.of_isClosed_subset (isClosed_evacuationFeasibleSet Jhat Y X) ?_
  intro K hK i j
  have hb := entry_bounds_of_isEvacuationFeasible hJ hY hK i j
  refine ⟨hb.1, hb.2.trans ?_⟩
  exact Finset.single_le_sum (fun a _ ↦ hY a) (Finset.mem_univ i)

end Papers.arxiv_2503_05078
