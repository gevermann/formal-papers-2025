module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yasuyuki Ihara, "A Unified Column Generation and Elimination Method for Solving Large-Scale Set
Partitioning Problems", arXiv:2503.16652 (v1), https://arxiv.org/abs/2503.16652v1. Original paper
copyright (c) 2025 Yasuyuki Ihara, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2503_16652.SetPartitioning

/-!
# Box-Constrained Dual RMP (`DRMP2`) and Optimality-Preserving Column Elimination

Formalization under standard Lean axioms of the box-constrained dual Restricted Master Problem
and the column-elimination optimality preservation property from Section 3 of Yasuyuki Ihara, *A
Unified Column Generation and Elimination
Method for Solving Large-Scale Set Partitioning Problems* (`arXiv:2503.16652v1`).

## Main declarations

- **Normalized cost coefficients**:
  `IsNormalizedCost`, `isNormalizedCost_def`, `isNormalizedCost_iff`,
  `IsNormalizedCost.pos`, `IsNormalizedCost.nonneg`, `IsNormalizedCost.le_one`,
  `isNormalizedCost_one`.
- **Box-constrained dual Restricted Master Problem**:
  `IsDRMP2Feasible`, `isDRMP2Feasible_def`, `isDRMP2Feasible_iff`,
  `IsDRMP2Feasible.to_isDRMP1Feasible`, `IsDRMP2Feasible.nonneg`, `IsDRMP2Feasible.le_one`,
  `IsDRMP2Feasible.anti_cols`, `isDRMP2Feasible_zero_of_nonneg`,
  `IsDRMP2Optimal`, `isDRMP2Optimal_def`, `IsDRMP2Optimal_iff`,
  `IsDRMP2Optimal.isDRMP2Feasible`, `IsDRMP2Optimal.sum_le`,
  `drmp2OptVal`, `drmp2OptVal_def`, `drmp2OptVal_apply`,
  `IsDRMP2Optimal.sum_eq_drmp2OptVal`, `bddAbove_drmp2Obj`, `drmp2OptVal_le_card`,
  `exists_isDRMP2Optimal`, `drmp2OptVal_le_rmpLPOptVal`,
  `drmp2OptVal_anti_cols`.
- **Reduced-cost bounds**:
  `reducedCost_nonneg_of_isDRMP2Feasible`, `reducedCost_le_one_of_isDRMP2Feasible`,
  `one_le_reducedCost_iff_eq_one`, `one_le_reducedCost_iff_cost_eq_one_and_mulVec_eq_zero`,
  `one_le_reducedCost_incidenceMatrix_iff`.
- **Slack-relaxed primal LP duality and elimination optimality preservation**:
  `IsDRMP2PrimalFeasible`, `isDRMP2PrimalFeasible_def`, `isDRMP2PrimalFeasible_iff`,
  `drmp2_weak_duality`, `isDRMP2Optimal_sdiff_of_one_le_reducedCost`,
  `drmp2OptVal_sdiff_eq_of_one_le_reducedCost`.
- **`Fin 3` positive and negative benchmark witnesses**:
  `exists_isDRMP2Optimal_fin3`, `exists_not_isDRMP2Optimal_fin3`.

## Source correspondence

Corresponds to Section 3 (`CGD_SPP_main.tex`, lines 164–203 and
218–220) of `arXiv:2503.16652v1`:
- Standing cost assumption `0 < c_j \le 1` (`IsNormalizedCost`).
- Section 3 Item 1 and `\label{DRMP2}`: restricting dual variables to `[0, 1]^M`
  (`IsDRMP2Feasible`, `IsDRMP2Optimal`, `drmp2OptVal`), unconditional attainment over compact
  polytopes even when `K` is not SPP-feasible (`exists_isDRMP2Optimal`), and comparison with
  unconstrained `DRMP1` (`drmp2OptVal_le_rmpLPOptVal`).
- Section 3 Item 3 and `\label{eq:elicondi}`: reduced-cost upper bound `\widehat{c}_j \le 1`,
  characterization of `\widehat{c}_j \ge 1` as `c_j = 1` with zero dual support on `U_j`
  (`one_le_reducedCost_incidenceMatrix_iff`), and LP complementary-slackness proof that removing
  columns with `\widehat{c}_j \ge 1` preserves the `DRMP2`-dualized RMP optimal value and dual
  optimality (`isDRMP2Optimal_sdiff_of_one_le_reducedCost`,
  `drmp2OptVal_sdiff_eq_of_one_le_reducedCost`).

## Formalization Notes

- Section 3 Item 3 states that removing columns with `\widehat{c}_j \ge 1` "preserves the
  optimality of the RMP solution." For the box-constrained dual `\label{DRMP2}` (whose primal LP
  relaxes `A[:, K] x_K = 1` to `A[:, K] x_K + s \ge 1, x_K \ge 0, s \ge 0`), every eliminated column
  has `\widehat{c}_j \ge 1 > 0` and hence vanishes in every primal optimal solution by
  complementary slackness, preserving `drmp2OptVal` (`drmp2OptVal_sdiff_eq_of_one_le_reducedCost`).
  For the equality-constrained 0-1 Set Partitioning Problem (`A[:, K] x_K = 1`), elimination can
  temporarily drop columns needed for integer feasibility, which is why Step 3 of
  `\label{alg:ColGenEli}` restores `K \gets K \cup K_{\mathrm{ini}}`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2503_16652

open Optimization

/-! ### Normalized cost coefficients `0 < c_j ≤ 1` -/

section NormalizedCost

variable {J : Type*}

/-- Standing cost normalization hypothesis of Section 3: every
column cost satisfies `0 < c j ∧ c j ≤ 1`. -/
def IsNormalizedCost (c : J → ℝ) : Prop :=
  ∀ j, 0 < c j ∧ c j ≤ 1

lemma isNormalizedCost_def (c : J → ℝ) :
    IsNormalizedCost c = (∀ j, 0 < c j ∧ c j ≤ 1) := rfl

@[simp, grind =]
lemma isNormalizedCost_iff {c : J → ℝ} :
    IsNormalizedCost c ↔ ∀ j, 0 < c j ∧ c j ≤ 1 := Iff.rfl

/-- Under `IsNormalizedCost c`, every column cost `c j` is strictly positive. -/
theorem IsNormalizedCost.pos {c : J → ℝ} (hc : IsNormalizedCost c) (j : J) : 0 < c j :=
  (hc j).1

/-- Under `IsNormalizedCost c`, every column cost `c j` is nonnegative. -/
theorem IsNormalizedCost.nonneg {c : J → ℝ} (hc : IsNormalizedCost c) (j : J) : 0 ≤ c j :=
  (hc j).1.le

/-- Under `IsNormalizedCost c`, every column cost `c j` is at most `1`. -/
theorem IsNormalizedCost.le_one {c : J → ℝ} (hc : IsNormalizedCost c) (j : J) : c j ≤ 1 :=
  (hc j).2

/-- The constant unit cost vector `fun _ ↦ (1 : ℝ)` is normalized. -/
theorem isNormalizedCost_one (J : Type*) : IsNormalizedCost (fun _ : J ↦ (1 : ℝ)) :=
  fun _ ↦ ⟨zero_lt_one, le_rfl⟩

end NormalizedCost

/-! ### Box-constrained dual Restricted Master Problem -/

section DRMP2

variable {I J : Type*} [Fintype I]

/-- Dual feasibility for `\label{DRMP2}` on column subset `K : Finset J`: `y : I → ℝ` satisfies
`A[:, K]ᵀ *ᵥ y ≤ c_K` (`IsDRMP1Feasible`) together with box bounds `0 ≤ y i ∧ y i ≤ 1` for all
`i : I`. -/
def IsDRMP2Feasible (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) (y : I → ℝ) : Prop :=
  IsDRMP1Feasible A c K y ∧ ∀ i, 0 ≤ y i ∧ y i ≤ 1

lemma isDRMP2Feasible_def (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) (y : I → ℝ) :
    IsDRMP2Feasible A c K y = (IsDRMP1Feasible A c K y ∧ ∀ i, 0 ≤ y i ∧ y i ≤ 1) := rfl

@[simp, grind =]
lemma isDRMP2Feasible_iff {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J} {y : I → ℝ} :
    IsDRMP2Feasible A c K y ↔ IsDRMP1Feasible A c K y ∧ ∀ i, 0 ≤ y i ∧ y i ≤ 1 := Iff.rfl

/-- Every `DRMP2`-feasible dual vector is `DRMP1`-feasible. -/
theorem IsDRMP2Feasible.to_isDRMP1Feasible {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    {y : I → ℝ} (hy : IsDRMP2Feasible A c K y) : IsDRMP1Feasible A c K y :=
  hy.1

/-- Every `DRMP2`-feasible dual vector is componentwise nonnegative. -/
theorem IsDRMP2Feasible.nonneg {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J} {y : I → ℝ}
    (hy : IsDRMP2Feasible A c K y) (i : I) : 0 ≤ y i :=
  (hy.2 i).1

/-- Every `DRMP2`-feasible dual vector is componentwise bounded above by `1`. -/
theorem IsDRMP2Feasible.le_one {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J} {y : I → ℝ}
    (hy : IsDRMP2Feasible A c K y) (i : I) : y i ≤ 1 :=
  (hy.2 i).2

/-- Shrinking the column set `K₁ ⊆ K₂` preserves `IsDRMP2Feasible`. -/
theorem IsDRMP2Feasible.anti_cols {A : Matrix I J ℝ} {c : J → ℝ} {K₁ K₂ : Finset J}
    (hSub : K₁ ⊆ K₂) {y : I → ℝ} (hy : IsDRMP2Feasible A c K₂ y) :
    IsDRMP2Feasible A c K₁ y := by
  rw [isDRMP2Feasible_iff, isDRMP1Feasible_iff] at hy ⊢
  exact ⟨fun j hj ↦ hy.1 j (hSub hj), hy.2⟩

/-- Whenever `0 ≤ c j` for all `j ∈ K`, the zero dual vector `0 : I → ℝ` is `DRMP2`-feasible
regardless of whether `K` covers the rows. -/
theorem isDRMP2Feasible_zero_of_nonneg {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    (hc : ∀ j ∈ K, 0 ≤ c j) : IsDRMP2Feasible A c K 0 := by
  rw [isDRMP2Feasible_iff]
  exact ⟨isDRMP1Feasible_zero_of_nonneg hc, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- Dual optimality for `\label{DRMP2}` on column subset `K`: `y` is `DRMP2`-feasible and maximizes
`∑ i, y i` over all `DRMP2`-feasible vectors. -/
def IsDRMP2Optimal (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) (y : I → ℝ) : Prop :=
  IsDRMP2Feasible A c K y ∧ ∀ y', IsDRMP2Feasible A c K y' → ∑ i, y' i ≤ ∑ i, y i

lemma isDRMP2Optimal_def (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) (y : I → ℝ) :
    IsDRMP2Optimal A c K y =
      (IsDRMP2Feasible A c K y ∧ ∀ y', IsDRMP2Feasible A c K y' → ∑ i, y' i ≤ ∑ i, y i) := rfl

@[simp, grind =]
lemma isDRMP2Optimal_iff {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J} {y : I → ℝ} :
    IsDRMP2Optimal A c K y ↔
      IsDRMP2Feasible A c K y ∧ ∀ y', IsDRMP2Feasible A c K y' → ∑ i, y' i ≤ ∑ i, y i :=
  Iff.rfl

/-- Every `DRMP2`-optimal dual vector is `DRMP2`-feasible. -/
theorem IsDRMP2Optimal.isDRMP2Feasible {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J} {y : I → ℝ}
    (hy : IsDRMP2Optimal A c K y) : IsDRMP2Feasible A c K y :=
  hy.1

/-- `DRMP2` optimality upper-bounds `∑ i, y' i` for every `DRMP2`-feasible vector `y'`. -/
theorem IsDRMP2Optimal.sum_le {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J} {y y' : I → ℝ}
    (hy : IsDRMP2Optimal A c K y) (hy' : IsDRMP2Feasible A c K y') : ∑ i, y' i ≤ ∑ i, y i :=
  hy.2 y' hy'

/-- Optimal objective value of `\label{DRMP2}` on column subset `K`. -/
noncomputable def drmp2OptVal (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) : ℝ :=
  sSup ((fun y : I → ℝ ↦ ∑ i, y i) '' {y : I → ℝ | IsDRMP2Feasible A c K y})

lemma drmp2OptVal_def (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) :
    drmp2OptVal A c K =
      sSup ((fun y : I → ℝ ↦ ∑ i, y i) '' {y : I → ℝ | IsDRMP2Feasible A c K y}) := rfl

@[simp, grind =]
lemma drmp2OptVal_apply (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) :
    drmp2OptVal A c K =
      sSup ((fun y : I → ℝ ↦ ∑ i, y i) '' {y : I → ℝ | IsDRMP2Feasible A c K y}) := rfl

/-- Any `DRMP2`-optimal vector `y` achieves `∑ i, y i = drmp2OptVal A c K`. -/
theorem IsDRMP2Optimal.sum_eq_drmp2OptVal {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    {y : I → ℝ} (hy : IsDRMP2Optimal A c K y) :
    ∑ i, y i = drmp2OptVal A c K :=
  (show IsGreatest ((fun y' : I → ℝ ↦ ∑ i, y' i) '' {y' | IsDRMP2Feasible A c K y'})
      (∑ i, y i) from
    ⟨⟨y, hy.isDRMP2Feasible, rfl⟩,
      by rintro _ ⟨y', hy', rfl⟩; exact hy.sum_le hy'⟩).csSup_eq.symm

/-- The `DRMP2` objective image is bounded above by `Fintype.card I`. -/
theorem bddAbove_drmp2Obj (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) :
    BddAbove ((fun y : I → ℝ ↦ ∑ i, y i) '' {y : I → ℝ | IsDRMP2Feasible A c K y}) := by
  refine ⟨(Fintype.card I : ℝ), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  calc ∑ i : I, y i ≤ ∑ _ : I, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ (hy : IsDRMP2Feasible A c K y).le_one i
    _ = (Fintype.card I : ℝ) := by simp

/-- Whenever `0 ≤ c j` for all `j ∈ K`, `drmp2OptVal A c K ≤ Fintype.card I`. -/
theorem drmp2OptVal_le_card {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    (hc : ∀ j ∈ K, 0 ≤ c j) : drmp2OptVal A c K ≤ (Fintype.card I : ℝ) := by
  have h0 : IsDRMP2Feasible A c K 0 := isDRMP2Feasible_zero_of_nonneg hc
  have hNe : ((fun y : I → ℝ ↦ ∑ i, y i) '' {y | IsDRMP2Feasible A c K y}).Nonempty :=
    ⟨0, 0, h0, by simp⟩
  refine csSup_le hNe ?_
  rintro _ ⟨y, hy, rfl⟩
  calc ∑ i : I, y i ≤ ∑ _ : I, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ (hy : IsDRMP2Feasible A c K y).le_one i
    _ = (Fintype.card I : ℝ) := by simp

private lemma isCompact_setOf_isDRMP2Feasible (A : Matrix I J ℝ) (c : J → ℝ) (K : Finset J) :
    IsCompact {y : I → ℝ | IsDRMP2Feasible A c K y} := by
  have hEq : {y : I → ℝ | IsDRMP2Feasible A c K y} =
      (Set.univ.pi fun _ : I ↦ Set.Icc (0 : ℝ) 1) ∩
        ⋂ j ∈ K, {y : I → ℝ | (Aᵀ *ᵥ y) j ≤ c j} := by
    ext y
    simp only [Set.mem_ofPred_eq, isDRMP2Feasible_iff, isDRMP1Feasible_iff, Set.mem_inter_iff,
      Set.mem_univ_pi, Set.mem_Icc, Set.mem_iInter]
    tauto
  rw [hEq]
  refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right ?_
  refine isClosed_biInter fun j _ ↦ ?_
  have hCont : Continuous fun y : I → ℝ ↦ (Aᵀ *ᵥ y) j := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  exact isClosed_le hCont continuous_const

/-- Unconditional attainment for `\label{DRMP2}`: whenever `0 ≤ c j` for all `j ∈ K`, there exists
a `DRMP2`-optimal dual solution `y` attaining `∑ i, y i = drmp2OptVal A c K`, even when `K` is
empty or fails to cover `I`. -/
theorem exists_isDRMP2Optimal {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    (hc : ∀ j ∈ K, 0 ≤ c j) :
    ∃ y : I → ℝ, IsDRMP2Optimal A c K y ∧ ∑ i, y i = drmp2OptVal A c K := by
  have hComp := isCompact_setOf_isDRMP2Feasible A c K
  have h0 : IsDRMP2Feasible A c K 0 := isDRMP2Feasible_zero_of_nonneg hc
  have hNe : {y : I → ℝ | IsDRMP2Feasible A c K y}.Nonempty := ⟨0, h0⟩
  have hCont : Continuous fun y : I → ℝ ↦ ∑ i, y i := by fun_prop
  obtain ⟨y, hyMem, hyMax⟩ := hComp.exists_isMaxOn hNe hCont.continuousOn
  have hyOpt : IsDRMP2Optimal A c K y := ⟨hyMem, fun y' hy' ↦ hyMax hy'⟩
  exact ⟨y, hyOpt, hyOpt.sum_eq_drmp2OptVal⟩

/-- Whenever the Restricted Master Problem LP relaxation on `K` is primal feasible and `0 ≤ c j`
for all `j ∈ K`, the box-constrained `DRMP2` optimal value never exceeds `rmpLPOptVal A c K`. -/
theorem drmp2OptVal_le_rmpLPOptVal {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    (hFeas : ∃ xK, IsRMPPrimalFeasible A K xK) (hc : ∀ j ∈ K, 0 ≤ c j) :
    drmp2OptVal A c K ≤ rmpLPOptVal A c K := by
  obtain ⟨y₂, hy₂, hEq₂⟩ := exists_isDRMP2Optimal (A := A) hc
  obtain ⟨_, y₁, -, hy₁, -⟩ := exists_isRMPPrimalOptimal_and_isDRMP1Optimal hFeas hc
  rw [← hEq₂, ← hy₁.sum_eq_rmpLPOptVal]
  exact hy₁.sum_le hy₂.isDRMP2Feasible.to_isDRMP1Feasible

/-- Enlarging `K₁ ⊆ K₂` monotonically lowers `drmp2OptVal A c` whenever `0 ≤ c j` for all
`j ∈ K₂`. -/
theorem drmp2OptVal_anti_cols {A : Matrix I J ℝ} {c : J → ℝ} {K₁ K₂ : Finset J}
    (hSub : K₁ ⊆ K₂) (hc : ∀ j ∈ K₂, 0 ≤ c j) :
    drmp2OptVal A c K₂ ≤ drmp2OptVal A c K₁ := by
  obtain ⟨y₂, hy₂, hEq₂⟩ := exists_isDRMP2Optimal (A := A) hc
  obtain ⟨y₁, hy₁, hEq₁⟩ := exists_isDRMP2Optimal (A := A) fun j hj ↦ hc j (hSub hj)
  rw [← hEq₂, ← hEq₁]
  exact hy₁.sum_le (hy₂.isDRMP2Feasible.anti_cols hSub)

end DRMP2

/-! ### Reduced-cost bounds -/

section ReducedCostBounds

variable {I J : Type*} [Fintype I]

/-- For any column `j ∈ K` and `DRMP2`-feasible dual vector `y`, `0 ≤ reducedCost A c y j`. -/
theorem reducedCost_nonneg_of_isDRMP2Feasible {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    {y : I → ℝ} (hy : IsDRMP2Feasible A c K y) {j : J} (hj : j ∈ K) :
    0 ≤ reducedCost A c y j := by
  rw [reducedCost_apply, sub_nonneg]
  exact isDRMP1Feasible_iff.mp hy.to_isDRMP1Feasible j hj

/-- When `A` has nonnegative entries, `c j ≤ 1`, and `y` is `DRMP2`-feasible, the reduced cost
satisfies `reducedCost A c y j ≤ 1` for every column `j : J`. -/
theorem reducedCost_le_one_of_isDRMP2Feasible {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    {y : I → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hy : IsDRMP2Feasible A c K y) {j : J} (hcj : c j ≤ 1) :
    reducedCost A c y j ≤ 1 := by
  rw [reducedCost_apply]
  have hNonneg : 0 ≤ (Aᵀ *ᵥ y) j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hA i j) (hy.nonneg i)
  linarith

/-- Under `0 ≤ A i j`, `c j ≤ 1`, and `IsDRMP2Feasible A c K y`, the elimination condition
`1 ≤ reducedCost A c y j` holds if and only if `reducedCost A c y j = 1`. -/
theorem one_le_reducedCost_iff_eq_one {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    {y : I → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hy : IsDRMP2Feasible A c K y) {j : J} (hcj : c j ≤ 1) :
    1 ≤ reducedCost A c y j ↔ reducedCost A c y j = 1 :=
  ⟨fun h ↦ le_antisymm (reducedCost_le_one_of_isDRMP2Feasible hA hy hcj) h, fun h ↦ h.ge⟩

/-- Under `0 ≤ A i j`, `c j ≤ 1`, and `IsDRMP2Feasible A c K y`, `1 ≤ reducedCost A c y j` holds
if and only if `c j = 1` and `(Aᵀ *ᵥ y) j = 0`. -/
theorem one_le_reducedCost_iff_cost_eq_one_and_mulVec_eq_zero {A : Matrix I J ℝ} {c : J → ℝ}
    {K : Finset J} {y : I → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hy : IsDRMP2Feasible A c K y)
    {j : J} (hcj : c j ≤ 1) :
    1 ≤ reducedCost A c y j ↔ c j = 1 ∧ (Aᵀ *ᵥ y) j = 0 := by
  have hNonneg : 0 ≤ (Aᵀ *ᵥ y) j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hA i j) (hy.nonneg i)
  rw [reducedCost_apply]
  constructor
  · intro h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hc1, hMul0⟩
    linarith

/-- On a `{0, 1}`-incidence matrix `incidenceMatrix U`, under `c j ≤ 1` and `IsDRMP2Feasible`,
`1 ≤ reducedCost (incidenceMatrix U) c y j` holds if and only if `c j = 1` and `y i = 0` for
every row `i ∈ U j`. -/
theorem one_le_reducedCost_incidenceMatrix_iff {U : J → Set I} {c : J → ℝ} {K : Finset J}
    {y : I → ℝ} (hy : IsDRMP2Feasible (incidenceMatrix U) c K y) {j : J} (hcj : c j ≤ 1) :
    1 ≤ reducedCost (incidenceMatrix U) c y j ↔ c j = 1 ∧ ∀ i ∈ U j, y i = 0 := by
  rw [one_le_reducedCost_iff_cost_eq_one_and_mulVec_eq_zero (incidenceMatrix_apply_nonneg U) hy hcj,
    incidenceMatrix_transpose_mulVec]
  refine and_congr_right fun _ ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
    by_cases hi : i ∈ U j <;> simp [hi, hy.nonneg i]]
  refine ⟨fun h i hi ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi0 := h i (Finset.mem_univ i)
    rwa [Set.indicator_of_mem hi] at hi0
  · by_cases hi : i ∈ U j
    · rw [Set.indicator_of_mem hi, h i hi]
    · rw [Set.indicator_of_notMem hi]

end ReducedCostBounds

/-! ### Slack-relaxed primal LP duality and elimination optimality preservation -/

section EliminationOptimality

variable {I J : Type*}

/-- Primal feasibility for the slack-relaxed RMP LP dualized by `\label{DRMP2}`:
`xK : K → ℝ` and `s : I → ℝ` satisfy `xK ≥ 0`, `s ≥ 0`, and
`1 ≤ (submatrixCols A K *ᵥ xK) i + s i` for all `i : I`. -/
def IsDRMP2PrimalFeasible (A : Matrix I J ℝ) (K : Finset J) (xK : K → ℝ) (s : I → ℝ) : Prop :=
  (∀ k, 0 ≤ xK k) ∧ (∀ i, 0 ≤ s i) ∧ ∀ i, 1 ≤ (submatrixCols A K *ᵥ xK) i + s i

lemma isDRMP2PrimalFeasible_def (A : Matrix I J ℝ) (K : Finset J) (xK : K → ℝ) (s : I → ℝ) :
    IsDRMP2PrimalFeasible A K xK s =
      ((∀ k, 0 ≤ xK k) ∧ (∀ i, 0 ≤ s i) ∧ ∀ i, 1 ≤ (submatrixCols A K *ᵥ xK) i + s i) := rfl

@[simp, grind =]
lemma isDRMP2PrimalFeasible_iff {A : Matrix I J ℝ} {K : Finset J} {xK : K → ℝ} {s : I → ℝ} :
    IsDRMP2PrimalFeasible A K xK s ↔
      (∀ k, 0 ≤ xK k) ∧ (∀ i, 0 ≤ s i) ∧ ∀ i, 1 ≤ (submatrixCols A K *ᵥ xK) i + s i := Iff.rfl

variable [Fintype I]

private noncomputable def drmp2BlockMatrix (A : Matrix I J ℝ) (K : Finset J) :
    Matrix I (K ⊕ I) ℝ :=
  fun i col ↦ match col with
    | Sum.inl k => submatrixCols A K i k
    | Sum.inr i' => @ite ℝ (i = i') (Classical.decEq I i i') 1 0

private def drmp2BlockCost (c : J → ℝ) (K : Finset J) : K ⊕ I → ℝ :=
  Sum.elim (restrictVec K c) (fun _ ↦ 1)

private lemma drmp2BlockMatrix_mulVec (A : Matrix I J ℝ) (K : Finset J) (w : K ⊕ I → ℝ) (i : I) :
    (drmp2BlockMatrix A K *ᵥ w) i =
      (submatrixCols A K *ᵥ (w ∘ Sum.inl)) i + w (Sum.inr i) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, drmp2BlockMatrix,
    Function.comp_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma isIneqPrimalFeasible_drmp2Block_iff {A : Matrix I J ℝ} {K : Finset J}
    {w : K ⊕ I → ℝ} :
    LinearProgramming.IsIneqPrimalFeasible (drmp2BlockMatrix A K) 1 w ↔
      IsDRMP2PrimalFeasible A K (w ∘ Sum.inl) (w ∘ Sum.inr) := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, isDRMP2PrimalFeasible_iff]
  simp only [drmp2BlockMatrix_mulVec, Sum.forall, Function.comp_apply, Pi.one_apply]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h3, h1, h2⟩⟩

private lemma isIneqDualFeasible_drmp2Block_iff {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J}
    {y : I → ℝ} :
    LinearProgramming.IsIneqDualFeasible (drmp2BlockMatrix A K) (drmp2BlockCost c K) y ↔
      IsDRMP2Feasible A c K y := by
  rw [LinearProgramming.isIneqDualFeasible_iff, isDRMP2Feasible_iff, isDRMP1Feasible_iff]
  have hTransL : ∀ k : K, ((drmp2BlockMatrix A K)ᵀ *ᵥ y) (Sum.inl k) = (Aᵀ *ᵥ y) k.1 := fun k ↦ by
    simp [drmp2BlockMatrix, Matrix.mulVec, dotProduct]
  have hTransR : ∀ i : I, ((drmp2BlockMatrix A K)ᵀ *ᵥ y) (Sum.inr i) = y i := fun i ↦ by
    simp [drmp2BlockMatrix, Matrix.mulVec, dotProduct, eq_comm]
  simp only [Sum.forall, hTransL, hTransR, drmp2BlockCost, Sum.elim_inl, Sum.elim_inr,
    restrictVec_apply, Subtype.forall]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun i ↦ ⟨h3 i, h2 i⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun i ↦ (h2 i).2⟩, fun i ↦ (h2 i).1⟩⟩

/-- Weak LP duality for `\label{DRMP2}`: for any `IsDRMP2PrimalFeasible A K xK s` and
`IsDRMP2Feasible A c K y`, `∑ i, y i ≤ restrictVec K c ⬝ᵥ xK + ∑ i, s i`. -/
theorem drmp2_weak_duality {A : Matrix I J ℝ} {c : J → ℝ} {K : Finset J} {xK : K → ℝ}
    {s y : I → ℝ} (hP : IsDRMP2PrimalFeasible A K xK s) (hD : IsDRMP2Feasible A c K y) :
    ∑ i, y i ≤ restrictVec K c ⬝ᵥ xK + ∑ i, s i := by
  have hP' : LinearProgramming.IsIneqPrimalFeasible (drmp2BlockMatrix A K) 1 (Sum.elim xK s) :=
    isIneqPrimalFeasible_drmp2Block_iff.mpr hP
  have hD' : LinearProgramming.IsIneqDualFeasible (drmp2BlockMatrix A K) (drmp2BlockCost c K) y :=
    isIneqDualFeasible_drmp2Block_iff.mpr hD
  have hWeak := LinearProgramming.ineq_weak_duality hP' hD'
  simpa [drmp2BlockCost, one_dotProduct, dotProduct, Fintype.sum_sum_type] using hWeak

private lemma exists_primalWitness_of_isDRMP2Optimal {A : Matrix I J ℝ} {c : J → ℝ}
    {K : Finset J} {y : I → ℝ} (hc : ∀ j ∈ K, 0 ≤ c j) (hy : IsDRMP2Optimal A c K y) :
    ∃ (xK : K → ℝ) (s : I → ℝ),
      IsDRMP2PrimalFeasible A K xK s ∧
        restrictVec K c ⬝ᵥ xK + ∑ i, s i = ∑ i, y i ∧
        ∀ k : K, reducedCost A c y k.1 * xK k = 0 := by
  have hP0 : ∃ w, LinearProgramming.IsIneqPrimalFeasible (drmp2BlockMatrix A K) 1 w := by
    refine ⟨Sum.elim 0 1, isIneqPrimalFeasible_drmp2Block_iff.mpr ?_⟩
    refine ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one, fun i ↦ ?_⟩
    simp
  have hD0 : ∃ y₀, LinearProgramming.IsIneqDualFeasible (drmp2BlockMatrix A K)
      (drmp2BlockCost c K) y₀ :=
    ⟨0, isIneqDualFeasible_drmp2Block_iff.mpr (isDRMP2Feasible_zero_of_nonneg hc)⟩
  obtain ⟨wStar, yStar, hwOpt, hyOpt, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP0 hD0
  have hwFeas := isIneqPrimalFeasible_drmp2Block_iff.mp hwOpt.isIneqPrimalFeasible
  have hyStarFeas := isIneqDualFeasible_drmp2Block_iff.mp hyOpt.isIneqDualFeasible
  have hyStarOpt : IsDRMP2Optimal A c K yStar :=
    ⟨hyStarFeas, fun y' hy' ↦ by
      have hLe := hyOpt.dotProduct_le (isIneqDualFeasible_drmp2Block_iff.mpr hy')
      simpa [one_dotProduct] using hLe⟩
  have hSumEq : ∑ i, yStar i = ∑ i, y i :=
    le_antisymm (hy.sum_le hyStarFeas) (hyStarOpt.sum_le hy.isDRMP2Feasible)
  have hObjEq : restrictVec K c ⬝ᵥ (wStar ∘ Sum.inl) + ∑ i, (wStar ∘ Sum.inr) i = ∑ i, y i := by
    have h1 : drmp2BlockCost c K ⬝ᵥ wStar = (1 : I → ℝ) ⬝ᵥ yStar := hEq
    simpa [drmp2BlockCost, one_dotProduct, dotProduct, Fintype.sum_sum_type, hSumEq] using h1
  have hCS := (LinearProgramming.ineq_complementary_slackness_iff hwOpt.isIneqPrimalFeasible
    (isIneqDualFeasible_drmp2Block_iff.mpr hy.isDRMP2Feasible)).mp (by
      simpa [drmp2BlockCost, one_dotProduct, dotProduct, Fintype.sum_sum_type] using hObjEq)
  refine ⟨wStar ∘ Sum.inl, wStar ∘ Sum.inr, hwFeas, hObjEq, fun k ↦ ?_⟩
  have hCSk := hCS.1 (Sum.inl k)
  have hSlack : LinearProgramming.dualSlack (drmp2BlockMatrix A K) (drmp2BlockCost c K) y
      (Sum.inl k) = reducedCost A c y k.1 := by
    simp [LinearProgramming.dualSlack_apply, reducedCost_apply, drmp2BlockMatrix, drmp2BlockCost,
      Matrix.mulVec, dotProduct]
  rwa [hSlack] at hCSk

private lemma sum_sdiff_eq_sum_of_zero {J : Type*} [DecidableEq J] (K E : Finset J)
    (f : J → ℝ) (hZero : ∀ j ∈ K, j ∈ E → f j = 0) :
    ∑ j ∈ K \ E, f j = ∑ j ∈ K, f j := by
  refine Finset.sum_subset Finset.sdiff_subset fun j hjK hjNot ↦ ?_
  have hjE : j ∈ E := by
    by_contra hNotE
    exact hjNot (Finset.mem_sdiff.mpr ⟨hjK, hNotE⟩)
  exact hZero j hjK hjE

/-- Optimality-preserving column elimination (Section 3 Item 3 of `arXiv:2503.16652v1`): if
`0 ≤ c j` for all `j ∈ K`, `y` is `DRMP2`-optimal on `K`, and `E ⊆ K` consists of columns with
`1 ≤ reducedCost A c y j`, then `y` remains `DRMP2`-optimal on `K \ E`. -/
theorem isDRMP2Optimal_sdiff_of_one_le_reducedCost [DecidableEq J] {A : Matrix I J ℝ}
    {c : J → ℝ} {K E : Finset J} {y : I → ℝ} (hc : ∀ j ∈ K, 0 ≤ c j)
    (hy : IsDRMP2Optimal A c K y) (hE : ∀ j ∈ E, 1 ≤ reducedCost A c y j) :
    IsDRMP2Optimal A c (K \ E) y := by
  obtain ⟨xK, s, hP, hObjEq, hCS⟩ := exists_primalWitness_of_isDRMP2Optimal hc hy
  let xKE : (K \ E : Finset J) → ℝ := fun k ↦ xK ⟨k.1, (Finset.mem_sdiff.mp k.2).1⟩
  have hxZero : ∀ k : K, k.1 ∈ E → xK k = 0 := fun k hkE ↦ by
    have hPos : 0 < reducedCost A c y k.1 := lt_of_lt_of_le zero_lt_one (hE k.1 hkE)
    exact (mul_eq_zero.mp (hCS k)).resolve_left hPos.ne'
  have hSumMul : ∀ i : I,
      (submatrixCols A (K \ E) *ᵥ xKE) i = (submatrixCols A K *ᵥ xK) i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, submatrixCols_apply, xKE]
    let g : J → ℝ := fun j ↦ A i j * (if hj : j ∈ K then xK ⟨j, hj⟩ else 0)
    have hLHS : ∑ k : (K \ E : Finset J), A i k.1 * xK ⟨k.1, (Finset.mem_sdiff.mp k.2).1⟩ =
        ∑ j ∈ K \ E, g j := by
      rw [← (K \ E).sum_coe_sort g]
      refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
      have hjK : j ∈ K := (Finset.mem_sdiff.mp hj).1
      simp [g, hjK]
    have hRHS : ∑ k : K, A i k.1 * xK k = ∑ j ∈ K, g j := by
      rw [← K.sum_coe_sort g]
      refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
      simp [g, hj]
    rw [hLHS, hRHS]
    exact sum_sdiff_eq_sum_of_zero K E g fun j hjK hjE ↦ by
      simp [g, hjK, hxZero ⟨j, hjK⟩ hjE]
  have hCostEq : restrictVec (K \ E) c ⬝ᵥ xKE = restrictVec K c ⬝ᵥ xK := by
    simp only [dotProduct, restrictVec_apply, xKE]
    let g : J → ℝ := fun j ↦ c j * (if hj : j ∈ K then xK ⟨j, hj⟩ else 0)
    have hLHS : ∑ k : (K \ E : Finset J), c k.1 * xK ⟨k.1, (Finset.mem_sdiff.mp k.2).1⟩ =
        ∑ j ∈ K \ E, g j := by
      rw [← (K \ E).sum_coe_sort g]
      refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
      have hjK : j ∈ K := (Finset.mem_sdiff.mp hj).1
      simp [g, hjK]
    have hRHS : ∑ k : K, c k.1 * xK k = ∑ j ∈ K, g j := by
      rw [← K.sum_coe_sort g]
      refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
      simp [g, hj]
    rw [hLHS, hRHS]
    exact sum_sdiff_eq_sum_of_zero K E g fun j hjK hjE ↦ by
      simp [g, hjK, hxZero ⟨j, hjK⟩ hjE]
  have hPKE : IsDRMP2PrimalFeasible A (K \ E) xKE s := by
    refine ⟨fun k ↦ hP.1 _, hP.2.1, fun i ↦ ?_⟩
    rw [hSumMul i]
    exact hP.2.2 i
  refine ⟨hy.isDRMP2Feasible.anti_cols Finset.sdiff_subset, fun y' hy' ↦ ?_⟩
  calc ∑ i, y' i ≤ restrictVec (K \ E) c ⬝ᵥ xKE + ∑ i, s i := drmp2_weak_duality hPKE hy'
    _ = restrictVec K c ⬝ᵥ xK + ∑ i, s i := by rw [hCostEq]
    _ = ∑ i, y i := hObjEq

/-- Removing columns with `1 ≤ reducedCost A c y j` leaves `drmp2OptVal` invariant. -/
theorem drmp2OptVal_sdiff_eq_of_one_le_reducedCost [DecidableEq J] {A : Matrix I J ℝ}
    {c : J → ℝ} {K E : Finset J} {y : I → ℝ} (hc : ∀ j ∈ K, 0 ≤ c j)
    (hy : IsDRMP2Optimal A c K y) (hE : ∀ j ∈ E, 1 ≤ reducedCost A c y j) :
    drmp2OptVal A c (K \ E) = drmp2OptVal A c K := by
  rw [← (isDRMP2Optimal_sdiff_of_one_le_reducedCost hc hy hE).sum_eq_drmp2OptVal,
    hy.sum_eq_drmp2OptVal]

end EliminationOptimality

/-! ### Concrete `Fin 3` positive and negative benchmark witnesses -/

section BenchmarkWitnesses

/-- Positive `Fin 3` witness for `IsDRMP2Optimal`. -/
theorem exists_isDRMP2Optimal_fin3 :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ) (K : Finset (Fin 3)) (y : Fin 3 → ℝ),
      IsNormalizedCost c ∧ IsDRMP2Optimal A c K y := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := 1
  let c : Fin 3 → ℝ := fun _ ↦ 1
  let K : Finset (Fin 3) := {0}
  obtain ⟨y, hy, -⟩ := exists_isDRMP2Optimal (A := A) (c := c) (K := K)
    fun j _ ↦ (isNormalizedCost_one (Fin 3)).nonneg j
  exact ⟨A, c, K, y, isNormalizedCost_one (Fin 3), hy⟩

/-- Negative `Fin 3` witness for `IsDRMP2Optimal`: dual vector `0` is `DRMP2`-feasible yet
strictly suboptimal when `c = 1` and `A = 1`. -/
theorem exists_not_isDRMP2Optimal_fin3 :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ) (K : Finset (Fin 3)) (y : Fin 3 → ℝ),
      IsNormalizedCost c ∧ IsDRMP2Feasible A c K y ∧ ¬ IsDRMP2Optimal A c K y := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := 1
  let c : Fin 3 → ℝ := fun _ ↦ 1
  let K : Finset (Fin 3) := Finset.univ
  have hy0 : IsDRMP2Feasible A c K 0 :=
    isDRMP2Feasible_zero_of_nonneg (A := A) fun j _ ↦ (isNormalizedCost_one (Fin 3)).nonneg j
  have hy1 : IsDRMP2Feasible A c K (fun _ ↦ 1) := by
    rw [isDRMP2Feasible_iff, isDRMP1Feasible_iff]
    exact ⟨fun j _ ↦ by simp [A, c], fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  refine ⟨A, c, K, 0, isNormalizedCost_one (Fin 3), hy0, fun hOpt ↦ ?_⟩
  have hLe := hOpt.sum_le hy1
  norm_num at hLe

end BenchmarkWitnesses

end Papers.arxiv_2503_16652
