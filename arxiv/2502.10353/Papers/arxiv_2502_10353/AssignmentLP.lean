module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Raman, Holly Wiberg, "Matching with
   Choice: Menu Design for Patient--Provider Assignment", arXiv:2502.10353 (v3),
   https://arxiv.org/abs/2502.10353. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10353.Defs

import PaperLib.Optimization.IntegerProgramming.BipartiteIncidence

/-!
# Capacitated Assignment LP, Total Unimodularity, and Loss Decomposition (`arXiv:2502.10353v3`)

This module formalizes the capacitated bipartite assignment LP, strong duality and total
unimodularity integrality, the welfare loss decomposition (`eq:decomp`), the shadow-price optimality
lemma (`lem:shadow_price`), and the Offer-One policy (`subsec:heuristics`):

1. **Menu-restricted assignment LP & dual**: `IsCapLPFeasible`, `IsIntegralCapMatching`,
   `IsCapDualFeasible`, `lpPrimalObj`, `lpDualObj`, weak duality, and complementary slackness.
2. **Total unimodularity & strong duality**: `menuLPVal` and `exists_integral_optimal_capLP` via
   `Matrix.bipartiteIncidence` total unimodularity (`integerHull_box_inter_eq`) and
   `Matrix.farkas_affine`.
3. **Omniscient OPT & loss decomposition (`eq:decomp`)**: `relOpt_eq_menuLPVal_allMenu` ($k \ge 1$)
   and `welfare_loss_decomposition` into nonnegative menu loss and coordination loss.
4. **Shadow-price optimality**: `optimal_dual_mu_eq_max` and `lem_shadow_price`.
5. **Offer-One policy**: `offerOneMenu`, `isFeasibleMenu_one_offerOneMenu`, `offerOneMenu_optimal`,
   and zero coordination loss under Offer-One.

## Source correspondence

* `sections/complexity.tex`, lines 46–65 (`\label{subsec:heuristics}`) and lines 148–167
  (`\label{eq:decomp}`) in `arXiv:2502.10353v3`.
* `sections/policies.tex`, lines 13–41 (`\label{lem:shadow_price}`) in `arXiv:2502.10353v3`.
-/

namespace Papers.arxiv_2502_10353

open scoped BigOperators Matrix

public noncomputable section

variable {N M : ℕ}

/-! ## Section 1: Menu-Restricted Capacitated Assignment LP & Dual -/

/-- Feasibility of a fractional matching $y \in \mathbb{R}_{\ge 0}^{N \times M}$ on menu $X$. -/
def IsCapLPFeasible (cBar : Fin M → ℕ) (X y : Matrix (Fin N) (Fin M) ℝ) : Prop :=
  (∀ i j, 0 ≤ y i j) ∧ (∀ i j, X i j ≠ 1 → y i j = 0) ∧
    (∀ i, ∑ j : Fin M, y i j ≤ 1) ∧ (∀ j, ∑ i : Fin N, y i j ≤ (cBar j : ℝ))

theorem isCapLPFeasible_def (cBar : Fin M → ℕ) (X y : Matrix (Fin N) (Fin M) ℝ) :
    IsCapLPFeasible cBar X y = ((∀ i j, 0 ≤ y i j) ∧ (∀ i j, X i j ≠ 1 → y i j = 0) ∧
      (∀ i, ∑ j : Fin M, y i j ≤ 1) ∧ (∀ j, ∑ i : Fin N, y i j ≤ (cBar j : ℝ))) := by
  unfold IsCapLPFeasible; rfl

@[simp, grind =]
theorem isCapLPFeasible_iff {cBar : Fin M → ℕ} {X y : Matrix (Fin N) (Fin M) ℝ} :
    IsCapLPFeasible cBar X y ↔ ((∀ i j, 0 ≤ y i j) ∧ (∀ i j, X i j ≠ 1 → y i j = 0) ∧
      (∀ i, ∑ j : Fin M, y i j ≤ 1) ∧ (∀ j, ∑ i : Fin N, y i j ≤ (cBar j : ℝ))) := by
  unfold IsCapLPFeasible; rfl

theorem IsCapLPFeasible.nonneg {cBar : Fin M → ℕ} {X y : Matrix (Fin N) (Fin M) ℝ}
    (hy : IsCapLPFeasible cBar X y) (i : Fin N) (j : Fin M) : 0 ≤ y i j := hy.1 i j
theorem IsCapLPFeasible.eq_zero_of_ne_one {cBar : Fin M → ℕ} {X y : Matrix (Fin N) (Fin M) ℝ}
    (hy : IsCapLPFeasible cBar X y) {i : Fin N} {j : Fin M} (h : X i j ≠ 1) : y i j = 0 :=
  hy.2.1 i j h
theorem IsCapLPFeasible.row_sum_le {cBar : Fin M → ℕ} {X y : Matrix (Fin N) (Fin M) ℝ}
    (hy : IsCapLPFeasible cBar X y) (i : Fin N) : ∑ j : Fin M, y i j ≤ 1 := hy.2.2.1 i
theorem IsCapLPFeasible.col_sum_le {cBar : Fin M → ℕ} {X y : Matrix (Fin N) (Fin M) ℝ}
    (hy : IsCapLPFeasible cBar X y) (j : Fin M) : ∑ i : Fin N, y i j ≤ (cBar j : ℝ) := hy.2.2.2 j
theorem IsCapLPFeasible.le_one {cBar : Fin M → ℕ} {X y : Matrix (Fin N) (Fin M) ℝ}
    (hy : IsCapLPFeasible cBar X y) (i : Fin N) (j : Fin M) : y i j ≤ 1 :=
  (Finset.single_le_sum (fun j' _ ↦ hy.nonneg i j') (Finset.mem_univ j)).trans (hy.row_sum_le i)
theorem IsCapLPFeasible.mono_menu {cBar : Fin M → ℕ} {X₁ X₂ y : Matrix (Fin N) (Fin M) ℝ}
    (hy : IsCapLPFeasible cBar X₁ y) (h : ∀ i j, X₁ i j = 1 → X₂ i j = 1) :
    IsCapLPFeasible cBar X₂ y :=
  ⟨hy.1, fun i j h₂ ↦ hy.2.1 i j fun h₁ ↦ h₂ (h i j h₁), hy.2.2.1, hy.2.2.2⟩
theorem isCapLPFeasible_zero (cBar : Fin M → ℕ) (X : Matrix (Fin N) (Fin M) ℝ) :
    IsCapLPFeasible cBar X 0 :=
  ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Integral capacitated matching: a `{0, 1}`-valued matrix satisfying `IsCapLPFeasible`. -/
def IsIntegralCapMatching (cBar : Fin M → ℕ) (X y : Matrix (Fin N) (Fin M) ℝ) : Prop :=
  IsCapLPFeasible cBar X y ∧ IsBinaryMenu y

theorem isIntegralCapMatching_def (cBar : Fin M → ℕ) (X y : Matrix (Fin N) (Fin M) ℝ) :
    IsIntegralCapMatching cBar X y = (IsCapLPFeasible cBar X y ∧ IsBinaryMenu y) := by
  unfold IsIntegralCapMatching; rfl

@[simp, grind =]
theorem isIntegralCapMatching_iff {cBar : Fin M → ℕ} {X y : Matrix (Fin N) (Fin M) ℝ} :
    IsIntegralCapMatching cBar X y ↔ IsCapLPFeasible cBar X y ∧ IsBinaryMenu y := by
  unfold IsIntegralCapMatching; rfl

theorem IsIntegralCapMatching.isCapLPFeasible {cBar : Fin M → ℕ} {X y : Matrix (Fin N) (Fin M) ℝ}
    (hy : IsIntegralCapMatching cBar X y) : IsCapLPFeasible cBar X y := hy.1
theorem IsIntegralCapMatching.isBinaryMenu {cBar : Fin M → ℕ} {X y : Matrix (Fin N) (Fin M) ℝ}
    (hy : IsIntegralCapMatching cBar X y) : IsBinaryMenu y := hy.2
theorem IsIntegralCapMatching.isFeasibleMenu_one {cBar : Fin M → ℕ} {X y : Matrix (Fin N) (Fin M) ℝ}
    (hy : IsIntegralCapMatching cBar X y) : IsFeasibleMenu 1 y :=
  isFeasibleMenu_iff.mpr ⟨hy.2, fun i ↦ by simpa [menuSize_def] using hy.1.row_sum_le i⟩
theorem IsIntegralCapMatching.mono_menu {cBar : Fin M → ℕ} {X₁ X₂ y : Matrix (Fin N) (Fin M) ℝ}
    (hy : IsIntegralCapMatching cBar X₁ y) (h : ∀ i j, X₁ i j = 1 → X₂ i j = 1) :
    IsIntegralCapMatching cBar X₂ y := ⟨hy.1.mono_menu h, hy.2⟩
theorem isIntegralCapMatching_zero (cBar : Fin M → ℕ) (X : Matrix (Fin N) (Fin M) ℝ) :
    IsIntegralCapMatching cBar X 0 :=
  ⟨isCapLPFeasible_zero cBar X, isBinaryMenu_iff.mpr fun _ _ ↦ Or.inl rfl⟩

/-- Finite set of all integral capacitated matchings supported on menu `X`. -/
def integralCapMatchings (N M : ℕ) (cBar : Fin M → ℕ) (X : Matrix (Fin N) (Fin M) ℝ) :
    Finset (Matrix (Fin N) (Fin M) ℝ) := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin N × Fin M))).image menuOfPairs).filter
    fun y ↦ (∀ i j, X i j ≠ 1 → y i j = 0) ∧ (∀ i, ∑ j : Fin M, y i j ≤ 1) ∧
      (∀ j, ∑ i : Fin N, y i j ≤ (cBar j : ℝ))

@[simp]
theorem mem_integralCapMatchings {cBar : Fin M → ℕ} {X y : Matrix (Fin N) (Fin M) ℝ} :
    y ∈ integralCapMatchings N M cBar X ↔ IsIntegralCapMatching cBar X y := by
  classical
  unfold integralCapMatchings
  rw [Finset.mem_filter, Finset.mem_image, isIntegralCapMatching_iff, isCapLPFeasible_iff]
  constructor
  · rintro ⟨⟨S, _, rfl⟩, hs, hr, hc⟩
    have hb := isBinaryMenu_menuOfPairs S
    exact ⟨⟨fun i j ↦ hb.entry_nonneg i j, hs, hr, hc⟩, hb⟩
  · rintro ⟨⟨_, hs, hr, hc⟩, hb⟩
    refine ⟨⟨Finset.univ.filter (fun p : Fin N × Fin M ↦ y p.1 p.2 = 1), Finset.mem_univ _, ?_⟩,
      hs, hr, hc⟩
    ext i j; simp only [menuOfPairs_apply, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases isBinaryMenu_iff.mp hb i j with h0 | h1 <;> simp [*]

theorem integralCapMatchings_nonempty (N M : ℕ) (cBar : Fin M → ℕ)
    (X : Matrix (Fin N) (Fin M) ℝ) : (integralCapMatchings N M cBar X).Nonempty :=
  ⟨0, mem_integralCapMatchings.mpr (isIntegralCapMatching_zero cBar X)⟩

/-- Dual feasibility: $\mu_i \ge 0$, $\lambda_j \ge 0$, and $w_{i, j} \le \mu_i + \lambda_j$. -/
def IsCapDualFeasible (w X : Matrix (Fin N) (Fin M) ℝ) (μ : Fin N → ℝ) (lam : Fin M → ℝ) : Prop :=
  (∀ i, 0 ≤ μ i) ∧ (∀ j, 0 ≤ lam j) ∧ (∀ i j, X i j = 1 → w i j ≤ μ i + lam j)

theorem isCapDualFeasible_def (w X : Matrix (Fin N) (Fin M) ℝ) (μ : Fin N → ℝ) (lam : Fin M → ℝ) :
    IsCapDualFeasible w X μ lam =
      ((∀ i, 0 ≤ μ i) ∧ (∀ j, 0 ≤ lam j) ∧ (∀ i j, X i j = 1 → w i j ≤ μ i + lam j)) := by
  unfold IsCapDualFeasible; rfl

@[simp, grind =]
theorem isCapDualFeasible_iff {w X : Matrix (Fin N) (Fin M) ℝ} {μ : Fin N → ℝ} {lam : Fin M → ℝ} :
    IsCapDualFeasible w X μ lam ↔
      (∀ i, 0 ≤ μ i) ∧ (∀ j, 0 ≤ lam j) ∧ (∀ i j, X i j = 1 → w i j ≤ μ i + lam j) := by
  unfold IsCapDualFeasible; rfl

theorem IsCapDualFeasible.mu_nonneg {w X : Matrix (Fin N) (Fin M) ℝ} {μ : Fin N → ℝ}
    {lam : Fin M → ℝ} (hd : IsCapDualFeasible w X μ lam) (i : Fin N) : 0 ≤ μ i := hd.1 i
theorem IsCapDualFeasible.lambda_nonneg {w X : Matrix (Fin N) (Fin M) ℝ} {μ : Fin N → ℝ}
    {lam : Fin M → ℝ} (hd : IsCapDualFeasible w X μ lam) (j : Fin M) : 0 ≤ lam j := hd.2.1 j
theorem IsCapDualFeasible.le_add {w X : Matrix (Fin N) (Fin M) ℝ} {μ : Fin N → ℝ} {lam : Fin M → ℝ}
    (hd : IsCapDualFeasible w X μ lam) {i : Fin N} {j : Fin M} (hX : X i j = 1) :
    w i j ≤ μ i + lam j := hd.2.2 i j hX

/-- Primal objective $\sum_{i, j} w_{i, j} y_{i, j}$ of the capacitated assignment LP. -/
def lpPrimalObj (w y : Matrix (Fin N) (Fin M) ℝ) : ℝ := ∑ i : Fin N, ∑ j : Fin M, w i j * y i j
theorem lpPrimalObj_def (w y : Matrix (Fin N) (Fin M) ℝ) :
    lpPrimalObj w y = ∑ i : Fin N, ∑ j : Fin M, w i j * y i j := by unfold lpPrimalObj; rfl
@[simp] theorem lpPrimalObj_zero (w : Matrix (Fin N) (Fin M) ℝ) : lpPrimalObj w 0 = 0 := by
  simp [lpPrimalObj_def]

/-- Dual objective $\sum_i \mu_i + \sum_j \bar{c}_j \lambda_j$ of the assignment LP. -/
def lpDualObj (cBar : Fin M → ℕ) (μ : Fin N → ℝ) (lam : Fin M → ℝ) : ℝ :=
  ∑ i : Fin N, μ i + ∑ j : Fin M, (cBar j : ℝ) * lam j
theorem lpDualObj_def (cBar : Fin M → ℕ) (μ : Fin N → ℝ) (lam : Fin M → ℝ) :
    lpDualObj cBar μ lam = ∑ i : Fin N, μ i + ∑ j : Fin M, (cBar j : ℝ) * lam j := by
  unfold lpDualObj; rfl

/-- Primal optimality for the menu-restricted assignment LP. -/
def IsCapLPOptimal (w : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ)
    (X y : Matrix (Fin N) (Fin M) ℝ) : Prop :=
  IsCapLPFeasible cBar X y ∧ ∀ y', IsCapLPFeasible cBar X y' → lpPrimalObj w y' ≤ lpPrimalObj w y
@[simp, grind =] theorem isCapLPOptimal_iff {w : Matrix (Fin N) (Fin M) ℝ} {cBar : Fin M → ℕ}
    {X y : Matrix (Fin N) (Fin M) ℝ} : IsCapLPOptimal w cBar X y ↔
      IsCapLPFeasible cBar X y ∧ ∀ y', IsCapLPFeasible cBar X y' →
        lpPrimalObj w y' ≤ lpPrimalObj w y := by
  unfold IsCapLPOptimal; rfl

/-- Dual optimality for the menu-restricted assignment LP. -/
def IsCapDualOptimal (w : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ)
    (X : Matrix (Fin N) (Fin M) ℝ) (μ : Fin N → ℝ) (lam : Fin M → ℝ) : Prop :=
  IsCapDualFeasible w X μ lam ∧
    ∀ μ' lam', IsCapDualFeasible w X μ' lam' → lpDualObj cBar μ lam ≤ lpDualObj cBar μ' lam'
@[simp, grind =] theorem isCapDualOptimal_iff {w : Matrix (Fin N) (Fin M) ℝ} {cBar : Fin M → ℕ}
    {X : Matrix (Fin N) (Fin M) ℝ} {μ : Fin N → ℝ} {lam : Fin M → ℝ} :
    IsCapDualOptimal w cBar X μ lam ↔ IsCapDualFeasible w X μ lam ∧
      ∀ μ' lam', IsCapDualFeasible w X μ' lam' → lpDualObj cBar μ lam ≤ lpDualObj cBar μ' lam' := by
  unfold IsCapDualOptimal; rfl

/-- Exact duality-gap identity for the capacitated assignment LP. -/
theorem capLP_duality_gap (w : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ)
    (y : Matrix (Fin N) (Fin M) ℝ) (μ : Fin N → ℝ) (lam : Fin M → ℝ) :
    lpDualObj cBar μ lam - lpPrimalObj w y =
      (∑ i : Fin N, μ i * (1 - ∑ j : Fin M, y i j)) +
        (∑ j : Fin M, lam j * ((cBar j : ℝ) - ∑ i : Fin N, y i j)) +
        ∑ i : Fin N, ∑ j : Fin M, (μ i + lam j - w i j) * y i j := by
  rw [lpDualObj_def, lpPrimalObj_def]
  have h1 : (∑ i : Fin N, μ i * (1 - ∑ j : Fin M, y i j)) =
      ∑ i : Fin N, μ i - ∑ i : Fin N, ∑ j : Fin M, μ i * y i j := by
    simp_rw [mul_sub, mul_one, Finset.mul_sum, Finset.sum_sub_distrib]
  have h2 : (∑ j : Fin M, lam j * ((cBar j : ℝ) - ∑ i : Fin N, y i j)) =
      ∑ j : Fin M, (cBar j : ℝ) * lam j - ∑ i : Fin N, ∑ j : Fin M, lam j * y i j := by
    simp_rw [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i ↦ lam j * y i j)]
    simp_rw [mul_comm (lam _)]
  have h3 : (∑ i : Fin N, ∑ j : Fin M, (μ i + lam j - w i j) * y i j) =
      (∑ i : Fin N, ∑ j : Fin M, μ i * y i j) + (∑ i : Fin N, ∑ j : Fin M, lam j * y i j) -
        ∑ i : Fin N, ∑ j : Fin M, w i j * y i j := by
    simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

/-- Weak LP duality for the menu-restricted assignment LP. -/
theorem capLP_weak_duality {w : Matrix (Fin N) (Fin M) ℝ} {cBar : Fin M → ℕ}
    {X y : Matrix (Fin N) (Fin M) ℝ} {μ : Fin N → ℝ} {lam : Fin M → ℝ}
    (hy : IsCapLPFeasible cBar X y) (hd : IsCapDualFeasible w X μ lam) :
    lpPrimalObj w y ≤ lpDualObj cBar μ lam := by
  have ht1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
    mul_nonneg (hd.mu_nonneg i) (sub_nonneg.mpr (hy.row_sum_le i))
  have ht2 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
    mul_nonneg (hd.lambda_nonneg j) (sub_nonneg.mpr (hy.col_sum_le j))
  have ht3 : 0 ≤ ∑ i : Fin N, ∑ j : Fin M, (μ i + lam j - w i j) * y i j := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    by_cases hX : X i j = 1
    · exact mul_nonneg (sub_nonneg.mpr (hd.le_add hX)) (hy.nonneg i j)
    · simp [hy.eq_zero_of_ne_one hX]
  linarith [capLP_duality_gap w cBar y μ lam]

/-- Complementary slackness characterization of zero duality gap. -/
theorem capLP_complementary_slackness_iff {w : Matrix (Fin N) (Fin M) ℝ} {cBar : Fin M → ℕ}
    {X y : Matrix (Fin N) (Fin M) ℝ} {μ : Fin N → ℝ} {lam : Fin M → ℝ}
    (hy : IsCapLPFeasible cBar X y) (hd : IsCapDualFeasible w X μ lam) :
    lpPrimalObj w y = lpDualObj cBar μ lam ↔
      (∀ i, μ i * (1 - ∑ j : Fin M, y i j) = 0) ∧
        (∀ j, lam j * ((cBar j : ℝ) - ∑ i : Fin N, y i j) = 0) ∧
        (∀ i j, X i j = 1 → (μ i + lam j - w i j) * y i j = 0) := by
  have ht1 : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤ μ i * (1 - ∑ j : Fin M, y i j) :=
    fun i _ ↦ mul_nonneg (hd.mu_nonneg i) (sub_nonneg.mpr (hy.row_sum_le i))
  have ht2 : ∀ j ∈ (Finset.univ : Finset (Fin M)),
      0 ≤ lam j * ((cBar j : ℝ) - ∑ i : Fin N, y i j) :=
    fun j _ ↦ mul_nonneg (hd.lambda_nonneg j) (sub_nonneg.mpr (hy.col_sum_le j))
  have ht3 : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      ∀ j ∈ (Finset.univ : Finset (Fin M)), 0 ≤ (μ i + lam j - w i j) * y i j := fun i _ j _ ↦ by
    by_cases hX : X i j = 1
    · exact mul_nonneg (sub_nonneg.mpr (hd.le_add hX)) (hy.nonneg i j)
    · simp [hy.eq_zero_of_ne_one hX]
  have hs1 := Finset.sum_nonneg ht1; have hs2 := Finset.sum_nonneg ht2
  have hs3 : 0 ≤ ∑ i : Fin N, ∑ j : Fin M, (μ i + lam j - w i j) * y i j :=
    Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg (ht3 i hi)
  have hiff : lpPrimalObj w y = lpDualObj cBar μ lam ↔
      lpDualObj cBar μ lam - lpPrimalObj w y = 0 := by rw [sub_eq_zero, eq_comm]
  rw [hiff, capLP_duality_gap, add_eq_zero_iff_of_nonneg (add_nonneg hs1 hs2) hs3,
    add_eq_zero_iff_of_nonneg hs1 hs2, Finset.sum_eq_zero_iff_of_nonneg ht1,
    Finset.sum_eq_zero_iff_of_nonneg ht2,
    Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ Finset.sum_nonneg (ht3 i hi)]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun i ↦ h1 i (Finset.mem_univ i), fun j ↦ h2 j (Finset.mem_univ j), fun i j _ ↦
      (Finset.sum_eq_zero_iff_of_nonneg (ht3 i (Finset.mem_univ i))).mp
        (h3 i (Finset.mem_univ i)) j (Finset.mem_univ j)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun i _ ↦ h1 i, fun j _ ↦ h2 j⟩, fun i _ ↦ ?_⟩
    rw [Finset.sum_eq_zero_iff_of_nonneg (ht3 i (Finset.mem_univ i))]
    intro j _; by_cases hX : X i j = 1
    · exact h3 i j hX
    · simp [hy.eq_zero_of_ne_one hX]

theorem isCapLPOptimal_of_eq_dual {w : Matrix (Fin N) (Fin M) ℝ} {cBar : Fin M → ℕ}
    {X y : Matrix (Fin N) (Fin M) ℝ} {μ : Fin N → ℝ} {lam : Fin M → ℝ}
    (hy : IsCapLPFeasible cBar X y) (hd : IsCapDualFeasible w X μ lam)
    (heq : lpPrimalObj w y = lpDualObj cBar μ lam) : IsCapLPOptimal w cBar X y :=
  ⟨hy, fun _ hy' ↦ (capLP_weak_duality hy' hd).trans_eq heq.symm⟩
theorem isCapDualOptimal_of_eq_primal {w : Matrix (Fin N) (Fin M) ℝ} {cBar : Fin M → ℕ}
    {X y : Matrix (Fin N) (Fin M) ℝ} {μ : Fin N → ℝ} {lam : Fin M → ℝ}
    (hy : IsCapLPFeasible cBar X y) (hd : IsCapDualFeasible w X μ lam)
    (heq : lpPrimalObj w y = lpDualObj cBar μ lam) : IsCapDualOptimal w cBar X μ lam :=
  ⟨hd, fun _ _ hd' ↦ heq.symm.trans_le (capLP_weak_duality hy hd')⟩

/-! ## Section 2: Total Unimodularity & Strong Duality Bridge -/

/-- Optimal value $LP_{\mathbf{w}}(\mathbf{X})$ over integral matchings `integralCapMatchings`. -/
def menuLPVal (w : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ)
    (X : Matrix (Fin N) (Fin M) ℝ) : ℝ := by
  classical
  exact ((integralCapMatchings N M cBar X).image (lpPrimalObj w)).max'
    ((integralCapMatchings_nonempty N M cBar X).image _)

theorem menuLPVal_def (w : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ)
    (X : Matrix (Fin N) (Fin M) ℝ) :
    menuLPVal w cBar X = by
      classical
      exact ((integralCapMatchings N M cBar X).image (lpPrimalObj w)).max'
        ((integralCapMatchings_nonempty N M cBar X).image _) := by
  unfold menuLPVal; rfl

theorem exists_integralCapMatching_eq_menuLPVal (w : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ)
    (X : Matrix (Fin N) (Fin M) ℝ) :
    ∃ y, IsIntegralCapMatching cBar X y ∧ lpPrimalObj w y = menuLPVal w cBar X := by
  classical
  unfold menuLPVal
  rcases Finset.mem_image.mp (Finset.max'_mem
    ((integralCapMatchings N M cBar X).image (lpPrimalObj w))
    ((integralCapMatchings_nonempty N M cBar X).image (lpPrimalObj w))) with ⟨y, hm, heq⟩
  exact ⟨y, mem_integralCapMatchings.mp hm, heq⟩

theorem lpPrimalObj_le_menuLPVal_of_integral {w : Matrix (Fin N) (Fin M) ℝ} {cBar : Fin M → ℕ}
    {X y : Matrix (Fin N) (Fin M) ℝ} (hy : IsIntegralCapMatching cBar X y) :
    lpPrimalObj w y ≤ menuLPVal w cBar X := by
  classical
  unfold menuLPVal
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (mem_integralCapMatchings.mpr hy))

private def edgeToMat (X : Matrix (Fin N) (Fin M) ℝ)
    (x : {e : Fin N × Fin M // X e.1 e.2 = 1} → ℝ) : Matrix (Fin N) (Fin M) ℝ := by
  classical
  exact Matrix.of fun i j ↦ if h : X i j = 1 then x ⟨(i, j), h⟩ else 0
@[simp] private lemma edgeToMat_apply_eq_one {X : Matrix (Fin N) (Fin M) ℝ}
    (x : {e : Fin N × Fin M // X e.1 e.2 = 1} → ℝ) {i : Fin N} {j : Fin M} (h : X i j = 1) :
    edgeToMat X x i j = x ⟨(i, j), h⟩ := by
  classical
  unfold edgeToMat; simp [h]
@[simp] private lemma edgeToMat_apply_ne_one {X : Matrix (Fin N) (Fin M) ℝ}
    (x : {e : Fin N × Fin M // X e.1 e.2 = 1} → ℝ) {i : Fin N} {j : Fin M} (h : X i j ≠ 1) :
    edgeToMat X x i j = 0 := by
  classical
  unfold edgeToMat; simp [h]

private lemma sum_subtype_eq_sum_dite {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] (f : {a : α // p a} → ℝ) :
    (∑ a : {a : α // p a}, f a) = ∑ a : α, if h : p a then f ⟨a, h⟩ else 0 := by
  have h1 : (∑ a : {a : α // p a}, f a) =
      ∑ a ∈ (Finset.univ.filter p), if h : p a then f ⟨a, h⟩ else 0 :=
    Finset.sum_bij (fun a _ ↦ a.1) (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
      (fun a _ ↦ by simp [a.2])
  rw [h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : p a <;> simp [ha]

private lemma edgeIncidence_mulVec_eq (X : Matrix (Fin N) (Fin M) ℝ)
    (x : {e : Fin N × Fin M // X e.1 e.2 = 1} → ℝ) :
    (((Matrix.bipartiteIncidence (Fin N) (Fin M) ℤ).submatrix id Subtype.val).map
      (Int.cast : ℤ → ℝ)) *ᵥ x =
      Sum.elim (fun i ↦ ∑ j : Fin M, edgeToMat X x i j)
        (fun j ↦ ∑ i : Fin N, edgeToMat X x i j) := by
  classical
  let ext : Fin N × Fin M → ℝ := fun p ↦ edgeToMat X x p.1 p.2
  have hmul : (((Matrix.bipartiteIncidence (Fin N) (Fin M) ℤ).submatrix id Subtype.val).map
      (Int.cast : ℤ → ℝ)) *ᵥ x = Matrix.bipartiteIncidence (Fin N) (Fin M) ℝ *ᵥ ext := by
    ext v; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
    rw [sum_subtype_eq_sum_dite (fun p : Fin N × Fin M ↦ X p.1 p.2 = 1)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : X p.1 p.2 = 1
    · cases v with
      | inl i => by_cases hi : i = p.1 <;> simp [ext, hp, hi]
      | inr j => by_cases hj : j = p.2 <;> simp [ext, hp, hj]
    · simp [ext, hp]
  rw [hmul, Matrix.bipartiteIncidence_mulVec]

private lemma edgeIncidence_transpose_mulVec_eq (X : Matrix (Fin N) (Fin M) ℝ)
    (z : Fin N ⊕ Fin M → ℝ) (e : {e : Fin N × Fin M // X e.1 e.2 = 1}) :
    ((((Matrix.bipartiteIncidence (Fin N) (Fin M) ℤ).submatrix id Subtype.val).map
      (Int.cast : ℤ → ℝ))ᵀ *ᵥ z) e = z (Sum.inl e.1.1) + z (Sum.inr e.1.2) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.submatrix_apply, id_eq, Fintype.sum_sum_type, Matrix.bipartiteIncidence_apply_inl,
    Matrix.bipartiteIncidence_apply_inr, Int.cast_ite, Int.cast_one, Int.cast_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma lpPrimalObj_edgeToMat (w X : Matrix (Fin N) (Fin M) ℝ)
    (x : {e : Fin N × Fin M // X e.1 e.2 = 1} → ℝ) :
    lpPrimalObj w (edgeToMat X x) =
      ∑ e : {e : Fin N × Fin M // X e.1 e.2 = 1}, w e.1.1 e.1.2 * x e := by
  classical
  rw [lpPrimalObj_def, sum_subtype_eq_sum_dite (fun p : Fin N × Fin M ↦ X p.1 p.2 = 1),
    ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ ↦ ?_; by_cases hp : X p.1 p.2 = 1 <;> simp [hp]

/-- Total unimodularity + affine Farkas strong duality: every menu-restricted capacitated
assignment LP admits a `{0, 1}`-integral primal optimum and dual optimum with zero duality gap. -/
theorem exists_integral_optimal_capLP (w : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ)
    (X : Matrix (Fin N) (Fin M) ℝ) :
    ∃ y μ lam, IsIntegralCapMatching cBar X y ∧ IsCapDualFeasible w X μ lam ∧
      lpPrimalObj w y = lpDualObj cBar μ lam := by
  classical
  obtain ⟨yStar, hyStar, hyStarEq⟩ := exists_integralCapMatching_eq_menuLPVal w cBar X
  let E := {e : Fin N × Fin M // X e.1 e.2 = 1}
  let B_ℤ : Matrix (Fin N ⊕ Fin M) E ℤ :=
    (Matrix.bipartiteIncidence (Fin N) (Fin M) ℤ).submatrix id Subtype.val
  let B_ℝ : Matrix (Fin N ⊕ Fin M) E ℝ := B_ℤ.map (Int.cast : ℤ → ℝ)
  let bCap : Fin N ⊕ Fin M → ℤ := Sum.elim (fun _ ↦ 1) (fun j ↦ (cBar j : ℤ))
  let P : Set (E → ℝ) :=
    {x : E → ℝ | (fun _ : E ↦ ((0 : ℤ) : ℝ)) ≤ x ∧ x ≤ (fun _ : E ↦ ((1 : ℤ) : ℝ)) ∧
      (fun _ : Fin N ⊕ Fin M ↦ ((0 : ℤ) : ℝ)) ≤ B_ℝ *ᵥ x ∧ B_ℝ *ᵥ x ≤ (fun v ↦ (bCap v : ℝ))}
  let Asys : Matrix ((Fin N ⊕ Fin M) ⊕ E) E ℝ := Matrix.fromRows B_ℝ (-1 : Matrix E E ℝ)
  let bsys : (Fin N ⊕ Fin M) ⊕ E → ℝ := Sum.elim (fun v ↦ (bCap v : ℝ)) (fun _ ↦ 0)
  let c : E → ℝ := fun e ↦ w e.1.1 e.1.2
  have hP_of_sys : ∀ {x : E → ℝ}, Asys *ᵥ x ≤ bsys → x ∈ P := by
    intro x hAx
    have hBx : ∀ v, (B_ℝ *ᵥ x) v ≤ (bCap v : ℝ) := fun v ↦ by
      simpa [Asys, bsys, Matrix.mulVec, dotProduct] using hAx (Sum.inl v)
    have hx0 : ∀ e, 0 ≤ x e := fun e ↦ by
      have he := hAx (Sum.inr e)
      simp only [Asys, bsys, Matrix.fromRows_apply_inr, Matrix.neg_apply, Matrix.one_apply,
        Matrix.mulVec, dotProduct, Sum.elim_inr] at he
      simpa [neg_mul, ite_mul, zero_mul, Finset.sum_ite_eq'] using he
    refine ⟨fun e ↦ by simpa using hx0 e, fun e ↦ ?_, fun v ↦ ?_, hBx⟩
    · have hrow : x e ≤ (B_ℝ *ᵥ x) (Sum.inl e.1.1) := by
        rw [edgeIncidence_mulVec_eq]; simp only [Sum.elim_inl]; rw [← edgeToMat_apply_eq_one x e.2]
        exact Finset.single_le_sum (fun j _ ↦ by
          by_cases hj : X e.1.1 j = 1 <;> simp [hj, hx0]) (Finset.mem_univ _)
      exact hrow.trans (by simpa [bCap] using hBx (Sum.inl e.1.1))
    · rw [edgeIncidence_mulVec_eq]
      cases v with
      | inl i =>
          simp only [Int.cast_zero, Sum.elim_inl]
          exact Finset.sum_nonneg fun j _ ↦ by by_cases hj : X i j = 1 <;> simp [hj, hx0]
      | inr j =>
          simp only [Int.cast_zero, Sum.elim_inr]
          exact Finset.sum_nonneg fun i _ ↦ by by_cases hi : X i j = 1 <;> simp [hi, hx0]
  have hIntHull : integerHull P = P :=
    ((Matrix.bipartiteIncidence_hasBipartiteSigning (Fin N) (Fin M) ℤ).submatrix id Subtype.val
      Function.injective_id).isTotallyUnimodular.integerHull_box_inter_eq
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) bCap
  have hInt_bound : ∀ x ∈ P ∩ intPoints E, c ⬝ᵥ x ≤ menuLPVal w cBar X := by
    intro x ⟨hxP, hxZ⟩
    have hym : IsIntegralCapMatching cBar X (edgeToMat X x) := by
      rw [isIntegralCapMatching_iff, isCapLPFeasible_iff, isBinaryMenu_iff]
      refine ⟨⟨fun i j ↦ ?_, fun i j hX ↦ by simp [hX], fun i ↦ ?_, fun j ↦ ?_⟩, fun i j ↦ ?_⟩
      · by_cases hij : X i j = 1
        · simpa [hij] using hxP.1 ⟨(i, j), hij⟩
        · simp [hij]
      · have hr := hxP.2.2.2 (Sum.inl i); rw [edgeIncidence_mulVec_eq] at hr; simpa [bCap] using hr
      · have hc := hxP.2.2.2 (Sum.inr j); rw [edgeIncidence_mulVec_eq] at hc; simpa [bCap] using hc
      · by_cases hij : X i j = 1
        · obtain ⟨z, hz⟩ := (mem_intPoints_iff.mp hxZ) ⟨(i, j), hij⟩
          have hx0e : (0 : ℝ) ≤ x ⟨(i, j), hij⟩ := by simpa using hxP.1 ⟨(i, j), hij⟩
          have hx1e : x ⟨(i, j), hij⟩ ≤ 1 := by simpa using hxP.2.1 ⟨(i, j), hij⟩
          have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast (hz.symm ▸ hx0e)
          have hz1 : z ≤ 1 := by exact_mod_cast (hz.symm ▸ hx1e)
          rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl
          · left; simp [hij, ← hz]
          · right; simp [hij, ← hz]
        · left; simp [hij]
    rw [show c ⬝ᵥ x = lpPrimalObj w (edgeToMat X x) from (lpPrimalObj_edgeToMat w X x).symm]
    exact lpPrimalObj_le_menuLPVal_of_integral hym
  have hbound : ∀ x : E → ℝ, Asys *ᵥ x ≤ bsys → c ⬝ᵥ x ≤ menuLPVal w cBar X := fun x hx ↦ by
    have hxP : x ∈ convexHull ℝ (P ∩ intPoints E) := by
      rw [← integerHull_def, hIntHull]; exact hP_of_sys hx
    have hconv : Convex ℝ {x' : E → ℝ | c ⬝ᵥ x' ≤ menuLPVal w cBar X} := by
      intro x₁ hx₁ x₂ hx₂ a b ha hb hab
      change c ⬝ᵥ (a • x₁ + b • x₂) ≤ menuLPVal w cBar X
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      calc a * (c ⬝ᵥ x₁) + b * (c ⬝ᵥ x₂)
          ≤ a * menuLPVal w cBar X + b * menuLPVal w cBar X :=
            add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
        _ = menuLPVal w cBar X := by rw [← add_mul, hab, one_mul]
    exact convexHull_min (fun x hx ↦ hInt_bound x hx) hconv hxP
  have hzero : ∃ x : E → ℝ, Asys *ᵥ x ≤ bsys := ⟨0, fun k ↦ by
    rw [Matrix.mulVec_zero, Pi.zero_apply]; rcases k with (i | j) | e <;> simp [bsys, bCap]⟩
  obtain ⟨u, hu0, huEq, huBound⟩ := (Matrix.farkas_affine hzero c (menuLPVal w cBar X)).mp hbound
  let μStar : Fin N → ℝ := fun i ↦ u (Sum.inl (Sum.inl i))
  let lamStar : Fin M → ℝ := fun j ↦ u (Sum.inl (Sum.inr j))
  have hdStar : IsCapDualFeasible w X μStar lamStar := by
    refine ⟨fun i ↦ hu0 _, fun j ↦ hu0 _, fun i j hX ↦ ?_⟩
    have he := congrFun huEq ⟨(i, j), hX⟩
    have htrans : (Asysᵀ *ᵥ u) ⟨(i, j), hX⟩ =
        (B_ℝᵀ *ᵥ fun v ↦ u (Sum.inl v)) ⟨(i, j), hX⟩ - u (Sum.inr ⟨(i, j), hX⟩) := by
      simp only [Asys, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.neg_apply, Matrix.one_apply,
        neg_mul, ite_mul, one_mul, zero_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, sub_eq_add_neg]
    rw [htrans, edgeIncidence_transpose_mulVec_eq] at he
    have hus : 0 ≤ u (Sum.inr ⟨(i, j), hX⟩) := hu0 _
    change μStar i + lamStar j - u (Sum.inr ⟨(i, j), hX⟩) = w i j at he; linarith
  have hdual_le : lpDualObj cBar μStar lamStar ≤ lpPrimalObj w yStar := by
    rw [hyStarEq, lpDualObj_def]
    have hudot : u ⬝ᵥ bsys = ∑ i : Fin N, μStar i + ∑ j : Fin M, (cBar j : ℝ) * lamStar j := by
      simp only [dotProduct, Fintype.sum_sum_type, bsys, bCap, Sum.elim_inl, Sum.elim_inr,
        Int.cast_one, Int.cast_natCast, mul_zero, Finset.sum_const_zero, add_zero, mul_one,
        μStar, lamStar]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
    linarith
  exact ⟨yStar, μStar, lamStar, hyStar, hdStar,
    le_antisymm (capLP_weak_duality hyStar.1 hdStar) hdual_le⟩

theorem lpPrimalObj_le_menuLPVal {w : Matrix (Fin N) (Fin M) ℝ} {cBar : Fin M → ℕ}
    {X y : Matrix (Fin N) (Fin M) ℝ} (hy : IsCapLPFeasible cBar X y) :
    lpPrimalObj w y ≤ menuLPVal w cBar X := by
  obtain ⟨yStar, _, _, hyStar, hdStar, heq⟩ := exists_integral_optimal_capLP w cBar X
  exact (capLP_weak_duality hy hdStar).trans
    (heq.symm.trans_le (lpPrimalObj_le_menuLPVal_of_integral hyStar))

theorem menuLPVal_le_lpDualObj {w : Matrix (Fin N) (Fin M) ℝ} {cBar : Fin M → ℕ}
    {X : Matrix (Fin N) (Fin M) ℝ} {μ : Fin N → ℝ} {lam : Fin M → ℝ}
    (hd : IsCapDualFeasible w X μ lam) : menuLPVal w cBar X ≤ lpDualObj cBar μ lam := by
  obtain ⟨y, hy, hyeq⟩ := exists_integralCapMatching_eq_menuLPVal w cBar X
  exact hyeq.symm.trans_le (capLP_weak_duality hy.isCapLPFeasible hd)

theorem exists_integralCapMatching_isCapLPOptimal (w : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ)
    (X : Matrix (Fin N) (Fin M) ℝ) : ∃ y, IsIntegralCapMatching cBar X y ∧
      IsCapLPOptimal w cBar X y ∧ lpPrimalObj w y = menuLPVal w cBar X := by
  obtain ⟨y, hy, hyeq⟩ := exists_integralCapMatching_eq_menuLPVal w cBar X
  exact ⟨y, hy, ⟨hy.isCapLPFeasible, fun y' hy' ↦
    (lpPrimalObj_le_menuLPVal hy').trans_eq hyeq.symm⟩, hyeq⟩

theorem exists_capDualOptimal_eq_menuLPVal (w : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ)
    (X : Matrix (Fin N) (Fin M) ℝ) :
    ∃ μ lam, IsCapDualOptimal w cBar X μ lam ∧ lpDualObj cBar μ lam = menuLPVal w cBar X := by
  obtain ⟨yStar, μStar, lamStar, hyStar, hdStar, heq⟩ := exists_integral_optimal_capLP w cBar X
  exact ⟨μStar, lamStar, isCapDualOptimal_of_eq_primal hyStar.isCapLPFeasible hdStar heq,
    le_antisymm (heq.symm.trans_le (lpPrimalObj_le_menuLPVal_of_integral hyStar))
      (menuLPVal_le_lpDualObj hdStar)⟩

theorem lpPrimalObj_eq_menuLPVal_of_isCapLPOptimal {w : Matrix (Fin N) (Fin M) ℝ} {cBar : Fin M → ℕ}
    {X y : Matrix (Fin N) (Fin M) ℝ} (hy : IsCapLPOptimal w cBar X y) :
    lpPrimalObj w y = menuLPVal w cBar X := by
  obtain ⟨y', hy', hy'eq⟩ := exists_integralCapMatching_eq_menuLPVal w cBar X
  exact le_antisymm (lpPrimalObj_le_menuLPVal hy.1) (hy'eq.symm.trans_le (hy.2 y' hy'.1))

theorem lpDualObj_eq_menuLPVal_of_isCapDualOptimal {w : Matrix (Fin N) (Fin M) ℝ}
    {cBar : Fin M → ℕ} {X : Matrix (Fin N) (Fin M) ℝ} {μ : Fin N → ℝ} {lam : Fin M → ℝ}
    (hd : IsCapDualOptimal w cBar X μ lam) : lpDualObj cBar μ lam = menuLPVal w cBar X := by
  obtain ⟨μ', lam', hd', hd'eq⟩ := exists_capDualOptimal_eq_menuLPVal w cBar X
  exact le_antisymm ((hd.2 μ' lam' hd'.1).trans_eq hd'eq) (menuLPVal_le_lpDualObj hd.1)

theorem eq_of_isCapLPOptimal_of_isCapDualOptimal {w : Matrix (Fin N) (Fin M) ℝ} {cBar : Fin M → ℕ}
    {X y : Matrix (Fin N) (Fin M) ℝ} {μ : Fin N → ℝ} {lam : Fin M → ℝ}
    (hy : IsCapLPOptimal w cBar X y) (hd : IsCapDualOptimal w cBar X μ lam) :
    lpPrimalObj w y = lpDualObj cBar μ lam :=
  (lpPrimalObj_eq_menuLPVal_of_isCapLPOptimal hy).trans
    (lpDualObj_eq_menuLPVal_of_isCapDualOptimal hd).symm

theorem menuLPVal_eq_sSup_primal (w : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ)
    (X : Matrix (Fin N) (Fin M) ℝ) :
    menuLPVal w cBar X = sSup ((lpPrimalObj w) '' {y | IsCapLPFeasible cBar X y}) := by
  obtain ⟨y, hy, _, hyeq⟩ := exists_integralCapMatching_isCapLPOptimal w cBar X
  rw [← hyeq]
  exact (show IsGreatest ((lpPrimalObj w) '' {y' | IsCapLPFeasible cBar X y'})
    (lpPrimalObj w y) from ⟨⟨y, hy.1, rfl⟩,
      by rintro _ ⟨y', hy',
        rfl⟩; exact (lpPrimalObj_le_menuLPVal hy').trans_eq hyeq.symm⟩).csSup_eq.symm

theorem menuLPVal_mono_menu (w : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ)
    {X₁ X₂ : Matrix (Fin N) (Fin M) ℝ} (hsub : ∀ i j, X₁ i j = 1 → X₂ i j = 1) :
    menuLPVal w cBar X₁ ≤ menuLPVal w cBar X₂ := by
  obtain ⟨y, hy, hyeq⟩ := exists_integralCapMatching_eq_menuLPVal w cBar X₁
  exact hyeq.symm.trans_le (lpPrimalObj_le_menuLPVal (hy.1.mono_menu hsub))

theorem menuLPVal_le_allMenu (w : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ)
    (X : Matrix (Fin N) (Fin M) ℝ) : menuLPVal w cBar X ≤ menuLPVal w cBar (allMenu N M) :=
  menuLPVal_mono_menu w cBar fun i j _ ↦ allMenu_apply N M i j

/-! ## Section 3: Omniscient OPT = Unrestricted LP & Welfare Loss Decomposition (`eq:decomp`) -/

/-- Binary assignment matrix recording realized patient--provider matches under `(X, σ)`. -/
def choiceMat (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) :
    Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦ if finalChoice tie θ X cBar σ i = providerOpt j then 1 else 0

@[simp] theorem choiceMat_apply (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N))
    (i : Fin N) (j : Fin M) : choiceMat tie θ X cBar σ i j =
      if finalChoice tie θ X cBar σ i = providerOpt j then 1 else 0 := by unfold choiceMat; rfl

theorem isIntegralCapMatching_choiceMat (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) :
    IsIntegralCapMatching cBar X (choiceMat tie θ X cBar σ) := by
  rw [isIntegralCapMatching_iff, isCapLPFeasible_iff, isBinaryMenu_iff]
  refine ⟨⟨fun i j ↦ ?_, fun i j hX ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩, fun i j ↦ ?_⟩
  · by_cases h : finalChoice tie θ X cBar σ i = providerOpt j <;> simp [h]
  · simp only [choiceMat_apply]; split_ifs with h
    · exact absurd (menu_eq_one_of_finalChoice tie θ X cBar σ h) hX
    · rfl
  · rcases eq_exitOpt_or_exists_providerOpt (finalChoice tie θ X cBar σ i) with he | ⟨j₀, hj₀⟩
    · simp [he]
    · have hrow : (∑ j : Fin M, choiceMat tie θ X cBar σ i j) = 1 := by
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀]
        · intro j _ hj; simp [hj₀, hj.symm]
        · intro hm; exact False.elim (hm (Finset.mem_univ j₀))
      linarith
  · have hcol : (∑ i : Fin N, choiceMat tie θ X cBar σ i j) =
        ((Finset.univ.filter fun i ↦ finalChoice tie θ X cBar σ i = providerOpt j).card : ℝ) := by
      simp [choiceMat_apply, Finset.sum_boole]
    rw [hcol]; exact_mod_cast fill_le_cap tie θ X cBar σ j
  · by_cases h : finalChoice tie θ X cBar σ i = providerOpt j <;> simp [h]

theorem lpPrimalObj_choiceMat (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) :
    lpPrimalObj (utilityAdvMat θ) (choiceMat tie θ X cBar σ) =
      relRealizedWelfare tie θ X cBar σ := by
  rw [lpPrimalObj_def, relRealizedWelfare_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_exitOpt_or_exists_providerOpt (finalChoice tie θ X cBar σ i) with he | ⟨j₀, hj₀⟩
  · simp [he]
  · rw [hj₀, optToOption_providerOpt, Finset.sum_eq_single j₀]
    · simp [hj₀]
    · intro j _ hj; simp [hj₀, hj.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ j₀))

theorem relRealizedWelfare_le_menuLPVal (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) :
    relRealizedWelfare tie θ X cBar σ ≤ menuLPVal (utilityAdvMat θ) cBar X := by
  rw [← lpPrimalObj_choiceMat tie θ X cBar σ]
  exact lpPrimalObj_le_menuLPVal (isIntegralCapMatching_choiceMat tie θ X cBar σ).1

private lemma sum_perm_pmf_toReal (D : PMF (Equiv.Perm (Fin N))) :
    ∑ σ : Equiv.Perm (Fin N), (D σ).toReal = 1 := by
  have h2 := congrArg ENNReal.toReal ((tsum_fintype (fun σ ↦ D σ)).symm.trans D.tsum_coe)
  rwa [ENNReal.toReal_one, ENNReal.toReal_sum (fun σ _ ↦ D.apply_ne_top σ)] at h2

theorem expectedWelfareOrder_sub_exit_eq (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) (D : PMF (Equiv.Perm (Fin N))) :
    expectedWelfareOrder tie θ X cBar D - ∑ i : Fin N, θ i (exitOpt M) =
      ∑ σ : Equiv.Perm (Fin N), (D σ).toReal * relRealizedWelfare tie θ X cBar σ := by
  rw [expectedWelfareOrder_def]
  have hsum : (∑ σ : Equiv.Perm (Fin N), (D σ).toReal * relRealizedWelfare tie θ X cBar σ) =
      (∑ σ : Equiv.Perm (Fin N), (D σ).toReal * realizedWelfare tie θ X cBar σ) -
        (∑ σ : Equiv.Perm (Fin N), (D σ).toReal) * (∑ i : Fin N, θ i (exitOpt M)) := by
    simp_rw [relRealizedWelfare_def, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [hsum, sum_perm_pmf_toReal, one_mul]

theorem expectedWelfareOrder_sub_exit_le_menuLPVal (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ)
    (D : PMF (Equiv.Perm (Fin N))) :
    expectedWelfareOrder tie θ X cBar D - ∑ i : Fin N, θ i (exitOpt M) ≤
      menuLPVal (utilityAdvMat θ) cBar X := by
  rw [expectedWelfareOrder_sub_exit_eq]
  calc ∑ σ : Equiv.Perm (Fin N), (D σ).toReal * relRealizedWelfare tie θ X cBar σ
      ≤ ∑ σ : Equiv.Perm (Fin N), (D σ).toReal * menuLPVal (utilityAdvMat θ) cBar X :=
        Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left
          (relRealizedWelfare_le_menuLPVal tie θ X cBar σ) ENNReal.toReal_nonneg
    _ = menuLPVal (utilityAdvMat θ) cBar X := by rw [← Finset.sum_mul, sum_perm_pmf_toReal, one_mul]

private lemma eq_of_matching_row_eq_one {cBar : Fin M → ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    (hX : IsIntegralCapMatching cBar (allMenu N M) X) {i : Fin N} {j₁ j₂ : Fin M}
    (h₁ : X i j₁ = 1) (h₂ : X i j₂ = 1) : j₁ = j₂ := by
  by_contra hne
  have hle : X i j₁ + X i j₂ ≤ ∑ j' : Fin M, X i j' := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j₂⟩)]
    have hs : 0 ≤ ∑ j' ∈ (Finset.univ.erase j₁).erase j₂, X i j' :=
      Finset.sum_nonneg fun j' _ ↦ hX.1.nonneg i j'
    linarith
  linarith [hX.1.row_sum_le i]

private lemma foldl_stepSeq_cap_add_countP (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (L : List (Fin N)) (st : SimState N M) (j : Fin M) :
    st.cap j ≤ (L.foldl (stepSeq tie θ X) st).cap j + L.countP (fun a ↦ decide (X a j = 1)) := by
  induction L generalizing st with
  | nil => simp
  | cons a rest ih =>
      rw [List.foldl_cons, List.countP_cons]; have ih' := ih (stepSeq tie θ X st a)
      have hstep : st.cap j ≤ (stepSeq tie θ X st a).cap j +
          (if decide (X a j = 1) then 1 else 0) := by
        rw [stepSeq_cap, decCap_apply]
        by_cases ho : selectOption tie θ X st.cap a = providerOpt j
        · have h := selectOption_mem_availOptions tie θ X st.cap a
          rw [ho, providerOpt_mem_availOptions] at h; simp [ho, h.1]; omega
        · simp [ho]
      omega

private lemma cap_pos_of_matching_prefix (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    {cBar : Fin M → ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    (hX : IsIntegralCapMatching cBar (allMenu N M) X) {i : Fin N} {j₀ : Fin M} (hj₀ : X i j₀ = 1)
    {pre post : List (Fin N)} (σ : Equiv.Perm (Fin N)) (hsplit : permList σ = pre ++ i :: post) :
    0 < (runList tie θ X cBar pre).cap j₀ := by
  have hnd : (pre ++ i :: post).Nodup := hsplit ▸ nodup_permList σ
  have hpre_nd : pre.Nodup := (List.nodup_append.mp hnd).1
  have hi_not_pre : i ∉ pre := fun him ↦
    (List.nodup_append.mp hnd).2.2 i him i List.mem_cons_self rfl
  have hbound := foldl_stepSeq_cap_add_countP tie θ X pre ⟨cBar, fun _ ↦ exitOpt M⟩ j₀
  rw [← runList_def] at hbound; dsimp only at hbound
  have hcount : pre.countP (fun a ↦ decide (X a j₀ = 1)) + 1 ≤
      (Finset.univ.filter fun a : Fin N ↦ X a j₀ = 1).card := by
    have hce : pre.countP (fun a ↦ decide (X a j₀ = 1)) =
        (pre.toFinset.filter fun a : Fin N ↦ X a j₀ = 1).card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hpre_nd.filter _)]
      congr 1; ext a; simp
    rw [hce, ← Finset.card_insert_of_notMem (a := i)
      (s := pre.toFinset.filter fun a : Fin N ↦ X a j₀ = 1) (by simp [hi_not_pre])]
    refine Finset.card_le_card fun a ha ↦ ?_
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
  have hsum : ∑ a : Fin N, X a j₀ =
      ((Finset.univ.filter fun a : Fin N ↦ X a j₀ = 1).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rcases isBinaryMenu_iff.mp hX.2 a j₀ with h0 | h1
    · simp [h0]
    · simp [h1]
  have hcard_nat : (Finset.univ.filter fun a : Fin N ↦ X a j₀ = 1).card ≤ cBar j₀ := by
    exact_mod_cast hsum ▸ hX.1.col_sum_le j₀
  omega

/-- Any integral capacitated matching `X` achieves zero coordination loss under sequential response,
with realized relative welfare equal to `menuLPVal (utilityAdvMat θ) cBar X`. -/
theorem relRealizedWelfare_eq_menuLPVal_of_matching (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) {cBar : Fin M → ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    (hX : IsIntegralCapMatching cBar (allMenu N M) X) (σ : Equiv.Perm (Fin N)) :
    relRealizedWelfare tie θ X cBar σ = menuLPVal (utilityAdvMat θ) cBar X := by
  have hsum_eq : relRealizedWelfare tie θ X cBar σ =
      ∑ i : Fin N, ∑ j : Fin M, max 0 (utilityAdv θ i j) * X i j := by
    rw [relRealizedWelfare_eq_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hex : ∃ j₀ : Fin M, X i j₀ = 1
    · obtain ⟨j₀, hj₀⟩ := hex
      have hj₀_uniq : ∀ j, X i j = 1 → j = j₀ := fun j hj ↦ eq_of_matching_row_eq_one hX hj hj₀
      have hX_other : ∀ j, j ≠ j₀ → X i j = 0 := fun j hne ↦
        (isBinaryMenu_iff.mp hX.2 i j).resolve_right fun h1 ↦ hne (hj₀_uniq j h1)
      rcases List.append_of_mem (mem_permList σ i) with ⟨pre, post, hsplit⟩
      have hpre_pos := cap_pos_of_matching_prefix tie θ hX hj₀ σ hsplit
      have hfc := finalChoice_eq_selectOption_of_split tie θ X cBar σ hsplit
      have hfc_cases : finalChoice tie θ X cBar σ i = exitOpt M ∨
          finalChoice tie θ X cBar σ i = providerOpt j₀ := by
        rw [hfc]
        rcases (mem_availOptions X _ i _).mp (selectOption_mem_availOptions tie θ X _ i) with
          h | ⟨j, hj, hXj, _⟩
        · exact Or.inl h
        · exact Or.inr (by rw [hj, hj₀_uniq j hXj])
      have hutil : θ i (finalChoice tie θ X cBar σ i) - θ i (exitOpt M) =
          max 0 (utilityAdv θ i j₀) := by
        have hge1 : θ i (exitOpt M) ≤ θ i (finalChoice tie θ X cBar σ i) := by
          rw [hfc]; exact exit_utility_le_selectOption tie θ X _ i
        have hge2 : θ i (providerOpt j₀) ≤ θ i (finalChoice tie θ X cBar σ i) := by
          rw [hfc]; exact le_utility_selectOption tie θ X _ i
            ((providerOpt_mem_availOptions X _ i j₀).mpr ⟨hj₀, hpre_pos⟩)
        have hle : θ i (finalChoice tie θ X cBar σ i) ≤
            max (θ i (exitOpt M)) (θ i (providerOpt j₀)) := by
          rcases hfc_cases with h | h <;> simp [h]
        rw [utilityAdv_def, le_antisymm hle (max_le hge1 hge2), ← max_sub_sub_right, sub_self]
      have hLHS : (match optToOption (finalChoice tie θ X cBar σ i) with
          | none => (0 : ℝ) | some j => utilityAdv θ i j) =
          θ i (finalChoice tie θ X cBar σ i) - θ i (exitOpt M) := by
        rcases hfc_cases with h | h
        · rw [h, optToOption_exitOpt]; dsimp only; rw [sub_self]
        · rw [h, optToOption_providerOpt]; dsimp only; rw [utilityAdv_def]
      have hRHS : (∑ j : Fin M, max 0 (utilityAdv θ i j) * X i j) = max 0 (utilityAdv θ i j₀) := by
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀]
        · intro j _ hj; simp [hX_other j hj]
        · intro hm; exact False.elim (hm (Finset.mem_univ j₀))
      calc (match optToOption (finalChoice tie θ X cBar σ i) with
            | none => (0 : ℝ) | some j => utilityAdv θ i j)
          = θ i (finalChoice tie θ X cBar σ i) - θ i (exitOpt M) := hLHS
        _ = max 0 (utilityAdv θ i j₀) := hutil
        _ = ∑ j : Fin M, max 0 (utilityAdv θ i j) * X i j := hRHS.symm
    · push Not at hex
      have hX0 : ∀ j, X i j = 0 := fun j ↦ (isBinaryMenu_iff.mp hX.2 i j).resolve_right (hex j)
      have hfc_exit : finalChoice tie θ X cBar σ i = exitOpt M := by
        rcases eq_exitOpt_or_exists_providerOpt (finalChoice tie θ X cBar σ i) with h | ⟨j, hj⟩
        · exact h
        · exact absurd (menu_eq_one_of_finalChoice tie θ X cBar σ hj) (hex j)
      simp [hfc_exit, hX0]
  rw [hsum_eq]; refine le_antisymm ?_ ?_
  · let Y : Matrix (Fin N) (Fin M) ℝ :=
      Matrix.of fun i j ↦ if X i j = 1 ∧ 0 ≤ utilityAdv θ i j then 1 else 0
    have hY_bin : IsBinaryMenu Y :=
      isBinaryMenu_iff.mpr fun i j ↦ by simp only [Y, Matrix.of_apply]; split_ifs <;> simp
    have hY_le : ∀ i j, Y i j ≤ X i j := fun i j ↦ by
      simp only [Y, Matrix.of_apply]; split_ifs with h
      · exact h.1.ge
      · exact hX.1.nonneg i j
    have hY_feas : IsIntegralCapMatching cBar X Y :=
      ⟨⟨fun i j ↦ hY_bin.entry_nonneg i j, fun i j hne ↦ by
          simp only [Y, Matrix.of_apply]; split_ifs with h
          · exact absurd h.1 hne
          · rfl,
        fun i ↦ (Finset.sum_le_sum fun j _ ↦ hY_le i j).trans (hX.1.row_sum_le i),
        fun j ↦ (Finset.sum_le_sum fun i _ ↦ hY_le i j).trans (hX.1.col_sum_le j)⟩, hY_bin⟩
    have hobj : (∑ i : Fin N, ∑ j : Fin M, max 0 (utilityAdv θ i j) * X i j) =
        lpPrimalObj (utilityAdvMat θ) Y := by
      rw [lpPrimalObj_def]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [utilityAdvMat_apply, Y, Matrix.of_apply]
      rcases isBinaryMenu_iff.mp hX.2 i j with h0 | h1
      · simp [h0]
      · by_cases ha : 0 ≤ utilityAdv θ i j
        · simp [h1, ha]
        · simp [h1, ha, max_eq_left (lt_of_not_ge ha).le]
    rw [hobj]; exact lpPrimalObj_le_menuLPVal_of_integral hY_feas
  · obtain ⟨y', hy', hy'eq⟩ := exists_integralCapMatching_eq_menuLPVal (utilityAdvMat θ) cBar X
    rw [← hy'eq, lpPrimalObj_def]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    simp only [utilityAdvMat_apply]
    by_cases hXij : X i j = 1
    · rw [hXij, mul_one]
      exact (mul_le_mul_of_nonneg_right (le_max_right 0 _) (hy'.1.nonneg i j)).trans
        (mul_le_of_le_one_right (le_max_left 0 _) (hy'.1.le_one i j))
    · rw [hy'.1.eq_zero_of_ne_one hXij, mul_zero,
        (isBinaryMenu_iff.mp hX.2 i j).resolve_right hXij, mul_zero]

theorem relRealizedWelfare_eq_lpPrimalObj_of_matching_nonneg (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) {cBar : Fin M → ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    (hX : IsIntegralCapMatching cBar (allMenu N M) X)
    (hadv : ∀ i j, X i j = 1 → 0 ≤ utilityAdv θ i j) (σ : Equiv.Perm (Fin N)) :
    relRealizedWelfare tie θ X cBar σ = lpPrimalObj (utilityAdvMat θ) X := by
  have h1 := relRealizedWelfare_eq_menuLPVal_of_matching tie θ hX σ
  have hX' : IsIntegralCapMatching cBar X X :=
    ⟨⟨hX.1.nonneg, fun _ _ h ↦ (isBinaryMenu_iff.mp hX.2 _ _).resolve_right h,
      hX.1.row_sum_le, hX.1.col_sum_le⟩, hX.2⟩
  refine h1.trans (le_antisymm ?_ (lpPrimalObj_le_menuLPVal_of_integral hX'))
  obtain ⟨y', hy', hy'eq⟩ := exists_integralCapMatching_eq_menuLPVal (utilityAdvMat θ) cBar X
  rw [← hy'eq, lpPrimalObj_def, lpPrimalObj_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  simp only [utilityAdvMat_apply]
  by_cases hXij : X i j = 1
  · rw [hXij, mul_one]; exact mul_le_of_le_one_right (hadv i j hXij) (hy'.1.le_one i j)
  · simp [hy'.1.eq_zero_of_ne_one hXij, (isBinaryMenu_iff.mp hX.2 i j).resolve_right hXij]

theorem relOpt_le_menuLPVal_allMenu (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (cBar : Fin M → ℕ) (k : ℕ) (D : PMF (Equiv.Perm (Fin N))) :
    relOpt tie θ cBar k D ≤ menuLPVal (utilityAdvMat θ) cBar (allMenu N M) := by
  obtain ⟨X, _, hXeq⟩ := exists_feasibleMenu_eq_omniscientOpt tie θ cBar k D
  rw [relOpt_def, ← hXeq]
  exact (expectedWelfareOrder_sub_exit_le_menuLPVal tie θ X cBar D).trans
    (menuLPVal_le_allMenu (utilityAdvMat θ) cBar X)

theorem relOpt_eq_menuLPVal_allMenu (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (cBar : Fin M → ℕ) {k : ℕ} (hk : 1 ≤ k) (D : PMF (Equiv.Perm (Fin N))) :
    relOpt tie θ cBar k D = menuLPVal (utilityAdvMat θ) cBar (allMenu N M) := by
  refine le_antisymm (relOpt_le_menuLPVal_allMenu tie θ cBar k D) ?_
  obtain ⟨yStar, hyStar, hyStarEq⟩ :=
    exists_integralCapMatching_eq_menuLPVal (utilityAdvMat θ) cBar (allMenu N M)
  have hfeas : IsFeasibleMenu k yStar := isFeasibleMenu_iff.mpr ⟨hyStar.2, fun i ↦ by
    rw [menuSize_def]; exact (hyStar.1.row_sum_le i).trans (by exact_mod_cast hk)⟩
  have hExp : expectedWelfareOrder tie θ yStar cBar D - ∑ i : Fin N, θ i (exitOpt M) =
      menuLPVal (utilityAdvMat θ) cBar yStar := by
    rw [expectedWelfareOrder_sub_exit_eq]
    simp_rw [relRealizedWelfare_eq_menuLPVal_of_matching tie θ hyStar, ← Finset.sum_mul,
      sum_perm_pmf_toReal, one_mul]
  have hyStar_self : IsIntegralCapMatching cBar yStar yStar :=
    ⟨⟨hyStar.1.nonneg, fun _ _ h ↦ (isBinaryMenu_iff.mp hyStar.2 _ _).resolve_right h,
      hyStar.1.row_sum_le, hyStar.1.col_sum_le⟩, hyStar.2⟩
  have hle_opt : expectedWelfareOrder tie θ yStar cBar D - ∑ i : Fin N, θ i (exitOpt M) ≤
      relOpt tie θ cBar k D := by
    rw [relOpt_def]; exact sub_le_sub_right (expectedWelfareOrder_le_omniscientOpt tie θ hfeas D) _
  linarith [lpPrimalObj_le_menuLPVal_of_integral (w := utilityAdvMat θ) hyStar_self]

theorem omniscientOpt_eq_menuLPVal_allMenu_add_exit (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (cBar : Fin M → ℕ) {k : ℕ} (hk : 1 ≤ k)
    (D : PMF (Equiv.Perm (Fin N))) :
    omniscientOpt tie θ cBar k D =
      menuLPVal (utilityAdvMat θ) cBar (allMenu N M) + ∑ i : Fin N, θ i (exitOpt M) := by
  have h := relOpt_eq_menuLPVal_allMenu tie θ cBar hk D; rw [relOpt_def] at h; linarith

/-- Welfare loss decomposition: omniscient regret decomposes into nonnegative menu loss plus
nonnegative coordination loss. -/
theorem welfare_loss_decomposition (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) {k : ℕ} (hk : 1 ≤ k)
    (D : PMF (Equiv.Perm (Fin N))) (σ : Equiv.Perm (Fin N)) :
    (omniscientOpt tie θ cBar k D - realizedWelfare tie θ X cBar σ =
      (menuLPVal (utilityAdvMat θ) cBar (allMenu N M) - menuLPVal (utilityAdvMat θ) cBar X) +
        (menuLPVal (utilityAdvMat θ) cBar X - relRealizedWelfare tie θ X cBar σ)) ∧
      0 ≤ menuLPVal (utilityAdvMat θ) cBar (allMenu N M) - menuLPVal (utilityAdvMat θ) cBar X ∧
      0 ≤ menuLPVal (utilityAdvMat θ) cBar X - relRealizedWelfare tie θ X cBar σ := by
  have hopt := omniscientOpt_eq_menuLPVal_allMenu_add_exit tie θ cBar hk D
  refine ⟨?_, sub_nonneg.mpr (menuLPVal_le_allMenu (utilityAdvMat θ) cBar X),
    sub_nonneg.mpr (relRealizedWelfare_le_menuLPVal tie θ X cBar σ)⟩
  rw [hopt, relRealizedWelfare_def]; ring

/-! ## Section 4: Dual Shadow Prices (`lem:shadow_price`) -/

/-- Maximum net capacity-adjusted value $\max_{\ell \in [M]} (w_{i, \ell} - \lambda_\ell)$ for
$M > 0$. -/
def maxNetValue (w : Matrix (Fin N) (Fin M) ℝ) (lam : Fin M → ℝ) (i : Fin N) (hM : 0 < M) : ℝ :=
  (Finset.univ.image fun j : Fin M ↦ w i j - lam j).max'
    (Finset.Nonempty.image ⟨⟨0, hM⟩, Finset.mem_univ _⟩ _)

theorem le_maxNetValue (w : Matrix (Fin N) (Fin M) ℝ) (lam : Fin M → ℝ) (i : Fin N) (j : Fin M) :
    w i j - lam j ≤ maxNetValue w lam i j.pos := by
  unfold maxNetValue
  exact Finset.le_max' _ (w i j - lam j)
    (Finset.mem_image_of_mem (fun j' : Fin M ↦ w i j' - lam j') (Finset.mem_univ j))

theorem maxNetValue_le_iff (w : Matrix (Fin N) (Fin M) ℝ) (lam : Fin M → ℝ) (i : Fin N)
    (hM : 0 < M) {c : ℝ} : maxNetValue w lam i hM ≤ c ↔ ∀ j : Fin M, w i j - lam j ≤ c := by
  unfold maxNetValue; rw [Finset.max'_le_iff]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- For any dual-optimal pair $(\mu, \lambda)$, $\mu_i = \max(0, \max_j (w_{i, j} - \lambda_j))$. -/
theorem optimal_dual_mu_eq_max {w : Matrix (Fin N) (Fin M) ℝ} {cBar : Fin M → ℕ}
    {μ : Fin N → ℝ} {lam : Fin M → ℝ} (hopt : IsCapDualOptimal w cBar (allMenu N M) μ lam)
    (i : Fin N) : μ i = if hM : 0 < M then max 0 (maxNetValue w lam i hM) else 0 := by
  let μ' : Fin N → ℝ := fun r ↦ if hM : 0 < M then max 0 (maxNetValue w lam r hM) else 0
  have hle : ∀ r, μ' r ≤ μ r := fun r ↦ by
    dsimp [μ']; split_ifs with hM
    · exact max_le (hopt.1.mu_nonneg r) ((maxNetValue_le_iff w lam r hM).mpr fun j ↦
        sub_le_iff_le_add.mpr (hopt.1.le_add (allMenu_apply N M r j)))
    · exact hopt.1.mu_nonneg r
  have hd' : IsCapDualFeasible w (allMenu N M) μ' lam := by
    refine ⟨fun r ↦ ?_, fun j ↦ hopt.1.lambda_nonneg j, fun r j _ ↦ ?_⟩
    · dsimp [μ']; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
    · have hM : 0 < M := j.pos
      have h1 := le_maxNetValue w lam r j
      have h2 : maxNetValue w lam r hM ≤ μ' r := by simp [μ', hM]
      linarith
  have hobj := hopt.2 μ' lam hd'; rw [lpDualObj_def, lpDualObj_def] at hobj
  have hdiff : ∑ r : Fin N, (μ r - μ' r) ≤ 0 := by rw [Finset.sum_sub_distrib]; linarith
  have heq0 : ∑ r : Fin N, (μ r - μ' r) = 0 :=
    le_antisymm hdiff (Finset.sum_nonneg fun r _ ↦ sub_nonneg.mpr (hle r))
  exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
    sub_nonneg.mpr (hle r)).mp heq0 i (Finset.mem_univ i))

theorem optimal_dual_mu_eq_max_of_pos {w : Matrix (Fin N) (Fin M) ℝ} {cBar : Fin M → ℕ}
    {μ : Fin N → ℝ} {lam : Fin M → ℝ} (hopt : IsCapDualOptimal w cBar (allMenu N M) μ lam)
    (hM : 0 < M) (i : Fin N) : μ i = max 0 (maxNetValue w lam i hM) := by
  simpa [hM] using optimal_dual_mu_eq_max hopt i

/-- Shadow-price optimality characterization: given dual-optimal capacity shadow prices
$\boldsymbol{\lambda}$, there exists an integral optimal assignment $\mathbf{y}^*$ whose
per-patient matches maximize $\Delta_{i, j} - \lambda_j$. -/
theorem lem_shadow_price (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (cBar : Fin M → ℕ)
    (lam : Fin M → ℝ)
    (hlam : ∃ μ, IsCapDualOptimal (utilityAdvMat θ) cBar (allMenu N M) μ lam) :
    ∃ yStar, IsIntegralCapMatching cBar (allMenu N M) yStar ∧
      IsCapLPOptimal (utilityAdvMat θ) cBar (allMenu N M) yStar ∧
      (∀ i (hM : 0 < M), maxNetValue (utilityAdvMat θ) lam i hM < 0 → ∀ j, yStar i j = 0) ∧
      (∀ i (hM : 0 < M), 0 < maxNetValue (utilityAdvMat θ) lam i hM →
        ∃ j, yStar i j = 1 ∧
          utilityAdv θ i j - lam j = maxNetValue (utilityAdvMat θ) lam i hM) ∧
      (∀ i j, yStar i j = 1 →
        utilityAdv θ i j - lam j = max 0 (maxNetValue (utilityAdvMat θ) lam i j.pos)) := by
  obtain ⟨μ, hopt⟩ := hlam
  obtain ⟨yStar, hyInt, hyOpt, _⟩ :=
    exists_integralCapMatching_isCapLPOptimal (utilityAdvMat θ) cBar (allMenu N M)
  have heq := eq_of_isCapLPOptimal_of_isCapDualOptimal hyOpt hopt
  obtain ⟨hrow, _, hedge⟩ := (capLP_complementary_slackness_iff hyInt.1 hopt.1).mp heq
  have hμ := optimal_dual_mu_eq_max hopt
  have hy_edge : ∀ i j, yStar i j = 1 →
      utilityAdv θ i j - lam j = max 0 (maxNetValue (utilityAdvMat θ) lam i j.pos) := by
    intro i j hij; have hcs := hedge i j (allMenu_apply N M i j); rw [hij, mul_one] at hcs
    have hμi := hμ i; simp only [j.pos, ↓reduceDIte] at hμi
    simp only [utilityAdvMat_apply] at hcs hμi; linarith
  refine ⟨yStar, hyInt, hyOpt, ?_, ?_, hy_edge⟩
  · intro i hM hlt j
    rcases isBinaryMenu_iff.mp hyInt.2 i j with h0 | h1
    · exact h0
    · have he := hy_edge i j h1
      have hmax0 : max 0 (maxNetValue (utilityAdvMat θ) lam i j.pos) = 0 := max_eq_left hlt.le
      have hle := le_maxNetValue (utilityAdvMat θ) lam i j
      simp only [utilityAdvMat_apply] at hle; linarith
  · intro i hM hpos
    have hμi := hμ i; simp only [hM, ↓reduceDIte, max_eq_right hpos.le] at hμi
    have hsum1 : ∑ j : Fin M, yStar i j = 1 := by
      rcases mul_eq_zero.mp (hrow i) with h0 | h1
      · exfalso; linarith
      · linarith
    have hex1 : ∃ j : Fin M, yStar i j = 1 := by
      by_contra hnone; push Not at hnone
      have hall0 : ∀ j : Fin M, yStar i j = 0 :=
        fun j ↦ (isBinaryMenu_iff.mp hyInt.2 i j).resolve_right (hnone j)
      simp [hall0] at hsum1
    obtain ⟨j, hj⟩ := hex1
    exact ⟨j, hj, by have he := hy_edge i j hj; rwa [max_eq_right hpos.le] at he⟩

/-! ## Section 5: Offer-One Matching Policy (`subsec:heuristics`) -/

/-- The Offer-One menu $\mathbf{X}^{\mathrm{One}}$ solving the estimated-utility bipartite
matching LP, filtering out negative-advantage edges. -/
def offerOneMenu (θHat : Matrix (Fin N) (Fin (M + 1)) ℝ) (cBar : Fin M → ℕ) :
    Matrix (Fin N) (Fin M) ℝ :=
  let y₀ := Classical.choose
    (exists_integralCapMatching_isCapLPOptimal (utilityAdvMat θHat) cBar (allMenu N M))
  Matrix.of fun i j ↦ if y₀ i j = 1 ∧ 0 ≤ utilityAdv θHat i j then 1 else 0

theorem isBinaryMenu_offerOneMenu (θHat : Matrix (Fin N) (Fin (M + 1)) ℝ) (cBar : Fin M → ℕ) :
    IsBinaryMenu (offerOneMenu θHat cBar) := by
  rw [isBinaryMenu_iff]; intro i j; unfold offerOneMenu
  simp only [Matrix.of_apply]; split_ifs <;> simp

theorem utilityAdv_nonneg_of_offerOneMenu_eq_one {θHat : Matrix (Fin N) (Fin (M + 1)) ℝ}
    {cBar : Fin M → ℕ} {i : Fin N} {j : Fin M} (h : offerOneMenu θHat cBar i j = 1) :
    0 ≤ utilityAdv θHat i j := by
  unfold offerOneMenu at h; simp only [Matrix.of_apply] at h
  split_ifs at h with hcond
  · exact hcond.2
  · norm_num at h

theorem isIntegralCapMatching_offerOneMenu (θHat : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (cBar : Fin M → ℕ) : IsIntegralCapMatching cBar (allMenu N M) (offerOneMenu θHat cBar) := by
  set y₀ := Classical.choose
    (exists_integralCapMatching_isCapLPOptimal (utilityAdvMat θHat) cBar (allMenu N M))
  have hy₀ := Classical.choose_spec
    (exists_integralCapMatching_isCapLPOptimal (utilityAdvMat θHat) cBar (allMenu N M))
  have hle : ∀ i j, offerOneMenu θHat cBar i j ≤ y₀ i j := fun i j ↦ by
    unfold offerOneMenu; simp only [Matrix.of_apply]
    split_ifs with h
    · exact h.1.ge
    · exact hy₀.1.1.nonneg i j
  exact ⟨⟨fun i j ↦ (isBinaryMenu_offerOneMenu θHat cBar).entry_nonneg i j,
    fun i j h ↦ by simp at h,
    fun i ↦ (Finset.sum_le_sum fun j _ ↦ hle i j).trans (hy₀.1.1.row_sum_le i),
    fun j ↦ (Finset.sum_le_sum fun i _ ↦ hle i j).trans (hy₀.1.1.col_sum_le j)⟩,
    isBinaryMenu_offerOneMenu θHat cBar⟩

theorem isFeasibleMenu_one_offerOneMenu (θHat : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (cBar : Fin M → ℕ) : IsFeasibleMenu 1 (offerOneMenu θHat cBar) :=
  (isIntegralCapMatching_offerOneMenu θHat cBar).isFeasibleMenu_one

theorem isFeasibleMenu_offerOneMenu (θHat : Matrix (Fin N) (Fin (M + 1)) ℝ) (cBar : Fin M → ℕ)
    {k : ℕ} (hk : 1 ≤ k) : IsFeasibleMenu k (offerOneMenu θHat cBar) :=
  isFeasibleMenu_iff.mpr ⟨isBinaryMenu_offerOneMenu θHat cBar, fun i ↦
    ((isFeasibleMenu_iff.mp (isFeasibleMenu_one_offerOneMenu θHat cBar)).2 i).trans
      (by exact_mod_cast hk)⟩

theorem isCapLPOptimal_offerOneMenu (θHat : Matrix (Fin N) (Fin (M + 1)) ℝ) (cBar : Fin M → ℕ) :
    IsCapLPOptimal (utilityAdvMat θHat) cBar (allMenu N M) (offerOneMenu θHat cBar) := by
  set y₀ := Classical.choose
    (exists_integralCapMatching_isCapLPOptimal (utilityAdvMat θHat) cBar (allMenu N M))
  have hy₀ := Classical.choose_spec
    (exists_integralCapMatching_isCapLPOptimal (utilityAdvMat θHat) cBar (allMenu N M))
  have hge : lpPrimalObj (utilityAdvMat θHat) y₀ ≤
      lpPrimalObj (utilityAdvMat θHat) (offerOneMenu θHat cBar) := by
    rw [lpPrimalObj_def, lpPrimalObj_def]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    simp only [utilityAdvMat_apply]
    rcases isBinaryMenu_iff.mp hy₀.1.2 i j with h0 | h1
    · have hy0 : y₀ i j = 0 := h0
      have hX0 : offerOneMenu θHat cBar i j = 0 := by unfold offerOneMenu; simp [h0]
      rw [hy0, hX0]
    · have hy1 : y₀ i j = 1 := h1
      by_cases ha : 0 ≤ utilityAdv θHat i j
      · have hX1 : offerOneMenu θHat cBar i j = 1 := by unfold offerOneMenu; simp [h1, ha]
        rw [hy1, hX1]
      · have hX0 : offerOneMenu θHat cBar i j = 0 := by unfold offerOneMenu; simp [h1, ha]
        rw [hy1, hX0, mul_one, mul_zero]; exact (lt_of_not_ge ha).le
  exact ⟨(isIntegralCapMatching_offerOneMenu θHat cBar).1,
    fun y' hy' ↦ (hy₀.2.1.2 y' hy').trans hge⟩

theorem lpPrimalObj_offerOneMenu (θHat : Matrix (Fin N) (Fin (M + 1)) ℝ) (cBar : Fin M → ℕ) :
    lpPrimalObj (utilityAdvMat θHat) (offerOneMenu θHat cBar) =
      menuLPVal (utilityAdvMat θHat) cBar (allMenu N M) :=
  lpPrimalObj_eq_menuLPVal_of_isCapLPOptimal (isCapLPOptimal_offerOneMenu θHat cBar)

theorem offerOneMenu_optimal (θHat : Matrix (Fin N) (Fin (M + 1)) ℝ) (cBar : Fin M → ℕ)
    {y : Matrix (Fin N) (Fin M) ℝ} (hy : IsIntegralCapMatching cBar (allMenu N M) y) :
    lpPrimalObj (utilityAdvMat θHat) y ≤
      lpPrimalObj (utilityAdvMat θHat) (offerOneMenu θHat cBar) :=
  (isCapLPOptimal_offerOneMenu θHat cBar).2 y hy.1

theorem relRealizedWelfare_offerOneMenu_self (tie : TieRule N M)
    (θHat : Matrix (Fin N) (Fin (M + 1)) ℝ) (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) :
    relRealizedWelfare tie θHat (offerOneMenu θHat cBar) cBar σ =
      menuLPVal (utilityAdvMat θHat) cBar (allMenu N M) := by
  rw [relRealizedWelfare_eq_lpPrimalObj_of_matching_nonneg tie θHat
    (isIntegralCapMatching_offerOneMenu θHat cBar)
    (fun _ _ h ↦ utilityAdv_nonneg_of_offerOneMenu_eq_one h),
    lpPrimalObj_offerOneMenu]

theorem expectedWelfareOrder_offerOneMenu_self (tie : TieRule N M)
    (θHat : Matrix (Fin N) (Fin (M + 1)) ℝ) (cBar : Fin M → ℕ) {k : ℕ} (hk : 1 ≤ k)
    (D : PMF (Equiv.Perm (Fin N))) :
    expectedWelfareOrder tie θHat (offerOneMenu θHat cBar) cBar D =
      omniscientOpt tie θHat cBar k D := by
  have h1 := expectedWelfareOrder_sub_exit_eq tie θHat (offerOneMenu θHat cBar) cBar D
  simp_rw [relRealizedWelfare_offerOneMenu_self, ← Finset.sum_mul, sum_perm_pmf_toReal, one_mul]
    at h1
  have h2 := omniscientOpt_eq_menuLPVal_allMenu_add_exit tie θHat cBar hk D
  linarith

theorem offerOneMenu_zero_coord_loss (tie : TieRule N M) (θ θHat : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) :
    relRealizedWelfare tie θ (offerOneMenu θHat cBar) cBar σ =
      menuLPVal (utilityAdvMat θ) cBar (offerOneMenu θHat cBar) :=
  relRealizedWelfare_eq_menuLPVal_of_matching tie θ
    (isIntegralCapMatching_offerOneMenu θHat cBar) σ

end
end Papers.arxiv_2502_10353
