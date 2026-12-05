module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Prasad, Maria-Florina Balcan,
   Tuomas Sandholm, "Weakest Bidder Types and New Core-Selecting Combinatorial Auctions",
   arXiv:2505.13680 (v1), https://arxiv.org/abs/2505.13680v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Papers.arxiv_2505_13680.AuctionModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Winner Determination Formulations (IP and Bikhchandani–Ostroy LP Duality)

This module formalizes Section 5.1 ("Background on Winner Determination Formulations") of
Siddharth Prasad, Maria-Florina Balcan, and Tuomas Sandholm,
*"Weakest Bidder Types and New Core-Selecting Combinatorial Auctions"* (`arXiv:2505.13680v1`):

1. **Standard integer programming formulation `(WD-1)` (`\label{eq:wd}`, lines 234–241)**:
   defines binary XOR-bid feasibility `IsWD1Feasible` ($x_j(S) \in \{0, 1\}$, item capacity
   $\sum_{j \in N} \sum_{S \in B_j : S \ni m} x_j(S) \le 1$, and bidder XOR $\sum_{S \in B_j}
   x_j(S) \le 1$) and objective `wd1Obj`, proving exact equivalence between `(WD-1)` and
   `efficientWelfare B v` (`wd1Obj_le_efficientWelfare`,
   `exists_isWD1Feasible_eq_efficientWelfare`, `efficientWelfare_eq_sSup_wd1Obj`).
2. **Bikhchandani–Ostroy LP `(WD-2)` (`\label{eq:wd-lp}`, lines 245–255) and dual LP `(WD-2-D)`
   (`\label{eq:wd-lp-dual}`, lines 257–263)**:
   defines primal LP feasibility `IsWD2PrimalFeasible`, primal objective `wd2PrimalObj`, restricted
   and full dual LP feasibility `IsWD2DualFeasibleOn` / `IsWD2DualFeasible`, and dual objective
   `wd2DualObj`. Proves weak duality (`efficientWelfare_le_wd2DualObj`, `wd2_weak_duality`),
   primal integral attainment, explicit dual optimal attainment, and strong LP duality with
   integrality (`wd2_strong_duality_and_integrality`).
3. **Canonical `LinearProgramming.StrongDuality` LP bridge**: encodes `(WD-2)` / `(WD-2-D)`
   explicitly as an inequality-form LP `(wd2Matrix B Γ, wd2PrimalCost B Γ v, wd2DualCost B N)` over
   `WD2PrimalIdx B Γ` and `WD2DualIdx B`, proving exact feasibility equivalences
   (`wd2PackPrimal_isIneqDualFeasible_iff`, `wd2PackDual_isIneqPrimalFeasible_iff`) and invoking
   `LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible` and
   `LinearProgramming.sInf_ineqPrimalObj_eq_sSup_ineqDualObj_of_feasible`
   (`wd2_lp_strong_duality_via_linearProgramming`).

## Main declarations

- `Papers.arxiv_2505_13680.IsWD1Feasible`,
  `Papers.arxiv_2505_13680.wd1Obj`,
  `Papers.arxiv_2505_13680.allocationToWD1`,
  `Papers.arxiv_2505_13680.wd1Obj_le_efficientWelfare`,
  `Papers.arxiv_2505_13680.exists_isWD1Feasible_eq_efficientWelfare`,
  `Papers.arxiv_2505_13680.efficientWelfare_eq_sSup_wd1Obj`.
- `Papers.arxiv_2505_13680.IsWD2PrimalFeasible`,
  `Papers.arxiv_2505_13680.wd2PrimalObj`,
  `Papers.arxiv_2505_13680.IsWD2DualFeasibleOn`,
  `Papers.arxiv_2505_13680.IsWD2DualFeasible`,
  `Papers.arxiv_2505_13680.wd2DualObj`,
  `Papers.arxiv_2505_13680.efficientWelfare_le_wd2DualObj`,
  `Papers.arxiv_2505_13680.wd2_weak_duality`,
  `Papers.arxiv_2505_13680.exists_isWD2PrimalFeasible_eq_efficientWelfare`,
  `Papers.arxiv_2505_13680.exists_isWD2DualFeasible_eq_efficientWelfare`,
  `Papers.arxiv_2505_13680.wd2_strong_duality_and_integrality`.
- `Papers.arxiv_2505_13680.WD2PrimalIdx`,
  `Papers.arxiv_2505_13680.WD2DualIdx`,
  `Papers.arxiv_2505_13680.wd2Matrix`,
  `Papers.arxiv_2505_13680.wd2PackPrimal`,
  `Papers.arxiv_2505_13680.wd2PackDual`,
  `Papers.arxiv_2505_13680.wd2PackPrimal_isIneqDualFeasible_iff`,
  `Papers.arxiv_2505_13680.wd2PackDual_isIneqPrimalFeasible_iff`,
  `Papers.arxiv_2505_13680.wd2_lp_strong_duality_via_linearProgramming`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2505.13680v1`, Section 5.1,
lines 232–264):
- Integer program `(WD-1)` (`\label{eq:wd}`, lines 234–241): `IsWD1Feasible`, `wd1Obj`,
  `allocationToWD1`, `isWD1Feasible_allocationToWD1`, `wd1Obj_allocationToWD1`,
  `wd1Obj_le_efficientWelfare`, `exists_isWD1Feasible_eq_efficientWelfare`,
  `efficientWelfare_eq_sSup_wd1Obj`.
- Bikhchandani–Ostroy primal LP `(WD-2)` (`\label{eq:wd-lp}`, lines 245–255) and dual LP
  `(WD-2-D)` (`\label{eq:wd-lp-dual}`, lines 257–263): `IsWD2PrimalFeasible`, `wd2PrimalObj`,
  `IsWD2DualFeasibleOn`, `IsWD2DualFeasible`, `wd2DualObj`, `efficientWelfare_le_wd2DualObj`,
  `wd2_weak_duality`, `exists_isWD2PrimalFeasible_eq_efficientWelfare`,
  `exists_isWD2DualFeasible_eq_efficientWelfare`, `wd2_strong_duality_and_integrality`, and
  `wd2_lp_strong_duality_via_linearProgramming`.

## Formalization Notes

None in Section 5.1.
-/

public section

namespace Papers.arxiv_2505_13680

open scoped Matrix

/-! ### 1. Standard integer programming formulation `(WD-1)` (lines 234–241) -/

section WD1IntegerProgram

variable {N M : Type*} [Fintype N]

/-- Feasibility predicate for the binary winner-determination integer program:
- $x_j(S) \in \{0, 1\}$ for all $j \in N$ and $S \in B_j$;
- $\sum_{j \in N} \sum_{S \in B_j : S \ni m} x_j(S) \le 1$ for all $m \in M$;
- $\sum_{S \in B_j} x_j(S) \le 1$ for all $j \in N$. -/
def IsWD1Feasible [DecidableEq M] (B : N → Finset (Finset M)) (x : N → Finset M → ℝ) : Prop :=
  (∀ j : N, ∀ S ∈ B j, x j S = 0 ∨ x j S = 1) ∧
  (∀ m : M, ∑ j : N, ∑ S ∈ (B j).filter (fun S ↦ m ∈ S), x j S ≤ 1) ∧
  (∀ j : N, ∑ S ∈ B j, x j S ≤ 1)

/-- Definitional equality for `IsWD1Feasible`. -/
theorem isWD1Feasible_def [DecidableEq M] (B : N → Finset (Finset M)) (x : N → Finset M → ℝ) :
    IsWD1Feasible B x =
      ((∀ j : N, ∀ S ∈ B j, x j S = 0 ∨ x j S = 1) ∧
       (∀ m : M, ∑ j : N, ∑ S ∈ (B j).filter (fun S ↦ m ∈ S), x j S ≤ 1) ∧
       (∀ j : N, ∑ S ∈ B j, x j S ≤ 1)) := by rfl

/-- Objective function $\sum_{j \in N} \sum_{S \in B_j} v_j(S) x_j(S)$ of the binary
winner-determination integer program. -/
def wd1Obj (B : N → Finset (Finset M)) (v : N → Finset M → ℝ) (x : N → Finset M → ℝ) : ℝ :=
  ∑ j : N, ∑ S ∈ B j, v j S * x j S

/-- Definitional equality for `wd1Obj`. -/
theorem wd1Obj_def (B : N → Finset (Finset M)) (v : N → Finset M → ℝ) (x : N → Finset M → ℝ) :
    wd1Obj B v x = ∑ j : N, ∑ S ∈ B j, v j S * x j S := by rfl

/-- Indicator encoding $x_j(S) = \mathbf{1}[S = S_j]$ of an allocation $\vec{S}$ as a binary
bundle-assignment vector. -/
def allocationToWD1 [DecidableEq M] (S_vec : N → Finset M) : N → Finset M → ℝ :=
  fun j S ↦ if S = S_vec j then 1 else 0

omit [Fintype N] in
/-- Definitional equality for `allocationToWD1`. -/
theorem allocationToWD1_def [DecidableEq M] (S_vec : N → Finset M) :
    allocationToWD1 S_vec = fun j S ↦ if S = S_vec j then 1 else 0 := by rfl

omit [Fintype N] in
/-- Pointwise evaluation of `allocationToWD1`. -/
@[simp]
theorem allocationToWD1_apply [DecidableEq M] (S_vec : N → Finset M) (j : N) (S : Finset M) :
    allocationToWD1 S_vec j S = if S = S_vec j then 1 else 0 := by rfl

/-- Every feasible allocation $\vec{S} \in \Gamma(B)$ induces a feasible binary solution
`allocationToWD1 S_vec` satisfying `IsWD1Feasible`. -/
theorem isWD1Feasible_allocationToWD1 [DecidableEq M]
    {B : N → Finset (Finset M)} {S_vec : N → Finset M}
    (hS : S_vec ∈ feasibleAllocations B) :
    IsWD1Feasible B (allocationToWD1 S_vec) := by
  classical
  have hSf := mem_feasibleAllocations_iff.mp hS
  refine ⟨fun j S _ ↦ ?_, fun m ↦ ?_, fun j ↦ ?_⟩
  · simp only [allocationToWD1_apply]
    split_ifs <;> simp
  · have hterm : ∀ j : N,
        ∑ S ∈ (B j).filter (fun S ↦ m ∈ S), allocationToWD1 S_vec j S =
          if m ∈ S_vec j then 1 else 0 := by
      intro j
      by_cases hm : m ∈ S_vec j
      · simp only [hm, ↓reduceIte]
        rw [Finset.sum_eq_single (S_vec j)]
        · simp only [allocationToWD1_apply, ↓reduceIte]
        · intro S _ hne
          simp only [allocationToWD1_apply, hne, ↓reduceIte]
        · intro hnot
          exact False.elim (hnot (Finset.mem_filter.mpr ⟨hSf.mem_bids j, hm⟩))
      · simp only [hm, ↓reduceIte]
        refine Finset.sum_eq_zero fun S hS' ↦ ?_
        have hne : S ≠ S_vec j := fun heq ↦ hm (heq ▸ (Finset.mem_filter.mp hS').2)
        simp only [allocationToWD1_apply, hne, ↓reduceIte]
    simp_rw [hterm]
    by_cases hex : ∃ j : N, m ∈ S_vec j
    · obtain ⟨j₀, hj₀⟩ := hex
      calc ∑ j : N, (if m ∈ S_vec j then (1 : ℝ) else 0)
          = 1 := by
            rw [Finset.sum_eq_single j₀]
            · simp only [hj₀, ↓reduceIte]
            · intro j _ hne
              have hnot : m ∉ S_vec j := fun hm ↦
                Finset.disjoint_left.mp (hSf.disjoint hne) hm hj₀
              simp only [hnot, ↓reduceIte]
            · intro hnot; exact False.elim (hnot (Finset.mem_univ j₀))
        _ ≤ 1 := le_rfl
    · push Not at hex
      have h0 : ∑ j : N, (if m ∈ S_vec j then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp only [hex j, ↓reduceIte]
      linarith
  · simp only [allocationToWD1_apply]
    rw [Finset.sum_eq_single (S_vec j)]
    · simp only [↓reduceIte, le_refl]
    · intro S _ hne
      simp only [hne, ↓reduceIte]
    · intro hnot
      exact False.elim (hnot (hSf.mem_bids j))

/-- The objective value `wd1Obj` of `allocationToWD1 S_vec` equals `allocationWelfare v S_vec`
when $S_j \in B_j$ for all $j \in N$. -/
theorem wd1Obj_allocationToWD1 [DecidableEq M]
    {B : N → Finset (Finset M)} {v : N → Finset M → ℝ}
    {S_vec : N → Finset M} (hS : S_vec ∈ feasibleAllocations B) :
    wd1Obj B v (allocationToWD1 S_vec) = allocationWelfare v S_vec := by
  have hSf := mem_feasibleAllocations_iff.mp hS
  rw [wd1Obj_def, allocationWelfare_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [allocationToWD1_apply]
  rw [Finset.sum_eq_single (S_vec j)]
  · simp only [↓reduceIte, mul_one]
  · intro S _ hne
    simp only [hne, ↓reduceIte, mul_zero]
  · intro hnot
    exact False.elim (hnot (hSf.mem_bids j))

/-- Every feasible solution satisfying `IsWD1Feasible` has objective value at most
`efficientWelfare B v` whenever $\emptyset \in B_j$ and $v_j(\emptyset) = 0$ for all $j \in N$. -/
theorem wd1Obj_le_efficientWelfare [DecidableEq M]
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {v : N → Finset M → ℝ} (hv0 : ∀ j : N, v j ∅ = 0)
    {x : N → Finset M → ℝ} (hx : IsWD1Feasible B x) :
    wd1Obj B v x ≤ efficientWelfare B v := by
  classical
  have hx_nonneg : ∀ j : N, ∀ S ∈ B j, 0 ≤ x j S := by
    intro j S hS
    rcases hx.1 j S hS with h | h <;> linarith
  let S_vec : N → Finset M := fun j ↦
    if h : ∃ S ∈ B j, x j S = 1 then h.choose else ∅
  have hS_mem : ∀ j : N, S_vec j ∈ B j := by
    intro j
    dsimp [S_vec]
    split_ifs with h
    · exact h.choose_spec.1
    · exact h0 j
  have hS_unique : ∀ j : N, ∀ S ∈ B j, x j S = 1 → S = S_vec j := by
    intro j S hS h1
    have hex : ∃ T ∈ B j, x j T = 1 := ⟨S, hS, h1⟩
    have hS_vec : S_vec j = hex.choose := by
      dsimp [S_vec]
      rw [dite_eq_left]
    rw [hS_vec]
    by_contra hne
    have hsum := hx.2.2 j
    have hpair : x j S + x j hex.choose ≤ ∑ T ∈ B j, x j T := by
      have hsub : ({S, hex.choose} : Finset (Finset M)) ⊆ B j := by
        intro T hT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hT
        rcases hT with rfl | rfl
        · exact hS
        · exact hex.choose_spec.1
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun T hT _ ↦ hx_nonneg j T hT
      rwa [Finset.sum_pair hne] at hle
    have hch1 := hex.choose_spec.2
    linarith
  have hS_feas : S_vec ∈ feasibleAllocations B := by
    rw [mem_feasibleAllocations_iff, isFeasibleAllocation_iff]
    refine ⟨hS_mem, fun i j hij ↦ Finset.disjoint_left.mpr fun m hmi hmj ↦ ?_⟩
    have hi1 : x i (S_vec i) = 1 := by
      dsimp [S_vec] at hmi ⊢
      split_ifs at hmi ⊢ with hi
      · exact hi.choose_spec.2
      · simp at hmi
    have hj1 : x j (S_vec j) = 1 := by
      dsimp [S_vec] at hmj ⊢
      split_ifs at hmj ⊢ with hj
      · exact hj.choose_spec.2
      · simp at hmj
    have hm_cap := hx.2.1 m
    have hpair : (∑ S ∈ (B i).filter (fun S ↦ m ∈ S), x i S) +
        (∑ S ∈ (B j).filter (fun S ↦ m ∈ S), x j S) ≤
        ∑ k : N, ∑ S ∈ (B k).filter (fun S ↦ m ∈ S), x k S := by
      have hsub : ({i, j} : Finset N) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
        Finset.sum_nonneg fun S (hS : S ∈ (B k).filter (fun S ↦ m ∈ S)) ↦
          hx_nonneg k S (Finset.mem_filter.mp hS).1
      rwa [Finset.sum_pair hij] at hle
    have hle_i : (1 : ℝ) ≤ ∑ S ∈ (B i).filter (fun S ↦ m ∈ S), x i S := by
      rw [← hi1]
      exact Finset.single_le_sum (fun S hS ↦ hx_nonneg i S (Finset.mem_filter.mp hS).1)
        (Finset.mem_filter.mpr ⟨hS_mem i, hmi⟩)
    have hle_j : (1 : ℝ) ≤ ∑ S ∈ (B j).filter (fun S ↦ m ∈ S), x j S := by
      rw [← hj1]
      exact Finset.single_le_sum (fun S hS ↦ hx_nonneg j S (Finset.mem_filter.mp hS).1)
        (Finset.mem_filter.mpr ⟨hS_mem j, hmj⟩)
    linarith
  have hobj_eq : wd1Obj B v x = allocationWelfare v S_vec := by
    rw [wd1Obj_def, allocationWelfare_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hex : ∃ S ∈ B j, x j S = 1
    · rw [Finset.sum_eq_single (S_vec j)]
      · have h1 : x j (S_vec j) = 1 := by
          dsimp [S_vec]
          rw [dite_eq_left]
          exact hex.choose_spec.2
        rw [h1, mul_one]
      · intro S hS hne
        rcases hx.1 j S hS with h0' | h1'
        · rw [h0', mul_zero]
        · exact False.elim (hne (hS_unique j S hS h1'))
      · intro hnot; exact False.elim (hnot (hS_mem j))
    · have hS0 : S_vec j = ∅ := by
        dsimp [S_vec]
        rw [dite_eq_right]
        exact hex
      rw [hS0, hv0 j]
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rcases hx.1 j S hS with h0' | h1'
      · rw [h0', mul_zero]
      · exact False.elim (hex ⟨S, hS, h1'⟩)
  rw [hobj_eq]
  exact allocationWelfare_le_efficientWelfare v hS_feas

/-- Existence of a binary feasible solution satisfying `IsWD1Feasible` and attaining
`efficientWelfare B v` whenever $\emptyset \in B_j$ for all $j \in N$. -/
theorem exists_isWD1Feasible_eq_efficientWelfare [DecidableEq M]
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j) (v : N → Finset M → ℝ) :
    ∃ x : N → Finset M → ℝ, IsWD1Feasible B x ∧ wd1Obj B v x = efficientWelfare B v := by
  obtain ⟨S_star, hS_star⟩ := exists_isEfficientAllocation h0 v
  refine ⟨allocationToWD1 S_star, isWD1Feasible_allocationToWD1 hS_star.mem_feasibleAllocations, ?_⟩
  rw [wd1Obj_allocationToWD1 hS_star.mem_feasibleAllocations, hS_star.allocationWelfare_eq]

/-- Exact equivalence of the binary winner-determination integer program maximum with
`efficientWelfare B v`:
$$w(\vec{v}) = \sup \{ \mathrm{wd1Obj}(B, \vec{v}, x) : \mathrm{IsWD1Feasible}(B, x) \}.$$ -/
theorem efficientWelfare_eq_sSup_wd1Obj [DecidableEq M]
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {v : N → Finset M → ℝ} (hv0 : ∀ j : N, v j ∅ = 0) :
    efficientWelfare B v =
      sSup (wd1Obj B v '' {x : N → Finset M → ℝ | IsWD1Feasible B x}) := by
  obtain ⟨x_star, hx_star, heq⟩ := exists_isWD1Feasible_eq_efficientWelfare h0 v
  refine le_antisymm ?_ ?_
  · rw [← heq]
    refine le_csSup ⟨efficientWelfare B v, ?_⟩ ⟨x_star, hx_star, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    exact wd1Obj_le_efficientWelfare h0 hv0 hx
  · refine csSup_le ⟨wd1Obj B v x_star, x_star, hx_star, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact wd1Obj_le_efficientWelfare h0 hv0 hx

end WD1IntegerProgram

/-! ### 2. Bikhchandani–Ostroy LP `(WD-2)` and dual LP `(WD-2-D)` (lines 245–263) -/

section WD2BikhchandaniOstroyLP

variable {N M : Type*}

/-- Primal feasibility predicate for the Bikhchandani–Ostroy winner-determination linear program,
parameterized by a finite carrier `Γ : Finset (N → Finset M)` of feasible allocations:
- $x_j(S) \le \sum_{\vec{S} \in \Gamma : S_j = S} \delta(\vec{S})$ for all $j \in N, S \in B_j$;
- $\sum_{S \in B_j} x_j(S) \le 1$ for all $j \in N$;
- $\sum_{\vec{S} \in \Gamma} \delta(\vec{S}) \le 1$;
- $x_j(S) \ge 0$ for all $j \in N, S \in B_j$, and $\delta(\vec{S}) \ge 0$ for all
  $\vec{S} \in \Gamma$. -/
def IsWD2PrimalFeasible [DecidableEq M]
    (B : N → Finset (Finset M)) (Γ : Finset (N → Finset M))
    (x : N → Finset M → ℝ) (δ : (N → Finset M) → ℝ) : Prop :=
  (∀ j : N, ∀ S ∈ B j,
    x j S ≤ ∑ S_vec ∈ Γ.filter (fun S_vec ↦ S_vec j = S), δ S_vec) ∧
  (∀ j : N, ∑ S ∈ B j, x j S ≤ 1) ∧
  (∑ S_vec ∈ Γ, δ S_vec ≤ 1) ∧
  (∀ j : N, ∀ S ∈ B j, 0 ≤ x j S) ∧
  (∀ S_vec ∈ Γ, 0 ≤ δ S_vec)

/-- Definitional equality for `IsWD2PrimalFeasible`. -/
theorem isWD2PrimalFeasible_def [DecidableEq M]
    (B : N → Finset (Finset M)) (Γ : Finset (N → Finset M))
    (x : N → Finset M → ℝ) (δ : (N → Finset M) → ℝ) :
    IsWD2PrimalFeasible B Γ x δ =
      ((∀ j : N, ∀ S ∈ B j,
          x j S ≤ ∑ S_vec ∈ Γ.filter (fun S_vec ↦ S_vec j = S), δ S_vec) ∧
       (∀ j : N, ∑ S ∈ B j, x j S ≤ 1) ∧
       (∑ S_vec ∈ Γ, δ S_vec ≤ 1) ∧
       (∀ j : N, ∀ S ∈ B j, 0 ≤ x j S) ∧
       (∀ S_vec ∈ Γ, 0 ≤ δ S_vec)) := by rfl

/-- Primal objective function $\sum_{j \in N} \sum_{S \in B_j} v_j(S) x_j(S)$ of the
Bikhchandani–Ostroy winner-determination linear program. -/
def wd2PrimalObj [Fintype N] (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (x : N → Finset M → ℝ) : ℝ :=
  ∑ j : N, ∑ S ∈ B j, v j S * x j S

/-- Definitional equality for `wd2PrimalObj`. -/
theorem wd2PrimalObj_def [Fintype N] (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (x : N → Finset M → ℝ) :
    wd2PrimalObj B v x = ∑ j : N, ∑ S ∈ B j, v j S * x j S := by rfl

/-- Restricted dual feasibility predicate for `(WD-2-D)` over a finite allocation collection
`Γ : Finset (N → Finset M)`. -/
def IsWD2DualFeasibleOn [Fintype N]
    (B : N → Finset (Finset M)) (Γ : Finset (N → Finset M)) (v : N → Finset M → ℝ)
    (p : N → Finset M → ℝ) (π_b : N → ℝ) (π_s : ℝ) : Prop :=
  (∀ j : N, ∀ S ∈ B j, v j S - p j S ≤ π_b j) ∧
  (∀ S_vec ∈ Γ, ∑ j : N, p j (S_vec j) ≤ π_s)

/-- Definitional equality for `IsWD2DualFeasibleOn`. -/
theorem isWD2DualFeasibleOn_def [Fintype N]
    (B : N → Finset (Finset M)) (Γ : Finset (N → Finset M)) (v : N → Finset M → ℝ)
    (p : N → Finset M → ℝ) (π_b : N → ℝ) (π_s : ℝ) :
    IsWD2DualFeasibleOn B Γ v p π_b π_s =
      ((∀ j : N, ∀ S ∈ B j, v j S - p j S ≤ π_b j) ∧
       (∀ S_vec ∈ Γ, ∑ j : N, p j (S_vec j) ≤ π_s)) := by rfl

/-- Dual feasibility predicate for the Bikhchandani–Ostroy winner-determination dual linear
program:
- $\pi_j \ge v_j(S) - p_j(S)$ for all $j \in N$ and $S \in B_j$;
- $\pi_s \ge \sum_{j \in N} p_j(S_j)$ for all $\vec{S} \in \Gamma(B)$. -/
def IsWD2DualFeasible [Fintype N]
    (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (p : N → Finset M → ℝ) (π_b : N → ℝ) (π_s : ℝ) : Prop :=
  (∀ j : N, ∀ S ∈ B j, v j S - p j S ≤ π_b j) ∧
  (∀ S_vec ∈ feasibleAllocations B, ∑ j : N, p j (S_vec j) ≤ π_s)

/-- Definitional equality for `IsWD2DualFeasible`. -/
theorem isWD2DualFeasible_def [Fintype N]
    (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (p : N → Finset M → ℝ) (π_b : N → ℝ) (π_s : ℝ) :
    IsWD2DualFeasible B v p π_b π_s =
      ((∀ j : N, ∀ S ∈ B j, v j S - p j S ≤ π_b j) ∧
       (∀ S_vec ∈ feasibleAllocations B, ∑ j : N, p j (S_vec j) ≤ π_s)) := by rfl

/-- Logical characterization for `IsWD2DualFeasible`. -/
@[simp, grind =]
theorem isWD2DualFeasible_iff [Fintype N]
    {B : N → Finset (Finset M)} {v : N → Finset M → ℝ}
    {p : N → Finset M → ℝ} {π_b : N → ℝ} {π_s : ℝ} :
    IsWD2DualFeasible B v p π_b π_s ↔
      (∀ j : N, ∀ S ∈ B j, v j S - p j S ≤ π_b j) ∧
      (∀ S_vec ∈ feasibleAllocations B, ∑ j : N, p j (S_vec j) ≤ π_s) := Iff.rfl

/-- Bidder utility dual inequality from `IsWD2DualFeasible`. -/
theorem IsWD2DualFeasible.sub_price_le [Fintype N]
    {B : N → Finset (Finset M)} {v : N → Finset M → ℝ}
    {p : N → Finset M → ℝ} {π_b : N → ℝ} {π_s : ℝ}
    (hD : IsWD2DualFeasible B v p π_b π_s) {j : N} {S : Finset M} (hS : S ∈ B j) :
    v j S - p j S ≤ π_b j := hD.1 j S hS

/-- Seller revenue dual inequality from `IsWD2DualFeasible`. -/
theorem IsWD2DualFeasible.sum_price_le [Fintype N]
    {B : N → Finset (Finset M)} {v : N → Finset M → ℝ}
    {p : N → Finset M → ℝ} {π_b : N → ℝ} {π_s : ℝ}
    (hD : IsWD2DualFeasible B v p π_b π_s) {S_vec : N → Finset M}
    (hS : S_vec ∈ feasibleAllocations B) :
    ∑ j : N, p j (S_vec j) ≤ π_s := hD.2 S_vec hS

/-- Equivalence between `IsWD2DualFeasibleOn` and `IsWD2DualFeasible` when `Γ` enumerates
`feasibleAllocations B`. -/
theorem isWD2DualFeasibleOn_iff_isWD2DualFeasible [Fintype N]
    {B : N → Finset (Finset M)} {Γ : Finset (N → Finset M)}
    (hΓ : ∀ S_vec ∈ Γ, S_vec ∈ feasibleAllocations B)
    (hΓ_full : ∀ S_vec ∈ feasibleAllocations B, S_vec ∈ Γ)
    {v : N → Finset M → ℝ} {p : N → Finset M → ℝ} {π_b : N → ℝ} {π_s : ℝ} :
    IsWD2DualFeasibleOn B Γ v p π_b π_s ↔ IsWD2DualFeasible B v p π_b π_s :=
  ⟨fun ⟨hb, hs⟩ ↦ ⟨hb, fun S_vec hS_vec ↦ hs S_vec (hΓ_full S_vec hS_vec)⟩,
   fun ⟨hb, hs⟩ ↦ ⟨hb, fun S_vec hS_vec ↦ hs S_vec (hΓ S_vec hS_vec)⟩⟩

/-- Dual objective function $\sum_{j \in N} \pi_j + \pi_s$ of the Bikhchandani–Ostroy dual linear
program. -/
def wd2DualObj [Fintype N] (π_b : N → ℝ) (π_s : ℝ) : ℝ :=
  ∑ j : N, π_b j + π_s

/-- Definitional equality for `wd2DualObj`. -/
theorem wd2DualObj_def [Fintype N] (π_b : N → ℝ) (π_s : ℝ) :
    wd2DualObj π_b π_s = ∑ j : N, π_b j + π_s := by rfl

/-- Unconditional upper bound from dual feasibility: for every dual feasible
$(p, \vec{\pi}, \pi_s)$ satisfying `IsWD2DualFeasible`, the efficient social welfare satisfies
$w(\vec{v}) \le \sum_{j \in N} \pi_j + \pi_s$. -/
theorem efficientWelfare_le_wd2DualObj [Fintype N]
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {v : N → Finset M → ℝ}
    {p : N → Finset M → ℝ} {π_b : N → ℝ} {π_s : ℝ}
    (hD : IsWD2DualFeasible B v p π_b π_s) :
    efficientWelfare B v ≤ wd2DualObj π_b π_s := by
  obtain ⟨S_star, hS_star⟩ := exists_isEfficientAllocation h0 v
  rw [← hS_star.allocationWelfare_eq, allocationWelfare_def, wd2DualObj_def]
  have h1 : ∑ j : N, v j (S_star j) ≤ ∑ j : N, (π_b j + p j (S_star j)) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h := hD.1 j (S_star j)
      ((mem_feasibleAllocations_iff.mp hS_star.mem_feasibleAllocations).mem_bids j)
    linarith
  rw [Finset.sum_add_distrib] at h1
  have h2 := hD.2 S_star hS_star.mem_feasibleAllocations
  linarith

/-- Linear programming weak duality for the Bikhchandani–Ostroy winner-determination formulation:
for any primal feasible $(x, \delta)$ over $\Gamma \subseteq \Gamma(B)$ and any non-negative
restricted dual feasible $(p, \vec{\pi}, \pi_s)$,
$$\sum_{j \in N} \sum_{S \in B_j} v_j(S) x_j(S) \le \sum_{j \in N} \pi_j + \pi_s.$$ -/
theorem wd2_weak_duality_on [Fintype N] [DecidableEq M]
    {B : N → Finset (Finset M)} {Γ : Finset (N → Finset M)}
    (hΓ : ∀ S_vec ∈ Γ, S_vec ∈ feasibleAllocations B)
    {v : N → Finset M → ℝ}
    {x : N → Finset M → ℝ} {δ : (N → Finset M) → ℝ}
    (hP : IsWD2PrimalFeasible B Γ x δ)
    {p : N → Finset M → ℝ} {π_b : N → ℝ} {π_s : ℝ}
    (hD : IsWD2DualFeasibleOn B Γ v p π_b π_s)
    (hp_nonneg : ∀ j : N, ∀ S ∈ B j, 0 ≤ p j S)
    (hπb_nonneg : ∀ j : N, 0 ≤ π_b j)
    (hπs_nonneg : 0 ≤ π_s) :
    wd2PrimalObj B v x ≤ wd2DualObj π_b π_s := by
  rw [wd2PrimalObj_def, wd2DualObj_def]
  have hstep1 : ∑ j : N, ∑ S ∈ B j, v j S * x j S ≤
      ∑ j : N, ∑ S ∈ B j, (π_b j + p j S) * x j S := by
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun S hS ↦ ?_
    have hv_le : v j S ≤ π_b j + p j S := by linarith [hD.1 j S hS]
    exact mul_le_mul_of_nonneg_right hv_le (hP.2.2.2.1 j S hS)
  have hsplit : ∑ j : N, ∑ S ∈ B j, (π_b j + p j S) * x j S =
      (∑ j : N, π_b j * ∑ S ∈ B j, x j S) +
      (∑ j : N, ∑ S ∈ B j, p j S * x j S) := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hterm1 : ∑ j : N, π_b j * ∑ S ∈ B j, x j S ≤ ∑ j : N, π_b j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hP.2.1 j) (hπb_nonneg j)
  have hterm2 : ∑ j : N, ∑ S ∈ B j, p j S * x j S ≤
      ∑ j : N, ∑ S ∈ B j, p j S *
        ∑ S_vec ∈ Γ.filter (fun S_vec ↦ S_vec j = S), δ S_vec := by
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun S hS ↦ ?_
    exact mul_le_mul_of_nonneg_left (hP.1 j S hS) (hp_nonneg j S hS)
  have hrearrange : ∑ j : N, ∑ S ∈ B j, p j S *
        ∑ S_vec ∈ Γ.filter (fun S_vec ↦ S_vec j = S), δ S_vec =
      ∑ S_vec ∈ Γ, δ S_vec * ∑ j : N, p j (S_vec j) := by
    have hinner : ∀ j : N,
        ∑ S ∈ B j, p j S *
          ∑ S_vec ∈ Γ.filter (fun S_vec ↦ S_vec j = S), δ S_vec =
        ∑ S_vec ∈ Γ, δ S_vec * p j (S_vec j) := by
      intro j
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S_vec hS_vec ↦ ?_
      rw [Finset.sum_eq_single (S_vec j)]
      · simp only [↓reduceIte, mul_comm]
      · intro S _ hne
        simp only [hne.symm, ↓reduceIte]
      · intro hnot
        exact False.elim (hnot ((mem_feasibleAllocations_iff.mp (hΓ S_vec hS_vec)).mem_bids j))
    simp_rw [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hterm3 : ∑ S_vec ∈ Γ, δ S_vec * ∑ j : N, p j (S_vec j) ≤ π_s := by
    calc ∑ S_vec ∈ Γ, δ S_vec * ∑ j : N, p j (S_vec j)
        ≤ ∑ S_vec ∈ Γ, δ S_vec * π_s := by
          refine Finset.sum_le_sum fun S_vec hS_vec ↦ ?_
          exact mul_le_mul_of_nonneg_left (hD.2 S_vec hS_vec) (hP.2.2.2.2 S_vec hS_vec)
      _ = (∑ S_vec ∈ Γ, δ S_vec) * π_s := by rw [← Finset.sum_mul]
      _ ≤ 1 * π_s := mul_le_mul_of_nonneg_right hP.2.2.1 hπs_nonneg
      _ = π_s := one_mul π_s
  linarith

/-- Linear programming weak duality for the Bikhchandani–Ostroy winner-determination formulation
against full dual feasibility `IsWD2DualFeasible`. -/
theorem wd2_weak_duality [Fintype N] [DecidableEq M]
    {B : N → Finset (Finset M)} {Γ : Finset (N → Finset M)}
    (hΓ : ∀ S_vec ∈ Γ, S_vec ∈ feasibleAllocations B)
    {v : N → Finset M → ℝ}
    {x : N → Finset M → ℝ} {δ : (N → Finset M) → ℝ}
    (hP : IsWD2PrimalFeasible B Γ x δ)
    {p : N → Finset M → ℝ} {π_b : N → ℝ} {π_s : ℝ}
    (hD : IsWD2DualFeasible B v p π_b π_s)
    (hp_nonneg : ∀ j : N, ∀ S ∈ B j, 0 ≤ p j S)
    (hπb_nonneg : ∀ j : N, 0 ≤ π_b j)
    (hπs_nonneg : 0 ≤ π_s) :
    wd2PrimalObj B v x ≤ wd2DualObj π_b π_s :=
  wd2_weak_duality_on hΓ hP ⟨hD.1, fun S_vec hS_vec ↦ hD.2 S_vec (hΓ S_vec hS_vec)⟩
    hp_nonneg hπb_nonneg hπs_nonneg

/-- Integral primal attainment for the Bikhchandani–Ostroy primal linear program: any efficient
allocation $\vec{S}^* \in \Gamma(B)$ induces an integral primal feasible solution $(x^*, \delta^*)$
on any $\Gamma$ containing $\vec{S}^*$ with objective value equal to `efficientWelfare B v`. -/
theorem exists_isWD2PrimalFeasible_eq_efficientWelfare [Fintype N] [DecidableEq M]
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Γ : Finset (N → Finset M)} (hΓ : ∀ S_vec ∈ Γ, S_vec ∈ feasibleAllocations B)
    (hΓ_full : ∀ S_vec ∈ feasibleAllocations B, S_vec ∈ Γ)
    (v : N → Finset M → ℝ) :
    ∃ (x : N → Finset M → ℝ) (δ : (N → Finset M) → ℝ),
      IsWD2PrimalFeasible B Γ x δ ∧
      (∀ j : N, ∀ S ∈ B j, x j S = 0 ∨ x j S = 1) ∧
      (∀ S_vec ∈ Γ, δ S_vec = 0 ∨ δ S_vec = 1) ∧
      wd2PrimalObj B v x = efficientWelfare B v := by
  classical
  obtain ⟨S_star, hS_star⟩ := exists_isEfficientAllocation h0 v
  have hS_star_Γ : S_star ∈ Γ := hΓ_full S_star hS_star.mem_feasibleAllocations
  let x := allocationToWD1 S_star
  let δ : (N → Finset M) → ℝ := fun S_vec ↦ if S_vec = S_star then 1 else 0
  have hx_bin := isWD1Feasible_allocationToWD1 hS_star.mem_feasibleAllocations
  refine ⟨x, δ, ⟨fun j S hS ↦ ?_, hx_bin.2.2, ?_, fun j S hS ↦ ?_, fun S_vec _ ↦ ?_⟩,
    hx_bin.1, fun S_vec _ ↦ by dsimp [δ]; split_ifs <;> simp, ?_⟩
  · by_cases hEq : S = S_star j
    · subst hEq
      have hx1 : x j (S_star j) = 1 := by simp only [x, allocationToWD1_apply, ↓reduceIte]
      rw [hx1]
      have hmem : S_star ∈ Γ.filter (fun S_vec ↦ S_vec j = S_star j) :=
        Finset.mem_filter.mpr ⟨hS_star_Γ, rfl⟩
      have h1 : (1 : ℝ) ≤
          ∑ S_vec ∈ Γ.filter (fun S_vec ↦ S_vec j = S_star j), δ S_vec := by
        have hδ1 : δ S_star = 1 := by simp only [δ, ↓reduceIte]
        rw [← hδ1]
        exact Finset.single_le_sum (fun T _ ↦ by dsimp [δ]; split_ifs <;> norm_num) hmem
      exact h1
    · have hx0 : x j S = 0 := by simp only [x, allocationToWD1_apply, hEq, ↓reduceIte]
      rw [hx0]
      exact Finset.sum_nonneg fun T _ ↦ by dsimp [δ]; split_ifs <;> norm_num
  · dsimp [δ]
    rw [Finset.sum_eq_single S_star]
    · simp only [↓reduceIte, le_refl]
    · intro T _ hne'
      simp only [hne', ↓reduceIte]
    · intro hnot
      exact False.elim (hnot hS_star_Γ)
  · rcases hx_bin.1 j S hS with h0' | h1' <;> linarith
  · dsimp [δ]; split_ifs <;> norm_num
  · rw [wd2PrimalObj_def, ← wd1Obj_def, wd1Obj_allocationToWD1 (hΓ S_star hS_star_Γ),
      hS_star.allocationWelfare_eq]

/-- Explicit dual optimal attainment for the Bikhchandani–Ostroy dual linear program: setting
supporting bundle prices $p_j(S) = v_j(S)$, bidder utilities $\pi_j = 0$, and seller revenue
$\pi_s = w(\vec{v})$ yields a dual feasible solution with objective equal to
`efficientWelfare B v`. -/
theorem exists_isWD2DualFeasible_eq_efficientWelfare [Fintype N]
    {B : N → Finset (Finset M)} (v : N → Finset M → ℝ) :
    ∃ (p : N → Finset M → ℝ) (π_b : N → ℝ) (π_s : ℝ),
      IsWD2DualFeasible B v p π_b π_s ∧
      wd2DualObj π_b π_s = efficientWelfare B v := by
  refine ⟨v, fun _ ↦ 0, efficientWelfare B v, ⟨fun j S _ ↦ by simp, fun S_vec hS_vec ↦ ?_⟩, ?_⟩
  · rw [← allocationWelfare_def]
    exact allocationWelfare_le_efficientWelfare v hS_vec
  · simp only [wd2DualObj_def, Finset.sum_const_zero, zero_add]

/-- Strong linear programming duality and primal integrality for the Bikhchandani–Ostroy
winner-determination primal and dual formulations: whenever $\emptyset \in B_j$ and valuations are
non-negative, both the primal and dual linear programs attain the exact optimal objective value
$w(\vec{v})$, and the primal linear program admits an integral optimal solution. -/
theorem wd2_strong_duality_and_integrality [Fintype N] [DecidableEq M]
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Γ : Finset (N → Finset M)} (hΓ : ∀ S_vec ∈ Γ, S_vec ∈ feasibleAllocations B)
    (hΓ_full : ∀ S_vec ∈ feasibleAllocations B, S_vec ∈ Γ)
    {v : N → Finset M → ℝ}
    (hv_nonneg : ∀ j : N, ∀ S ∈ B j, 0 ≤ v j S) :
    ∃ (x : N → Finset M → ℝ) (δ : (N → Finset M) → ℝ)
      (p : N → Finset M → ℝ) (π_b : N → ℝ) (π_s : ℝ),
      IsWD2PrimalFeasible B Γ x δ ∧
      (∀ j : N, ∀ S ∈ B j, x j S = 0 ∨ x j S = 1) ∧
      (∀ S_vec ∈ Γ, δ S_vec = 0 ∨ δ S_vec = 1) ∧
      IsWD2DualFeasible B v p π_b π_s ∧
      (∀ j : N, ∀ S ∈ B j, 0 ≤ p j S) ∧
      (∀ j : N, 0 ≤ π_b j) ∧
      0 ≤ π_s ∧
      wd2PrimalObj B v x = efficientWelfare B v ∧
      wd2DualObj π_b π_s = efficientWelfare B v ∧
      (∀ x' δ', IsWD2PrimalFeasible B Γ x' δ' → wd2PrimalObj B v x' ≤ wd2PrimalObj B v x) ∧
      (∀ p' π_b' π_s', IsWD2DualFeasible B v p' π_b' π_s' →
        wd2DualObj π_b π_s ≤ wd2DualObj π_b' π_s') := by
  obtain ⟨x, δ, hP, hx_bin, hδ_bin, hP_eq⟩ :=
    exists_isWD2PrimalFeasible_eq_efficientWelfare h0 hΓ hΓ_full v
  have hπs_nn : 0 ≤ efficientWelfare B v := by
    have hS0 : (fun _ : N ↦ (∅ : Finset M)) ∈ feasibleAllocations B :=
      mem_feasibleAllocations_iff.mpr (isFeasibleAllocation_empty h0)
    have h0' : 0 ≤ allocationWelfare v (fun _ : N ↦ (∅ : Finset M)) := by
      rw [allocationWelfare_def]
      exact Finset.sum_nonneg fun j _ ↦ hv_nonneg j ∅ (h0 j)
    exact h0'.trans (allocationWelfare_le_efficientWelfare v hS0)
  have hD_canon : IsWD2DualFeasible B v v (fun _ ↦ 0) (efficientWelfare B v) :=
    ⟨fun j S _ ↦ by simp, fun S_vec hS_vec ↦ by
      rw [← allocationWelfare_def]; exact allocationWelfare_le_efficientWelfare v hS_vec⟩
  have hD_canon_eq : wd2DualObj (fun _ : N ↦ (0 : ℝ)) (efficientWelfare B v) =
      efficientWelfare B v := by
    simp only [wd2DualObj_def, Finset.sum_const_zero, zero_add]
  refine ⟨x, δ, v, fun _ ↦ 0, efficientWelfare B v, hP, hx_bin, hδ_bin, hD_canon,
    hv_nonneg, fun _ ↦ le_rfl, hπs_nn, hP_eq, hD_canon_eq, fun x' δ' hP' ↦ ?_,
    fun p' π_b' π_s' hD' ↦ ?_⟩
  · rw [hP_eq, ← hD_canon_eq]
    exact wd2_weak_duality hΓ hP' hD_canon hv_nonneg (fun _ ↦ le_rfl) hπs_nn
  · rw [hD_canon_eq]
    exact efficientWelfare_le_wd2DualObj h0 hD'

end WD2BikhchandaniOstroyLP

/-! ### 3. Canonical `LinearProgramming.StrongDuality` LP bridge for `(WD-2)` / `(WD-2-D)` -/

section WD2LinearProgrammingDualityBridge

variable {N M : Type*}

/-- Index type for `(WD-2)` primal variables (`x j S` for `S ∈ B j`, and `δ S_vec` for
`S_vec ∈ Γ`), equivalently the constraint index type of the inequality-form primal LP
`(WD-2-D)`. -/
abbrev WD2PrimalIdx (B : N → Finset (Finset M)) (Γ : Finset (N → Finset M)) :=
  ((j : N) × {S : Finset M // S ∈ B j}) ⊕ {S_vec : N → Finset M // S_vec ∈ Γ}

/-- Index type for `(WD-2-D)` non-negative dual variables (`p j S` for `S ∈ B j`, bidder
utilities `π_b j`, and seller revenue `π_s`), equivalently the variable index type of the
inequality-form primal LP `(WD-2-D)`. -/
abbrev WD2DualIdx (B : N → Finset (Finset M)) :=
  ((j : N) × {S : Finset M // S ∈ B j}) ⊕ N ⊕ Unit

/-- Constraint matrix of the Bikhchandani–Ostroy LP pair `(WD-2)` / `(WD-2-D)` in
`LinearProgramming.IsIneqPrimalFeasible` / `IsIneqDualFeasible` standard inequality form. -/
noncomputable def wd2Matrix [DecidableEq N] [DecidableEq M]
    (B : N → Finset (Finset M)) (Γ : Finset (N → Finset M)) :
    Matrix (WD2PrimalIdx B Γ) (WD2DualIdx B) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | .inl ⟨j, ⟨S, _⟩⟩, .inl ⟨j', ⟨S', _⟩⟩ => if j = j' ∧ S = S' then 1 else 0
    | .inl ⟨j, _⟩, .inr (.inl j') => if j = j' then 1 else 0
    | .inl _, .inr (.inr ()) => 0
    | .inr ⟨S_vec, _⟩, .inl ⟨j', ⟨S', _⟩⟩ => if S' = S_vec j' then -1 else 0
    | .inr _, .inr (.inl _) => 0
    | .inr _, .inr (.inr ()) => 1

/-- Definitional equality for `wd2Matrix`. -/
theorem wd2Matrix_def [DecidableEq N] [DecidableEq M]
    (B : N → Finset (Finset M)) (Γ : Finset (N → Finset M)) :
    wd2Matrix B Γ = Matrix.of fun r c ↦
      match r, c with
      | .inl ⟨j, ⟨S, _⟩⟩, .inl ⟨j', ⟨S', _⟩⟩ => if j = j' ∧ S = S' then 1 else 0
      | .inl ⟨j, _⟩, .inr (.inl j') => if j = j' then 1 else 0
      | .inl _, .inr (.inr ()) => 0
      | .inr ⟨S_vec, _⟩, .inl ⟨j', ⟨S', _⟩⟩ => if S' = S_vec j' then -1 else 0
      | .inr _, .inr (.inl _) => 0
      | .inr _, .inr (.inr ()) => 1 := by rfl

/-- Primal objective vector `b` (`v j S` on bundle allocations, `0` on `δ`) in `(WD-2)`. -/
def wd2PrimalCost (B : N → Finset (Finset M)) (Γ : Finset (N → Finset M))
    (v : N → Finset M → ℝ) : WD2PrimalIdx B Γ → ℝ
  | .inl ⟨j, ⟨S, _⟩⟩ => v j S
  | .inr _ => 0

/-- Cost vector `c` (`0` on `p j S`, `1` on `π_b j`, `1` on `π_s`) in `(WD-2-D)`. -/
def wd2DualCost (B : N → Finset (Finset M)) : WD2DualIdx B → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr ()) => 1

/-- Pack `(x, δ)` into `WD2PrimalIdx B Γ → ℝ`. -/
def wd2PackPrimal (B : N → Finset (Finset M)) (Γ : Finset (N → Finset M))
    (x : N → Finset M → ℝ) (δ : (N → Finset M) → ℝ) : WD2PrimalIdx B Γ → ℝ
  | .inl ⟨j, ⟨S, _⟩⟩ => x j S
  | .inr ⟨S_vec, _⟩ => δ S_vec

/-- Pack `(p, π_b, π_s)` into `WD2DualIdx B → ℝ`. -/
def wd2PackDual (B : N → Finset (Finset M))
    (p : N → Finset M → ℝ) (π_b : N → ℝ) (π_s : ℝ) : WD2DualIdx B → ℝ
  | .inl ⟨j, ⟨S, _⟩⟩ => p j S
  | .inr (.inl j) => π_b j
  | .inr (.inr ()) => π_s

/-- Unpack bundle assignments `x` from `y : WD2PrimalIdx B Γ → ℝ` (zero outside `B j`). -/
noncomputable def wd2UnpackX
    (B : N → Finset (Finset M)) (Γ : Finset (N → Finset M))
    (y : WD2PrimalIdx B Γ → ℝ) (j : N) (S : Finset M) : ℝ :=
  let _ := Classical.propDecidable (S ∈ B j)
  if h : S ∈ B j then y (.inl ⟨j, ⟨S, h⟩⟩) else 0

/-- Unpack allocation weights `δ` from `y : WD2PrimalIdx B Γ → ℝ` (zero outside `Γ`). -/
noncomputable def wd2UnpackDelta
    (B : N → Finset (Finset M)) (Γ : Finset (N → Finset M))
    (y : WD2PrimalIdx B Γ → ℝ) (S_vec : N → Finset M) : ℝ :=
  let _ := Classical.propDecidable (S_vec ∈ Γ)
  if h : S_vec ∈ Γ then y (.inr ⟨S_vec, h⟩) else 0

/-- Unpack bundle prices `p` from `z : WD2DualIdx B → ℝ` (zero outside `B j`). -/
noncomputable def wd2UnpackPrice
    (B : N → Finset (Finset M)) (z : WD2DualIdx B → ℝ) (j : N) (S : Finset M) : ℝ :=
  let _ := Classical.propDecidable (S ∈ B j)
  if h : S ∈ B j then z (.inl ⟨j, ⟨S, h⟩⟩) else 0

private lemma wd2PackPrimal_unpack
    (B : N → Finset (Finset M)) (Γ : Finset (N → Finset M))
    (y : WD2PrimalIdx B Γ → ℝ) :
    wd2PackPrimal B Γ (wd2UnpackX B Γ y) (wd2UnpackDelta B Γ y) = y := by
  ext r
  rcases r with ⟨j, ⟨S, hS⟩⟩ | ⟨S_vec, hS_vec⟩
  · simp only [wd2PackPrimal, wd2UnpackX, hS, ↓reduceDIte]
  · simp only [wd2PackPrimal, wd2UnpackDelta, hS_vec, ↓reduceDIte]

private lemma wd2PackDual_unpack
    (B : N → Finset (Finset M)) (z : WD2DualIdx B → ℝ) :
    wd2PackDual B (wd2UnpackPrice B z) (fun j ↦ z (.inr (.inl j))) (z (.inr (.inr ()))) = z := by
  ext c
  rcases c with ⟨j, ⟨S, hS⟩⟩ | j | u
  · simp only [wd2PackDual, wd2UnpackPrice, hS, ↓reduceDIte]
  · rfl
  · cases u; rfl

private lemma wd2PrimalCost_dotProduct_wd2PackPrimal [Fintype N]
    (B : N → Finset (Finset M)) (Γ : Finset (N → Finset M))
    (v : N → Finset M → ℝ) (x : N → Finset M → ℝ) (δ : (N → Finset M) → ℝ) :
    wd2PrimalCost B Γ v ⬝ᵥ wd2PackPrimal B Γ x δ = wd2PrimalObj B v x := by
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma, wd2PrimalObj_def]
  have hzero : ∑ S_vec : {S_vec // S_vec ∈ Γ},
      wd2PrimalCost B Γ v (.inr S_vec) * wd2PackPrimal B Γ x δ (.inr S_vec) = 0 :=
    Finset.sum_eq_zero fun S_vec _ ↦ by simp only [wd2PrimalCost, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoe : (∑ S : {S // S ∈ B j}, v j S.1 * x j S.1) = ∑ S ∈ B j, v j S * x j S :=
    Finset.sum_coe_sort (B j) (fun S ↦ v j S * x j S)
  simpa only [wd2PrimalCost, wd2PackPrimal] using hcoe

private lemma wd2DualCost_dotProduct_wd2PackDual [Fintype N]
    (B : N → Finset (Finset M)) (p : N → Finset M → ℝ) (π_b : N → ℝ) (π_s : ℝ) :
    wd2DualCost B ⬝ᵥ wd2PackDual B p π_b π_s = wd2DualObj π_b π_s := by
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, wd2DualObj_def]
  have hzero : ∑ c : (j : N) × {S // S ∈ B j},
      wd2DualCost B (.inl c) * wd2PackDual B p π_b π_s (.inl c) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by simp only [wd2DualCost, zero_mul]
  have hunit : ∑ u : Unit,
      wd2DualCost B (.inr (.inr u)) * wd2PackDual B p π_b π_s (.inr (.inr u)) = π_s := by
    simp [wd2DualCost, wd2PackDual]
  rw [hzero, zero_add, hunit]
  simp only [wd2DualCost, wd2PackDual, one_mul]

private lemma wd2Matrix_mulVec_inl [Fintype N] [DecidableEq N] [DecidableEq M]
    (B : N → Finset (Finset M)) (Γ : Finset (N → Finset M))
    (p : N → Finset M → ℝ) (π_b : N → ℝ) (π_s : ℝ) (j : N) (S : Finset M) (hS : S ∈ B j) :
    (wd2Matrix B Γ *ᵥ wd2PackDual B p π_b π_s) (.inl ⟨j, ⟨S, hS⟩⟩) = p j S + π_b j := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sigma]
  have hleft : (∑ j' : N, ∑ S' : {S' // S' ∈ B j'},
      wd2Matrix B Γ (.inl ⟨j, ⟨S, hS⟩⟩) (.inl ⟨j', S'⟩) *
        wd2PackDual B p π_b π_s (.inl ⟨j', S'⟩)) = p j S := by
    have hinner : ∀ j' : N, (∑ S' : {S' // S' ∈ B j'},
        wd2Matrix B Γ (.inl ⟨j, ⟨S, hS⟩⟩) (.inl ⟨j', S'⟩) *
          wd2PackDual B p π_b π_s (.inl ⟨j', S'⟩)) =
        if j = j' then p j S else 0 := by
      intro j'
      have hcoe : (∑ S' : {S' // S' ∈ B j'},
          (if j = j' ∧ S = S'.1 then (1 : ℝ) else 0) * p j' S'.1) =
          ∑ S' ∈ B j', (if j = j' ∧ S = S' then (1 : ℝ) else 0) * p j' S' :=
        Finset.sum_coe_sort (B j') (fun S' ↦ (if j = j' ∧ S = S' then (1 : ℝ) else 0) * p j' S')
      change (∑ S' : {S' // S' ∈ B j'},
        (if j = j' ∧ S = S'.1 then (1 : ℝ) else 0) * p j' S'.1) = if j = j' then p j S else 0
      rw [hcoe]
      by_cases hj : j = j'
      · subst hj
        simp only [true_and, ↓reduceIte]
        rw [Finset.sum_eq_single S]
        · simp only [↓reduceIte, one_mul]
        · intro S' _ hne
          simp only [hne.symm, ↓reduceIte, zero_mul]
        · intro hnot; exact False.elim (hnot hS)
      · simp only [hj, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    simp_rw [hinner]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
    · intro j' _ hne
      simp only [hne.symm, ↓reduceIte]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
  have hmid : (∑ j' : N,
      wd2Matrix B Γ (.inl ⟨j, ⟨S, hS⟩⟩) (.inr (.inl j')) *
        wd2PackDual B p π_b π_s (.inr (.inl j'))) = π_b j := by
    change (∑ j' : N, (if j = j' then (1 : ℝ) else 0) * π_b j') = π_b j
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, one_mul]
    · intro j' _ hne
      simp only [hne.symm, ↓reduceIte, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
  have hright : (∑ u : Unit,
      wd2Matrix B Γ (.inl ⟨j, ⟨S, hS⟩⟩) (.inr (.inr u)) *
        wd2PackDual B p π_b π_s (.inr (.inr u))) = 0 := by
    simp [wd2Matrix_def]
  rw [hleft, hmid, hright, add_zero]

private lemma wd2Matrix_mulVec_inr [Fintype N] [DecidableEq N] [DecidableEq M]
    {B : N → Finset (Finset M)} {Γ : Finset (N → Finset M)}
    (hΓ : ∀ S_vec ∈ Γ, ∀ j : N, S_vec j ∈ B j)
    (p : N → Finset M → ℝ) (π_b : N → ℝ) (π_s : ℝ)
    (S_vec : N → Finset M) (hS_vec : S_vec ∈ Γ) :
    (wd2Matrix B Γ *ᵥ wd2PackDual B p π_b π_s) (.inr ⟨S_vec, hS_vec⟩) =
      -(∑ j : N, p j (S_vec j)) + π_s := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sigma]
  have hleft : (∑ j' : N, ∑ S' : {S' // S' ∈ B j'},
      wd2Matrix B Γ (.inr ⟨S_vec, hS_vec⟩) (.inl ⟨j', S'⟩) *
        wd2PackDual B p π_b π_s (.inl ⟨j', S'⟩)) = -(∑ j' : N, p j' (S_vec j')) := by
    have hinner : ∀ j' : N, (∑ S' : {S' // S' ∈ B j'},
        wd2Matrix B Γ (.inr ⟨S_vec, hS_vec⟩) (.inl ⟨j', S'⟩) *
          wd2PackDual B p π_b π_s (.inl ⟨j', S'⟩)) = -p j' (S_vec j') := by
      intro j'
      have hcoe : (∑ S' : {S' // S' ∈ B j'},
          (if S'.1 = S_vec j' then (-1 : ℝ) else 0) * p j' S'.1) =
          ∑ S' ∈ B j', (if S' = S_vec j' then (-1 : ℝ) else 0) * p j' S' :=
        Finset.sum_coe_sort (B j')
          (fun S' ↦ (if S' = S_vec j' then (-1 : ℝ) else 0) * p j' S')
      change (∑ S' : {S' // S' ∈ B j'},
        (if S'.1 = S_vec j' then (-1 : ℝ) else 0) * p j' S'.1) = -p j' (S_vec j')
      rw [hcoe, Finset.sum_eq_single (S_vec j')]
      · simp only [↓reduceIte, neg_mul, one_mul]
      · intro S' _ hne
        simp only [hne, ↓reduceIte, zero_mul]
      · intro hnot
        exact False.elim (hnot (hΓ S_vec hS_vec j'))
    simp_rw [hinner, Finset.sum_neg_distrib]
  have hmid : (∑ j' : N,
      wd2Matrix B Γ (.inr ⟨S_vec, hS_vec⟩) (.inr (.inl j')) *
        wd2PackDual B p π_b π_s (.inr (.inl j'))) = 0 :=
    Finset.sum_eq_zero fun j' _ ↦ by simp only [wd2Matrix_def, Matrix.of_apply, zero_mul]
  have hright : (∑ u : Unit,
      wd2Matrix B Γ (.inr ⟨S_vec, hS_vec⟩) (.inr (.inr u)) *
        wd2PackDual B p π_b π_s (.inr (.inr u))) = π_s := by
    simp [wd2Matrix_def, wd2PackDual]
  rw [hleft, hmid, hright, zero_add]

private lemma wd2Matrix_transpose_mulVec_inl [Fintype N] [DecidableEq N] [DecidableEq M]
    (B : N → Finset (Finset M)) (Γ : Finset (N → Finset M))
    (x : N → Finset M → ℝ) (δ : (N → Finset M) → ℝ)
    (j : N) (S : Finset M) (hS : S ∈ B j) :
    ((wd2Matrix B Γ)ᵀ *ᵥ wd2PackPrimal B Γ x δ) (.inl ⟨j, ⟨S, hS⟩⟩) =
      x j S - ∑ S_vec ∈ Γ.filter (fun S_vec ↦ S_vec j = S), δ S_vec := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma]
  have hleft : (∑ j' : N, ∑ S' : {S' // S' ∈ B j'},
      (wd2Matrix B Γ)ᵀ (.inl ⟨j, ⟨S, hS⟩⟩) (.inl ⟨j', S'⟩) *
        wd2PackPrimal B Γ x δ (.inl ⟨j', S'⟩)) = x j S := by
    have hinner : ∀ j' : N, (∑ S' : {S' // S' ∈ B j'},
        (wd2Matrix B Γ)ᵀ (.inl ⟨j, ⟨S, hS⟩⟩) (.inl ⟨j', S'⟩) *
          wd2PackPrimal B Γ x δ (.inl ⟨j', S'⟩)) = if j' = j then x j S else 0 := by
      intro j'
      have hcoe : (∑ S' : {S' // S' ∈ B j'},
          (if j' = j ∧ S'.1 = S then (1 : ℝ) else 0) * x j' S'.1) =
          ∑ S' ∈ B j', (if j' = j ∧ S' = S then (1 : ℝ) else 0) * x j' S' :=
        Finset.sum_coe_sort (B j') (fun S' ↦ (if j' = j ∧ S' = S then (1 : ℝ) else 0) * x j' S')
      change (∑ S' : {S' // S' ∈ B j'},
        (if j' = j ∧ S'.1 = S then (1 : ℝ) else 0) * x j' S'.1) = if j' = j then x j S else 0
      rw [hcoe]
      by_cases hj : j' = j
      · subst hj
        simp only [true_and, ↓reduceIte]
        rw [Finset.sum_eq_single S]
        · simp only [↓reduceIte, one_mul]
        · intro S' _ hne
          simp only [hne, ↓reduceIte, zero_mul]
        · intro hnot; exact False.elim (hnot hS)
      · simp only [hj, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    simp_rw [hinner]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
    · intro j' _ hne
      simp only [hne, ↓reduceIte]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
  have hright : (∑ S_vec : {S_vec // S_vec ∈ Γ},
      (wd2Matrix B Γ)ᵀ (.inl ⟨j, ⟨S, hS⟩⟩) (.inr S_vec) *
        wd2PackPrimal B Γ x δ (.inr S_vec)) =
      -(∑ S_vec ∈ Γ.filter (fun S_vec ↦ S_vec j = S), δ S_vec) := by
    have hcoe : (∑ S_vec : {S_vec // S_vec ∈ Γ},
        (if S = S_vec.1 j then (-1 : ℝ) else 0) * δ S_vec.1) =
        ∑ S_vec ∈ Γ, (if S = S_vec j then (-1 : ℝ) else 0) * δ S_vec :=
      Finset.sum_coe_sort Γ (fun S_vec ↦ (if S = S_vec j then (-1 : ℝ) else 0) * δ S_vec)
    change (∑ S_vec : {S_vec // S_vec ∈ Γ},
      (if S = S_vec.1 j then (-1 : ℝ) else 0) * δ S_vec.1) =
      -(∑ S_vec ∈ Γ.filter (fun S_vec ↦ S_vec j = S), δ S_vec)
    rw [hcoe, Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S_vec _ ↦ ?_
    by_cases hEq : S_vec j = S
    · simp only [hEq, ↓reduceIte, neg_mul, one_mul]
    · have hEq' : S ≠ S_vec j := fun h ↦ hEq h.symm
      simp only [hEq, hEq', ↓reduceIte, zero_mul, neg_zero]
  rw [hleft, hright, sub_eq_add_neg]

private lemma wd2Matrix_transpose_mulVec_inr_inl [Fintype N] [DecidableEq N] [DecidableEq M]
    (B : N → Finset (Finset M)) (Γ : Finset (N → Finset M))
    (x : N → Finset M → ℝ) (δ : (N → Finset M) → ℝ) (j : N) :
    ((wd2Matrix B Γ)ᵀ *ᵥ wd2PackPrimal B Γ x δ) (.inr (.inl j)) = ∑ S ∈ B j, x j S := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma]
  have hleft : (∑ j' : N, ∑ S' : {S' // S' ∈ B j'},
      (wd2Matrix B Γ)ᵀ (.inr (.inl j)) (.inl ⟨j', S'⟩) *
        wd2PackPrimal B Γ x δ (.inl ⟨j', S'⟩)) = ∑ S ∈ B j, x j S := by
    have hinner : ∀ j' : N, (∑ S' : {S' // S' ∈ B j'},
        (wd2Matrix B Γ)ᵀ (.inr (.inl j)) (.inl ⟨j', S'⟩) *
          wd2PackPrimal B Γ x δ (.inl ⟨j', S'⟩)) = if j' = j then ∑ S ∈ B j, x j S else 0 := by
      intro j'
      have hcoe : (∑ S' : {S' // S' ∈ B j'},
          (if j' = j then (1 : ℝ) else 0) * x j' S'.1) =
          ∑ S' ∈ B j', (if j' = j then (1 : ℝ) else 0) * x j' S' :=
        Finset.sum_coe_sort (B j') (fun S' ↦ (if j' = j then (1 : ℝ) else 0) * x j' S')
      change (∑ S' : {S' // S' ∈ B j'},
        (if j' = j then (1 : ℝ) else 0) * x j' S'.1) = if j' = j then ∑ S ∈ B j, x j S else 0
      rw [hcoe]
      by_cases hj : j' = j
      · subst hj; simp only [↓reduceIte, one_mul]
      · simp only [hj, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    simp_rw [hinner]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
    · intro j' _ hne; simp only [hne, ↓reduceIte]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
  have hright : (∑ S_vec : {S_vec // S_vec ∈ Γ},
      (wd2Matrix B Γ)ᵀ (.inr (.inl j)) (.inr S_vec) *
        wd2PackPrimal B Γ x δ (.inr S_vec)) = 0 :=
    Finset.sum_eq_zero fun S_vec _ ↦ by
      simp only [Matrix.transpose_apply, wd2Matrix_def, Matrix.of_apply, zero_mul]
  rw [hleft, hright, add_zero]

private lemma wd2Matrix_transpose_mulVec_inr_inr [Fintype N] [DecidableEq N] [DecidableEq M]
    (B : N → Finset (Finset M)) (Γ : Finset (N → Finset M))
    (x : N → Finset M → ℝ) (δ : (N → Finset M) → ℝ) :
    ((wd2Matrix B Γ)ᵀ *ᵥ wd2PackPrimal B Γ x δ) (.inr (.inr ())) = ∑ S_vec ∈ Γ, δ S_vec := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma]
  have hleft : (∑ j' : N, ∑ S' : {S' // S' ∈ B j'},
      (wd2Matrix B Γ)ᵀ (.inr (.inr ())) (.inl ⟨j', S'⟩) *
        wd2PackPrimal B Γ x δ (.inl ⟨j', S'⟩)) = 0 :=
    Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun S' _ ↦ by
      simp only [Matrix.transpose_apply, wd2Matrix_def, Matrix.of_apply, zero_mul]
  have hright : (∑ S_vec : {S_vec // S_vec ∈ Γ},
      (wd2Matrix B Γ)ᵀ (.inr (.inr ())) (.inr S_vec) *
        wd2PackPrimal B Γ x δ (.inr S_vec)) = ∑ S_vec ∈ Γ, δ S_vec := by
    have hcoe : (∑ S_vec : {S_vec // S_vec ∈ Γ}, δ S_vec.1) = ∑ S_vec ∈ Γ, δ S_vec :=
      Finset.sum_coe_sort Γ δ
    simpa only [Matrix.transpose_apply, wd2Matrix_def, Matrix.of_apply, wd2PackPrimal, one_mul]
      using hcoe
  rw [hleft, hright, zero_add]

/-- Exact equivalence between inequality-form dual LP feasibility of `wd2PackPrimal B Γ x δ`
for `(wd2Matrix B Γ, wd2DualCost B)` and `(WD-2)` primal feasibility `IsWD2PrimalFeasible`. -/
theorem wd2PackPrimal_isIneqDualFeasible_iff [Fintype N] [DecidableEq N] [DecidableEq M]
    (B : N → Finset (Finset M)) (Γ : Finset (N → Finset M))
    (x : N → Finset M → ℝ) (δ : (N → Finset M) → ℝ) :
    LinearProgramming.IsIneqDualFeasible (wd2Matrix B Γ) (wd2DualCost B)
        (wd2PackPrimal B Γ x δ) ↔
      IsWD2PrimalFeasible B Γ x δ := by
  rw [LinearProgramming.isIneqDualFeasible_iff, isWD2PrimalFeasible_def]
  constructor
  · rintro ⟨hle, hnn⟩
    refine ⟨fun j S hS ↦ ?_, fun j ↦ ?_, ?_, fun j S hS ↦ ?_, fun S_vec hS_vec ↦ ?_⟩
    · have h1 := hle (.inl ⟨j, ⟨S, hS⟩⟩)
      rw [wd2Matrix_transpose_mulVec_inl] at h1
      simp only [wd2DualCost] at h1
      linarith
    · have h1 := hle (.inr (.inl j))
      rwa [wd2Matrix_transpose_mulVec_inr_inl] at h1
    · have h1 := hle (.inr (.inr ()))
      rwa [wd2Matrix_transpose_mulVec_inr_inr] at h1
    · exact hnn (.inl ⟨j, ⟨S, hS⟩⟩)
    · exact hnn (.inr ⟨S_vec, hS_vec⟩)
  · rintro ⟨hmatch, hxor, htot, hxnn, hδnn⟩
    refine ⟨fun c ↦ ?_, fun r ↦ ?_⟩
    · rcases c with ⟨j, ⟨S, hS⟩⟩ | j | u
      · rw [wd2Matrix_transpose_mulVec_inl]
        simp only [wd2DualCost]
        exact sub_nonpos.mpr (hmatch j S hS)
      · rw [wd2Matrix_transpose_mulVec_inr_inl]
        exact hxor j
      · cases u
        rw [wd2Matrix_transpose_mulVec_inr_inr]
        exact htot
    · rcases r with ⟨j, ⟨S, hS⟩⟩ | ⟨S_vec, hS_vec⟩
      · exact hxnn j S hS
      · exact hδnn S_vec hS_vec

/-- Exact equivalence between inequality-form primal LP feasibility of `wd2PackDual B p π_b π_s`
for `(wd2Matrix B Γ, wd2PrimalCost B Γ v)` and non-negative `(WD-2-D)` feasibility
`IsWD2DualFeasibleOn`. -/
theorem wd2PackDual_isIneqPrimalFeasible_iff [Fintype N] [DecidableEq N] [DecidableEq M]
    {B : N → Finset (Finset M)} {Γ : Finset (N → Finset M)}
    (hΓ : ∀ S_vec ∈ Γ, ∀ j : N, S_vec j ∈ B j)
    (v p : N → Finset M → ℝ) (π_b : N → ℝ) (π_s : ℝ) :
    LinearProgramming.IsIneqPrimalFeasible (wd2Matrix B Γ) (wd2PrimalCost B Γ v)
        (wd2PackDual B p π_b π_s) ↔
      IsWD2DualFeasibleOn B Γ v p π_b π_s ∧
      (∀ j : N, ∀ S ∈ B j, 0 ≤ p j S) ∧ (∀ j : N, 0 ≤ π_b j) ∧ 0 ≤ π_s := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, isWD2DualFeasibleOn_def]
  constructor
  · rintro ⟨hle, hnn⟩
    refine ⟨⟨fun j S hS ↦ ?_, fun S_vec hS_vec ↦ ?_⟩, fun j S hS ↦ ?_, fun j ↦ ?_, ?_⟩
    · have h1 := hle (.inl ⟨j, ⟨S, hS⟩⟩)
      rw [wd2Matrix_mulVec_inl] at h1
      simp only [wd2PrimalCost] at h1
      linarith
    · have h1 := hle (.inr ⟨S_vec, hS_vec⟩)
      rw [wd2Matrix_mulVec_inr hΓ] at h1
      simp only [wd2PrimalCost] at h1
      linarith
    · exact hnn (.inl ⟨j, ⟨S, hS⟩⟩)
    · exact hnn (.inr (.inl j))
    · exact hnn (.inr (.inr ()))
  · rintro ⟨⟨hb, hs⟩, hpnn, hπbnn, hπsnn⟩
    refine ⟨fun r ↦ ?_, fun c ↦ ?_⟩
    · rcases r with ⟨j, ⟨S, hS⟩⟩ | ⟨S_vec, hS_vec⟩
      · rw [wd2Matrix_mulVec_inl]
        simp only [wd2PrimalCost]
        linarith [hb j S hS]
      · rw [wd2Matrix_mulVec_inr hΓ]
        simp only [wd2PrimalCost]
        linarith [hs S_vec hS_vec]
    · rcases c with ⟨j, ⟨S, hS⟩⟩ | j | u
      · exact hpnn j S hS
      · exact hπbnn j
      · cases u; exact hπsnn

/-- Strong LP duality for the restricted `(WD-2)` / `(WD-2-D)` linear program over any
`Γ ⊆ feasibleAllocations B`, derived directly from
`LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible` and
`LinearProgramming.sInf_ineqPrimalObj_eq_sSup_ineqDualObj_of_feasible`. -/
theorem wd2_lp_strong_duality_via_linearProgramming [Fintype N] [DecidableEq M]
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Γ : Finset (N → Finset M)} (hΓ : ∀ S_vec ∈ Γ, S_vec ∈ feasibleAllocations B)
    {v : N → Finset M → ℝ} (hv_nonneg : ∀ j : N, ∀ S ∈ B j, 0 ≤ v j S) :
    (∃ (x : N → Finset M → ℝ) (δ : (N → Finset M) → ℝ)
       (p : N → Finset M → ℝ) (π_b : N → ℝ) (π_s : ℝ),
       IsWD2PrimalFeasible B Γ x δ ∧
       IsWD2DualFeasibleOn B Γ v p π_b π_s ∧
       (∀ j : N, ∀ S ∈ B j, 0 ≤ p j S) ∧
       (∀ j : N, 0 ≤ π_b j) ∧
       0 ≤ π_s ∧
       wd2PrimalObj B v x = wd2DualObj π_b π_s ∧
       (∀ x' δ', IsWD2PrimalFeasible B Γ x' δ' → wd2PrimalObj B v x' ≤ wd2PrimalObj B v x) ∧
       (∀ p' π_b' π_s', IsWD2DualFeasibleOn B Γ v p' π_b' π_s' →
         (∀ j : N, ∀ S ∈ B j, 0 ≤ p' j S) → (∀ j : N, 0 ≤ π_b' j) → 0 ≤ π_s' →
         wd2DualObj π_b π_s ≤ wd2DualObj π_b' π_s')) ∧
    sSup {obj : ℝ | ∃ x δ, IsWD2PrimalFeasible B Γ x δ ∧ obj = wd2PrimalObj B v x} =
      sInf {obj : ℝ | ∃ p π_b π_s,
        IsWD2DualFeasibleOn B Γ v p π_b π_s ∧
        (∀ j : N, ∀ S ∈ B j, 0 ≤ p j S) ∧ (∀ j : N, 0 ≤ π_b j) ∧ 0 ≤ π_s ∧
        obj = wd2DualObj π_b π_s} := by
  classical
  have hΓ_mem : ∀ S_vec ∈ Γ, ∀ j : N, S_vec j ∈ B j := fun S_vec hS_vec j ↦
    (mem_feasibleAllocations_iff.mp (hΓ S_vec hS_vec)).mem_bids j
  have hP0 : IsWD2PrimalFeasible B Γ 0 0 :=
    ⟨fun j S _ ↦ by simp, fun j ↦ by simp, by simp, fun j S _ ↦ le_rfl, fun S_vec _ ↦ le_rfl⟩
  have hD_ex : ∃ z : WD2DualIdx B → ℝ,
      LinearProgramming.IsIneqPrimalFeasible (wd2Matrix B Γ) (wd2PrimalCost B Γ v) z := by
    refine ⟨wd2PackDual B v (fun _ ↦ 0) (efficientWelfare B v), ?_⟩
    rw [wd2PackDual_isIneqPrimalFeasible_iff hΓ_mem v]
    have hπs_nn : 0 ≤ efficientWelfare B v := by
      have hS0 : (fun _ : N ↦ (∅ : Finset M)) ∈ feasibleAllocations B :=
        mem_feasibleAllocations_iff.mpr (isFeasibleAllocation_empty h0)
      have h0' : 0 ≤ allocationWelfare v (fun _ : N ↦ (∅ : Finset M)) := by
        rw [allocationWelfare_def]
        exact Finset.sum_nonneg fun j _ ↦ hv_nonneg j ∅ (h0 j)
      exact h0'.trans (allocationWelfare_le_efficientWelfare v hS0)
    refine ⟨⟨fun j S _ ↦ by simp, fun S_vec hS_vec ↦ ?_⟩, hv_nonneg, fun _ ↦ le_rfl, hπs_nn⟩
    rw [← allocationWelfare_def]
    exact allocationWelfare_le_efficientWelfare v (hΓ S_vec hS_vec)
  have hP_ex : ∃ y : WD2PrimalIdx B Γ → ℝ,
      LinearProgramming.IsIneqDualFeasible (wd2Matrix B Γ) (wd2DualCost B) y :=
    ⟨wd2PackPrimal B Γ 0 0, (wd2PackPrimal_isIneqDualFeasible_iff B Γ 0 0).mpr hP0⟩
  obtain ⟨z_opt, y_opt, hz_opt, hy_opt, hEq_dot⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hD_ex hP_ex
  let x := wd2UnpackX B Γ y_opt
  let δ := wd2UnpackDelta B Γ y_opt
  let p := wd2UnpackPrice B z_opt
  let π_b : N → ℝ := fun j ↦ z_opt (.inr (.inl j))
  let π_s : ℝ := z_opt (.inr (.inr ()))
  have hy_eq : wd2PackPrimal B Γ x δ = y_opt := wd2PackPrimal_unpack B Γ y_opt
  have hz_eq : wd2PackDual B p π_b π_s = z_opt := wd2PackDual_unpack B z_opt
  have hy_feas : IsWD2PrimalFeasible B Γ x δ :=
    (wd2PackPrimal_isIneqDualFeasible_iff B Γ x δ).mp (hy_eq ▸ hy_opt.isIneqDualFeasible)
  have hz_feas : IsWD2DualFeasibleOn B Γ v p π_b π_s ∧
      (∀ j : N, ∀ S ∈ B j, 0 ≤ p j S) ∧ (∀ j : N, 0 ≤ π_b j) ∧ 0 ≤ π_s :=
    (wd2PackDual_isIneqPrimalFeasible_iff hΓ_mem v p π_b π_s).mp
      (hz_eq ▸ hz_opt.isIneqPrimalFeasible)
  have hobj_eq : wd2PrimalObj B v x = wd2DualObj π_b π_s := by
    rw [← wd2PrimalCost_dotProduct_wd2PackPrimal B Γ v x δ, hy_eq,
      ← wd2DualCost_dotProduct_wd2PackDual B p π_b π_s, hz_eq, hEq_dot]
  have hsSup_eq : sInf ((wd2DualCost B ⬝ᵥ ·) ''
        {z : WD2DualIdx B → ℝ |
          LinearProgramming.IsIneqPrimalFeasible (wd2Matrix B Γ) (wd2PrimalCost B Γ v) z}) =
      sSup ((wd2PrimalCost B Γ v ⬝ᵥ ·) ''
        {y : WD2PrimalIdx B Γ → ℝ |
          LinearProgramming.IsIneqDualFeasible (wd2Matrix B Γ) (wd2DualCost B) y}) :=
    LinearProgramming.sInf_ineqPrimalObj_eq_sSup_ineqDualObj_of_feasible hD_ex hP_ex
  have hP_img : (wd2PrimalCost B Γ v ⬝ᵥ ·) ''
        {y : WD2PrimalIdx B Γ → ℝ |
          LinearProgramming.IsIneqDualFeasible (wd2Matrix B Γ) (wd2DualCost B) y} =
      {obj : ℝ | ∃ x' δ', IsWD2PrimalFeasible B Γ x' δ' ∧ obj = wd2PrimalObj B v x'} := by
    ext obj
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨wd2UnpackX B Γ y, wd2UnpackDelta B Γ y, ?_, ?_⟩
      · exact (wd2PackPrimal_isIneqDualFeasible_iff B Γ _ _).mp
          ((wd2PackPrimal_unpack B Γ y).symm ▸ hy)
      · rw [← wd2PrimalCost_dotProduct_wd2PackPrimal B Γ v (wd2UnpackX B Γ y)
          (wd2UnpackDelta B Γ y), wd2PackPrimal_unpack B Γ y]
    · rintro ⟨x', δ', hx', rfl⟩
      exact ⟨wd2PackPrimal B Γ x' δ', (wd2PackPrimal_isIneqDualFeasible_iff B Γ x' δ').mpr hx',
        wd2PrimalCost_dotProduct_wd2PackPrimal B Γ v x' δ'⟩
  have hD_img : (wd2DualCost B ⬝ᵥ ·) ''
        {z : WD2DualIdx B → ℝ |
          LinearProgramming.IsIneqPrimalFeasible (wd2Matrix B Γ) (wd2PrimalCost B Γ v) z} =
      {obj : ℝ | ∃ p' π_b' π_s', IsWD2DualFeasibleOn B Γ v p' π_b' π_s' ∧
        (∀ j : N, ∀ S ∈ B j, 0 ≤ p' j S) ∧ (∀ j : N, 0 ≤ π_b' j) ∧ 0 ≤ π_s' ∧
        obj = wd2DualObj π_b' π_s'} := by
    ext obj
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hfeas := (wd2PackDual_isIneqPrimalFeasible_iff hΓ_mem v (wd2UnpackPrice B z)
        (fun j ↦ z (.inr (.inl j))) (z (.inr (.inr ())))).mp
        ((wd2PackDual_unpack B z).symm ▸ hz)
      refine ⟨wd2UnpackPrice B z, (fun j ↦ z (.inr (.inl j))), z (.inr (.inr ())),
        hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2, ?_⟩
      rw [← wd2DualCost_dotProduct_wd2PackDual B (wd2UnpackPrice B z)
        (fun j ↦ z (.inr (.inl j))) (z (.inr (.inr ()))), wd2PackDual_unpack B z]
    · rintro ⟨p', π_b', π_s', hD', hp', hπb', hπs', rfl⟩
      exact ⟨wd2PackDual B p' π_b' π_s',
        (wd2PackDual_isIneqPrimalFeasible_iff hΓ_mem v p' π_b' π_s').mpr
          ⟨hD', hp', hπb', hπs'⟩,
        wd2DualCost_dotProduct_wd2PackDual B p' π_b' π_s'⟩
  refine ⟨⟨x, δ, p, π_b, π_s, hy_feas, hz_feas.1, hz_feas.2.1, hz_feas.2.2.1, hz_feas.2.2.2,
      hobj_eq, fun x' δ' hx' ↦ ?_, fun p' π_b' π_s' hD' hp' hπb' hπs' ↦ ?_⟩, ?_⟩
  · have hle := hy_opt.dotProduct_le ((wd2PackPrimal_isIneqDualFeasible_iff B Γ x' δ').mpr hx')
    rwa [wd2PrimalCost_dotProduct_wd2PackPrimal, ← hy_eq,
      wd2PrimalCost_dotProduct_wd2PackPrimal] at hle
  · have hle := hz_opt.le_dotProduct
      ((wd2PackDual_isIneqPrimalFeasible_iff hΓ_mem v p' π_b' π_s').mpr ⟨hD', hp', hπb', hπs'⟩)
    rwa [wd2DualCost_dotProduct_wd2PackDual, ← hz_eq,
      wd2DualCost_dotProduct_wd2PackDual] at hle
  · rw [← hP_img, ← hD_img, hsSup_eq]

end WD2LinearProgrammingDualityBridge

end Papers.arxiv_2505_13680
