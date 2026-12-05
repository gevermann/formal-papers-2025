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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Auction Valuations, XOR Bid Domains, and Social Welfare

This module formalizes the combinatorial auction model and efficient social welfare from
Section 2 ("Problem Formulation and Background on Core-Selecting CAs", lines 92–100) of
Siddharth Prasad, Maria-Florina Balcan, and Tuomas Sandholm, *"Weakest Bidder Types and New
Core-Selecting Combinatorial Auctions"* (`arXiv:2505.13680v1`):

1. **Valuations and profile restrictions**: normalized non-negative valuations
   `IsNonnegValuation` ($v_i(\emptyset) = 0$ and $v_i(S) \ge 0$), valuation profiles
   `IsNonnegValuationMap`, bidder removal profiles `zeroBidderValuations` ($(0, \vec{v}_{-i})$),
   and coalition-restricted profiles `restrictValuations` ($(\vec{0}, \vec{v}_C)$).
2. **XOR bid domains and feasible allocations**: pairwise-disjoint XOR feasible allocations
   `IsFeasibleAllocation` and `feasibleAllocations` ($\Gamma(B_1, \ldots, B_n)$), together with
   nonemptiness when $\emptyset \in B_i$ and finiteness over finite bidder sets.
3. **Allocation welfare and efficient allocations**: coalition welfare `coalitionWelfare`
   ($\sum_{j \in C} v_j(S_j)$), total allocation welfare `allocationWelfare`
   ($\sum_{j \in N} v_j(S_j)$), welfare excluding a bidder `allocationWelfareWithout`
   ($\sum_{j \neq i} v_j(S_j)$), efficient allocations `IsEfficientAllocation`, and the efficient
   social welfare $w(\vec{v}) = \max_{\vec{S} \in \Gamma(B)} \sum_{j \in N} v_j(S_j)$
   (`efficientWelfare`), including finite attainment and monotonicity.

## Main declarations

- `Papers.arxiv_2505_13680.IsNonnegValuation`,
  `Papers.arxiv_2505_13680.IsNonnegValuationMap`,
  `Papers.arxiv_2505_13680.zeroBidderValuations`,
  `Papers.arxiv_2505_13680.restrictValuations`.
- `Papers.arxiv_2505_13680.IsFeasibleAllocation`,
  `Papers.arxiv_2505_13680.feasibleAllocations`,
  `Papers.arxiv_2505_13680.nonempty_feasibleAllocations`,
  `Papers.arxiv_2505_13680.finite_feasibleAllocations`.
- `Papers.arxiv_2505_13680.coalitionWelfare`,
  `Papers.arxiv_2505_13680.allocationWelfare`,
  `Papers.arxiv_2505_13680.allocationWelfareWithout`,
  `Papers.arxiv_2505_13680.IsEfficientAllocation`,
  `Papers.arxiv_2505_13680.efficientWelfare`,
  `Papers.arxiv_2505_13680.exists_isEfficientAllocation`,
  `Papers.arxiv_2505_13680.IsEfficientAllocation.allocationWelfare_eq`,
  `Papers.arxiv_2505_13680.efficientWelfare_mono`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2505.13680v1`, Section 2,
lines 92–100):
- Valuations, XOR bid domains, and $\Gamma(B_1, \ldots, B_n)$ (line 94): `IsNonnegValuation`,
  `IsNonnegValuationMap`, `zeroBidderValuations`, `restrictValuations`, `IsFeasibleAllocation`,
  `feasibleAllocations`, `nonempty_feasibleAllocations`, `finite_feasibleAllocations`.
- Efficient allocations $\vec{S}^*$ and efficient social welfare $w(\vec{v})$ (line 100):
  `coalitionWelfare`, `allocationWelfare`, `allocationWelfareWithout`, `IsEfficientAllocation`,
  `efficientWelfare`, `exists_isEfficientAllocation`,
  `IsEfficientAllocation.allocationWelfare_eq`, `efficientWelfare_mono`.

## Formalization Notes

None in Section 2 (lines 92–100).
-/

public section

namespace Papers.arxiv_2505_13680

open Function

/-! ### 1. Combinatorial auction valuations, profile restrictions, and feasible allocations -/

section ValuationsAndAllocations

variable {N M : Type*}

/-- A bidder valuation $v_i : 2^M \to \mathbb{R}$ is non-negative and normalized if
$v_i(\emptyset) = 0$ and $0 \le v_i(S)$ for every bundle $S \subseteq M$. -/
def IsNonnegValuation (v_i : Finset M → ℝ) : Prop :=
  v_i ∅ = 0 ∧ ∀ S : Finset M, 0 ≤ v_i S

/-- Definitional equality for `IsNonnegValuation`. -/
theorem isNonnegValuation_def (v_i : Finset M → ℝ) :
    IsNonnegValuation v_i = (v_i ∅ = 0 ∧ ∀ S : Finset M, 0 ≤ v_i S) := by rfl

/-- Logical characterization of `IsNonnegValuation`. -/
@[simp, grind =]
theorem isNonnegValuation_iff {v_i : Finset M → ℝ} :
    IsNonnegValuation v_i ↔ v_i ∅ = 0 ∧ ∀ S : Finset M, 0 ≤ v_i S := Iff.rfl

/-- A normalized non-negative valuation assigns zero to the empty bundle $\emptyset$. -/
theorem IsNonnegValuation.empty {v_i : Finset M → ℝ} (h : IsNonnegValuation v_i) :
    v_i ∅ = 0 := h.1

/-- A normalized non-negative valuation is non-negative on every bundle $S$. -/
theorem IsNonnegValuation.nonneg {v_i : Finset M → ℝ} (h : IsNonnegValuation v_i) (S : Finset M) :
    0 ≤ v_i S := h.2 S

/-- The zero valuation $0 : 2^M \to \mathbb{R}$ satisfies `IsNonnegValuation`. -/
theorem isNonnegValuation_zero : IsNonnegValuation (0 : Finset M → ℝ) :=
  ⟨rfl, fun _ ↦ le_rfl⟩

/-- A valuation profile $\vec{v} = (v_1, \ldots, v_n)$ satisfies `IsNonnegValuationMap` if each
bidder $i \in N$ submits a normalized non-negative valuation $v_i$. -/
def IsNonnegValuationMap (v : N → Finset M → ℝ) : Prop :=
  ∀ i : N, IsNonnegValuation (v i)

/-- Definitional equality for `IsNonnegValuationMap`. -/
theorem isNonnegValuationMap_def (v : N → Finset M → ℝ) :
    IsNonnegValuationMap v = ∀ i : N, IsNonnegValuation (v i) := by rfl

/-- Logical characterization of `IsNonnegValuationMap`. -/
@[simp, grind =]
theorem isNonnegValuationMap_iff {v : N → Finset M → ℝ} :
    IsNonnegValuationMap v ↔ ∀ i : N, IsNonnegValuation (v i) := Iff.rfl

/-- The valuation profile $(0, \vec{v}_{-i})$ obtained by replacing bidder $i$'s valuation with the
zero valuation while keeping all other bidders' valuations fixed. -/
def zeroBidderValuations [DecidableEq N] (i : N) (v : N → Finset M → ℝ) : N → Finset M → ℝ :=
  Function.update v i 0

/-- Definitional equality for `zeroBidderValuations`. -/
theorem zeroBidderValuations_def [DecidableEq N] (i : N) (v : N → Finset M → ℝ) :
    zeroBidderValuations i v = Function.update v i 0 := by rfl

/-- Evaluation of `zeroBidderValuations` at bidder $i$. -/
@[simp]
theorem zeroBidderValuations_self [DecidableEq N] (i : N) (v : N → Finset M → ℝ) :
    zeroBidderValuations i v i = 0 := by
  simp only [zeroBidderValuations_def, update_self]

/-- Evaluation of `zeroBidderValuations` at any bidder $j \neq i$. -/
theorem zeroBidderValuations_of_ne [DecidableEq N] {i j : N} (hij : j ≠ i)
    (v : N → Finset M → ℝ) :
    zeroBidderValuations i v j = v j := by
  simp only [zeroBidderValuations_def, update_of_ne hij]

/-- Replacing bidder $i$'s report before applying `zeroBidderValuations i` leaves
$(0, \vec{v}_{-i})$ unchanged. -/
@[simp]
theorem zeroBidderValuations_update_self [DecidableEq N] (i : N) (v : N → Finset M → ℝ)
    (v_i : Finset M → ℝ) :
    zeroBidderValuations i (Function.update v i v_i) = zeroBidderValuations i v := by
  simp only [zeroBidderValuations_def, update_idem]

/-- `IsNonnegValuationMap` is preserved by `zeroBidderValuations`. -/
theorem IsNonnegValuationMap.zeroBidderValuations [DecidableEq N] {v : N → Finset M → ℝ}
    (hv : IsNonnegValuationMap v) (i : N) :
    IsNonnegValuationMap (zeroBidderValuations i v) := by
  intro j
  by_cases hji : j = i
  · subst hji; simp only [zeroBidderValuations_self, isNonnegValuation_zero]
  · rw [zeroBidderValuations_of_ne hji]; exact hv j

/-- The coalition-restricted valuation profile $(\vec{0}, \vec{v}_C)$ in which bidders $j \in C$
retain their valuations $v_j$ and bidders $j \notin C$ have valuation $0$. -/
def restrictValuations [DecidableEq N] (C : Finset N) (v : N → Finset M → ℝ) :
    N → Finset M → ℝ :=
  fun j S ↦ if j ∈ C then v j S else 0

/-- Definitional equality for `restrictValuations`. -/
theorem restrictValuations_def [DecidableEq N] (C : Finset N) (v : N → Finset M → ℝ) :
    restrictValuations C v = fun j S ↦ if j ∈ C then v j S else 0 := by rfl

/-- Pointwise evaluation of `restrictValuations`. -/
@[grind =]
theorem restrictValuations_apply [DecidableEq N] (C : Finset N) (v : N → Finset M → ℝ)
    (j : N) (S : Finset M) :
    restrictValuations C v j S = if j ∈ C then v j S else 0 := by rfl

/-- Evaluation of `restrictValuations` for a member $j \in C$. -/
@[simp]
theorem restrictValuations_of_mem [DecidableEq N] {C : Finset N} {j : N} (hj : j ∈ C)
    (v : N → Finset M → ℝ) (S : Finset M) :
    restrictValuations C v j S = v j S := by
  simp only [restrictValuations_apply, hj, ↓reduceIte]

/-- Evaluation of `restrictValuations` for a non-member $j \notin C$. -/
@[simp]
theorem restrictValuations_of_notMem [DecidableEq N] {C : Finset N} {j : N} (hj : j ∉ C)
    (v : N → Finset M → ℝ) (S : Finset M) :
    restrictValuations C v j S = 0 := by
  simp only [restrictValuations_apply, hj, ↓reduceIte]

/-- Restricting to the grand coalition `Finset.univ` recovers the full valuation profile
$\vec{v}$. -/
@[simp]
theorem restrictValuations_univ [Fintype N] [DecidableEq N] (v : N → Finset M → ℝ) :
    restrictValuations Finset.univ v = v := by
  ext j S
  simp only [restrictValuations_apply, Finset.mem_univ, ↓reduceIte]

/-- Restricting to the singleton-complement coalition $N \setminus \{i\}$ recovers
`zeroBidderValuations i v` ($(0, \vec{v}_{-i})$). -/
theorem restrictValuations_erase_univ [Fintype N] [DecidableEq N] (i : N)
    (v : N → Finset M → ℝ) :
    restrictValuations (Finset.univ.erase i) v = zeroBidderValuations i v := by
  ext j S
  by_cases hji : j = i
  · subst hji
    simp only [restrictValuations_apply, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
      ↓reduceIte, zeroBidderValuations_self, Pi.zero_apply]
  · simp only [restrictValuations_apply, Finset.mem_erase, ne_eq, hji, not_false_eq_true,
      Finset.mem_univ, and_self, ↓reduceIte, zeroBidderValuations_of_ne hji]

/-- `IsNonnegValuationMap` is preserved by `restrictValuations`. -/
theorem IsNonnegValuationMap.restrictValuations [DecidableEq N] {v : N → Finset M → ℝ}
    (hv : IsNonnegValuationMap v) (C : Finset N) :
    IsNonnegValuationMap (restrictValuations C v) := by
  intro j
  by_cases hj : j ∈ C
  · refine ⟨?_, fun S ↦ ?_⟩
    · rw [restrictValuations_of_mem hj, (hv j).empty]
    · rw [restrictValuations_of_mem hj]; exact (hv j).nonneg S
  · refine ⟨?_, fun S ↦ ?_⟩
    · rw [restrictValuations_of_notMem hj]
    · rw [restrictValuations_of_notMem hj]

/-- An allocation $\vec{S} = (S_1, \ldots, S_n)$ is feasible for XOR bid domains
$B = (B_1, \ldots, B_n)$ if $S_i \in B_i$ for every bidder $i \in N$ and $S_i \cap S_j = \emptyset$
for all distinct bidders $i \neq j$. -/
def IsFeasibleAllocation (B : N → Finset (Finset M))
    (S : N → Finset M) : Prop :=
  (∀ i : N, S i ∈ B i) ∧ Pairwise (Disjoint on S)

/-- Definitional equality for `IsFeasibleAllocation`. -/
theorem isFeasibleAllocation_def (B : N → Finset (Finset M))
    (S : N → Finset M) :
    IsFeasibleAllocation B S = ((∀ i : N, S i ∈ B i) ∧ Pairwise (Disjoint on S)) := by rfl

/-- Logical characterization of `IsFeasibleAllocation`. -/
@[simp, grind =]
theorem isFeasibleAllocation_iff {B : N → Finset (Finset M)}
    {S : N → Finset M} :
    IsFeasibleAllocation B S ↔ (∀ i : N, S i ∈ B i) ∧ Pairwise (Disjoint on S) := Iff.rfl

/-- Every coordinate $S_i$ of a feasible allocation belongs to bidder $i$'s bid domain $B_i$. -/
theorem IsFeasibleAllocation.mem_bids {B : N → Finset (Finset M)}
    {S : N → Finset M} (hS : IsFeasibleAllocation B S) (i : N) :
    S i ∈ B i := hS.1 i

/-- Bundles assigned to distinct bidders $i \neq j$ in a feasible allocation are disjoint. -/
theorem IsFeasibleAllocation.disjoint {B : N → Finset (Finset M)}
    {S : N → Finset M} (hS : IsFeasibleAllocation B S) {i j : N} (hij : i ≠ j) :
    Disjoint (S i) (S j) := hS.2 hij

/-- Whenever every bidder implicitly includes $\emptyset \in B_i$, the all-empty allocation
$(\emptyset, \ldots, \emptyset)$ is feasible. -/
theorem isFeasibleAllocation_empty {B : N → Finset (Finset M)}
    (h0 : ∀ i : N, ∅ ∈ B i) :
    IsFeasibleAllocation B (fun _ ↦ ∅) :=
  ⟨h0, fun _ _ _ ↦ Finset.disjoint_empty_left ∅⟩

/-- The set $\Gamma(B_1, \ldots, B_n)$ of all feasible allocations for XOR bid domains $B$. -/
def feasibleAllocations (B : N → Finset (Finset M)) : Set (N → Finset M) :=
  {S | IsFeasibleAllocation B S}

/-- Definitional equality for `feasibleAllocations`. -/
theorem feasibleAllocations_def (B : N → Finset (Finset M)) :
    feasibleAllocations B = {S | IsFeasibleAllocation B S} := by rfl

/-- Membership characterization for `feasibleAllocations`. -/
@[simp, grind =]
theorem mem_feasibleAllocations_iff {B : N → Finset (Finset M)}
    {S : N → Finset M} :
    S ∈ feasibleAllocations B ↔ IsFeasibleAllocation B S := Iff.rfl

/-- When $\emptyset \in B_i$ for every bidder $i$, $\Gamma(B)$ is nonempty. -/
theorem nonempty_feasibleAllocations {B : N → Finset (Finset M)}
    (h0 : ∀ i : N, ∅ ∈ B i) :
    (feasibleAllocations B).Nonempty :=
  ⟨fun _ ↦ ∅, isFeasibleAllocation_empty h0⟩

/-- On a finite bidder set, the set $\Gamma(B)$ of feasible allocations is finite. -/
theorem finite_feasibleAllocations [Finite N]
    (B : N → Finset (Finset M)) :
    (feasibleAllocations B).Finite := by
  classical
  cases nonempty_fintype N
  exact (Fintype.piFinset B).finite_toSet.subset fun _ hS ↦ Fintype.mem_piFinset.mpr hS.1

/-- Welfare of an allocation $\vec{S}$ restricted to a coalition $C \subseteq N$:
$\sum_{j \in C} v_j(S_j)$. -/
def coalitionWelfare (C : Finset N) (v : N → Finset M → ℝ) (S : N → Finset M) : ℝ :=
  ∑ j ∈ C, v j (S j)

/-- Definitional equality for `coalitionWelfare`. -/
theorem coalitionWelfare_def (C : Finset N) (v : N → Finset M → ℝ) (S : N → Finset M) :
    coalitionWelfare C v S = ∑ j ∈ C, v j (S j) := by rfl

end ValuationsAndAllocations

/-! ### 2. Allocation welfare, efficient allocations, and efficient social welfare -/

section EfficientWelfare

variable {N M : Type*} [Fintype N]

/-- Total social welfare $\sum_{j \in N} v_j(S_j)$ of an allocation $\vec{S}$ under valuation
profile $\vec{v}$. -/
def allocationWelfare (v : N → Finset M → ℝ) (S : N → Finset M) : ℝ :=
  ∑ j : N, v j (S j)

/-- Definitional equality for `allocationWelfare`. -/
theorem allocationWelfare_def (v : N → Finset M → ℝ) (S : N → Finset M) :
    allocationWelfare v S = ∑ j : N, v j (S j) := by rfl

/-- Under normalized valuations ($v_j(\emptyset) = 0$), the all-empty allocation has zero
welfare. -/
theorem allocationWelfare_empty_of_isNonnegValuationMap {v : N → Finset M → ℝ}
    (hv : IsNonnegValuationMap v) :
    allocationWelfare v (fun _ ↦ ∅) = 0 := by
  simp only [allocationWelfare_def]
  exact Finset.sum_eq_zero fun j _ ↦ (hv j).empty

/-- Under non-negative valuations, every allocation has non-negative total welfare. -/
theorem allocationWelfare_nonneg_of_isNonnegValuationMap {v : N → Finset M → ℝ}
    (hv : IsNonnegValuationMap v) (S : N → Finset M) :
    0 ≤ allocationWelfare v S :=
  Finset.sum_nonneg fun j _ ↦ (hv j).nonneg (S j)

/-- Social welfare of an allocation $\vec{S}$ excluding bidder $i$:
$\sum_{j \neq i} v_j(S_j)$. -/
def allocationWelfareWithout [DecidableEq N] (i : N) (v : N → Finset M → ℝ)
    (S : N → Finset M) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, v j (S j)

/-- Definitional equality for `allocationWelfareWithout`. -/
theorem allocationWelfareWithout_def [DecidableEq N] (i : N) (v : N → Finset M → ℝ)
    (S : N → Finset M) :
    allocationWelfareWithout i v S = ∑ j ∈ Finset.univ.erase i, v j (S j) := by rfl

/-- Decomposition of total allocation welfare into bidder $i$'s value plus
`allocationWelfareWithout i`:
$\sum_{j \in N} v_j(S_j) = v_i(S_i) + \sum_{j \neq i} v_j(S_j)$. -/
theorem allocationWelfare_eq_add_allocationWelfareWithout [DecidableEq N] (i : N)
    (v : N → Finset M → ℝ) (S : N → Finset M) :
    allocationWelfare v S = v i (S i) + allocationWelfareWithout i v S := by
  simp only [allocationWelfare_def, allocationWelfareWithout_def,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ v j (S j)) (Finset.mem_univ i)]

/-- `allocationWelfareWithout i` is independent of bidder $i$'s reported valuation. -/
@[simp]
theorem allocationWelfareWithout_update_self [DecidableEq N] (i : N)
    (v : N → Finset M → ℝ) (v_i : Finset M → ℝ) (S : N → Finset M) :
    allocationWelfareWithout i (Function.update v i v_i) S =
      allocationWelfareWithout i v S := by
  simp only [allocationWelfareWithout_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Total welfare under $(0, \vec{v}_{-i})$ equals `allocationWelfareWithout i v S`. -/
@[simp]
theorem allocationWelfare_zeroBidderValuations [DecidableEq N] (i : N)
    (v : N → Finset M → ℝ) (S : N → Finset M) :
    allocationWelfare (zeroBidderValuations i v) S = allocationWelfareWithout i v S := by
  rw [allocationWelfare_eq_add_allocationWelfareWithout i, zeroBidderValuations_self,
    Pi.zero_apply, zero_add, zeroBidderValuations_def, allocationWelfareWithout_update_self]

/-- Total welfare under $(\vec{0}, \vec{v}_C)$ equals `coalitionWelfare C v S`. -/
@[simp]
theorem allocationWelfare_restrictValuations [DecidableEq N] (C : Finset N)
    (v : N → Finset M → ℝ) (S : N → Finset M) :
    allocationWelfare (restrictValuations C v) S = coalitionWelfare C v S := by
  simp only [allocationWelfare_def, restrictValuations_apply, coalitionWelfare_def,
    ← Finset.sum_filter, Finset.filter_univ_mem]

/-- Coalition welfare on $N \setminus \{i\}$ equals `allocationWelfareWithout i v S`. -/
@[simp]
theorem coalitionWelfare_erase_univ [DecidableEq N] (i : N) (v : N → Finset M → ℝ)
    (S : N → Finset M) :
    coalitionWelfare (Finset.univ.erase i) v S = allocationWelfareWithout i v S := by rfl

/-- An allocation $\vec{S}^*$ is efficient (welfare-maximizing) for valuation profile $\vec{v}$ and
XOR bid domains $B$ if $\vec{S}^* \in \Gamma(B)$ and $\sum_{j \in N} v_j(S_j) \le
\sum_{j \in N} v_j(S_j^*)$ for all $\vec{S} \in \Gamma(B)$. -/
def IsEfficientAllocation (B : N → Finset (Finset M))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) : Prop :=
  S_star ∈ feasibleAllocations B ∧
    ∀ S ∈ feasibleAllocations B, allocationWelfare v S ≤ allocationWelfare v S_star

/-- Definitional equality for `IsEfficientAllocation`. -/
theorem isEfficientAllocation_def (B : N → Finset (Finset M))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) :
    IsEfficientAllocation B v S_star =
      (S_star ∈ feasibleAllocations B ∧
        ∀ S ∈ feasibleAllocations B, allocationWelfare v S ≤ allocationWelfare v S_star) := by rfl

/-- Logical characterization of `IsEfficientAllocation`. -/
@[simp, grind =]
theorem isEfficientAllocation_iff {B : N → Finset (Finset M)}
    {v : N → Finset M → ℝ} {S_star : N → Finset M} :
    IsEfficientAllocation B v S_star ↔
      S_star ∈ feasibleAllocations B ∧
        ∀ S ∈ feasibleAllocations B, allocationWelfare v S ≤ allocationWelfare v S_star :=
  Iff.rfl

/-- An efficient allocation belongs to $\Gamma(B)$. -/
theorem IsEfficientAllocation.mem_feasibleAllocations
    {B : N → Finset (Finset M)} {v : N → Finset M → ℝ} {S_star : N → Finset M}
    (hS : IsEfficientAllocation B v S_star) :
    S_star ∈ feasibleAllocations B := hS.1

/-- An efficient allocation maximizes `allocationWelfare` over all feasible allocations. -/
theorem IsEfficientAllocation.allocationWelfare_le
    {B : N → Finset (Finset M)} {v : N → Finset M → ℝ} {S_star S : N → Finset M}
    (hS_star : IsEfficientAllocation B v S_star) (hS : S ∈ feasibleAllocations B) :
    allocationWelfare v S ≤ allocationWelfare v S_star := hS_star.2 S hS

/-- The efficient social welfare $w(\vec{v}) = \max_{\vec{S} \in \Gamma(B)} \sum_{j \in N}
v_j(S_j)$. -/
noncomputable def efficientWelfare (B : N → Finset (Finset M))
    (v : N → Finset M → ℝ) : ℝ :=
  sSup (allocationWelfare v '' feasibleAllocations B)

/-- Definitional equality for `efficientWelfare`. -/
theorem efficientWelfare_def (B : N → Finset (Finset M))
    (v : N → Finset M → ℝ) :
    efficientWelfare B v = sSup (allocationWelfare v '' feasibleAllocations B) := by rfl

/-- The set of feasible allocation welfares is finite and bounded above. -/
theorem bddAbove_allocationWelfare_image
    (B : N → Finset (Finset M)) (v : N → Finset M → ℝ) :
    BddAbove (allocationWelfare v '' feasibleAllocations B) :=
  ((finite_feasibleAllocations B).image (allocationWelfare v)).bddAbove

/-- Any feasible allocation $\vec{S} \in \Gamma(B)$ has welfare at most $w(\vec{v})$. -/
theorem allocationWelfare_le_efficientWelfare
    {B : N → Finset (Finset M)} (v : N → Finset M → ℝ) {S : N → Finset M}
    (hS : S ∈ feasibleAllocations B) :
    allocationWelfare v S ≤ efficientWelfare B v :=
  le_csSup (bddAbove_allocationWelfare_image B v) ⟨S, hS, rfl⟩

/-- When $\emptyset \in B_i$ for every bidder $i$, an efficient allocation $\vec{S}^* \in \Gamma(B)$
always exists. -/
theorem exists_isEfficientAllocation
    {B : N → Finset (Finset M)} (h0 : ∀ i : N, ∅ ∈ B i) (v : N → Finset M → ℝ) :
    ∃ S_star : N → Finset M, IsEfficientAllocation B v S_star := by
  have hne : (finite_feasibleAllocations B).toFinset.Nonempty :=
    (Set.Finite.toFinset_nonempty (finite_feasibleAllocations B)).mpr
      (nonempty_feasibleAllocations h0)
  obtain ⟨S_star, hmem, hmax⟩ :=
    (finite_feasibleAllocations B).toFinset.exists_max_image (allocationWelfare v) hne
  exact ⟨S_star, (Set.Finite.mem_toFinset _).mp hmem,
    fun S hS ↦ hmax S ((Set.Finite.mem_toFinset _).mpr hS)⟩

/-- Every efficient allocation $\vec{S}^*$ achieves the efficient welfare $w(\vec{v})$. -/
theorem IsEfficientAllocation.allocationWelfare_eq
    {B : N → Finset (Finset M)} {v : N → Finset M → ℝ} {S_star : N → Finset M}
    (hS : IsEfficientAllocation B v S_star) :
    allocationWelfare v S_star = efficientWelfare B v := by
  refine le_antisymm (allocationWelfare_le_efficientWelfare v hS.1) ?_
  refine csSup_le ⟨allocationWelfare v S_star, S_star, hS.1, rfl⟩ ?_
  rintro _ ⟨S, hSm, rfl⟩
  exact hS.2 S hSm

/-- Characterization of `IsEfficientAllocation` via feasibility and equality with
`efficientWelfare`. -/
theorem isEfficientAllocation_iff_allocationWelfare_eq
    {B : N → Finset (Finset M)} {v : N → Finset M → ℝ} {S_star : N → Finset M} :
    IsEfficientAllocation B v S_star ↔
      S_star ∈ feasibleAllocations B ∧ allocationWelfare v S_star = efficientWelfare B v := by
  refine ⟨fun h ↦ ⟨h.1, h.allocationWelfare_eq⟩, fun ⟨hfeas, heq⟩ ↦ ⟨hfeas, fun S hS ↦ ?_⟩⟩
  rw [heq]
  exact allocationWelfare_le_efficientWelfare v hS

/-- Monotonicity of `efficientWelfare` in the valuation profile on the bid domains $B_i$. -/
theorem efficientWelfare_mono
    {B : N → Finset (Finset M)} (h0 : ∀ i : N, ∅ ∈ B i) {v w : N → Finset M → ℝ}
    (hvw : ∀ i : N, ∀ S ∈ B i, v i S ≤ w i S) :
    efficientWelfare B v ≤ efficientWelfare B w := by
  obtain ⟨S_star, hS_star⟩ := exists_isEfficientAllocation h0 v
  rw [← hS_star.allocationWelfare_eq]
  refine le_trans ?_ (allocationWelfare_le_efficientWelfare w hS_star.1)
  exact Finset.sum_le_sum fun i _ ↦ hvw i (S_star i) (hS_star.1.1 i)

/-- Under normalized non-negative valuations and $\emptyset \in B_i$, $w(\vec{v}) \ge 0$. -/
theorem efficientWelfare_nonneg
    {B : N → Finset (Finset M)} (h0 : ∀ i : N, ∅ ∈ B i) {v : N → Finset M → ℝ}
    (hv : IsNonnegValuationMap v) :
    0 ≤ efficientWelfare B v := by
  rw [← allocationWelfare_empty_of_isNonnegValuationMap hv]
  exact allocationWelfare_le_efficientWelfare v (isFeasibleAllocation_empty h0)

/-- For any feasible allocation $\vec{S} \in \Gamma(B)$, the welfare excluding bidder $i$ is bounded
above by $w(0, \vec{v}_{-i})$. -/
theorem allocationWelfareWithout_le_efficientWelfare_zeroBidderValuations
    [DecidableEq N] {B : N → Finset (Finset M)}
    (v : N → Finset M → ℝ) (i : N) {S : N → Finset M} (hS : S ∈ feasibleAllocations B) :
    allocationWelfareWithout i v S ≤ efficientWelfare B (zeroBidderValuations i v) := by
  rw [← allocationWelfare_zeroBidderValuations]
  exact allocationWelfare_le_efficientWelfare (zeroBidderValuations i v) hS

/-- For any feasible allocation $\vec{S} \in \Gamma(B)$ and coalition $C \subseteq N$, the
coalition welfare $\sum_{j \in C} v_j(S_j)$ is bounded above by $w(\vec{0}, \vec{v}_C)$. -/
theorem coalitionWelfare_le_efficientWelfare_restrictValuations
    [DecidableEq N] {B : N → Finset (Finset M)}
    (v : N → Finset M → ℝ) (C : Finset N) {S : N → Finset M} (hS : S ∈ feasibleAllocations B) :
    coalitionWelfare C v S ≤ efficientWelfare B (restrictValuations C v) := by
  rw [← allocationWelfare_restrictValuations]
  exact allocationWelfare_le_efficientWelfare (restrictValuations C v) hS

end EfficientWelfare

end Papers.arxiv_2505_13680
