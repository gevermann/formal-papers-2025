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

public import Papers.arxiv_2505_13680.ConstraintGeneration
public import Papers.arxiv_2505_13680.CoreSelection

import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Day–Sandholm Core-Constraint Generation for Core-Selecting Auctions

This module formalizes the Day–Sandholm (2012) reduced-bid core-constraint generation oracle and
termination proof invoked in Section 6 (line 391) of Siddharth Prasad, Maria-Florina Balcan, and
Tuomas Sandholm, *"Weakest Bidder Types and New Core-Selecting Combinatorial Auctions"*
(`arXiv:2505.13680v1`):

1. **Opportunity-cost-reduced bids (`reducedBidValuations`)**: shifts every winner $i \in W$'s
   bundle bids downward by $v_i(S_i^*) - \widehat{p}_i$ clamped at $0$, preserving normalized
   non-negative valuations (`isNonnegValuationMap_reducedBidValuations`).
2. **Core separation oracle equivalence (`mem_corePolytope_iff_reducedBidValuations`,
   `core_separation_oracle_iff`)**: proves that under winner individual rationality
   $\widehat{p}_i \le v_i(S_i^*)$, $\widehat{\vec{p}} \in \mathsf{Core}(\vec{v})$ if and only if
   the auxiliary winner-determination welfare satisfies
   $w(\vec{v}^{\,\mathrm{red}}(\widehat{\vec{p}})) \le \sum_{i \in W} \widehat{p}_i$.
3. **Most-violated coalition extraction & multi-step `LP + QP(r)` termination**: extracts an
   auxiliary efficient allocation whose winning coalition $\widehat{C} \in 2^N \setminus C_0$
   strictly violates the core inequality when the oracle fails
   (`violated_coalition_of_lt_efficientWelfare_reducedBidValuations`,
   `exists_efficient_winningBidders_violated_coalition`), proves single-step termination soundness
   (`core_cg_sound_and_terminates`), and proves finite multi-step termination in at most
   $2^{|N|} - |C_0|$ iterations at a weighted nearest point on $\mathsf{MRC}(\vec{p}^{\mathrm{lb}})$
   (`exists_core_cg_termination`).

## Main declarations

- `Papers.arxiv_2505_13680.reducedBidValuations`,
  `Papers.arxiv_2505_13680.reducedBidValuations_def`,
  `Papers.arxiv_2505_13680.isNonnegValuationMap_reducedBidValuations`,
  `Papers.arxiv_2505_13680.allocationWelfare_reducedBidValuations_le`,
  `Papers.arxiv_2505_13680.mem_corePolytope_iff_reducedBidValuations`,
  `Papers.arxiv_2505_13680.core_separation_oracle_iff`,
  `Papers.arxiv_2505_13680.violated_coalition_of_lt_efficientWelfare_reducedBidValuations`,
  `Papers.arxiv_2505_13680.exists_efficient_winningBidders_violated_coalition`,
  `Papers.arxiv_2505_13680.core_cg_sound_and_terminates`,
  `Papers.arxiv_2505_13680.exists_core_cg_termination`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2505.13680v1`, Section 6,
line 391):
- Opportunity-cost-reduced bids and core separation oracle:
  `reducedBidValuations`, `mem_corePolytope_iff_reducedBidValuations`, `core_separation_oracle_iff`.
- Most-violated coalition extraction and `LP + QP(r)` constraint-generation loop termination:
  `violated_coalition_of_lt_efficientWelfare_reducedBidValuations`,
  `exists_efficient_winningBidders_violated_coalition`, `core_cg_sound_and_terminates`,
  `exists_core_cg_termination`.

## Formalization Notes

None in Section 6 (line 391).
-/

public section

namespace Papers.arxiv_2505_13680

open Function

section CoreConstraintGeneration

variable {N M : Type*} [Fintype N] [DecidableEq N] [DecidableEq M]

/-- Opportunity-cost-reduced bids (`arxiv.tex`, line 391): all bids of each winner $i \in W$ are
reduced by her opportunity cost $v_i(S_i^*) - \widehat{p}_i$ (and clamped at $0$, preserving
non-negative normalized valuations $v'_j(\emptyset) = 0$). -/
def reducedBidValuations (v : N → Finset M → ℝ) (S_star : N → Finset M) (p : N → ℝ) :
    N → Finset M → ℝ :=
  fun j S ↦
    max 0 (v j S - (if j ∈ winningBidders S_star then v j (S_star j) - p j else 0))

/-- Definitional equality for `reducedBidValuations`. -/
theorem reducedBidValuations_def (v : N → Finset M → ℝ) (S_star : N → Finset M)
    (p : N → ℝ) (j : N) (S : Finset M) :
    reducedBidValuations v S_star p j S =
      max 0 (v j S - (if j ∈ winningBidders S_star then v j (S_star j) - p j else 0)) := by rfl

/-- When $\vec{v}$ is a normalized non-negative valuation profile and $\widehat{p}_i \le v_i(S_i^*)$
for every winner $i \in W$, `reducedBidValuations v S_star p` is also a normalized non-negative
valuation profile. -/
theorem isNonnegValuationMap_reducedBidValuations {v : N → Finset M → ℝ}
    (hv : IsNonnegValuationMap v) {S_star : N → Finset M} {p : N → ℝ}
    (hir : ∀ i ∈ winningBidders S_star, p i ≤ v i (S_star i)) :
    IsNonnegValuationMap (reducedBidValuations v S_star p) := by
  rw [isNonnegValuationMap_iff]
  intro j
  rw [isNonnegValuation_iff]
  refine ⟨?_, fun S ↦ le_max_left 0 _⟩
  rw [reducedBidValuations_def, (isNonnegValuationMap_iff.mp hv j).empty]
  split_ifs with hj
  · exact max_eq_left (by linarith [hir j hj])
  · simp

private lemma coalitionWelfare_eq_winning_sum {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    (S_star : N → Finset M) (C : Finset N) :
    coalitionWelfare C v S_star = ∑ j ∈ winningBidders S_star ∩ C, v j (S_star j) := by
  rw [coalitionWelfare_def]
  refine (Finset.sum_subset Finset.inter_subset_right fun j hjC hjnot ↦ ?_).symm
  have hjW : j ∉ winningBidders S_star := fun hW ↦ hjnot (Finset.mem_inter.mpr ⟨hW, hjC⟩)
  rw [eq_empty_of_notMem_winningBidders hjW, (isNonnegValuationMap_iff.mp hv j).empty]

/-- Allocation welfare bound for `reducedBidValuations`: for any feasible allocation
$\vec{T} \in \Gamma(B)$ and $\vec{p} \in \mathsf{Core}(\vec{v})$ under individual rationality,
$\sum_{j \in N} \mathrm{reducedBidValuations}(j, T_j) \le \sum_{i \in W} p_i$. -/
theorem allocationWelfare_reducedBidValuations_le
    {B : N → Finset (Finset M)} {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    {S_star : N → Finset M} {p : N → ℝ}
    (hp : p ∈ corePolytope B v S_star) {T : N → Finset M} (hT : T ∈ feasibleAllocations B) :
    allocationWelfare (reducedBidValuations v S_star p) T ≤ winnerRevenue S_star p := by
  let C : Finset N := Finset.univ.filter fun j ↦ 0 < reducedBidValuations v S_star p j (T j)
  have hterm : ∀ j : N,
      reducedBidValuations v S_star p j (T j) =
        if j ∈ C then v j (T j) - (if j ∈ winningBidders S_star then v j (S_star j) - p j else 0)
        else 0 := by
    intro j
    by_cases hpos : 0 < reducedBidValuations v S_star p j (T j)
    · have hjC : j ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩
      simp only [hjC, ↓reduceIte]
      rw [reducedBidValuations_def] at hpos ⊢
      exact max_eq_right
        (lt_of_le_of_lt le_rfl ((lt_max_iff.mp hpos).resolve_left (lt_irrefl 0))).le
    · have h0' : reducedBidValuations v S_star p j (T j) = 0 :=
        le_antisymm (not_lt.mp hpos) (by rw [reducedBidValuations_def]; exact le_max_left 0 _)
      have hjC : j ∉ C := by simp [C, hpos]
      simp only [hjC, ↓reduceIte, h0']
  have hwel_eq : allocationWelfare (reducedBidValuations v S_star p) T =
      coalitionWelfare C v T - coalitionWelfare C v S_star +
        ∑ j ∈ winningBidders S_star ∩ C, p j := by
    rw [allocationWelfare_def]
    simp_rw [hterm, ← Finset.sum_filter, Finset.filter_univ_mem]
    have hsplit : ∑ j ∈ C,
          (v j (T j) - (if j ∈ winningBidders S_star then v j (S_star j) - p j else 0)) =
        (∑ j ∈ C, v j (T j)) -
          ∑ j ∈ C, (if j ∈ winningBidders S_star then v j (S_star j) - p j else 0) :=
      Finset.sum_sub_distrib _ _
    have hfilter_W : ∑ j ∈ C, (if j ∈ winningBidders S_star then v j (S_star j) - p j else 0) =
        ∑ j ∈ winningBidders S_star ∩ C, (v j (S_star j) - p j) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext j; simp [and_comm]) fun _ _ ↦ rfl
    rw [hsplit, hfilter_W, Finset.sum_sub_distrib, ← coalitionWelfare_def,
      ← coalitionWelfare_eq_winning_sum hv S_star C]
    ring
  have hC_core := (mem_corePolytope_iff.mp hp).1 C
  have hC_wel := coalitionWelfare_le_efficientWelfare_restrictValuations v C hT
  have hrev_split : (∑ i ∈ winningBidders S_star \ C, p i) +
      (∑ j ∈ winningBidders S_star ∩ C, p j) = winnerRevenue S_star p := by
    rw [winnerRevenue_def, ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _),
      Finset.sdiff_union_inter]
  linarith

/-- Exact equivalence of core membership $\vec{p} \in \mathsf{Core}(\vec{v})$ (given winner
individual rationality $p_i \le v_i(S_i^*)$) with the Day–Sandholm auxiliary winner-determination
test (`arxiv.tex`, line 391): $w(\vec{v}^{\,\mathrm{red}}(\vec{p})) \le \sum_{i \in W} p_i$. -/
theorem mem_corePolytope_iff_reducedBidValuations
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    {S_star : N → Finset M} {p : N → ℝ}
    (hir : ∀ i ∈ winningBidders S_star, p i ≤ v i (S_star i)) :
    p ∈ corePolytope B v S_star ↔
      efficientWelfare B (reducedBidValuations v S_star p) ≤ winnerRevenue S_star p := by
  constructor
  · intro hp
    obtain ⟨T_opt, hT_opt⟩ := exists_isEfficientAllocation h0 (reducedBidValuations v S_star p)
    rw [← hT_opt.allocationWelfare_eq]
    exact allocationWelfare_reducedBidValuations_le hv hp hT_opt.mem_feasibleAllocations
  · intro hle
    rw [mem_corePolytope_iff]
    refine ⟨fun C ↦ ?_, fun i hi ↦ sub_nonneg.mpr (hir i hi)⟩
    obtain ⟨T_opt, hT_opt⟩ := exists_isEfficientAllocation h0 (restrictValuations C v)
    have hT_feas := mem_feasibleAllocations_iff.mp hT_opt.mem_feasibleAllocations
    let T' : N → Finset M := fun j ↦ if j ∈ C then T_opt j else ∅
    have hT'_feas : T' ∈ feasibleAllocations B := by
      rw [mem_feasibleAllocations_iff, isFeasibleAllocation_iff]
      refine ⟨fun j ↦ ?_, fun {a b} hab ↦ ?_⟩
      · dsimp [T']; split_ifs
        · exact hT_feas.mem_bids j
        · exact h0 j
      · dsimp [T', Function.onFun]
        split_ifs
        · exact hT_feas.disjoint hab
        · exact Finset.disjoint_empty_right _
        · exact Finset.disjoint_empty_left _
        · exact Finset.disjoint_empty_left _
    have hlow : coalitionWelfare C v T_opt - coalitionWelfare C v S_star +
          ∑ j ∈ winningBidders S_star ∩ C, p j ≤
        allocationWelfare (reducedBidValuations v S_star p) T' := by
      rw [allocationWelfare_def, coalitionWelfare_def, coalitionWelfare_eq_winning_sum hv S_star C]
      have hW_split : ∑ j ∈ winningBidders S_star ∩ C, v j (S_star j) -
            ∑ j ∈ winningBidders S_star ∩ C, p j =
          ∑ j ∈ C, if j ∈ winningBidders S_star then v j (S_star j) - p j else 0 := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext j; simp [and_comm]) fun _ _ ↦ rfl
      have hlhs : (∑ j ∈ C, v j (T_opt j)) -
            ((∑ j ∈ winningBidders S_star ∩ C, v j (S_star j)) -
              ∑ j ∈ winningBidders S_star ∩ C, p j) =
          ∑ j ∈ C, (v j (T_opt j) -
            if j ∈ winningBidders S_star then v j (S_star j) - p j else 0) := by
        rw [hW_split, Finset.sum_sub_distrib]
      have hC_sum : ∑ j ∈ C, (v j (T_opt j) -
            if j ∈ winningBidders S_star then v j (S_star j) - p j else 0) ≤
          ∑ j ∈ C, reducedBidValuations v S_star p j (T' j) := by
        refine Finset.sum_le_sum fun j hjC ↦ ?_
        simp only [T', hjC, ↓reduceIte, reducedBidValuations_def]
        exact le_max_right _ _
      have hsub_sum : ∑ j ∈ C, reducedBidValuations v S_star p j (T' j) ≤
          ∑ j : N, reducedBidValuations v S_star p j (T' j) :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦ by
          rw [reducedBidValuations_def]; exact le_max_left _ _
      linarith
    have hT'_le := (allocationWelfare_le_efficientWelfare (reducedBidValuations v S_star p)
      hT'_feas).trans hle
    have hwel_C : coalitionWelfare C v T_opt = efficientWelfare B (restrictValuations C v) := by
      rw [← hT_opt.allocationWelfare_eq, allocationWelfare_restrictValuations]
    have hrev_split : (∑ i ∈ winningBidders S_star \ C, p i) +
        (∑ j ∈ winningBidders S_star ∩ C, p j) = winnerRevenue S_star p := by
      rw [winnerRevenue_def, ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _),
        Finset.sdiff_union_inter]
    linarith

/-- Core separation oracle equivalence (`arxiv.tex`, line 391): for any `p ∈ irRegionAbove v S_star
Set.univ p_lb`, `p ∈ corePolytope B v S_star` iff `winnerRevenue S_star p - efficientWelfare B
(reducedBidValuations v S_star p) ≥ 0`. -/
theorem core_separation_oracle_iff
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    {S_star : N → Finset M} {p : N → ℝ}
    (hir : ∀ i ∈ winningBidders S_star, p i ≤ v i (S_star i)) :
    p ∈ corePolytope B v S_star ↔
      0 ≤ winnerRevenue S_star p - efficientWelfare B (reducedBidValuations v S_star p) := by
  rw [mem_corePolytope_iff_reducedBidValuations h0 hv hir, sub_nonneg]

/-- Most-violated core constraint extraction (`arxiv.tex`, line 391): if $\vec{p} \in
\mathsf{Core}_{C_0}(\vec{v})$ satisfies $p_i \le v_i(S_i^*)$ on winners and
$w(\vec{v}^{\,\mathrm{red}}(\vec{p})) > \sum_{i \in W} p_i$, then for any efficient allocation
$\widehat{\vec{T}}$ of the auxiliary winner-determination problem, the positive-bid coalition
$\widehat{C} = \{j \in N : v_j^{\mathrm{red}}(\widehat{T}_j) > 0\} \subseteq W(\widehat{\vec{T}})$
belongs to $2^N \setminus C_0$ and strictly violates the core inequality at $\vec{p}$. -/
theorem violated_coalition_of_lt_efficientWelfare_reducedBidValuations
    {B : N → Finset (Finset M)} {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    {S_star : N → Finset M} {C₀ : Set (Finset N)} {p : N → ℝ}
    (hp_C0 : p ∈ corePolytopeOn B v S_star C₀)
    (hlt : winnerRevenue S_star p < efficientWelfare B (reducedBidValuations v S_star p))
    {T_hat : N → Finset M}
    (hT_hat : IsEfficientAllocation B (reducedBidValuations v S_star p) T_hat) :
    let C_hat : Finset N :=
      Finset.univ.filter fun j ↦ 0 < reducedBidValuations v S_star p j (T_hat j)
    C_hat ⊆ winningBidders T_hat ∧
    C_hat ∉ C₀ ∧
    ∑ i ∈ winningBidders S_star \ C_hat, p i <
      efficientWelfare B (restrictValuations C_hat v) - coalitionWelfare C_hat v S_star := by
  intro C_hat
  have hir : ∀ i ∈ winningBidders S_star, p i ≤ v i (S_star i) := fun i hi ↦
    sub_nonneg.mp ((mem_corePolytopeOn_iff.mp hp_C0).2 i hi)
  have hsub_W : C_hat ⊆ winningBidders T_hat := by
    intro j hj
    have hjpos := (Finset.mem_filter.mp hj).2
    rw [mem_winningBidders_iff]
    intro h0T
    rw [h0T, (isNonnegValuationMap_iff.mp
      (isNonnegValuationMap_reducedBidValuations hv hir) j).empty] at hjpos
    exact lt_irrefl 0 hjpos
  have hterm : ∀ j : N,
      reducedBidValuations v S_star p j (T_hat j) =
        if j ∈ C_hat then v j (T_hat j) -
          (if j ∈ winningBidders S_star then v j (S_star j) - p j else 0)
        else 0 := by
    intro j
    by_cases hj : j ∈ C_hat
    · simp only [hj, ↓reduceIte]
      have hpos := (Finset.mem_filter.mp hj).2
      rw [reducedBidValuations_def] at hpos ⊢
      exact max_eq_right
        (lt_of_le_of_lt le_rfl ((lt_max_iff.mp hpos).resolve_left (lt_irrefl 0))).le
    · simp only [hj, ↓reduceIte]
      have hnpos : ¬ 0 < reducedBidValuations v S_star p j (T_hat j) := fun hpos ↦
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩)
      exact le_antisymm (not_lt.mp hnpos) (by rw [reducedBidValuations_def]; exact le_max_left 0 _)
  have hwel_eq : allocationWelfare (reducedBidValuations v S_star p) T_hat =
      coalitionWelfare C_hat v T_hat - coalitionWelfare C_hat v S_star +
        ∑ j ∈ winningBidders S_star ∩ C_hat, p j := by
    rw [allocationWelfare_def]
    simp_rw [hterm, ← Finset.sum_filter, Finset.filter_univ_mem]
    have hsplit : ∑ j ∈ C_hat,
          (v j (T_hat j) - (if j ∈ winningBidders S_star then v j (S_star j) - p j else 0)) =
        (∑ j ∈ C_hat, v j (T_hat j)) -
          ∑ j ∈ C_hat, (if j ∈ winningBidders S_star then v j (S_star j) - p j else 0) :=
      Finset.sum_sub_distrib _ _
    have hfilter_W : ∑ j ∈ C_hat,
          (if j ∈ winningBidders S_star then v j (S_star j) - p j else 0) =
        ∑ j ∈ winningBidders S_star ∩ C_hat, (v j (S_star j) - p j) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext j; simp [and_comm]) fun _ _ ↦ rfl
    rw [hsplit, hfilter_W, Finset.sum_sub_distrib, ← coalitionWelfare_def,
      ← coalitionWelfare_eq_winning_sum hv S_star C_hat]
    ring
  have hviol : ∑ i ∈ winningBidders S_star \ C_hat, p i <
      efficientWelfare B (restrictValuations C_hat v) - coalitionWelfare C_hat v S_star := by
    have h1 : winnerRevenue S_star p <
        coalitionWelfare C_hat v T_hat - coalitionWelfare C_hat v S_star +
          ∑ j ∈ winningBidders S_star ∩ C_hat, p j := by
      rw [← hwel_eq, hT_hat.allocationWelfare_eq]
      exact hlt
    have hC_wel := coalitionWelfare_le_efficientWelfare_restrictValuations v C_hat
      hT_hat.mem_feasibleAllocations
    have hrev_split : (∑ i ∈ winningBidders S_star \ C_hat, p i) +
        (∑ j ∈ winningBidders S_star ∩ C_hat, p j) = winnerRevenue S_star p := by
      rw [winnerRevenue_def, ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _),
        Finset.sdiff_union_inter]
    linarith
  refine ⟨hsub_W, fun hmem ↦ ?_, hviol⟩
  exact not_le_of_gt hviol ((mem_corePolytopeOn_iff.mp hp_C0).1 C_hat hmem)

/-- Exact-winner variant of `violated_coalition_of_lt_efficientWelfare_reducedBidValuations`: when
the auxiliary reduced-bid winner determination violates `winnerRevenue S_star p`, there exists an
efficient auxiliary allocation $\vec{T}'$ whose exact set of winning bidders `winningBidders T'`
strictly violates the core inequality and lies outside $C_0$. -/
theorem exists_efficient_winningBidders_violated_coalition
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    {S_star : N → Finset M} {C₀ : Set (Finset N)} {p : N → ℝ}
    (hp_C0 : p ∈ corePolytopeOn B v S_star C₀)
    (hlt : winnerRevenue S_star p < efficientWelfare B (reducedBidValuations v S_star p)) :
    ∃ T' : N → Finset M,
      IsEfficientAllocation B (reducedBidValuations v S_star p) T' ∧
      winningBidders T' ∉ C₀ ∧
      ∑ i ∈ winningBidders S_star \ winningBidders T', p i <
        efficientWelfare B (restrictValuations (winningBidders T') v) -
          coalitionWelfare (winningBidders T') v S_star := by
  have hir : ∀ i ∈ winningBidders S_star, p i ≤ v i (S_star i) := fun i hi ↦
    sub_nonneg.mp ((mem_corePolytopeOn_iff.mp hp_C0).2 i hi)
  have hred_nn := isNonnegValuationMap_reducedBidValuations hv hir
  obtain ⟨T_hat, hT_hat⟩ := exists_isEfficientAllocation h0 (reducedBidValuations v S_star p)
  have hT_feas := mem_feasibleAllocations_iff.mp hT_hat.mem_feasibleAllocations
  let T' : N → Finset M := fun j ↦
    if 0 < reducedBidValuations v S_star p j (T_hat j) then T_hat j else ∅
  have hT'_feas : T' ∈ feasibleAllocations B := by
    rw [mem_feasibleAllocations_iff, isFeasibleAllocation_iff]
    refine ⟨fun j ↦ ?_, fun {a b} hab ↦ ?_⟩
    · dsimp [T']; split_ifs
      · exact hT_feas.mem_bids j
      · exact h0 j
    · dsimp [T', Function.onFun]
      split_ifs
      · exact hT_feas.disjoint hab
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_empty_left _
  have hT'_val : ∀ j : N,
      reducedBidValuations v S_star p j (T' j) =
        reducedBidValuations v S_star p j (T_hat j) := by
    intro j
    dsimp [T']
    split_ifs with hpos
    · rfl
    · rw [(isNonnegValuationMap_iff.mp hred_nn j).empty]
      exact (le_antisymm (not_lt.mp hpos) ((isNonnegValuationMap_iff.mp hred_nn j).nonneg _)).symm
  have hT'_eff : IsEfficientAllocation B (reducedBidValuations v S_star p) T' := by
    rw [isEfficientAllocation_iff_allocationWelfare_eq]
    refine ⟨hT'_feas, ?_⟩
    rw [allocationWelfare_def]
    simp_rw [hT'_val]
    rw [← allocationWelfare_def, hT_hat.allocationWelfare_eq]
  have hW_eq : winningBidders T' =
      Finset.univ.filter fun j ↦ 0 < reducedBidValuations v S_star p j (T' j) := by
    ext j
    rw [mem_winningBidders_iff, Finset.mem_filter]
    refine ⟨fun hj ↦ ⟨Finset.mem_univ j, ?_⟩, fun ⟨_, hj⟩ ↦ ?_⟩
    · dsimp [T'] at hj ⊢
      split_ifs at hj ⊢ with hpos
      · exact hpos
      · exact absurd rfl hj
    · intro h0j
      rw [h0j, (isNonnegValuationMap_iff.mp hred_nn j).empty] at hj
      exact lt_irrefl 0 hj
  obtain ⟨_, hnot, hviol⟩ :=
    violated_coalition_of_lt_efficientWelfare_reducedBidValuations hv hp_C0 hlt hT'_eff
  rw [← hW_eq] at hnot hviol
  exact ⟨T', hT'_eff, hnot, hviol⟩

/-- Single-step soundness of Day–Sandholm core-constraint generation (`arxiv.tex`, line 391): if
$\vec{p}_{\mathrm{lp}}$ solves restricted `LP` over $C_0$, $\vec{p}$ solves restricted `QP(r)` at
$r = \sum_{i \in W} p_{\mathrm{lp}, i}$ over $C_0$, and the auxiliary reduced-bid winner
determination satisfies $w(\vec{v}^{\,\mathrm{red}}(\vec{p})) \le \sum_{i \in W} p_i$, then
$\vec{p}$ minimizes the weighted squared distance over the full minimum-revenue core
$\mathsf{MRC}(\vec{p}^{\mathrm{lb}})$. -/
theorem core_cg_sound_and_terminates
    {w : N → ℝ} {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    {S_star : N → Finset M} {C₀ : Set (Finset N)} {p_lb p_ref p_lp p : N → ℝ}
    (hlp : IsCoreLPOptimalOn B v S_star C₀ p_lb p_lp)
    (hqp : IsCoreWeightedQPOptimalOn w B v S_star C₀ p_lb (winnerRevenue S_star p_lp) p_ref p)
    (horacle : 0 ≤ winnerRevenue S_star p -
      efficientWelfare B (reducedBidValuations v S_star p)) :
    IsWeightedNearestOnWinners w S_star (minRevenueCoreAbove B v S_star p_lb) p_ref p := by
  have hqp_mem := mem_coreQPFeasibleOn_iff.mp hqp.mem
  have hir : ∀ i ∈ winningBidders S_star, p i ≤ v i (S_star i) := fun i hi ↦
    ((mem_coreLPFeasibleOn_iff.mp hqp_mem.1).2 i hi).2
  have hp_core : p ∈ corePolytope B v S_star :=
    (core_separation_oracle_iff h0 hv hir).mpr horacle
  have hp_ir : p ∈ irRegionAbove v S_star (corePolytope B v S_star) p_lb :=
    mem_irRegionAbove_iff.mpr ⟨hp_core, (mem_coreLPFeasibleOn_iff.mp hqp_mem.1).2⟩
  have hsub_feas : irRegionAbove v S_star (corePolytope B v S_star) p_lb ⊆
      coreLPFeasibleOn B v S_star C₀ p_lb := by
    intro q hq
    rw [mem_irRegionAbove_iff] at hq
    rw [mem_coreLPFeasibleOn_iff, mem_corePolytopeOn_iff]
    have hqc := mem_corePolytope_iff.mp hq.1
    exact ⟨⟨fun C _ ↦ hqc.1 C, hqc.2⟩, hq.2⟩
  have hp_mrc : p ∈ minRevenueCoreAbove B v S_star p_lb := by
    rw [minRevenueCoreAbove_def, mem_minRevenueAbove_iff]
    refine ⟨hp_ir, fun q hq ↦ ?_⟩
    rw [hqp_mem.2]
    exact hlp.le (hsub_feas hq)
  rw [isWeightedNearestOnWinners_iff]
  refine ⟨hp_mrc, fun q hq ↦ ?_⟩
  rw [minRevenueCoreAbove_def, mem_minRevenueAbove_iff] at hq
  have hq_qp : q ∈ coreQPFeasibleOn B v S_star C₀ p_lb (winnerRevenue S_star p_lp) := by
    refine mem_coreQPFeasibleOn_iff.mpr
      ⟨hsub_feas hq.1, le_antisymm ?_ (hlp.le (hsub_feas hq.1))⟩
    rw [← hqp_mem.2]
    exact hq.2 p hp_ir
  exact hqp.le hq_qp

/-- Inductive multi-step termination of Day–Sandholm core-constraint generation (`arxiv.tex`, line
391): starting from any initial coalition collection $C_0 \subseteq 2^N$, iteratively solving the
restricted `LP`, solving the restricted `QP(r)` at the current `LP` revenue, and adding the
violated coalition from the auxiliary reduced-bid winner determination terminates in at most
$k \le 2^{|N|} - |C_0|$ iterations at the exact weighted nearest point on
$\mathsf{MRC}(\vec{p}^{\mathrm{lb}})$ (which is unique on winning bidders whenever $w_i > 0$
on $W$). -/
theorem exists_core_cg_termination
    {w : N → ℝ} {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    {S_star : N → Finset M} {p_lb p_ref : N → ℝ}
    (solveLP : Finset (Finset N) → N → ℝ)
    (hsolveLP : ∀ C : Finset (Finset N),
      IsCoreLPOptimalOn B v S_star C p_lb (solveLP C))
    (solveQP : Finset (Finset N) → ℝ → N → ℝ)
    (hsolveQP : ∀ C : Finset (Finset N),
      IsCoreWeightedQPOptimalOn w B v S_star C p_lb
        (winnerRevenue S_star (solveLP C)) p_ref (solveQP C (winnerRevenue S_star (solveLP C))))
    (C₀ : Finset (Finset N)) :
    ∃ k ≤ 2 ^ Fintype.card N - C₀.card, ∃ C_seq : ℕ → Finset (Finset N),
      C_seq 0 = C₀ ∧
      (∀ t < k,
        let p_t := solveQP (C_seq t) (winnerRevenue S_star (solveLP (C_seq t)))
        ∃ C_t ∉ C_seq t,
          ∃ T_t : N → Finset M,
            IsEfficientAllocation B (reducedBidValuations v S_star p_t) T_t ∧
            C_t = winningBidders T_t ∧
            ∑ i ∈ winningBidders S_star \ C_t, p_t i <
              efficientWelfare B (restrictValuations C_t v) - coalitionWelfare C_t v S_star ∧
            C_seq (t + 1) = insert C_t (C_seq t)) ∧
      IsWeightedNearestOnWinners w S_star (minRevenueCoreAbove B v S_star p_lb) p_ref
        (solveQP (C_seq k) (winnerRevenue S_star (solveLP (C_seq k)))) := by
  let U : Finset (Finset N) := Finset.univ
  have hU_card : U.card = 2 ^ Fintype.card N := by
    rw [Finset.card_univ, Fintype.card_finset]
  let cand : Finset (Finset N) → N → ℝ := fun C ↦
    solveQP C (winnerRevenue S_star (solveLP C))
  let step : Finset (Finset N) → Option (Finset N) := fun C ↦
    let p_c := cand C
    if _ : winnerRevenue S_star p_c < efficientWelfare B (reducedBidValuations v S_star p_c) then
      let hEx := exists_efficient_winningBidders_violated_coalition h0 hv
        (mem_coreLPFeasibleOn_iff.mp (mem_coreQPFeasibleOn_iff.mp (hsolveQP C).mem).1).1
        (by assumption)
      some (winningBidders hEx.choose)
    else none
  let P : Finset (Finset N) → Prop := fun C ↦
    IsWeightedNearestOnWinners w S_star (minRevenueCoreAbove B v S_star p_lb) p_ref (cand C)
  have hstep_some : ∀ C C_hat, C ⊆ U → step C = some C_hat → C_hat ∈ U ∧ C_hat ∉ C := by
    intro C C_hat _ hstep
    dsimp [step] at hstep
    split_ifs at hstep with hlt
    injection hstep with hC_eq
    have hEx := (exists_efficient_winningBidders_violated_coalition h0 hv
      (mem_coreLPFeasibleOn_iff.mp (mem_coreQPFeasibleOn_iff.mp (hsolveQP C).mem).1).1
      hlt).choose_spec
    rw [← hC_eq]
    exact ⟨Finset.mem_univ _, hEx.2.1⟩
  have hstep_none : ∀ C, C ⊆ U → step C = none → P C := by
    intro C _ hstep
    dsimp [step] at hstep
    split_ifs at hstep with hlt
    have horacle : 0 ≤ winnerRevenue S_star (cand C) -
        efficientWelfare B (reducedBidValuations v S_star (cand C)) :=
      sub_nonneg.mpr (not_lt.mp hlt)
    exact core_cg_sound_and_terminates h0 hv (hsolveLP C) (hsolveQP C) horacle
  obtain ⟨k, hk, C_seq, hC0, htrace, _, _, hPk⟩ :=
    finite_cg_trace_terminates U P step hstep_some hstep_none (U.card - C₀.card)
      C₀ (Finset.subset_univ C₀) le_rfl
  rw [hU_card] at hk
  refine ⟨k, hk, C_seq, hC0, fun t ht ↦ ?_, hPk⟩
  obtain ⟨C_t, _, hnot, hstep_t, hins⟩ := htrace t ht
  dsimp [step] at hstep_t
  split_ifs at hstep_t with hlt
  injection hstep_t with hC_eq
  let hex := exists_efficient_winningBidders_violated_coalition h0 hv
    (mem_coreLPFeasibleOn_iff.mp (mem_coreQPFeasibleOn_iff.mp (hsolveQP (C_seq t)).mem).1).1 hlt
  refine ⟨C_t, hnot, hex.choose, hex.choose_spec.1, hC_eq.symm, ?_, hins⟩
  rw [← hC_eq]
  exact hex.choose_spec.2.2

end CoreConstraintGeneration

end Papers.arxiv_2505_13680
