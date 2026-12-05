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

public import Papers.arxiv_2505_13680.CorePolytope

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex-Domain Revenue Equivalence and Impossibility of IC Core-Selecting CAs

This module formalizes the convex-domain revenue equivalence lemma and the first part of
Theorem 3.1 from Section 3 ("Impossibility of IC Core-Selecting
CAs", lines 125–146) of Siddharth Prasad, Maria-Florina Balcan, and Tuomas Sandholm, *"Weakest
Bidder Types and New Core-Selecting Combinatorial Auctions"* (`arXiv:2505.13680v1`):

1. **Convex-domain revenue equivalence and bidder-wise payment optimality of WT**:
   proves from first principles (via telescoping uniform partitions along convex line segments in
   $\Theta_i(\vec{v}_{-i})$) that any efficient mechanism that is incentive compatible on a convex
   type space $\bTheta$ preserves $u_i(v_i, \vec{v}_{-i}) - w(v_i, \vec{v}_{-i})$ across
   $v_i \in \Theta_i(\vec{v}_{-i})$ (`utility_sub_efficientWelfare_eq_of_isIncentiveCompatibleOn`),
   and consequently that any efficient, incentive-compatible, individually rational mechanism on a
   convex type space $\bTheta$ satisfies $p_i(\vec{v}) \le p_i^{\mathrm{WT}}(\vec{v})$ for every
   bidder $i$ (`payment_le_wtPayment_of_isIncentiveCompatibleOn`).
2. **Impossibility when $\vec{p}^{\mathrm{WT}}(\vec{v}) \notin \mathsf{Core}(\vec{v})$ (Theorem
   3.1, Part 1)**:
   if $\vec{p}^{\mathrm{WT}}(\vec{v}) \notin \mathsf{Core}(\vec{v})$, then every
   $\vec{p} \in \mathsf{Core}(\vec{v})$ strictly exceeds $p_i^{\mathrm{WT}}(\vec{v})$ for some
   winning bidder $i \in W$ (`exists_gt_wtPayment_of_mem_corePolytope`), and hence no efficient,
   incentive-compatible, individually rational core-selecting combinatorial auction exists on a
   convex type space $\bTheta$ (`not_exists_isIncentiveCompatibleOn_mem_corePolytope`).

## Main declarations

- `Papers.arxiv_2505_13680.utility_sub_efficientWelfare_eq_of_isIncentiveCompatibleOn`,
  `Papers.arxiv_2505_13680.payment_le_wtPayment_of_isIncentiveCompatibleOn`,
  `Papers.arxiv_2505_13680.exists_gt_wtPayment_of_mem_corePolytope`,
  `Papers.arxiv_2505_13680.not_exists_isIncentiveCompatibleOn_mem_corePolytope`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2505.13680v1`, Section 2,
line 110; Section 3, lines 125–146):
- Bidder-wise revenue equivalence and WT payment optimality (lines 110, 127, 142):
  `utility_sub_efficientWelfare_eq_of_isIncentiveCompatibleOn`,
  `payment_le_wtPayment_of_isIncentiveCompatibleOn`.
- Theorem 3.1 (`\label{theorem:impossibility}`, Part 1, lines 136–143):
  `exists_gt_wtPayment_of_mem_corePolytope`,
  `not_exists_isIncentiveCompatibleOn_mem_corePolytope`.

## Formalization Notes

None for the convex revenue equivalence and Part 1 impossibility results in this module; the
discrepancy in the second clause of Theorem 3.1 is formalized in
`Papers/arxiv_2505_13680/CoreSlacks.lean`.
-/

public section

namespace Papers.arxiv_2505_13680

open Function

/-! ### 1. Convex-domain revenue equivalence and bidder-wise payment optimality of WT -/

section ConvexRevenueEquivalence

/-- One-dimensional telescoping subgradient identity on $[0, 1]$: if $u, f, d : \mathbb{R} \to
\mathbb{R}$ satisfy $d(s)(t - s) \le f(t) - f(s)$ and $d(s)(t - s) \le u(t) - u(s)$ for all
$s, t \in [0, 1]$, then $u(1) - f(1) = u(0) - f(0)$. -/
private lemma sub_eq_sub_of_subgradient_on_unit_interval {u f d : ℝ → ℝ}
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, d s * (t - s) ≤ f t - f s)
    (hu : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, d s * (t - s) ≤ u t - u s) :
    u 1 - f 1 = u 0 - f 0 := by
  let g : ℝ → ℝ := fun t ↦ u t - f t
  have hstep : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ t →
      -(d t - d s) * (t - s) ≤ g t - g s ∧ g t - g s ≤ (d t - d s) * (t - s) := by
    intro s hs t ht _
    have hfs := hf s hs t ht
    have hft := hf t ht s hs
    have hus := hu s hs t ht
    have hut := hu t ht s hs
    dsimp [g]
    constructor <;> linarith
  have hK : ∀ K : ℕ, 0 < K →
      -(d 1 - d 0) / (K : ℝ) ≤ g 1 - g 0 ∧ g 1 - g 0 ≤ (d 1 - d 0) / (K : ℝ) := by
    intro K hKpos
    have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
    have hKne : (K : ℝ) ≠ 0 := ne_of_gt hK
    let pt : ℕ → ℝ := fun k ↦ (k : ℝ) / (K : ℝ)
    have hpt_mem : ∀ k ≤ K, pt k ∈ Set.Icc (0 : ℝ) 1 := by
      intro k hk
      refine ⟨div_nonneg (Nat.cast_nonneg k) (le_of_lt hK),
        (div_le_one hK).mpr (Nat.cast_le.mpr hk)⟩
    have hpt_sub : ∀ k : ℕ, pt (k + 1) - pt k = 1 / (K : ℝ) := by
      intro k
      dsimp [pt]
      push_cast
      ring
    have hpt_le : ∀ k : ℕ, pt k ≤ pt (k + 1) := by
      intro k
      linarith [hpt_sub k, one_div_pos.mpr hK]
    have hsum_g : ∑ k ∈ Finset.range K, (g (pt (k + 1)) - g (pt k)) = g 1 - g 0 := by
      rw [Finset.sum_range_sub (fun k ↦ g (pt k)) K]
      dsimp [pt]
      rw [div_self hKne, Nat.cast_zero, zero_div]
    have hsum_d : ∑ k ∈ Finset.range K, (d (pt (k + 1)) - d (pt k)) * (1 / (K : ℝ)) =
        (d 1 - d 0) / (K : ℝ) := by
      rw [← Finset.sum_mul, Finset.sum_range_sub (fun k ↦ d (pt k)) K]
      dsimp [pt]
      rw [div_self hKne, Nat.cast_zero, zero_div, mul_one_div]
    have hsum_d_neg : ∑ k ∈ Finset.range K, -(d (pt (k + 1)) - d (pt k)) * (1 / (K : ℝ)) =
        -(d 1 - d 0) / (K : ℝ) := by
      have hneg : ∑ k ∈ Finset.range K, -(d (pt (k + 1)) - d (pt k)) * (1 / (K : ℝ)) =
          -(∑ k ∈ Finset.range K, (d (pt (k + 1)) - d (pt k)) * (1 / (K : ℝ))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hneg, hsum_d, neg_div]
    constructor
    · rw [← hsum_g, ← hsum_d_neg]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkK : k + 1 ≤ K := Finset.mem_range.mp hk
      have hst := (hstep (pt k) (hpt_mem k (Nat.le_of_succ_le hkK))
        (pt (k + 1)) (hpt_mem (k + 1) hkK) (hpt_le k)).1
      simpa only [hpt_sub k] using hst
    · rw [← hsum_g, ← hsum_d]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkK : k + 1 ≤ K := Finset.mem_range.mp hk
      have hst := (hstep (pt k) (hpt_mem k (Nat.le_of_succ_le hkK))
        (pt (k + 1)) (hpt_mem (k + 1) hkK) (hpt_le k)).2
      simpa only [hpt_sub k] using hst
  have hd_nonneg : 0 ≤ d 1 - d 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    linarith [hf 0 h0 1 h1, hf 1 h1 0 h0]
  have hle : g 1 - g 0 ≤ 0 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨K, hKgt⟩ := exists_nat_gt ((d 1 - d 0) / (g 1 - g 0))
    have hKpos : 0 < K := by
      have hdiv : 0 ≤ (d 1 - d 0) / (g 1 - g 0) := div_nonneg hd_nonneg (le_of_lt hgt)
      exact Nat.cast_pos.mp (lt_of_le_of_lt hdiv hKgt)
    have hKcast : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
    have h1 := (div_lt_iff₀ hgt).mp hKgt
    have h2 := (le_div_iff₀ hKcast).mp (hK K hKpos).2
    linarith
  have hge : 0 ≤ g 1 - g 0 := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < -(g 1 - g 0) := neg_pos.mpr hlt
    obtain ⟨K, hKgt⟩ := exists_nat_gt ((d 1 - d 0) / -(g 1 - g 0))
    have hKpos : 0 < K := by
      have hdiv : 0 ≤ (d 1 - d 0) / -(g 1 - g 0) := div_nonneg hd_nonneg (le_of_lt hpos)
      exact Nat.cast_pos.mp (lt_of_le_of_lt hdiv hKgt)
    have hKcast : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
    have h1 := (div_lt_iff₀ hpos).mp hKgt
    have h2 := (div_le_iff₀ hKcast).mp (hK K hKpos).1
    linarith
  dsimp [g] at hle hge
  linarith

variable {N M : Type*} [Fintype N] [DecidableEq N] [DecidableEq M]

omit [DecidableEq M] in
/-- Convex-domain revenue equivalence for efficient combinatorial auctions: if $\bTheta$ is convex
and $(S_{\text{rule}}, p_{\text{rule}})$ is efficient and incentive compatible on $\bTheta$, then
for every $\vec{v} \in \bTheta$, every bidder $i \in N$, and every alternative type
$\widetilde{v}_i \in \Theta_i(\vec{v}_{-i})$,
$$u_i(\vec{v}) - w(\vec{v}) = u_i(\widetilde{v}_i, \vec{v}_{-i}) -
w(\widetilde{v}_i, \vec{v}_{-i}).$$ -/
theorem utility_sub_efficientWelfare_eq_of_isIncentiveCompatibleOn
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)} (hΘ : Convex ℝ Θ)
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    (hEff : ∀ v ∈ Θ, IsEfficientAllocation B v (S_rule v))
    (hIC : IsIncentiveCompatibleOn Θ S_rule p_rule)
    {v : N → Finset M → ℝ} (hv : v ∈ Θ) (i : N)
    {v_tilde : Finset M → ℝ} (hv_tilde : v_tilde ∈ projectedTypeSpace Θ v i) :
    reportingUtility S_rule p_rule v i v - efficientWelfare B v =
      reportingUtility S_rule p_rule (Function.update v i v_tilde) i
        (Function.update v i v_tilde) -
      efficientWelfare B (Function.update v i v_tilde) := by
  let γ : ℝ → Finset M → ℝ := fun t ↦ (1 - t) • v_tilde + t • v i
  let prof : ℝ → N → Finset M → ℝ := fun t ↦ Function.update v i (γ t)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ projectedTypeSpace Θ v i := by
    intro t ht
    exact Convex.projectedTypeSpace hΘ v i hv_tilde (self_mem_projectedTypeSpace hv i)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let f : ℝ → ℝ := fun t ↦ efficientWelfare B (prof t)
  let u : ℝ → ℝ := fun t ↦ reportingUtility S_rule p_rule (prof t) i (prof t)
  let d : ℝ → ℝ := fun s ↦ v i (S_rule (prof s) i) - v_tilde (S_rule (prof s) i)
  have hγ_diff : ∀ (s t : ℝ) (S : Finset M),
      γ t S - γ s S = (t - s) * (v i S - v_tilde S) := by
    intro s t S
    dsimp [γ]
    ring
  have hf_sub : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      d s * (t - s) ≤ f t - f s := by
    intro s hs t ht
    dsimp [f, d]
    have hpt : prof t ∈ Θ := mem_projectedTypeSpace_iff.mp (hγ_mem t ht)
    have hps : prof s ∈ Θ := mem_projectedTypeSpace_iff.mp (hγ_mem s hs)
    rw [← (hEff (prof t) hpt).allocationWelfare_eq, ← (hEff (prof s) hps).allocationWelfare_eq]
    have hle := (hEff (prof t) hpt).allocationWelfare_le (hEff (prof s) hps).mem_feasibleAllocations
    have hdiff : allocationWelfare (prof t) (S_rule (prof s)) -
        allocationWelfare (prof s) (S_rule (prof s)) =
        (v i (S_rule (prof s) i) - v_tilde (S_rule (prof s) i)) * (t - s) := by
      rw [allocationWelfare_eq_add_allocationWelfareWithout i (prof t),
        allocationWelfare_eq_add_allocationWelfareWithout i (prof s)]
      dsimp [prof]
      rw [allocationWelfareWithout_update_self, allocationWelfareWithout_update_self,
        update_self, update_self]
      linarith [hγ_diff s t (S_rule (prof s) i)]
    linarith
  have hu_sub : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      d s * (t - s) ≤ u t - u s := by
    intro s hs t ht
    dsimp [u, d]
    have hpt : prof t ∈ Θ := mem_projectedTypeSpace_iff.mp (hγ_mem t ht)
    have hgs : γ s ∈ projectedTypeSpace Θ (prof t) i := by
      rw [projectedTypeSpace_update_self]
      exact hγ_mem s hs
    have hic := isIncentiveCompatibleOn_iff.mp hIC (prof t) hpt i (γ s) hgs
    dsimp [prof] at hic ⊢
    rw [update_idem] at hic
    simp only [reportingUtility_apply, update_self] at hic ⊢
    linarith [hγ_diff s t (S_rule (Function.update v i (γ s)) i)]
  have heq := sub_eq_sub_of_subgradient_on_unit_interval hf_sub hu_sub
  have hprof1 : prof 1 = v := by
    dsimp [prof, γ]
    rw [sub_self, zero_smul, one_smul, zero_add, update_eq_self]
  have hprof0 : prof 0 = Function.update v i v_tilde := by
    dsimp [prof, γ]
    rw [sub_zero, one_smul, zero_smul, add_zero]
  dsimp [u, f] at heq
  rw [hprof1, hprof0] at heq
  exact heq

omit [DecidableEq M] in
/-- Bidder-wise payment optimality of the Weakest-Type VCG (WT) auction on convex type spaces
(Krishna & Perry 1998; Balcan, Prasad & Sandholm 2023): for any convex type space $\bTheta$ and
any combinatorial auction $(S_{\text{rule}}, p_{\text{rule}})$ that is efficient, incentive
compatible, and individually rational on $\bTheta$, every bidder $i \in N$ satisfies
$p_{\text{rule}}(\vec{v})_i \le p_i^{\mathrm{WT}}(\vec{v})$ at every $\vec{v} \in \bTheta$. -/
theorem payment_le_wtPayment_of_isIncentiveCompatibleOn
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)} (hΘ : Convex ℝ Θ)
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    (hEff : ∀ v ∈ Θ, IsEfficientAllocation B v (S_rule v))
    (hIC : IsIncentiveCompatibleOn Θ S_rule p_rule)
    (hIR : IsIndividuallyRationalOn Θ S_rule p_rule)
    {v : N → Finset M → ℝ} (hv : v ∈ Θ) (i : N) :
    p_rule v i ≤ wtPayment B Θ v (S_rule v) i := by
  rw [wtPayment_def]
  have hne : (projectedTypeSpace Θ v i).Nonempty := ⟨v i, self_mem_projectedTypeSpace hv i⟩
  have hle_pivot : p_rule v i + allocationWelfareWithout i v (S_rule v) ≤ wtPivot B Θ v i := by
    rw [wtPivot_def]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨v_tilde, hv_tilde, rfl⟩
    have hrev := utility_sub_efficientWelfare_eq_of_isIncentiveCompatibleOn hΘ hEff hIC hv i
      hv_tilde
    have hir : 0 ≤ reportingUtility S_rule p_rule (Function.update v i v_tilde) i
        (Function.update v i v_tilde) := by
      rw [reportingUtility_apply]
      exact isIndividuallyRationalOn_iff.mp hIR (Function.update v i v_tilde)
        (mem_projectedTypeSpace_iff.mp hv_tilde) i
    have hwel := (hEff v hv).allocationWelfare_eq
    rw [allocationWelfare_eq_add_allocationWelfareWithout i v (S_rule v)] at hwel
    simp only [reportingUtility_apply] at hrev hir
    linarith
  linarith

omit [DecidableEq M] in
/-- Total-payment optimality of the Weakest-Type VCG (WT) auction on convex type spaces
(Section 2, line 110; Krishna & Perry 1998; Balcan, Prasad & Sandholm 2023): for any convex
type space $\bTheta$ and any efficient, IC, IR auction $(S_{\mathrm{rule}}, p_{\mathrm{rule}})$,
total bidder payments never exceed those of WT. -/
theorem sum_payment_le_sum_wtPayment_of_isIncentiveCompatibleOn
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)} (hΘ : Convex ℝ Θ)
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    (hEff : ∀ v ∈ Θ, IsEfficientAllocation B v (S_rule v))
    (hIC : IsIncentiveCompatibleOn Θ S_rule p_rule)
    (hIR : IsIndividuallyRationalOn Θ S_rule p_rule)
    {v : N → Finset M → ℝ} (hv : v ∈ Θ) :
    ∑ i : N, p_rule v i ≤ ∑ i : N, wtPayment B Θ v (S_rule v) i :=
  Finset.sum_le_sum fun i _ ↦
    payment_le_wtPayment_of_isIncentiveCompatibleOn hΘ hEff hIC hIR hv i

/-- Winner-revenue optimality of WT on convex type spaces: total winner revenue
$\sum_{i \in W} p_i(\vec{v})$ of any efficient, IC, IR auction is at most that of WT. -/
theorem winnerRevenue_le_wtPayment_of_isIncentiveCompatibleOn
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)} (hΘ : Convex ℝ Θ)
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    (hEff : ∀ v ∈ Θ, IsEfficientAllocation B v (S_rule v))
    (hIC : IsIncentiveCompatibleOn Θ S_rule p_rule)
    (hIR : IsIndividuallyRationalOn Θ S_rule p_rule)
    {v : N → Finset M → ℝ} (hv : v ∈ Θ) :
    winnerRevenue (S_rule v) (p_rule v) ≤
      winnerRevenue (S_rule v) (wtPayment B Θ v (S_rule v)) := by
  rw [winnerRevenue_def, winnerRevenue_def]
  exact Finset.sum_le_sum fun i _ ↦
    payment_le_wtPayment_of_isIncentiveCompatibleOn hΘ hEff hIC hIR hv i

end ConvexRevenueEquivalence

/-! ### 2. Impossibility when WT is not in the core (Theorem 3.1, Part 1) -/

section ImpossibilityPartOne

variable {N M : Type*} [Fintype N] [DecidableEq N] [DecidableEq M]

/-- If $\vec{v} \in \bTheta$, projected welfares are bounded below for winners, and
$\vec{p}^{\mathrm{WT}}(\vec{v}) \notin \mathsf{Core}(\vec{v})$, then for every price vector
$\vec{p} \in \mathsf{Core}(\vec{v})$ there exists a winning bidder $i \in W$ such that
$p_i^{\mathrm{WT}}(\vec{v}) < p_i$. -/
theorem exists_gt_wtPayment_of_mem_corePolytope
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {v : N → Finset M → ℝ} (hv : v ∈ Θ) {S_star : N → Finset M}
    (hS : IsEfficientAllocation B v S_star)
    (hbdd : ∀ i ∈ winningBidders S_star,
      BddBelow ((fun v_tilde ↦ efficientWelfare B (Function.update v i v_tilde)) ''
        projectedTypeSpace Θ v i))
    (hnot_core : wtPayment B Θ v S_star ∉ corePolytope B v S_star)
    {p : N → ℝ} (hp : p ∈ corePolytope B v S_star) :
    ∃ i ∈ winningBidders S_star, wtPayment B Θ v S_star i < p i := by
  by_contra hall
  push Not at hall
  apply hnot_core
  rw [mem_corePolytope_iff] at hp ⊢
  refine ⟨fun C ↦ (hp.1 C).trans ?_, fun i hi ↦ ?_⟩
  · exact Finset.sum_le_sum fun i hi ↦ hall i (Finset.mem_sdiff.mp hi).1
  · rw [sub_nonneg]
    exact wtPayment_le_valuation hv hS (hbdd i hi)

/-- Impossibility of incentive-compatible core selection when $\vec{p}^{\mathrm{WT}}(\vec{v})
\notin \mathsf{Core}(\vec{v})$: if $\bTheta$ is convex (closedness of $\bTheta$ is not required
when `wtPivot` is defined via `sInf`), $\vec{v} \in \bTheta$, projected welfares are bounded below
for winners, and $\vec{p}^{\mathrm{WT}}(\vec{v}) \notin \mathsf{Core}(\vec{v})$, then no
combinatorial auction that is efficient, incentive compatible, and individually rational on
$\bTheta$ can produce prices in $\mathsf{Core}(\vec{v})$ at $\vec{v}$. -/
theorem not_exists_isIncentiveCompatibleOn_mem_corePolytope
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)} (hΘ : Convex ℝ Θ)
    {v : N → Finset M → ℝ} (hv : v ∈ Θ) {S_star : N → Finset M}
    (hS : IsEfficientAllocation B v S_star)
    (hbdd : ∀ i ∈ winningBidders S_star,
      BddBelow ((fun v_tilde ↦ efficientWelfare B (Function.update v i v_tilde)) ''
        projectedTypeSpace Θ v i))
    (hnot_core : wtPayment B Θ v S_star ∉ corePolytope B v S_star) :
    ¬ ∃ (S_rule : (N → Finset M → ℝ) → N → Finset M)
        (p_rule : (N → Finset M → ℝ) → N → ℝ),
      (∀ w ∈ Θ, IsEfficientAllocation B w (S_rule w)) ∧
      S_rule v = S_star ∧
      IsIncentiveCompatibleOn Θ S_rule p_rule ∧
      IsIndividuallyRationalOn Θ S_rule p_rule ∧
      p_rule v ∈ corePolytope B v S_star := by
  rintro ⟨S_rule, p_rule, hEff, hSv, hIC, hIR, hcore⟩
  obtain ⟨i, _, hlt⟩ := exists_gt_wtPayment_of_mem_corePolytope hv hS hbdd hnot_core hcore
  have hle := payment_le_wtPayment_of_isIncentiveCompatibleOn hΘ hEff hIC hIR hv i
  rw [hSv] at hle
  exact not_lt_of_ge hle hlt

end ImpossibilityPartOne

end Papers.arxiv_2505_13680
