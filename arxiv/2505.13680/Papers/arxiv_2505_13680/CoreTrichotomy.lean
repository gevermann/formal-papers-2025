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

public import Papers.arxiv_2505_13680.CoreSlacks

import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# IC Core-Selection Trichotomy, Unrestricted Dichotomy, and Box-Core Segments

This module formalizes the three-way IC core-selection trichotomy (Section 1.1 / Section 3,
lines 62 and 125–149), the unrestricted dichotomy recovery (line 148), and the Section 6.1
footnote box-core line segment theorem (line 471) of Siddharth Prasad, Maria-Florina Balcan, and
Tuomas Sandholm, *"Weakest Bidder Types and New Core-Selecting Combinatorial Auctions"*
(`arXiv:2505.13680v1`):

1. **Characterization of all IC core-selecting auctions and 3-way trichotomy**:
   proves `ic_core_selecting_price_iff_mem_corePolytope_le_wtPayment` characterizing every winner
   price vector attainable by an efficient, IC, IR core-selecting CA on convex $\bTheta$ as
   $\mathsf{Core}(\vec{v}) \cap \{\vec{p} \le \vec{p}^{\mathrm{WT}}\}$, and proves the 3-way
   trichotomy `wt_core_trichotomy`: either (i) WT is outside the core (no IC core-selecting CA),
   (ii) WT is the unique IC core-selecting CA, or (iii) infinitely many IC core-selecting CAs
   including WT exist.
2. **Unrestricted dichotomy and Section 6.1 box-core line segment**:
   proves `wtPayment_eq_vcgPayment_iff`, `convex_unrestrictedTypeSpace`,
   `unrestricted_core_dichotomy`, `unrestrictedTypeSpace_core_dichotomy`, and the Section 6.1
   footnote result `wtSegment_mem_corePolytope_and_attainable_of_boxCore` (and its full-box
   specialization `wtSegment_mem_corePolytope_and_attainable_of_eq_boxCore`) showing that when
   $\vec{0} \in \mathsf{Core}(\vec{v})$ (so $\vec{p}^{\mathrm{VCG}} = \vec{0}$) and
   $\vec{p}^{\mathrm{WT}}$ lies in the IR box, every point on the segment from $\vec{0}$ to
   $\vec{p}^{\mathrm{WT}}$ lies in $\mathsf{Core}(\vec{v})$ and is attained by an IC, IR Groves
   auction.

## Main declarations

- `Papers.arxiv_2505_13680.ic_core_selecting_price_iff_mem_corePolytope_le_wtPayment`,
  `Papers.arxiv_2505_13680.wt_core_trichotomy`,
  `Papers.arxiv_2505_13680.wtPayment_eq_vcgPayment_iff`,
  `Papers.arxiv_2505_13680.convex_unrestrictedTypeSpace`,
  `Papers.arxiv_2505_13680.unrestricted_core_dichotomy`,
  `Papers.arxiv_2505_13680.unrestrictedTypeSpace_core_dichotomy`,
  `Papers.arxiv_2505_13680.wtSegment_mem_corePolytope_and_attainable_of_boxCore`,
  `Papers.arxiv_2505_13680.wtSegment_mem_corePolytope_and_attainable_of_eq_boxCore`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2505.13680v1`, Section 1.1
line 62, Section 3 line 148, and Section 6.1 footnote line 471):
- Trichotomy and full IC core-selecting CA characterization (line 62):
  `ic_core_selecting_price_iff_mem_corePolytope_le_wtPayment`, `wt_core_trichotomy`.
- Coincidence $p^{\mathrm{WT}} = p^{\mathrm{VCG}}$ and unrestricted dichotomy (line 148):
  `wtPayment_eq_vcgPayment_iff`, `convex_unrestrictedTypeSpace`, `unrestricted_core_dichotomy`,
  `unrestrictedTypeSpace_core_dichotomy`.
- Section 6.1 footnote on zero-VCG box core segment (line 471):
  `wtSegment_mem_corePolytope_and_attainable_of_boxCore`,
  `wtSegment_mem_corePolytope_and_attainable_of_eq_boxCore`.

## Formalization Notes

None for the trichotomy, unrestricted dichotomy, and box-core segment results in this module.
-/

public section

namespace Papers.arxiv_2505_13680

open Function

section TrichotomyAndBoxCore

variable {N M : Type*} [Fintype N] [DecidableEq N] [DecidableEq M]

private lemma mem_corePolytope_of_eqOn {B : N → Finset (Finset M)} {v : N → Finset M → ℝ}
    {S_star : N → Finset M} {p q : N → ℝ}
    (hp : p ∈ corePolytope B v S_star)
    (heq : ∀ i ∈ winningBidders S_star, q i = p i) :
    q ∈ corePolytope B v S_star := by
  rw [mem_corePolytope_iff] at hp ⊢
  refine ⟨fun C ↦ ?_, fun i hi ↦ ?_⟩
  · have hsum : ∑ i ∈ winningBidders S_star \ C, q i = ∑ i ∈ winningBidders S_star \ C, p i :=
      Finset.sum_congr rfl fun i hi ↦ heq i (Finset.mem_sdiff.mp hi).1
    rw [hsum]
    exact hp.1 C
  · rw [heq i hi]
    exact hp.2 i hi

/-- Complete characterization of all incentive-compatible core-selecting combinatorial auctions at a
profile $\vec{v} \in \bTheta$ on a convex type space $\bTheta$ when
$\vec{p}^{\mathrm{WT}}(\vec{v}) \in \mathsf{Core}(\vec{v})$ (Section 1.1, line 62; Theorem 3.1):
a winning-bidder price vector $\vec{p} \in \mathbb{R}^W$ is attained by some efficient,
incentive-compatible, individually rational core-selecting mechanism on $\bTheta$ if and only if
$\vec{p} \in \mathsf{Core}(\vec{v})$ and $p_i \le p_i^{\mathrm{WT}}(\vec{v})$ for all winners
$i \in W$. -/
theorem ic_core_selecting_price_iff_mem_corePolytope_le_wtPayment
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)} (hΘ : Convex ℝ Θ)
    (hΘ_nn : ∀ w ∈ Θ, IsNonnegValuationMap w)
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {v : N → Finset M → ℝ} (hv : v ∈ Θ)
    (p : N → ℝ) :
    (∃ p_rule : (N → Finset M → ℝ) → N → ℝ,
      IsIncentiveCompatibleOn Θ S_rule p_rule ∧
      IsIndividuallyRationalOn Θ S_rule p_rule ∧
      p_rule v ∈ corePolytope B v (S_rule v) ∧
      ∀ i ∈ winningBidders (S_rule v), p_rule v i = p i) ↔
      p ∈ corePolytope B v (S_rule v) ∧
      ∀ i ∈ winningBidders (S_rule v), p i ≤ wtPayment B Θ v (S_rule v) i := by
  constructor
  · rintro ⟨p_rule, hIC, hIR, hcore, heq⟩
    refine ⟨mem_corePolytope_of_eqOn hcore (fun i hi ↦ (heq i hi).symm), fun i hi ↦ ?_⟩
    rw [← heq i hi]
    exact payment_le_wtPayment_of_isIncentiveCompatibleOn hΘ
      (fun w _ ↦ hEff w) hIC hIR hv i
  · rintro ⟨hp_core, hp_le⟩
    let W := winningBidders (S_rule v)
    let ε : N → ℝ := fun i ↦ if i ∈ W then wtPayment B Θ v (S_rule v) i - p i else 0
    have hε_nn : ∀ i ∈ W ∩ W, 0 ≤ ε i := by
      intro i hi
      have hiW : i ∈ W := (Finset.mem_inter.mp hi).1
      dsimp [ε]
      simp only [hiW, ↓reduceIte]
      exact sub_nonneg.mpr (hp_le i hiW)
    have hpert_eq : ∀ i ∈ W, perturbedWTPayment B Θ v (S_rule v) W ε i = p i := by
      intro i hi
      rw [perturbedWTPayment_of_mem (Finset.mem_inter.mpr ⟨hi, hi⟩)]
      dsimp [ε]
      simp only [hi, ↓reduceIte]
      ring
    have hpert_core : perturbedWTPayment B Θ v (S_rule v) W ε ∈ corePolytope B v (S_rule v) :=
      mem_corePolytope_of_eqOn hp_core hpert_eq
    obtain ⟨t, ht, _, heq_t⟩ :=
      exists_interpolatedGrovesPayment_eq_of_mem_corePolytope rfl hε_nn hpert_core
    refine ⟨interpolatedGrovesPayment B Θ S_rule t,
      (isIncentiveCompatible_interpolatedGrovesPayment Θ hEff t).isIncentiveCompatibleOn Θ,
      isIndividuallyRationalOn_interpolatedGrovesPayment h0 hΘ_nn hEff ht,
      ?_, fun i hi ↦ (heq_t i).trans (hpert_eq i hi)⟩
    exact mem_corePolytope_of_eqOn hpert_core (fun i _ ↦ heq_t i)

/-- Three-way impossibility/uniqueness/continuum trichotomy for incentive-compatible core selection
on a convex type space $\bTheta$ (Section 1.1, line 62; Theorem 3.1): either
1. $\vec{p}^{\mathrm{WT}}(\vec{v}) \notin \mathsf{Core}(\vec{v})$, in which case no efficient, IC,
   IR core-selecting auction exists at $\vec{v}$;
2. $\vec{p}^{\mathrm{WT}}(\vec{v}) \in \mathsf{Core}(\vec{v})$ is the unique winner price vector
   attainable by an efficient, IC, IR core-selecting auction at $\vec{v}$; or
3. $\vec{p}^{\mathrm{WT}}(\vec{v}) \in \mathsf{Core}(\vec{v})$ and there are infinitely many
   attainable winner price vectors (including $\vec{p}^{\mathrm{WT}}(\vec{v})|_W$). -/
theorem wt_core_trichotomy
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)} (hΘ : Convex ℝ Θ)
    (hΘ_nn : ∀ w ∈ Θ, IsNonnegValuationMap w)
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {v : N → Finset M → ℝ} (hv : v ∈ Θ) :
    let W := winningBidders (S_rule v)
    let Attainable : Set (W → ℝ) :=
      {pW | ∃ p_rule : (N → Finset M → ℝ) → N → ℝ,
        IsIncentiveCompatibleOn Θ S_rule p_rule ∧
        IsIndividuallyRationalOn Θ S_rule p_rule ∧
        p_rule v ∈ corePolytope B v (S_rule v) ∧
        ∀ i : W, pW i = p_rule v i.1}
    (wtPayment B Θ v (S_rule v) ∉ corePolytope B v (S_rule v) ∧ Attainable = ∅) ∨
    (wtPayment B Θ v (S_rule v) ∈ corePolytope B v (S_rule v) ∧
      Attainable = {fun i : W ↦ wtPayment B Θ v (S_rule v) i.1}) ∨
    (wtPayment B Θ v (S_rule v) ∈ corePolytope B v (S_rule v) ∧
      (fun i : W ↦ wtPayment B Θ v (S_rule v) i.1) ∈ Attainable ∧ Attainable.Infinite) := by
  intro W Attainable
  have hbdd : ∀ i ∈ W,
      BddBelow ((fun v_tilde ↦ efficientWelfare B (Function.update v i v_tilde)) ''
        projectedTypeSpace Θ v i) := by
    intro i _
    exact bddBelow_wtPivot_image_of_nonneg h0 fun v_tilde hv_tilde S _ ↦ by
      simpa only [update_self] using
        (isNonnegValuationMap_iff.mp (hΘ_nn _ (mem_projectedTypeSpace_iff.mp hv_tilde)) i).nonneg S
  by_cases hcore : wtPayment B Θ v (S_rule v) ∈ corePolytope B v (S_rule v)
  · have hwt_mem : (fun i : W ↦ wtPayment B Θ v (S_rule v) i.1) ∈ Attainable := by
      have hchar := (ic_core_selecting_price_iff_mem_corePolytope_le_wtPayment
        h0 hΘ hΘ_nn hEff hv (wtPayment B Θ v (S_rule v))).mpr ⟨hcore, fun _ _ ↦ le_rfl⟩
      obtain ⟨p_rule, hIC, hIR, hpc, heq⟩ := hchar
      exact ⟨p_rule, hIC, hIR, hpc, fun i ↦ (heq i.1 i.2).symm⟩
    by_cases huniq : ∀ pW ∈ Attainable, pW = fun i : W ↦ wtPayment B Θ v (S_rule v) i.1
    · refine Or.inr (Or.inl ⟨hcore, ?_⟩)
      ext pW
      exact ⟨fun hp ↦ huniq pW hp, fun hp ↦ by subst hp; exact hwt_mem⟩
    · refine Or.inr (Or.inr ⟨hcore, hwt_mem, ?_⟩)
      push Not at huniq
      obtain ⟨pW, hpW, hne⟩ := huniq
      obtain ⟨p_rule, hIC, hIR, hcore_p, heq_p⟩ := hpW
      have hp_le : ∀ i ∈ W, p_rule v i ≤ wtPayment B Θ v (S_rule v) i := fun i _ ↦
        payment_le_wtPayment_of_isIncentiveCompatibleOn hΘ (fun w _ ↦ hEff w) hIC hIR hv i
      have hex : ∃ i₀ : W, p_rule v i₀.1 < wtPayment B Θ v (S_rule v) i₀.1 := by
        by_contra hall
        push Not at hall
        apply hne
        ext i
        rw [heq_p i]
        exact le_antisymm (hp_le i.1 i.2) (hall i)
      obtain ⟨i₀, hi₀⟩ := hex
      let seg : ℝ → W → ℝ := fun t i ↦
        (1 - t) * p_rule v i.1 + t * wtPayment B Θ v (S_rule v) i.1
      have hseg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, seg t ∈ Attainable := by
        intro t ht
        let p_t : N → ℝ := (1 - t) • p_rule v + t • wtPayment B Θ v (S_rule v)
        have hp_t_core : p_t ∈ corePolytope B v (S_rule v) :=
          convex_corePolytope B v (S_rule v) hcore_p hcore
            (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
        have hp_t_le : ∀ i ∈ W, p_t i ≤ wtPayment B Θ v (S_rule v) i := by
          intro i hi
          have h1 := mul_le_mul_of_nonneg_left (hp_le i hi) (sub_nonneg.mpr ht.2)
          change (1 - t) * p_rule v i + t * wtPayment B Θ v (S_rule v) i ≤
            wtPayment B Θ v (S_rule v) i
          linarith
        obtain ⟨q_rule, hqIC, hqIR, hq_core, hq_eq⟩ :=
          (ic_core_selecting_price_iff_mem_corePolytope_le_wtPayment
            h0 hΘ hΘ_nn hEff hv p_t).mpr ⟨hp_t_core, hp_t_le⟩
        refine ⟨q_rule, hqIC, hqIR, hq_core, fun i ↦ ?_⟩
        rw [hq_eq i.1 i.2]
        rfl
      have hseg_inj : Set.InjOn seg (Set.Icc (0 : ℝ) 1) := by
        intro s _ t _ hst
        have hval := congr_fun hst i₀
        dsimp [seg] at hval
        have hdiff : (t - s) * (wtPayment B Θ v (S_rule v) i₀.1 - p_rule v i₀.1) = 0 := by
          linarith
        rcases mul_eq_zero.mp hdiff with hts | hzero
        · linarith
        · linarith
      exact ((Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).image hseg_inj).mono
        (Set.image_subset_iff.mpr hseg_mem)
  · refine Or.inl ⟨hcore, ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro pW ⟨p_rule, hIC, hIR, hcore_p, _⟩
    exact not_exists_isIncentiveCompatibleOn_mem_corePolytope hΘ hv (hEff v) hbdd hcore
      ⟨S_rule, p_rule, fun w _ ↦ hEff w, rfl, hIC, hIR, hcore_p⟩

omit [DecidableEq M] in
/-- Equivalence between equality of WT and VCG payments for bidder $i$ and equality of their
pivots:
$p_i^{\mathrm{WT}}(\vec{v}) = p_i^{\mathrm{VCG}}(\vec{v})$ if and only if
$\inf_{\widetilde{v}_i \in \Theta_i(\vec{v}_{-i})} w(\widetilde{v}_i, \vec{v}_{-i}) =
w(0, \vec{v}_{-i})$. -/
theorem wtPayment_eq_vcgPayment_iff {B : N → Finset (Finset M)}
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ}
    {S_star : N → Finset M} {i : N} :
    wtPayment B Θ v S_star i = vcgPayment B v S_star i ↔
      wtPivot B Θ v i = efficientWelfare B (zeroBidderValuations i v) := by
  simp only [wtPayment_def, vcgPayment_def, sub_left_inj]

omit [Fintype N] [DecidableEq N] [DecidableEq M] in
/-- The unrestricted type space `unrestrictedTypeSpace N M` is convex. -/
theorem convex_unrestrictedTypeSpace :
    Convex ℝ (unrestrictedTypeSpace N M) := by
  intro x hx y hy a b ha hb _
  rw [mem_unrestrictedTypeSpace_iff, isNonnegValuationMap_iff] at hx hy ⊢
  intro i
  rw [isNonnegValuation_iff]
  refine ⟨?_, fun S ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (hx i).empty, (hy i).empty, mul_zero,
      add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha ((hx i).nonneg S)) (mul_nonneg hb ((hy i).nonneg S))

/-- Recovery of the Othman–Sandholm (2010) and Goeree–Lien (2016) dichotomy when
$p_i^{\mathrm{WT}}(\vec{v}) = p_i^{\mathrm{VCG}}(\vec{v})$ for all bidders: on a convex type space
$\bTheta$, either
(i) $\vec{p}^{\mathrm{VCG}}(\vec{v}) \notin \mathsf{Core}(\vec{v})$, in which case no
combinatorial auction that is efficient, incentive compatible, and individually rational on
$\bTheta$ selects prices in $\mathsf{Core}(\vec{v})$ at $\vec{v}$, or
(ii) $\vec{p}^{\mathrm{VCG}}(\vec{v}) \in \mathsf{Core}(\vec{v})$, in which case every
combinatorial auction that is efficient, incentive compatible, and individually rational on
$\bTheta$ and selects prices in $\mathsf{Core}(\vec{v})$ at $\vec{v}$ coincides with
$\vec{p}^{\mathrm{VCG}}(\vec{v})$ on $W$. -/
theorem unrestricted_core_dichotomy
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)} (hΘ : Convex ℝ Θ)
    {v : N → Finset M → ℝ} (hv : v ∈ Θ) {S_star : N → Finset M}
    (hcoincide : ∀ i : N, wtPayment B Θ v S_star i = vcgPayment B v S_star i) :
    (vcgPayment B v S_star ∉ corePolytope B v S_star ∧
      ¬ ∃ (S_rule : (N → Finset M → ℝ) → N → Finset M)
          (p_rule : (N → Finset M → ℝ) → N → ℝ),
        (∀ w ∈ Θ, IsEfficientAllocation B w (S_rule w)) ∧
        S_rule v = S_star ∧
        IsIncentiveCompatibleOn Θ S_rule p_rule ∧
        IsIndividuallyRationalOn Θ S_rule p_rule ∧
        p_rule v ∈ corePolytope B v S_star) ∨
    (vcgPayment B v S_star ∈ corePolytope B v S_star ∧
      ∀ (S_rule : (N → Finset M → ℝ) → N → Finset M)
        (p_rule : (N → Finset M → ℝ) → N → ℝ),
        (∀ w ∈ Θ, IsEfficientAllocation B w (S_rule w)) →
        S_rule v = S_star →
        IsIncentiveCompatibleOn Θ S_rule p_rule →
        IsIndividuallyRationalOn Θ S_rule p_rule →
        p_rule v ∈ corePolytope B v S_star →
        ∀ i ∈ winningBidders S_star, p_rule v i = vcgPayment B v S_star i) := by
  by_cases hmem : vcgPayment B v S_star ∈ corePolytope B v S_star
  · refine Or.inr ⟨hmem, fun S_rule p_rule hEff hSv hIC hIR hcore i hi ↦ ?_⟩
    have hge := vcgPayment_le_of_mem_corePolytope hcore hi
    have hle := payment_le_wtPayment_of_isIncentiveCompatibleOn hΘ hEff hIC hIR hv i
    rw [hSv, hcoincide i] at hle
    exact le_antisymm hle hge
  · refine Or.inl ⟨hmem, ?_⟩
    rintro ⟨S_rule, p_rule, hEff, hSv, hIC, hIR, hcore⟩
    apply hmem
    rw [mem_corePolytope_iff]
    refine ⟨fun C ↦ ((mem_corePolytope_iff.mp hcore).1 C).trans ?_, fun i hi ↦ ?_⟩
    · refine Finset.sum_le_sum fun i hi ↦ ?_
      have hle := payment_le_wtPayment_of_isIncentiveCompatibleOn hΘ hEff hIC hIR hv i
      rw [hSv, hcoincide i] at hle
      exact hle
    · have hir := (mem_corePolytope_iff.mp hcore).2 i hi
      have hge := vcgPayment_le_of_mem_corePolytope hcore hi
      linarith

/-- Direct recovery of the Othman–Sandholm (2010) and Goeree–Lien (2016) dichotomy on the
unrestricted type space $\bTheta = \bigtimes_{i \in N} \mathbb{R}_{\ge 0}^{2^M}$:
either $\vec{p}^{\mathrm{VCG}}(\vec{v}) \notin \mathsf{Core}(\vec{v})$ (no efficient, IC, IR
core-selecting CA exists on `unrestrictedTypeSpace N M`), or
$\vec{p}^{\mathrm{VCG}}(\vec{v}) \in \mathsf{Core}(\vec{v})$ and every efficient, IC, IR
core-selecting CA coincides with $\vec{p}^{\mathrm{VCG}}(\vec{v})$ on $W$. -/
theorem unrestrictedTypeSpace_core_dichotomy
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {v : N → Finset M → ℝ} (hv : v ∈ unrestrictedTypeSpace N M)
    (S_star : N → Finset M) :
    (vcgPayment B v S_star ∉ corePolytope B v S_star ∧
      ¬ ∃ (S_rule : (N → Finset M → ℝ) → N → Finset M)
          (p_rule : (N → Finset M → ℝ) → N → ℝ),
        (∀ w ∈ unrestrictedTypeSpace N M, IsEfficientAllocation B w (S_rule w)) ∧
        S_rule v = S_star ∧
        IsIncentiveCompatibleOn (unrestrictedTypeSpace N M) S_rule p_rule ∧
        IsIndividuallyRationalOn (unrestrictedTypeSpace N M) S_rule p_rule ∧
        p_rule v ∈ corePolytope B v S_star) ∨
    (vcgPayment B v S_star ∈ corePolytope B v S_star ∧
      ∀ (S_rule : (N → Finset M → ℝ) → N → Finset M)
        (p_rule : (N → Finset M → ℝ) → N → ℝ),
        (∀ w ∈ unrestrictedTypeSpace N M, IsEfficientAllocation B w (S_rule w)) →
        S_rule v = S_star →
        IsIncentiveCompatibleOn (unrestrictedTypeSpace N M) S_rule p_rule →
        IsIndividuallyRationalOn (unrestrictedTypeSpace N M) S_rule p_rule →
        p_rule v ∈ corePolytope B v S_star →
        ∀ i ∈ winningBidders S_star, p_rule v i = vcgPayment B v S_star i) :=
  unrestricted_core_dichotomy convex_unrestrictedTypeSpace hv fun i ↦
    wtPayment_unrestrictedTypeSpace h0 hv S_star i

/-- Section 6.1 box-core line segment theorem (`arxiv.tex`, line 471 footnote): when the zero
price vector $\vec{0}$ lies in $\mathsf{Core}(\vec{v})$ (so vanilla VCG and every vanilla
minimum-revenue core rule yield zero revenue, $\vec{p}^{\mathrm{VCG}} = \vec{0}$ on $W$) and
$0 \le p_i^{\mathrm{WT}}(\vec{v}) \le v_i(S_i^*)$ for all $i \in W$, every point
$t \cdot \vec{p}^{\mathrm{WT}}(\vec{v})$ ($t \in [0, 1]$) on the line segment connecting $\vec{0}$
to $\vec{p}^{\mathrm{WT}}(\vec{v})$ lies in $\mathsf{Core}(\vec{v})$ and is attained on $W$ by
an efficient, incentive-compatible, individually rational interpolated Groves mechanism. Moreover,
if $p_{i_0}^{\mathrm{WT}}(\vec{v}) > 0$ for some winner $i_0 \in W$, this segment yields
infinitely many distinct IC core-selecting winner price vectors. -/
theorem wtSegment_mem_corePolytope_and_attainable_of_boxCore
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)} (hΘ_nn : ∀ w ∈ Θ, IsNonnegValuationMap w)
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {v : N → Finset M → ℝ}
    (hzero_core : (0 : N → ℝ) ∈ corePolytope B v (S_rule v))
    (hwt_box : ∀ i ∈ winningBidders (S_rule v),
      0 ≤ wtPayment B Θ v (S_rule v) i ∧ wtPayment B Θ v (S_rule v) i ≤ v i (S_rule v i)) :
    (∀ i ∈ winningBidders (S_rule v), vcgPayment B v (S_rule v) i = 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      (t • wtPayment B Θ v (S_rule v)) ∈ corePolytope B v (S_rule v) ∧
      ∃ r : N → ℝ,
        (∀ i : N, r i ∈ Set.Icc (0 : ℝ) 1) ∧
        IsIncentiveCompatible S_rule (interpolatedGrovesPayment B Θ S_rule r) ∧
        IsIndividuallyRationalOn Θ S_rule (interpolatedGrovesPayment B Θ S_rule r) ∧
        ∀ i ∈ winningBidders (S_rule v),
          interpolatedGrovesPayment B Θ S_rule r v i = t * wtPayment B Θ v (S_rule v) i) ∧
    ((∃ i₀ ∈ winningBidders (S_rule v), 0 < wtPayment B Θ v (S_rule v) i₀) →
      {pW : winningBidders (S_rule v) → ℝ |
        ∃ t ∈ Set.Icc (0 : ℝ) 1, pW = fun i ↦ t * wtPayment B Θ v (S_rule v) i.1}.Infinite) := by
  have hvcg0 : ∀ i ∈ winningBidders (S_rule v), vcgPayment B v (S_rule v) i = 0 := fun i hi ↦
    le_antisymm (vcgPayment_le_of_mem_corePolytope hzero_core hi)
      (vcgPayment_nonneg v (hEff v).mem_feasibleAllocations i)
  refine ⟨hvcg0, fun t ht ↦ ?_, ?_⟩
  · have hseg_core : t • wtPayment B Θ v (S_rule v) ∈ corePolytope B v (S_rule v) := by
      refine mem_corePolytope_of_le_of_le_valuation hzero_core (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg ht.1 (hwt_box i hi).1
      · simp only [Pi.smul_apply, smul_eq_mul]
        calc t * wtPayment B Θ v (S_rule v) i
            ≤ 1 * wtPayment B Θ v (S_rule v) i :=
              mul_le_mul_of_nonneg_right ht.2 (hwt_box i hi).1
          _ = wtPayment B Θ v (S_rule v) i := one_mul _
          _ ≤ v i (S_rule v i) := (hwt_box i hi).2
    refine ⟨hseg_core, fun _ ↦ 1 - t, fun _ ↦ ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩,
      isIncentiveCompatible_interpolatedGrovesPayment Θ hEff (fun _ ↦ 1 - t),
      isIndividuallyRationalOn_interpolatedGrovesPayment h0 hΘ_nn hEff
        (fun _ ↦ ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩),
      fun i hi ↦ ?_⟩
    rw [interpolatedGrovesPayment_eq, hvcg0 i hi, sub_zero]
    ring
  · rintro ⟨i₀, hi₀, hpos⟩
    let φ : ℝ → winningBidders (S_rule v) → ℝ :=
      fun t i ↦ t * wtPayment B Θ v (S_rule v) i.1
    have hφ_inj : Set.InjOn φ (Set.Icc (0 : ℝ) 1) := by
      intro s _ t _ hst
      have hval := congr_fun hst ⟨i₀, hi₀⟩
      dsimp [φ] at hval
      exact mul_right_cancel₀ (ne_of_gt hpos) hval
    have himg : {pW : winningBidders (S_rule v) → ℝ |
        ∃ t ∈ Set.Icc (0 : ℝ) 1, pW = fun i ↦ t * wtPayment B Θ v (S_rule v) i.1} =
        φ '' Set.Icc (0 : ℝ) 1 := by
      ext pW
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩⟩
    rw [himg]
    exact (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).image hφ_inj

/-- Full-box specialization of Section 6.1 footnote (`arxiv.tex`, line 471): when
$\mathsf{Core}(\vec{v})$ equals the box $\prod_{i \in W} [0, v_i(S_i^*)]$, $W$ is nonempty, and
$\vec{p}^{\mathrm{WT}}(\vec{v})$ lies in the open box interior on $W$
($0 < p_i^{\mathrm{WT}}(\vec{v}) < v_i(S_i^*)$), VCG and vanilla MRC both yield zero revenue on $W$
while the entire segment $t \cdot \vec{p}^{\mathrm{WT}}(\vec{v})$ ($t \in [0, 1]$) gives infinitely
many IC core-selecting winner price vectors. -/
theorem wtSegment_mem_corePolytope_and_attainable_of_eq_boxCore
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)} (hΘ_nn : ∀ w ∈ Θ, IsNonnegValuationMap w)
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {v : N → Finset M → ℝ} (hv : v ∈ Θ)
    (hW_ne : (winningBidders (S_rule v)).Nonempty)
    (hbox : corePolytope B v (S_rule v) =
      {p | ∀ i ∈ winningBidders (S_rule v), 0 ≤ p i ∧ p i ≤ v i (S_rule v i)})
    (hwt_int : ∀ i ∈ winningBidders (S_rule v),
      0 < wtPayment B Θ v (S_rule v) i ∧ wtPayment B Θ v (S_rule v) i < v i (S_rule v i)) :
    (∀ i ∈ winningBidders (S_rule v), vcgPayment B v (S_rule v) i = 0) ∧
    (∀ p ∈ minRevenueCore B v (S_rule v), winnerRevenue (S_rule v) p = 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      (t • wtPayment B Θ v (S_rule v)) ∈ corePolytope B v (S_rule v) ∧
      ∃ r : N → ℝ,
        (∀ i : N, r i ∈ Set.Icc (0 : ℝ) 1) ∧
        IsIncentiveCompatible S_rule (interpolatedGrovesPayment B Θ S_rule r) ∧
        IsIndividuallyRationalOn Θ S_rule (interpolatedGrovesPayment B Θ S_rule r) ∧
        ∀ i ∈ winningBidders (S_rule v),
          interpolatedGrovesPayment B Θ S_rule r v i = t * wtPayment B Θ v (S_rule v) i) ∧
    {pW : winningBidders (S_rule v) → ℝ |
      ∃ t ∈ Set.Icc (0 : ℝ) 1, pW = fun i ↦ t * wtPayment B Θ v (S_rule v) i.1}.Infinite := by
  have hv_nn : ∀ i ∈ winningBidders (S_rule v), 0 ≤ v i (S_rule v i) :=
    fun i _ ↦ (isNonnegValuationMap_iff.mp (hΘ_nn v hv) i).nonneg (S_rule v i)
  have hzero_core : (0 : N → ℝ) ∈ corePolytope B v (S_rule v) := by
    rw [hbox]
    intro i hi
    exact ⟨le_rfl, hv_nn i hi⟩
  have hwt_box : ∀ i ∈ winningBidders (S_rule v),
      0 ≤ wtPayment B Θ v (S_rule v) i ∧ wtPayment B Θ v (S_rule v) i ≤ v i (S_rule v i) :=
    fun i hi ↦ ⟨le_of_lt (hwt_int i hi).1, le_of_lt (hwt_int i hi).2⟩
  obtain ⟨hvcg0, hseg, hinf⟩ :=
    wtSegment_mem_corePolytope_and_attainable_of_boxCore h0 hΘ_nn hEff hzero_core hwt_box
  have hmrc0 : ∀ p ∈ minRevenueCore B v (S_rule v), winnerRevenue (S_rule v) p = 0 := by
    intro p hp
    rw [mem_minRevenueCore_iff] at hp
    have hle : winnerRevenue (S_rule v) p ≤ winnerRevenue (S_rule v) 0 := hp.2 0 hzero_core
    have hge : 0 ≤ winnerRevenue (S_rule v) p := by
      rw [winnerRevenue_def]
      exact Finset.sum_nonneg fun i hi ↦
        nonneg_of_mem_corePolytope (hEff v).mem_feasibleAllocations hp.1 hi
    have hzero_rev : winnerRevenue (S_rule v) (0 : N → ℝ) = 0 := by
      rw [winnerRevenue_def]
      exact Finset.sum_eq_zero fun _ _ ↦ rfl
    rw [hzero_rev] at hle
    exact le_antisymm hle hge
  obtain ⟨i₀, hi₀⟩ := hW_ne
  exact ⟨hvcg0, hmrc0, hseg, hinf ⟨i₀, hi₀, (hwt_int i₀ hi₀).1⟩⟩

end TrichotomyAndBoxCore

end Papers.arxiv_2505_13680
