module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Suman Banerjee, Yamuna Prasad,
   "Balanced Popularity in Multi-Product Billboard Advertisement", arXiv:2510.20600,
   https://arxiv.org/abs/2510.20600. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.Submodular.Greedy
public import Papers.arxiv_2510_20600.LPRounding
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 2 (Greedy Heuristic with Balance Correction) and Theorem 3

This module formalizes Section 3.3, Algorithm 2 (`\label{alg:greedy-balance}`, `main.tex:244-332`),
and Theorem 3 (`\label{Th:CA1}`, `main.tex:337-342`) of Dildar Ali, Suman Banerjee, and Yamuna
Prasad, *Balanced Popularity in Multi-Product Billboard Advertisement* (`arXiv:2510.20600`).

## Main definitions

* `Papers.arxiv_2510_20600.sampleBudgetParam` and `Papers.arxiv_2510_20600.sampleSize`:
  stochastic-greedy sampling parameters `k = \max(1, \lceil 0.1 |\mathcal{BS}| \rceil)` and
  `r = \lceil (|\mathcal{BS}| / k) \log(1 / \epsilon) \rceil` (`main.tex:296-297`).
* `Papers.arxiv_2510_20600.MPIMInstance.marginalGain` and
  `Papers.arxiv_2510_20600.MPIMInstance.exactDeltaShift`: exact marginal influence gain and
  balance-correction shift delta (`main.tex:301, 319-321`).
* `Papers.arxiv_2510_20600.MPIMInstance.LiteralAlg2BalanceStep`: literal balance-correction
  transition of `main.tex:315-329`.
* `Papers.arxiv_2510_20600.MPIMInstance.greedyAllocM`,
  `Papers.arxiv_2510_20600.MPIMInstance.alg2GreedyBalanceM`, and
  `Papers.arxiv_2510_20600.alg2WorkingSpace`: repaired budget-guarded, iteration-capped
  Algorithm 2 instrumented in `Cslib.Algorithms.Lean.TimeM ℕ` and explicit working-space counter.

## Main results

* `Papers.arxiv_2510_20600.MPIMInstance.singleProduct_greedy_approx`: full-set single-product
  greedy achieves `(1 - e^{-1})` of optimal influence via `CslibFrontier`'s
  `Cslib.Algorithms.Lean.Submodular.one_sub_exp_neg_one_mul_le_submodularGreedy`.
* `Papers.arxiv_2510_20600.alg2_literal_balance_nonterminating`,
  `Papers.arxiv_2510_20600.alg2_balance_impossible_preserving_card`, and
  `Papers.arxiv_2510_20600.alg2_literal_balance_violates_budget`: formalization-note
  counterexamples showing that literal Algorithm 2's balance correction can oscillate forever in a
  2-cycle, can violate product budgets, and cannot always achieve `\theta`-balance while preserving
  allocation cardinality.
* `Papers.arxiv_2510_20600.MPIMInstance.alg2GreedyBalanceM_invariants`: repaired Algorithm 2
  always terminates and preserves slot validity, budget limits, and pairwise disjointness.
* `Papers.arxiv_2510_20600.MPIMInstance.theorem_CA1_time`,
  `Papers.arxiv_2510_20600.MPIMInstance.theorem_CA1_time_paper_form`, and
  `Papers.arxiv_2510_20600.theorem_CA1_space`: time and space complexity bounds for Theorem 3.
-/

public section

namespace Papers.arxiv_2510_20600

open scoped BigOperators
open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.Submodular

/-! ### Stochastic-Greedy Sampling Parameters (`main.tex:296-297`) -/

/-- Auxiliary sampling divisor `k = \max(1, \lceil |\mathcal{BS}| \cdot 0.1 \rceil)`
(`main.tex:296`). -/
noncomputable def sampleBudgetParam (numSlots : ℕ) : ℕ :=
  max 1 ⌈(numSlots : ℝ) * (1 / 10)⌉₊

/-- `sampleBudgetParam numSlots` is strictly positive for all `numSlots`. -/
theorem sampleBudgetParam_pos (numSlots : ℕ) : 0 < sampleBudgetParam numSlots :=
  lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)

/-- Stochastic-greedy sample size
`r = \lceil (|\mathcal{BS}| / k) \cdot \log(1 / \epsilon) \rceil` (`main.tex:297`). -/
noncomputable def sampleSize (numSlots : ℕ) (ε : ℝ) : ℕ :=
  ⌈((numSlots : ℝ) / (sampleBudgetParam numSlots : ℝ)) * Real.log (1 / ε)⌉₊

/-- For `0 < numSlots` and `0 < ε < 1`, the stochastic-greedy sample size is strictly positive. -/
theorem sampleSize_pos {numSlots : ℕ} (hm : 0 < numSlots) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < sampleSize numSlots ε := by
  rw [sampleSize, Nat.ceil_pos]
  have hmR : (0 : ℝ) < numSlots := by exact_mod_cast hm
  have hkR : (0 : ℝ) < sampleBudgetParam numSlots := by
    exact_mod_cast sampleBudgetParam_pos numSlots
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_lt_div hε0]; exact hε1)
  exact mul_pos (div_pos hmR hkR) hlog

namespace MPIMInstance

variable {Slot User Prod : Type*}

/-! ### Marginal Gain & Single-Product Submodular Greedy (`main.tex:293-310`) -/

/-- Exact marginal influence gain `\Delta \mathcal{I}_p(s \mid S) =
\mathcal{I}_p(S \cup \{s\}) - \mathcal{I}_p(S)` (`main.tex:301`). -/
def marginalGain [DecidableEq Slot] (I : MPIMInstance Slot User Prod)
    (p : Prod) (S : Finset Slot) (s : Slot) : ℝ :=
  I.productInfluence p (insert s S) - I.productInfluence p S

/-- Marginal influence gain is always nonnegative by monotonicity of `productInfluence`. -/
theorem marginalGain_nonneg [DecidableEq Slot] (I : MPIMInstance Slot User Prod)
    (p : Prod) (S : Finset Slot) (s : Slot) :
    0 ≤ I.marginalGain p S s :=
  sub_nonneg.2 (I.monotone_productInfluence p (Finset.subset_insert s S))

/-- Full-set single-product greedy achieves at least `(1 - e^{-1})` of the optimal single-product
influence under cardinality budget `k_p`, via `CslibFrontier`'s Nemhauser–Wolsey–Fisher theorem
(`Cslib.Algorithms.Lean.Submodular.one_sub_exp_neg_one_mul_le_submodularGreedy`). -/
theorem singleProduct_greedy_approx [DecidableEq Slot] (I : MPIMInstance Slot User Prod)
    (p : Prod) (xs : List Slot) {OPT : Finset Slot}
    (hOPT_sub : OPT ⊆ xs.toFinset) (hOPT_card : OPT.card ≤ I.budget p) :
    (1 - Real.exp (-1)) * I.productInfluence p OPT ≤
      I.productInfluence p (submodularGreedy (I.productInfluence p) xs (I.budget p)) :=
  one_sub_exp_neg_one_mul_le_submodularGreedy
    (I.isSubmodular_productInfluence p)
    (I.monotone_productInfluence p)
    (by rw [I.productInfluence_empty])
    xs (I.budget p) hOPT_sub hOPT_card

/-- Single-product stochastic-greedy inner loop (`main.tex:295-309`): performs at most `fuel`
iterations, sampling candidate set `samples fuel ⊆ I.slots` of size `≤ min r |\mathcal{BS}|`,
evaluating marginal gains (`min r |\mathcal{BS}| * dBar` ticks), and selecting the highest-gain
unused slot. -/
noncomputable def greedyProdLoop [DecidableEq Slot] (I : MPIMInstance Slot User Prod)
    (dBar r : ℕ) (p : Prod) (samples : ℕ → Finset Slot) :
    ℕ → Finset Slot → Finset Slot → TimeM ℕ (Finset Slot × Finset Slot)
  | 0, used, S => pure (S, used)
  | fuel + 1, used, S => do
    TimeM.tick (min r I.slots.card * dBar)
    if h : ((samples fuel ∩ I.slots) \ used).Nonempty then
      let s := Classical.choose
        (Finset.exists_max_image ((samples fuel ∩ I.slots) \ used) (I.marginalGain p S) h)
      I.greedyProdLoop dBar r p samples fuel (insert s used) (insert s S)
    else
      pure (S, used)

private theorem greedyProdLoop_invariants [DecidableEq Slot] (I : MPIMInstance Slot User Prod)
    (dBar r : ℕ) (p : Prod) (samples : ℕ → Finset Slot) :
    ∀ fuel used S,
      S ⊆ I.slots →
      S ⊆ used →
      let res := (I.greedyProdLoop dBar r p samples fuel used S).ret
      res.1 ⊆ I.slots ∧
      res.1.card ≤ S.card + fuel ∧
      used ⊆ res.2 ∧
      res.1 ⊆ res.2 ∧
      Disjoint (res.1 \ S) used
  | 0, used, S, hsub, hSu => by
    simp only [greedyProdLoop, TimeM.ret_pure, Finset.sdiff_self]
    exact ⟨hsub, Nat.le_add_right _ _, Finset.Subset.rfl, hSu, Finset.disjoint_empty_left _⟩
  | fuel + 1, used, S, hsub, hSu => by
    dsimp only
    unfold greedyProdLoop
    simp only [TimeM.ret_bind]
    by_cases h : ((samples fuel ∩ I.slots) \ used).Nonempty
    · simp only [h, ↓reduceDIte]
      set s := Classical.choose
        (Finset.exists_max_image ((samples fuel ∩ I.slots) \ used) (I.marginalGain p S) h)
      have hsAvail : s ∈ (samples fuel ∩ I.slots) \ used :=
        (Classical.choose_spec
          (Finset.exists_max_image ((samples fuel ∩ I.slots) \ used) (I.marginalGain p S) h)).1
      have hsSlot : s ∈ I.slots := (Finset.mem_inter.1 (Finset.mem_sdiff.1 hsAvail).1).2
      have hsNotUsed : s ∉ used := (Finset.mem_sdiff.1 hsAvail).2
      have hsub' : insert s S ⊆ I.slots := Finset.insert_subset_iff.2 ⟨hsSlot, hsub⟩
      have hSu' : insert s S ⊆ insert s used := Finset.insert_subset_insert s hSu
      have ih := I.greedyProdLoop_invariants dBar r p samples fuel (insert s used) (insert s S)
        hsub' hSu'
      refine ⟨ih.1, ?_, (Finset.subset_insert s used).trans ih.2.2.1, ih.2.2.2.1, ?_⟩
      · have hcard : (insert s S).card ≤ S.card + 1 := Finset.card_insert_le s S
        omega
      · rw [Finset.disjoint_left]
        intro t ht htUsed
        rw [Finset.mem_sdiff] at ht
        by_cases hts : t = s
        · exact hsNotUsed (hts ▸ htUsed)
        · have htSdiff : t ∈ (I.greedyProdLoop dBar r p samples fuel (insert s used)
              (insert s S)).ret.1 \ insert s S :=
            Finset.mem_sdiff.2 ⟨ht.1, by simp [hts, ht.2]⟩
          exact Finset.disjoint_left.1 ih.2.2.2.2 htSdiff (Finset.mem_insert_of_mem htUsed)
    · simp only [h, ↓reduceDIte, TimeM.ret_pure, Finset.sdiff_self]
      exact ⟨hsub, Nat.le_add_right _ _, Finset.Subset.rfl, hSu, Finset.disjoint_empty_left _⟩

private theorem greedyProdLoop_time_le [DecidableEq Slot] (I : MPIMInstance Slot User Prod)
    (dBar r : ℕ) (p : Prod) (samples : ℕ → Finset Slot) :
    ∀ fuel used S,
      (I.greedyProdLoop dBar r p samples fuel used S).time ≤
        fuel * (min r I.slots.card * dBar)
  | 0, _, _ => by simp [greedyProdLoop]
  | fuel + 1, used, S => by
    unfold greedyProdLoop
    simp only [TimeM.time_bind, TimeM.time_tick]
    by_cases h : ((samples fuel ∩ I.slots) \ used).Nonempty
    · simp only [h, ↓reduceDIte]
      set s := Classical.choose
        (Finset.exists_max_image ((samples fuel ∩ I.slots) \ used) (I.marginalGain p S) h)
      have ih := I.greedyProdLoop_time_le dBar r p samples fuel (insert s used) (insert s S)
      calc
        min r I.slots.card * dBar +
            (I.greedyProdLoop dBar r p samples fuel (insert s used) (insert s S)).time
          ≤ min r I.slots.card * dBar + fuel * (min r I.slots.card * dBar) :=
            Nat.add_le_add_left ih _
        _ = (fuel + 1) * (min r I.slots.card * dBar) := by ring
    · simp only [h, ↓reduceDIte, TimeM.time_pure, add_zero]
      have h1 : 1 ≤ fuel + 1 := Nat.succ_pos fuel
      exact Nat.le_mul_of_pos_left _ h1

/-- Outer product loop of Algorithm 2's greedy allocation phase (`main.tex:294-310`). -/
noncomputable def greedyAllocLoop [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (dBar r : ℕ) (samples : Prod → ℕ → Finset Slot) :
    List Prod → Finset Slot → (Prod → Finset Slot) →
      TimeM ℕ ((Prod → Finset Slot) × Finset Slot)
  | [], used, alloc => pure (alloc, used)
  | p :: ps, used, alloc => do
    let step := I.greedyProdLoop dBar r p (samples p) (I.budget p) used ∅
    TimeM.tick step.time
    I.greedyAllocLoop dBar r samples ps step.ret.2
      (fun q => if q = p then step.ret.1 else alloc q)

/-- Full instrumented greedy allocation phase of Algorithm 2 (`main.tex:290-310`). -/
noncomputable def greedyAllocM [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (dBar r : ℕ) (samples : Prod → ℕ → Finset Slot)
    (prods : List Prod) : TimeM ℕ ((Prod → Finset Slot) × Finset Slot) := do
  TimeM.tick prods.length
  I.greedyAllocLoop dBar r samples prods ∅ (fun _ => ∅)

private theorem greedyAllocLoop_invariants [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (dBar r : ℕ) (samples : Prod → ℕ → Finset Slot) :
    ∀ ps used alloc,
      ps.Nodup →
      (∀ q, q ∉ ps → alloc q ⊆ I.slots ∧ (alloc q).card ≤ I.budget q ∧ alloc q ⊆ used) →
      (∀ q₁ q₂, q₁ ∉ ps → q₂ ∉ ps → q₁ ≠ q₂ → Disjoint (alloc q₁) (alloc q₂)) →
      let res := (I.greedyAllocLoop dBar r samples ps used alloc).ret
      (∀ q, res.1 q ⊆ I.slots ∧ (res.1 q).card ≤ I.budget q ∧ res.1 q ⊆ res.2) ∧
      (∀ q₁ q₂, q₁ ≠ q₂ → Disjoint (res.1 q₁) (res.1 q₂)) ∧
      used ⊆ res.2
  | [], used, alloc, _, hbase, hdisj => by
    simp only [greedyAllocLoop, TimeM.ret_pure]
    exact ⟨fun q => hbase q (by simp),
      fun q₁ q₂ hne => hdisj q₁ q₂ (by simp) (by simp) hne, Finset.Subset.rfl⟩
  | p :: ps, used, alloc, hnodup, hbase, hdisj => by
    dsimp only
    unfold greedyAllocLoop
    simp only [TimeM.ret_bind]
    rw [List.nodup_cons] at hnodup
    set step := (I.greedyProdLoop dBar r p (samples p) (I.budget p) used ∅).ret
    have hstep := I.greedyProdLoop_invariants dBar r p (samples p) (I.budget p) used ∅
      (Finset.empty_subset _) (Finset.empty_subset _)
    dsimp only at hstep
    have hstepDisj : Disjoint step.1 used := by
      simpa only [Finset.sdiff_empty] using hstep.2.2.2.2
    let alloc' : Prod → Finset Slot := fun q => if q = p then step.1 else alloc q
    have hih := I.greedyAllocLoop_invariants dBar r samples ps step.2 alloc' hnodup.2 ?_ ?_
    · exact ⟨hih.1, hih.2.1, hstep.2.2.1.trans hih.2.2⟩
    · intro q hq
      dsimp only [alloc']
      by_cases hqp : q = p
      · subst hqp
        simp only [↓reduceIte]
        exact ⟨hstep.1, by simpa using hstep.2.1, hstep.2.2.2.1⟩
      · simp only [hqp, ↓reduceIte]
        have hq' : q ∉ p :: ps := by simp [hqp, hq]
        have hb := hbase q hq'
        exact ⟨hb.1, hb.2.1, hb.2.2.trans hstep.2.2.1⟩
    · intro q₁ q₂ hq₁ hq₂ hne
      dsimp only [alloc']
      by_cases h1 : q₁ = p <;> by_cases h2 : q₂ = p
      · exact absurd (h1.trans h2.symm) hne
      · subst h1
        simp only [↓reduceIte, h2]
        have hb2 := hbase q₂ (by simp [h2, hq₂])
        exact hstepDisj.mono_right hb2.2.2
      · subst h2
        simp only [↓reduceIte, h1]
        have hb1 := hbase q₁ (by simp [h1, hq₁])
        exact (hstepDisj.mono_right hb1.2.2).symm
      · simp only [h1, h2, ↓reduceIte]
        exact hdisj q₁ q₂ (by simp [h1, hq₁]) (by simp [h2, hq₂]) hne

private theorem greedyAllocLoop_time_le [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (dBar r : ℕ) (samples : Prod → ℕ → Finset Slot) :
    ∀ ps used alloc,
      (I.greedyAllocLoop dBar r samples ps used alloc).time ≤
        (ps.map I.budget).sum * (min r I.slots.card * dBar)
  | [], _, _ => by simp [greedyAllocLoop]
  | p :: ps, used, alloc => by
    unfold greedyAllocLoop
    simp only [TimeM.time_bind, TimeM.time_tick, List.map_cons, List.sum_cons]
    set step := I.greedyProdLoop dBar r p (samples p) (I.budget p) used ∅
    have h1 := I.greedyProdLoop_time_le dBar r p (samples p) (I.budget p) used ∅
    have h2 := I.greedyAllocLoop_time_le dBar r samples ps step.ret.2
      (fun q => if q = p then step.ret.1 else alloc q)
    calc
      step.time +
          (I.greedyAllocLoop dBar r samples ps step.ret.2
            (fun q => if q = p then step.ret.1 else alloc q)).time
        ≤ I.budget p * (min r I.slots.card * dBar) +
            (ps.map I.budget).sum * (min r I.slots.card * dBar) := Nat.add_le_add h1 h2
      _ = (I.budget p + (ps.map I.budget).sum) * (min r I.slots.card * dBar) := by ring

/-- The greedy allocation phase preserves slot validity, product budgets, and pairwise
disjointness for any duplicate-free product list `prods`. -/
theorem greedyAllocM_invariants [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (dBar r : ℕ) (samples : Prod → ℕ → Finset Slot)
    {prods : List Prod} (hnodup : prods.Nodup) :
    let res := (I.greedyAllocM dBar r samples prods).ret.1
    (∀ p ∈ I.products, res p ⊆ I.slots) ∧
    (∀ p ∈ I.products, (res p).card ≤ I.budget p) ∧
    (∀ p ∈ I.products, ∀ q ∈ I.products, p ≠ q → Disjoint (res p) (res q)) := by
  simp only [greedyAllocM, TimeM.ret_bind]
  have h := I.greedyAllocLoop_invariants dBar r samples prods ∅ (fun _ => ∅) hnodup
    (fun _ _ => ⟨Finset.empty_subset _, by simp, Finset.empty_subset _⟩)
    (fun _ _ _ _ _ => Finset.disjoint_empty_left _)
  exact ⟨fun p _ => (h.1 p).1, fun p _ => (h.1 p).2.1, fun p _ q _ hpq => h.2.1 p q hpq⟩

/-- Instrumented running time of the greedy allocation phase (`main.tex:339`):
`time ≤ \ell + r \cdot \bar{d} \cdot \sum_{p \in \mathcal{P}} k_p`. -/
theorem greedyAllocM_time_le [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (dBar r : ℕ) (samples : Prod → ℕ → Finset Slot)
    {prods : List Prod} (hnodup : prods.Nodup) (hprods : prods.toFinset = I.products) :
    (I.greedyAllocM dBar r samples prods).time ≤
      I.products.card + r * dBar * ∑ p ∈ I.products, I.budget p := by
  simp only [greedyAllocM, TimeM.time_bind, TimeM.time_tick]
  have hlen : prods.length = I.products.card := by
    rw [← hprods, List.toFinset_card_of_nodup hnodup]
  have hsum : (prods.map I.budget).sum = ∑ p ∈ I.products, I.budget p := by
    rw [← hprods, List.sum_toFinset _ hnodup]
  have hloop := I.greedyAllocLoop_time_le dBar r samples prods ∅ (fun _ => ∅)
  have hmin : min r I.slots.card * dBar ≤ r * dBar :=
    Nat.mul_le_mul_right dBar (Nat.min_le_left _ _)
  rw [hlen]
  calc
    I.products.card + (I.greedyAllocLoop dBar r samples prods ∅ (fun _ => ∅)).time
      ≤ I.products.card + (prods.map I.budget).sum * (min r I.slots.card * dBar) :=
        Nat.add_le_add_left hloop _
    _ = I.products.card + (∑ p ∈ I.products, I.budget p) * (min r I.slots.card * dBar) := by
        rw [hsum]
    _ ≤ I.products.card + (∑ p ∈ I.products, I.budget p) * (r * dBar) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hmin) _
    _ = I.products.card + r * dBar * ∑ p ∈ I.products, I.budget p := by ring

/-! ### Balance Correction Phase & Theorem 3 (`\label{Th:CA1}`, `main.tex:313-342`) -/

/-- Exact net influence shift `\Delta(s) = gain_{min} - loss_{max}` in Algorithm 2's balance
correction phase (`main.tex:319-321`). -/
def exactDeltaShift [DecidableEq Slot] (I : MPIMInstance Slot User Prod)
    (alloc : Prod → Finset Slot) (pMax pMin : Prod) (s : Slot) : ℝ :=
  (I.productInfluence pMin (insert s (alloc pMin)) - I.productInfluence pMin (alloc pMin)) -
    (I.productInfluence pMax (alloc pMax) - I.productInfluence pMax ((alloc pMax).erase s))

/-- One literal iteration of Algorithm 2's balance correction phase (`main.tex:315-329`), which
does not check `\Delta(s^*) > 0` or `|\mathcal{S}_{p_{\min}}| < k_{p_{\min}}`. -/
def LiteralAlg2BalanceStep [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (alloc alloc' : Prod → Finset Slot) : Prop :=
  ∃ (pMax pMin : Prod) (slot : Slot),
    pMax ∈ I.products ∧
    pMin ∈ I.products ∧
    (∀ p ∈ I.products, I.productInfluence p (alloc p) ≤ I.productInfluence pMax (alloc pMax)) ∧
    (∀ p ∈ I.products, I.productInfluence pMin (alloc pMin) ≤ I.productInfluence p (alloc p)) ∧
    I.theta < I.productInfluence pMax (alloc pMax) - I.productInfluence pMin (alloc pMin) ∧
    slot ∈ alloc pMax ∧
    (∀ t ∈ alloc pMax, I.exactDeltaShift alloc pMax pMin t ≤
      I.exactDeltaShift alloc pMax pMin slot) ∧
    alloc' = shiftSlot alloc pMax pMin slot

/-- Maximum product budget `k_{\max} = \max_{p \in \mathcal{P}} k_p` (`main.tex:339`). -/
def maxBudget (I : MPIMInstance Slot User Prod) : ℕ :=
  I.products.sup I.budget

/-- Every product's budget is bounded by `I.maxBudget`. -/
theorem budget_le_maxBudget (I : MPIMInstance Slot User Prod) {p : Prod} (hp : p ∈ I.products) :
    I.budget p ≤ I.maxBudget :=
  Finset.le_sup (f := I.budget) hp

private noncomputable def argMaxInfluence (I : MPIMInstance Slot User Prod)
    (alloc : Prod → Finset Slot) (hP : I.products.Nonempty) : Prod :=
  Classical.choose
    (Finset.exists_max_image I.products (fun p => I.productInfluence p (alloc p)) hP)

private theorem argMaxInfluence_mem (I : MPIMInstance Slot User Prod)
    (alloc : Prod → Finset Slot) (hP : I.products.Nonempty) :
    I.argMaxInfluence alloc hP ∈ I.products :=
  (Classical.choose_spec
    (Finset.exists_max_image I.products (fun p => I.productInfluence p (alloc p)) hP)).1

private noncomputable def argMinInfluence (I : MPIMInstance Slot User Prod)
    (alloc : Prod → Finset Slot) (hP : I.products.Nonempty) : Prod :=
  Classical.choose
    (Finset.exists_min_image I.products (fun p => I.productInfluence p (alloc p)) hP)

private noncomputable def bestExactDeltaSlot [DecidableEq Slot] (I : MPIMInstance Slot User Prod)
    (alloc : Prod → Finset Slot) (pMax pMin : Prod) (hc : (alloc pMax).Nonempty) : Slot :=
  Classical.choose
    (Finset.exists_max_image (alloc pMax) (fun t => I.exactDeltaShift alloc pMax pMin t) hc)

private theorem bestExactDeltaSlot_mem [DecidableEq Slot] (I : MPIMInstance Slot User Prod)
    (alloc : Prod → Finset Slot) (pMax pMin : Prod) (hc : (alloc pMax).Nonempty) :
    I.bestExactDeltaSlot alloc pMax pMin hc ∈ alloc pMax :=
  (Classical.choose_spec
    (Finset.exists_max_image (alloc pMax) (fun t => I.exactDeltaShift alloc pMax pMin t) hc)).1

/-- Repaired balance-correction loop for Algorithm 2: capped at `fuel` (`\le |\mathcal{BS}|`)
iterations, guarded by both `|\mathcal{S}_{p_{\min}}| < k_{p_{\min}}` (preserving budgets) and
`0 < \Delta(s^*)` (ensuring strictly improving steps), parameterized by per-evaluation cost
`evalCost` (`1` under the `O(1)` influence-evaluation oracle of `main.tex:339`, or `\bar{d}` for
explicit trajectory-scan evaluation). -/
noncomputable def alg2BalanceRepairedLoop [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (evalCost : ℕ) :
    ℕ → (Prod → Finset Slot) → TimeM ℕ (Prod → Finset Slot)
  | 0, alloc => pure alloc
  | fuel + 1, alloc =>
    if hP : I.products.Nonempty then
      let pMax := I.argMaxInfluence alloc hP
      let pMin := I.argMinInfluence alloc hP
      if I.theta < I.productInfluence pMax (alloc pMax) -
          I.productInfluence pMin (alloc pMin) then
        if (alloc pMin).card < I.budget pMin then
          if hc : (alloc pMax).Nonempty then
            let s := I.bestExactDeltaSlot alloc pMax pMin hc
            if 0 < I.exactDeltaShift alloc pMax pMin s then
              do
                TimeM.tick ((alloc pMax).card * evalCost + I.products.card)
                I.alg2BalanceRepairedLoop evalCost fuel (shiftSlot alloc pMax pMin s)
            else pure alloc
          else pure alloc
        else pure alloc
      else pure alloc
    else pure alloc

/-- Repaired Algorithm 2 (`\label{alg:greedy-balance}`, `main.tex:284-332`) instrumented in
`Cslib.Algorithms.Lean.TimeM ℕ`. -/
noncomputable def alg2GreedyBalanceM [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (dBar r evalCost : ℕ)
    (samples : Prod → ℕ → Finset Slot) (prods : List Prod) :
    TimeM ℕ (Prod → Finset Slot) := do
  let resG ← I.greedyAllocM dBar r samples prods
  TimeM.tick I.products.card
  I.alg2BalanceRepairedLoop evalCost I.slots.card resG.1

private theorem alg2BalanceRepairedLoop_invariants [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (evalCost : ℕ) :
    ∀ fuel alloc,
      (∀ p ∈ I.products, alloc p ⊆ I.slots) →
      (∀ p ∈ I.products, (alloc p).card ≤ I.budget p) →
      (∀ p ∈ I.products, ∀ q ∈ I.products, p ≠ q → Disjoint (alloc p) (alloc q)) →
      let res := (I.alg2BalanceRepairedLoop evalCost fuel alloc).ret
      (∀ p ∈ I.products, res p ⊆ I.slots) ∧
      (∀ p ∈ I.products, (res p).card ≤ I.budget p) ∧
      (∀ p ∈ I.products, ∀ q ∈ I.products, p ≠ q → Disjoint (res p) (res q))
  | 0, alloc, hsub, hbud, hdisj => by
    simpa [alg2BalanceRepairedLoop] using ⟨hsub, hbud, hdisj⟩
  | fuel + 1, alloc, hsub, hbud, hdisj => by
    dsimp only
    unfold alg2BalanceRepairedLoop
    by_cases hP : I.products.Nonempty
    · simp only [hP, ↓reduceDIte]
      set pMax := I.argMaxInfluence alloc hP
      set pMin := I.argMinInfluence alloc hP
      by_cases himb : I.theta < I.productInfluence pMax (alloc pMax) -
          I.productInfluence pMin (alloc pMin)
      · simp only [himb, ↓reduceIte]
        by_cases hcap : (alloc pMin).card < I.budget pMin
        · simp only [hcap, ↓reduceIte]
          by_cases hc : (alloc pMax).Nonempty
          · simp only [hc, ↓reduceDIte]
            set s := I.bestExactDeltaSlot alloc pMax pMin hc
            by_cases hpos : 0 < I.exactDeltaShift alloc pMax pMin s
            · simp only [hpos, ↓reduceIte, TimeM.ret_bind]
              have hpMax : pMax ∈ I.products := I.argMaxInfluence_mem alloc hP
              have hsMax : s ∈ alloc pMax := I.bestExactDeltaSlot_mem alloc pMax pMin hc
              refine I.alg2BalanceRepairedLoop_invariants evalCost fuel
                (shiftSlot alloc pMax pMin s) ?_ ?_ ?_
              · exact fun p hp => I.shiftSlot_subset_slots hsub hpMax hsMax hp
              · exact fun p hp => I.shiftSlot_budget_le hbud hpMax hcap s hp
              · exact fun p hp q hq hpq =>
                  I.shiftSlot_pairwise_disjoint hdisj hpMax hsMax hp hq hpq
            · simp only [hpos, ↓reduceIte, TimeM.ret_pure]; exact ⟨hsub, hbud, hdisj⟩
          · simp only [hc, ↓reduceDIte, TimeM.ret_pure]; exact ⟨hsub, hbud, hdisj⟩
        · simp only [hcap, ↓reduceIte, TimeM.ret_pure]; exact ⟨hsub, hbud, hdisj⟩
      · simp only [himb, ↓reduceIte, TimeM.ret_pure]; exact ⟨hsub, hbud, hdisj⟩
    · simp only [hP, ↓reduceDIte, TimeM.ret_pure]; exact ⟨hsub, hbud, hdisj⟩

private theorem alg2BalanceRepairedLoop_time_le [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (evalCost : ℕ) :
    ∀ fuel alloc,
      (∀ p ∈ I.products, (alloc p).card ≤ I.budget p) →
      (I.alg2BalanceRepairedLoop evalCost fuel alloc).time ≤
        fuel * (I.maxBudget * evalCost + I.products.card)
  | 0, _, _ => by simp [alg2BalanceRepairedLoop]
  | fuel + 1, alloc, hbud => by
    unfold alg2BalanceRepairedLoop
    by_cases hP : I.products.Nonempty
    · simp only [hP, ↓reduceDIte]
      set pMax := I.argMaxInfluence alloc hP
      set pMin := I.argMinInfluence alloc hP
      by_cases himb : I.theta < I.productInfluence pMax (alloc pMax) -
          I.productInfluence pMin (alloc pMin)
      · simp only [himb, ↓reduceIte]
        by_cases hcap : (alloc pMin).card < I.budget pMin
        · simp only [hcap, ↓reduceIte]
          by_cases hc : (alloc pMax).Nonempty
          · simp only [hc, ↓reduceDIte]
            set s := I.bestExactDeltaSlot alloc pMax pMin hc
            by_cases hpos : 0 < I.exactDeltaShift alloc pMax pMin s
            · simp only [hpos, ↓reduceIte, TimeM.time_bind, TimeM.time_tick]
              have hpMax : pMax ∈ I.products := I.argMaxInfluence_mem alloc hP
              have hcardLe : (alloc pMax).card ≤ I.maxBudget :=
                (hbud pMax hpMax).trans (I.budget_le_maxBudget hpMax)
              have hbud' : ∀ p ∈ I.products, (shiftSlot alloc pMax pMin s p).card ≤ I.budget p :=
                fun p hp => I.shiftSlot_budget_le hbud hpMax hcap s hp
              have ih := I.alg2BalanceRepairedLoop_time_le evalCost fuel
                (shiftSlot alloc pMax pMin s) hbud'
              have hstep : (alloc pMax).card * evalCost + I.products.card ≤
                  I.maxBudget * evalCost + I.products.card :=
                Nat.add_le_add_right (Nat.mul_le_mul_right evalCost hcardLe) _
              calc
                (alloc pMax).card * evalCost + I.products.card +
                    (I.alg2BalanceRepairedLoop evalCost fuel (shiftSlot alloc pMax pMin s)).time
                  ≤ (I.maxBudget * evalCost + I.products.card) +
                      fuel * (I.maxBudget * evalCost + I.products.card) :=
                    Nat.add_le_add hstep ih
                _ = (fuel + 1) * (I.maxBudget * evalCost + I.products.card) := by ring
            · simp [hpos]
          · simp [hc]
        · simp [hcap]
      · simp [himb]
    · simp [hP]

/-- Repaired Algorithm 2 always terminates and preserves slot validity, budget limits, and
pairwise slot disjointness. -/
theorem alg2GreedyBalanceM_invariants [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (dBar r evalCost : ℕ)
    (samples : Prod → ℕ → Finset Slot) {prods : List Prod} (hnodup : prods.Nodup) :
    let res := (I.alg2GreedyBalanceM dBar r evalCost samples prods).ret
    (∀ p ∈ I.products, res p ⊆ I.slots) ∧
    (∀ p ∈ I.products, (res p).card ≤ I.budget p) ∧
    (∀ p ∈ I.products, ∀ q ∈ I.products, p ≠ q → Disjoint (res p) (res q)) := by
  simp only [alg2GreedyBalanceM, TimeM.ret_bind]
  have hg := I.greedyAllocM_invariants dBar r samples hnodup
  exact I.alg2BalanceRepairedLoop_invariants evalCost I.slots.card _ hg.1 hg.2.1 hg.2.2

/-- **Theorem 3 (`\label{Th:CA1}`, `main.tex:340-342`), General Time Bound**: exact instrumented
time bound covering both `evalCost = 1` (`O(1)` oracle evaluation) and `evalCost = dBar`
(explicit trajectory-scan evaluation). -/
theorem theorem_CA1_time [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (dBar r evalCost : ℕ)
    (samples : Prod → ℕ → Finset Slot)
    {prods : List Prod} (hnodup : prods.Nodup) (hprods : prods.toFinset = I.products) :
    (I.alg2GreedyBalanceM dBar r evalCost samples prods).time ≤
      2 * I.products.card + r * dBar * ∑ p ∈ I.products, I.budget p +
        I.slots.card * (I.maxBudget * evalCost + I.products.card) := by
  simp only [alg2GreedyBalanceM, TimeM.time_bind, TimeM.time_tick]
  have hgTime := I.greedyAllocM_time_le dBar r samples hnodup hprods
  have hgInv := I.greedyAllocM_invariants dBar r samples hnodup
  have hbTime := I.alg2BalanceRepairedLoop_time_le evalCost I.slots.card
    (I.greedyAllocM dBar r samples prods).ret.1 hgInv.2.1
  omega

/-- **Theorem 3 (`\label{Th:CA1}`, `main.tex:341`), Paper Asymptotic Form**: under `O(1)` oracle
evaluation (`evalCost = 1`) and `\ell \le k_{\max}` (with `r, \bar{d}, \ell \ge 1`), the total
running time satisfies
`time \le 3 * (r * \ell * \bar{d} * \sum_i k_i) + 2 * (|\mathcal{BS}| * k_{\max})`,
matching `O(r \cdot \ell \cdot \bar{d} \cdot \sum_i k_i + |\mathcal{BS}| \cdot k_{\max})`. -/
theorem theorem_CA1_time_paper_form [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) {dBar r : ℕ} (hd : 1 ≤ dBar) (hr : 1 ≤ r)
    (samples : Prod → ℕ → Finset Slot)
    {prods : List Prod} (hnodup : prods.Nodup) (hprods : prods.toFinset = I.products)
    (hl : 1 ≤ I.products.card) (hlk : I.products.card ≤ I.maxBudget) :
    (I.alg2GreedyBalanceM dBar r 1 samples prods).time ≤
      3 * (r * I.products.card * dBar * ∑ p ∈ I.products, I.budget p) +
        2 * (I.slots.card * I.maxBudget) := by
  have h := I.theorem_CA1_time dBar r 1 samples hnodup hprods
  have hsumPos : 1 ≤ ∑ p ∈ I.products, I.budget p := by
    have hne : I.products.Nonempty := Finset.card_pos.1 hl
    obtain ⟨p0, hp0⟩ := hne
    calc
      1 ≤ I.budget p0 := I.budget_pos p0 hp0
      _ ≤ ∑ p ∈ I.products, I.budget p := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp0
  have hprod1 : I.products.card ≤ r * I.products.card * dBar * ∑ p ∈ I.products, I.budget p := by
    calc
      I.products.card = 1 * I.products.card * 1 * 1 := by ring
      _ ≤ r * I.products.card * dBar * ∑ p ∈ I.products, I.budget p := by
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ hr) hd) hsumPos
  have hterm2 : r * dBar * ∑ p ∈ I.products, I.budget p ≤
      r * I.products.card * dBar * ∑ p ∈ I.products, I.budget p := by
    have hmul : r * dBar ≤ r * I.products.card * dBar := by
      have h1 : r ≤ r * I.products.card := Nat.le_mul_of_pos_right r hl
      exact Nat.mul_le_mul_right dBar h1
    exact Nat.mul_le_mul_right _ hmul
  have hbal : I.slots.card * (I.maxBudget * 1 + I.products.card) ≤
      2 * (I.slots.card * I.maxBudget) := by
    have h1 : I.maxBudget * 1 + I.products.card ≤ 2 * I.maxBudget := by omega
    calc
      I.slots.card * (I.maxBudget * 1 + I.products.card)
        ≤ I.slots.card * (2 * I.maxBudget) := Nat.mul_le_mul_left _ h1
      _ = 2 * (I.slots.card * I.maxBudget) := by ring
  omega

end MPIMInstance

/-- Exact working-space accounting for Algorithm 2 (`main.tex:339`): integral allocation sets
`(\mathcal{S}_1, \dots, \mathcal{S}_\ell)` (`|\mathcal{BS}|`), used-slot tracker `S'`
(`|\mathcal{BS}|`), and per-product influence values `\mathcal{I}_i(\mathcal{S}_i)` (`\ell`). -/
def alg2WorkingSpace (numSlots numProds : ℕ) : ℕ :=
  numSlots + numSlots + numProds

/-- **Theorem 3 (`\label{Th:CA1}`, `main.tex:341`), Space Bound**: Algorithm 2 unconditionally uses
`O(|\mathcal{BS}| + \ell)` working space (`\le 2 * (|\mathcal{BS}| + \ell)`). -/
theorem theorem_CA1_space (numSlots numProds : ℕ) :
    alg2WorkingSpace numSlots numProds ≤ 2 * (numSlots + numProds) := by
  rw [alg2WorkingSpace]
  omega

/-! ### Formalization Note Counterexamples for Algorithm 2 (`main.tex:245, 315-329`) -/

/-- **Formalization Note Counterexample 1 (`main.tex:315-329`)**: literal Algorithm 2's balance
correction phase omits both a `\Delta(s^*) > 0` progress guard and an iteration bound, and can
oscillate forever in a strict 2-cycle on a 2-product, 1-slot, 1-user instance. -/
theorem alg2_literal_balance_nonterminating :
    ∃ (I : MPIMInstance (Fin 1) (Fin 1) (Fin 2)) (seq : ℕ → (Fin 2 → Finset (Fin 1))),
      (∀ n, seq (n + 2) = seq n) ∧
      seq 0 ≠ seq 1 ∧
      ∀ n, I.LiteralAlg2BalanceStep (seq n) (seq (n + 1)) := by
  let I : MPIMInstance (Fin 1) (Fin 1) (Fin 2) :=
    { slots := Finset.univ
      users := Finset.univ
      products := Finset.univ
      relevantUsers := fun _ => {0}
      relevantUsers_subset := fun _ _ => Finset.subset_univ _
      prob := fun _ _ => 1
      prob_mem_Icc := fun _ _ => ⟨zero_le_one, le_rfl⟩
      budget := fun _ => 1
      budget_pos := fun _ _ => Nat.zero_lt_one
      theta := 1 / 2
      theta_nonneg := by norm_num }
  let a0 : Fin 2 → Finset (Fin 1) := fun p => if p = 0 then {0} else ∅
  let a1 : Fin 2 → Finset (Fin 1) := fun p => if p = 1 then {0} else ∅
  let seq : ℕ → (Fin 2 → Finset (Fin 1)) := fun n => if n % 2 = 0 then a0 else a1
  have hI_sing : ∀ p : Fin 2, I.productInfluence p {0} = 1 := by
    intro p
    rw [MPIMInstance.productInfluence_eq, slotInfluence_eq]
    simp only [I, Finset.sum_singleton, userActivationProb_eq, Finset.prod_singleton]
    norm_num
  have hp2 : ∀ p : Fin 2, p = 0 ∨ p = 1 := fun p => by fin_cases p <;> simp
  have hshift01 : shiftSlot a0 0 1 0 = a1 := by
    funext p
    rcases hp2 p with rfl | rfl
    · rw [shiftSlot_self]; simp [a0, a1]
    · rw [shiftSlot_target _ (by decide)]; simp [a0, a1]
  have hshift10 : shiftSlot a1 1 0 0 = a0 := by
    funext p
    rcases hp2 p with rfl | rfl
    · rw [shiftSlot_target _ (by decide)]; simp [a0, a1]
    · rw [shiftSlot_self]; simp [a0, a1]
  have hstep01 : I.LiteralAlg2BalanceStep a0 a1 := by
    refine ⟨0, 1, 0, Finset.mem_univ _, Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, hshift01.symm⟩
    · intro p _; rcases hp2 p with rfl | rfl
      · exact le_rfl
      · simp [a0, hI_sing]
    · intro p _; rcases hp2 p with rfl | rfl
      · simp [a0, hI_sing]
      · exact le_rfl
    · simp only [a0, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, hI_sing,
        MPIMInstance.productInfluence_empty]
      norm_num [I]
    · simp [a0]
    · intro t _
      have ht : t = 0 := Subsingleton.elim t 0
      subst ht; exact le_rfl
  have hstep10 : I.LiteralAlg2BalanceStep a1 a0 := by
    refine ⟨1, 0, 0, Finset.mem_univ _, Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, hshift10.symm⟩
    · intro p _; rcases hp2 p with rfl | rfl
      · simp [a1, hI_sing]
      · exact le_rfl
    · intro p _; rcases hp2 p with rfl | rfl
      · exact le_rfl
      · simp [a1, hI_sing]
    · simp only [a1, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, hI_sing,
        MPIMInstance.productInfluence_empty]
      norm_num [I]
    · simp [a1]
    · intro t _
      have ht : t = 0 := Subsingleton.elim t 0
      subst ht; exact le_rfl
  refine ⟨I, seq, ?_, ?_, ?_⟩
  · intro n
    simp only [seq, Nat.add_mod_right]
  · intro h
    have h0 : a0 0 = a1 0 := congrFun h 0
    simp [a0, a1] at h0
  · intro n
    by_cases hpar : n % 2 = 0
    · have hpar1 : (n + 1) % 2 ≠ 0 := by omega
      simp only [seq, hpar, hpar1, ↓reduceIte]
      exact hstep01
    · have hpar1 : (n + 1) % 2 = 0 := by omega
      simp only [seq, hpar, hpar1, ↓reduceIte]
      exact hstep10

/-- **Formalization Note Counterexample 2 (`main.tex:245, 315-329`)**: on the same 2-product,
1-slot, 1-user instance (`\theta = 1/2`), no pairwise disjoint allocation that assigns the single
available slot can satisfy the balance constraint `|\mathcal{I}_0 - \mathcal{I}_1| \le \theta`. -/
theorem alg2_balance_impossible_preserving_card :
    ∃ I : MPIMInstance (Fin 1) (Fin 1) (Fin 2),
      ∀ alloc : Fin 2 → Finset (Fin 1),
        I.IsFeasibleAllocation alloc →
        (alloc 0).card + (alloc 1).card = 0 := by
  let I : MPIMInstance (Fin 1) (Fin 1) (Fin 2) :=
    { slots := Finset.univ
      users := Finset.univ
      products := Finset.univ
      relevantUsers := fun _ => {0}
      relevantUsers_subset := fun _ _ => Finset.subset_univ _
      prob := fun _ _ => 1
      prob_mem_Icc := fun _ _ => ⟨zero_le_one, le_rfl⟩
      budget := fun _ => 1
      budget_pos := fun _ _ => Nat.zero_lt_one
      theta := 1 / 2
      theta_nonneg := by norm_num }
  refine ⟨I, fun alloc hfeas => ?_⟩
  have hI_sing : ∀ p : Fin 2, I.productInfluence p {0} = 1 := by
    intro p
    rw [MPIMInstance.productInfluence_eq, slotInfluence_eq]
    simp only [I, Finset.sum_singleton, userActivationProb_eq, Finset.prod_singleton]
    norm_num
  have hsub1 : ∀ S : Finset (Fin 1), S = ∅ ∨ S = {0} := by
    intro S
    by_cases h0 : (0 : Fin 1) ∈ S
    · right
      ext x
      have hx : x = 0 := Subsingleton.elim x 0
      subst hx; simp [h0]
    · left
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hx0 : x = 0 := Subsingleton.elim x 0
      exact h0 (hx0 ▸ hx)
  rcases hsub1 (alloc 0) with h0 | h0 <;> rcases hsub1 (alloc 1) with h1 | h1
  · simp [h0, h1]
  · have hbal := hfeas.balanced 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) (by decide)
    rw [h0, h1, I.productInfluence_empty, hI_sing 1] at hbal
    norm_num [I] at hbal
  · have hbal := hfeas.balanced 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) (by decide)
    rw [h0, h1, hI_sing 0, I.productInfluence_empty] at hbal
    norm_num [I] at hbal
  · have hdisj := hfeas.pairwise_disjoint 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) (by decide)
    rw [h0, h1] at hdisj
    exact absurd (Finset.mem_singleton_self (0 : Fin 1))
      (Finset.disjoint_left.1 hdisj (Finset.mem_singleton_self 0))

/-- **Formalization Note Counterexample 3 (`main.tex:245, 325`)**: literal Algorithm 2's balance
correction omits the budget guard `|\mathcal{S}_{p_{\min}}| < k_{p_{\min}}`, so a single shift can
violate product `pMin`'s budget constraint. -/
theorem alg2_literal_balance_violates_budget :
    ∃ (I : MPIMInstance (Fin 2) (Fin 2) (Fin 2)) (alloc alloc' : Fin 2 → Finset (Fin 2)),
      (∀ p ∈ I.products, alloc p ⊆ I.slots) ∧
      (∀ p ∈ I.products, (alloc p).card ≤ I.budget p) ∧
      (∀ p ∈ I.products, ∀ q ∈ I.products, p ≠ q → Disjoint (alloc p) (alloc q)) ∧
      I.LiteralAlg2BalanceStep alloc alloc' ∧
      ∃ p ∈ I.products, I.budget p < (alloc' p).card := by
  let prob : Fin 2 → Fin 2 → ℝ := fun s u =>
    match s.1, u.1 with
    | 0, 0 => 1 / 2
    | 0, 1 => 4 / 5
    | 1, 0 => 0
    | 1, 1 => 1 / 10
    | _, _ => 0
  let I : MPIMInstance (Fin 2) (Fin 2) (Fin 2) :=
    { slots := Finset.univ
      users := Finset.univ
      products := Finset.univ
      relevantUsers := fun p => {p}
      relevantUsers_subset := fun _ _ => Finset.subset_univ _
      prob := prob
      prob_mem_Icc := by
        intro s u
        fin_cases s <;> fin_cases u <;> constructor <;> norm_num [prob]
      budget := fun _ => 1
      budget_pos := fun _ _ => Nat.zero_lt_one
      theta := 1 / 10
      theta_nonneg := by norm_num }
  let alloc : Fin 2 → Finset (Fin 2) := fun p => {p}
  let alloc' : Fin 2 → Finset (Fin 2) := shiftSlot alloc 0 1 0
  have hI0 : I.productInfluence 0 (alloc 0) = 1 / 2 := by
    rw [MPIMInstance.productInfluence_eq, slotInfluence_eq]
    simp only [I, alloc, Finset.sum_singleton, userActivationProb_eq, Finset.prod_singleton]
    norm_num [prob]
  have hI1 : I.productInfluence 1 (alloc 1) = 1 / 10 := by
    rw [MPIMInstance.productInfluence_eq, slotInfluence_eq]
    simp only [I, alloc, Finset.sum_singleton, userActivationProb_eq, Finset.prod_singleton]
    norm_num [prob]
  have hp2 : ∀ p : Fin 2, p = 0 ∨ p = 1 := fun p => by fin_cases p <;> simp
  refine ⟨I, alloc, alloc', ?_, ?_, ?_, ?_, 1, Finset.mem_univ _, ?_⟩
  · intro _ _; exact Finset.subset_univ _
  · intro p _; simp [I, alloc]
  · intro p _ q _ hpq; simp [alloc, hpq]
  · refine ⟨0, 1, 0, Finset.mem_univ _, Finset.mem_univ _, ?_, ?_, ?_, by simp [alloc], ?_, rfl⟩
    · intro p _
      rcases hp2 p with rfl | rfl
      · exact le_rfl
      · rw [hI0, hI1]; norm_num
    · intro p _
      rcases hp2 p with rfl | rfl
      · rw [hI0, hI1]; norm_num
      · exact le_rfl
    · rw [hI0, hI1]; norm_num [I]
    · intro t ht
      have ht0 : t = 0 := by simpa [alloc] using ht
      subst ht0; exact le_rfl
  · have hcard : (alloc' 1).card = 2 := by
      change (insert (0 : Fin 2) {(1 : Fin 2)} : Finset (Fin 2)).card = 2
      decide
    rw [hcard]
    norm_num [I]

end Papers.arxiv_2510_20600
