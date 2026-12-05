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
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2510_20600.LPRelaxation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 (LP-Relaxation + Randomized Rounding with Balance Repair) and Theorem 2

This module formalizes Section 3.2, Algorithm 1 (`\label{alg:lp-rounding}`, `main.tex:180-233`),
and Theorem 2 (`\label{Th:CA2}`, `main.tex:235-242`) of Dildar Ali, Suman Banerjee, and Yamuna
Prasad, *Balanced Popularity in Multi-Product Billboard Advertisement* (`arXiv:2510.20600`).

## Main definitions

* `Papers.arxiv_2510_20600.MPIMInstance.slotRoundingPMF` and
  `Papers.arxiv_2510_20600.MPIMInstance.allocOfLabels`: Phase (A) per-slot randomized rounding
  distribution (`PMF (Option Prod)`) and induced integral allocation (`main.tex:194-201`).
* `Papers.arxiv_2510_20600.MPIMInstance.removalLoss`,
  `Papers.arxiv_2510_20600.MPIMInstance.budgetRepairProd`, and
  `Papers.arxiv_2510_20600.MPIMInstance.budgetRepair`: Phase (B) excess-slot removal restoring
  `|\mathcal{S}_i| \le k_i` (`main.tex:205-212`).
* `Papers.arxiv_2510_20600.MPIMInstance.deltaUser`,
  `Papers.arxiv_2510_20600.MPIMInstance.deltaShift`,
  `Papers.arxiv_2510_20600.shiftSlot`, and
  `Papers.arxiv_2510_20600.MPIMInstance.LiteralPhaseDStep`: Phase (D) balance-repair marginal
  gain/loss, slot reassignment, and literal step relation (`main.tex:219-231`).
* `Papers.arxiv_2510_20600.MPIMInstance.alg1LPRoundingM` and
  `Papers.arxiv_2510_20600.alg1WorkingSpace`: budget-guarded, move-once Algorithm 1 instrumented
  with `Cslib.Algorithms.Lean.TimeM ℕ` and explicit working-space counter.

## Main results

* `Papers.arxiv_2510_20600.MPIMInstance.allocOfLabels_pairwise_disjoint`: Phase (A) randomized
  rounding guarantees pairwise slot disjointness by construction (`main.tex:202`).
* `Papers.arxiv_2510_20600.MPIMInstance.expected_card_le_budget`: under an LP-feasible solution,
  each product's expected rounded slot count `\sum_s x^*_{s,i}` satisfies the budget `k_i`.
* `Papers.arxiv_2510_20600.MPIMInstance.budgetRepair_budget_le`,
  `Papers.arxiv_2510_20600.MPIMInstance.budgetRepair_pairwise_disjoint`, and
  `Papers.arxiv_2510_20600.MPIMInstance.budgetRepair_total_removals_le`: Phase (B) restores
  budget feasibility while preserving disjointness in at most `|\mathcal{BS}|` removals.
* `Papers.arxiv_2510_20600.MPIMInstance.totalSurrogateInfluence_shift_sub` and
  `Papers.arxiv_2510_20600.MPIMInstance.literalPhaseD_no_infinite_chain`: each Phase (D) shift
  changes `\sum_i \widehat{\mathcal{I}}_i` by exactly `\Delta(s)`, so literal Phase (D) strictly
  increases the surrogate potential and always terminates.
* `Papers.arxiv_2510_20600.alg1_literal_phaseD_violates_budget`,
  `Papers.arxiv_2510_20600.alg1_literal_phaseD_slot_moves_twice`, and
  `Papers.arxiv_2510_20600.alg1_space_not_O_bs_mul_l`: formalization-note counterexamples showing
  that literal Phase (D) can violate budgets and move a single slot more than once, and that
  `O(|\mathcal{BS}|\ell + |\mathcal{U}|\ell)` requires `|\mathcal{U}| = O(|\mathcal{BS}|)` to
  simplify to `O(|\mathcal{BS}|\ell)`.
* `Papers.arxiv_2510_20600.MPIMInstance.theorem_CA2_time`,
  `Papers.arxiv_2510_20600.theorem_CA2_space_general`, and
  `Papers.arxiv_2510_20600.theorem_CA2_space`: repaired complexity bounds for Theorem 2.
-/

public section

namespace Papers.arxiv_2510_20600

open scoped BigOperators
open Cslib.Algorithms.Lean

/-- Reassigning slot `s` from product `pMax` to product `pMin` (`main.tex:229, 325`). -/
@[expose] def shiftSlot {Slot Prod : Type*} [DecidableEq Slot] [DecidableEq Prod]
    (alloc : Prod → Finset Slot) (pMax pMin : Prod) (s : Slot) : Prod → Finset Slot := fun p =>
  if p = pMax then (alloc pMax).erase s
  else if p = pMin then insert s (alloc pMin)
  else alloc p

/-- Value of `shiftSlot` at the source product `pMax`. -/
@[simp]
theorem shiftSlot_self {Slot Prod : Type*} [DecidableEq Slot] [DecidableEq Prod]
    (alloc : Prod → Finset Slot) (pMax pMin : Prod) (s : Slot) :
    shiftSlot alloc pMax pMin s pMax = (alloc pMax).erase s := by
  simp [shiftSlot]

/-- Value of `shiftSlot` at the target product `pMin` when `pMin ≠ pMax`. -/
@[simp]
theorem shiftSlot_target {Slot Prod : Type*} [DecidableEq Slot] [DecidableEq Prod]
    (alloc : Prod → Finset Slot) {pMax pMin : Prod} (hne : pMin ≠ pMax) (s : Slot) :
    shiftSlot alloc pMax pMin s pMin = insert s (alloc pMin) := by
  simp [shiftSlot, hne]

/-- Value of `shiftSlot` at any product `p` distinct from both `pMax` and `pMin`. -/
theorem shiftSlot_of_ne {Slot Prod : Type*} [DecidableEq Slot] [DecidableEq Prod]
    (alloc : Prod → Finset Slot) {pMax pMin p : Prod} (h1 : p ≠ pMax) (h2 : p ≠ pMin) (s : Slot) :
    shiftSlot alloc pMax pMin s p = alloc p := by
  simp [shiftSlot, h1, h2]

/-! ### Phase (A): Per-Slot Randomized Rounding (`main.tex:194-202`) -/

namespace MPIMInstance

variable {Slot User Prod : Type*}

/-- Unassigned probability `\pi_0(s) = \max(0, 1 - \sum_{i \in \mathcal{P}} x^*_{s,i})` for slot
`s` (`main.tex:196`). -/
def unassignedProb (I : MPIMInstance Slot User Prod) (sol : FractionalSolution Slot User Prod)
    (s : Slot) : ℝ :=
  max 0 (1 - ∑ p ∈ I.products, sol.x s p)

/-- `unassignedProb` is always nonnegative. -/
theorem unassignedProb_nonneg (I : MPIMInstance Slot User Prod)
    (sol : FractionalSolution Slot User Prod) (s : Slot) :
    0 ≤ I.unassignedProb sol s :=
  le_max_left 0 _

/-- For an LP-feasible solution, `\pi_0(s) = 1 - \sum_{i \in \mathcal{P}} x^*_{s,i}`. -/
theorem unassignedProb_eq_of_isLPFeasible (I : MPIMInstance Slot User Prod)
    {sol : FractionalSolution Slot User Prod} (hfeas : I.IsLPFeasible sol)
    {s : Slot} (hs : s ∈ I.slots) :
    I.unassignedProb sol s = 1 - ∑ p ∈ I.products, sol.x s p := by
  rw [unassignedProb, max_eq_right]
  linarith [hfeas.disjoint_le s hs]

/-- Per-slot randomized rounding distribution `L_s \in \mathcal{P} \cup \{0\}` (`Option Prod`)
assigning `some p` with probability `x^*_{s,p}` for `p \in \mathcal{P}` and `none` with probability
`\pi_0(s)` (`main.tex:197`). -/
noncomputable def slotRoundingPMF (I : MPIMInstance Slot User Prod)
    {sol : FractionalSolution Slot User Prod} (hfeas : I.IsLPFeasible sol)
    {s : Slot} (hs : s ∈ I.slots) : PMF (Option Prod) := by
  classical
  refine PMF.ofFinset
    (fun o => match o with
      | none => ENNReal.ofReal (I.unassignedProb sol s)
      | some p => if p ∈ I.products then ENNReal.ofReal (sol.x s p) else 0)
    (insert none (I.products.image some)) ?_ ?_
  · have hnone : (none : Option Prod) ∉ I.products.image some := by simp
    rw [Finset.sum_insert hnone, Finset.sum_image (fun a _ b _ h => Option.some.inj h)]
    have hsum :
        ∑ p ∈ I.products, (if p ∈ I.products then ENNReal.ofReal (sol.x s p) else 0) =
          ∑ p ∈ I.products, ENNReal.ofReal (sol.x s p) :=
      Finset.sum_congr rfl fun p hp => by simp only [hp, ↓reduceIte]
    rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun p hp => (hfeas.x_mem_Icc s hs p hp).1),
      I.unassignedProb_eq_of_isLPFeasible hfeas hs,
      ← ENNReal.ofReal_add (sub_nonneg.2 (hfeas.disjoint_le s hs))
        (Finset.sum_nonneg fun p hp => (hfeas.x_mem_Icc s hs p hp).1)]
    simp
  · intro o ho
    cases o with
    | none => exact absurd (Finset.mem_insert_self _ _) ho
    | some p =>
      have hp : p ∉ I.products := fun hp =>
        ho (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))
      simp only [hp, ↓reduceIte]

/-- Probability assigned to `some p` for `p ∈ I.products` by `slotRoundingPMF` (`main.tex:197`). -/
theorem slotRoundingPMF_some_of_mem (I : MPIMInstance Slot User Prod)
    {sol : FractionalSolution Slot User Prod} (hfeas : I.IsLPFeasible sol)
    {s : Slot} (hs : s ∈ I.slots) {p : Prod} (hp : p ∈ I.products) :
    I.slotRoundingPMF hfeas hs (some p) = ENNReal.ofReal (sol.x s p) := by
  classical
  simp [slotRoundingPMF, PMF.ofFinset_apply, hp]

/-- Probability assigned to `some p` for `p ∉ I.products` by `slotRoundingPMF` is `0`. -/
theorem slotRoundingPMF_some_of_notMem (I : MPIMInstance Slot User Prod)
    {sol : FractionalSolution Slot User Prod} (hfeas : I.IsLPFeasible sol)
    {s : Slot} (hs : s ∈ I.slots) {p : Prod} (hp : p ∉ I.products) :
    I.slotRoundingPMF hfeas hs (some p) = 0 := by
  classical
  simp [slotRoundingPMF, PMF.ofFinset_apply, hp]

/-- Probability assigned to `none` (unassigned) by `slotRoundingPMF` (`main.tex:197`). -/
theorem slotRoundingPMF_none (I : MPIMInstance Slot User Prod)
    {sol : FractionalSolution Slot User Prod} (hfeas : I.IsLPFeasible sol)
    {s : Slot} (hs : s ∈ I.slots) :
    I.slotRoundingPMF hfeas hs none = ENNReal.ofReal (I.unassignedProb sol s) := by
  classical
  simp [slotRoundingPMF, PMF.ofFinset_apply]

/-- Integral allocation `\mathcal{S}_p = \{s \in \mathcal{BS} \mid L_s = p\}` induced by a per-slot
label realization `L : Slot → Option Prod` (`main.tex:195-201`). -/
def allocOfLabels [DecidableEq Prod] (I : MPIMInstance Slot User Prod)
    (L : Slot → Option Prod) (p : Prod) : Finset Slot :=
  I.slots.filter fun s => L s = some p

/-- Membership characterization for `allocOfLabels`. -/
theorem mem_allocOfLabels [DecidableEq Prod] (I : MPIMInstance Slot User Prod)
    (L : Slot → Option Prod) (p : Prod) (s : Slot) :
    s ∈ I.allocOfLabels L p ↔ s ∈ I.slots ∧ L s = some p := by
  simp [allocOfLabels]

/-- Every slot assigned by `allocOfLabels` lies in `I.slots`. -/
theorem allocOfLabels_subset_slots [DecidableEq Prod] (I : MPIMInstance Slot User Prod)
    (L : Slot → Option Prod) (p : Prod) :
    I.allocOfLabels L p ⊆ I.slots :=
  Finset.filter_subset _ _

/-- Phase (A) guarantees pairwise slot disjointness by construction (`main.tex:202`). -/
theorem allocOfLabels_pairwise_disjoint [DecidableEq Prod] (I : MPIMInstance Slot User Prod)
    (L : Slot → Option Prod) {p q : Prod} (hpq : p ≠ q) :
    Disjoint (I.allocOfLabels L p) (I.allocOfLabels L q) := by
  rw [Finset.disjoint_left]
  intro s hsp hsq
  rw [mem_allocOfLabels] at hsp hsq
  have hsome : some p = some q := hsp.2.symm.trans hsq.2
  exact hpq (Option.some.inj hsome)

/-- For an LP-feasible solution, the expected cardinality of product `p`'s rounded slot set equals
`\sum_{s \in \mathcal{BS}} x^*_{s,p}` and hence satisfies the budget `k_p`. -/
theorem expected_card_le_budget (I : MPIMInstance Slot User Prod)
    {sol : FractionalSolution Slot User Prod} (hfeas : I.IsLPFeasible sol)
    {p : Prod} (hp : p ∈ I.products) :
    ∑ s : I.slots, ((I.slotRoundingPMF hfeas s.2) (some p)).toReal ≤ I.budget p := by
  have hsum :
      ∑ s : I.slots, ((I.slotRoundingPMF hfeas s.2) (some p)).toReal =
        ∑ s ∈ I.slots, sol.x s p := by
    rw [← Finset.sum_coe_sort I.slots (fun s => sol.x s p)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [I.slotRoundingPMF_some_of_mem hfeas s.2 hp]
    exact ENNReal.toReal_ofReal (hfeas.x_mem_Icc s.1 s.2 p hp).1
  rw [hsum]
  exact hfeas.budget_le p hp

/-- Expected linear user coverage under `slotRoundingPMF` is at least `y^*_{u,p}` for every
relevant user `u ∈ \mathcal{U}_p`. -/
theorem expected_linear_coverage_ge_y (I : MPIMInstance Slot User Prod)
    {sol : FractionalSolution Slot User Prod} (hfeas : I.IsLPFeasible sol)
    {p : Prod} (hp : p ∈ I.products) {u : User} (hu : u ∈ I.relevantUsers p) :
    sol.y u p ≤
      ∑ s : I.slots, I.prob s.1 u * ((I.slotRoundingPMF hfeas s.2) (some p)).toReal := by
  have hsum :
      ∑ s : I.slots, I.prob s.1 u * ((I.slotRoundingPMF hfeas s.2) (some p)).toReal =
        ∑ s ∈ I.slots, I.prob s u * sol.x s p := by
    rw [← Finset.sum_coe_sort I.slots (fun s => I.prob s u * sol.x s p)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [I.slotRoundingPMF_some_of_mem hfeas s.2 hp,
      ENNReal.toReal_ofReal (hfeas.x_mem_Icc s.1 s.2 p hp).1]
  rw [hsum]
  exact hfeas.linking_le p hp u hu

/-! ### Phase (B): Budget Repair (`main.tex:205-212`) -/

/-- Exact marginal surrogate influence loss `\delta_p(u; s)` of slot `s` on user `u` relative to
slot set `S` (`main.tex:209, 227`):
`\min(p_{s,u}, \max(0, 1 - \sum_{t \in S \setminus \{s\}} p_{t,u}))`. -/
def deltaUser [DecidableEq Slot] (I : MPIMInstance Slot User Prod)
    (S : Finset Slot) (u : User) (s : Slot) : ℝ :=
  min (I.prob s u) (max 0 (1 - ∑ t ∈ S.erase s, I.prob t u))

/-- Total marginal surrogate loss `\text{loss}_p(s)` of removing slot `s` from `S` for product
`p` (`main.tex:209`). -/
def removalLoss [DecidableEq Slot] (I : MPIMInstance Slot User Prod)
    (p : Prod) (S : Finset Slot) (s : Slot) : ℝ :=
  ∑ u ∈ I.relevantUsers p, I.deltaUser S u s

/-- Helper elementary identity for capped linear coverage: for `b ≥ 0`,
`\min(1, a + b) - \min(1, a) = \min(b, \max(0, 1 - a))`. -/
theorem min_one_add_sub_min_one {a b : ℝ} (hb : 0 ≤ b) :
    min 1 (a + b) - min 1 a = min b (max 0 (1 - a)) := by
  by_cases h1 : a ≤ 1
  · by_cases h2 : a + b ≤ 1
    · rw [min_eq_right h2, min_eq_right h1, max_eq_right (by linarith), min_eq_left (by linarith)]
      ring
    · rw [min_eq_left (by linarith), min_eq_right h1, max_eq_right (by linarith),
        min_eq_right (by linarith)]
  · have h2 : 1 ≤ a + b := by linarith
    rw [min_eq_left h2, min_eq_left (by linarith), max_eq_left (by linarith),
      min_eq_right hb, sub_self]

/-- Adding a new slot `s ∉ S` increases `surrogateInfluence p S` by exactly `removalLoss p S s`.
-/
theorem surrogateInfluence_insert_sub [DecidableEq Slot] (I : MPIMInstance Slot User Prod)
    (p : Prod) {S : Finset Slot} {s : Slot} (hs : s ∉ S) :
    I.surrogateInfluence p (insert s S) - I.surrogateInfluence p S = I.removalLoss p S s := by
  rw [surrogateInfluence_eq, surrogateInfluence_eq, removalLoss, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_insert hs, add_comm, deltaUser, Finset.erase_eq_of_notMem hs]
  exact min_one_add_sub_min_one (I.prob_mem_Icc s u).1

/-- Removing an existing slot `s ∈ S` decreases `surrogateInfluence p S` by exactly
`removalLoss p S s`. -/
theorem surrogateInfluence_sub_erase [DecidableEq Slot] (I : MPIMInstance Slot User Prod)
    (p : Prod) {S : Finset Slot} {s : Slot} (hs : s ∈ S) :
    I.surrogateInfluence p S - I.surrogateInfluence p (S.erase s) = I.removalLoss p S s := by
  have hnot : s ∉ S.erase s := Finset.notMem_erase s S
  have hins : insert s (S.erase s) = S := Finset.insert_erase hs
  have h := I.surrogateInfluence_insert_sub p hnot
  rw [hins] at h
  simpa only [removalLoss, deltaUser, Finset.erase_idem] using h

/-- Bounded loop for Phase (B) budget repair on product `p`: iteratively deletes a minimum-loss
slot while `|S| > k_p` (`main.tex:207-211`). -/
noncomputable def budgetRepairLoop [DecidableEq Slot] (I : MPIMInstance Slot User Prod)
    (p : Prod) : ℕ → Finset Slot → Finset Slot
  | 0, S => S
  | n + 1, S =>
    if h : I.budget p < S.card then
      have hne : S.Nonempty := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) h)
      let s := Classical.choose (Finset.exists_min_image S (I.removalLoss p S) hne)
      I.budgetRepairLoop p n (S.erase s)
    else S

private theorem budgetRepairLoop_subset [DecidableEq Slot] (I : MPIMInstance Slot User Prod)
    (p : Prod) : ∀ n S, I.budgetRepairLoop p n S ⊆ S
  | 0, _ => Finset.Subset.rfl
  | n + 1, S => by
    unfold budgetRepairLoop
    split_ifs with h
    · exact (I.budgetRepairLoop_subset p n _).trans (Finset.erase_subset _ S)
    · exact Finset.Subset.rfl

private theorem budgetRepairLoop_card_le [DecidableEq Slot] (I : MPIMInstance Slot User Prod)
    (p : Prod) : ∀ n S, S.card ≤ I.budget p + n → (I.budgetRepairLoop p n S).card ≤ I.budget p
  | 0, S, h => by simpa [budgetRepairLoop] using h
  | n + 1, S, h => by
    unfold budgetRepairLoop
    split_ifs with hgt
    · have hne : S.Nonempty := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hgt)
      have hmem : Classical.choose (Finset.exists_min_image S (I.removalLoss p S) hne) ∈ S :=
        (Classical.choose_spec (Finset.exists_min_image S (I.removalLoss p S) hne)).1
      refine I.budgetRepairLoop_card_le p n _ ?_
      rw [Finset.card_erase_of_mem hmem]
      omega
    · omega

/-- Phase (B) budget repair for a single product `p` (`main.tex:207-211`). -/
noncomputable def budgetRepairProd [DecidableEq Slot] (I : MPIMInstance Slot User Prod)
    (p : Prod) (S : Finset Slot) : Finset Slot :=
  I.budgetRepairLoop p S.card S

/-- Phase (B) budget repair applied to every product `p ∈ \mathcal{P}` (`main.tex:206-212`). -/
noncomputable def budgetRepair [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (alloc : Prod → Finset Slot) (p : Prod) : Finset Slot :=
  if p ∈ I.products then I.budgetRepairProd p (alloc p) else alloc p

/-- Phase (B) only removes slots: `budgetRepair alloc p ⊆ alloc p`. -/
theorem budgetRepair_subset [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (alloc : Prod → Finset Slot) (p : Prod) :
    I.budgetRepair alloc p ⊆ alloc p := by
  unfold budgetRepair budgetRepairProd
  split_ifs
  · exact I.budgetRepairLoop_subset p _ _
  · exact Finset.Subset.rfl

/-- Phase (B) restores the cardinality budget constraint `|\mathcal{S}_p| \le k_p` for every
product `p ∈ \mathcal{P}` (`main.tex:207-212`). -/
theorem budgetRepair_budget_le [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (alloc : Prod → Finset Slot)
    {p : Prod} (hp : p ∈ I.products) :
    (I.budgetRepair alloc p).card ≤ I.budget p := by
  simp only [budgetRepair, hp, ↓reduceIte, budgetRepairProd]
  exact I.budgetRepairLoop_card_le p (alloc p).card (alloc p) (Nat.le_add_left _ _)

/-- Phase (B) preserves pairwise slot disjointness. -/
theorem budgetRepair_pairwise_disjoint [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) {alloc : Prod → Finset Slot}
    (hdisj : ∀ p ∈ I.products, ∀ q ∈ I.products, p ≠ q → Disjoint (alloc p) (alloc q))
    {p q : Prod} (hp : p ∈ I.products) (hq : q ∈ I.products) (hpq : p ≠ q) :
    Disjoint (I.budgetRepair alloc p) (I.budgetRepair alloc q) :=
  (hdisj p hp q hq hpq).mono (I.budgetRepair_subset alloc p) (I.budgetRepair_subset alloc q)

/-- Across all products, Phase (B) deletes at most `|\mathcal{BS}|` slots in total when starting
from a pairwise disjoint allocation inside `I.slots` (`main.tex:236`). -/
theorem budgetRepair_total_removals_le [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) {alloc : Prod → Finset Slot}
    (hsub : ∀ p ∈ I.products, alloc p ⊆ I.slots)
    (hdisj : ∀ p ∈ I.products, ∀ q ∈ I.products, p ≠ q → Disjoint (alloc p) (alloc q)) :
    ∑ p ∈ I.products, ((alloc p).card - (I.budgetRepair alloc p).card) ≤ I.slots.card := by
  calc
    ∑ p ∈ I.products, ((alloc p).card - (I.budgetRepair alloc p).card)
      ≤ ∑ p ∈ I.products, (alloc p).card :=
        Finset.sum_le_sum fun p _ => Nat.sub_le _ _
    _ = (I.products.biUnion alloc).card := by
        symm
        exact Finset.card_biUnion fun p hp q hq hpq => hdisj p hp q hq hpq
    _ ≤ I.slots.card := by
        refine Finset.card_le_card ?_
        rw [Finset.biUnion_subset]
        exact hsub

/-! ### Phase (D): Balance Repair Potential Identity & Termination (`main.tex:219-231`) -/

/-- Net balance-repair surrogate gain `\Delta(s)` of moving slot `s` from `pMax` to `pMin`
(`main.tex:223-227`). -/
def deltaShift [DecidableEq Slot] (I : MPIMInstance Slot User Prod)
    (alloc : Prod → Finset Slot) (pMax pMin : Prod) (s : Slot) : ℝ :=
  I.removalLoss pMin (alloc pMin) s - I.removalLoss pMax (alloc pMax) s

/-- Reassigning a slot `s ∈ alloc pMax` preserves `alloc p ⊆ I.slots`. -/
theorem shiftSlot_subset_slots [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) {alloc : Prod → Finset Slot}
    (hsub : ∀ p ∈ I.products, alloc p ⊆ I.slots)
    {pMax pMin : Prod} (hpMax : pMax ∈ I.products) {s : Slot} (hs : s ∈ alloc pMax)
    {p : Prod} (hp : p ∈ I.products) :
    shiftSlot alloc pMax pMin s p ⊆ I.slots := by
  unfold shiftSlot
  split_ifs with h1 h2
  · exact (Finset.erase_subset s _).trans (hsub pMax hpMax)
  · subst h2
    rw [Finset.insert_subset_iff]
    exact ⟨hsub pMax hpMax hs, hsub p hp⟩
  · exact hsub p hp

/-- Reassigning a slot `s ∈ alloc pMax` preserves pairwise slot disjointness across `I.products`. -/
theorem shiftSlot_pairwise_disjoint [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) {alloc : Prod → Finset Slot}
    (hdisj : ∀ p ∈ I.products, ∀ q ∈ I.products, p ≠ q → Disjoint (alloc p) (alloc q))
    {pMax pMin : Prod} (hpMax : pMax ∈ I.products) {s : Slot} (hs : s ∈ alloc pMax)
    {p q : Prod} (hp : p ∈ I.products) (hq : q ∈ I.products) (hpq : p ≠ q) :
    Disjoint (shiftSlot alloc pMax pMin s p) (shiftSlot alloc pMax pMin s q) := by
  rw [Finset.disjoint_left]
  intro t htp htq
  have hmem : ∀ r ∈ I.products, t ∈ shiftSlot alloc pMax pMin s r →
      (r = pMax ∧ t ≠ s ∧ t ∈ alloc pMax) ∨
      (r ≠ pMax ∧ r = pMin ∧ (t = s ∨ t ∈ alloc pMin)) ∨
      (r ≠ pMax ∧ r ≠ pMin ∧ t ∈ alloc r) := by
    intro r _ hr
    unfold shiftSlot at hr
    by_cases h1 : r = pMax
    · simp only [h1, ↓reduceIte, Finset.mem_erase] at hr
      exact Or.inl ⟨h1, hr.1, hr.2⟩
    · by_cases h2 : r = pMin
      · simp only [h1, ↓reduceIte] at hr
        simp only [h2, ↓reduceIte, Finset.mem_insert] at hr
        exact Or.inr (Or.inl ⟨h1, h2, hr⟩)
      · simp only [h1, ↓reduceIte] at hr
        simp only [h2, ↓reduceIte] at hr
        exact Or.inr (Or.inr ⟨h1, h2, hr⟩)
  rcases hmem p hp htp with ⟨rfl, htne, htpA⟩ | ⟨hp1, rfl, rfl | htpA⟩ | ⟨hp1, _, htpA⟩ <;>
    rcases hmem q hq htq with ⟨rfl, htne', htqA⟩ | ⟨hq1, rfl, hts | htqA⟩ | ⟨hq1, _, htqA⟩
  · exact hpq rfl
  · exact htne hts
  · exact Finset.disjoint_left.1 (hdisj p hp q hq hpq) htpA htqA
  · exact Finset.disjoint_left.1 (hdisj p hp q hq hpq) htpA htqA
  · exact htne' rfl
  · exact hpq rfl
  · exact hpq rfl
  · exact Finset.disjoint_left.1 (hdisj pMax hpMax q hq (fun h => hq1 h.symm)) hs htqA
  · exact Finset.disjoint_left.1 (hdisj p hp q hq hpq) htpA htqA
  · exact hpq rfl
  · exact hpq rfl
  · exact Finset.disjoint_left.1 (hdisj p hp q hq hpq) htpA htqA
  · exact Finset.disjoint_left.1 (hdisj p hp q hq hpq) htpA htqA
  · exact Finset.disjoint_left.1 (hdisj p hp pMax hpMax hp1) htpA (hts ▸ hs)
  · exact Finset.disjoint_left.1 (hdisj p hp q hq hpq) htpA htqA
  · exact Finset.disjoint_left.1 (hdisj p hp q hq hpq) htpA htqA

/-- Reassigning a slot `s` from `pMax` to `pMin` preserves all product budgets whenever
`|\mathcal{S}_{p_{\min}}| < k_{p_{\min}}`. -/
theorem shiftSlot_budget_le [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) {alloc : Prod → Finset Slot}
    (hbud : ∀ p ∈ I.products, (alloc p).card ≤ I.budget p)
    {pMax pMin : Prod} (hpMax : pMax ∈ I.products)
    (hcap : (alloc pMin).card < I.budget pMin) (s : Slot)
    {p : Prod} (hp : p ∈ I.products) :
    (shiftSlot alloc pMax pMin s p).card ≤ I.budget p := by
  by_cases h1 : p = pMax
  · subst h1
    rw [shiftSlot_self]
    exact (Finset.card_le_card (Finset.erase_subset s _)).trans (hbud p hpMax)
  · by_cases h2 : p = pMin
    · subst h2
      rw [shiftSlot_target alloc h1]
      exact (Finset.card_insert_le s _).trans (Nat.succ_le_of_lt hcap)
    · rw [shiftSlot_of_ne alloc h1 h2]
      exact hbud p hp

/-- **Exact potential identity for Algorithm 1 Phase (D)**: moving `s ∈ alloc pMax` to `pMin ≠ pMax`
(with `s ∉ alloc pMin`) changes total surrogate influence `\sum_{i \in \mathcal{P}}
\widehat{\mathcal{I}}_i(\mathcal{S}_i)` by exactly `\Delta(s)` (`main.tex:223-230`). -/
theorem totalSurrogateInfluence_shift_sub [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (alloc : Prod → Finset Slot)
    {pMax pMin : Prod} (hpMax : pMax ∈ I.products) (hpMin : pMin ∈ I.products)
    (hne : pMax ≠ pMin) {s : Slot} (hsMax : s ∈ alloc pMax) (hsMin : s ∉ alloc pMin) :
    I.totalSurrogateInfluence (shiftSlot alloc pMax pMin s) -
      I.totalSurrogateInfluence alloc = I.deltaShift alloc pMax pMin s := by
  rw [totalSurrogateInfluence_eq, totalSurrogateInfluence_eq, ← Finset.sum_sub_distrib]
  have h1 : ∑ p ∈ I.products,
      (I.surrogateInfluence p (shiftSlot alloc pMax pMin s p) -
        I.surrogateInfluence p (alloc p)) =
      (I.surrogateInfluence pMax (shiftSlot alloc pMax pMin s pMax) -
        I.surrogateInfluence pMax (alloc pMax)) +
      ∑ p ∈ I.products.erase pMax,
        (I.surrogateInfluence p (shiftSlot alloc pMax pMin s p) -
          I.surrogateInfluence p (alloc p)) :=
    (Finset.add_sum_erase _ _ hpMax).symm
  have hpMin' : pMin ∈ I.products.erase pMax := Finset.mem_erase.2 ⟨hne.symm, hpMin⟩
  have h2 : ∑ p ∈ I.products.erase pMax,
      (I.surrogateInfluence p (shiftSlot alloc pMax pMin s p) -
        I.surrogateInfluence p (alloc p)) =
      (I.surrogateInfluence pMin (shiftSlot alloc pMax pMin s pMin) -
        I.surrogateInfluence pMin (alloc pMin)) +
      ∑ p ∈ (I.products.erase pMax).erase pMin,
        (I.surrogateInfluence p (shiftSlot alloc pMax pMin s p) -
          I.surrogateInfluence p (alloc p)) :=
    (Finset.add_sum_erase _ _ hpMin').symm
  have hrest : ∑ p ∈ (I.products.erase pMax).erase pMin,
      (I.surrogateInfluence p (shiftSlot alloc pMax pMin s p) -
        I.surrogateInfluence p (alloc p)) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have hneMin : p ≠ pMin := (Finset.mem_erase.1 hp).1
    have hneMax : p ≠ pMax := (Finset.mem_erase.1 (Finset.mem_erase.1 hp).2).1
    simp [shiftSlot, hneMax, hneMin]
  rw [h1, h2, hrest, add_zero]
  have hMaxVal : shiftSlot alloc pMax pMin s pMax = (alloc pMax).erase s := by
    simp [shiftSlot]
  have hMinVal : shiftSlot alloc pMax pMin s pMin = insert s (alloc pMin) := by
    simp [shiftSlot, hne.symm]
  rw [hMaxVal, hMinVal]
  have hloss := I.surrogateInfluence_sub_erase pMax hsMax
  have hgain := I.surrogateInfluence_insert_sub pMin hsMin
  rw [deltaShift]
  linarith

/-- One literal iteration of Algorithm 1 Phase (D) (`main.tex:220-231`): while an imbalance
`|\widehat{\mathcal{I}}_i - \widehat{\mathcal{I}}_j| > \theta` exists, pick extreme products
`pMax`, `pMin` and a slot `s ∈ alloc pMax` maximizing `\Delta(s)` with `\Delta(s) > 0`, and
reassign `s` from `pMax` to `pMin`. -/
def LiteralPhaseDStep [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (alloc alloc' : Prod → Finset Slot) : Prop :=
  ∃ (pMax pMin : Prod) (slot : Slot),
    pMax ∈ I.products ∧
    pMin ∈ I.products ∧
    (∀ p ∈ I.products, I.surrogateInfluence p (alloc p) ≤
      I.surrogateInfluence pMax (alloc pMax)) ∧
    (∀ p ∈ I.products, I.surrogateInfluence pMin (alloc pMin) ≤
      I.surrogateInfluence p (alloc p)) ∧
    I.theta < I.surrogateInfluence pMax (alloc pMax) - I.surrogateInfluence pMin (alloc pMin) ∧
    slot ∈ alloc pMax ∧
    (∀ t ∈ alloc pMax, I.deltaShift alloc pMax pMin t ≤ I.deltaShift alloc pMax pMin slot) ∧
    0 < I.deltaShift alloc pMax pMin slot ∧
    alloc' = shiftSlot alloc pMax pMin slot

/-- **Exact termination of literal Algorithm 1 Phase (D)**: starting from any pairwise disjoint
allocation inside `I.slots`, there is no infinite execution of `LiteralPhaseDStep`, because total
surrogate influence strictly increases at every step over a finite set of reachable allocations. -/
theorem literalPhaseD_no_infinite_chain [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (f : ℕ → (Prod → Finset Slot))
    (hsub0 : ∀ p ∈ I.products, f 0 p ⊆ I.slots)
    (hdisj0 : ∀ p ∈ I.products, ∀ q ∈ I.products, p ≠ q → Disjoint (f 0 p) (f 0 q))
    (hstep : ∀ n, I.LiteralPhaseDStep (f n) (f (n + 1))) : False := by
  have hinv : ∀ n,
      (∀ p ∈ I.products, f n p ⊆ I.slots) ∧
      (∀ p ∈ I.products, ∀ q ∈ I.products, p ≠ q → Disjoint (f n p) (f n q)) := by
    intro n
    induction n with
    | zero => exact ⟨hsub0, hdisj0⟩
    | succ n ih =>
      obtain ⟨pMax, pMin, s, hpMax, _, _, _, _, hsMem, _, _, hnext⟩ := hstep n
      rw [hnext]
      exact ⟨fun p hp => I.shiftSlot_subset_slots ih.1 hpMax hsMem hp,
        fun p hp q hq hpq => I.shiftSlot_pairwise_disjoint ih.2 hpMax hsMem hp hq hpq⟩
  have hlt : ∀ n, I.totalSurrogateInfluence (f n) < I.totalSurrogateInfluence (f (n + 1)) := by
    intro n
    obtain ⟨pMax, pMin, s, hpMax, hpMin, _, _, himb, hsMem, _, hpos, hnext⟩ := hstep n
    have hne : pMax ≠ pMin := by
      rintro rfl
      have hth := I.theta_nonneg
      linarith
    have hsNotMin : s ∉ f n pMin :=
      Finset.disjoint_left.1 ((hinv n).2 pMax hpMax pMin hpMin hne) hsMem
    have hdiff := I.totalSurrogateInfluence_shift_sub (f n) hpMax hpMin hne hsMem hsNotMin
    rw [← hnext] at hdiff
    linarith
  have hstrict : StrictMono (fun n => I.totalSurrogateInfluence (f n)) :=
    strictMono_nat_of_lt_succ hlt
  let g : ℕ → ((p : I.products) → I.slots.powerset) := fun n p =>
    ⟨f n p.1, Finset.mem_powerset.2 ((hinv n).1 p.1 p.2)⟩
  obtain ⟨i, j, hij, hgeq⟩ := Finite.exists_ne_map_eq_of_infinite g
  have htotEq : I.totalSurrogateInfluence (f i) = I.totalSurrogateInfluence (f j) := by
    rw [totalSurrogateInfluence_eq, totalSurrogateInfluence_eq]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hfp : f i p = f j p := congrArg Subtype.val (congrFun hgeq ⟨p, hp⟩)
    rw [hfp]
  exact hij (hstrict.injective htotEq)

/-! ### Repaired Algorithm 1 (`TimeM ℕ`) and Theorem 2 (`\label{Th:CA2}`, `main.tex:235-242`) -/

private noncomputable def argMaxSurrogate (I : MPIMInstance Slot User Prod)
    (alloc : Prod → Finset Slot) (hP : I.products.Nonempty) : Prod :=
  Classical.choose
    (Finset.exists_max_image I.products (fun p => I.surrogateInfluence p (alloc p)) hP)

private theorem argMaxSurrogate_mem (I : MPIMInstance Slot User Prod)
    (alloc : Prod → Finset Slot) (hP : I.products.Nonempty) :
    I.argMaxSurrogate alloc hP ∈ I.products :=
  (Classical.choose_spec
    (Finset.exists_max_image I.products (fun p => I.surrogateInfluence p (alloc p)) hP)).1

private noncomputable def argMinSurrogate (I : MPIMInstance Slot User Prod)
    (alloc : Prod → Finset Slot) (hP : I.products.Nonempty) : Prod :=
  Classical.choose
    (Finset.exists_min_image I.products (fun p => I.surrogateInfluence p (alloc p)) hP)

private noncomputable def bestDeltaSlot [DecidableEq Slot] (I : MPIMInstance Slot User Prod)
    (alloc : Prod → Finset Slot) (pMax pMin : Prod) (cands : Finset Slot) (hc : cands.Nonempty) :
    Slot :=
  Classical.choose (Finset.exists_max_image cands (fun t => I.deltaShift alloc pMax pMin t) hc)

private theorem bestDeltaSlot_mem [DecidableEq Slot] (I : MPIMInstance Slot User Prod)
    (alloc : Prod → Finset Slot) (pMax pMin : Prod) (cands : Finset Slot) (hc : cands.Nonempty) :
    I.bestDeltaSlot alloc pMax pMin cands hc ∈ cands :=
  (Classical.choose_spec
    (Finset.exists_max_image cands (fun t => I.deltaShift alloc pMax pMin t) hc)).1

/-- One repaired Phase (D) iteration guarded by both `|\mathcal{S}_{p_{\min}}| < k_{p_{\min}}`
(preventing budget overflow) and `s \notin \text{moved}` (enforcing at most one move per slot). -/
noncomputable def phaseDRepairedLoop [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (dBar : ℕ) :
    ℕ → Finset Slot → (Prod → Finset Slot) → TimeM ℕ (Prod → Finset Slot)
  | 0, _, alloc => pure alloc
  | fuel + 1, moved, alloc =>
    if hP : I.products.Nonempty then
      let pMax := I.argMaxSurrogate alloc hP
      let pMin := I.argMinSurrogate alloc hP
      if I.theta < I.surrogateInfluence pMax (alloc pMax) -
          I.surrogateInfluence pMin (alloc pMin) then
        if (alloc pMin).card < I.budget pMin then
          if hc : ((alloc pMax) \ moved).Nonempty then
            let s := I.bestDeltaSlot alloc pMax pMin ((alloc pMax) \ moved) hc
            if 0 < I.deltaShift alloc pMax pMin s then
              do
                TimeM.tick (dBar * I.products.card)
                I.phaseDRepairedLoop dBar fuel (insert s moved) (shiftSlot alloc pMax pMin s)
            else pure alloc
          else pure alloc
        else pure alloc
      else pure alloc
    else pure alloc

/-- Repaired Algorithm 1 (`\label{alg:lp-rounding}`, `main.tex:183-233`) instrumented in
`Cslib.Algorithms.Lean.TimeM ℕ`:
1. Solves the LP relaxation (`lpSolveTime` ticks);
2. Phase (A): applies rounded labels `L` (`|\mathcal{BS}| \cdot \ell` ticks);
3. Phase (B): repairs budgets (`|\mathcal{BS}| \cdot \ell` ticks under maintained marginal losses);
4. Phase (C): computes surrogate influences (`|\mathcal{BS}| \cdot \bar{d} \cdot \ell` ticks);
5. Phase (D): executes up to `|\mathcal{BS}|` budget-guarded, move-once shifts
   (`\bar{d} \cdot \ell` ticks per shift). -/
noncomputable def alg1LPRoundingM [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (lpSolveTime dBar : ℕ)
    (L : Slot → Option Prod) : TimeM ℕ (Prod → Finset Slot) := do
  TimeM.tick lpSolveTime
  TimeM.tick (I.slots.card * I.products.card)
  let allocA := I.allocOfLabels L
  TimeM.tick (I.slots.card * I.products.card)
  let allocB := I.budgetRepair allocA
  TimeM.tick (I.slots.card * dBar * I.products.card)
  I.phaseDRepairedLoop dBar I.slots.card ∅ allocB

private theorem phaseDRepairedLoop_invariants [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (dBar : ℕ) :
    ∀ fuel moved alloc,
      (∀ p ∈ I.products, alloc p ⊆ I.slots) →
      (∀ p ∈ I.products, (alloc p).card ≤ I.budget p) →
      (∀ p ∈ I.products, ∀ q ∈ I.products, p ≠ q → Disjoint (alloc p) (alloc q)) →
      let res := (I.phaseDRepairedLoop dBar fuel moved alloc).ret
      (∀ p ∈ I.products, res p ⊆ I.slots) ∧
      (∀ p ∈ I.products, (res p).card ≤ I.budget p) ∧
      (∀ p ∈ I.products, ∀ q ∈ I.products, p ≠ q → Disjoint (res p) (res q))
  | 0, _, alloc, hsub, hbud, hdisj => by
    simpa [phaseDRepairedLoop] using ⟨hsub, hbud, hdisj⟩
  | fuel + 1, moved, alloc, hsub, hbud, hdisj => by
    dsimp only
    unfold phaseDRepairedLoop
    by_cases hP : I.products.Nonempty
    · simp only [hP, ↓reduceDIte]
      set pMax := I.argMaxSurrogate alloc hP
      set pMin := I.argMinSurrogate alloc hP
      by_cases himb : I.theta < I.surrogateInfluence pMax (alloc pMax) -
          I.surrogateInfluence pMin (alloc pMin)
      · simp only [himb, ↓reduceIte]
        by_cases hcap : (alloc pMin).card < I.budget pMin
        · simp only [hcap, ↓reduceIte]
          by_cases hc : ((alloc pMax) \ moved).Nonempty
          · simp only [hc, ↓reduceDIte]
            set s := I.bestDeltaSlot alloc pMax pMin ((alloc pMax) \ moved) hc
            by_cases hpos : 0 < I.deltaShift alloc pMax pMin s
            · simp only [hpos, ↓reduceIte, TimeM.ret_bind]
              have hpMax : pMax ∈ I.products := I.argMaxSurrogate_mem alloc hP
              have hsCand : s ∈ (alloc pMax) \ moved :=
                I.bestDeltaSlot_mem alloc pMax pMin ((alloc pMax) \ moved) hc
              have hsMax : s ∈ alloc pMax := (Finset.mem_sdiff.1 hsCand).1
              refine I.phaseDRepairedLoop_invariants dBar fuel (insert s moved)
                (shiftSlot alloc pMax pMin s) ?_ ?_ ?_
              · exact fun p hp => I.shiftSlot_subset_slots hsub hpMax hsMax hp
              · intro p hp
                unfold shiftSlot
                split_ifs with h1 h2
                · subst h1
                  exact (Finset.card_le_card (Finset.erase_subset s _)).trans (hbud pMax hpMax)
                · subst h2
                  exact (Finset.card_insert_le s _).trans (Nat.succ_le_of_lt hcap)
                · exact hbud p hp
              · exact fun p hp q hq hpq =>
                  I.shiftSlot_pairwise_disjoint hdisj hpMax hsMax hp hq hpq
            · simp only [hpos, ↓reduceIte, TimeM.ret_pure]; exact ⟨hsub, hbud, hdisj⟩
          · simp only [hc, ↓reduceDIte, TimeM.ret_pure]; exact ⟨hsub, hbud, hdisj⟩
        · simp only [hcap, ↓reduceIte, TimeM.ret_pure]; exact ⟨hsub, hbud, hdisj⟩
      · simp only [himb, ↓reduceIte, TimeM.ret_pure]; exact ⟨hsub, hbud, hdisj⟩
    · simp only [hP, ↓reduceDIte, TimeM.ret_pure]; exact ⟨hsub, hbud, hdisj⟩

private theorem phaseDRepairedLoop_time_le [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (dBar : ℕ) :
    ∀ fuel moved alloc,
      (I.phaseDRepairedLoop dBar fuel moved alloc).time ≤ fuel * (dBar * I.products.card)
  | 0, _, _ => by simp [phaseDRepairedLoop]
  | fuel + 1, moved, alloc => by
    unfold phaseDRepairedLoop
    by_cases hP : I.products.Nonempty
    · simp only [hP, ↓reduceDIte]
      set pMax := I.argMaxSurrogate alloc hP
      set pMin := I.argMinSurrogate alloc hP
      by_cases himb : I.theta < I.surrogateInfluence pMax (alloc pMax) -
          I.surrogateInfluence pMin (alloc pMin)
      · simp only [himb, ↓reduceIte]
        by_cases hcap : (alloc pMin).card < I.budget pMin
        · simp only [hcap, ↓reduceIte]
          by_cases hc : ((alloc pMax) \ moved).Nonempty
          · simp only [hc, ↓reduceDIte]
            set s := I.bestDeltaSlot alloc pMax pMin ((alloc pMax) \ moved) hc
            by_cases hpos : 0 < I.deltaShift alloc pMax pMin s
            · simp only [hpos, ↓reduceIte, TimeM.time_bind, TimeM.time_tick]
              have ih := I.phaseDRepairedLoop_time_le dBar fuel
                (insert s moved) (shiftSlot alloc pMax pMin s)
              calc
                dBar * I.products.card +
                    (I.phaseDRepairedLoop dBar fuel (insert s moved)
                      (shiftSlot alloc pMax pMin s)).time
                  ≤ dBar * I.products.card + fuel * (dBar * I.products.card) :=
                    Nat.add_le_add_left ih _
                _ = (fuel + 1) * (dBar * I.products.card) := by ring
            · simp [hpos]
          · simp [hc]
        · simp [hcap]
      · simp [himb]
    · simp [hP]

/-- Repaired Algorithm 1 unconditionally preserves slot validity, product budgets, and pairwise
disjointness on every label realization `L`. -/
theorem alg1LPRoundingM_invariants [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (lpSolveTime dBar : ℕ) (L : Slot → Option Prod) :
    let res := (I.alg1LPRoundingM lpSolveTime dBar L).ret
    (∀ p ∈ I.products, res p ⊆ I.slots) ∧
    (∀ p ∈ I.products, (res p).card ≤ I.budget p) ∧
    (∀ p ∈ I.products, ∀ q ∈ I.products, p ≠ q → Disjoint (res p) (res q)) := by
  simp only [alg1LPRoundingM, TimeM.ret_bind]
  refine I.phaseDRepairedLoop_invariants dBar I.slots.card ∅ _ ?_ ?_ ?_
  · exact fun p _ => (I.budgetRepair_subset _ p).trans (I.allocOfLabels_subset_slots L p)
  · exact fun p hp => I.budgetRepair_budget_le _ hp
  · exact fun p hp q hq hpq =>
      I.budgetRepair_pairwise_disjoint (fun a _ b _ hab => I.allocOfLabels_pairwise_disjoint L hab)
        hp hq hpq

/-- **Theorem 2 (`\label{Th:CA2}`, `main.tex:240-242`), Time Bound**: the total instrumented time
of repaired Algorithm 1 is bounded by
`lpSolveTime + 2 * |\mathcal{BS}| * \ell + 2 * |\mathcal{BS}| * \bar{d} * \ell`. -/
theorem theorem_CA2_time [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (lpSolveTime dBar : ℕ) (L : Slot → Option Prod) :
    (I.alg1LPRoundingM lpSolveTime dBar L).time ≤
      lpSolveTime + 2 * I.slots.card * I.products.card +
        2 * I.slots.card * dBar * I.products.card := by
  simp only [alg1LPRoundingM, TimeM.time_bind, TimeM.time_tick]
  let allocB := I.budgetRepair (I.allocOfLabels L)
  have hD := I.phaseDRepairedLoop_time_le dBar I.slots.card ∅ allocB
  calc
    lpSolveTime + (I.slots.card * I.products.card +
        (I.slots.card * I.products.card +
          (I.slots.card * dBar * I.products.card +
            (I.phaseDRepairedLoop dBar I.slots.card ∅ allocB).time)))
      ≤ lpSolveTime + (I.slots.card * I.products.card +
          (I.slots.card * I.products.card +
            (I.slots.card * dBar * I.products.card +
              I.slots.card * (dBar * I.products.card)))) := by
        omega
    _ = lpSolveTime + 2 * I.slots.card * I.products.card +
          2 * I.slots.card * dBar * I.products.card := by
        ring

/-- **Theorem 2, Unified Asymptotic Time Form**: when `\bar{d} \ge 1`, the total
running time of repaired Algorithm 1 satisfies
`time \le lpSolveTime + 4 * |\mathcal{BS}| * \ell * \bar{d}`
(`O(LP-solve + |\mathcal{BS}|\ell\bar{d})`). -/
theorem theorem_CA2_time_of_dBar_pos [DecidableEq Slot] [DecidableEq Prod]
    (I : MPIMInstance Slot User Prod) (lpSolveTime : ℕ) {dBar : ℕ} (hd : 1 ≤ dBar)
    (L : Slot → Option Prod) :
    (I.alg1LPRoundingM lpSolveTime dBar L).time ≤
      lpSolveTime + 4 * (I.slots.card * I.products.card * dBar) := by
  have h := I.theorem_CA2_time lpSolveTime dBar L
  have h1 : I.slots.card * I.products.card ≤ I.slots.card * I.products.card * dBar :=
    Nat.le_mul_of_pos_right _ hd
  have h1' : 2 * I.slots.card * I.products.card ≤ 2 * (I.slots.card * I.products.card * dBar) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 2 h1
  have h2 : 2 * I.slots.card * dBar * I.products.card =
      2 * (I.slots.card * I.products.card * dBar) := by
    ring
  omega

end MPIMInstance

/-- Exact working-space accounting for Algorithm 1 (`main.tex:238`): fractional LP variables `x^*`
(`|\mathcal{BS}|\ell`), integral slot allocation sets (`|\mathcal{BS}|`), and user-specific
influence/coverage table (`|\mathcal{U}|\ell`). -/
def alg1WorkingSpace (numSlots numUsers numProds : ℕ) : ℕ :=
  numSlots * numProds + numSlots + numUsers * numProds

/-- **Theorem 2, Unconditional Space Bound**: for `\ell \ge 1`, Algorithm 1 uses
at most `2 * (|\mathcal{BS}|\ell) + |\mathcal{U}|\ell` space
(`O(|\mathcal{BS}|\ell + |\mathcal{U}|\ell)`, `main.tex:238`). -/
theorem theorem_CA2_space_general (numSlots numUsers : ℕ) {numProds : ℕ} (hl : 1 ≤ numProds) :
    alg1WorkingSpace numSlots numUsers numProds ≤
      2 * (numSlots * numProds) + numUsers * numProds := by
  rw [alg1WorkingSpace]
  have h1 : numSlots ≤ numSlots * numProds := Nat.le_mul_of_pos_right numSlots hl
  omega

/-- **Theorem 2, Conditional Space Bound (`main.tex:238, 241`)**: when
`|\mathcal{U}| \le c \cdot |\mathcal{BS}|` and `\ell \ge 1`, Algorithm 1's space simplifies to
`(c + 2) * (|\mathcal{BS}| * \ell) = O(|\mathcal{BS}|\ell)`. -/
theorem theorem_CA2_space (numSlots numUsers c : ℕ) {numProds : ℕ} (hl : 1 ≤ numProds)
    (hu : numUsers ≤ c * numSlots) :
    alg1WorkingSpace numSlots numUsers numProds ≤ (c + 2) * (numSlots * numProds) := by
  have hgen := theorem_CA2_space_general numSlots numUsers hl
  have hmul : numUsers * numProds ≤ (c * numSlots) * numProds := Nat.mul_le_mul_right numProds hu
  calc
    alg1WorkingSpace numSlots numUsers numProds
      ≤ 2 * (numSlots * numProds) + numUsers * numProds := hgen
    _ ≤ 2 * (numSlots * numProds) + (c * numSlots) * numProds := Nat.add_le_add_left hmul _
    _ = (c + 2) * (numSlots * numProds) := by ring

/-! ### Formalization Note Counterexamples for Algorithm 1 (`main.tex:229, 236, 238`) -/

/-- **Formalization Note Counterexample 1 (`main.tex:229`)**: literal Phase (D) of Algorithm 1
omits a budget check `|\mathcal{S}_{p_{\min}}| < k_{p_{\min}}`, so a single beneficial shift can
strictly violate `pMin`'s budget constraint. -/
theorem alg1_literal_phaseD_violates_budget :
    ∃ (I : MPIMInstance (Fin 2) (Fin 2) (Fin 2)) (alloc alloc' : Fin 2 → Finset (Fin 2)),
      (∀ p ∈ I.products, alloc p ⊆ I.slots) ∧
      (∀ p ∈ I.products, (alloc p).card ≤ I.budget p) ∧
      (∀ p ∈ I.products, ∀ q ∈ I.products, p ≠ q → Disjoint (alloc p) (alloc q)) ∧
      I.LiteralPhaseDStep alloc alloc' ∧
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
  have hI0 : I.surrogateInfluence 0 (alloc 0) = 1 / 2 := by
    rw [MPIMInstance.surrogateInfluence_eq]
    norm_num [I, alloc, prob]
  have hI1 : I.surrogateInfluence 1 (alloc 1) = 1 / 10 := by
    rw [MPIMInstance.surrogateInfluence_eq]
    norm_num [I, alloc, prob]
  have hdelta : I.deltaShift alloc 0 1 0 = 3 / 10 := by
    rw [MPIMInstance.deltaShift, MPIMInstance.removalLoss, MPIMInstance.removalLoss]
    simp only [I, alloc, Finset.sum_singleton, MPIMInstance.deltaUser]
    have her0 : ({(0 : Fin 2)} : Finset (Fin 2)).erase 0 = ∅ := by decide
    have her1 : ({(1 : Fin 2)} : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [her0, her1]
    norm_num [prob]
  have hp2 : ∀ p : Fin 2, p = 0 ∨ p = 1 := fun p => by fin_cases p <;> simp
  refine ⟨I, alloc, alloc', ?_, ?_, ?_, ?_, 1, Finset.mem_univ _, ?_⟩
  · intro _ _; exact Finset.subset_univ _
  · intro p _; simp [I, alloc]
  · intro p _ q _ hpq; simp [alloc, hpq]
  · refine ⟨0, 1, 0, Finset.mem_univ _, Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · intro p _
      rcases hp2 p with rfl | rfl
      · exact le_rfl
      · rw [hI0, hI1]; norm_num
    · intro p _
      rcases hp2 p with rfl | rfl
      · rw [hI0, hI1]; norm_num
      · exact le_rfl
    · rw [hI0, hI1]; norm_num [I]
    · simp [alloc]
    · intro t ht
      have ht0 : t = 0 := by simpa [alloc] using ht
      subst ht0; exact le_rfl
    · rw [hdelta]; norm_num
  · have hcard : (alloc' 1).card = 2 := by
      change (insert (0 : Fin 2) {(1 : Fin 2)} : Finset (Fin 2)).card = 2
      decide
    rw [hcard]
    norm_num [I]

/-- **Formalization Note Counterexample 2 (`main.tex:236`)**: literal Phase (D) of Algorithm 1 can
move the same slot more than once across consecutive strictly-improving shifts, refuting the claim
that "each slot may be moved once" without an explicit move-once guard. -/
theorem alg1_literal_phaseD_slot_moves_twice :
    ∃ (I : MPIMInstance (Fin 4) (Fin 3) (Fin 3))
      (alloc₀ alloc₁ alloc₂ : Fin 3 → Finset (Fin 4))
      (s : Fin 4) (p₀ p₁ p₂ : Fin 3),
      p₀ ≠ p₁ ∧ p₁ ≠ p₂ ∧ p₀ ≠ p₂ ∧
      s ∈ alloc₀ p₀ ∧ s ∈ alloc₁ p₁ ∧ s ∈ alloc₂ p₂ ∧
      I.LiteralPhaseDStep alloc₀ alloc₁ ∧
      I.LiteralPhaseDStep alloc₁ alloc₂ := by
  let prob : Fin 4 → Fin 3 → ℝ := fun s u =>
    match s.1, u.1 with
    | 0, 0 => 1 / 5
    | 0, 1 => 1 / 2
    | 0, 2 => 9 / 10
    | 1, 0 => 1 / 20
    | 2, 1 => 1 / 100
    | 3, 2 => 1 / 50
    | _, _ => 0
  let I : MPIMInstance (Fin 4) (Fin 3) (Fin 3) :=
    { slots := Finset.univ
      users := Finset.univ
      products := Finset.univ
      relevantUsers := fun p => {p}
      relevantUsers_subset := fun _ _ => Finset.subset_univ _
      prob := prob
      prob_mem_Icc := by
        intro s u
        fin_cases s <;> fin_cases u <;> constructor <;> norm_num [prob]
      budget := fun _ => 4
      budget_pos := fun _ _ => by omega
      theta := 1 / 10
      theta_nonneg := by norm_num }
  let alloc₀ : Fin 3 → Finset (Fin 4) := fun p =>
    match p.1 with
    | 0 => {0, 1}
    | 1 => {2}
    | _ => {3}
  let alloc₁ : Fin 3 → Finset (Fin 4) := shiftSlot alloc₀ 0 1 0
  let alloc₂ : Fin 3 → Finset (Fin 4) := shiftSlot alloc₁ 1 2 0
  have ha0_0 : alloc₀ 0 = {0, 1} := rfl
  have ha0_1 : alloc₀ 1 = {2} := rfl
  have ha0_2 : alloc₀ 2 = {3} := rfl
  have ha1_0 : alloc₁ 0 = {1} := by
    change ({(0 : Fin 4), 1} : Finset (Fin 4)).erase 0 = {1}; decide
  have ha1_1 : alloc₁ 1 = {0, 2} := by
    change insert (0 : Fin 4) {(2 : Fin 4)} = {0, 2}; decide
  have ha1_2 : alloc₁ 2 = {3} := by
    simp [alloc₁, shiftSlot, ha0_2]
  have h0_0 : I.surrogateInfluence 0 (alloc₀ 0) = 1 / 4 := by
    rw [ha0_0, MPIMInstance.surrogateInfluence_eq]
    simp only [I, Finset.sum_singleton]
    rw [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
    norm_num [prob]
  have h0_1 : I.surrogateInfluence 1 (alloc₀ 1) = 1 / 100 := by
    rw [ha0_1, MPIMInstance.surrogateInfluence_eq]
    norm_num [I, prob]
  have h0_2 : I.surrogateInfluence 2 (alloc₀ 2) = 1 / 50 := by
    rw [ha0_2, MPIMInstance.surrogateInfluence_eq]
    norm_num [I, prob]
  have h1_0 : I.surrogateInfluence 0 (alloc₁ 0) = 1 / 20 := by
    rw [ha1_0, MPIMInstance.surrogateInfluence_eq]
    norm_num [I, prob]
  have h1_1 : I.surrogateInfluence 1 (alloc₁ 1) = 51 / 100 := by
    rw [ha1_1, MPIMInstance.surrogateInfluence_eq]
    simp only [I, Finset.sum_singleton]
    rw [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2)]
    norm_num [prob]
  have h1_2 : I.surrogateInfluence 2 (alloc₁ 2) = 1 / 50 := by
    rw [ha1_2, MPIMInstance.surrogateInfluence_eq]
    norm_num [I, prob]
  have hd0_0 : I.deltaShift alloc₀ 0 1 0 = 3 / 10 := by
    rw [MPIMInstance.deltaShift, MPIMInstance.removalLoss, MPIMInstance.removalLoss, ha0_0, ha0_1]
    simp only [I, Finset.sum_singleton, MPIMInstance.deltaUser]
    have he1 : ({(2 : Fin 4)} : Finset (Fin 4)).erase 0 = {2} := by decide
    have he0 : ({(0 : Fin 4), 1} : Finset (Fin 4)).erase 0 = {1} := by decide
    rw [he1, he0]
    norm_num [prob]
  have hd0_1 : I.deltaShift alloc₀ 0 1 1 = -(1 / 20) := by
    rw [MPIMInstance.deltaShift, MPIMInstance.removalLoss, MPIMInstance.removalLoss, ha0_0, ha0_1]
    simp only [I, Finset.sum_singleton, MPIMInstance.deltaUser]
    have he1 : ({(2 : Fin 4)} : Finset (Fin 4)).erase 1 = {2} := by decide
    have he0 : ({(0 : Fin 4), 1} : Finset (Fin 4)).erase 1 = {0} := by decide
    rw [he1, he0]
    norm_num [prob]
  have hd1_0 : I.deltaShift alloc₁ 1 2 0 = 2 / 5 := by
    rw [MPIMInstance.deltaShift, MPIMInstance.removalLoss, MPIMInstance.removalLoss, ha1_1, ha1_2]
    simp only [I, Finset.sum_singleton, MPIMInstance.deltaUser]
    have he2 : ({(3 : Fin 4)} : Finset (Fin 4)).erase 0 = {3} := by decide
    have he1 : ({(0 : Fin 4), 2} : Finset (Fin 4)).erase 0 = {2} := by decide
    rw [he2, he1]
    norm_num [prob]
  have hd1_2 : I.deltaShift alloc₁ 1 2 2 = -(1 / 100) := by
    rw [MPIMInstance.deltaShift, MPIMInstance.removalLoss, MPIMInstance.removalLoss, ha1_1, ha1_2]
    simp only [I, Finset.sum_singleton, MPIMInstance.deltaUser]
    have he2 : ({(3 : Fin 4)} : Finset (Fin 4)).erase 2 = {3} := by decide
    have he1 : ({(0 : Fin 4), 2} : Finset (Fin 4)).erase 2 = {0} := by decide
    rw [he2, he1]
    norm_num [prob]
  have hp3 : ∀ p : Fin 3, p = 0 ∨ p = 1 ∨ p = 2 := fun p => by fin_cases p <;> simp
  refine ⟨I, alloc₀, alloc₁, alloc₂, 0, 0, 1, 2, by decide, by decide, by decide,
    by rw [ha0_0]; simp, by rw [ha1_1]; simp, by simp [alloc₂], ?_, ?_⟩
  · refine ⟨0, 1, 0, Finset.mem_univ _, Finset.mem_univ _, ?_, ?_, ?_, by rw [ha0_0]; simp, ?_, ?_,
      rfl⟩
    · intro p _
      rcases hp3 p with rfl | rfl | rfl
      · exact le_rfl
      · rw [h0_0, h0_1]; norm_num
      · rw [h0_0, h0_2]; norm_num
    · intro p _
      rcases hp3 p with rfl | rfl | rfl
      · rw [h0_0, h0_1]; norm_num
      · exact le_rfl
      · rw [h0_1, h0_2]; norm_num
    · rw [h0_0, h0_1]; norm_num [I]
    · intro t ht
      rw [ha0_0] at ht
      have hcases : t = 0 ∨ t = 1 := by simpa using ht
      rcases hcases with rfl | rfl
      · exact le_rfl
      · rw [hd0_0, hd0_1]; norm_num
    · rw [hd0_0]; norm_num
  · refine ⟨1, 2, 0, Finset.mem_univ _, Finset.mem_univ _, ?_, ?_, ?_, by rw [ha1_1]; simp, ?_, ?_,
      rfl⟩
    · intro p _
      rcases hp3 p with rfl | rfl | rfl
      · rw [h1_0, h1_1]; norm_num
      · exact le_rfl
      · rw [h1_1, h1_2]; norm_num
    · intro p _
      rcases hp3 p with rfl | rfl | rfl
      · rw [h1_0, h1_2]; norm_num
      · rw [h1_1, h1_2]; norm_num
      · exact le_rfl
    · rw [h1_1, h1_2]; norm_num [I]
    · intro t ht
      rw [ha1_1] at ht
      have hcases : t = 0 ∨ t = 2 := by simpa using ht
      rcases hcases with rfl | rfl
      · exact le_rfl
      · rw [hd1_0, hd1_2]; norm_num
    · rw [hd1_0]; norm_num

/-- **Formalization Note Counterexample 3 (`main.tex:238`)**:
`|\mathcal{BS}|\ell + |\mathcal{U}|\ell` is not `O(|\mathcal{BS}|\ell)` unconditionally — an
assumption `|\mathcal{U}| = O(|\mathcal{BS}|)` is required. -/
theorem alg1_space_not_O_bs_mul_l :
    ∀ C : ℕ, ∃ numSlots numUsers numProds : ℕ,
      0 < numSlots ∧ 0 < numProds ∧
      C * (numSlots * numProds) < alg1WorkingSpace numSlots numUsers numProds := by
  intro C
  refine ⟨1, C, 1, Nat.zero_lt_one, Nat.zero_lt_one, ?_⟩
  rw [alg1WorkingSpace]
  omega

end Papers.arxiv_2510_20600
