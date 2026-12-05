module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Rajibul Islam, Suman Banerjee,
   "Multi-product Influence Maximization in Billboard Advertisement", arXiv:2510.09050,
   https://arxiv.org/abs/2510.09050. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Billboard Advertisement Model and Multi-Product Slot Selection Problems

Core definitions and foundational properties from Section 2 of Dildar Ali,
Rajibul Islam, and Suman Banerjee, *Multi-product Influence Maximization in Billboard
Advertisement* (`arXiv:2510.09050`, `main.tex:122-226`).

## Main definitions

* `BillboardSlot`, `allSlots`: billboard slots `(b_id, [t, t + Δ])` (`Def:Slot`,
  `main.tex:128-131`).
* `TrajectoryEntry`: trajectory database records `(u_i, loc, [t_a, t_b], P(u_i))`
  (`main.tex:125`).
* `BillboardAdvertisement`: billboard and trajectory database model with slot sizes, locations,
  product-relevant users, and positive slot costs (`main.tex:124-158`).
* `influenceProb`: influence probability `Pr(s_j, u_i)` (`Def:Inf_Prob`, `main.tex:132-141`).
* `slotInfluence`: aggregate slot-set influence `I'(S)` (`Def:Influence`, `Eq:Equation`,
  `main.tex:143-150`).
* `productInfluence`: product-specific influence `I_j(S)` (`Def:Product_Influence`,
  `Eq:product_influence`, `main.tex:152-158`).
* `IsCommonFeasible`, `IsDisjointFeasible`, `IsDisjointBudgetFeasible`,
  `IsMultiSubmodularCoverFeasible`, `IsRSparse`, `IsGenMultiSubmodularCoverFeasible`:
  feasibility and sparsity notions for the four optimization problems in Section 2.4
  (`main.tex:169-226`).

## Main results

* `card_allSlots`: exact slot count `|BS| = m * (T / Δ)` when `Δ ∣ T` (`main.tex:131`).
* `influenceProb_mem_Icc`: `Pr(s, u) ∈ [0, 1]`.
* `monotone_slotInfluence`, `isSubmodular_slotInfluence`, `monotone_productInfluence`,
  `isSubmodular_productInfluence`: normalized monotonicity and submodularity (via
  `Cslib.Algorithms.Lean.Submodular.IsSubmodular`) of aggregate and product-specific influence.
* `sum_cost_activeSupport_le_mul`: `r`-sparsity cost projection inequality
  `∑ j, w(S_j) ≤ r * w(S)`.
-/

public section

open Cslib.Algorithms.Lean.Submodular

namespace Papers.arxiv_2510_09050

/-! ## Section 2.1–2.2: Billboard Slots and Trajectory Records -/

/-- A billboard slot `(b_id, [startTime, startTime + duration])` (`Def:Slot`,
`main.tex:128-130`). -/
@[ext]
structure BillboardSlot (BillboardId Time : Type*) where
  /-- Identifier of the physical billboard. -/
  billboardId : BillboardId
  /-- Start timestamp of the slot. -/
  startTime : Time
  /-- Fixed slot duration `Δ`. -/
  duration : Time
  deriving DecidableEq

/-- A trajectory database record `(u_i, loc, [t_a, t_b], P(u_i))` (`main.tex:125`). -/
@[ext]
structure TrajectoryEntry (User Loc Time Prod : Type*) where
  /-- User identifier `u_i`. -/
  user : User
  /-- Observed location of the user. -/
  loc : Loc
  /-- Interval start timestamp `t_a`. -/
  startTime : Time
  /-- Interval end timestamp `t_b`. -/
  endTime : Time
  /-- Set of products `P(u_i)` relevant to the user. -/
  products : Finset Prod

/-- The set `BS` of all billboard slots across `billboards` starting at
`t₁, t₁ + Δ, …, t₁ + (numSlots - 1) * Δ` (`main.tex:131`). -/
def allSlots {BillboardId : Type*} [DecidableEq BillboardId]
    (billboards : Finset BillboardId) (t₁ Δ numSlots : ℕ) :
    Finset (BillboardSlot BillboardId ℕ) :=
  (billboards ×ˢ Finset.range numSlots).image fun p => ⟨p.1, t₁ + p.2 * Δ, Δ⟩

/-- If `Δ > 0`, the total number of billboard slots over `numSlots = (t₂ - t₁) / Δ`
consecutive intervals of length `Δ` is `m * ((t₂ - t₁) / Δ)` (`main.tex:131`). -/
theorem card_allSlots {BillboardId : Type*} [DecidableEq BillboardId]
    (billboards : Finset BillboardId) (t₁ t₂ Δ : ℕ) (hΔ : 0 < Δ) :
    (allSlots billboards t₁ Δ ((t₂ - t₁) / Δ)).card =
      billboards.card * ((t₂ - t₁) / Δ) := by
  unfold allSlots
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_product, Finset.card_range]
  · intro p q hpq
    have h1 : p.1 = q.1 := congrArg BillboardSlot.billboardId hpq
    have h2 : t₁ + p.2 * Δ = t₁ + q.2 * Δ := congrArg BillboardSlot.startTime hpq
    have h3 : p.2 = q.2 := Nat.eq_of_mul_eq_mul_right hΔ (Nat.add_left_cancel h2)
    exact Prod.ext h1 h3

/-! ## Section 2.2: Billboard Advertisement Model and Influence Functions -/

/-- A billboard advertisement instance combining finite billboard slots `BS`, users `U`,
products `P`, slot locations and nonnegative sizes, user locations during each slot,
product-relevant user subsets `U_j ⊆ U`, and positive slot costs `w` (`main.tex:124-158`). -/
@[ext]
structure BillboardAdvertisement (Slot User Prod Loc : Type*) where
  /-- Finite set of all billboard slots `BS`. -/
  slots : Finset Slot
  /-- Finite set of all trajectory users `U`. -/
  users : Finset User
  /-- Finite set of products `P`. -/
  products : Finset Prod
  /-- Location `loc(s)` of each billboard slot. -/
  slotLoc : Slot → Loc
  /-- Display size `size(s)` of each billboard slot. -/
  slotSize : Slot → ℝ
  /-- User location `loc_{[t^s_s, t^f_s]}(u)` during slot `s`. -/
  userLocAt : User → Slot → Loc
  /-- Relevant user set `U_j` for each product `j`. -/
  relevantUsers : Prod → Finset User
  /-- Every product's relevant user set is contained in `U`. -/
  relevantUsers_subset : ∀ j, relevantUsers j ⊆ users
  /-- Slot sizes are nonnegative on `BS`. -/
  slotSize_nonneg : ∀ s ∈ slots, 0 ≤ slotSize s
  /-- Slot selection cost function `w : BS → ℝ⁺`. -/
  cost : Slot → ℝ
  /-- Slot costs are strictly positive on `BS`. -/
  cost_pos : ∀ s ∈ slots, 0 < cost s

section Influence

variable {Slot User Prod Loc : Type*}

/-- Maximum billboard slot size `max_{s_k ∈ BS} size(s_k)`, defaulting to `0` when `BS = ∅`. -/
noncomputable def maxSlotSize (ba : BillboardAdvertisement Slot User Prod Loc) : ℝ :=
  if h : ba.slots.Nonempty then ba.slots.sup' h ba.slotSize else 0

/-- When `ba.slots` is nonempty, `maxSlotSize ba` equals `ba.slots.sup' h ba.slotSize`. -/
theorem maxSlotSize_eq_sup' (ba : BillboardAdvertisement Slot User Prod Loc)
    (h : ba.slots.Nonempty) :
    maxSlotSize ba = ba.slots.sup' h ba.slotSize := by
  unfold maxSlotSize
  exact dite_eq_left h

/-- `maxSlotSize ba` is nonnegative. -/
theorem maxSlotSize_nonneg (ba : BillboardAdvertisement Slot User Prod Loc) :
    0 ≤ maxSlotSize ba := by
  unfold maxSlotSize
  split_ifs with h
  · obtain ⟨s, hs⟩ := h
    exact (ba.slotSize_nonneg s hs).trans (Finset.le_sup' ba.slotSize hs)
  · exact le_rfl

/-- Every slot in `ba.slots` has size at most `maxSlotSize ba`. -/
theorem slotSize_le_maxSlotSize (ba : BillboardAdvertisement Slot User Prod Loc)
    {s : Slot} (hs : s ∈ ba.slots) :
    ba.slotSize s ≤ maxSlotSize ba := by
  unfold maxSlotSize
  rw [dite_eq_left ⟨s, hs⟩]
  exact Finset.le_sup' ba.slotSize hs

/-- If some slot in `ba.slots` has strictly positive size, then `0 < maxSlotSize ba`. -/
theorem maxSlotSize_pos_of_exists (ba : BillboardAdvertisement Slot User Prod Loc)
    {s : Slot} (hs : s ∈ ba.slots) (hpos : 0 < ba.slotSize s) :
    0 < maxSlotSize ba :=
  hpos.trans_le (slotSize_le_maxSlotSize ba hs)

/-- Influence probability `Pr(s_j, u_i)` of slot `s_j` on user `u_i` (`Def:Inf_Prob`,
`main.tex:132-141`). Outside `ba.slots` the probability is `0`. -/
noncomputable def influenceProb [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc) (s : Slot) (u : User) : ℝ :=
  if s ∈ ba.slots ∧ ba.userLocAt u s = ba.slotLoc s then
    ba.slotSize s / maxSlotSize ba
  else
    0

/-- For `s ∈ ba.slots` with matching user and slot locations, `influenceProb` equals the
size ratio `size(s) / maxSlotSize ba`. -/
theorem influenceProb_of_loc_eq [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc) {s : Slot} {u : User}
    (hs : s ∈ ba.slots) (hloc : ba.userLocAt u s = ba.slotLoc s) :
    influenceProb ba s u = ba.slotSize s / maxSlotSize ba := by
  unfold influenceProb
  exact ite_eq_left ⟨hs, hloc⟩

/-- When user and slot locations differ, `influenceProb ba s u = 0`. -/
theorem influenceProb_of_loc_ne [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc) {s : Slot} {u : User}
    (hloc : ba.userLocAt u s ≠ ba.slotLoc s) :
    influenceProb ba s u = 0 := by
  unfold influenceProb
  exact ite_eq_right (fun h => hloc h.2)

/-- `influenceProb ba s u` always lies in `[0, 1]`. -/
theorem influenceProb_mem_Icc [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc) (s : Slot) (u : User) :
    influenceProb ba s u ∈ Set.Icc (0 : ℝ) 1 := by
  unfold influenceProb
  split_ifs with h
  · constructor
    · exact div_nonneg (ba.slotSize_nonneg s h.1) (maxSlotSize_nonneg ba)
    · rcases eq_or_lt_of_le (maxSlotSize_nonneg ba) with hm | hm
      · rw [← hm, div_zero]
        exact zero_le_one
      · exact (div_le_one hm).mpr (slotSize_le_maxSlotSize ba h.1)
  · exact ⟨le_rfl, zero_le_one⟩

/-- Single-user activation probability `1 - ∏_{s ∈ S} (1 - p(s, u))`. -/
def userInfluence (p : Slot → User → ℝ) (u : User) (S : Finset Slot) : ℝ :=
  1 - ∏ s ∈ S, (1 - p s u)

@[simp]
theorem userInfluence_empty (p : Slot → User → ℝ) (u : User) :
    userInfluence p u ∅ = 0 := by
  simp [userInfluence]

/-- The survival product `∏_{s ∈ S} (1 - p(s, u))` lies in `[0, 1]` when probabilities lie
in `[0, 1]`. -/
theorem prod_one_sub_mem_Icc {p : Slot → User → ℝ} {u : User}
    (hp : ∀ s, p s u ∈ Set.Icc (0 : ℝ) 1) (S : Finset Slot) :
    (∏ s ∈ S, (1 - p s u)) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.prod_nonneg fun s _ => sub_nonneg.mpr (hp s).2
  · exact Finset.prod_le_one₀ (fun s _ => sub_nonneg.mpr (hp s).2)
      (fun s _ => sub_le_self 1 (hp s).1)

/-- Single-user influence lies in `[0, 1]`. -/
theorem userInfluence_mem_Icc {p : Slot → User → ℝ} {u : User}
    (hp : ∀ s, p s u ∈ Set.Icc (0 : ℝ) 1) (S : Finset Slot) :
    userInfluence p u S ∈ Set.Icc (0 : ℝ) 1 := by
  have hprod := prod_one_sub_mem_Icc hp S
  unfold userInfluence
  exact ⟨sub_nonneg.mpr hprod.2, sub_le_self 1 hprod.1⟩

/-- The survival product is antitone in `S`. -/
theorem prod_one_sub_anti {p : Slot → User → ℝ} {u : User}
    (hp : ∀ s, p s u ∈ Set.Icc (0 : ℝ) 1) {A B : Finset Slot} (hAB : A ⊆ B) :
    ∏ s ∈ B, (1 - p s u) ≤ ∏ s ∈ A, (1 - p s u) := by
  classical
  have hsplit : ∏ s ∈ B, (1 - p s u) =
      (∏ s ∈ A, (1 - p s u)) * ∏ s ∈ B \ A, (1 - p s u) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAB]
  rw [hsplit]
  have hA := (prod_one_sub_mem_Icc hp A).1
  have hBA := (prod_one_sub_mem_Icc hp (B \ A)).2
  calc
    (∏ s ∈ A, (1 - p s u)) * ∏ s ∈ B \ A, (1 - p s u)
        ≤ (∏ s ∈ A, (1 - p s u)) * 1 := mul_le_mul_of_nonneg_left hBA hA
    _ = ∏ s ∈ A, (1 - p s u) := mul_one _

/-- Single-user influence is monotone in the slot subset `S`. -/
theorem monotone_userInfluence {p : Slot → User → ℝ} {u : User}
    (hp : ∀ s, p s u ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (userInfluence p u) := fun _ _ hAB => by
  unfold userInfluence
  linarith [prod_one_sub_anti hp hAB]

/-- Closed form of the marginal gain of adding slot `e ∉ S` for user `u`. -/
theorem marginalGain_userInfluence_of_notMem [DecidableEq Slot]
    (p : Slot → User → ℝ) (u : User) {S : Finset Slot} {e : Slot} (he : e ∉ S) :
    marginalGain (userInfluence p u) S e = p e u * ∏ s ∈ S, (1 - p s u) := by
  unfold marginalGain userInfluence
  rw [Finset.prod_insert he]
  ring

/-- Single-user influence is submodular on `Finset Slot`. -/
theorem isSubmodular_userInfluence [DecidableEq Slot] {p : Slot → User → ℝ} {u : User}
    (hp : ∀ s, p s u ∈ Set.Icc (0 : ℝ) 1) :
    IsSubmodular (userInfluence p u) := by
  rw [isSubmodular_iff_marginalGain_le]
  intro A B e hAB heB
  have heA : e ∉ A := fun h => heB (hAB h)
  rw [marginalGain_userInfluence_of_notMem p u heB,
    marginalGain_userInfluence_of_notMem p u heA]
  exact mul_le_mul_of_nonneg_left (prod_one_sub_anti hp hAB) (hp e).1

/-- Aggregate influence `I'(S) = ∑_{u ∈ U} [1 - ∏_{s ∈ S} (1 - Pr(s, u))]` of a subset of
billboard slots `S` (`Def:Influence`, `Eq:Equation`, `main.tex:143-150`). -/
noncomputable def slotInfluence [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc) (S : Finset Slot) : ℝ :=
  ∑ u ∈ ba.users, userInfluence (influenceProb ba) u S

@[simp]
theorem slotInfluence_empty [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc) :
    slotInfluence ba ∅ = 0 := by
  simp [slotInfluence]

/-- `slotInfluence ba S` is nonnegative. -/
theorem slotInfluence_nonneg [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc) (S : Finset Slot) :
    0 ≤ slotInfluence ba S :=
  Finset.sum_nonneg fun u _ => (userInfluence_mem_Icc (fun s => influenceProb_mem_Icc ba s u) S).1

/-- `slotInfluence ba S` is bounded above by `|U|`. -/
theorem slotInfluence_le_card [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc) (S : Finset Slot) :
    slotInfluence ba S ≤ (ba.users.card : ℝ) := by
  calc
    slotInfluence ba S
        ≤ ∑ _u ∈ ba.users, (1 : ℝ) :=
          Finset.sum_le_sum fun u _ =>
            (userInfluence_mem_Icc (fun s => influenceProb_mem_Icc ba s u) S).2
    _ = (ba.users.card : ℝ) := by simp

/-- Aggregate billboard influence `I'` is monotone. -/
theorem monotone_slotInfluence [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc) :
    Monotone (slotInfluence ba) := fun _ _ hAB =>
  Finset.sum_le_sum fun u _ =>
    monotone_userInfluence (fun s => influenceProb_mem_Icc ba s u) hAB

/-- Aggregate billboard influence `I'` is submodular. -/
theorem isSubmodular_slotInfluence [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc) :
    IsSubmodular (slotInfluence ba) :=
  isSubmodular_sum ba.users fun u _ =>
    isSubmodular_userInfluence (fun s => influenceProb_mem_Icc ba s u)

/-- Product-specific influence `I_j(S) = ∑_{u ∈ U_j} [1 - ∏_{s ∈ S} (1 - Pr(s, u))]`
(`Def:Product_Influence`, `Eq:product_influence`, `main.tex:152-158`). -/
noncomputable def productInfluence [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc) (j : Prod) (S : Finset Slot) : ℝ :=
  ∑ u ∈ ba.relevantUsers j, userInfluence (influenceProb ba) u S

/-- Formula for `productInfluence ba j S` as a sum over `ba.relevantUsers j`. -/
theorem productInfluence_eq_sum [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc) (j : Prod) (S : Finset Slot) :
    productInfluence ba j S =
      ∑ u ∈ ba.relevantUsers j, (1 - ∏ s ∈ S, (1 - influenceProb ba s u)) := by
  rfl

/-- On a singleton slot `{s}`, `productInfluence ba j {s} = ∑ u ∈ U_j, Pr(s, u)`. -/
theorem productInfluence_singleton [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc) (j : Prod) (s : Slot) :
    productInfluence ba j {s} = ∑ u ∈ ba.relevantUsers j, influenceProb ba s u := by
  rw [productInfluence_eq_sum]
  refine Finset.sum_congr rfl fun u _ => by simp

@[simp]
theorem productInfluence_empty [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc) (j : Prod) :
    productInfluence ba j ∅ = 0 := by
  simp [productInfluence]

/-- `productInfluence ba j S` is nonnegative. -/
theorem productInfluence_nonneg [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc) (j : Prod) (S : Finset Slot) :
    0 ≤ productInfluence ba j S :=
  Finset.sum_nonneg fun u _ => (userInfluence_mem_Icc (fun s => influenceProb_mem_Icc ba s u) S).1

/-- `productInfluence ba j S` is bounded above by `|U_j|`. -/
theorem productInfluence_le_card [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc) (j : Prod) (S : Finset Slot) :
    productInfluence ba j S ≤ ((ba.relevantUsers j).card : ℝ) := by
  calc
    productInfluence ba j S
        ≤ ∑ _u ∈ ba.relevantUsers j, (1 : ℝ) :=
          Finset.sum_le_sum fun u _ =>
            (userInfluence_mem_Icc (fun s => influenceProb_mem_Icc ba s u) S).2
    _ = ((ba.relevantUsers j).card : ℝ) := by simp

/-- Product-specific influence never exceeds aggregate influence (`U_j ⊆ U`). -/
theorem productInfluence_le_slotInfluence [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc) (j : Prod) (S : Finset Slot) :
    productInfluence ba j S ≤ slotInfluence ba S :=
  Finset.sum_le_sum_of_subset_of_nonneg (ba.relevantUsers_subset j) fun u _ _ =>
    (userInfluence_mem_Icc (fun s => influenceProb_mem_Icc ba s u) S).1

/-- Product-specific influence `I_j` is monotone. -/
theorem monotone_productInfluence [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc) (j : Prod) :
    Monotone (productInfluence ba j) := fun _ _ hAB =>
  Finset.sum_le_sum fun u _ =>
    monotone_userInfluence (fun s => influenceProb_mem_Icc ba s u) hAB

/-- Product-specific influence `I_j` is submodular. -/
theorem isSubmodular_productInfluence [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc) (j : Prod) :
    IsSubmodular (productInfluence ba j) :=
  isSubmodular_sum (ba.relevantUsers j) fun u _ =>
    isSubmodular_userInfluence (fun s => influenceProb_mem_Icc ba s u)

end Influence

/-! ## Section 2.4: Multi-Product Slot Selection and Multi-Submodular Cover Problems -/

section Problems

variable {Slot User Prod Loc : Type*}

/-- Feasibility for the **Common Multi-Product Slot Selection Problem** (`main.tex:173-179`):
`S ⊆ BS` satisfies `I_j(S) ≥ k_j` for every product `j ∈ P`. -/
def IsCommonFeasible [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc) (k : Prod → ℝ) (S : Finset Slot) : Prop :=
  S ⊆ ba.slots ∧ ∀ j ∈ ba.products, k j ≤ productInfluence ba j S

theorem isCommonFeasible_iff [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc) (k : Prod → ℝ) (S : Finset Slot) :
    IsCommonFeasible ba k S ↔ S ⊆ ba.slots ∧ ∀ j ∈ ba.products, k j ≤ productInfluence ba j S := by
  rfl

/-- Feasibility for the cardinality-bounded **Disjoint Multi-Product Slot Selection Problem**
(`main.tex:182-193`): pairwise disjoint subsets `S_j ⊆ BS` with `|S_j| ≤ cap_j` and
`I_j(S_j) ≥ σ_j` for every product `j ∈ P`. -/
def IsDisjointFeasible [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc)
    (cap : Prod → ℕ) (σ : Prod → ℝ) (S : Prod → Finset Slot) : Prop :=
  (∀ j ∈ ba.products, S j ⊆ ba.slots) ∧
  (∀ j ∈ ba.products, (S j).card ≤ cap j) ∧
  (∀ i ∈ ba.products, ∀ j ∈ ba.products, i ≠ j → Disjoint (S i) (S j)) ∧
  (∀ j ∈ ba.products, σ j ≤ productInfluence ba j (S j))

theorem isDisjointFeasible_iff [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc)
    (cap : Prod → ℕ) (σ : Prod → ℝ) (S : Prod → Finset Slot) :
    IsDisjointFeasible ba cap σ S ↔
      (∀ j ∈ ba.products, S j ⊆ ba.slots) ∧
      (∀ j ∈ ba.products, (S j).card ≤ cap j) ∧
      (∀ i ∈ ba.products, ∀ j ∈ ba.products, i ≠ j → Disjoint (S i) (S j)) ∧
      (∀ j ∈ ba.products, σ j ≤ productInfluence ba j (S j)) := by
  rfl

/-- Feasibility for the budget-bounded **Disjoint Multi-Product Slot Selection Problem**
used in Section 3.2 and Algorithm 3 (`main.tex:300-381`): pairwise disjoint subsets `S_j ⊆ BS`
with `w(S_j) ≤ budget_j` and `I_j(S_j) ≥ σ_j` for every product `j ∈ P`. -/
def IsDisjointBudgetFeasible [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc)
    (budget σ : Prod → ℝ) (S : Prod → Finset Slot) : Prop :=
  (∀ j ∈ ba.products, S j ⊆ ba.slots) ∧
  (∀ j ∈ ba.products, modularSum ba.cost (S j) ≤ budget j) ∧
  (∀ i ∈ ba.products, ∀ j ∈ ba.products, i ≠ j → Disjoint (S i) (S j)) ∧
  (∀ j ∈ ba.products, σ j ≤ productInfluence ba j (S j))

theorem isDisjointBudgetFeasible_iff [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc)
    (budget σ : Prod → ℝ) (S : Prod → Finset Slot) :
    IsDisjointBudgetFeasible ba budget σ S ↔
      (∀ j ∈ ba.products, S j ⊆ ba.slots) ∧
      (∀ j ∈ ba.products, modularSum ba.cost (S j) ≤ budget j) ∧
      (∀ i ∈ ba.products, ∀ j ∈ ba.products, i ≠ j → Disjoint (S i) (S j)) ∧
      (∀ j ∈ ba.products, σ j ≤ productInfluence ba j (S j)) := by
  rfl

/-- Total cost `∑_{s ∈ ⋃_{j ∈ P} S_j} w(s)` of a disjoint allocation `S`. -/
def disjointSolutionCost [DecidableEq Slot]
    (products : Finset Prod) (w : Slot → ℝ) (S : Prod → Finset Slot) : ℝ :=
  modularSum w (products.biUnion S)

/-- Characterization of `disjointSolutionCost` as the modular sum over `products.biUnion S`. -/
theorem disjointSolutionCost_eq_modularSum [DecidableEq Slot]
    (products : Finset Prod) (w : Slot → ℝ) (S : Prod → Finset Slot) :
    disjointSolutionCost products w S = modularSum w (products.biUnion S) := by
  rfl

/-- For pairwise disjoint allocations, `disjointSolutionCost` equals the sum of individual
product allocation costs. -/
theorem disjointSolutionCost_eq_sum [DecidableEq Slot]
    {products : Finset Prod} {w : Slot → ℝ} {S : Prod → Finset Slot}
    (hdisj : ∀ i ∈ products, ∀ j ∈ products, i ≠ j → Disjoint (S i) (S j)) :
    disjointSolutionCost products w S = ∑ j ∈ products, modularSum w (S j) := by
  unfold disjointSolutionCost modularSum
  exact Finset.sum_biUnion fun i hi j hj hij => hdisj i hi j hj hij

/-- Feasibility for the **Multi-Submodular Cover Problem** (`main.tex:196-209`):
`S ⊆ ground` satisfies `f_j(S) ≥ k_j` for all `j : ι`. -/
def IsMultiSubmodularCoverFeasible {α ι : Type*}
    (ground : Finset α) (f : ι → Finset α → ℝ) (k : ι → ℝ) (S : Finset α) : Prop :=
  S ⊆ ground ∧ ∀ j, k j ≤ f j S

/-- Element `x` contributes to (affects) set function `f` if inserting `x` changes `f` on at
least one subset (`main.tex:210, 293`). -/
def Affects {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (x : α) : Prop :=
  ∃ S : Finset α, f (insert x S) ≠ f S

theorem affects_iff {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (x : α) :
    Affects f x ↔ ∃ S : Finset α, f (insert x S) ≠ f S := by
  rfl

/-- An instance `(f_j)_{j : ι}` is **`r`-sparse** if every ground-set element `x` affects at
most `r` objectives (`main.tex:210, 293`). -/
def IsRSparse {α ι : Type*} [DecidableEq α] (f : ι → Finset α → ℝ) (r : ℕ) : Prop :=
  ∀ x : α, ∃ J : Finset ι, J.card ≤ r ∧ ∀ j, Affects (f j) x → j ∈ J

theorem isRSparse_iff {α ι : Type*} [DecidableEq α] (f : ι → Finset α → ℝ) (r : ℕ) :
    IsRSparse f r ↔ ∀ x : α, ∃ J : Finset ι, J.card ≤ r ∧ ∀ j, Affects (f j) x → j ∈ J := by
  rfl

/-- Removing elements that do not affect `f` leaves `f(S)` unchanged. -/
theorem apply_filter_affects {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (S : Finset α) (p : α → Prop) [DecidablePred p]
    (hp : ∀ x ∈ S, Affects f x → p x) :
    f (S.filter p) = f S := by
  induction S using Finset.induction with
  | empty => simp
  | insert a T ha ih =>
    have hpT : ∀ x ∈ T, Affects f x → p x :=
      fun x hx => hp x (Finset.mem_insert_of_mem hx)
    rw [Finset.filter_insert]
    split_ifs with hpa
    · have hdecomp : T = T.filter p ∪ T.filter (fun x => ¬ p x) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      have hnonaff : ∀ x ∈ T.filter (fun x => ¬ p x), ¬ Affects f x := by
        intro x hx haff
        have hx' := Finset.mem_filter.mp hx
        exact hx'.2 (hpT x hx'.1 haff)
      have hadd : ∀ U : Finset α, (∀ x ∈ U, ¬ Affects f x) →
          f (insert a (T.filter p) ∪ U) = f (insert a (T.filter p)) := by
        intro U hU
        induction U using Finset.induction with
        | empty => simp
        | insert b V hb ihV =>
          rw [Finset.union_insert]
          have hnb : ¬ Affects f b := hU b (Finset.mem_insert_self b V)
          have heq : f (insert b (insert a (T.filter p) ∪ V)) = f (insert a (T.filter p) ∪ V) := by
            by_contra hne
            exact hnb ⟨insert a (T.filter p) ∪ V, hne⟩
          rw [heq, ihV (fun x hx => hU x (Finset.mem_insert_of_mem hx))]
      have hT_ins : insert a T = insert a (T.filter p) ∪ T.filter (fun x => ¬ p x) := by
        rw [Finset.insert_union, ← hdecomp]
      rw [hT_ins, hadd _ hnonaff]
    · have hna : ¬ Affects f a := fun haff => hpa (hp a (Finset.mem_insert_self a T) haff)
      have heq : f (insert a T) = f T := by
        by_contra hne
        exact hna ⟨T, hne⟩
      rw [heq, ih hpT]

/-- For an `r`-sparse family `(f_j)_{j : ι}` and nonnegative costs `w`, restricting `S` to
each objective's affecting elements yields projections `S_j ⊆ S` with `f_j(S_j) = f_j(S)`
whose summed costs are at most `r * w(S)`. -/
theorem sum_cost_activeSupport_le_mul {α ι : Type*} [DecidableEq α] [Fintype ι]
    {f : ι → Finset α → ℝ} {r : ℕ} (hsparse : IsRSparse f r)
    {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (S : Finset α) :
    ∃ proj : ι → Finset α,
      (∀ j, proj j ⊆ S) ∧
      (∀ j, f j (proj j) = f j S) ∧
      ∑ j : ι, modularSum w (proj j) ≤ (r : ℝ) * modularSum w S := by
  classical
  refine ⟨fun j => S.filter (fun x => Affects (f j) x),
    fun j => Finset.filter_subset _ S,
    fun j => apply_filter_affects (f j) S (Affects (f j)) (fun _ _ h => h), ?_⟩
  unfold modularSum
  have hswap :
      (∑ j : ι, ∑ x ∈ S.filter (fun x => Affects (f j) x), w x) =
        ∑ x ∈ S, w x * ((Finset.univ.filter (fun j : ι => Affects (f j) x)).card : ℝ) := by
    calc
      (∑ j : ι, ∑ x ∈ S.filter (fun x => Affects (f j) x), w x)
          = ∑ j : ι, ∑ x ∈ S, if Affects (f j) x then w x else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_filter]
      _ = ∑ x ∈ S, ∑ j : ι, if Affects (f j) x then w x else 0 := Finset.sum_comm
      _ = ∑ x ∈ S, w x * ((Finset.univ.filter (fun j : ι => Affects (f j) x)).card : ℝ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  obtain ⟨J, hJcard, hJmem⟩ := hsparse x
  have hsub : Finset.univ.filter (fun j : ι => Affects (f j) x) ⊆ J := fun j hj =>
    hJmem j (Finset.mem_filter.mp hj).2
  have hcard : ((Finset.univ.filter (fun j : ι => Affects (f j) x)).card : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans hJcard
  rw [mul_comm (r : ℝ) (w x)]
  exact mul_le_mul_of_nonneg_left hcard (hw x)

/-- Feasibility for the **Generalized Multi-Submodular Cover Problem** (`main.tex:214-226`):
pairwise disjoint subsets `S_i ⊆ ground` with `w(S_i) ≤ budget_i` and `f_i(S_i) ≥ σ_i`. -/
def IsGenMultiSubmodularCoverFeasible {α ι : Type*}
    (ground : Finset α) (w : α → ℝ) (f : ι → Finset α → ℝ)
    (budget σ : ι → ℝ) (S : ι → Finset α) : Prop :=
  (∀ i, S i ⊆ ground) ∧
  (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
  (∀ i, modularSum w (S i) ≤ budget i) ∧
  (∀ i, σ i ≤ f i (S i))

/-- Common Multi-Product Slot Selection is an instance of Multi-Submodular Cover on the
indexed product subtype `{j // j ∈ ba.products}`. -/
theorem isCommonFeasible_iff_multiSubmodularCover [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc) (k : Prod → ℝ) (S : Finset Slot) :
    IsCommonFeasible ba k S ↔
      IsMultiSubmodularCoverFeasible ba.slots
        (fun j : {p // p ∈ ba.products} => productInfluence ba j.1)
        (fun j : {p // p ∈ ba.products} => k j.1) S := by
  constructor
  · rintro ⟨hsub, hcov⟩
    exact ⟨hsub, fun j => hcov j.1 j.2⟩
  · rintro ⟨hsub, hcov⟩
    exact ⟨hsub, fun j hj => hcov ⟨j, hj⟩⟩

/-- Budget-bounded Disjoint Multi-Product Slot Selection is an instance of Generalized
Multi-Submodular Cover on `{j // j ∈ ba.products}`. -/
theorem isDisjointBudgetFeasible_iff_genMultiSubmodularCover [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc)
    (budget σ : Prod → ℝ) (S : Prod → Finset Slot) :
    IsDisjointBudgetFeasible ba budget σ S ↔
      IsGenMultiSubmodularCoverFeasible ba.slots ba.cost
        (fun j : {p // p ∈ ba.products} => productInfluence ba j.1)
        (fun j : {p // p ∈ ba.products} => budget j.1)
        (fun j : {p // p ∈ ba.products} => σ j.1)
        (fun j : {p // p ∈ ba.products} => S j.1) := by
  constructor
  · rintro ⟨hsub, hbud, hdisj, hcov⟩
    exact ⟨fun j => hsub j.1 j.2,
      fun i j hij => hdisj i.1 i.2 j.1 j.2 (fun heq => hij (Subtype.ext heq)),
      fun j => hbud j.1 j.2,
      fun j => hcov j.1 j.2⟩
  · rintro ⟨hsub, hdisj, hbud, hcov⟩
    exact ⟨fun j hj => hsub ⟨j, hj⟩,
      fun j hj => hbud ⟨j, hj⟩,
      fun i hi j hj hij => hdisj ⟨i, hi⟩ ⟨j, hj⟩ (fun heq => hij (congrArg Subtype.val heq)),
      fun j hj => hcov ⟨j, hj⟩⟩

end Problems

end Papers.arxiv_2510_09050
