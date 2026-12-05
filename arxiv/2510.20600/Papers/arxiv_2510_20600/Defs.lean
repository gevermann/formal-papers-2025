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

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Definitions and Problem Formulation for Balanced Multi-Product Billboard Advertisement

This module formalizes Section 2 (`main.tex:87-149`) of Dildar Ali, Suman Banerjee, and Yamuna
Prasad, *Balanced Popularity in Multi-Product Billboard Advertisement* (`arXiv:2510.20600`).

## Main definitions

* `Papers.arxiv_2510_20600.BillboardSlot`: a billboard slot `(b_id, [t, t + Δ])`
  (Definition 1).
* `Papers.arxiv_2510_20600.BillboardDatabase` and `Papers.arxiv_2510_20600.TrajectoryDatabase`:
  the billboard and trajectory databases (`\mathbb{B}`, `\mathcal{D}`) and induced slot universe
  `allSlots` (`\mathcal{BS}`).
* `Papers.arxiv_2510_20600.influenceProb`: slot-to-user influence probability `Pr(s_j, u_i)`
  (Definition 2).
* `Papers.arxiv_2510_20600.slotInfluence`: expected influence `\mathcal{I}'(\mathcal{S})` of a
  subset of billboard slots (Definition 3).
* `Papers.arxiv_2510_20600.MPIMInstance` and
  `Papers.arxiv_2510_20600.MPIMInstance.productInfluence`
  (Definition 4),
  `Papers.arxiv_2510_20600.MPIMInstance.IsFeasibleAllocation`, and
  `Papers.arxiv_2510_20600.MPIMInstance.optInfluence` (MPIM problem definition,
  `main.tex:124-149`).

## Main results

* `Papers.arxiv_2510_20600.BillboardDatabase.card_allSlots`:
  `|\mathcal{BS}| = |\mathcal{B}| \cdot ((T_2 - T_1) / \Delta)` (`main.tex:95`).
* `Papers.arxiv_2510_20600.influenceProb_mem_Icc`: `Pr(s, u) ∈ [0, 1]`.
* `Papers.arxiv_2510_20600.monotone_slotInfluence` and
  `Papers.arxiv_2510_20600.isSubmodular_slotInfluence`: monotonicity and submodularity
  (`Cslib.Algorithms.Lean.Submodular.IsSubmodular`) of `\mathcal{I}'` and `\mathcal{I}_j`.
* `Papers.arxiv_2510_20600.MPIMInstance.exists_optAllocation`: every MPIM instance admits a
  feasible allocation attaining `optInfluence`.
* `Papers.arxiv_2510_20600.nondegenerate_mpim_witness`: concrete non-degenerate database-backed
  MPIM witness with distinct billboard sizes, multiple slots, users, products, and strictly
  positive balanced influence.
-/

public section

namespace Papers.arxiv_2510_20600

open scoped BigOperators
open Cslib.Algorithms.Lean.Submodular

/-! ### Definition 1: Billboard Slots and Databases (`main.tex:89-95`) -/

/-- A billboard slot `(b_id, [t, t + Δ])` specified by its billboard identifier, start timestamp
`t`, and slot duration `Δ` (Definition 1, `main.tex:92-94`). -/
@[ext]
structure BillboardSlot (BillboardId : Type*) where
  /-- Identifier of the billboard `b_{s_j}`. -/
  billboardId : BillboardId
  /-- Start timestamp `t^s_{s_j}` of the slot interval. -/
  startTime : ℕ
  /-- Fixed slot duration `\Delta`. -/
  duration : ℕ
  deriving DecidableEq, Repr

namespace BillboardSlot

/-- End timestamp `t^f_{s_j} = t^s_{s_j} + \Delta` of a billboard slot (`main.tex:95`). -/
@[expose] def endTime {BillboardId : Type*} (s : BillboardSlot BillboardId) : ℕ :=
  s.startTime + s.duration

/-- Characterization of `BillboardSlot.endTime`. -/
@[simp]
theorem endTime_eq {BillboardId : Type*} (s : BillboardSlot BillboardId) :
    s.endTime = s.startTime + s.duration := by
  rfl

end BillboardSlot

/-- A billboard database `\mathbb{B}` storing a finite set of billboards `\mathcal{B}`, their
locations, positive panel sizes, and time horizon `[T_1, T_2]` partitioned into slots of length
`\Delta` dividing `T_2 - T_1` (`main.tex:89-95`). -/
@[ext]
structure BillboardDatabase (BillboardId Loc : Type*) where
  /-- Finite set `\mathcal{B}` of billboards. -/
  billboards : Finset BillboardId
  /-- Nonemptiness of the billboard set (needed for `\max_{b \in \mathcal{B}} size(b)`). -/
  billboards_nonempty : billboards.Nonempty
  /-- Location `loc(b)` of each billboard. -/
  loc : BillboardId → Loc
  /-- Panel size `size(b)` of each billboard. -/
  size : BillboardId → ℝ
  /-- All billboards in `\mathcal{B}` have strictly positive panel size. -/
  size_pos : ∀ b ∈ billboards, 0 < size b
  /-- Start timestamp `T_1` of the trajectory/billboard horizon. -/
  tStart : ℕ
  /-- End timestamp `T_2` of the horizon. -/
  tEnd : ℕ
  /-- Horizon monotonicity `T_1 ≤ T_2`. -/
  tStart_le_tEnd : tStart ≤ tEnd
  /-- Positive slot duration `\Delta`. -/
  delta : ℕ
  /-- Positivity of slot duration `\Delta > 0`. -/
  delta_pos : 0 < delta
  /-- Divisibility assumption `\Delta \mid (T_2 - T_1)` (`main.tex:95`). -/
  delta_dvd : delta ∣ (tEnd - tStart)

namespace BillboardDatabase

variable {BillboardId Loc : Type*}

/-- Number of time slots `T / \Delta = (T_2 - T_1) / \Delta` per billboard (`main.tex:95`). -/
@[expose] def numTimeSteps (B : BillboardDatabase BillboardId Loc) : ℕ :=
  (B.tEnd - B.tStart) / B.delta

/-- Characterization of `BillboardDatabase.numTimeSteps`. -/
theorem numTimeSteps_eq (B : BillboardDatabase BillboardId Loc) :
    B.numTimeSteps = (B.tEnd - B.tStart) / B.delta := by
  rfl

/-- The set of all billboard slots
`\mathcal{BS} = \{(b_i, [T_1 + r\Delta, T_1 + (r+1)\Delta]) : b_i \in \mathcal{B},
0 \le r < (T_2 - T_1)/\Delta\}` (`main.tex:95`). -/
def allSlots [DecidableEq BillboardId] (B : BillboardDatabase BillboardId Loc) :
    Finset (BillboardSlot BillboardId) :=
  (B.billboards ×ˢ Finset.range B.numTimeSteps).image
    fun p => ⟨p.1, B.tStart + p.2 * B.delta, B.delta⟩

/-- Every slot in `B.allSlots` belongs to a billboard in `B.billboards` with duration `B.delta`. -/
theorem mem_allSlots [DecidableEq BillboardId] (B : BillboardDatabase BillboardId Loc)
    {s : BillboardSlot BillboardId} :
    s ∈ B.allSlots ↔
      ∃ b ∈ B.billboards, ∃ r < B.numTimeSteps,
        s = ⟨b, B.tStart + r * B.delta, B.delta⟩ := by
  simp only [allSlots, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨b, r, ⟨hb, hr⟩, rfl⟩
    exact ⟨b, hb, r, hr, rfl⟩
  · rintro ⟨b, hb, r, hr, rfl⟩
    exact ⟨b, r, ⟨hb, hr⟩, rfl⟩

/-- Every slot in `B.allSlots` has its billboard in `B.billboards`. -/
theorem billboardId_mem_of_mem_allSlots [DecidableEq BillboardId]
    (B : BillboardDatabase BillboardId Loc) {s : BillboardSlot BillboardId} (hs : s ∈ B.allSlots) :
    s.billboardId ∈ B.billboards := by
  obtain ⟨b, hb, _, _, rfl⟩ := (B.mem_allSlots).1 hs
  exact hb

/-- Cardinality of `\mathcal{BS}`: `|\mathcal{BS}| = |\mathcal{B}| \cdot ((T_2 - T_1) / \Delta)`
(`main.tex:95`). -/
theorem card_allSlots [DecidableEq BillboardId] (B : BillboardDatabase BillboardId Loc) :
    B.allSlots.card = B.billboards.card * ((B.tEnd - B.tStart) / B.delta) := by
  classical
  have hinj : Set.InjOn
      (fun p : BillboardId × ℕ => (⟨p.1, B.tStart + p.2 * B.delta, B.delta⟩ :
        BillboardSlot BillboardId))
      (↑(B.billboards ×ˢ Finset.range B.numTimeSteps) : Set (BillboardId × ℕ)) := by
    rintro ⟨b₁, r₁⟩ _ ⟨b₂, r₂⟩ _ h
    have h1 : b₁ = b₂ := congrArg BillboardSlot.billboardId h
    have h2 : B.tStart + r₁ * B.delta = B.tStart + r₂ * B.delta :=
      congrArg BillboardSlot.startTime h
    have hr : r₁ = r₂ := Nat.eq_of_mul_eq_mul_right B.delta_pos (Nat.add_left_cancel h2)
    exact Prod.ext h1 hr
  rw [allSlots, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range,
    numTimeSteps]

/-- Maximum panel size `\max_{b \in \mathcal{B}} size(b)` across all billboards in `\mathcal{B}`
(`main.tex:101`). -/
noncomputable def maxBillboardSize (B : BillboardDatabase BillboardId Loc) : ℝ :=
  B.billboards.sup' B.billboards_nonempty B.size

/-- Every billboard in `B.billboards` has size at most `B.maxBillboardSize`. -/
theorem size_le_maxBillboardSize (B : BillboardDatabase BillboardId Loc)
    {b : BillboardId} (hb : b ∈ B.billboards) :
    B.size b ≤ B.maxBillboardSize :=
  Finset.le_sup' B.size hb

/-- The maximum billboard size is strictly positive. -/
theorem maxBillboardSize_pos (B : BillboardDatabase BillboardId Loc) :
    0 < B.maxBillboardSize := by
  obtain ⟨b, hb⟩ := B.billboards_nonempty
  exact (B.size_pos b hb).trans_le (B.size_le_maxBillboardSize hb)

end BillboardDatabase

/-- A trajectory database `\mathcal{D}` recording finite user set `\mathcal{U}`, the location
`loc_{[t_x, t_y]}(u)` of each user during any time interval `[t_x, t_y]`, and each user's set of
relevant products `\mathcal{P}(u)` (`main.tex:89, 114-122`). -/
@[ext]
structure TrajectoryDatabase (User Loc Prod : Type*) where
  /-- Finite set `\mathcal{U}` of trajectory users. -/
  users : Finset User
  /-- Location `loc_{[t_x, t_y]}(u)` of user `u` during interval `[t_x, t_y]`. -/
  locInterval : User → ℕ → ℕ → Loc
  /-- Relevant product set `\mathcal{P}(u)` for each user `u`. -/
  relevantProducts : User → Finset Prod

namespace TrajectoryDatabase

/-- The subset `\mathcal{U}_p \subseteq \mathcal{U}` of users relevant to product `p`
(`main.tex:121`). -/
def relevantUsers {User Loc Prod : Type*} [DecidableEq Prod]
    (D : TrajectoryDatabase User Loc Prod) (p : Prod) : Finset User :=
  D.users.filter fun u => p ∈ D.relevantProducts u

/-- Membership in `D.relevantUsers p`. -/
theorem mem_relevantUsers {User Loc Prod : Type*} [DecidableEq Prod]
    (D : TrajectoryDatabase User Loc Prod) (p : Prod) (u : User) :
    u ∈ D.relevantUsers p ↔ u ∈ D.users ∧ p ∈ D.relevantProducts u :=
  Finset.mem_filter

/-- Relevant users for any product form a subset of `D.users`. -/
theorem relevantUsers_subset {User Loc Prod : Type*} [DecidableEq Prod]
    (D : TrajectoryDatabase User Loc Prod) (p : Prod) :
    D.relevantUsers p ⊆ D.users :=
  Finset.filter_subset _ _

end TrajectoryDatabase

/-! ### Definition 2: Influence Probability of a Billboard Slot (`main.tex:96-105`) -/

/-- Influence probability `Pr(s_j, u_i)` of a billboard slot `s` on a user `u`
(Definition 2, `main.tex:96-105`):
equals `size(b_s) / max_{b \in \mathcal{B}} size(b)` if user `u`'s location during
`[t^s_s, t^f_s]` matches `loc(b_s)`, and `0` otherwise. -/
noncomputable def influenceProb {BillboardId User Loc Prod : Type*} [DecidableEq Loc]
    (B : BillboardDatabase BillboardId Loc) (D : TrajectoryDatabase User Loc Prod)
    (s : BillboardSlot BillboardId) (u : User) : ℝ :=
  if D.locInterval u s.startTime s.endTime = B.loc s.billboardId then
    B.size s.billboardId / B.maxBillboardSize
  else
    0

/-- Equation lemma for `influenceProb`. -/
theorem influenceProb_eq {BillboardId User Loc Prod : Type*} [DecidableEq Loc]
    (B : BillboardDatabase BillboardId Loc) (D : TrajectoryDatabase User Loc Prod)
    (s : BillboardSlot BillboardId) (u : User) :
    influenceProb B D s u =
      if D.locInterval u s.startTime s.endTime = B.loc s.billboardId then
        B.size s.billboardId / B.maxBillboardSize
      else
        0 := by
  rfl

/-- For any billboard in `B.billboards`, `influenceProb B D s u ≥ 0`. -/
theorem influenceProb_nonneg {BillboardId User Loc Prod : Type*} [DecidableEq Loc]
    (B : BillboardDatabase BillboardId Loc) (D : TrajectoryDatabase User Loc Prod)
    {s : BillboardSlot BillboardId} (hs : s.billboardId ∈ B.billboards) (u : User) :
    0 ≤ influenceProb B D s u := by
  unfold influenceProb
  split_ifs
  · exact div_nonneg (B.size_pos _ hs).le B.maxBillboardSize_pos.le
  · exact le_rfl

/-- For any billboard in `B.billboards`, `influenceProb B D s u ≤ 1`. -/
theorem influenceProb_le_one {BillboardId User Loc Prod : Type*} [DecidableEq Loc]
    (B : BillboardDatabase BillboardId Loc) (D : TrajectoryDatabase User Loc Prod)
    {s : BillboardSlot BillboardId} (hs : s.billboardId ∈ B.billboards) (u : User) :
    influenceProb B D s u ≤ 1 := by
  unfold influenceProb
  split_ifs
  · exact (div_le_one B.maxBillboardSize_pos).2 (B.size_le_maxBillboardSize hs)
  · exact zero_le_one

/-- Influence probability `Pr(s, u)` lies in `[0, 1]` for every slot `s ∈ B.allSlots`. -/
theorem influenceProb_mem_Icc {BillboardId User Loc Prod : Type*}
    [DecidableEq BillboardId] [DecidableEq Loc]
    (B : BillboardDatabase BillboardId Loc) (D : TrajectoryDatabase User Loc Prod)
    {s : BillboardSlot BillboardId} (hs : s ∈ B.allSlots) (u : User) :
    0 ≤ influenceProb B D s u ∧ influenceProb B D s u ≤ 1 :=
  ⟨influenceProb_nonneg B D (B.billboardId_mem_of_mem_allSlots hs) u,
    influenceProb_le_one B D (B.billboardId_mem_of_mem_allSlots hs) u⟩

/-- When all billboards share the same positive size `c`, `influenceProb B D s u` is `1` when the
user matches the billboard's location during the slot and `0` otherwise. -/
theorem influenceProb_eq_ite_one_zero {BillboardId User Loc Prod : Type*} [DecidableEq Loc]
    (B : BillboardDatabase BillboardId Loc) (D : TrajectoryDatabase User Loc Prod)
    {c : ℝ} (hc : 0 < c) (hconst : ∀ b ∈ B.billboards, B.size b = c)
    {s : BillboardSlot BillboardId} (hs : s.billboardId ∈ B.billboards) (u : User) :
    influenceProb B D s u =
      if D.locInterval u s.startTime s.endTime = B.loc s.billboardId then 1 else 0 := by
  have hmax : B.maxBillboardSize = c := by
    apply le_antisymm
    · exact Finset.sup'_le B.billboards_nonempty B.size fun b hb => (hconst b hb).le
    · obtain ⟨b, hb⟩ := B.billboards_nonempty
      rw [← hconst b hb]
      exact B.size_le_maxBillboardSize hb
  simp only [influenceProb, hmax, hconst _ hs, div_self hc.ne']

/-! ### Definition 3: Influence of Billboard Slots (`main.tex:107-113`) -/

/-- Single-user activation probability `1 - \prod_{s \in S} (1 - Pr(s, u))` (`main.tex:110`). -/
def userActivationProb {Slot User : Type*} (pr : Slot → User → ℝ) (u : User)
    (S : Finset Slot) : ℝ :=
  1 - ∏ s ∈ S, (1 - pr s u)

/-- Expected influence `\mathcal{I}'(\mathcal{S}) = \sum_{u \in U} (1 - \prod_{s \in S}
(1 - Pr(s, u)))` of a subset `S` of billboard slots over user set `U`
(Definition 3, `main.tex:107-113`). -/
def slotInfluence {Slot User : Type*} (U : Finset User) (pr : Slot → User → ℝ)
    (S : Finset Slot) : ℝ :=
  ∑ u ∈ U, userActivationProb pr u S

/-- Equation lemma for `userActivationProb`. -/
theorem userActivationProb_eq {Slot User : Type*} (pr : Slot → User → ℝ) (u : User)
    (S : Finset Slot) :
    userActivationProb pr u S = 1 - ∏ s ∈ S, (1 - pr s u) := by
  rfl

/-- Equation lemma for `slotInfluence`. -/
theorem slotInfluence_eq {Slot User : Type*} (U : Finset User) (pr : Slot → User → ℝ)
    (S : Finset Slot) :
    slotInfluence U pr S = ∑ u ∈ U, userActivationProb pr u S := by
  rfl

/-- Database-backed total influence `\mathcal{I}'(\mathcal{S})` across all trajectory users
`D.users` (`main.tex:110`). -/
noncomputable def billboardInfluence {BillboardId User Loc Prod : Type*} [DecidableEq Loc]
    (B : BillboardDatabase BillboardId Loc) (D : TrajectoryDatabase User Loc Prod)
    (S : Finset (BillboardSlot BillboardId)) : ℝ :=
  slotInfluence D.users (influenceProb B D) S

section SlotInfluenceAPI

variable {Slot User : Type*} {U : Finset User} {pr : Slot → User → ℝ}

/-- Activation probability for the empty slot set is `0`. -/
@[simp]
theorem userActivationProb_empty (pr : Slot → User → ℝ) (u : User) :
    userActivationProb pr u ∅ = 0 := by
  simp [userActivationProb]

/-- Influence of the empty slot set is `0` (`\mathcal{I}'(\emptyset) = 0`, `main.tex:113`). -/
@[simp]
theorem slotInfluence_empty (U : Finset User) (pr : Slot → User → ℝ) :
    slotInfluence U pr ∅ = 0 := by
  simp [slotInfluence]

private theorem prod_one_sub_nonneg {S : Finset Slot} {u : User}
    (h1 : ∀ s ∈ S, pr s u ≤ 1) :
    0 ≤ ∏ s ∈ S, (1 - pr s u) :=
  Finset.prod_nonneg fun s hs => sub_nonneg.2 (h1 s hs)

private theorem prod_one_sub_le_one {S : Finset Slot} {u : User}
    (h0 : ∀ s ∈ S, 0 ≤ pr s u) (h1 : ∀ s ∈ S, pr s u ≤ 1) :
    ∏ s ∈ S, (1 - pr s u) ≤ 1 := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert s S' hs ih =>
    rw [Finset.prod_insert hs]
    have h0' : ∀ t ∈ S', 0 ≤ pr t u := fun t ht => h0 t (Finset.mem_insert_of_mem ht)
    have h1' : ∀ t ∈ S', pr t u ≤ 1 := fun t ht => h1 t (Finset.mem_insert_of_mem ht)
    have hs0 : 0 ≤ 1 - pr s u := sub_nonneg.2 (h1 s (Finset.mem_insert_self s S'))
    have hs1 : 1 - pr s u ≤ 1 := sub_le_self 1 (h0 s (Finset.mem_insert_self s S'))
    have hprod_le : ∏ t ∈ S', (1 - pr t u) ≤ 1 := ih h0' h1'
    have hprod_nn : 0 ≤ ∏ t ∈ S', (1 - pr t u) := prod_one_sub_nonneg h1'
    calc
      (1 - pr s u) * ∏ t ∈ S', (1 - pr t u) ≤ 1 * ∏ t ∈ S', (1 - pr t u) :=
        mul_le_mul_of_nonneg_right hs1 hprod_nn
      _ ≤ 1 := by simpa only [one_mul] using hprod_le

/-- Single-user activation probability is nonnegative whenever `Pr(s, u) ∈ [0, 1]`. -/
theorem userActivationProb_nonneg {S : Finset Slot} {u : User}
    (h0 : ∀ s ∈ S, 0 ≤ pr s u) (h1 : ∀ s ∈ S, pr s u ≤ 1) :
    0 ≤ userActivationProb pr u S :=
  sub_nonneg.2 (prod_one_sub_le_one h0 h1)

/-- Single-user activation probability is at most `1` whenever `Pr(s, u) ≤ 1`. -/
theorem userActivationProb_le_one {S : Finset Slot} {u : User}
    (h1 : ∀ s ∈ S, pr s u ≤ 1) :
    userActivationProb pr u S ≤ 1 :=
  sub_le_self 1 (prod_one_sub_nonneg h1)

/-- Nonnegativity of slot influence `\mathcal{I}'(S) ≥ 0` (`main.tex:113`). -/
theorem slotInfluence_nonneg {S : Finset Slot}
    (h0 : ∀ s ∈ S, ∀ u ∈ U, 0 ≤ pr s u) (h1 : ∀ s ∈ S, ∀ u ∈ U, pr s u ≤ 1) :
    0 ≤ slotInfluence U pr S :=
  Finset.sum_nonneg fun u hu =>
    userActivationProb_nonneg (fun s hs => h0 s hs u hu) (fun s hs => h1 s hs u hu)

/-- Expected influence is bounded above by the number of users `|U|`. -/
theorem slotInfluence_le_card {S : Finset Slot}
    (h1 : ∀ s ∈ S, ∀ u ∈ U, pr s u ≤ 1) :
    slotInfluence U pr S ≤ U.card := by
  calc
    slotInfluence U pr S ≤ ∑ _u ∈ U, (1 : ℝ) :=
      Finset.sum_le_sum fun u hu => userActivationProb_le_one fun s hs => h1 s hs u hu
    _ = U.card := by simp

/-- Marginal gain formula for `userActivationProb` on inserting a new slot `s ∉ S`. -/
theorem userActivationProb_insert_sub [DecidableEq Slot] {S : Finset Slot} {s : Slot}
    (hs : s ∉ S) (u : User) :
    userActivationProb pr u (insert s S) - userActivationProb pr u S =
      pr s u * ∏ t ∈ S, (1 - pr t u) := by
  simp only [userActivationProb, Finset.prod_insert hs]
  ring

/-- Monotonicity of single-user activation probability when `pr s u ∈ [0, 1]`. -/
theorem monotone_userActivationProb {u : User}
    (h0 : ∀ s, 0 ≤ pr s u) (h1 : ∀ s, pr s u ≤ 1) :
    Monotone (userActivationProb pr u) := by
  classical
  intro A B hAB
  rw [userActivationProb, userActivationProb]
  have hprod : ∏ s ∈ B, (1 - pr s u) ≤ ∏ s ∈ A, (1 - pr s u) := by
    rw [← Finset.prod_sdiff hAB]
    exact mul_le_of_le_one_left (prod_one_sub_nonneg fun s _ => h1 s)
      (prod_one_sub_le_one (fun s _ => h0 s) (fun s _ => h1 s))
  linarith

/-- Monotonicity of `\mathcal{I}'` when `pr s u ∈ [0, 1]`. -/
theorem monotone_slotInfluence (h0 : ∀ s, ∀ u ∈ U, 0 ≤ pr s u) (h1 : ∀ s, ∀ u ∈ U, pr s u ≤ 1) :
    Monotone (slotInfluence U pr) := by
  intro A B hAB
  exact Finset.sum_le_sum fun u hu =>
    monotone_userActivationProb (fun s => h0 s u hu) (fun s => h1 s u hu) hAB

/-- Submodularity (`Cslib.Algorithms.Lean.Submodular.IsSubmodular`) of single-user activation
probability when `pr s u ∈ [0, 1]`. -/
theorem isSubmodular_userActivationProb [DecidableEq Slot] {u : User}
    (h0 : ∀ s, 0 ≤ pr s u) (h1 : ∀ s, pr s u ≤ 1) :
    IsSubmodular (userActivationProb pr u) := by
  rw [isSubmodular_iff_marginalGain_le]
  intro A B x hAB hxB
  have hxA : x ∉ A := fun h => hxB (hAB h)
  simp only [marginalGain, userActivationProb_insert_sub hxB, userActivationProb_insert_sub hxA]
  have hprod : ∏ s ∈ B, (1 - pr s u) ≤ ∏ s ∈ A, (1 - pr s u) := by
    rw [← Finset.prod_sdiff hAB]
    exact mul_le_of_le_one_left (prod_one_sub_nonneg fun s _ => h1 s)
      (prod_one_sub_le_one (fun s _ => h0 s) (fun s _ => h1 s))
  exact mul_le_mul_of_nonneg_left hprod (h0 x)

/-- Submodularity (`Cslib.Algorithms.Lean.Submodular.IsSubmodular`) of `\mathcal{I}'` when
`pr s u ∈ [0, 1]`. -/
theorem isSubmodular_slotInfluence [DecidableEq Slot]
    (h0 : ∀ s, ∀ u ∈ U, 0 ≤ pr s u) (h1 : ∀ s, ∀ u ∈ U, pr s u ≤ 1) :
    IsSubmodular (slotInfluence U pr) := by
  have hsub : ∀ u ∈ U, IsSubmodular (userActivationProb pr u) := fun u hu =>
    isSubmodular_userActivationProb (fun s => h0 s u hu) (fun s => h1 s u hu)
  exact isSubmodular_sum U (g := fun u S => userActivationProb pr u S) hsub

/-- Zero-one activation characterization: if `pr s u ∈ {0, 1}` for all `s ∈ S`, then
`userActivationProb pr u S` is `1` if some `s ∈ S` has `pr s u = 1`, and `0` otherwise. -/
theorem userActivationProb_eq_ite_of_zero_one {S : Finset Slot} {u : User}
    (hzo : ∀ s ∈ S, pr s u = 0 ∨ pr s u = 1) :
    userActivationProb pr u S = if ∃ s ∈ S, pr s u = 1 then 1 else 0 := by
  classical
  unfold userActivationProb
  split_ifs with hex
  · obtain ⟨s, hs, h1⟩ := hex
    have hprod : ∏ t ∈ S, (1 - pr t u) = 0 :=
      Finset.prod_eq_zero hs (by rw [h1, sub_self])
    rw [hprod, sub_zero]
  · push Not at hex
    have hprod : ∏ t ∈ S, (1 - pr t u) = 1 :=
      Finset.prod_eq_one fun t ht => by
        rcases hzo t ht with h0 | h1
        · rw [h0, sub_zero]
        · exact absurd h1 (hex t ht)
    rw [hprod, sub_self]

/-- Zero-one influence equals the number of covered users in `U`. -/
theorem slotInfluence_eq_card_covered_of_zero_one {S : Finset Slot}
    (hzo : ∀ s ∈ S, ∀ u ∈ U, pr s u = 0 ∨ pr s u = 1) :
    slotInfluence U pr S =
      ((U.filter fun u => ∃ s ∈ S, pr s u = 1).card : ℝ) := by
  classical
  calc
    slotInfluence U pr S
        = ∑ u ∈ U, if ∃ s ∈ S, pr s u = 1 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun u hu =>
            userActivationProb_eq_ite_of_zero_one fun s hs => hzo s hs u hu
    _ = ((U.filter fun u => ∃ s ∈ S, pr s u = 1).card : ℝ) := by
          simp [Finset.sum_boole]

end SlotInfluenceAPI

/-! ### Definition 4 and MPIM Problem Formulation (`main.tex:114-149`) -/

/-- A Multi-Product Influence Maximization (MPIM) instance (`main.tex:124-149`) consisting of finite
sets of billboard slots `\mathcal{BS}`, users `\mathcal{U}`, and products `\mathcal{P}`, product
relevant user subsets `\mathcal{U}_i \subseteq \mathcal{U}`, slot-to-user influence probabilities
`p_{s,u} ∈ [0, 1]`, positive integer budgets `k_i`, and nonnegative balance threshold `\theta`. -/
@[ext]
structure MPIMInstance (Slot User Prod : Type*) where
  /-- Finite set `\mathcal{BS}` of available billboard slots. -/
  slots : Finset Slot
  /-- Finite set `\mathcal{U}` of trajectory users. -/
  users : Finset User
  /-- Finite set `\mathcal{P}` of products. -/
  products : Finset Prod
  /-- Relevant user subset `\mathcal{U}_p` for each product `p`. -/
  relevantUsers : Prod → Finset User
  /-- Each `\mathcal{U}_p` is contained in `\mathcal{U}`. -/
  relevantUsers_subset : ∀ p ∈ products, relevantUsers p ⊆ users
  /-- Influence probability `p_{s,u}` of slot `s` on user `u`. -/
  prob : Slot → User → ℝ
  /-- Influence probabilities lie in `[0, 1]`. -/
  prob_mem_Icc : ∀ s u, 0 ≤ prob s u ∧ prob s u ≤ 1
  /-- Positive integer slot budget `k_p` for each product `p` (`main.tex:125`). -/
  budget : Prod → ℕ
  /-- Budgets are positive integers for all products in `\mathcal{P}` (`main.tex:125`). -/
  budget_pos : ∀ p ∈ products, 0 < budget p
  /-- Fairness / balance threshold `\theta` (`main.tex:125, 129`). -/
  theta : ℝ
  /-- Nonnegativity of balance threshold `\theta ≥ 0`. -/
  theta_nonneg : 0 ≤ theta

namespace MPIMInstance

variable {Slot User Prod : Type*}

/-- Construct an `MPIMInstance` directly from a `BillboardDatabase` and `TrajectoryDatabase` using
Definitions 1 and 2. -/
noncomputable def ofDatabases {BillboardId Loc : Type*}
    [DecidableEq BillboardId] [DecidableEq Loc] [DecidableEq Prod]
    (B : BillboardDatabase BillboardId Loc) (D : TrajectoryDatabase User Loc Prod)
    (products : Finset Prod) (budget : Prod → ℕ) (hbudget : ∀ p ∈ products, 0 < budget p)
    (theta : ℝ) (htheta : 0 ≤ theta) :
    MPIMInstance (BillboardSlot BillboardId) User Prod where
  slots := B.allSlots
  users := D.users
  products := products
  relevantUsers := D.relevantUsers
  relevantUsers_subset := fun p _ => D.relevantUsers_subset p
  prob := fun s u => if s ∈ B.allSlots then influenceProb B D s u else 0
  prob_mem_Icc := fun s u => by
    by_cases hs : s ∈ B.allSlots
    · simp only [hs, ↓reduceIte]
      exact influenceProb_mem_Icc B D hs u
    · simp only [hs, ↓reduceIte]
      exact ⟨le_rfl, zero_le_one⟩
  budget := budget
  budget_pos := hbudget
  theta := theta
  theta_nonneg := htheta

@[simp]
theorem ofDatabases_slots {BillboardId Loc : Type*}
    [DecidableEq BillboardId] [DecidableEq Loc] [DecidableEq Prod]
    (B : BillboardDatabase BillboardId Loc) (D : TrajectoryDatabase User Loc Prod)
    (products : Finset Prod) (budget : Prod → ℕ) (hbudget : ∀ p ∈ products, 0 < budget p)
    (theta : ℝ) (htheta : 0 ≤ theta) :
    (ofDatabases B D products budget hbudget theta htheta).slots = B.allSlots := by
  rfl

@[simp]
theorem ofDatabases_products {BillboardId Loc : Type*}
    [DecidableEq BillboardId] [DecidableEq Loc] [DecidableEq Prod]
    (B : BillboardDatabase BillboardId Loc) (D : TrajectoryDatabase User Loc Prod)
    (products : Finset Prod) (budget : Prod → ℕ) (hbudget : ∀ p ∈ products, 0 < budget p)
    (theta : ℝ) (htheta : 0 ≤ theta) :
    (ofDatabases B D products budget hbudget theta htheta).products = products := by
  rfl

@[simp]
theorem ofDatabases_relevantUsers {BillboardId Loc : Type*}
    [DecidableEq BillboardId] [DecidableEq Loc] [DecidableEq Prod]
    (B : BillboardDatabase BillboardId Loc) (D : TrajectoryDatabase User Loc Prod)
    (products : Finset Prod) (budget : Prod → ℕ) (hbudget : ∀ p ∈ products, 0 < budget p)
    (theta : ℝ) (htheta : 0 ≤ theta) (p : Prod) :
    (ofDatabases B D products budget hbudget theta htheta).relevantUsers p =
      D.relevantUsers p := by
  rfl

@[simp]
theorem ofDatabases_prob {BillboardId Loc : Type*}
    [DecidableEq BillboardId] [DecidableEq Loc] [DecidableEq Prod]
    (B : BillboardDatabase BillboardId Loc) (D : TrajectoryDatabase User Loc Prod)
    (products : Finset Prod) (budget : Prod → ℕ) (hbudget : ∀ p ∈ products, 0 < budget p)
    (theta : ℝ) (htheta : 0 ≤ theta) (s : BillboardSlot BillboardId) (u : User) :
    (ofDatabases B D products budget hbudget theta htheta).prob s u =
      if s ∈ B.allSlots then influenceProb B D s u else 0 := by
  rfl

@[simp]
theorem ofDatabases_budget {BillboardId Loc : Type*}
    [DecidableEq BillboardId] [DecidableEq Loc] [DecidableEq Prod]
    (B : BillboardDatabase BillboardId Loc) (D : TrajectoryDatabase User Loc Prod)
    (products : Finset Prod) (budget : Prod → ℕ) (hbudget : ∀ p ∈ products, 0 < budget p)
    (theta : ℝ) (htheta : 0 ≤ theta) (p : Prod) :
    (ofDatabases B D products budget hbudget theta htheta).budget p = budget p := by
  rfl

@[simp]
theorem ofDatabases_theta {BillboardId Loc : Type*}
    [DecidableEq BillboardId] [DecidableEq Loc] [DecidableEq Prod]
    (B : BillboardDatabase BillboardId Loc) (D : TrajectoryDatabase User Loc Prod)
    (products : Finset Prod) (budget : Prod → ℕ) (hbudget : ∀ p ∈ products, 0 < budget p)
    (theta : ℝ) (htheta : 0 ≤ theta) :
    (ofDatabases B D products budget hbudget theta htheta).theta = theta := by
  rfl

/-- Product-specific influence `\mathcal{I}_p(\mathcal{S})`
(Definition 4, `main.tex:116-122`).
-/
def productInfluence (I : MPIMInstance Slot User Prod) (p : Prod) (S : Finset Slot) : ℝ :=
  slotInfluence (I.relevantUsers p) I.prob S

/-- Equation lemma for `productInfluence`. -/
theorem productInfluence_eq (I : MPIMInstance Slot User Prod) (p : Prod) (S : Finset Slot) :
    I.productInfluence p S = slotInfluence (I.relevantUsers p) I.prob S := by
  rfl

/-- Aggregated (sum) influence `\sum_{p \in \mathcal{P}} \mathcal{I}_p(\mathcal{S}_p)` of an
allocation (`main.tex:125`). -/
def totalInfluence (I : MPIMInstance Slot User Prod) (alloc : Prod → Finset Slot) : ℝ :=
  ∑ p ∈ I.products, I.productInfluence p (alloc p)

/-- Equation lemma for `totalInfluence`. -/
theorem totalInfluence_eq (I : MPIMInstance Slot User Prod) (alloc : Prod → Finset Slot) :
    I.totalInfluence alloc = ∑ p ∈ I.products, I.productInfluence p (alloc p) := by
  rfl

/-- Feasibility predicate for an MPIM allocation `(\mathcal{S}_1, \dots, \mathcal{S}_\ell)`
(`main.tex:126-130`): each `\mathcal{S}_p \subseteq \mathcal{BS}`, budget constraint
`|\mathcal{S}_p| \le k_p`, pairwise non-intersecting slots
`\mathcal{S}_p \cap \mathcal{S}_q = \emptyset`, and pairwise influence difference constraint
`|\mathcal{I}_p(\mathcal{S}_p) - \mathcal{I}_q(\mathcal{S}_q)| \le \theta`. -/
structure IsFeasibleAllocation (I : MPIMInstance Slot User Prod)
    (alloc : Prod → Finset Slot) : Prop where
  /-- Every allocated slot belongs to `\mathcal{BS}`. -/
  subset_slots : ∀ p ∈ I.products, alloc p ⊆ I.slots
  /-- Budget constraint: `|\mathcal{S}_p| \le k_p` for all `p \in \mathcal{P}`. -/
  budget_le : ∀ p ∈ I.products, (alloc p).card ≤ I.budget p
  /-- Non-intersecting slot constraint: `\mathcal{S}_p \cap \mathcal{S}_q = \emptyset`
  for `p ≠ q`. -/
  pairwise_disjoint :
    ∀ p ∈ I.products, ∀ q ∈ I.products, p ≠ q → Disjoint (alloc p) (alloc q)
  /-- Influence difference constraint:
  `|\mathcal{I}_p(\mathcal{S}_p) - \mathcal{I}_q(\mathcal{S}_q)| \le \theta`. -/
  balanced :
    ∀ p ∈ I.products, ∀ q ∈ I.products, p ≠ q →
      |I.productInfluence p (alloc p) - I.productInfluence q (alloc q)| ≤ I.theta

/-- Product-specific influence of the empty slot set is `0`. -/
@[simp]
theorem productInfluence_empty (I : MPIMInstance Slot User Prod) (p : Prod) :
    I.productInfluence p ∅ = 0 :=
  slotInfluence_empty _ _

/-- Product-specific influence is nonnegative. -/
theorem productInfluence_nonneg (I : MPIMInstance Slot User Prod) (p : Prod) (S : Finset Slot) :
    0 ≤ I.productInfluence p S :=
  slotInfluence_nonneg (fun s _ u _ => (I.prob_mem_Icc s u).1)
    (fun s _ u _ => (I.prob_mem_Icc s u).2)

/-- Product-specific influence is bounded above by `|\mathcal{U}_p|`. -/
theorem productInfluence_le_card (I : MPIMInstance Slot User Prod) (p : Prod) (S : Finset Slot) :
    I.productInfluence p S ≤ (I.relevantUsers p).card :=
  slotInfluence_le_card fun s _ u _ => (I.prob_mem_Icc s u).2

/-- Product-specific influence is monotone in the allocated slot set. -/
theorem monotone_productInfluence (I : MPIMInstance Slot User Prod) (p : Prod) :
    Monotone (I.productInfluence p) :=
  monotone_slotInfluence (fun s u _ => (I.prob_mem_Icc s u).1)
    (fun s u _ => (I.prob_mem_Icc s u).2)

/-- Product-specific influence is submodular (`Cslib.Algorithms.Lean.Submodular.IsSubmodular`). -/
theorem isSubmodular_productInfluence [DecidableEq Slot] (I : MPIMInstance Slot User Prod)
    (p : Prod) : IsSubmodular (I.productInfluence p) :=
  isSubmodular_slotInfluence (fun s u _ => (I.prob_mem_Icc s u).1)
    (fun s u _ => (I.prob_mem_Icc s u).2)

/-- Total influence is nonnegative for every allocation. -/
theorem totalInfluence_nonneg (I : MPIMInstance Slot User Prod) (alloc : Prod → Finset Slot) :
    0 ≤ I.totalInfluence alloc :=
  Finset.sum_nonneg fun p _ => I.productInfluence_nonneg p (alloc p)

/-- The empty allocation assigns `\emptyset` to every product. -/
@[expose] def emptyAlloc : Prod → Finset Slot := fun _ => ∅

/-- Total influence of the empty allocation is `0`. -/
@[simp]
theorem totalInfluence_emptyAlloc (I : MPIMInstance Slot User Prod) :
    I.totalInfluence (emptyAlloc (Slot := Slot) (Prod := Prod)) = 0 := by
  simp [totalInfluence, emptyAlloc]

/-- The empty allocation is always feasible for every MPIM instance. -/
theorem isFeasibleAllocation_empty (I : MPIMInstance Slot User Prod) :
    I.IsFeasibleAllocation (emptyAlloc (Slot := Slot) (Prod := Prod)) where
  subset_slots _ _ := Finset.empty_subset _
  budget_le _ _ := Nat.zero_le _
  pairwise_disjoint _ _ _ _ _ := Finset.disjoint_empty_left _
  balanced _ _ _ _ _ := by simpa [emptyAlloc] using I.theta_nonneg

/-- Set of achieved objective values over all feasible MPIM allocations. -/
def feasibleValues (I : MPIMInstance Slot User Prod) : Set ℝ :=
  {v | ∃ alloc, I.IsFeasibleAllocation alloc ∧ I.totalInfluence alloc = v}

/-- `feasibleValues I` is finite because allocations on `I.products` map into `I.slots.powerset`. -/
theorem feasibleValues_finite (I : MPIMInstance Slot User Prod) :
    I.feasibleValues.Finite := by
  classical
  let Dom := {p // p ∈ I.products} → {S // S ∈ I.slots.powerset}
  let eval : Dom → ℝ := fun f =>
    ∑ p : {p // p ∈ I.products}, I.productInfluence p.1 (f p).1
  have hsub : I.feasibleValues ⊆ Set.range eval := by
    rintro v ⟨alloc, hfeas, rfl⟩
    refine ⟨fun p => ⟨alloc p.1, Finset.mem_powerset.2 (hfeas.subset_slots p.1 p.2)⟩, ?_⟩
    simp only [eval, totalInfluence]
    exact Finset.sum_attach I.products (fun p => I.productInfluence p (alloc p))
  exact (Set.finite_range eval).subset hsub

/-- `feasibleValues I` is nonempty since `emptyAlloc` is always feasible. -/
theorem feasibleValues_nonempty (I : MPIMInstance Slot User Prod) :
    I.feasibleValues.Nonempty :=
  ⟨0, emptyAlloc, I.isFeasibleAllocation_empty, I.totalInfluence_emptyAlloc⟩

/-- Optimal aggregated influence `OPT(I)` over all feasible MPIM allocations (`main.tex:125`). -/
noncomputable def optInfluence (I : MPIMInstance Slot User Prod) : ℝ :=
  I.feasibleValues_finite.toFinset.sup'
    (by
      obtain ⟨v, hv⟩ := I.feasibleValues_nonempty
      exact ⟨v, I.feasibleValues_finite.mem_toFinset.2 hv⟩)
    id

/-- Every feasible allocation has total influence at most `I.optInfluence`. -/
theorem totalInfluence_le_optInfluence (I : MPIMInstance Slot User Prod)
    {alloc : Prod → Finset Slot} (hfeas : I.IsFeasibleAllocation alloc) :
    I.totalInfluence alloc ≤ I.optInfluence :=
  Finset.le_sup' (f := id)
    (I.feasibleValues_finite.mem_toFinset.2 ⟨alloc, hfeas, rfl⟩)

/-- Every MPIM instance admits a feasible allocation attaining `I.optInfluence`. -/
theorem exists_optAllocation (I : MPIMInstance Slot User Prod) :
    ∃ alloc, I.IsFeasibleAllocation alloc ∧ I.totalInfluence alloc = I.optInfluence := by
  obtain ⟨v, hv, hveq⟩ := Finset.exists_mem_eq_sup'
    (s := I.feasibleValues_finite.toFinset)
    (by
      obtain ⟨w, hw⟩ := I.feasibleValues_nonempty
      exact ⟨w, I.feasibleValues_finite.mem_toFinset.2 hw⟩)
    id
  obtain ⟨alloc, hfeas, rfl⟩ := I.feasibleValues_finite.mem_toFinset.1 hv
  exact ⟨alloc, hfeas, hveq.symm⟩

/-- `I.optInfluence` is always nonnegative. -/
theorem optInfluence_nonneg (I : MPIMInstance Slot User Prod) : 0 ≤ I.optInfluence := by
  calc
    (0 : ℝ) = I.totalInfluence (emptyAlloc (Slot := Slot) (Prod := Prod)) :=
      I.totalInfluence_emptyAlloc.symm
    _ ≤ I.optInfluence := I.totalInfluence_le_optInfluence I.isFeasibleAllocation_empty

/-- If every feasible allocation has total influence at most `B`, then `I.optInfluence ≤ B`. -/
theorem optInfluence_le_of_forall (I : MPIMInstance Slot User Prod) {B : ℝ}
    (hB : ∀ alloc, I.IsFeasibleAllocation alloc → I.totalInfluence alloc ≤ B) :
    I.optInfluence ≤ B := by
  refine Finset.sup'_le _ id fun v hv => ?_
  obtain ⟨alloc, hfeas, rfl⟩ := I.feasibleValues_finite.mem_toFinset.1 hv
  exact hB alloc hfeas

end MPIMInstance

/-! ### Non-Degenerate Intended-Domain Witness -/

/-- Non-degenerate database-backed witness inhabiting `BillboardDatabase`, `TrajectoryDatabase`,
`MPIMInstance.ofDatabases`, and `MPIMInstance.IsFeasibleAllocation` with two billboards of distinct
panel sizes (`2` and `4`), two time slots per billboard (`|\mathcal{BS}| = 4`), three users, two
products with positive budgets, strictly positive balance threshold `\theta = 1/2`, and strictly
positive balanced total influence `9/4`. -/
theorem nondegenerate_mpim_witness :
    ∃ (B : BillboardDatabase (Fin 2) (Fin 2)) (D : TrajectoryDatabase (Fin 3) (Fin 2) (Fin 2))
      (alloc : Fin 2 → Finset (BillboardSlot (Fin 2))),
      let I := MPIMInstance.ofDatabases B D Finset.univ (fun _ => 2) (fun _ _ => by decide)
        (1 / 2) (by positivity)
      B.allSlots.card = 4 ∧
      I.IsFeasibleAllocation alloc ∧
      I.totalInfluence alloc = 9 / 4 := by
  let B : BillboardDatabase (Fin 2) (Fin 2) :=
    { billboards := Finset.univ
      billboards_nonempty := ⟨0, Finset.mem_univ _⟩
      loc := id
      size := fun b => if b = 0 then 2 else 4
      size_pos := fun b _ => by fin_cases b <;> norm_num
      tStart := 0
      tEnd := 4
      tStart_le_tEnd := by decide
      delta := 2
      delta_pos := by decide
      delta_dvd := by decide }
  let D : TrajectoryDatabase (Fin 3) (Fin 2) (Fin 2) :=
    { users := Finset.univ
      locInterval := fun u t _ =>
        if u = 0 then 0 else if u = 1 then (if t = 0 then 0 else 1) else 1
      relevantProducts := fun u => if u = 0 then {0} else if u = 1 then {0, 1} else {1} }
  let s00 : BillboardSlot (Fin 2) := ⟨0, 0, 2⟩
  let s01 : BillboardSlot (Fin 2) := ⟨0, 2, 2⟩
  let s10 : BillboardSlot (Fin 2) := ⟨1, 0, 2⟩
  let alloc : Fin 2 → Finset (BillboardSlot (Fin 2)) := fun p =>
    if p = 0 then {s00, s01} else {s10}
  let I := MPIMInstance.ofDatabases B D Finset.univ (fun _ => 2) (fun _ _ => by decide)
    (1 / 2) (by positivity)
  have hmax : B.maxBillboardSize = 4 := by
    apply le_antisymm
    · refine Finset.sup'_le B.billboards_nonempty B.size fun b _ => ?_
      fin_cases b <;> norm_num [B]
    · have := B.size_le_maxBillboardSize (b := 1) (Finset.mem_univ _)
      simpa [B] using this
  have hs00 : s00 ∈ B.allSlots := (B.mem_allSlots).2 ⟨0, Finset.mem_univ _, 0, by decide, rfl⟩
  have hs01 : s01 ∈ B.allSlots := (B.mem_allSlots).2 ⟨0, Finset.mem_univ _, 1, by decide, rfl⟩
  have hs10 : s10 ∈ B.allSlots := (B.mem_allSlots).2 ⟨1, Finset.mem_univ _, 0, by decide, rfl⟩
  have hp0 : I.productInfluence 0 (alloc 0) = 5 / 4 := by
    have hrel0 : D.relevantUsers 0 = {0, 1} := by
      ext u; fin_cases u <;> simp [TrajectoryDatabase.relevantUsers, D]
    simp only [I, MPIMInstance.productInfluence, MPIMInstance.ofDatabases, slotInfluence,
      userActivationProb, hrel0, alloc, ↓reduceIte]
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    rw [Finset.prod_pair (by decide : s00 ≠ s01), Finset.prod_pair (by decide : s00 ≠ s01)]
    simp only [hs00, hs01, ↓reduceIte, influenceProb, hmax, B, D, s00, s01]
    norm_num
  have hp1 : I.productInfluence 1 (alloc 1) = 1 := by
    have hrel1 : D.relevantUsers 1 = {1, 2} := by
      ext u; fin_cases u <;> simp [TrajectoryDatabase.relevantUsers, D]
    simp only [I, MPIMInstance.productInfluence, MPIMInstance.ofDatabases, slotInfluence,
      userActivationProb, hrel1, alloc]
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [hne, ↓reduceIte]
    rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Finset.prod_singleton,
      Finset.prod_singleton]
    simp only [hs10, ↓reduceIte, influenceProb, hmax, B, D, s10]
    norm_num
  refine ⟨B, D, alloc, ?_, ?_, ?_⟩
  · simpa [B] using B.card_allSlots
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro p _
      fin_cases p
      · intro s hs
        simp only [Fin.zero_eta, alloc, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> assumption
      · intro s hs
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [Fin.mk_one, alloc, h10, ↓reduceIte, Finset.mem_singleton] at hs
        exact hs ▸ hs10
    · intro p _
      fin_cases p
      · change (alloc 0).card ≤ 2
        simpa [alloc] using Finset.card_le_two (a := s00) (b := s01)
      · change (alloc 1).card ≤ 2
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp [alloc, h10]
    · intro p _ q _ hpq
      fin_cases p <;> fin_cases q
      · exact absurd rfl hpq
      · simp [alloc, s00, s01, s10]
      · simp [alloc, s00, s01, s10]
      · exact absurd rfl hpq
    · intro p _ q _ hpq
      fin_cases p <;> fin_cases q
      · exact absurd rfl hpq
      · change |I.productInfluence 0 (alloc 0) - I.productInfluence 1 (alloc 1)| ≤ 1 / 2
        rw [hp0, hp1]; norm_num
      · change |I.productInfluence 1 (alloc 1) - I.productInfluence 0 (alloc 0)| ≤ 1 / 2
        rw [hp0, hp1]; norm_num
      · exact absurd rfl hpq
  · change I.totalInfluence alloc = 9 / 4
    simp only [MPIMInstance.totalInfluence, I, MPIMInstance.ofDatabases, Fin.sum_univ_two]
    change I.productInfluence 0 (alloc 0) + I.productInfluence 1 (alloc 1) = 9 / 4
    rw [hp0, hp1]
    norm_num

end Papers.arxiv_2510_20600
