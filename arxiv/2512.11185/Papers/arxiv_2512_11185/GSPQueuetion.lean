module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Yankovskiy, "Positional
   queuetions", arXiv:2512.11185 (v1), https://arxiv.org/abs/2512.11185. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11185.VCGRevenue

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Second-Price Positional Queuetions: Mechanism and Lemma 3

This module formalizes Definition 3 and Lemma 3 in Section 5 of Vladimir Yankovskiy,
*"Positional queuetions"* (`arXiv:2512.11185v1`,
`main.tex`, lines 171–224):

- **Definition 3 — GSP positional auction with preference (`main.tex:175-181`)**:
  - Participants submit bids $B_j$ and are assigned queue slots by
    $\sigma = \mathrm{Tuple.sortDesc}\, B$ so that $B_{\sigma(i)}$ is non-increasing.
  - Participant $\sigma(i)$ in slot $i$ pays $t_{\sigma(i)} B_{\sigma(i+1)}$ (`gspSlotPayment`,
    with next-slot bid `gspNextBid B σ i` equal to $B_{\sigma(i+1)}$ for $i + 1 < N$ and $0$ at
    the last slot $i + 1 = N$), incurs total slot loss
    $t_{\sigma(i)} (v_{\sigma(i)} \sum_{j < i} t_{\sigma(j)} + B_{\sigma(i+1)})$ (`gspSlotLoss`),
    and generates organizer revenue $\sum_i t_{\sigma(i)} B_{\sigma(i+1)}$ (`gspRevenue`), bundled
    as a `Mechanism` (`gspMechanism`).
  - The VCG-to-GSP bid correspondence $B_{\sigma(k)} = \sum_{j \ge k} t_{\sigma(j)} b_{\sigma(j)}$
    (`gspBidOfVCG`) equates individual payments, slot losses, and organizer revenue between VCG and
    GSP (`gspSlotPayment_gspBidOfVCG`, `gspSlotLoss_gspBidOfVCG`, `gspRevenue_gspBidOfVCG`,
    `main.tex:180`).
- **Strategic-form mechanism equivalence (`main.tex:73-85, 175-191`)**:
  - `gspMechanism_utility_update` proves that unilateral bid changes in `gspMechanism t` produce
    exact negated `gspDeviatedSlotLoss` values.
  - `isNashEquilibrium_gspMechanism_iff` proves that when $t_i > 0$ and $v_i \ge 0$,
    `GameTheory.IsNashEquilibrium ((gspMechanism t).inducedGame v) B` is equivalent to
    `IsGSPNashEquilibrium t v B (Tuple.sortDesc B)`.
- **Lemma 3 — Nash equilibrium characterization for GSP queuetions (`main.tex:183-224`)**:
  - Exact interval-sum and quotient characterizations (`isGSPNashEquilibrium_iff_interval_sums`,
    `isGSPNashEquilibrium_iff_quotient_bounds`, `main.tex:195-219`), VCG-to-GSP equilibrium
    preservation (`isGSPNashEquilibrium_gspBidOfVCG`), exact bilateral extended-bid
    characterizations (`isGSPNashEquilibrium_iff_extBid_sub_bounds`,
    `isNashEquilibrium_gspMechanism_iff_extBid_sub_bounds`), interior pairwise bounds
    (`isGSPNashEquilibrium_bid_sub_bounds`), and the printed Lemma 3 condition
    `IsGSPPrintedLemma3Condition`.

## Main declarations

- `Papers.«arxiv-2512.11185».gspNextBid`, `Papers.«arxiv-2512.11185».gspExtBid`,
  `Papers.«arxiv-2512.11185».gspSlotPayment`, `Papers.«arxiv-2512.11185».gspSlotLoss`,
  `Papers.«arxiv-2512.11185».gspRevenue`, `Papers.«arxiv-2512.11185».gspMechanism`,
  `Papers.«arxiv-2512.11185».gspBidOfVCG`: GSP queue payments, losses, revenue, mechanism, and
  VCG-to-GSP correspondence (`main.tex:175-181`).
- `Papers.«arxiv-2512.11185».gspDeviatedSlotLoss`,
  `Papers.«arxiv-2512.11185».gspMechanism_utility_update`,
  `Papers.«arxiv-2512.11185».IsGSPNashEquilibrium`,
  `Papers.«arxiv-2512.11185».isNashEquilibrium_gspMechanism_iff`: exact equivalence between
  strategic-form Nash equilibria of `gspMechanism` and slot-deviation GSP Nash equilibria.
- `Papers.«arxiv-2512.11185».isGSPNashEquilibrium_iff_interval_sums`,
  `Papers.«arxiv-2512.11185».isGSPNashEquilibrium_iff_quotient_bounds`,
  `Papers.«arxiv-2512.11185».isGSPNashEquilibrium_iff_extBid_sub_bounds`,
  `Papers.«arxiv-2512.11185».isNashEquilibrium_gspMechanism_iff_extBid_sub_bounds`,
  `Papers.«arxiv-2512.11185».isGSPNashEquilibrium_bid_sub_bounds`,
  `Papers.«arxiv-2512.11185».IsGSPPrintedLemma3Condition`: Lemma 3 characterizations
  (`main.tex:183-224`).

## Source correspondence

- `main.tex`, lines 175–181 (Definition 3, GSP positional auction):
  `gspNextBid`, `gspExtBid`, `gspSlotPayment`, `gspSlotLoss`,
  `gspSlotLoss_eq_waitingLoss_add_gspSlotPayment`, `gspRevenue`, `gspMechanism`, `gspBidOfVCG`,
  `gspRevenue_gspBidOfVCG`.
- `main.tex`, lines 183–224 (Lemma 3 and proof):
  `gspDeviatedSlotLoss`, `gspMechanism_utility_update`, `IsGSPNashEquilibrium`,
  `isGSPNashEquilibrium_iff_interval_sums`, `isGSPNashEquilibrium_iff_quotient_bounds`,
  `isNashEquilibrium_gspMechanism_iff`, `isGSPNashEquilibrium_gspBidOfVCG`,
  `isGSPNashEquilibrium_iff_extBid_sub_bounds`,
  `isNashEquilibrium_gspMechanism_iff_extBid_sub_bounds`,
  `isGSPNashEquilibrium_bid_sub_bounds`, `IsGSPPrintedLemma3Condition`.
-/

public section

namespace Papers.arxiv_2512_11185

open Finset

variable {N : ℕ}

/-! ### Definition 3: GSP Positional Queue Auction and VCG-to-GSP Correspondence -/

/-- Next-slot bid $B_{\sigma(i+1)}$ faced by the participant in queue slot $i$ under the GSP
positional queue auction (`main.tex:177`), equal to $B_{\sigma(i+1)}$ when $i.1 + 1 < N$ and $0$ at
the last queue slot $i.1 + 1 = N$. -/
def gspNextBid (B : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) : ℝ :=
  if h : i.1 + 1 < N then B (σ ⟨i.1 + 1, h⟩) else 0

/-- Definitional equality for `gspNextBid`. -/
theorem gspNextBid_def (B : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    gspNextBid B σ i = if h : i.1 + 1 < N then B (σ ⟨i.1 + 1, h⟩) else 0 := by
  rfl

/-- For adjacent queue slots $k, k' \in \mathrm{Fin}\, N$ with $k.1 + 1 = k'.1$,
`gspNextBid B σ k = B (σ k')`. -/
theorem gspNextBid_of_adj (B : Fin N → ℝ) (σ : Equiv.Perm (Fin N))
    {k k' : Fin N} (hadj : k.1 + 1 = k'.1) :
    gspNextBid B σ k = B (σ k') := by
  have hk : k.1 + 1 < N := hadj ▸ k'.2
  have hk' : (⟨k.1 + 1, hk⟩ : Fin N) = k' := Fin.ext hadj
  simp [gspNextBid_def, hk, hk']

/-- At the last queue slot $i.1 + 1 = N$, `gspNextBid B σ i = 0`. -/
@[simp]
theorem gspNextBid_of_last (B : Fin N → ℝ) (σ : Equiv.Perm (Fin N))
    {i : Fin N} (hlast : ¬i.1 + 1 < N) :
    gspNextBid B σ i = 0 := by
  simp [gspNextBid_def, hlast]

/-- Extended slot-indexed GSP bid sequence on `Fin (N + 1)`: agrees with $B_{\sigma(i)}$ for
$i < N$ and equals the sentinel value $0$ at $i = N$, unifying interior bids and the last-slot
boundary payment $B_{\sigma(N)} = 0$. -/
def gspExtBid (B : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin (N + 1)) : ℝ :=
  if h : i.1 < N then B (σ ⟨i.1, h⟩) else 0

/-- Definitional equality for `gspExtBid`. -/
theorem gspExtBid_def (B : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin (N + 1)) :
    gspExtBid B σ i = if h : i.1 < N then B (σ ⟨i.1, h⟩) else 0 := by
  rfl

/-- At an interior index `i.castSucc` ($i \in \mathrm{Fin}\, N$), `gspExtBid B σ i.castSucc` equals
`B (σ i)`. -/
@[simp]
theorem gspExtBid_castSucc (B : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    gspExtBid B σ i.castSucc = B (σ i) := by
  simp [gspExtBid_def, i.2]

/-- At a shifted index `i.succ` ($i \in \mathrm{Fin}\, N$), `gspExtBid B σ i.succ` equals
`gspNextBid B σ i`. -/
@[simp]
theorem gspExtBid_succ (B : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    gspExtBid B σ i.succ = gspNextBid B σ i := by
  rw [gspExtBid_def, gspNextBid_def]
  simp only [Fin.val_succ]

/-- At the sentinel index `Fin.last N`, `gspExtBid B σ (Fin.last N) = 0`. -/
@[simp]
theorem gspExtBid_last (B : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    gspExtBid B σ (Fin.last N) = 0 := by
  simp [gspExtBid_def]

/-- Payment $t_{\sigma(i)} B_{\sigma(i+1)}$ charged to participant $\sigma(i)$ in queue slot $i$
under the GSP positional queue auction (`main.tex:177`). -/
def gspSlotPayment (t B : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) : ℝ :=
  t (σ i) * gspNextBid B σ i

/-- Definitional equality for `gspSlotPayment`. -/
theorem gspSlotPayment_def (t B : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    gspSlotPayment t B σ i = t (σ i) * gspNextBid B σ i := by
  rfl

/-- Pointwise evaluation of `gspSlotPayment`. -/
@[grind =]
theorem gspSlotPayment_apply (t B : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    gspSlotPayment t B σ i = t (σ i) * gspNextBid B σ i := by
  rfl

/-- Total loss $t_{\sigma(i)} (v_{\sigma(i)} \sum_{j < i} t_{\sigma(j)} + B_{\sigma(i+1)})$ of the
participant in queue slot $i$ under the GSP positional queue auction (`main.tex:180`). -/
def gspSlotLoss (t v B : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) : ℝ :=
  t (σ i) * (v (σ i) * (∑ j : Fin N with j < i, t (σ j)) + gspNextBid B σ i)

/-- Definitional equality for `gspSlotLoss`. -/
theorem gspSlotLoss_def (t v B : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    gspSlotLoss t v B σ i =
      t (σ i) * (v (σ i) * (∑ j : Fin N with j < i, t (σ j)) + gspNextBid B σ i) := by
  rfl

/-- Decomposition of `gspSlotLoss` into waiting loss plus GSP payment when $v_k = w_k / t_k$ and
$t_{\sigma(i)} \ne 0$. -/
theorem gspSlotLoss_eq_waitingLoss_add_gspSlotPayment (t w B : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) {i : Fin N} (hti : t (σ i) ≠ 0) :
    gspSlotLoss t (timeValueRatio t w) B σ i =
      waitingLoss t w σ i + gspSlotPayment t B σ i := by
  rw [gspSlotLoss_def, waitingLoss_eq_service_mul_timeValueRatio t w σ hti,
    waitingTime_apply, gspSlotPayment_def]
  ring

/-- Organizer's revenue $\sum_i t_{\sigma(i)} B_{\sigma(i+1)}$ in the GSP positional queue auction
(`main.tex:180`). -/
def gspRevenue (t B : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : ℝ :=
  ∑ i : Fin N, gspSlotPayment t B σ i

/-- Definitional equality for `gspRevenue`. -/
theorem gspRevenue_def (t B : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    gspRevenue t B σ = ∑ i : Fin N, gspSlotPayment t B σ i := by
  rfl

/-- The GSP positional queue auction packaged as an instance of `Mechanism` (`Definition 1` and
`Definition 3`, `main.tex:73-85, 175-180`), using canonical descending sort `Tuple.sortDesc`. -/
noncomputable def gspMechanism (t : Fin N → ℝ) :
    Mechanism (Fin N) (fun _ ↦ ℝ) (fun _ ↦ ℝ) (Equiv.Perm (Fin N)) where
  valuation p vp σ := -t p * (vp * waitingTime t σ (σ.symm p))
  outcome B := Tuple.sortDesc B
  payment p B := gspSlotPayment t B (Tuple.sortDesc B) ((Tuple.sortDesc B).symm p)

/-- Valuation field of `gspMechanism`. -/
@[simp]
theorem gspMechanism_valuation (t : Fin N → ℝ) (p : Fin N) (vp : ℝ) (σ : Equiv.Perm (Fin N)) :
    (gspMechanism t).valuation p vp σ = -t p * (vp * waitingTime t σ (σ.symm p)) := by
  rfl

/-- Outcome field of `gspMechanism`. -/
@[simp]
theorem gspMechanism_outcome (t B : Fin N → ℝ) :
    (gspMechanism t).outcome B = Tuple.sortDesc B := by
  rfl

/-- Payment field of `gspMechanism`. -/
@[simp]
theorem gspMechanism_payment (t : Fin N → ℝ) (p : Fin N) (B : Fin N → ℝ) :
    (gspMechanism t).payment p B =
      gspSlotPayment t B (Tuple.sortDesc B) ((Tuple.sortDesc B).symm p) := by
  rfl

/-- In `gspMechanism t`, the quasilinear utility of the participant assigned to slot $i$ under
$\sigma = \mathrm{Tuple.sortDesc}\, B$ is the negation of their total slot loss
`gspSlotLoss t v B (Tuple.sortDesc B) i`. -/
theorem gspMechanism_utility_slot (t v B : Fin N → ℝ) (i : Fin N) :
    (gspMechanism t).utility (Tuple.sortDesc B i) (v (Tuple.sortDesc B i)) B =
      -gspSlotLoss t v B (Tuple.sortDesc B) i := by
  simp only [Mechanism.utility_apply, gspMechanism_valuation, gspMechanism_outcome,
    gspMechanism_payment, Equiv.symm_apply_apply, waitingTime_apply, gspSlotPayment_def,
    gspSlotLoss_def]
  ring

/-- VCG-to-GSP bid transformation (`main.tex:180, 195-219`): given a VCG bid profile $b$ and queue
permutation $\sigma$, assigns to participant $p = \sigma(k)$ the cumulative tail bid
$B_{\sigma(k)} = \sum_{j \ge k} t_{\sigma(j)} b_{\sigma(j)}$. -/
def gspBidOfVCG (t b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : Fin N → ℝ :=
  fun p ↦ ∑ j : Fin N with σ.symm p ≤ j, t (σ j) * b (σ j)

/-- Definitional equality for `gspBidOfVCG`. -/
theorem gspBidOfVCG_def (t b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (p : Fin N) :
    gspBidOfVCG t b σ p = ∑ j : Fin N with σ.symm p ≤ j, t (σ j) * b (σ j) := by
  rfl

/-- Evaluating `gspBidOfVCG t b σ` at participant $\sigma(k)$ in slot $k$ yields
$\sum_{j \ge k} t_{\sigma(j)} b_{\sigma(j)}$. -/
@[simp, grind =]
theorem gspBidOfVCG_apply_slot (t b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (k : Fin N) :
    gspBidOfVCG t b σ (σ k) = ∑ j : Fin N with k ≤ j, t (σ j) * b (σ j) := by
  simp [gspBidOfVCG_def]

/-- Under `B = gspBidOfVCG t b σ`, the next-slot bid `gspNextBid B σ i` equals the VCG tail sum
$\sum_{j > i} t_{\sigma(j)} b_{\sigma(j)}$ for every slot $i \in \mathrm{Fin}\, N$. -/
@[simp]
theorem gspNextBid_gspBidOfVCG (t b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    gspNextBid (gspBidOfVCG t b σ) σ i =
      ∑ j : Fin N with i < j, t (σ j) * b (σ j) := by
  rw [gspNextBid_def]
  split_ifs with h
  · rw [gspBidOfVCG_apply_slot]
    refine sum_congr ?_ (fun _ _ ↦ rfl)
    ext j
    simp only [mem_filter, mem_univ, true_and, Fin.le_def, Fin.lt_def]
    omega
  · symm
    refine sum_eq_zero fun j hj ↦ ?_
    have hij : i.1 < j.1 := (mem_filter.mp hj).2
    have hjN : j.1 < N := j.2
    omega

/-- Under `B = gspBidOfVCG t b σ`, the GSP slot payment equals the VCG slot payment at every slot
(`main.tex:180`). -/
@[simp]
theorem gspSlotPayment_gspBidOfVCG (t b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    gspSlotPayment t (gspBidOfVCG t b σ) σ i = vcgSlotPayment t b σ i := by
  rw [gspSlotPayment_def, gspNextBid_gspBidOfVCG, vcgSlotPayment_def]

/-- Under `B = gspBidOfVCG t b σ`, the GSP slot loss equals the VCG slot loss at every slot
(`main.tex:180`). -/
@[simp]
theorem gspSlotLoss_gspBidOfVCG (t v b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    gspSlotLoss t v (gspBidOfVCG t b σ) σ i = vcgSlotLoss t v b σ i := by
  rw [gspSlotLoss_def, gspNextBid_gspBidOfVCG, vcgSlotLoss_def]

/-- Under `B = gspBidOfVCG t b σ`, the organizer's GSP revenue equals the VCG revenue
(`main.tex:180`). -/
@[simp]
theorem gspRevenue_gspBidOfVCG (t b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    gspRevenue t (gspBidOfVCG t b σ) σ = vcgRevenue t b σ := by
  simp only [gspRevenue_def, gspSlotPayment_gspBidOfVCG, vcgRevenue_def]

/-! ### Lemma 3: GSP Slot-Deviation Model and Strategic-Form Mechanism Equivalence -/

/-- Total loss of the participant originally on queue slot $k$ in the GSP positional queue auction
if they change their bid to move to queue slot $j$ while all other participants' bids and relative
queue order remain fixed (`main.tex:191, 205, 219`):
- moving to an earlier slot $j < k$ places participant $\sigma(k)$ ahead of $\sigma(j)$, incurring
  waiting time $\sum_{i < j} t_{\sigma(i)}$ and next-slot bid $B_{\sigma(j)}$;
- staying at $j = k$ or moving to a later slot $j > k$ places participant $\sigma(k)$ behind
  $\{i \le j \mid i \ne k\}$ and ahead of slot $j + 1$, incurring waiting time
  $\sum_{i \le j, i \ne k} t_{\sigma(i)}$ and next-slot bid `gspNextBid B σ j`. -/
def gspDeviatedSlotLoss (t v B : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (k j : Fin N) : ℝ :=
  if j < k then
    t (σ k) * (v (σ k) * (∑ i : Fin N with i < j, t (σ i)) + B (σ j))
  else
    t (σ k) * (v (σ k) * (∑ i : Fin N with i ≤ j ∧ i ≠ k, t (σ i)) + gspNextBid B σ j)

/-- Definitional equality for `gspDeviatedSlotLoss`. -/
theorem gspDeviatedSlotLoss_def (t v B : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (k j : Fin N) :
    gspDeviatedSlotLoss t v B σ k j =
      if j < k then
        t (σ k) * (v (σ k) * (∑ i : Fin N with i < j, t (σ i)) + B (σ j))
      else
        t (σ k) *
          (v (σ k) * (∑ i : Fin N with i ≤ j ∧ i ≠ k, t (σ i)) + gspNextBid B σ j) := by
  rfl

/-- Staying in slot $j = k$ yields the original GSP slot loss `gspSlotLoss t v B σ k`. -/
@[simp]
theorem gspDeviatedSlotLoss_self (t v B : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (k : Fin N) :
    gspDeviatedSlotLoss t v B σ k k = gspSlotLoss t v B σ k := by
  simp only [gspDeviatedSlotLoss_def, lt_irrefl, ↓reduceIte, gspSlotLoss_def]
  have hfilter : ({i : Fin N | i ≤ k ∧ i ≠ k} : Finset (Fin N)) =
      ({i : Fin N | i < k} : Finset (Fin N)) := by
    ext i
    simp [lt_iff_le_and_ne]
  rw [hfilter]

/-- **Unilateral bid deviation in `gspMechanism` equals negated `gspDeviatedSlotLoss`**: when
participant $\sigma(k)$ (with $\sigma = \mathrm{Tuple.sortDesc}\, B$) changes their bid to
$x \in \mathbb{R}$ and lands in slot $j = (\mathrm{Tuple.sortDesc}\, B')^{-1}(\sigma(k))$, their
new quasilinear utility equals $-\mathrm{gspDeviatedSlotLoss}(t, v, B, \sigma, k, j)$. -/
theorem gspMechanism_utility_update (t v B : Fin N → ℝ) (k : Fin N) (x : ℝ) :
    let σ := Tuple.sortDesc B
    let B' := Function.update B (σ k) x
    let j := (Tuple.sortDesc B').symm (σ k)
    (gspMechanism t).utility (σ k) (v (σ k)) B' = -gspDeviatedSlotLoss t v B σ k j := by
  intro σ B' j
  set σ' := Tuple.sortDesc B'
  have hperm : σ' = σ * slotInsertPerm k j := sortDesc_update_eq_mul_slotInsertPerm B k x
  have hslot : σ' j = σ k := σ'.apply_symm_apply (σ k)
  have hutil : (gspMechanism t).utility (σ k) (v (σ k)) B' = -gspSlotLoss t v B' σ' j := by
    have h := gspMechanism_utility_slot t v B' j
    change (gspMechanism t).utility (σ' j) (v (σ' j)) B' = -gspSlotLoss t v B' σ' j at h
    rwa [hslot] at h
  rw [hutil, gspSlotLoss_def, hslot, gspDeviatedSlotLoss_def]
  have hwait : (∑ m : Fin N with m < j, t (σ' m)) =
      if j < k then ∑ i : Fin N with i < j, t (σ i)
      else ∑ i : Fin N with i ≤ j ∧ i ≠ k, t (σ i) := by
    rw [hperm]
    simpa [Equiv.Perm.coe_mul, Function.comp_apply] using
      sum_comp_slotInsertPerm_lt (fun i ↦ t (σ i)) k j
  have hnext : gspNextBid B' σ' j = if j < k then B (σ j) else gspNextBid B σ j := by
    rw [gspNextBid_def]
    by_cases hjk : j < k
    · have hj1 : j.1 + 1 < N := by have : j.1 < k.1 := hjk; have := k.2; omega
      simp only [hj1, ↓reduceDIte, hjk, ↓reduceIte]
      let j1 : Fin N := ⟨j.1 + 1, hj1⟩
      have hne : σ' j1 ≠ σ k := fun h ↦
        (show j ≠ j1 from Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [j1]; omega)))
          (σ'.injective (hslot.trans h.symm))
      rw [show B' (σ' j1) = B (σ' j1) from Function.update_of_ne hne _ B]
      have hins : slotInsertPerm k j j1 = j := by
        rw [slotInsertPerm_apply_of_lt_of_mem hjk (Fin.lt_def.mpr (by dsimp [j1]; omega))
          (Fin.le_def.mpr (by dsimp [j1]; have : j.1 < k.1 := hjk; omega))]
        ext
        simp [j1]
      rw [hperm, Equiv.Perm.mul_apply, hins]
    · simp only [hjk, ↓reduceIte, gspNextBid_def]
      split_ifs with hj1
      · let j1 : Fin N := ⟨j.1 + 1, hj1⟩
        have hne : σ' j1 ≠ σ k := fun h ↦
          (show j ≠ j1 from Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [j1]; omega)))
            (σ'.injective (hslot.trans h.symm))
        rw [show B' (σ' j1) = B (σ' j1) from Function.update_of_ne hne _ B]
        have hins : slotInsertPerm k j j1 = j1 :=
          slotInsertPerm_apply_of_le_of_gt (not_lt.mp hjk)
            (Fin.lt_def.mpr (by dsimp [j1]; omega))
        rw [hperm, Equiv.Perm.mul_apply, hins]
      · rfl
  rw [hwait, hnext]
  split_ifs <;> rfl

/-- A bid vector $B$ sorted by $\sigma \in S_N$ forms a GSP positional queue auction Nash
equilibrium (`main.tex:184, 219`) if $B \circ \sigma$ is non-increasing and no participant in any
slot $k$ can strictly decrease their total slot loss by moving to another slot $j$. -/
def IsGSPNashEquilibrium (t v B : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : Prop :=
  Antitone (B ∘ σ) ∧ ∀ k j : Fin N, gspSlotLoss t v B σ k ≤ gspDeviatedSlotLoss t v B σ k j

/-- Definitional equality for `IsGSPNashEquilibrium`. -/
theorem isGSPNashEquilibrium_def (t v B : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    IsGSPNashEquilibrium t v B σ =
      (Antitone (B ∘ σ) ∧
        ∀ k j : Fin N, gspSlotLoss t v B σ k ≤ gspDeviatedSlotLoss t v B σ k j) := by
  rfl

/-- Logical characterization of `IsGSPNashEquilibrium`. -/
@[grind =]
theorem isGSPNashEquilibrium_iff {t v B : Fin N → ℝ} {σ : Equiv.Perm (Fin N)} :
    IsGSPNashEquilibrium t v B σ ↔
      Antitone (B ∘ σ) ∧
        ∀ k j : Fin N, gspSlotLoss t v B σ k ≤ gspDeviatedSlotLoss t v B σ k j := by
  rfl

/-- Loss change when participant $\sigma(k)$ moves to an earlier slot $j < k$ in GSP:
$\mathrm{gspDeviatedSlotLoss}(t, v, B, \sigma, k, j) - \mathrm{gspSlotLoss}(t, v, B, \sigma, k) =
t_{\sigma(k)} ((B_{\sigma(j)} - \mathrm{gspNextBid}(B, \sigma, k)) -
v_{\sigma(k)} \sum_{j \le i < k} t_{\sigma(i)})$. -/
theorem gspDeviatedSlotLoss_sub_gspSlotLoss_of_lt (t v B : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) {k j : Fin N} (hjk : j < k) :
    gspDeviatedSlotLoss t v B σ k j - gspSlotLoss t v B σ k =
      t (σ k) *
        ((B (σ j) - gspNextBid B σ k) -
          v (σ k) * ∑ i : Fin N with j ≤ i ∧ i < k, t (σ i)) := by
  simp only [gspDeviatedSlotLoss_def, hjk, ↓reduceIte, gspSlotLoss_def]
  have hwait_union : ({i : Fin N | i < k} : Finset (Fin N)) =
      ({i : Fin N | i < j} : Finset (Fin N)) ∪
        ({i : Fin N | j ≤ i ∧ i < k} : Finset (Fin N)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union, Fin.lt_def, Fin.le_def]
    have : j.1 < k.1 := hjk
    omega
  have hwait_disj : Disjoint ({i : Fin N | i < j} : Finset (Fin N))
      ({i : Fin N | j ≤ i ∧ i < k} : Finset (Fin N)) := by
    rw [disjoint_filter]
    intro i _ hi1 hi2
    exact not_le_of_gt hi1 hi2.1
  rw [hwait_union, sum_union hwait_disj]
  ring

/-- Loss change when participant $\sigma(k)$ moves to a later slot $j > k$ in GSP:
$\mathrm{gspDeviatedSlotLoss}(t, v, B, \sigma, k, j) - \mathrm{gspSlotLoss}(t, v, B, \sigma, k) =
t_{\sigma(k)} (v_{\sigma(k)} \sum_{k < i \le j} t_{\sigma(i)} -
(\mathrm{gspNextBid}(B, \sigma, k) - \mathrm{gspNextBid}(B, \sigma, j)))$. -/
theorem gspDeviatedSlotLoss_sub_gspSlotLoss_of_gt (t v B : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) {k j : Fin N} (hkj : k < j) :
    gspDeviatedSlotLoss t v B σ k j - gspSlotLoss t v B σ k =
      t (σ k) *
        (v (σ k) * (∑ i : Fin N with k < i ∧ i ≤ j, t (σ i)) -
          (gspNextBid B σ k - gspNextBid B σ j)) := by
  simp only [gspDeviatedSlotLoss_def, lt_asymm hkj, ↓reduceIte, gspSlotLoss_def]
  have hwait_union : ({i : Fin N | i ≤ j ∧ i ≠ k} : Finset (Fin N)) =
      ({i : Fin N | i < k} : Finset (Fin N)) ∪
        ({i : Fin N | k < i ∧ i ≤ j} : Finset (Fin N)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union, Fin.lt_def, Fin.le_def]
    have : k.1 < j.1 := hkj
    omega
  have hwait_disj : Disjoint ({i : Fin N | i < k} : Finset (Fin N))
      ({i : Fin N | k < i ∧ i ≤ j} : Finset (Fin N)) := by
    rw [disjoint_filter]
    intro i _ hi1 hi2
    exact lt_asymm hi1 hi2.1
  rw [hwait_union, sum_union hwait_disj]
  ring

/-- **Proof step 1 of Lemma 3 (`main.tex:195-219`, interval-sum form)**: when $t_i > 0$ for all $i$,
a bid vector $B$ sorted by $\sigma$ forms a GSP Nash equilibrium if and only if $B \circ \sigma$ is
non-increasing,
$v_{\sigma(k)} \sum_{j \le i < k} t_{\sigma(i)} \le
B_{\sigma(j)} - \mathrm{gspNextBid}(B, \sigma, k)$ for all $j < k$, and
$\mathrm{gspNextBid}(B, \sigma, k) - \mathrm{gspNextBid}(B, \sigma, j) \le
v_{\sigma(k)} \sum_{k < i \le j} t_{\sigma(i)}$ for all $k < j$. -/
theorem isGSPNashEquilibrium_iff_interval_sums {t v B : Fin N → ℝ} {σ : Equiv.Perm (Fin N)}
    (ht : ∀ i, 0 < t i) :
    IsGSPNashEquilibrium t v B σ ↔
      Antitone (B ∘ σ) ∧
        (∀ j k : Fin N, j < k →
          v (σ k) * (∑ i : Fin N with j ≤ i ∧ i < k, t (σ i)) ≤
            B (σ j) - gspNextBid B σ k) ∧
        (∀ k j : Fin N, k < j →
          gspNextBid B σ k - gspNextBid B σ j ≤
            v (σ k) * ∑ i : Fin N with k < i ∧ i ≤ j, t (σ i)) := by
  rw [isGSPNashEquilibrium_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun j k hjk ↦ ?_, fun k j hkj ↦ ?_⟩,
    fun ⟨hleft, hright⟩ k j ↦ ?_⟩
  · have hle := sub_nonneg.mpr (h k j)
    rw [gspDeviatedSlotLoss_sub_gspSlotLoss_of_lt t v B σ hjk] at hle
    have hnonneg := nonneg_of_mul_nonneg_right hle (ht (σ k))
    linarith
  · have hle := sub_nonneg.mpr (h k j)
    rw [gspDeviatedSlotLoss_sub_gspSlotLoss_of_gt t v B σ hkj] at hle
    have hnonneg := nonneg_of_mul_nonneg_right hle (ht (σ k))
    linarith
  · rcases lt_trichotomy j k with hjk | rfl | hkj
    · have hsub := gspDeviatedSlotLoss_sub_gspSlotLoss_of_lt t v B σ hjk
      have h0 : 0 ≤ t (σ k) *
          ((B (σ j) - gspNextBid B σ k) -
            v (σ k) * ∑ i : Fin N with j ≤ i ∧ i < k, t (σ i)) :=
        mul_nonneg (le_of_lt (ht (σ k))) (sub_nonneg.mpr (hleft j k hjk))
      linarith
    · simp
    · have hsub := gspDeviatedSlotLoss_sub_gspSlotLoss_of_gt t v B σ hkj
      have h0 : 0 ≤ t (σ k) *
          (v (σ k) * (∑ i : Fin N with k < i ∧ i ≤ j, t (σ i)) -
            (gspNextBid B σ k - gspNextBid B σ j)) :=
        mul_nonneg (le_of_lt (ht (σ k))) (sub_nonneg.mpr (hright k j hkj))
      linarith

/-- Positivity of $\sum_{j \le i < k} t_{\sigma(i)}$ when $j < k$ and $t_i > 0$. -/
private lemma sum_t_Ico_pos' {t : Fin N → ℝ} (ht : ∀ i, 0 < t i) (σ : Equiv.Perm (Fin N))
    {j k : Fin N} (hjk : j < k) :
    0 < ∑ i : Fin N with j ≤ i ∧ i < k, t (σ i) := by
  refine sum_pos (fun i _ ↦ ht (σ i)) ⟨j, ?_⟩
  simp [hjk]

/-- Positivity of $\sum_{k < i \le j} t_{\sigma(i)}$ when $k < j$ and $t_i > 0$. -/
private lemma sum_t_Ioc_pos' {t : Fin N → ℝ} (ht : ∀ i, 0 < t i) (σ : Equiv.Perm (Fin N))
    {k j : Fin N} (hkj : k < j) :
    0 < ∑ i : Fin N with k < i ∧ i ≤ j, t (σ i) := by
  refine sum_pos (fun i _ ↦ ht (σ i)) ⟨j, ?_⟩
  simp [hkj]

/-- **Proof step 2 of Lemma 3 (`main.tex:219`, quotient form)**: when $t_i > 0$ for all $i$, a bid
vector $B$ sorted by $\sigma$ forms a GSP Nash equilibrium if and only if $B \circ \sigma$ is
non-increasing,
$v_{\sigma(k)} \le (B_{\sigma(j)} - \mathrm{gspNextBid}(B, \sigma, k)) /
(\sum_{j \le i < k} t_{\sigma(i)})$ for all $j < k$, and
$(\mathrm{gspNextBid}(B, \sigma, k) - \mathrm{gspNextBid}(B, \sigma, j)) /
(\sum_{k < i \le j} t_{\sigma(i)}) \le v_{\sigma(k)}$ for all $k < j$. -/
theorem isGSPNashEquilibrium_iff_quotient_bounds {t v B : Fin N → ℝ} {σ : Equiv.Perm (Fin N)}
    (ht : ∀ i, 0 < t i) :
    IsGSPNashEquilibrium t v B σ ↔
      Antitone (B ∘ σ) ∧
        (∀ j k : Fin N, j < k →
          v (σ k) ≤
            (B (σ j) - gspNextBid B σ k) /
              (∑ i : Fin N with j ≤ i ∧ i < k, t (σ i))) ∧
        (∀ k j : Fin N, k < j →
          (gspNextBid B σ k - gspNextBid B σ j) /
              (∑ i : Fin N with k < i ∧ i ≤ j, t (σ i)) ≤
            v (σ k)) := by
  rw [isGSPNashEquilibrium_iff_interval_sums ht]
  refine and_congr_right fun _ ↦ and_congr
    (forall_congr' fun j ↦ forall_congr' fun k ↦ imp_congr_right fun hjk ↦ ?_)
    (forall_congr' fun k ↦ forall_congr' fun j ↦ imp_congr_right fun hkj ↦ ?_)
  · exact (le_div_iff₀ (sum_t_Ico_pos' ht σ hjk)).symm
  · exact (div_le_iff₀ (sum_t_Ioc_pos' ht σ hkj)).symm

/-- Any slot-deviation GSP Nash equilibrium `(B, Tuple.sortDesc B)` is a strategic-form Nash
equilibrium of `(gspMechanism t).inducedGame v` (unconditionally in `t` and `v`). -/
theorem isNashEquilibrium_gspMechanism_of_isGSPNashEquilibrium {t v B : Fin N → ℝ}
    (hne : IsGSPNashEquilibrium t v B (Tuple.sortDesc B)) :
    GameTheory.IsNashEquilibrium ((gspMechanism t).inducedGame v) B := by
  set σ := Tuple.sortDesc B
  rw [GameTheory.isNashEquilibrium_iff]
  intro p x
  simp only [Mechanism.inducedGame_def]
  let k := σ.symm p
  have hp : σ k = p := σ.apply_symm_apply p
  rw [← hp, gspMechanism_utility_slot t v B k, gspMechanism_utility_update t v B k x]
  exact neg_le_neg ((isGSPNashEquilibrium_iff.mp hne).2 k _)

/-- **Exact equivalence between `GameTheory.IsNashEquilibrium` on `gspMechanism` and
`IsGSPNashEquilibrium`**: when $t_i > 0$ and $v_i \ge 0$, a bid profile $B$ is a strategic-form
Nash equilibrium of `(gspMechanism t).inducedGame v` if and only if
`IsGSPNashEquilibrium t v B (Tuple.sortDesc B)`. -/
theorem isNashEquilibrium_gspMechanism_iff {t v B : Fin N → ℝ}
    (ht : ∀ i, 0 < t i) (hv : ∀ i, 0 ≤ v i) :
    GameTheory.IsNashEquilibrium ((gspMechanism t).inducedGame v) B ↔
      IsGSPNashEquilibrium t v B (Tuple.sortDesc B) := by
  refine ⟨fun hgame ↦ ?_, isNashEquilibrium_gspMechanism_of_isGSPNashEquilibrium⟩
  set σ := Tuple.sortDesc B
  have hanti : Antitone (B ∘ σ) := Tuple.antitone_sortDesc B
  rw [isGSPNashEquilibrium_iff]
  refine ⟨hanti, fun k j ↦ ?_⟩
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · let s : Finset (Fin N) := univ.filter fun i ↦ B (σ i) = B (σ j)
    have hs : s.Nonempty := ⟨j, by simp [s]⟩
    let L : Fin N := s.min' hs
    have hLmem : B (σ L) = B (σ j) := (mem_filter.mp (s.min'_mem hs)).2
    have hLj : L ≤ j := s.min'_le j (by simp [s])
    have hLk : L < k := lt_of_le_of_lt hLj hjk
    have hbdry : ∀ hL : 0 < L.1, B (σ L) < B (σ ⟨L.1 - 1, by omega⟩) := by
      intro hL
      let Lprev : Fin N := ⟨L.1 - 1, by omega⟩
      have hlt : Lprev < L := Fin.lt_def.mpr (by dsimp [Lprev]; omega)
      have hle : B (σ L) ≤ B (σ Lprev) := hanti (le_of_lt hlt)
      have hne_eq : B (σ Lprev) ≠ B (σ L) := by
        intro heq
        have hmem : Lprev ∈ s := by simp [s, heq, hLmem]
        exact not_le_of_gt hlt (s.min'_le Lprev hmem)
      exact lt_of_le_of_ne hle (Ne.symm hne_eq)
    obtain ⟨x, hx⟩ := exists_update_sortDesc_symm_eq_left B hLk hbdry
    have hdev : gspSlotLoss t v B σ k ≤ gspDeviatedSlotLoss t v B σ k L := by
      have h := (GameTheory.isNashEquilibrium_iff.mp hgame) (σ k) x
      simp only [Mechanism.inducedGame_def] at h
      have h1 := gspMechanism_utility_update t v B k x
      have h2 := gspMechanism_utility_slot t v B k
      dsimp only at h1
      rw [hx] at h1
      linarith
    have hstep : gspDeviatedSlotLoss t v B σ k L ≤ gspDeviatedSlotLoss t v B σ k j := by
      simp only [gspDeviatedSlotLoss_def, hLk, hjk, ↓reduceIte]
      have hsum : (∑ i : Fin N with i < L, t (σ i)) ≤ ∑ i : Fin N with i < j, t (σ i) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ le_of_lt (ht (σ i)))
        intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        exact lt_of_lt_of_le hi hLj
      have hmul : v (σ k) * (∑ i : Fin N with i < L, t (σ i)) ≤
          v (σ k) * (∑ i : Fin N with i < j, t (σ i)) :=
        mul_le_mul_of_nonneg_left hsum (hv (σ k))
      have htk : 0 ≤ t (σ k) := le_of_lt (ht (σ k))
      rw [hLmem]
      nlinarith
    exact hdev.trans hstep
  · simp
  · by_cases hj1 : j.1 + 1 < N
    · let j1 : Fin N := ⟨j.1 + 1, hj1⟩
      have hnext_j : gspNextBid B σ j = B (σ j1) := gspNextBid_of_adj B σ rfl
      by_cases heq : gspNextBid B σ k = B (σ j1)
      · have hsub := gspDeviatedSlotLoss_sub_gspSlotLoss_of_gt t v B σ hkj
        rw [hnext_j, heq, sub_self, sub_zero] at hsub
        have h0 : 0 ≤ t (σ k) * (v (σ k) * ∑ i : Fin N with k < i ∧ i ≤ j, t (σ i)) :=
          mul_nonneg (le_of_lt (ht (σ k)))
            (mul_nonneg (hv (σ k)) (sum_nonneg fun i _ ↦ le_of_lt (ht (σ i))))
        linarith
      · have hk1_lt : k.1 + 1 < N := by have : k.1 < j.1 := hkj; omega
        let k1 : Fin N := ⟨k.1 + 1, hk1_lt⟩
        have hnext_k : gspNextBid B σ k = B (σ k1) := gspNextBid_of_adj B σ rfl
        have hk1_le_j1 : k1 ≤ j1 :=
          Fin.le_def.mpr (by dsimp [k1, j1]; have : k.1 < j.1 := hkj; omega)
        have hlt_k1 : B (σ j1) < B (σ k1) :=
          lt_of_le_of_ne (hanti hk1_le_j1) (fun h ↦ heq (hnext_k.trans h.symm))
        let S : Finset (Fin N) := {m : Fin N | k < m ∧ m ≤ j ∧ B (σ j1) < B (σ m)}
        have hS_ne : S.Nonempty := ⟨k1, by
          simp only [S, mem_filter, mem_univ, true_and]
          exact ⟨Fin.lt_def.mpr (by dsimp [k1]; omega),
            Fin.le_def.mpr (by dsimp [k1]; exact Nat.succ_le_of_lt hkj), hlt_k1⟩⟩
        let j' : Fin N := S.max' hS_ne
        have hj'_mem : j' ∈ S := Finset.max'_mem S hS_ne
        simp only [S, mem_filter, mem_univ, true_and] at hj'_mem
        obtain ⟨hkj', hj'le, hj'_gt⟩ := hj'_mem
        have hj'1_lt : j'.1 + 1 < N := by have : j'.1 ≤ j.1 := hj'le; omega
        let j'1 : Fin N := ⟨j'.1 + 1, hj'1_lt⟩
        have hBj'1 : B (σ j'1) = B (σ j1) := by
          rcases eq_or_lt_of_le hj'le with heqj' | hltj'
          · congr 1
            exact congrArg σ
              (Fin.ext (by dsimp [j'1, j1]; exact congrArg (· + 1) (congrArg Fin.val heqj')))
          · refine le_antisymm ?_ (hanti (Fin.le_def.mpr (by dsimp [j'1, j1]; omega)))
            by_contra hnot
            have hmem : j'1 ∈ S := by
              simp only [S, mem_filter, mem_univ, true_and]
              exact ⟨lt_trans hkj' (Fin.lt_def.mpr (by dsimp [j'1]; omega)),
                Fin.le_def.mpr (by dsimp [j'1]; exact Nat.succ_le_of_lt hltj'), not_le.mp hnot⟩
            have hle_max := Finset.le_max' S j'1 hmem
            have : j'1.1 ≤ j'.1 := hle_max
            dsimp [j'1] at this
            omega
        have hbdry : ∀ hR : j'.1 + 1 < N, B (σ ⟨j'.1 + 1, hR⟩) < B (σ j') :=
          fun _ ↦ hBj'1.symm ▸ hj'_gt
        obtain ⟨x, hx⟩ := exists_update_sortDesc_symm_eq_right B hkj' hbdry
        have hdev : gspSlotLoss t v B σ k ≤ gspDeviatedSlotLoss t v B σ k j' := by
          have h := (GameTheory.isNashEquilibrium_iff.mp hgame) (σ k) x
          simp only [Mechanism.inducedGame_def] at h
          have h1 := gspMechanism_utility_update t v B k x
          have h2 := gspMechanism_utility_slot t v B k
          dsimp only at h1
          rw [hx] at h1
          linarith
        have hstep : gspDeviatedSlotLoss t v B σ k j' ≤ gspDeviatedSlotLoss t v B σ k j := by
          simp only [gspDeviatedSlotLoss_def, lt_asymm hkj', lt_asymm hkj, ↓reduceIte]
          have hnext_eq : gspNextBid B σ j' = gspNextBid B σ j := by
            rw [gspNextBid_of_adj B σ (k' := j'1) rfl, hBj'1, hnext_j]
          have hsum : (∑ i : Fin N with i ≤ j' ∧ i ≠ k, t (σ i)) ≤
              ∑ i : Fin N with i ≤ j ∧ i ≠ k, t (σ i) := by
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ le_of_lt (ht (σ i)))
            intro i hi
            simp only [mem_filter, mem_univ, true_and] at hi ⊢
            exact ⟨hi.1.trans hj'le, hi.2⟩
          have hmul : v (σ k) * (∑ i : Fin N with i ≤ j' ∧ i ≠ k, t (σ i)) ≤
              v (σ k) * (∑ i : Fin N with i ≤ j ∧ i ≠ k, t (σ i)) :=
            mul_le_mul_of_nonneg_left hsum (hv (σ k))
          have htk : 0 ≤ t (σ k) := le_of_lt (ht (σ k))
          rw [hnext_eq]
          nlinarith
        exact hdev.trans hstep
    · obtain ⟨x, hx⟩ := exists_update_sortDesc_symm_eq_right B hkj (fun hR ↦ (hj1 hR).elim)
      have h := (GameTheory.isNashEquilibrium_iff.mp hgame) (σ k) x
      simp only [Mechanism.inducedGame_def] at h
      have h1 := gspMechanism_utility_update t v B k x
      have h2 := gspMechanism_utility_slot t v B k
      dsimp only at h1
      rw [hx] at h1
      linarith

/-- Every VCG Nash equilibrium $(b, \sigma)$ with positive service times $t_i > 0$ and
non-negative bids $b_i \ge 0$ maps under `gspBidOfVCG t b σ` to a GSP Nash equilibrium with the
same queue order $\sigma$, individual payments, slot losses, and organizer revenue. -/
theorem isGSPNashEquilibrium_gspBidOfVCG {t v b : Fin N → ℝ} {σ : Equiv.Perm (Fin N)}
    (ht : ∀ i, 0 < t i) (hb : ∀ i, 0 ≤ b i) (hne : IsVCGNashEquilibrium t v b σ) :
    IsGSPNashEquilibrium t v (gspBidOfVCG t b σ) σ := by
  obtain ⟨_, hvcg_left, hvcg_right⟩ := (isVCGNashEquilibrium_iff_interval_sums ht).mp hne
  rw [isGSPNashEquilibrium_iff_interval_sums ht]
  refine ⟨fun j k hjk ↦ ?_, fun j k hjk ↦ ?_, fun k j hkj ↦ ?_⟩
  · simp only [Function.comp_apply, gspBidOfVCG_apply_slot]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦
      mul_nonneg (le_of_lt (ht (σ i))) (hb (σ i)))
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact hjk.trans hi
  · rw [gspBidOfVCG_apply_slot, gspNextBid_gspBidOfVCG]
    have hsplit : ({i : Fin N | j ≤ i} : Finset (Fin N)) =
        ({i : Fin N | j ≤ i ∧ i ≤ k} : Finset (Fin N)) ∪
          ({i : Fin N | k < i} : Finset (Fin N)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_union, Fin.le_def, Fin.lt_def]
      have : j.1 < k.1 := hjk
      omega
    have hdisj : Disjoint ({i : Fin N | j ≤ i ∧ i ≤ k} : Finset (Fin N))
        ({i : Fin N | k < i} : Finset (Fin N)) := by
      rw [disjoint_filter]
      intro i _ hi1 hi2
      exact not_lt_of_ge hi1.2 hi2
    rw [hsplit, sum_union hdisj, add_sub_cancel_right]
    have hsub : ({i : Fin N | j ≤ i ∧ i < k} : Finset (Fin N)) ⊆
        ({i : Fin N | j ≤ i ∧ i ≤ k} : Finset (Fin N)) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact ⟨hi.1, le_of_lt hi.2⟩
    exact (hvcg_left j k hjk).trans
      (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
        mul_nonneg (le_of_lt (ht (σ i))) (hb (σ i)))
  · rw [gspNextBid_gspBidOfVCG, gspNextBid_gspBidOfVCG]
    have hsplit : ({i : Fin N | k < i} : Finset (Fin N)) =
        ({i : Fin N | k < i ∧ i ≤ j} : Finset (Fin N)) ∪
          ({i : Fin N | j < i} : Finset (Fin N)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_union, Fin.le_def, Fin.lt_def]
      have : k.1 < j.1 := hkj
      omega
    have hdisj : Disjoint ({i : Fin N | k < i ∧ i ≤ j} : Finset (Fin N))
        ({i : Fin N | j < i} : Finset (Fin N)) := by
      rw [disjoint_filter]
      intro i _ hi1 hi2
      exact not_lt_of_ge hi1.2 hi2
    rw [hsplit, sum_union hdisj, add_sub_cancel_right]
    exact hvcg_right k j hkj

/-! ### Lemma 3: Exact Bilateral Bid-Difference Characterization -/

/-- **Lemma 3 (`main.tex:183-224`, exact repaired `iff` characterization via `gspExtBid`)**: when
$t_i > 0$, a bid profile $B$ sorted by $\sigma$ forms a GSP Nash equilibrium if and only if
$B \circ \sigma$ is non-increasing and for all extended indices $j, k \in \mathrm{Fin}\, (N + 1)$:
1. whenever $j.1 + 1 < k.1$,
   $v_{\sigma(k-1)} \sum_{j \le i < k-1} t_{\sigma(i)} \le
   \mathrm{gspExtBid}(B, \sigma, j) - \mathrm{gspExtBid}(B, \sigma, k)$; and
2. whenever $0 < j.1$ and $j < k$,
   $\mathrm{gspExtBid}(B, \sigma, j) - \mathrm{gspExtBid}(B, \sigma, k) \le
   v_{\sigma(j-1)} \sum_{j \le i < k} t_{\sigma(i)}$. -/
theorem isGSPNashEquilibrium_iff_extBid_sub_bounds {t v B : Fin N → ℝ} {σ : Equiv.Perm (Fin N)}
    (ht : ∀ i, 0 < t i) :
    IsGSPNashEquilibrium t v B σ ↔
      Antitone (B ∘ σ) ∧
        (∀ j k : Fin (N + 1), (hj : j.1 + 1 < k.1) →
          let km : Fin N := ⟨k.1 - 1, by have := k.2; omega⟩
          v (σ km) * (∑ i : Fin N with j.1 ≤ i.1 ∧ i.1 < km.1, t (σ i)) ≤
            gspExtBid B σ j - gspExtBid B σ k) ∧
        (∀ j k : Fin (N + 1), (hj : 0 < j.1) → j < k →
          let jm : Fin N := ⟨j.1 - 1, by have := j.2; omega⟩
          gspExtBid B σ j - gspExtBid B σ k ≤
            v (σ jm) * ∑ i : Fin N with j.1 ≤ i.1 ∧ i.1 < k.1, t (σ i)) := by
  rw [isGSPNashEquilibrium_iff_interval_sums ht]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · constructor
    · intro hleft j k hj
      let jN : Fin N := ⟨j.1, by have := k.2; omega⟩
      let km : Fin N := ⟨k.1 - 1, by have := k.2; omega⟩
      have hjkm : jN < km := Fin.lt_def.mpr (by dsimp [jN, km]; omega)
      have h1 := hleft jN km hjkm
      have hj_ext : gspExtBid B σ j = B (σ jN) := by
        rw [show j = jN.castSucc from Fin.ext rfl, gspExtBid_castSucc]
      have hk_ext : gspExtBid B σ k = gspNextBid B σ km := by
        rw [show k = km.succ from Fin.ext (by change k.1 = km.1 + 1; dsimp [km]; omega),
          gspExtBid_succ]
      have hfilter : ({i : Fin N | jN ≤ i ∧ i < km} : Finset (Fin N)) =
          ({i : Fin N | j.1 ≤ i.1 ∧ i.1 < km.1} : Finset (Fin N)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, Fin.le_def, Fin.lt_def, jN]
      dsimp only
      rw [hj_ext, hk_ext, ← hfilter]
      exact h1
    · intro hext j k hjk
      have hj : j.castSucc.1 + 1 < k.succ.1 := by
        simp only [Fin.val_castSucc, Fin.val_succ]
        have : j.1 < k.1 := hjk
        omega
      have h1 := hext j.castSucc k.succ hj
      dsimp only at h1
      rw [gspExtBid_castSucc, gspExtBid_succ] at h1
      have hkm : (⟨k.succ.1 - 1, by have := k.succ.2; omega⟩ : Fin N) = k := by
        ext; simp
      have hfilter : ({i : Fin N | j.castSucc.1 ≤ i.1 ∧ i.1 < k.succ.1 - 1} : Finset (Fin N)) =
          ({i : Fin N | j ≤ i ∧ i < k} : Finset (Fin N)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, Fin.val_castSucc, Fin.val_succ, Fin.le_def,
          Fin.lt_def]
        omega
      rw [hfilter, hkm] at h1
      exact h1
  · constructor
    · intro hright j k hj hjk
      let jm : Fin N := ⟨j.1 - 1, by have := j.2; omega⟩
      let km : Fin N := ⟨k.1 - 1, by have := k.2; omega⟩
      have hlt : jm < km := Fin.lt_def.mpr (by dsimp [jm, km]; have : j.1 < k.1 := hjk; omega)
      have h1 := hright jm km hlt
      have hj_ext : gspExtBid B σ j = gspNextBid B σ jm := by
        rw [show j = jm.succ from Fin.ext (by change j.1 = jm.1 + 1; dsimp [jm]; omega),
          gspExtBid_succ]
      have hk_ext : gspExtBid B σ k = gspNextBid B σ km := by
        rw [show k = km.succ from Fin.ext (by
          change k.1 = km.1 + 1; dsimp [km]; have : j.1 < k.1 := hjk; omega),
          gspExtBid_succ]
      have hfilter : ({i : Fin N | jm < i ∧ i ≤ km} : Finset (Fin N)) =
          ({i : Fin N | j.1 ≤ i.1 ∧ i.1 < k.1} : Finset (Fin N)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def, jm, km]
        have : j.1 < k.1 := hjk
        omega
      dsimp only
      rw [hj_ext, hk_ext, ← hfilter]
      exact h1
    · intro hext k j hkj
      have hkpos : 0 < k.succ.1 := by simp
      have hlt : k.succ < j.succ := Fin.succ_lt_succ_iff.mpr hkj
      have h1 := hext k.succ j.succ hkpos hlt
      dsimp only at h1
      rw [gspExtBid_succ, gspExtBid_succ] at h1
      have hjm : (⟨k.succ.1 - 1, by have := k.succ.2; omega⟩ : Fin N) = k := by
        ext; simp
      rw [hjm] at h1
      have hfilter : ({i : Fin N | k.succ.1 ≤ i.1 ∧ i.1 < j.succ.1} : Finset (Fin N)) =
          ({i : Fin N | k < i ∧ i ≤ j} : Finset (Fin N)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def, Fin.val_succ]
        omega
      rwa [hfilter] at h1

/-- **Lemma 3 (`main.tex:183-224`, mechanism-game `iff` form)**: when $t_i > 0$ and $v_i \ge 0$,
`GameTheory.IsNashEquilibrium ((gspMechanism t).inducedGame v) B` holds if and only if the
extended bid differences under $\sigma = \mathrm{Tuple.sortDesc}\, B$ satisfy the repaired
bilateral Lemma 3 inequalities. -/
theorem isNashEquilibrium_gspMechanism_iff_extBid_sub_bounds {t v B : Fin N → ℝ}
    (ht : ∀ i, 0 < t i) (hv : ∀ i, 0 ≤ v i) :
    GameTheory.IsNashEquilibrium ((gspMechanism t).inducedGame v) B ↔
      let σ := Tuple.sortDesc B
      (∀ j k : Fin (N + 1), (hj : j.1 + 1 < k.1) →
        let km : Fin N := ⟨k.1 - 1, by have := k.2; omega⟩
        v (σ km) * (∑ i : Fin N with j.1 ≤ i.1 ∧ i.1 < km.1, t (σ i)) ≤
          gspExtBid B σ j - gspExtBid B σ k) ∧
      (∀ j k : Fin (N + 1), (hj : 0 < j.1) → j < k →
        let jm : Fin N := ⟨j.1 - 1, by have := j.2; omega⟩
        gspExtBid B σ j - gspExtBid B σ k ≤
          v (σ jm) * ∑ i : Fin N with j.1 ≤ i.1 ∧ i.1 < k.1, t (σ i)) := by
  rw [isNashEquilibrium_gspMechanism_iff ht hv, isGSPNashEquilibrium_iff_extBid_sub_bounds ht]
  exact and_iff_right (Tuple.antitone_sortDesc B)

/-- **Lemma 3 (`main.tex:183-224`, interior pairwise bid-difference bounds)**: in any GSP Nash
equilibrium $(B, \sigma)$ with $t_i > 0$, for all slots $j < k$ in `Fin N`:
1. $v_{\sigma(k-1)} \sum_{j \le i < k-1} t_{\sigma(i)} \le B_{\sigma(j)} - B_{\sigma(k)}$
   (matching the lower bound in `main.tex:186`); and
2. when $0 < j.1$,
   $B_{\sigma(j)} - B_{\sigma(k)} \le v_{\sigma(j-1)} \sum_{j \le i < k} t_{\sigma(i)}$
   (repaired from the mis-indexed upper bound in `main.tex:186`). -/
theorem isGSPNashEquilibrium_bid_sub_bounds {t v B : Fin N → ℝ} {σ : Equiv.Perm (Fin N)}
    (ht : ∀ i, 0 < t i) (hne : IsGSPNashEquilibrium t v B σ) {j k : Fin N} (hjk : j < k) :
    v (σ (vcgPrevSlot k)) *
        (∑ i : Fin N with j ≤ i ∧ i < vcgPrevSlot k, t (σ i)) ≤
      B (σ j) - B (σ k) ∧
      (0 < j.1 →
        B (σ j) - B (σ k) ≤
          v (σ (vcgPrevSlot j)) * ∑ i : Fin N with j ≤ i ∧ i < k, t (σ i)) := by
  obtain ⟨hanti, hleft, hright⟩ := (isGSPNashEquilibrium_iff_extBid_sub_bounds ht).mp hne
  have hjk_val : j.1 < k.1 := hjk
  refine ⟨?_, fun hjpos ↦ ?_⟩
  · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hjk_val) with hj1 | hj1
    · have h1 := hleft j.castSucc k.castSucc hj1
      dsimp only at h1
      rw [gspExtBid_castSucc, gspExtBid_castSucc] at h1
      have hkm : (⟨k.castSucc.1 - 1, by have := k.castSucc.2; omega⟩ : Fin N) =
          vcgPrevSlot k := by
        ext; simp
      have hfilter :
          ({i : Fin N | j.castSucc.1 ≤ i.1 ∧ i.1 < k.castSucc.1 - 1} : Finset (Fin N)) =
            ({i : Fin N | j ≤ i ∧ i < vcgPrevSlot k} : Finset (Fin N)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, Fin.val_castSucc, Fin.le_def, Fin.lt_def,
          val_vcgPrevSlot]
      rw [hfilter, hkm] at h1
      exact h1
    · have hprev_eq : vcgPrevSlot k = j := Fin.ext (by simp [val_vcgPrevSlot]; omega)
      rw [hprev_eq]
      have hempty : ({i : Fin N | j ≤ i ∧ i < j} : Finset (Fin N)) = ∅ := by
        ext i
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
        exact fun hle ↦ not_lt_of_ge hle
      rw [hempty, sum_empty, mul_zero, sub_nonneg]
      exact hanti (le_of_lt hjk)
  · have h2 := hright j.castSucc k.castSucc hjpos (Fin.castSucc_lt_castSucc_iff.mpr hjk)
    dsimp only at h2
    rw [gspExtBid_castSucc, gspExtBid_castSucc] at h2
    have hjm : (⟨j.castSucc.1 - 1, by have := j.castSucc.2; omega⟩ : Fin N) = vcgPrevSlot j := by
      ext; simp
    rw [hjm] at h2
    have hfilter : ({i : Fin N | j.castSucc.1 ≤ i.1 ∧ i.1 < k.castSucc.1} : Finset (Fin N)) =
        ({i : Fin N | j ≤ i ∧ i < k} : Finset (Fin N)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, Fin.val_castSucc, Fin.le_def, Fin.lt_def]
    rwa [hfilter] at h2

/-- The printed bilateral inequality in Lemma 3 (`main.tex:186, 222`): for all $j < k$ with
$0 < j.1$,
$v_{\sigma(k-1)} \sum_{j \le i < k-1} t_{\sigma(i)} \le B_{\sigma(j)} - B_{\sigma(k)} \le
v_{\sigma(k-1)} \sum_{j-1 \le i < k-1} t_{\sigma(i)}$. -/
def IsGSPPrintedLemma3Condition (t v B : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : Prop :=
  ∀ j k : Fin N, j < k → 0 < j.1 →
    v (σ (vcgPrevSlot k)) *
        (∑ i : Fin N with j ≤ i ∧ i < vcgPrevSlot k, t (σ i)) ≤
      B (σ j) - B (σ k) ∧
      B (σ j) - B (σ k) ≤
        v (σ (vcgPrevSlot k)) *
          ∑ i : Fin N with vcgPrevSlot j ≤ i ∧ i < vcgPrevSlot k, t (σ i)

/-- Logical characterization of `IsGSPPrintedLemma3Condition`. -/
theorem isGSPPrintedLemma3Condition_iff {t v B : Fin N → ℝ} {σ : Equiv.Perm (Fin N)} :
    IsGSPPrintedLemma3Condition t v B σ ↔
      ∀ j k : Fin N, j < k → 0 < j.1 →
        v (σ (vcgPrevSlot k)) *
            (∑ i : Fin N with j ≤ i ∧ i < vcgPrevSlot k, t (σ i)) ≤
          B (σ j) - B (σ k) ∧
          B (σ j) - B (σ k) ≤
            v (σ (vcgPrevSlot k)) *
              ∑ i : Fin N with vcgPrevSlot j ≤ i ∧ i < vcgPrevSlot k, t (σ i) := by
  rfl

end Papers.arxiv_2512_11185
