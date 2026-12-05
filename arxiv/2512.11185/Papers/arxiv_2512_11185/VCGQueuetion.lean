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

public import Papers.arxiv_2512_11185.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# VCG Positional Queuetions: Mechanism Definition and Nash Equilibrium Characterization

This module formalizes Definition 2 and Lemma 2 of Section 4 of Vladimir Yankovskiy,
*"Positional queuetions"* (`arXiv:2512.11185v1`, `main.tex`,
lines 100–143), and establishes the exact equivalence between `GameTheory.IsNashEquilibrium` on
the induced strategic-form game of `vcgMechanism` and the paper's slot-deviation equilibrium
predicate `IsVCGNashEquilibrium`:

- **Definition 2 — VCG positional queue auction (`main.tex:102-110`)**:
  - Slot payment $t_{\sigma(i)} \sum_{j > i} t_{\sigma(j)} b_{\sigma(j)}$ (`vcgSlotPayment`),
    slot loss $t_{\sigma(i)}(v_{\sigma(i)} \sum_{j < i} t_{\sigma(j)} +
    \sum_{j > i} t_{\sigma(j)} b_{\sigma(j)})$ (`vcgSlotLoss`), organizer revenue
    $\sum_{i < j} t_{\sigma(i)} t_{\sigma(j)} b_{\sigma(j)}$ (`vcgRevenue`), and the canonical
    mechanism instance `vcgMechanism` sorting bids via `Tuple.sortDesc`.
- **Lemma 2 — VCG Nash equilibrium characterization (`main.tex:111-143`)**:
  - Exact slot-deviation utility identity `vcgMechanism_utility_update` connecting unilateral bid
    deviations in `vcgMechanism` to `vcgDeviatedSlotLoss`.
  - Interval-sum characterization (`isVCGNashEquilibrium_iff_interval_sums`, `main.tex:120-128`),
    weighted-average quotient bounds (`isVCGNashEquilibrium_iff_quotient_bounds`,
    `main.tex:130-132`), bid-centered neighbor bounds $v_{\sigma(k+1)} \le b_{\sigma(k)} \le
    v_{\sigma(k-1)}$ (`isVCGNashEquilibrium_iff_bid_bounds`, `main.tex:114`), and value-centered
    neighbor bounds $b_{\sigma(k+1)} \le v_{\sigma(k)} \le b_{\sigma(k-1)}$
    (`isVCGNashEquilibrium_iff_value_bounds`, `main.tex:136, 140`).
  - **Exact mechanism Nash equilibrium equivalence**: `isNashEquilibrium_vcgMechanism_iff` and
    `isNashEquilibrium_vcgMechanism_iff_bid_bounds`, proving that when $t_i > 0$,
    `GameTheory.IsNashEquilibrium ((vcgMechanism t).inducedGame v) b` is equivalent to
    `IsVCGNashEquilibrium t v b (Tuple.sortDesc b)` and to the local neighbor inequalities of
    Lemma 2.

## Main declarations

- `Papers.«arxiv-2512.11185».vcgSlotPayment`, `Papers.«arxiv-2512.11185».vcgSlotLoss`,
  `Papers.«arxiv-2512.11185».vcgRevenue`, `Papers.«arxiv-2512.11185».vcgMechanism`: VCG queue
  payments, slot losses, organizer revenue, and mechanism instance (`main.tex:102-110`).
- `Papers.«arxiv-2512.11185».vcgDeviatedSlotLoss`,
  `Papers.«arxiv-2512.11185».vcgMechanism_utility_update`,
  `Papers.«arxiv-2512.11185».IsVCGNashEquilibrium`,
  `Papers.«arxiv-2512.11185».isVCGNashEquilibrium_iff_interval_sums`,
  `Papers.«arxiv-2512.11185».isVCGNashEquilibrium_iff_quotient_bounds`,
  `Papers.«arxiv-2512.11185».isVCGNashEquilibrium_iff_bid_bounds`,
  `Papers.«arxiv-2512.11185».isVCGNashEquilibrium_iff_value_bounds`,
  `Papers.«arxiv-2512.11185».isNashEquilibrium_vcgMechanism_iff`,
  `Papers.«arxiv-2512.11185».isNashEquilibrium_vcgMechanism_iff_bid_bounds`: Lemma 2
  characterizations and exact link to `GameTheory.IsNashEquilibrium` (`main.tex:111-143`).

## Source correspondence

- `main.tex`, lines 102–110 (Definition 2, VCG queuetion):
  `vcgSlotPayment`, `vcgSlotLoss`, `vcgSlotLoss_eq_waitingLoss_add_vcgSlotPayment`, `vcgRevenue`,
  `vcgRevenue_eq_sum_sum`, `vcgMechanism`, `vcgMechanism_utility_slot`.
- `main.tex`, lines 111–143 (Lemma 2 and proof):
  `vcgDeviatedSlotLoss`, `vcgMechanism_utility_update`, `IsVCGNashEquilibrium`,
  `isVCGNashEquilibrium_iff_interval_sums`, `isVCGNashEquilibrium_iff_quotient_bounds`,
  `isVCGNashEquilibrium_iff_bid_bounds`, `isVCGNashEquilibrium_iff_value_bounds`,
  `isNashEquilibrium_vcgMechanism_iff`, `isNashEquilibrium_vcgMechanism_iff_bid_bounds`,
  `isVCGNashEquilibrium_truthful_of_antitone`, `isNashEquilibrium_vcgMechanism_truthful`.
  (In the intermediate quotient display of the proof at `main.tex:132`, the left- and right-hand
  quotients are swapped relative to the interval inequalities in lines 122 and 126 and the
  denominator of the left quotient prints $j \le i < j$ in place of $j \le i < k$, while lines 136
  and 140 recover the neighbor inequalities.)
-/

public section

namespace Papers.arxiv_2512_11185

open Finset

variable {N : ℕ}

/-! ### Definition 2: VCG Positional Queue Auction -/

/-- Payment $t_{\sigma(i)} \sum_{j > i} t_{\sigma(j)} b_{\sigma(j)}$ charged to participant
$\sigma(i)$ in queue slot $i$ under the VCG positional queue auction (`main.tex:104`). -/
def vcgSlotPayment (t b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) : ℝ :=
  t (σ i) * ∑ j : Fin N with i < j, t (σ j) * b (σ j)

/-- Definitional equality for `vcgSlotPayment`. -/
theorem vcgSlotPayment_def (t b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    vcgSlotPayment t b σ i = t (σ i) * ∑ j : Fin N with i < j, t (σ j) * b (σ j) := by
  rfl

/-- Pointwise evaluation of `vcgSlotPayment`. -/
@[grind =]
theorem vcgSlotPayment_apply (t b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    vcgSlotPayment t b σ i = t (σ i) * ∑ j : Fin N with i < j, t (σ j) * b (σ j) := by
  rfl

/-- Total loss $t_{\sigma(i)} (v_{\sigma(i)} \sum_{j < i} t_{\sigma(j)} +
\sum_{j > i} t_{\sigma(j)} b_{\sigma(j)})$ of the participant on queue slot $i$ in the VCG
positional queue auction (`main.tex:109`). -/
def vcgSlotLoss (t v b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) : ℝ :=
  t (σ i) *
    (v (σ i) * (∑ j : Fin N with j < i, t (σ j)) +
      ∑ j : Fin N with i < j, t (σ j) * b (σ j))

/-- Definitional equality for `vcgSlotLoss`. -/
theorem vcgSlotLoss_def (t v b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    vcgSlotLoss t v b σ i =
      t (σ i) *
        (v (σ i) * (∑ j : Fin N with j < i, t (σ j)) +
          ∑ j : Fin N with i < j, t (σ j) * b (σ j)) := by
  rfl

/-- Decomposition of `vcgSlotLoss` into waiting loss plus VCG payment when $v_k = w_k / t_k$ and
$t_{\sigma(i)} \ne 0$. -/
theorem vcgSlotLoss_eq_waitingLoss_add_vcgSlotPayment (t w b : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) {i : Fin N} (hti : t (σ i) ≠ 0) :
    vcgSlotLoss t (timeValueRatio t w) b σ i =
      waitingLoss t w σ i + vcgSlotPayment t b σ i := by
  rw [vcgSlotLoss_def, waitingLoss_eq_service_mul_timeValueRatio t w σ hti,
    waitingTime_apply, vcgSlotPayment_def]
  ring

/-- Organizer's revenue $\sum_{i} t_{\sigma(i)} \sum_{j > i} t_{\sigma(j)} b_{\sigma(j)}$ in the
VCG positional queue auction (`main.tex:109`). -/
def vcgRevenue (t b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : ℝ :=
  ∑ i : Fin N, vcgSlotPayment t b σ i

/-- Definitional equality for `vcgRevenue`. -/
theorem vcgRevenue_def (t b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    vcgRevenue t b σ = ∑ i : Fin N, vcgSlotPayment t b σ i := by
  rfl

/-- Double-sum expansion $\sum_{i} \sum_{j > i} t_{\sigma(i)} t_{\sigma(j)} b_{\sigma(j)}$ of the
organizer's VCG revenue (`main.tex:109`). -/
theorem vcgRevenue_eq_sum_sum (t b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    vcgRevenue t b σ =
      ∑ i : Fin N, ∑ j : Fin N with i < j, t (σ i) * t (σ j) * b (σ j) := by
  simp only [vcgRevenue_def, vcgSlotPayment_def, Finset.mul_sum, mul_assoc]

/-- The VCG positional queue auction packaged as an instance of `Mechanism` (`Definition 1` and
`Definition 2`, `main.tex:73-85, 102-109`): each participant $p \in \mathrm{Fin}\, N$ has private
type $v_p \in \mathbb{R}$ (with waiting-time value $w_p = t_p v_p$), submits a real bid
$b_p \in \mathbb{R}$, receives queue slot $\sigma^{-1}(p)$ under $\sigma = \mathrm{Tuple.sortDesc}\,
b$, values queue assignment $\sigma$ at $-t_p v_p \sum_{j < \sigma^{-1}(p)} t_{\sigma(j)}$, and
pays $\mathrm{vcgSlotPayment}(t, b, \sigma, \sigma^{-1}(p))$. -/
noncomputable def vcgMechanism (t : Fin N → ℝ) :
    Mechanism (Fin N) (fun _ ↦ ℝ) (fun _ ↦ ℝ) (Equiv.Perm (Fin N)) where
  valuation p vp σ := -t p * (vp * waitingTime t σ (σ.symm p))
  outcome b := Tuple.sortDesc b
  payment p b := vcgSlotPayment t b (Tuple.sortDesc b) ((Tuple.sortDesc b).symm p)

/-- Definitional equality for `(vcgMechanism t).valuation`. -/
@[simp]
theorem vcgMechanism_valuation (t : Fin N → ℝ) (p : Fin N) (vp : ℝ) (σ : Equiv.Perm (Fin N)) :
    (vcgMechanism t).valuation p vp σ = -t p * (vp * waitingTime t σ (σ.symm p)) := by
  rfl

/-- Definitional equality for `(vcgMechanism t).outcome`. -/
@[simp]
theorem vcgMechanism_outcome (t b : Fin N → ℝ) :
    (vcgMechanism t).outcome b = Tuple.sortDesc b := by
  rfl

/-- Definitional equality for `(vcgMechanism t).payment`. -/
@[simp]
theorem vcgMechanism_payment (t : Fin N → ℝ) (p : Fin N) (b : Fin N → ℝ) :
    (vcgMechanism t).payment p b =
      vcgSlotPayment t b (Tuple.sortDesc b) ((Tuple.sortDesc b).symm p) := by
  rfl

/-- In `vcgMechanism t`, the quasilinear utility of the participant assigned to slot $i$ under
$\sigma = \mathrm{Tuple.sortDesc}\, b$ is the negation of their total slot loss
`vcgSlotLoss t v b (Tuple.sortDesc b) i`. -/
theorem vcgMechanism_utility_slot (t v b : Fin N → ℝ) (i : Fin N) :
    (vcgMechanism t).utility (Tuple.sortDesc b i) (v (Tuple.sortDesc b i)) b =
      -vcgSlotLoss t v b (Tuple.sortDesc b) i := by
  simp only [Mechanism.utility_apply, vcgMechanism_valuation, vcgMechanism_outcome,
    vcgMechanism_payment, Equiv.symm_apply_apply, waitingTime_apply, vcgSlotPayment_def,
    vcgSlotLoss_def]
  ring

/-! ### Slot-Deviation Model and Exact Mechanism-Utility Bridge -/

/-- Total loss of the participant originally on queue slot $k$ if they change their bid to move to
queue slot $j$ while all other participants' bids and relative queue order remain fixed
(`main.tex:118`). -/
def vcgDeviatedSlotLoss (t v b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (k j : Fin N) : ℝ :=
  if j < k then
    t (σ k) *
      (v (σ k) * (∑ i : Fin N with i < j, t (σ i)) +
        ∑ i : Fin N with j ≤ i ∧ i ≠ k, t (σ i) * b (σ i))
  else
    t (σ k) *
      (v (σ k) * (∑ i : Fin N with i ≤ j ∧ i ≠ k, t (σ i)) +
        ∑ i : Fin N with j < i, t (σ i) * b (σ i))

/-- Definitional equality for `vcgDeviatedSlotLoss`. -/
theorem vcgDeviatedSlotLoss_def (t v b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (k j : Fin N) :
    vcgDeviatedSlotLoss t v b σ k j =
      if j < k then
        t (σ k) *
          (v (σ k) * (∑ i : Fin N with i < j, t (σ i)) +
            ∑ i : Fin N with j ≤ i ∧ i ≠ k, t (σ i) * b (σ i))
      else
        t (σ k) *
          (v (σ k) * (∑ i : Fin N with i ≤ j ∧ i ≠ k, t (σ i)) +
            ∑ i : Fin N with j < i, t (σ i) * b (σ i)) := by
  rfl

/-- Staying in slot $j = k$ yields the original slot loss `vcgSlotLoss t v b σ k`. -/
@[simp]
theorem vcgDeviatedSlotLoss_self (t v b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (k : Fin N) :
    vcgDeviatedSlotLoss t v b σ k k = vcgSlotLoss t v b σ k := by
  simp only [vcgDeviatedSlotLoss_def, lt_irrefl, ↓reduceIte, vcgSlotLoss_def]
  have hfilter : ({i : Fin N | i ≤ k ∧ i ≠ k} : Finset (Fin N)) =
      ({i : Fin N | i < k} : Finset (Fin N)) := by
    ext i
    simp [lt_iff_le_and_ne]
  rw [hfilter]

/-- **Unilateral bid deviation in `vcgMechanism` equals negated `vcgDeviatedSlotLoss`**: when
participant $\sigma(k)$ (with $\sigma = \mathrm{Tuple.sortDesc}\, b$) changes their bid to
$x \in \mathbb{R}$ and lands in slot $j = (\mathrm{Tuple.sortDesc}\, b')^{-1}(\sigma(k))$, their
new quasilinear utility equals $-\mathrm{vcgDeviatedSlotLoss}(t, v, b, \sigma, k, j)$. -/
theorem vcgMechanism_utility_update (t v b : Fin N → ℝ) (k : Fin N) (x : ℝ) :
    let σ := Tuple.sortDesc b
    let b' := Function.update b (σ k) x
    let j := (Tuple.sortDesc b').symm (σ k)
    (vcgMechanism t).utility (σ k) (v (σ k)) b' = -vcgDeviatedSlotLoss t v b σ k j := by
  intro σ b' j
  set σ' := Tuple.sortDesc b'
  have hperm : σ' = σ * slotInsertPerm k j := sortDesc_update_eq_mul_slotInsertPerm b k x
  have hslot : σ' j = σ k := σ'.apply_symm_apply (σ k)
  have hutil : (vcgMechanism t).utility (σ k) (v (σ k)) b' = -vcgSlotLoss t v b' σ' j := by
    have h := vcgMechanism_utility_slot t v b' j
    change (vcgMechanism t).utility (σ' j) (v (σ' j)) b' = -vcgSlotLoss t v b' σ' j at h
    rwa [hslot] at h
  rw [hutil, vcgSlotLoss_def, hslot, vcgDeviatedSlotLoss_def]
  have hwait : (∑ m : Fin N with m < j, t (σ' m)) =
      if j < k then ∑ i : Fin N with i < j, t (σ i)
      else ∑ i : Fin N with i ≤ j ∧ i ≠ k, t (σ i) := by
    rw [hperm]
    simpa [Equiv.Perm.coe_mul, Function.comp_apply] using
      sum_comp_slotInsertPerm_lt (fun i ↦ t (σ i)) k j
  have hpay_update : (∑ m : Fin N with j < m, t (σ' m) * b' (σ' m)) =
      ∑ m : Fin N with j < m, t (σ' m) * b (σ' m) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hjm : j < m := (mem_filter.mp hm).2
    have hne : σ' m ≠ σ k := fun h ↦ ne_of_gt hjm (σ'.injective (h.trans hslot.symm))
    simp only [b', Function.update_of_ne hne]
  have hpay : (∑ m : Fin N with j < m, t (σ' m) * b' (σ' m)) =
      if j < k then ∑ i : Fin N with j ≤ i ∧ i ≠ k, t (σ i) * b (σ i)
      else ∑ i : Fin N with j < i, t (σ i) * b (σ i) := by
    rw [hpay_update, hperm]
    simpa [Equiv.Perm.coe_mul, Function.comp_apply] using
      sum_comp_slotInsertPerm_gt (fun i ↦ t (σ i) * b (σ i)) k j
  rw [hwait, hpay]
  split_ifs <;> rfl

/-- A bid vector $b$ sorted by $\sigma \in S_N$ forms a VCG positional queue auction Nash
equilibrium (`main.tex:112, 118-128`) if $b \circ \sigma$ is non-increasing and no participant in
any slot $k$ can strictly decrease their total slot loss by moving to another slot $j$. -/
def IsVCGNashEquilibrium (t v b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : Prop :=
  Antitone (b ∘ σ) ∧ ∀ k j : Fin N, vcgSlotLoss t v b σ k ≤ vcgDeviatedSlotLoss t v b σ k j

/-- Definitional equality for `IsVCGNashEquilibrium`. -/
theorem isVCGNashEquilibrium_def (t v b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    IsVCGNashEquilibrium t v b σ =
      (Antitone (b ∘ σ) ∧
        ∀ k j : Fin N, vcgSlotLoss t v b σ k ≤ vcgDeviatedSlotLoss t v b σ k j) := by
  rfl

/-- Logical characterization of `IsVCGNashEquilibrium`. -/
@[grind =]
theorem isVCGNashEquilibrium_iff {t v b : Fin N → ℝ} {σ : Equiv.Perm (Fin N)} :
    IsVCGNashEquilibrium t v b σ ↔
      Antitone (b ∘ σ) ∧
        ∀ k j : Fin N, vcgSlotLoss t v b σ k ≤ vcgDeviatedSlotLoss t v b σ k j := by
  rfl

/-! ### Lemma 2: VCG Nash Equilibrium Characterizations -/

/-- Loss change when participant $\sigma(k)$ moves to an earlier slot $j < k$:
$\mathrm{vcgDeviatedSlotLoss}(t, v, b, \sigma, k, j) - \mathrm{vcgSlotLoss}(t, v, b, \sigma, k) =
t_{\sigma(k)} (\sum_{j \le i < k} t_{\sigma(i)} b_{\sigma(i)} -
v_{\sigma(k)} \sum_{j \le i < k} t_{\sigma(i)})$. -/
theorem vcgDeviatedSlotLoss_sub_vcgSlotLoss_of_lt (t v b : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) {k j : Fin N} (hjk : j < k) :
    vcgDeviatedSlotLoss t v b σ k j - vcgSlotLoss t v b σ k =
      t (σ k) *
        ((∑ i : Fin N with j ≤ i ∧ i < k, t (σ i) * b (σ i)) -
          v (σ k) * ∑ i : Fin N with j ≤ i ∧ i < k, t (σ i)) := by
  simp only [vcgDeviatedSlotLoss_def, hjk, ↓reduceIte, vcgSlotLoss_def]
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
  have hpay_union : ({i : Fin N | j ≤ i ∧ i ≠ k} : Finset (Fin N)) =
      ({i : Fin N | j ≤ i ∧ i < k} : Finset (Fin N)) ∪
        ({i : Fin N | k < i} : Finset (Fin N)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union, Fin.lt_def, Fin.le_def]
    have : j.1 < k.1 := hjk
    omega
  have hpay_disj : Disjoint ({i : Fin N | j ≤ i ∧ i < k} : Finset (Fin N))
      ({i : Fin N | k < i} : Finset (Fin N)) := by
    rw [disjoint_filter]
    intro i _ hi1 hi2
    exact lt_asymm hi1.2 hi2
  rw [hwait_union, sum_union hwait_disj, hpay_union, sum_union hpay_disj]
  ring

/-- Loss change when participant $\sigma(k)$ moves to a later slot $j > k$:
$\mathrm{vcgDeviatedSlotLoss}(t, v, b, \sigma, k, j) - \mathrm{vcgSlotLoss}(t, v, b, \sigma, k) =
t_{\sigma(k)} (v_{\sigma(k)} \sum_{k < i \le j} t_{\sigma(i)} -
\sum_{k < i \le j} t_{\sigma(i)} b_{\sigma(i)})$. -/
theorem vcgDeviatedSlotLoss_sub_vcgSlotLoss_of_gt (t v b : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) {k j : Fin N} (hkj : k < j) :
    vcgDeviatedSlotLoss t v b σ k j - vcgSlotLoss t v b σ k =
      t (σ k) *
        (v (σ k) * (∑ i : Fin N with k < i ∧ i ≤ j, t (σ i)) -
          ∑ i : Fin N with k < i ∧ i ≤ j, t (σ i) * b (σ i)) := by
  simp only [vcgDeviatedSlotLoss_def, lt_asymm hkj, ↓reduceIte, vcgSlotLoss_def]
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
  have hpay_union : ({i : Fin N | k < i} : Finset (Fin N)) =
      ({i : Fin N | k < i ∧ i ≤ j} : Finset (Fin N)) ∪
        ({i : Fin N | j < i} : Finset (Fin N)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union, Fin.lt_def, Fin.le_def]
    have : k.1 < j.1 := hkj
    omega
  have hpay_disj : Disjoint ({i : Fin N | k < i ∧ i ≤ j} : Finset (Fin N))
      ({i : Fin N | j < i} : Finset (Fin N)) := by
    rw [disjoint_filter]
    intro i _ hi1 hi2
    exact not_le_of_gt hi2 hi1.2
  rw [hwait_union, sum_union hwait_disj, hpay_union, sum_union hpay_disj]
  ring

/-- **Proof step 1 of Lemma 2 (`main.tex:120-128`)**: when $t_i > 0$ for all $i$, a bid vector $b$
sorted by $\sigma$ forms a VCG Nash equilibrium if and only if $b \circ \sigma$ is non-increasing,
$v_{\sigma(k)} \sum_{j \le i < k} t_{\sigma(i)} \le \sum_{j \le i < k} t_{\sigma(i)} b_{\sigma(i)}$
for all $j < k$, and
$\sum_{k < i \le j} t_{\sigma(i)} b_{\sigma(i)} \le v_{\sigma(k)} \sum_{k < i \le j} t_{\sigma(i)}$
for all $k < j$. -/
theorem isVCGNashEquilibrium_iff_interval_sums {t v b : Fin N → ℝ} {σ : Equiv.Perm (Fin N)}
    (ht : ∀ i, 0 < t i) :
    IsVCGNashEquilibrium t v b σ ↔
      Antitone (b ∘ σ) ∧
        (∀ j k : Fin N, j < k →
          v (σ k) * (∑ i : Fin N with j ≤ i ∧ i < k, t (σ i)) ≤
            ∑ i : Fin N with j ≤ i ∧ i < k, t (σ i) * b (σ i)) ∧
        (∀ k j : Fin N, k < j →
          (∑ i : Fin N with k < i ∧ i ≤ j, t (σ i) * b (σ i)) ≤
            v (σ k) * ∑ i : Fin N with k < i ∧ i ≤ j, t (σ i)) := by
  rw [isVCGNashEquilibrium_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun j k hjk ↦ ?_, fun k j hkj ↦ ?_⟩,
    fun ⟨hleft, hright⟩ k j ↦ ?_⟩
  · have hle := sub_nonneg.mpr (h k j)
    rw [vcgDeviatedSlotLoss_sub_vcgSlotLoss_of_lt t v b σ hjk] at hle
    have hnonneg := nonneg_of_mul_nonneg_right hle (ht (σ k))
    linarith
  · have hle := sub_nonneg.mpr (h k j)
    rw [vcgDeviatedSlotLoss_sub_vcgSlotLoss_of_gt t v b σ hkj] at hle
    have hnonneg := nonneg_of_mul_nonneg_right hle (ht (σ k))
    linarith
  · rcases lt_trichotomy j k with hjk | rfl | hkj
    · have hsub := vcgDeviatedSlotLoss_sub_vcgSlotLoss_of_lt t v b σ hjk
      have h0 : 0 ≤ t (σ k) *
          ((∑ i : Fin N with j ≤ i ∧ i < k, t (σ i) * b (σ i)) -
            v (σ k) * ∑ i : Fin N with j ≤ i ∧ i < k, t (σ i)) :=
        mul_nonneg (le_of_lt (ht (σ k))) (sub_nonneg.mpr (hleft j k hjk))
      linarith
    · simp
    · have hsub := vcgDeviatedSlotLoss_sub_vcgSlotLoss_of_gt t v b σ hkj
      have h0 : 0 ≤ t (σ k) *
          (v (σ k) * (∑ i : Fin N with k < i ∧ i ≤ j, t (σ i)) -
            ∑ i : Fin N with k < i ∧ i ≤ j, t (σ i) * b (σ i)) :=
        mul_nonneg (le_of_lt (ht (σ k))) (sub_nonneg.mpr (hright k j hkj))
      linarith

/-- Positivity of $\sum_{j \le i < k} t_{\sigma(i)}$ when $j < k$ and $t_i > 0$. -/
private lemma sum_t_Ico_pos {t : Fin N → ℝ} (ht : ∀ i, 0 < t i) (σ : Equiv.Perm (Fin N))
    {j k : Fin N} (hjk : j < k) :
    0 < ∑ i : Fin N with j ≤ i ∧ i < k, t (σ i) := by
  refine sum_pos (fun i _ ↦ ht (σ i)) ⟨j, ?_⟩
  simp [hjk]

/-- Positivity of $\sum_{k < i \le j} t_{\sigma(i)}$ when $k < j$ and $t_i > 0$. -/
private lemma sum_t_Ioc_pos {t : Fin N → ℝ} (ht : ∀ i, 0 < t i) (σ : Equiv.Perm (Fin N))
    {k j : Fin N} (hkj : k < j) :
    0 < ∑ i : Fin N with k < i ∧ i ≤ j, t (σ i) := by
  refine sum_pos (fun i _ ↦ ht (σ i)) ⟨j, ?_⟩
  simp [hkj]

/-- **Proof step 2 of Lemma 2 (`main.tex:130-132, 138`, quotient form)**: when $t_i > 0$ for all
$i$, a bid vector $b$ sorted by $\sigma$ forms a VCG Nash equilibrium if and only if
$b \circ \sigma$ is non-increasing,
$v_{\sigma(k)} \le (\sum_{j \le i < k} t_{\sigma(i)} b_{\sigma(i)}) /
(\sum_{j \le i < k} t_{\sigma(i)})$ for all $j < k$, and
$(\sum_{k < i \le j} t_{\sigma(i)} b_{\sigma(i)}) /
(\sum_{k < i \le j} t_{\sigma(i)}) \le v_{\sigma(k)}$ for all $k < j$. -/
theorem isVCGNashEquilibrium_iff_quotient_bounds {t v b : Fin N → ℝ} {σ : Equiv.Perm (Fin N)}
    (ht : ∀ i, 0 < t i) :
    IsVCGNashEquilibrium t v b σ ↔
      Antitone (b ∘ σ) ∧
        (∀ j k : Fin N, j < k →
          v (σ k) ≤
            (∑ i : Fin N with j ≤ i ∧ i < k, t (σ i) * b (σ i)) /
              (∑ i : Fin N with j ≤ i ∧ i < k, t (σ i))) ∧
        (∀ k j : Fin N, k < j →
          (∑ i : Fin N with k < i ∧ i ≤ j, t (σ i) * b (σ i)) /
              (∑ i : Fin N with k < i ∧ i ≤ j, t (σ i)) ≤
            v (σ k)) := by
  rw [isVCGNashEquilibrium_iff_interval_sums ht]
  refine and_congr_right fun _ ↦ and_congr
    (forall_congr' fun j ↦ forall_congr' fun k ↦ imp_congr_right fun hjk ↦ ?_)
    (forall_congr' fun k ↦ forall_congr' fun j ↦ imp_congr_right fun hkj ↦ ?_)
  · exact (le_div_iff₀ (sum_t_Ico_pos ht σ hjk)).symm
  · exact (div_le_iff₀ (sum_t_Ioc_pos ht σ hkj)).symm

/-- For adjacent slots $k.1 + 1 = k'.1$, $\{i \mid k \le i \wedge i < k'\} = \{k\}$. -/
private lemma filter_Ico_adj {k k' : Fin N} (hadj : k.1 + 1 = k'.1) :
    ({i : Fin N | k ≤ i ∧ i < k'} : Finset (Fin N)) = {k} := by
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.le_def, Fin.lt_def, Fin.ext_iff]
  omega

/-- For adjacent slots $k.1 + 1 = k'.1$, $\{i \mid k < i \wedge i \le k'\} = \{k'\}$. -/
private lemma filter_Ioc_adj {k k' : Fin N} (hadj : k.1 + 1 = k'.1) :
    ({i : Fin N | k < i ∧ i ≤ k'} : Finset (Fin N)) = {k'} := by
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.le_def, Fin.lt_def, Fin.ext_iff]
  omega

/-- **Lemma 2 (`main.tex:112-115`, bid-centered form $v_{\sigma(k+1)} \le b_{\sigma(k)} \le
v_{\sigma(k-1)}$)**: when $t_i > 0$ for all $i$, a bid vector $b$ with queue permutation $\sigma$
forms a VCG Nash equilibrium if and only if $b \circ \sigma$ is non-increasing and for all adjacent
slots $k, k' \in \mathrm{Fin}\, N$ with $k.1 + 1 = k'.1$,
$v_{\sigma(k')} \le b_{\sigma(k)}$ and $b_{\sigma(k')} \le v_{\sigma(k)}$. -/
theorem isVCGNashEquilibrium_iff_bid_bounds {t v b : Fin N → ℝ} {σ : Equiv.Perm (Fin N)}
    (ht : ∀ i, 0 < t i) :
    IsVCGNashEquilibrium t v b σ ↔
      Antitone (b ∘ σ) ∧
        (∀ k k' : Fin N, k.1 + 1 = k'.1 → v (σ k') ≤ b (σ k)) ∧
        (∀ k' k : Fin N, k'.1 + 1 = k.1 → b (σ k) ≤ v (σ k')) := by
  rw [isVCGNashEquilibrium_iff_interval_sums ht]
  refine and_congr_right fun hanti ↦ ⟨fun ⟨hleft, hright⟩ ↦ ⟨fun k k' hadj ↦ ?_,
    fun k' k hadj ↦ ?_⟩, fun ⟨hlow, hhigh⟩ ↦ ⟨fun j k hjk ↦ ?_, fun k j hkj ↦ ?_⟩⟩
  · have hlt : k < k' := Fin.lt_def.mpr (by omega)
    have h1 := hleft k k' hlt
    rw [filter_Ico_adj hadj, sum_singleton, sum_singleton] at h1
    have htk : 0 < t (σ k) := ht (σ k)
    exact le_of_mul_le_mul_left (by linarith) htk
  · have hlt : k' < k := Fin.lt_def.mpr (by omega)
    have h1 := hright k' k hlt
    rw [filter_Ioc_adj hadj, sum_singleton, sum_singleton] at h1
    have htk : 0 < t (σ k) := ht (σ k)
    exact le_of_mul_le_mul_left (by linarith) htk
  · have hjk_val : j.1 < k.1 := hjk
    let kprev : Fin N := ⟨k.1 - 1, by omega⟩
    have hadj : kprev.1 + 1 = k.1 := by dsimp [kprev]; omega
    have hvk : v (σ k) ≤ b (σ kprev) := hlow kprev k hadj
    rw [Finset.mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    have hik : i < k := (mem_filter.mp hi).2.2
    have hikprev : i ≤ kprev := Fin.le_def.mpr (by dsimp [kprev]; exact Nat.le_sub_one_of_lt hik)
    have hvi : v (σ k) ≤ b (σ i) := hvk.trans (hanti hikprev)
    have hti : 0 ≤ t (σ i) := le_of_lt (ht (σ i))
    nlinarith
  · have hkj_val : k.1 < j.1 := hkj
    let knext : Fin N := ⟨k.1 + 1, by omega⟩
    have hbk : b (σ knext) ≤ v (σ k) := hhigh k knext rfl
    rw [Finset.mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    have hki : k < i := (mem_filter.mp hi).2.1
    have hknext_le_i : knext ≤ i := Fin.le_def.mpr (Nat.succ_le_of_lt hki)
    have hvi : b (σ i) ≤ v (σ k) := (hanti hknext_le_i).trans hbk
    have hti : 0 ≤ t (σ i) := le_of_lt (ht (σ i))
    nlinarith

/-- **Lemma 2 (`main.tex:136, 140`, value-centered form $b_{\sigma(k+1)} \le v_{\sigma(k)} \le
b_{\sigma(k-1)}$)**: equivalent re-indexed formulation of `isVCGNashEquilibrium_iff_bid_bounds`
matching lines 136 and 140 of the paper's proof. -/
theorem isVCGNashEquilibrium_iff_value_bounds {t v b : Fin N → ℝ} {σ : Equiv.Perm (Fin N)}
    (ht : ∀ i, 0 < t i) :
    IsVCGNashEquilibrium t v b σ ↔
      Antitone (b ∘ σ) ∧
        (∀ k k' : Fin N, k.1 + 1 = k'.1 → b (σ k') ≤ v (σ k)) ∧
        (∀ k' k : Fin N, k'.1 + 1 = k.1 → v (σ k) ≤ b (σ k')) := by
  rw [isVCGNashEquilibrium_iff_bid_bounds ht, and_comm (a := ∀ k k' : Fin N, _)]

/-- **Exact equivalence between `GameTheory.IsNashEquilibrium` on `vcgMechanism` and
`IsVCGNashEquilibrium`**: when $t_i > 0$ for all $i$, a bid profile $b$ is a pure Nash equilibrium
of the strategic-form game induced by `vcgMechanism t` at valuations $v$ if and only if
`IsVCGNashEquilibrium t v b (Tuple.sortDesc b)`. -/
theorem isNashEquilibrium_vcgMechanism_iff {t v b : Fin N → ℝ} (ht : ∀ i, 0 < t i) :
    GameTheory.IsNashEquilibrium ((vcgMechanism t).inducedGame v) b ↔
      IsVCGNashEquilibrium t v b (Tuple.sortDesc b) := by
  set σ := Tuple.sortDesc b
  have hanti : Antitone (b ∘ σ) := Tuple.antitone_sortDesc b
  constructor
  · intro hne
    rw [isVCGNashEquilibrium_iff_bid_bounds ht]
    refine ⟨hanti, fun k' k hadj ↦ ?_, fun k' k hadj ↦ ?_⟩
    · let s : Finset (Fin N) := univ.filter fun i ↦ b (σ i) = b (σ k')
      have hs : s.Nonempty := ⟨k', by simp [s]⟩
      let L : Fin N := s.min' hs
      have hLmem : b (σ L) = b (σ k') := (mem_filter.mp (s.min'_mem hs)).2
      have hLk' : L ≤ k' := s.min'_le k' (by simp [s])
      have hLk : L < k := lt_of_le_of_lt hLk' (Fin.lt_def.mpr (by omega))
      have hbdry : ∀ hL : 0 < L.1, b (σ L) < b (σ ⟨L.1 - 1, by omega⟩) := by
        intro hL
        let Lprev : Fin N := ⟨L.1 - 1, by omega⟩
        have hlt : Lprev < L := Fin.lt_def.mpr (by dsimp [Lprev]; omega)
        have hle : b (σ L) ≤ b (σ Lprev) := hanti (le_of_lt hlt)
        have hne_eq : b (σ Lprev) ≠ b (σ L) := by
          intro heq
          have hmem : Lprev ∈ s := by simp [s, heq, hLmem]
          exact not_le_of_gt hlt (s.min'_le Lprev hmem)
        exact lt_of_le_of_ne hle (Ne.symm hne_eq)
      obtain ⟨x, hx⟩ := exists_update_sortDesc_symm_eq_left b hLk hbdry
      have hdev := (GameTheory.isNashEquilibrium_iff.mp hne) (σ k) x
      simp only [Mechanism.inducedGame_def] at hdev
      have h1 := vcgMechanism_utility_update t v b k x
      have h2 := vcgMechanism_utility_slot t v b k
      dsimp only at h1
      rw [hx] at h1
      have hloss : vcgSlotLoss t v b σ k ≤ vcgDeviatedSlotLoss t v b σ k L := by linarith
      have hsub := vcgDeviatedSlotLoss_sub_vcgSlotLoss_of_lt t v b σ hLk
      have hnonneg : 0 ≤ (∑ i : Fin N with L ≤ i ∧ i < k, t (σ i) * b (σ i)) -
          v (σ k) * ∑ i : Fin N with L ≤ i ∧ i < k, t (σ i) :=
        nonneg_of_mul_nonneg_right (by linarith) (ht (σ k))
      have hconst : (∑ i : Fin N with L ≤ i ∧ i < k, t (σ i) * b (σ i)) =
          b (σ k') * ∑ i : Fin N with L ≤ i ∧ i < k, t (σ i) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun i hi ↦ ?_
        have hiL : L ≤ i := (mem_filter.mp hi).2.1
        have hik' : i ≤ k' := Fin.le_def.mpr (by have : i.1 < k.1 := (mem_filter.mp hi).2.2; omega)
        have hbi : b (σ i) = b (σ k') :=
          le_antisymm (hLmem ▸ hanti hiL) (hanti hik')
        rw [hbi, mul_comm]
      have hpos := sum_t_Ico_pos ht σ hLk
      nlinarith
    · let s : Finset (Fin N) := univ.filter fun i ↦ b (σ i) = b (σ k)
      have hs : s.Nonempty := ⟨k, by simp [s]⟩
      let R : Fin N := s.max' hs
      have hRmem : b (σ R) = b (σ k) := (mem_filter.mp (s.max'_mem hs)).2
      have hkR : k ≤ R := s.le_max' k (by simp [s])
      have hk'R : k' < R := lt_of_lt_of_le (Fin.lt_def.mpr (by omega)) hkR
      have hbdry : ∀ hR : R.1 + 1 < N, b (σ ⟨R.1 + 1, hR⟩) < b (σ R) := by
        intro hR
        let Rnext : Fin N := ⟨R.1 + 1, hR⟩
        have hlt : R < Rnext := Fin.lt_def.mpr (by dsimp [Rnext]; omega)
        have hle : b (σ Rnext) ≤ b (σ R) := hanti (le_of_lt hlt)
        have hne_eq : b (σ Rnext) ≠ b (σ R) := by
          intro heq
          have hmem : Rnext ∈ s := by simp [s, heq, hRmem]
          exact not_le_of_gt hlt (s.le_max' Rnext hmem)
        exact lt_of_le_of_ne hle hne_eq
      obtain ⟨x, hx⟩ := exists_update_sortDesc_symm_eq_right b hk'R hbdry
      have hdev := (GameTheory.isNashEquilibrium_iff.mp hne) (σ k') x
      simp only [Mechanism.inducedGame_def] at hdev
      have h1 := vcgMechanism_utility_update t v b k' x
      have h2 := vcgMechanism_utility_slot t v b k'
      dsimp only at h1
      rw [hx] at h1
      have hloss : vcgSlotLoss t v b σ k' ≤ vcgDeviatedSlotLoss t v b σ k' R := by linarith
      have hsub := vcgDeviatedSlotLoss_sub_vcgSlotLoss_of_gt t v b σ hk'R
      have hnonneg : 0 ≤ v (σ k') * (∑ i : Fin N with k' < i ∧ i ≤ R, t (σ i)) -
          ∑ i : Fin N with k' < i ∧ i ≤ R, t (σ i) * b (σ i) :=
        nonneg_of_mul_nonneg_right (by linarith) (ht (σ k'))
      have hconst : (∑ i : Fin N with k' < i ∧ i ≤ R, t (σ i) * b (σ i)) =
          b (σ k) * ∑ i : Fin N with k' < i ∧ i ≤ R, t (σ i) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun i hi ↦ ?_
        have hki : k ≤ i := Fin.le_def.mpr (by have : k'.1 < i.1 := (mem_filter.mp hi).2.1; omega)
        have hiR : i ≤ R := (mem_filter.mp hi).2.2
        have hbi : b (σ i) = b (σ k) :=
          le_antisymm (hanti hki) (hRmem ▸ hanti hiR)
        rw [hbi, mul_comm]
      have hpos := sum_t_Ioc_pos ht σ hk'R
      nlinarith
  · intro hne
    rw [GameTheory.isNashEquilibrium_iff]
    intro p x
    let k := σ.symm p
    have hp : σ k = p := σ.apply_symm_apply p
    rw [← hp]
    simp only [Mechanism.inducedGame_def]
    rw [vcgMechanism_utility_update t v b k x, vcgMechanism_utility_slot t v b k]
    exact neg_le_neg (hne.2 k _)

/-- **Lemma 2 stated directly on `vcgMechanism` (`main.tex:112-115`)**: when $t_i > 0$ for all $i$,
a bid profile $b$ forms a pure Nash equilibrium of `(vcgMechanism t).inducedGame v` if and only if
$v_{\sigma(k')} \le b_{\sigma(k)}$ and $b_{\sigma(k')} \le v_{\sigma(k)}$ for all adjacent slots
$k.1 + 1 = k'.1$ under $\sigma = \mathrm{Tuple.sortDesc}\, b$. -/
theorem isNashEquilibrium_vcgMechanism_iff_bid_bounds {t v b : Fin N → ℝ} (ht : ∀ i, 0 < t i) :
    GameTheory.IsNashEquilibrium ((vcgMechanism t).inducedGame v) b ↔
      (∀ k k' : Fin N, k.1 + 1 = k'.1 →
          v (Tuple.sortDesc b k') ≤ b (Tuple.sortDesc b k)) ∧
        (∀ k' k : Fin N, k'.1 + 1 = k.1 →
          b (Tuple.sortDesc b k) ≤ v (Tuple.sortDesc b k')) := by
  rw [isNashEquilibrium_vcgMechanism_iff ht, isVCGNashEquilibrium_iff_bid_bounds ht,
    and_iff_right (Tuple.antitone_sortDesc b)]

/-- When $t_i > 0$ and $\sigma$ sorts $v_i$ in non-ascending order (`Antitone (v ∘ σ)`), truthful
bidding $b = v$ forms a VCG Nash equilibrium. -/
theorem isVCGNashEquilibrium_truthful_of_antitone {t v : Fin N → ℝ} {σ : Equiv.Perm (Fin N)}
    (ht : ∀ i, 0 < t i) (hσ : Antitone (v ∘ σ)) :
    IsVCGNashEquilibrium t v v σ := by
  rw [isVCGNashEquilibrium_iff_bid_bounds ht]
  refine ⟨hσ, fun k k' hadj ↦ hσ (Fin.le_def.mpr (by omega)),
    fun k' k hadj ↦ hσ (Fin.le_def.mpr (by omega))⟩

/-- Truthful bidding $b = v$ is always a pure Nash equilibrium of the VCG mechanism
`(vcgMechanism t).inducedGame v` whenever $t_i > 0$ for all $i$. -/
theorem isNashEquilibrium_vcgMechanism_truthful {t v : Fin N → ℝ} (ht : ∀ i, 0 < t i) :
    GameTheory.IsNashEquilibrium ((vcgMechanism t).inducedGame v) v :=
  (isNashEquilibrium_vcgMechanism_iff ht).mpr
    (isVCGNashEquilibrium_truthful_of_antitone ht (Tuple.antitone_sortDesc v))

end Papers.arxiv_2512_11185
