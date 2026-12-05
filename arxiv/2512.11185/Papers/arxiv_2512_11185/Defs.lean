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

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

/-!
# General Setting of Positional Queuetions and Bid-Sorting Permutations

This module formalizes Section 2 of Vladimir Yankovskiy, *"Positional queuetions"*
(`arXiv:2512.11185v1`, `main.tex`, lines 65–85), together with the
shared slot-insertion and `Tuple.sortDesc` single-entry update lemmas linking unilateral bid
deviations in the induced strategic-form game to queue slot movements:

- **Definition 1 — Mechanisms and induced strategic-form games (`main.tex:73-85`)**:
  `Papers.«arxiv-2512.11185».Mechanism`, quasilinear utility `Mechanism.utility`, induced game
  `Mechanism.inducedGame`, and equivalences with `GameTheory.IsBestResponse` and
  `GameTheory.IsNashEquilibrium`.
- **Queue waiting model (`main.tex:67-69, 91`)**: cumulative waiting time `waitingTime`,
  participant waiting gain `waitingGain`, waiting loss `waitingLoss`, aggregate waiting loss
  `totalWaitingLoss`, and value-to-service-time ratio $v_i := w_i / t_i$ (`timeValueRatio`).
- **Canonical descending bid sorting (`Tuple.sortDesc`)**: explicit slot-insertion permutation
  `slotInsertPerm`, single-entry update identity `sortDesc_update_eq_mul_slotInsertPerm`, and
  boundary-slot reachability lemmas `exists_update_sortDesc_symm_eq_left` and
  `exists_update_sortDesc_symm_eq_right` used to equate `GameTheory.IsNashEquilibrium` on the VCG
  and GSP mechanisms with slot-deviation Nash equilibria.

## Main declarations

- `Papers.«arxiv-2512.11185».Mechanism`, `Papers.«arxiv-2512.11185».Mechanism.utility`,
  `Papers.«arxiv-2512.11185».Mechanism.inducedGame`: general $N$-player mechanism and induced
  strategic-form game (`main.tex:73-85`).
- `Papers.«arxiv-2512.11185».waitingTime`, `Papers.«arxiv-2512.11185».waitingGain`,
  `Papers.«arxiv-2512.11185».waitingLoss`, `Papers.«arxiv-2512.11185».totalWaitingLoss`,
  `Papers.«arxiv-2512.11185».timeValueRatio`: queue waiting times, individual and total waiting
  losses, and value-to-service-time ratios (`main.tex:67-69, 91`).
- `Papers.«arxiv-2512.11185».slotInsertPerm`,
  `Papers.«arxiv-2512.11185».sortDesc_update_eq_mul_slotInsertPerm`,
  `Papers.«arxiv-2512.11185».exists_update_sortDesc_symm_eq_left`,
  `Papers.«arxiv-2512.11185».exists_update_sortDesc_symm_eq_right`: exact permutation update and
  slot reachability for canonical `Tuple.sortDesc` bid sorting.

## Source correspondence

- `main.tex`, lines 67–69 and 91 (queue waiting model):
  `waitingTime`, `waitingGain`, `waitingLoss`, `totalWaitingLoss`, `timeValueRatio`.
- `main.tex`, lines 73–85 (Definition 1, mechanism and induced
  game): `Mechanism`, `Mechanism.utility`, `Mechanism.inducedGame`,
  `Mechanism.isBestResponse_inducedGame_iff`, `Mechanism.isNashEquilibrium_inducedGame_iff`.
-/

public section

namespace Papers.arxiv_2512_11185

open Finset

/-! ### Section 2: Mechanisms and Induced Strategic-Form Games -/

section Mechanism

/-- An $N$-player mechanism with player index type $\iota$, player type spaces $T_i$, player action
spaces $X_i$, alternative set $A$, player valuation functions $V_i : T_i \times A \to \mathbb{R}$,
outcome function $a : (\prod_j X_j) \to A$, and player payment functions
$p_i : (\prod_j X_j) \to \mathbb{R}$. -/
@[ext]
structure Mechanism (ι : Type*) (T X : ι → Type*) (A : Type*) where
  /-- Player valuation function $V_i(t_i, \alpha)$ assigning a real value to alternative $\alpha$
  for player $i$ of type $t_i$. -/
  valuation : ∀ i : ι, T i → A → ℝ
  /-- Outcome function $a(x_1, \dots, x_N) \in A$ selected at action profile $x$. -/
  outcome : (∀ j : ι, X j) → A
  /-- Payment function $p_i(x_1, \dots, x_N) \in \mathbb{R}$ charged to player $i$ at action
  profile $x$. -/
  payment : ι → (∀ j : ι, X j) → ℝ

variable {ι : Type*} {T X : ι → Type*} {A : Type*}

/-- Quasilinear utility $u_i(t_i, x) = V_i(t_i, a(x)) - p_i(x)$ of player $i$ with type $t_i$ at
action profile $x$ in mechanism $M$. -/
def Mechanism.utility (M : Mechanism ι T X A) (i : ι) (ti : T i) (x : ∀ j, X j) : ℝ :=
  M.valuation i ti (M.outcome x) - M.payment i x

/-- Definitional equality for `Mechanism.utility`. -/
theorem Mechanism.utility_def (M : Mechanism ι T X A) (i : ι) (ti : T i) (x : ∀ j, X j) :
    M.utility i ti x = M.valuation i ti (M.outcome x) - M.payment i x := by
  rfl

/-- Pointwise evaluation of `Mechanism.utility`. -/
@[simp, grind =]
theorem Mechanism.utility_apply (M : Mechanism ι T X A) (i : ι) (ti : T i) (x : ∀ j, X j) :
    M.utility i ti x = M.valuation i ti (M.outcome x) - M.payment i x := by
  rfl

/-- Strategic-form game utility profile $\iota \to (\prod_j X_j) \to \mathbb{R}$ induced by
mechanism $M$ at a realized type profile $\tau \in \prod_i T_i$. -/
def Mechanism.inducedGame (M : Mechanism ι T X A) (τ : ∀ i, T i) : ι → (∀ j, X j) → ℝ :=
  fun i x ↦ M.utility i (τ i) x

/-- Definitional equality for `Mechanism.inducedGame`. -/
theorem Mechanism.inducedGame_def (M : Mechanism ι T X A) (τ : ∀ i, T i) :
    M.inducedGame τ = fun i x ↦ M.utility i (τ i) x := by
  rfl

/-- Pointwise evaluation of `Mechanism.inducedGame`. -/
@[simp, grind =]
theorem Mechanism.inducedGame_apply (M : Mechanism ι T X A) (τ : ∀ i, T i) (i : ι)
    (x : ∀ j, X j) :
    M.inducedGame τ i x = M.valuation i (τ i) (M.outcome x) - M.payment i x := by
  rfl

/-- Unconstrained best-response characterization in the strategic-form game induced by mechanism $M$
at type profile $\tau$. -/
theorem Mechanism.isBestResponse_inducedGame_iff [DecidableEq ι] (M : Mechanism ι T X A)
    (τ : ∀ i, T i) (i : ι) (x : ∀ j, X j) (y : X i) :
    GameTheory.IsBestResponse (M.inducedGame τ) i x y ↔
      ∀ z : X i,
        M.valuation i (τ i) (M.outcome (Function.update x i z)) -
            M.payment i (Function.update x i z) ≤
          M.valuation i (τ i) (M.outcome (Function.update x i y)) -
            M.payment i (Function.update x i y) := by
  simp only [GameTheory.isBestResponse_iff, Mechanism.inducedGame_apply]

/-- Pure Nash equilibrium characterization in the strategic-form game induced by mechanism $M$ at
type profile $\tau$. -/
theorem Mechanism.isNashEquilibrium_inducedGame_iff [DecidableEq ι] (M : Mechanism ι T X A)
    (τ : ∀ i, T i) (x : ∀ j, X j) :
    GameTheory.IsNashEquilibrium (M.inducedGame τ) x ↔
      ∀ i (y : X i),
        M.valuation i (τ i) (M.outcome (Function.update x i y)) -
            M.payment i (Function.update x i y) ≤
          M.valuation i (τ i) (M.outcome x) - M.payment i x := by
  simp only [GameTheory.isNashEquilibrium_iff, Mechanism.inducedGame_apply]

end Mechanism

/-! ### Section 2: Queue Waiting Model -/

section QueueModel

variable {N : ℕ}

/-- Cumulative waiting time $\sum_{j < i} t_{\sigma(j)}$ of the participant placed in queue slot $i$
under slot-to-participant permutation $\sigma \in S_N$ and service-time vector $t$. -/
def waitingTime (t : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) : ℝ :=
  ∑ j : Fin N with j < i, t (σ j)

/-- Definitional equality for `waitingTime`. -/
theorem waitingTime_def (t : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    waitingTime t σ i = ∑ j : Fin N with j < i, t (σ j) := by
  rfl

/-- Pointwise evaluation of `waitingTime`. -/
@[grind =]
theorem waitingTime_apply (t : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    waitingTime t σ i = ∑ j : Fin N with j < i, t (σ j) := by
  rfl

/-- Waiting gain $-w_{\sigma(i)} \sum_{j < i} t_{\sigma(j)}$ of participant $\sigma(i)$ in queue
slot $i$. -/
def waitingGain (t w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) : ℝ :=
  -w (σ i) * waitingTime t σ i

/-- Definitional equality for `waitingGain`. -/
theorem waitingGain_def (t w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    waitingGain t w σ i = -w (σ i) * waitingTime t σ i := by
  rfl

/-- Waiting loss $w_{\sigma(i)} \sum_{j < i} t_{\sigma(j)}$ of participant $\sigma(i)$ in queue
slot $i$. -/
def waitingLoss (t w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) : ℝ :=
  w (σ i) * waitingTime t σ i

/-- Definitional equality for `waitingLoss`. -/
theorem waitingLoss_def (t w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    waitingLoss t w σ i = w (σ i) * waitingTime t σ i := by
  rfl

/-- Waiting gain is the negation of waiting loss. -/
@[simp]
theorem waitingGain_eq_neg_waitingLoss (t w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    waitingGain t w σ i = -waitingLoss t w σ i := by
  simp only [waitingGain_def, waitingLoss_def, neg_mul]

/-- Aggregate waiting loss $\sum_{i} w_{\sigma(i)} \sum_{j < i} t_{\sigma(j)}$ of all $N$
participants under queue permutation $\sigma$. -/
def totalWaitingLoss (t w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : ℝ :=
  ∑ i : Fin N, waitingLoss t w σ i

/-- Definitional equality for `totalWaitingLoss`. -/
theorem totalWaitingLoss_def (t w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    totalWaitingLoss t w σ = ∑ i : Fin N, waitingLoss t w σ i := by
  rfl

/-- Expanded double-sum representation of `totalWaitingLoss`. -/
theorem totalWaitingLoss_eq_sum_sum (t w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    totalWaitingLoss t w σ =
      ∑ i : Fin N, ∑ j : Fin N with j < i, w (σ i) * t (σ j) := by
  simp only [totalWaitingLoss_def, waitingLoss_def, waitingTime_apply, Finset.mul_sum]

/-- Value-to-service-time ratio $v_i := w_i / t_i$ of participant $i$. -/
noncomputable def timeValueRatio (t w : Fin N → ℝ) (i : Fin N) : ℝ :=
  w i / t i

/-- Definitional equality for `timeValueRatio`. -/
theorem timeValueRatio_def (t w : Fin N → ℝ) (i : Fin N) :
    timeValueRatio t w i = w i / t i := by
  rfl

/-- Pointwise evaluation of `timeValueRatio`. -/
@[simp, grind =]
theorem timeValueRatio_apply (t w : Fin N → ℝ) (i : Fin N) :
    timeValueRatio t w i = w i / t i := by
  rfl

/-- Recovery of waiting-time value $w_i = t_i v_i$ from nonzero service time $t_i \ne 0$. -/
theorem mul_timeValueRatio (t w : Fin N → ℝ) {i : Fin N} (hti : t i ≠ 0) :
    t i * timeValueRatio t w i = w i :=
  mul_div_cancel₀ (w i) hti

/-- Individual waiting loss expressed via service time and value-to-service-time ratio:
$w_{\sigma(i)} \sum_{j < i} t_{\sigma(j)} = t_{\sigma(i)} v_{\sigma(i)} \sum_{j < i} t_{\sigma(j)}$
whenever $t_{\sigma(i)} \ne 0$. -/
theorem waitingLoss_eq_service_mul_timeValueRatio (t w : Fin N → ℝ) (σ : Equiv.Perm (Fin N))
    {i : Fin N} (hti : t (σ i) ≠ 0) :
    waitingLoss t w σ i = t (σ i) * timeValueRatio t w (σ i) * waitingTime t σ i := by
  rw [waitingLoss_def, mul_timeValueRatio t w hti]

/-- Strict inequality step from the proof of Lemma 1: for positive service times $t_a, t_b > 0$,
$v_a < v_b$ is equivalent to $w_a t_b < w_b t_a$. -/
theorem cross_lt_iff_timeValueRatio_lt {t w : Fin N → ℝ} {a b : Fin N}
    (hta : 0 < t a) (htb : 0 < t b) :
    w a * t b < w b * t a ↔ timeValueRatio t w a < timeValueRatio t w b := by
  simp only [timeValueRatio_apply, div_lt_div_iff₀ hta htb]

/-- Forward implication from the proof of Lemma 1: if $v_a < v_b$ and $t_a, t_b > 0$, then
$w_a t_b < w_b t_a$. -/
theorem cross_lt_of_timeValueRatio_lt {t w : Fin N → ℝ} {a b : Fin N}
    (hta : 0 < t a) (htb : 0 < t b) (hv : timeValueRatio t w a < timeValueRatio t w b) :
    w a * t b < w b * t a :=
  (cross_lt_iff_timeValueRatio_lt hta htb).mpr hv

/-- Weak cross-multiplication equivalence: for $t_a, t_b > 0$, $w_a t_b \le w_b t_a$ if and only if
$v_a \le v_b$. -/
theorem cross_le_iff_timeValueRatio_le {t w : Fin N → ℝ} {a b : Fin N}
    (hta : 0 < t a) (htb : 0 < t b) :
    w a * t b ≤ w b * t a ↔ timeValueRatio t w a ≤ timeValueRatio t w b := by
  simp only [timeValueRatio_apply, div_le_div_iff₀ hta htb]

end QueueModel

/-! ### Canonical Descending Bid Sorting (`Tuple.sortDesc`) and Slot-Insertion Updates -/

section SortDescUpdate

variable {N : ℕ}

/-- If `b ∘ σ` is strictly decreasing, then `Tuple.sortDesc b = σ`. -/
theorem sortDesc_eq_of_strictAnti {b : Fin N → ℝ} {σ : Equiv.Perm (Fin N)}
    (hstrict : StrictAnti (b ∘ σ)) :
    Tuple.sortDesc b = σ := by
  symm
  rw [Tuple.eq_sortDesc_iff]
  refine ⟨hstrict.antitone, ?_⟩
  rw [Tuple.isStable_iff]
  intro p q hpq
  have heq : p = q := by
    have hinj : Function.Injective (b ∘ σ) := hstrict.injective
    have : σ.symm p = σ.symm q := hinj (by simpa [Function.comp_apply] using hpq)
    exact σ.symm.injective this
  subst heq
  simp

/-- Order comparison under `Tuple.sortDesc`: slot `σ⁻¹ q₁ < σ⁻¹ q₂` holds if and only if either
`b q₂ < b q₁` or `b q₁ = b q₂ ∧ q₁ < q₂`. -/
theorem sortDesc_symm_lt_iff (b : Fin N → ℝ) (q₁ q₂ : Fin N) :
    (Tuple.sortDesc b).symm q₁ < (Tuple.sortDesc b).symm q₂ ↔
      b q₂ < b q₁ ∨ (b q₁ = b q₂ ∧ q₁ < q₂) := by
  set σ := Tuple.sortDesc b
  have hanti : Antitone (b ∘ σ) := Tuple.antitone_sortDesc b
  have hstab := (Tuple.isStable_iff b σ).mp (Tuple.isStable_sortDesc b)
  constructor
  · intro hlt
    have hle : b q₂ ≤ b q₁ := by
      have := hanti (le_of_lt hlt)
      simpa [Function.comp_apply] using this
    rcases lt_or_eq_of_le hle with hgt | heq
    · exact Or.inl hgt
    · refine Or.inr ⟨heq.symm, ?_⟩
      have hqle : q₁ ≤ q₂ := (hstab heq.symm).mpr (le_of_lt hlt)
      exact lt_of_le_of_ne hqle fun h ↦ ne_of_lt hlt (congrArg σ.symm h)
  · rintro (hgt | ⟨heq, hqlt⟩)
    · by_contra hnot
      have hle : σ.symm q₂ ≤ σ.symm q₁ := not_lt.mp hnot
      have hble : b q₁ ≤ b q₂ := by
        have := hanti hle
        simpa [Function.comp_apply] using this
      exact not_lt_of_ge hble hgt
    · have hle : σ.symm q₁ ≤ σ.symm q₂ := (hstab heq).mp (le_of_lt hqlt)
      exact lt_of_le_of_ne hle fun h ↦ ne_of_lt hqlt (σ.symm.injective h)

/-- Stability of relative slot order under a single-entry bid update: changing player `p`'s bid
preserves the strict slot order between all other players `q₁, q₂ ≠ p`. -/
theorem sortDesc_update_symm_lt_iff (b : Fin N → ℝ) (p : Fin N) (x : ℝ)
    {q₁ q₂ : Fin N} (hq₁ : q₁ ≠ p) (hq₂ : q₂ ≠ p) :
    (Tuple.sortDesc (Function.update b p x)).symm q₁ <
        (Tuple.sortDesc (Function.update b p x)).symm q₂ ↔
      (Tuple.sortDesc b).symm q₁ < (Tuple.sortDesc b).symm q₂ := by
  rw [sortDesc_symm_lt_iff, sortDesc_symm_lt_iff, Function.update_of_ne hq₁,
    Function.update_of_ne hq₂]

/-- Raw slot-insertion map sending new slot `m` to the original slot whose occupant moves to `m`
when the occupant of slot `k` is removed and reinserted at slot `j`. -/
private def slotInsertFun (k j : Fin N) (m : Fin N) : Fin N :=
  if j < k then
    if m < j then m
    else if m = j then k
    else if m ≤ k then ⟨m.1 - 1, by omega⟩
    else m
  else
    if m < k then m
    else if h : m < j then ⟨m.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt h) j.2⟩
    else if m = j then k
    else m

/-- `slotInsertFun j k` is a left inverse to `slotInsertFun k j`. -/
private lemma slotInsertFun_left_inv (k j m : Fin N) :
    slotInsertFun j k (slotInsertFun k j m) = m := by
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · have hkj_not : ¬k < j := not_lt_of_gt hjk
    have h1 : slotInsertFun k j m =
        if m < j then m
        else if m = j then k
        else if m ≤ k then ⟨m.1 - 1, by omega⟩
        else m := by simp only [slotInsertFun, hjk, ↓reduceIte]
    rw [h1]
    by_cases hmj : m < j
    · simp only [hmj, ↓reduceIte, slotInsertFun, hkj_not]
    · by_cases hmeq : m = j
      · subst hmeq
        simp only [lt_irrefl, ↓reduceIte, slotInsertFun, hkj_not, ↓reduceDIte]
      · by_cases hmk : m ≤ k
        · simp only [hmj, hmeq, hmk, ↓reduceIte, slotInsertFun, hkj_not]
          have hjm : j < m := lt_of_le_of_ne (not_lt.mp hmj) (Ne.symm hmeq)
          have h1' : ¬(⟨m.1 - 1, by omega⟩ : Fin N) < j := by
            simp only [Fin.lt_def]; omega
          have h2' : (⟨m.1 - 1, by omega⟩ : Fin N) < k := by
            simp only [Fin.lt_def]; omega
          simp only [h1', h2', ↓reduceIte, ↓reduceDIte]
          ext; dsimp; omega
        · simp only [hmj, hmeq, hmk, ↓reduceIte, slotInsertFun, hkj_not]
          have hkm : k < m := not_le.mp hmk
          have h2' : ¬m < k := not_lt_of_gt hkm
          have h3' : m ≠ k := ne_of_gt hkm
          simp only [h2', h3', ↓reduceIte, ↓reduceDIte]
  · simp only [slotInsertFun, lt_irrefl, ↓reduceIte]
    by_cases hmk : m < j
    · simp [hmk]
    · by_cases hmeq : m = j
      · subst hmeq; simp
      · simp [hmk, hmeq]
  · have hjk_not : ¬j < k := not_lt_of_gt hkj
    have h1 : slotInsertFun k j m =
        if m < k then m
        else if h : m < j then ⟨m.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt h) j.2⟩
        else if m = j then k
        else m := by simp only [slotInsertFun, hjk_not, ↓reduceIte]
    rw [h1]
    by_cases hmk : m < k
    · simp only [hmk, ↓reduceIte, slotInsertFun, hkj]
    · by_cases hmj : m < j
      · simp only [hmk, hmj, ↓reduceIte, ↓reduceDIte, slotInsertFun, hkj]
        have hkm : k ≤ m := not_lt.mp hmk
        have h1' : ¬(⟨m.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hmj) j.2⟩ : Fin N) < k := by
          simp only [Fin.lt_def]; omega
        have h2' : (⟨m.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hmj) j.2⟩ : Fin N) ≠ k := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have h3' : (⟨m.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hmj) j.2⟩ : Fin N) ≤ j := by
          simp only [Fin.le_def]; omega
        simp only [h1', h2', h3', ↓reduceIte]
        ext
        simp
      · by_cases hmeq : m = j
        · subst hmeq
          simp only [hmk, lt_irrefl, ↓reduceIte, ↓reduceDIte, slotInsertFun, hkj]
        · simp only [hmk, hmj, hmeq, ↓reduceIte, ↓reduceDIte, slotInsertFun, hkj]
          have hjm : j < m := lt_of_le_of_ne (not_lt.mp hmj) (Ne.symm hmeq)
          have h2' : m ≠ k := ne_of_gt (hkj.trans hjm)
          have h3' : ¬m ≤ j := not_le_of_gt hjm
          simp only [h2', h3', ↓reduceIte]

/-- Slot-insertion permutation on `Fin N` removing the occupant of slot `k` and reinserting them at
slot `j` while preserving the relative order of all other slots. -/
def slotInsertPerm (k j : Fin N) : Equiv.Perm (Fin N) where
  toFun := slotInsertFun k j
  invFun := slotInsertFun j k
  left_inv := slotInsertFun_left_inv k j
  right_inv := slotInsertFun_left_inv j k

/-- `slotInsertPerm k j` places the occupant of original slot `k` into slot `j`. -/
@[simp]
theorem slotInsertPerm_apply_right (k j : Fin N) :
    slotInsertPerm k j j = k := by
  dsimp [slotInsertPerm, slotInsertFun]
  by_cases hjk : j < k
  · simp [hjk]
  · simp [hjk]

/-- Evaluation of `slotInsertPerm k j` when `j < k` and `m < j`. -/
theorem slotInsertPerm_apply_of_lt_of_lt {k j m : Fin N} (hjk : j < k) (hmj : m < j) :
    slotInsertPerm k j m = m := by
  simp only [slotInsertPerm, Equiv.coe_fn_mk, slotInsertFun, hjk, hmj, ↓reduceIte]

/-- Evaluation of `slotInsertPerm k j` when `j < k` and `j < m ≤ k`. -/
theorem slotInsertPerm_apply_of_lt_of_mem {k j m : Fin N} (hjk : j < k) (hjm : j < m)
    (hmk : m ≤ k) :
    slotInsertPerm k j m = ⟨m.1 - 1, by omega⟩ := by
  simp only [slotInsertPerm, Equiv.coe_fn_mk, slotInsertFun, hjk, not_lt_of_gt hjm,
    ne_of_gt hjm, hmk, ↓reduceIte]

/-- Evaluation of `slotInsertPerm k j` when `j < k` and `k < m`. -/
theorem slotInsertPerm_apply_of_lt_of_gt {k j m : Fin N} (hjk : j < k) (hkm : k < m) :
    slotInsertPerm k j m = m := by
  simp only [slotInsertPerm, Equiv.coe_fn_mk, slotInsertFun, hjk,
    not_lt_of_gt (hjk.trans hkm), ne_of_gt (hjk.trans hkm), not_le_of_gt hkm, ↓reduceIte]

/-- Evaluation of `slotInsertPerm k j` when `k ≤ j` and `m < k`. -/
theorem slotInsertPerm_apply_of_le_of_lt {k j m : Fin N} (hkj : k ≤ j) (hmk : m < k) :
    slotInsertPerm k j m = m := by
  simp only [slotInsertPerm, Equiv.coe_fn_mk, slotInsertFun, not_lt_of_ge hkj, hmk, ↓reduceIte]

/-- Evaluation of `slotInsertPerm k j` when `k ≤ j` and `k ≤ m < j`. -/
theorem slotInsertPerm_apply_of_le_of_mem {k j m : Fin N} (hkj : k ≤ j) (hkm : k ≤ m)
    (hmj : m < j) :
    slotInsertPerm k j m = ⟨m.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hmj) j.2⟩ := by
  simp only [slotInsertPerm, Equiv.coe_fn_mk, slotInsertFun, not_lt_of_ge hkj,
    not_lt_of_ge hkm, hmj, ↓reduceIte, ↓reduceDIte]

/-- Evaluation of `slotInsertPerm k j` when `k ≤ j` and `j < m`. -/
theorem slotInsertPerm_apply_of_le_of_gt {k j m : Fin N} (hkj : k ≤ j) (hjm : j < m) :
    slotInsertPerm k j m = m := by
  simp only [slotInsertPerm, Equiv.coe_fn_mk, slotInsertFun, not_lt_of_ge hkj,
    not_lt_of_ge (hkj.trans (le_of_lt hjm)), not_lt_of_gt hjm, ne_of_gt hjm, ↓reduceIte,
    ↓reduceDIte]

/-- `slotInsertPerm k j` strictly preserves order on all slots `a, b ≠ j`. -/
private lemma slotInsertPerm_lt_iff_of_ne {k j a b : Fin N} (haj : a ≠ j) (hbj : b ≠ j) :
    slotInsertPerm k j a < slotInsertPerm k j b ↔ a < b := by
  have haj_val : a.1 ≠ j.1 := fun h ↦ haj (Fin.ext h)
  have hbj_val : b.1 ≠ j.1 := fun h ↦ hbj (Fin.ext h)
  by_cases hjk : j < k
  · simp only [slotInsertPerm, Equiv.coe_fn_mk, slotInsertFun, hjk, haj, hbj, ↓reduceIte]
    split_ifs <;> simp only [Fin.lt_def, Fin.le_def] at * <;> omega
  · simp only [slotInsertPerm, Equiv.coe_fn_mk, slotInsertFun, hjk, haj, hbj, ↓reduceIte]
    split_ifs <;> simp only [Fin.lt_def] at * <;> omega

/-- Any permutation `ψ : Equiv.Perm (Fin N)` fixing `j` and preserving strict order off `j` is the
identity permutation. -/
private lemma perm_eq_one_of_fix_and_strictMono_off {ψ : Equiv.Perm (Fin N)} {j : Fin N}
    (hfix : ψ j = j) (hmono : ∀ a b : Fin N, a ≠ j → b ≠ j → a < b → ψ a < ψ b) :
    ψ = 1 := by
  have hrank : ∀ x : Fin N, x ≠ j →
      ({y : Fin N | y ≠ j ∧ y < x} : Finset (Fin N)).card =
        ({z : Fin N | z ≠ j ∧ z < ψ x} : Finset (Fin N)).card := by
    intro x hxj
    refine Finset.card_bij (fun y _ ↦ ψ y) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ ψ.injective h)
      (fun z hz ↦ ?_)
    · simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact ⟨fun h ↦ hy.1 (ψ.injective (h.trans hfix.symm)), hmono y x hy.1 hxj hy.2⟩
    · simp only [mem_filter, mem_univ, true_and] at hz
      refine ⟨ψ.symm z, ?_, ψ.apply_symm_apply z⟩
      simp only [mem_filter, mem_univ, true_and]
      have hne : ψ.symm z ≠ j := fun h ↦ hz.1 (by simpa [hfix] using congrArg ψ h)
      refine ⟨hne, ?_⟩
      by_contra hnot
      rcases lt_or_eq_of_le (not_lt.mp hnot) with hlt | heq
      · have := hmono x (ψ.symm z) hxj hne hlt
        rw [ψ.apply_symm_apply] at this
        exact lt_asymm hz.2 this
      · subst heq
        rw [ψ.apply_symm_apply] at hz
        exact lt_irrefl _ hz.2
  have hcard_eq : ∀ x : Fin N, x ≠ j →
      ({y : Fin N | y ≠ j ∧ y < x} : Finset (Fin N)).card =
        if x < j then x.1 else x.1 - 1 := by
    intro x hxj
    have hlt_card : ({y : Fin N | y < x} : Finset (Fin N)).card = x.1 := by
      have hset : ({y : Fin N | y < x} : Finset (Fin N)) = Finset.Iio x := by
        ext y; simp
      rw [hset, Fin.card_Iio]
    split_ifs with hlt
    · have heq : ({y : Fin N | y ≠ j ∧ y < x} : Finset (Fin N)) =
          ({y : Fin N | y < x} : Finset (Fin N)) := by
        ext y
        simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        intro hy h
        subst h
        exact lt_asymm hy hlt
      rw [heq, hlt_card]
    · have hjx : j < x := lt_of_le_of_ne (not_lt.mp hlt) hxj.symm
      have heq : ({y : Fin N | y < x} : Finset (Fin N)) =
          insert j ({y : Fin N | y ≠ j ∧ y < x} : Finset (Fin N)) := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        constructor
        · intro hy
          by_cases hyj : y = j
          · exact Or.inl hyj
          · exact Or.inr ⟨hyj, hy⟩
        · rintro (rfl | ⟨_, hy⟩)
          · exact hjx
          · exact hy
      have hnotmem : j ∉ ({y : Fin N | y ≠ j ∧ y < x} : Finset (Fin N)) := by simp
      rw [heq, card_insert_of_notMem hnotmem] at hlt_card
      omega
  ext x
  simp only [Equiv.Perm.coe_one, id_eq]
  by_cases hxj : x = j
  · subst hxj; exact congrArg Fin.val hfix
  · have hψxj : ψ x ≠ j := fun h ↦ hxj (ψ.injective (h.trans hfix.symm))
    have h1 := hrank x hxj
    rw [hcard_eq x hxj, hcard_eq (ψ x) hψxj] at h1
    have hxj_val : x.1 ≠ j.1 := fun h ↦ hxj (Fin.ext h)
    have hψxj_val : (ψ x).1 ≠ j.1 := fun h ↦ hψxj (Fin.ext h)
    split_ifs at h1 with hlt1 hlt2 hlt2
    · exact h1.symm
    · have : x.1 < j.1 := hlt1
      have : ¬ (ψ x).1 < j.1 := hlt2
      omega
    · have : ¬ x.1 < j.1 := hlt1
      have : (ψ x).1 < j.1 := hlt2
      omega
    · have : ¬ x.1 < j.1 := hlt1
      have : ¬ (ψ x).1 < j.1 := hlt2
      omega

/-- **Single-entry `Tuple.sortDesc` update identity**: when player $p = \sigma(k)$ changes their
bid from $b_p$ to $x \in \mathbb{R}$ (with $\sigma = \mathrm{Tuple.sortDesc}\, b$), the new
descending bid-sorting permutation is $\sigma \cdot \mathrm{slotInsertPerm}(k, j)$, where
$j = (\mathrm{Tuple.sortDesc}(\mathrm{update}\, b\, p\, x))^{-1}(p)$ is $p$'s new queue slot. -/
theorem sortDesc_update_eq_mul_slotInsertPerm (b : Fin N → ℝ) (k : Fin N) (x : ℝ) :
    let σ := Tuple.sortDesc b
    let σ' := Tuple.sortDesc (Function.update b (σ k) x)
    σ' = σ * slotInsertPerm k (σ'.symm (σ k)) := by
  intro σ σ'
  set j := σ'.symm (σ k)
  set τ : Equiv.Perm (Fin N) := σ * slotInsertPerm k j
  have hψ : σ'.symm * τ = 1 := by
    refine perm_eq_one_of_fix_and_strictMono_off (j := j) ?_ ?_
    · simp [τ, j]
    · intro a c haj hcj hac
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, τ]
      have hne_a : σ (slotInsertPerm k j a) ≠ σ k := fun h ↦
        haj ((slotInsertPerm k j).injective ((σ.injective h).trans
          (slotInsertPerm_apply_right k j).symm))
      have hne_c : σ (slotInsertPerm k j c) ≠ σ k := fun h ↦
        hcj ((slotInsertPerm k j).injective ((σ.injective h).trans
          (slotInsertPerm_apply_right k j).symm))
      have hlt := (sortDesc_update_symm_lt_iff b (σ k) x hne_a hne_c).mpr
        (by simpa [σ] using (slotInsertPerm_lt_iff_of_ne haj hcj).mpr hac)
      exact hlt
  have hmul : σ' * (σ'.symm * τ) = σ' * 1 := congrArg (σ' * ·) hψ
  rw [← mul_assoc] at hmul
  have hcancel : σ' * σ'.symm = 1 := by ext m; simp
  rw [hcancel, one_mul, mul_one] at hmul
  exact hmul.symm

/-- Cardinality of `{q | σ.symm q < m}` equals `m.1`. -/
private lemma card_filter_symm_lt (σ : Equiv.Perm (Fin N)) (m : Fin N) :
    ({q : Fin N | σ.symm q < m} : Finset (Fin N)).card = m.1 := by
  have hbij : ({q : Fin N | σ.symm q < m} : Finset (Fin N)).card =
      ({r : Fin N | r < m} : Finset (Fin N)).card :=
    Finset.card_bij (fun q _ ↦ σ.symm q) (fun _ hq ↦ by simpa using hq)
      (fun _ _ _ _ h ↦ σ.symm.injective h) (fun r hr ↦ ⟨σ r, by simpa using hr, by simp⟩)
  rw [hbij]
  have hset : ({r : Fin N | r < m} : Finset (Fin N)) = Finset.Iio m := by ext r; simp
  rw [hset, Fin.card_Iio]

/-- Sum over slots strictly before `j` after inserting original slot `k` at slot `j`. -/
theorem sum_comp_slotInsertPerm_lt {M : Type*} [AddCommMonoid M] (f : Fin N → M) (k j : Fin N) :
    (∑ m : Fin N with m < j, f (slotInsertPerm k j m)) =
      if j < k then ∑ i : Fin N with i < j, f i
      else ∑ i : Fin N with i ≤ j ∧ i ≠ k, f i := by
  split_ifs with hjk
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [slotInsertPerm_apply_of_lt_of_lt hjk (mem_filter.mp hm).2]
  · have hkj : k ≤ j := not_lt.mp hjk
    refine Finset.sum_bij (fun m _ ↦ slotInsertPerm k j m) (fun m hm ↦ ?_)
      (fun _ _ _ _ h ↦ (slotInsertPerm k j).injective h) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    · have hmj : m < j := (mem_filter.mp hm).2
      simp only [mem_filter, mem_univ, true_and]
      by_cases hmk : m < k
      · rw [slotInsertPerm_apply_of_le_of_lt hkj hmk]
        exact ⟨le_of_lt hmj, ne_of_lt hmk⟩
      · rw [slotInsertPerm_apply_of_le_of_mem hkj (not_lt.mp hmk) hmj]
        refine ⟨Fin.le_def.mpr (by dsimp; omega), ?_⟩
        intro h; have := congrArg Fin.val h; dsimp at this; have : k.1 ≤ m.1 := not_lt.mp hmk; omega
    · simp only [mem_filter, mem_univ, true_and] at hi
      by_cases hik : i < k
      · refine ⟨i, by simp [hik.trans_le hkj], slotInsertPerm_apply_of_le_of_lt hkj hik⟩
      · have hki : k < i := lt_of_le_of_ne (not_lt.mp hik) hi.2.symm
        let m : Fin N := ⟨i.1 - 1, by omega⟩
        have hkm : k ≤ m := Fin.le_def.mpr (by dsimp [m]; omega)
        have hmj : m < j := Fin.lt_def.mpr (by dsimp [m]; have : i.1 ≤ j.1 := hi.1; omega)
        refine ⟨m, by simp [hmj], ?_⟩
        rw [slotInsertPerm_apply_of_le_of_mem hkj hkm hmj]
        ext; dsimp [m]; omega

/-- Sum over slots strictly after `j` after inserting original slot `k` at slot `j`. -/
theorem sum_comp_slotInsertPerm_gt {M : Type*} [AddCommMonoid M] (f : Fin N → M) (k j : Fin N) :
    (∑ m : Fin N with j < m, f (slotInsertPerm k j m)) =
      if j < k then ∑ i : Fin N with j ≤ i ∧ i ≠ k, f i
      else ∑ i : Fin N with j < i, f i := by
  split_ifs with hjk
  · refine Finset.sum_bij (fun m _ ↦ slotInsertPerm k j m) (fun m hm ↦ ?_)
      (fun _ _ _ _ h ↦ (slotInsertPerm k j).injective h) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    · have hjm : j < m := (mem_filter.mp hm).2
      simp only [mem_filter, mem_univ, true_and]
      by_cases hmk : m ≤ k
      · rw [slotInsertPerm_apply_of_lt_of_mem hjk hjm hmk]
        refine ⟨Fin.le_def.mpr (by dsimp; omega), ?_⟩
        intro h; have := congrArg Fin.val h; dsimp at this; have : m.1 ≤ k.1 := hmk; omega
      · rw [slotInsertPerm_apply_of_lt_of_gt hjk (not_le.mp hmk)]
        exact ⟨le_of_lt hjm, ne_of_gt (not_le.mp hmk)⟩
    · simp only [mem_filter, mem_univ, true_and] at hi
      by_cases hik : i < k
      · let m : Fin N := ⟨i.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hik) k.2⟩
        have hjm : j < m := Fin.lt_def.mpr (by dsimp [m]; have : j.1 ≤ i.1 := hi.1; omega)
        have hmk : m ≤ k := Fin.le_def.mpr (by dsimp [m]; exact Nat.succ_le_of_lt hik)
        refine ⟨m, by simp [hjm], ?_⟩
        rw [slotInsertPerm_apply_of_lt_of_mem hjk hjm hmk]
        ext
        simp [m]
      · have hki : k < i := lt_of_le_of_ne (not_lt.mp hik) hi.2.symm
        refine ⟨i, by simp [hjk.trans hki], slotInsertPerm_apply_of_lt_of_gt hjk hki⟩
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [slotInsertPerm_apply_of_le_of_gt (not_lt.mp hjk) (mem_filter.mp hm).2]

/-- **Reachability of left tie-block boundary slots**: if $L < k$ and slot $L$ begins a bid block
(either $L = 0$ or $b_{\sigma(L)} < b_{\sigma(L-1)}$), then participant $\sigma(k)$ can choose a
real bid $x$ placing them at exactly slot $L$ under `Tuple.sortDesc`. -/
theorem exists_update_sortDesc_symm_eq_left (b : Fin N → ℝ) {L k : Fin N} (hLk : L < k)
    (hbdry : ∀ hL : 0 < L.1, b (Tuple.sortDesc b L) < b (Tuple.sortDesc b ⟨L.1 - 1, by omega⟩)) :
    ∃ x : ℝ, (Tuple.sortDesc (Function.update b (Tuple.sortDesc b k) x)).symm
      (Tuple.sortDesc b k) = L := by
  set σ := Tuple.sortDesc b
  have hanti : Antitone (b ∘ σ) := Tuple.antitone_sortDesc b
  obtain ⟨x, hx_gt, hx_lt⟩ : ∃ x : ℝ, b (σ L) < x ∧
      ∀ hL : 0 < L.1, x < b (σ ⟨L.1 - 1, by omega⟩) := by
    by_cases hL : 0 < L.1
    · exact ⟨(b (σ L) + b (σ ⟨L.1 - 1, by omega⟩)) / 2, by linarith [hbdry hL],
        fun _ ↦ by linarith [hbdry hL]⟩
    · exact ⟨b (σ L) + 1, by linarith, fun h ↦ (hL h).elim⟩
  refine ⟨x, ?_⟩
  set b' := Function.update b (σ k) x
  set σ' := Tuple.sortDesc b'
  have hlt_iff : ∀ i : Fin N, i ≠ k → (σ'.symm (σ i) < σ'.symm (σ k) ↔ i < L) := by
    intro i hik
    have hne : σ i ≠ σ k := fun h ↦ hik (σ.injective h)
    rw [sortDesc_symm_lt_iff]
    dsimp only [b']
    rw [Function.update_of_ne hne, Function.update_self]
    constructor
    · rintro (hgt | ⟨heq, _⟩) <;>
        · by_contra hnot
          have hbi : b (σ i) ≤ b (σ L) := hanti (not_lt.mp hnot)
          linarith
    · intro hiL
      have hLpos : 0 < L.1 := by have : i.1 < L.1 := hiL; omega
      have hbi : b (σ ⟨L.1 - 1, by omega⟩) ≤ b (σ i) :=
        hanti (Fin.le_def.mpr (Nat.le_sub_one_of_lt hiL))
      exact Or.inl (lt_of_lt_of_le (hx_lt hLpos) hbi)
  have hcard1 := card_filter_symm_lt σ' (σ'.symm (σ k))
  have hcard2 : ({q : Fin N | σ'.symm q < σ'.symm (σ k)} : Finset (Fin N)).card = L.1 := by
    have hbij : ({q : Fin N | σ'.symm q < σ'.symm (σ k)} : Finset (Fin N)).card =
        ({i : Fin N | i < L} : Finset (Fin N)).card := by
      refine Finset.card_bij (fun q _ ↦ σ.symm q) (fun q hq ↦ ?_)
        (fun _ _ _ _ h ↦ σ.symm.injective h) (fun i hi ↦ ?_)
      · simp only [mem_filter, mem_univ, true_and] at hq ⊢
        have hik : σ.symm q ≠ k := fun h ↦ by
          have : q = σ k := by simpa using congrArg σ h
          subst this; exact lt_irrefl _ hq
        exact (hlt_iff (σ.symm q) hik).mp (by simpa using hq)
      · simp only [mem_filter, mem_univ, true_and] at hi
        exact ⟨σ i, by simp [(hlt_iff i (ne_of_lt (hi.trans hLk))).mpr hi], by simp⟩
    rw [hbij]
    have hset : ({i : Fin N | i < L} : Finset (Fin N)) = Finset.Iio L := by ext i; simp
    rw [hset, Fin.card_Iio]
  exact Fin.ext (hcard1.symm.trans hcard2)

/-- **Reachability of right tie-block boundary slots**: if $k < R$ and slot $R$ ends a bid block
(either $R + 1 = N$ or $b_{\sigma(R+1)} < b_{\sigma(R)}$), then participant $\sigma(k)$ can choose
a real bid $x$ placing them at exactly slot $R$ under `Tuple.sortDesc`. -/
theorem exists_update_sortDesc_symm_eq_right (b : Fin N → ℝ) {k R : Fin N} (hkR : k < R)
    (hbdry : ∀ hR : R.1 + 1 < N, b (Tuple.sortDesc b ⟨R.1 + 1, hR⟩) < b (Tuple.sortDesc b R)) :
    ∃ x : ℝ, (Tuple.sortDesc (Function.update b (Tuple.sortDesc b k) x)).symm
      (Tuple.sortDesc b k) = R := by
  set σ := Tuple.sortDesc b
  have hanti : Antitone (b ∘ σ) := Tuple.antitone_sortDesc b
  obtain ⟨x, hx_lt, hx_gt⟩ : ∃ x : ℝ, x < b (σ R) ∧
      ∀ hR : R.1 + 1 < N, b (σ ⟨R.1 + 1, hR⟩) < x := by
    by_cases hR : R.1 + 1 < N
    · exact ⟨(b (σ R) + b (σ ⟨R.1 + 1, hR⟩)) / 2, by linarith [hbdry hR],
        fun _ ↦ by linarith [hbdry hR]⟩
    · exact ⟨b (σ R) - 1, by linarith, fun h ↦ (hR h).elim⟩
  refine ⟨x, ?_⟩
  set b' := Function.update b (σ k) x
  set σ' := Tuple.sortDesc b'
  have hlt_iff : ∀ i : Fin N, i ≠ k → (σ'.symm (σ i) < σ'.symm (σ k) ↔ i ≤ R) := by
    intro i hik
    have hne : σ i ≠ σ k := fun h ↦ hik (σ.injective h)
    rw [sortDesc_symm_lt_iff]
    dsimp only [b']
    rw [Function.update_of_ne hne, Function.update_self]
    constructor
    · rintro (hgt | ⟨heq, _⟩) <;>
        · by_contra hnot
          have hRi : R < i := not_le.mp hnot
          have hRnext : R.1 + 1 < N := by have : R.1 < i.1 := hRi; have : i.1 < N := i.2; omega
          have hbi : b (σ i) ≤ b (σ ⟨R.1 + 1, hRnext⟩) := hanti (Fin.le_def.mpr hRi)
          linarith [hx_gt hRnext]
    · intro hiR
      exact Or.inl (lt_of_lt_of_le hx_lt (hanti hiR))
  have hcard1 := card_filter_symm_lt σ' (σ'.symm (σ k))
  have hcard2 : ({q : Fin N | σ'.symm q < σ'.symm (σ k)} : Finset (Fin N)).card = R.1 := by
    have hbij : ({q : Fin N | σ'.symm q < σ'.symm (σ k)} : Finset (Fin N)).card =
        ({i : Fin N | i ≤ R ∧ i ≠ k} : Finset (Fin N)).card := by
      refine Finset.card_bij (fun q _ ↦ σ.symm q) (fun q hq ↦ ?_)
        (fun _ _ _ _ h ↦ σ.symm.injective h) (fun i hi ↦ ?_)
      · simp only [mem_filter, mem_univ, true_and] at hq ⊢
        have hik : σ.symm q ≠ k := fun h ↦ by
          have : q = σ k := by simpa using congrArg σ h
          subst this; exact lt_irrefl _ hq
        exact ⟨(hlt_iff (σ.symm q) hik).mp (by simpa using hq), hik⟩
      · simp only [mem_filter, mem_univ, true_and] at hi
        exact ⟨σ i, by simp [(hlt_iff i hi.2).mpr hi.1], by simp⟩
    rw [hbij]
    have hinsert : ({i : Fin N | i ≤ R} : Finset (Fin N)) =
        insert k ({i : Fin N | i ≤ R ∧ i ≠ k} : Finset (Fin N)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      exact ⟨fun hi ↦ if hik : i = k then Or.inl hik else Or.inr ⟨hi, hik⟩,
        fun h ↦ h.elim (fun heq ↦ heq ▸ le_of_lt hkR) And.left⟩
    have hIic : ({i : Fin N | i ≤ R} : Finset (Fin N)).card = R.1 + 1 := by
      have hset : ({i : Fin N | i ≤ R} : Finset (Fin N)) = Finset.Iic R := by ext i; simp
      rw [hset, Fin.card_Iic]
    rw [hinsert, card_insert_of_notMem (by simp)] at hIic
    omega
  exact Fin.ext (hcard1.symm.trans hcard2)

end SortDescUpdate

end Papers.arxiv_2512_11185
