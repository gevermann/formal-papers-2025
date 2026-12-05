module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Hod, "Sisyphus random walks in the
   presence of moving traps", arXiv:2503.08171 (v1), https://arxiv.org/abs/2503.08171. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2503_08171.Model
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Moving-Trap Recurrence and Static-Trap Exponential Decay

This module formalizes the exact moving-trap absorption recurrence and the static-trap exponential
decay asymptotics for the Sisyphus random walk model in `arXiv:2503.08171v1`, under standard Lean
axioms.

For an arbitrary trap trajectory `xT : ℕ → ℕ`, `absorbedAt q xT t` records the probability mass
absorbed at step `t`. Under unit-bounded upward trap steps (`xT s - xT (s - 1) ≤ 1`), we derive
all four regimes of the absorption dynamics: unit survival and zero absorption before the first
trap crossing (`t < xT t`), zero absorption on trap-advance steps (`xT (t - 1) < xT t`), boundary
hitting at `t = xT t`, and the delayed recurrence equation on stationary trap steps
(`xT t = xT (t - 1)` with `xT t < t`).

For a static trap `staticTrap L` (`L ≥ 1`) with `0 < q < 1`, we characterize the unique dominant
root `staticTrapRoot q L ∈ (0, 1)` of `staticTrapPoly q L`, construct an explicit positive right
eigenvector yielding uniform two-sided exponential bounds on `survivalProb q (staticTrap L) t`,
prove convergence of the exponential decay rate to `-Real.log (staticTrapRoot q L)`, and establish
the large-`L` asymptotic equivalence with `-Real.log (1 - q ^ L * (1 - q))`.

## Main declarations

* `absorbedAt`, `absorbedAt_nonneg`, `survivalProb_sub_absorbedAt`: one-step absorption mass and
  monotone survival difference identity.
* `totalPop_eq_one_of_lt`, `survivalProb_eq_one_of_lt`, `absorbedAt_eq_zero_of_lt`,
  `absorbedAt_eq_zero_of_jump`: unit survival and zero absorption before trap crossing and zero
  absorption on unit trap advances.
* `absorbedAt_eq_mul_popAt_top`, `absorbedAt_eq_pow_mul_popAt_zero`: exact boundary-flux and
  origin-delayed formulas for absorption on stationary trap steps.
* `absorbedAt_eq_pow_at_trap`, `survivalProb_eq_one_sub_pow_at_trap`: exact absorption and survival
  probabilities at the first stationary hitting time `t = xT t`.
* `absorbedAt_eq_recurrence`, `survivalProb_recurrence`, `absorbedAt_piecewise`: exact delayed
  recurrence for `survivalProb` on stationary post-crossing steps and unified four-case formula.
* `staticTrap`, `staticTrapPoly`, `exists_unique_staticTrapRoot`, `staticTrapRoot`,
  `staticTrapRoot_pow_mul_one_sub`: static trap, characteristic polynomial, and unique root in
  `(0, 1)`.
* `staticTrapEigenvec`, `survivalProb_staticTrap_bounds`,
  `tendsto_neg_log_survivalProb_staticTrap`, `tendsto_staticTrapRate_div_hod`: positive right
  eigenvector, uniform exponential survival bounds, exact exponential decay rate, and large-trap
  asymptotics.

## Source correspondence

* Section 1, Eq. (3) `\label{Eq3}`: `staticTrap`, `staticTrapRoot`,
  `survivalProb_staticTrap_bounds`, `tendsto_neg_log_survivalProb_staticTrap`,
  `tendsto_staticTrapRate_div_hod`.
* Section 2, Eq. (5) `\label{Eq5}` (repaired): `totalPop_eq_one_of_lt`,
  `survivalProb_eq_one_of_lt`.
* Section 3, Eq. (8) `\label{Eq8}`: `absorbedAt`, `survivalProb_sub_absorbedAt`.
* Section 3, Eqs. (9)–(10) `\label{Eq9}`–`\label{Eq10}`: `absorbedAt_eq_mul_popAt_top`,
  `absorbedAt_eq_pow_mul_popAt_zero`.
* Section 3, Eq. (12) `\label{Eq12}` (repaired): `absorbedAt_eq_recurrence`,
  `survivalProb_recurrence`, `absorbedAt_piecewise`.
* Endnote `\bibitem{Notealph}`: `absorbedAt_eq_pow_at_trap`,
  `survivalProb_eq_one_sub_pow_at_trap`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2503_08171

/-! ### Absorption count and exact moving-trap recurrence -/

/-- Probability mass of Sisyphus walkers absorbed by the moving trap `xT` at step `t`. -/
@[expose]
noncomputable def absorbedAt (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ) : ℝ :=
  survivalProb q xT (t - 1) - survivalProb q xT t

/-- Definitional expansion of `absorbedAt`. -/
theorem absorbedAt_def (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ) :
    absorbedAt q xT t = survivalProb q xT (t - 1) - survivalProb q xT t :=
  rfl

/-- Zero probability mass is absorbed at step `0`. -/
@[simp]
theorem absorbedAt_zero (q : unitInterval) (xT : ℕ → ℕ) :
    absorbedAt q xT 0 = 0 := by
  rw [absorbedAt_def, Nat.zero_sub, sub_self]

/-- The absorbed probability mass at every step `t` is non-negative. -/
theorem absorbedAt_nonneg (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ) :
    0 ≤ absorbedAt q xT t := by
  rw [absorbedAt_def, sub_nonneg]
  exact antitone_survivalProb q xT (Nat.sub_le t 1)

/-- Survival probability at step `t ≥ 1` equals `survivalProb q xT (t - 1) - absorbedAt q xT t`. -/
theorem survivalProb_sub_absorbedAt (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ) (ht : 1 ≤ t) :
    survivalProb q xT t = survivalProb q xT (t - 1) - absorbedAt q xT t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [absorbedAt_def]
  ring

private theorem trap_le_add_sub_of_step_le_one (xT : ℕ → ℕ)
    (hstep : ∀ s, 1 ≤ s → xT s - xT (s - 1) ≤ 1) {s t : ℕ} (hst : s ≤ t) :
    xT t ≤ xT s + (t - s) := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := Nat.le_zero.1 hst
    simp
  | succ t ih =>
    rcases hst.lt_or_eq with hlt | rfl
    · have hst' : s ≤ t := Nat.lt_succ_iff.1 hlt
      have iht := ih hst'
      have hs1 := hstep (t + 1) (Nat.le_add_left 1 t)
      rw [Nat.add_sub_cancel] at hs1
      omega
    · simp

private theorem forall_lt_of_step_le_one_of_lt (xT : ℕ → ℕ) (t : ℕ)
    (hstep : ∀ s, 1 ≤ s → xT s - xT (s - 1) ≤ 1) (hlt : t < xT t) :
    ∀ s ≤ t, s < xT s := by
  intro s hs
  have hbound := trap_le_add_sub_of_step_le_one xT hstep hs
  omega

/-- Total surviving population mass equals `1` whenever `t < xT t` and upward trap jumps are
bounded by `1`. -/
theorem totalPop_eq_one_of_lt (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ)
    (hstep : ∀ s, 1 ≤ s → xT s - xT (s - 1) ≤ 1) (hlt : t < xT t) :
    totalPop q xT t = 1 := by
  rw [← survivalProb_def]
  exact survivalProb_eq_one_of_forall_lt q xT t (forall_lt_of_step_le_one_of_lt xT t hstep hlt)

/-- Survival probability equals `1` whenever `t < xT t` and upward trap jumps are bounded by `1`. -/
theorem survivalProb_eq_one_of_lt (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ)
    (hstep : ∀ s, 1 ≤ s → xT s - xT (s - 1) ≤ 1) (hlt : t < xT t) :
    survivalProb q xT t = 1 :=
  totalPop_eq_one_of_lt q xT t hstep hlt

/-- No walkers are absorbed at time `t` when `t < xT t` and upward trap jumps are bounded by `1`. -/
theorem absorbedAt_eq_zero_of_lt (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ)
    (hstep : ∀ s, 1 ≤ s → xT s - xT (s - 1) ≤ 1) (hlt : t < xT t) :
    absorbedAt q xT t = 0 := by
  have hall : ∀ s ≤ t, s < xT s := forall_lt_of_step_le_one_of_lt xT t hstep hlt
  have ht1 : survivalProb q xT t = 1 := survivalProb_eq_one_of_forall_lt q xT t hall
  have ht0 : survivalProb q xT (t - 1) = 1 :=
    survivalProb_eq_one_of_forall_lt q xT (t - 1) fun s hs ↦ hall s (hs.trans (Nat.sub_le t 1))
  rw [absorbedAt_def, ht0, ht1, sub_self]

/-- No walkers are absorbed at a unit forward jump of the trap (`xT (t - 1) < xT t` with
`xT t - xT (t - 1) ≤ 1`). -/
theorem absorbedAt_eq_zero_of_jump (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ)
    (ht : 1 ≤ t) (hlt : xT (t - 1) < xT t) (hstep : xT t - xT (t - 1) ≤ 1) :
    absorbedAt q xT t = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [Nat.add_sub_cancel] at hlt hstep
  have hxT : xT (n + 1) = xT n + 1 := by omega
  have hpos : 0 < xT (n + 1) := by omega
  rw [absorbedAt_def, Nat.add_sub_cancel, survivalProb_succ_of_pos q xT n hpos,
    hxT, Nat.add_sub_cancel, ← survivalProb_eq_sum_popAt]
  ring

/-- On a stationary positive trap step (`xT t = xT (t - 1) > 0`), the absorbed mass equals `q`
times the surviving population right behind the trap at the previous step. -/
theorem absorbedAt_eq_mul_popAt_top (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ)
    (ht : 1 ≤ t) (hpos : 0 < xT t) (hstay : xT t = xT (t - 1)) :
    absorbedAt q xT t = (q : ℝ) * popAt q xT (t - 1) (xT t - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [Nat.add_sub_cancel] at hstay ⊢
  have hsum : survivalProb q xT n =
      (∑ k ∈ Finset.range (xT (n + 1) - 1), popAt q xT n k) +
        popAt q xT n (xT (n + 1) - 1) := by
    rw [survivalProb_eq_sum_popAt, ← hstay]
    have hsplit : xT (n + 1) = (xT (n + 1) - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    conv_lhs => rw [hsplit, Finset.sum_range_succ]
  rw [absorbedAt_def, Nat.add_sub_cancel, survivalProb_succ_of_pos q xT n hpos, hsum]
  ring

private theorem popAt_backtrack (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ)
    (hle : xT t ≤ t) (hstay : xT t = xT (t - 1))
    (hstep : ∀ s, 1 ≤ s → xT s - xT (s - 1) ≤ 1) :
    ∀ j ≤ xT t - 1,
      popAt q xT (t - 1) (xT t - 1) = (q : ℝ) ^ j * popAt q xT (t - 1 - j) (xT t - 1 - j) := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j ≤ xT t - 1 := Nat.le_of_succ_le hj
    rw [ih hj']
    have hsub : t - 1 - j = (t - 1 - (j + 1)) + 1 := by omega
    have hk : xT t - 1 - j = (xT t - 1 - (j + 1)) + 1 := by omega
    have hle_prev : t - 1 - j ≤ t - 1 := Nat.sub_le _ _
    have htrap := trap_le_add_sub_of_step_le_one xT hstep hle_prev
    have hlt_trap : (xT t - 1 - (j + 1)) + 1 < xT ((t - 1 - (j + 1)) + 1) := by
      rw [← hsub, ← hk]
      omega
    rw [hsub, hk, popAt_succ_succ q xT (t - 1 - (j + 1)) (xT t - 1 - (j + 1)) hlt_trap]
    rw [pow_succ]
    ring

/-- On a stationary post-crossing trap step (`xT t = xT (t - 1) ≤ t`), tracing forward steps back
to the origin expresses the absorbed mass as `q ^ (xT t)` times the origin population at time
`t - xT t`. -/
theorem absorbedAt_eq_pow_mul_popAt_zero (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ)
    (ht : 1 ≤ t) (hle : xT t ≤ t) (hstay : xT t = xT (t - 1))
    (hstep : ∀ s, 1 ≤ s → xT s - xT (s - 1) ≤ 1) :
    absorbedAt q xT t = (q : ℝ) ^ (xT t) * popAt q xT (t - xT t) 0 := by
  by_cases hpos : 0 < xT t
  · rw [absorbedAt_eq_mul_popAt_top q xT t ht hpos hstay]
    have hback := popAt_backtrack q xT t hle hstay hstep (xT t - 1) le_rfl
    have ht_eq : t - 1 - (xT t - 1) = t - xT t := by omega
    have hk_eq : xT t - 1 - (xT t - 1) = 0 := Nat.sub_self _
    rw [ht_eq, hk_eq] at hback
    rw [hback, ← mul_assoc, ← pow_succ']
    congr 2
    exact Nat.sub_add_cancel hpos
  · have hz : xT t = 0 := Nat.eq_zero_of_not_pos hpos
    have hz_prev : xT (t - 1) = 0 := by omega
    have hs1 : survivalProb q xT t = 0 := by
      rw [survivalProb_eq_sum_popAt, hz, Finset.range_zero, Finset.sum_empty]
    have hs0 : survivalProb q xT (t - 1) = 0 := by
      rw [survivalProb_eq_sum_popAt, hz_prev, Finset.range_zero, Finset.sum_empty]
    have hpop : popAt q xT (t - xT t) 0 = 0 :=
      popAt_eq_zero_of_le q xT (t - xT t) 0 (by simp [hz])
    rw [absorbedAt_def, hs0, hs1, sub_zero, hpop, mul_zero]

/-- At the first stationary hitting time `t = xT t`, the absorbed mass equals `q ^ (xT t)`. -/
theorem absorbedAt_eq_pow_at_trap (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ)
    (hx0 : 0 < xT 0) (hstep : ∀ s, 1 ≤ s → xT s - xT (s - 1) ≤ 1)
    (ht : 1 ≤ t) (hstay : xT t = xT (t - 1)) (heq : t = xT t) :
    absorbedAt q xT t = (q : ℝ) ^ (xT t) := by
  rw [absorbedAt_eq_pow_mul_popAt_zero q xT t ht heq.symm.le hstay hstep,
    ← heq, Nat.sub_self, popAt_zero, ite_eq_left ⟨hx0, rfl⟩, mul_one]

/-- At the first stationary hitting time `t = xT t`, the survival probability equals
`1 - q ^ (xT t)`. -/
theorem survivalProb_eq_one_sub_pow_at_trap (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ)
    (hx0 : 0 < xT 0) (hstep : ∀ s, 1 ≤ s → xT s - xT (s - 1) ≤ 1)
    (ht : 1 ≤ t) (hstay : xT t = xT (t - 1)) (heq : t = xT t) :
    survivalProb q xT t = 1 - (q : ℝ) ^ (xT t) := by
  have hlt_prev : t - 1 < xT (t - 1) := by omega
  have hall : ∀ s ≤ t - 1, s < xT s := forall_lt_of_step_le_one_of_lt xT (t - 1) hstep hlt_prev
  have hs_prev : survivalProb q xT (t - 1) = 1 := survivalProb_eq_one_of_forall_lt q xT (t - 1) hall
  rw [survivalProb_sub_absorbedAt q xT t ht, hs_prev,
    absorbedAt_eq_pow_at_trap q xT t hx0 hstep ht hstay heq]

/-- On a stationary post-crossing step (`xT t = xT (t - 1)` with `xT t < t`), the absorbed mass
satisfies the delayed recurrence `q ^ (xT t) * (1 - q) * survivalProb q xT (t - xT t - 1)`. -/
theorem absorbedAt_eq_recurrence (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ)
    (hx0 : 0 < xT 0) (hm : Monotone xT) (hstep : ∀ s, 1 ≤ s → xT s - xT (s - 1) ≤ 1)
    (ht : 1 ≤ t) (hstay : xT t = xT (t - 1)) (hlt : xT t < t) :
    absorbedAt q xT t =
      (q : ℝ) ^ (xT t) * (1 - (q : ℝ)) * survivalProb q xT (t - xT t - 1) := by
  rw [absorbedAt_eq_pow_mul_popAt_zero q xT t ht hlt.le hstay hstep]
  have hm_eq : t - xT t = (t - xT t - 1) + 1 := by omega
  have hpos : 0 < xT ((t - xT t - 1) + 1) := hx0.trans_le (hm (Nat.zero_le _))
  conv_lhs => rw [hm_eq, popAt_succ_zero q xT (t - xT t - 1) hpos, ← survivalProb_def]
  ring

/-- Delayed recurrence for the survival probability on stationary post-crossing steps
(`xT t = xT (t - 1)` with `xT t < t`). -/
theorem survivalProb_recurrence (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ)
    (hx0 : 0 < xT 0) (hm : Monotone xT) (hstep : ∀ s, 1 ≤ s → xT s - xT (s - 1) ≤ 1)
    (ht : 1 ≤ t) (hstay : xT t = xT (t - 1)) (hlt : xT t < t) :
    survivalProb q xT t =
      survivalProb q xT (t - 1) -
        (q : ℝ) ^ (xT t) * (1 - (q : ℝ)) * survivalProb q xT (t - xT t - 1) := by
  rw [survivalProb_sub_absorbedAt q xT t ht,
    absorbedAt_eq_recurrence q xT t hx0 hm hstep ht hstay hlt]

/-- Unified four-case formula for `absorbedAt` for any non-decreasing trap trajectory with
unit-bounded upward steps. -/
theorem absorbedAt_piecewise (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ)
    (hx0 : 0 < xT 0) (hm : Monotone xT) (hstep : ∀ s, 1 ≤ s → xT s - xT (s - 1) ≤ 1)
    (ht : 1 ≤ t) :
    absorbedAt q xT t =
      if t < xT t then 0
      else if xT (t - 1) < xT t then 0
      else if t = xT t then (q : ℝ) ^ (xT t)
      else (q : ℝ) ^ (xT t) * (1 - (q : ℝ)) * survivalProb q xT (t - xT t - 1) := by
  by_cases hlt : t < xT t
  · rw [ite_eq_left hlt]
    exact absorbedAt_eq_zero_of_lt q xT t hstep hlt
  · rw [ite_eq_right hlt]
    by_cases hjump : xT (t - 1) < xT t
    · rw [ite_eq_left hjump]
      exact absorbedAt_eq_zero_of_jump q xT t ht hjump (hstep t ht)
    · rw [ite_eq_right hjump]
      have hle_prev : xT (t - 1) ≤ xT t := hm (Nat.sub_le t 1)
      have hstay : xT t = xT (t - 1) := le_antisymm (Nat.not_lt.1 hjump) hle_prev
      by_cases heq : t = xT t
      · rw [ite_eq_left heq]
        exact absorbedAt_eq_pow_at_trap q xT t hx0 hstep ht hstay heq
      · rw [ite_eq_right heq]
        have hgt : xT t < t := lt_of_le_of_ne (Nat.not_lt.1 hlt) (Ne.symm heq)
        exact absorbedAt_eq_recurrence q xT t hx0 hm hstep ht hstay hgt

/-! ### Static trap and exact exponential decay -/

/-- Constant trap trajectory located at position `L` for all times. -/
@[expose]
def staticTrap (L : ℕ) : ℕ → ℕ := fun _ ↦ L

/-- Definitional expansion of `staticTrap`. -/
theorem staticTrap_def (L : ℕ) : staticTrap L = fun _ ↦ L := rfl

/-- Evaluating the static trap `staticTrap L` at any step `t` returns `L`. -/
@[simp]
theorem staticTrap_apply (L t : ℕ) : staticTrap L t = L := rfl

/-- Characteristic polynomial whose unique root in `(0, 1)` governs the exponential decay rate of
the Sisyphus random walk with a static trap at `L`. -/
@[expose]
noncomputable def staticTrapPoly (q : ℝ) (L : ℕ) (r : ℝ) : ℝ :=
  r ^ L - (1 - q) * ∑ k ∈ Finset.range L, r ^ k * q ^ (L - 1 - k)

/-- Definitional expansion of `staticTrapPoly`. -/
theorem staticTrapPoly_def (q : ℝ) (L : ℕ) (r : ℝ) :
    staticTrapPoly q L r = r ^ L - (1 - q) * ∑ k ∈ Finset.range L, r ^ k * q ^ (L - 1 - k) :=
  rfl

private theorem sub_mul_geom_sum_two (r q : ℝ) (L : ℕ) :
    (r - q) * ∑ k ∈ Finset.range L, r ^ k * q ^ (L - 1 - k) = r ^ L - q ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hcongr : ∑ k ∈ Finset.range L, r ^ k * q ^ (L - k) =
        q * ∑ k ∈ Finset.range L, r ^ k * q ^ (L - 1 - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hpow : L - k = (L - 1 - k) + 1 := by omega
      rw [hpow, pow_succ]
      ring
    rw [hcongr, mul_add, ← mul_assoc, mul_comm (r - q) q, mul_assoc, ih]
    ring

private theorem sub_mul_staticTrapPoly (q r : ℝ) (L : ℕ) :
    (r - q) * staticTrapPoly q L r = (1 - q) * q ^ L - r ^ L * (1 - r) := by
  rw [staticTrapPoly_def, mul_sub, ← mul_assoc, mul_comm (r - q) (1 - q), mul_assoc,
    sub_mul_geom_sum_two]
  ring

/-- `staticTrapPoly q L 0` is strictly negative for `0 < q < 1` and `1 ≤ L`. -/
theorem staticTrapPoly_zero (q : ℝ) (L : ℕ) (hq0 : 0 < q) (hq1 : q < 1) (hL : 1 ≤ L) :
    staticTrapPoly q L 0 < 0 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hL
  rw [staticTrapPoly_def, zero_pow (Nat.succ_ne_zero M), Nat.add_sub_cancel,
    Finset.sum_range_succ', pow_zero, Nat.sub_zero, one_mul]
  have hzero : ∑ k ∈ Finset.range M, (0 : ℝ) ^ (k + 1) * q ^ (M - (k + 1)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [zero_pow (Nat.succ_ne_zero k), zero_mul]
  rw [hzero, zero_add, zero_sub]
  have hpos : 0 < (1 - q) * q ^ M := mul_pos (sub_pos.2 hq1) (pow_pos hq0 M)
  linarith

/-- `staticTrapPoly q L 1` equals `q ^ L`. -/
theorem staticTrapPoly_one (q : ℝ) (L : ℕ) :
    staticTrapPoly q L 1 = q ^ L := by
  rw [staticTrapPoly_def, one_pow]
  have hsum : (1 - q) * ∑ k ∈ Finset.range L, (1 : ℝ) ^ k * q ^ (L - 1 - k) = 1 - q ^ L := by
    have h1 : ∑ k ∈ Finset.range L, (1 : ℝ) ^ k * q ^ (L - 1 - k) =
        ∑ k ∈ Finset.range L, q ^ (L - 1 - k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, one_mul]
    rw [h1, Finset.sum_range_reflect (fun j ↦ q ^ j) L, mul_comm, geom_sum_mul_neg]
  linarith

private theorem staticTrapPoly_div_pow_eq (q r : ℝ) (L : ℕ) (hr : 0 < r) :
    staticTrapPoly q L r / r ^ L =
      1 - (1 - q) * ∑ j ∈ Finset.range L, q ^ j * (r⁻¹) ^ (j + 1) := by
  have hrL : r ^ L ≠ 0 := (pow_pos hr L).ne'
  rw [staticTrapPoly_def, sub_div, div_self hrL, mul_div_assoc, Finset.sum_div]
  congr 2
  rw [← Finset.sum_range_reflect (fun j ↦ q ^ j * (r⁻¹) ^ (j + 1)) L]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hkL : k + (L - 1 - k + 1) = L := by omega
  have hpow : r ^ L = r ^ k * r ^ (L - 1 - k + 1) := by rw [← pow_add, hkL]
  rw [hpow, inv_pow]
  field_simp [hr.ne']

private theorem strictMonoOn_staticTrapPoly_div_pow (q : ℝ) (L : ℕ)
    (hq0 : 0 < q) (hq1 : q < 1) (hL : 1 ≤ L) :
    StrictMonoOn (fun r ↦ staticTrapPoly q L r / r ^ L) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  dsimp only
  rw [staticTrapPoly_div_pow_eq q r₁ L hr₁, staticTrapPoly_div_pow_eq q r₂ L hr₂]
  have hinv : r₂⁻¹ < r₁⁻¹ := inv_strictAnti₀ hr₁ hlt
  have hsum : ∑ j ∈ Finset.range L, q ^ j * (r₂⁻¹) ^ (j + 1) <
      ∑ j ∈ Finset.range L, q ^ j * (r₁⁻¹) ^ (j + 1) := by
    refine Finset.sum_lt_sum ?_ ?_
    · intro j _
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (inv_pos.2 hr₂).le hinv.le (j + 1)) (pow_nonneg hq0.le j)
    · refine ⟨0, Finset.mem_range.2 hL, ?_⟩
      simpa using hinv
  have hmul : (1 - q) * ∑ j ∈ Finset.range L, q ^ j * (r₂⁻¹) ^ (j + 1) <
      (1 - q) * ∑ j ∈ Finset.range L, q ^ j * (r₁⁻¹) ^ (j + 1) :=
    mul_lt_mul_of_pos_left hsum (sub_pos.2 hq1)
  linarith

/-- Existence and uniqueness of the root of `staticTrapPoly q L` in `(0, 1)` for `0 < q < 1` and
`1 ≤ L`. -/
theorem exists_unique_staticTrapRoot (q : ℝ) (L : ℕ)
    (hq0 : 0 < q) (hq1 : q < 1) (hL : 1 ≤ L) :
    ∃! r : ℝ, r ∈ Set.Ioo 0 1 ∧ staticTrapPoly q L r = 0 := by
  have hcont : Continuous (staticTrapPoly q L) := by
    unfold staticTrapPoly
    fun_prop
  have h0 : staticTrapPoly q L 0 < 0 := staticTrapPoly_zero q L hq0 hq1 hL
  have h1 : 0 < staticTrapPoly q L 1 := by
    rw [staticTrapPoly_one]
    exact pow_pos hq0 L
  have hivt : (0 : ℝ) ∈ Set.Icc (staticTrapPoly q L 0) (staticTrapPoly q L 1) := ⟨h0.le, h1.le⟩
  obtain ⟨r, hrIcc, hroot⟩ :=
    intermediate_value_Icc zero_le_one hcont.continuousOn hivt
  have hr0 : 0 < r := by
    rcases hrIcc.1.lt_or_eq with hpos | heq
    · exact hpos
    · rw [← heq] at hroot
      linarith
  have hr1 : r < 1 := by
    rcases hrIcc.2.lt_or_eq with hlt | heq
    · exact hlt
    · rw [heq] at hroot
      linarith
  refine ⟨r, ⟨⟨hr0, hr1⟩, hroot⟩, ?_⟩
  rintro r' ⟨⟨hr'0, _⟩, hroot'⟩
  have hmono := strictMonoOn_staticTrapPoly_div_pow q L hq0 hq1 hL
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt_val := hmono hr'0 hr0 hlt
    dsimp only at hlt_val
    rw [hroot, hroot', zero_div, zero_div] at hlt_val
    exact lt_irrefl 0 hlt_val
  · have hlt_val := hmono hr0 hr'0 hgt
    dsimp only at hlt_val
    rw [hroot, hroot', zero_div, zero_div] at hlt_val
    exact lt_irrefl 0 hlt_val

/-- Unique root of `staticTrapPoly q L` in `(0, 1)` when `0 < q < 1` and `1 ≤ L`, and `0`
otherwise. -/
@[expose]
noncomputable def staticTrapRoot (q : unitInterval) (L : ℕ) : ℝ :=
  if h : 0 < (q : ℝ) ∧ (q : ℝ) < 1 ∧ 1 ≤ L then
    Classical.choose (exists_unique_staticTrapRoot (q : ℝ) L h.1 h.2.1 h.2.2).exists
  else 0

/-- `staticTrapRoot q L` lies strictly inside `(0, 1)` for `0 < q < 1` and `1 ≤ L`. -/
theorem staticTrapRoot_mem_Ioo (q : unitInterval) (L : ℕ)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hL : 1 ≤ L) :
    staticTrapRoot q L ∈ Set.Ioo 0 1 := by
  rw [staticTrapRoot, dite_eq_left ⟨hq0, hq1, hL⟩]
  exact (Classical.choose_spec
    (exists_unique_staticTrapRoot (q : ℝ) L hq0 hq1 hL).exists).1

/-- `staticTrapRoot q L` is a zero of `staticTrapPoly (q : ℝ) L`. -/
theorem staticTrapPoly_staticTrapRoot_eq_zero (q : unitInterval) (L : ℕ)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hL : 1 ≤ L) :
    staticTrapPoly (q : ℝ) L (staticTrapRoot q L) = 0 := by
  rw [staticTrapRoot, dite_eq_left ⟨hq0, hq1, hL⟩]
  exact (Classical.choose_spec
    (exists_unique_staticTrapRoot (q : ℝ) L hq0 hq1 hL).exists).2

/-- Uniqueness characterization of `staticTrapRoot q L` among roots in `(0, 1)`. -/
theorem staticTrapRoot_eq (q : unitInterval) (L : ℕ)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hL : 1 ≤ L) {r : ℝ}
    (hr : r ∈ Set.Ioo 0 1) (hroot : staticTrapPoly (q : ℝ) L r = 0) :
    staticTrapRoot q L = r :=
  (exists_unique_staticTrapRoot (q : ℝ) L hq0 hq1 hL).unique
    ⟨staticTrapRoot_mem_Ioo q L hq0 hq1 hL,
      staticTrapPoly_staticTrapRoot_eq_zero q L hq0 hq1 hL⟩
    ⟨hr, hroot⟩

/-- Polynomial relation `r_L ^ L * (1 - r_L) = (1 - q) * q ^ L` satisfied by `staticTrapRoot`. -/
theorem staticTrapRoot_pow_mul_one_sub (q : unitInterval) (L : ℕ)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hL : 1 ≤ L) :
    (staticTrapRoot q L) ^ L * (1 - staticTrapRoot q L) = (1 - (q : ℝ)) * (q : ℝ) ^ L := by
  have hid := sub_mul_staticTrapPoly (q : ℝ) (staticTrapRoot q L) L
  rw [staticTrapPoly_staticTrapRoot_eq_zero q L hq0 hq1 hL, mul_zero] at hid
  linarith

/-- Positive right eigenvector of the static-trap transition operator at eigenvalue
`staticTrapRoot q L`. -/
@[expose]
noncomputable def staticTrapEigenvec (q : unitInterval) (L k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (L - k),
    ((1 - (q : ℝ)) / staticTrapRoot q L) * ((q : ℝ) / staticTrapRoot q L) ^ j

/-- Definitional expansion of `staticTrapEigenvec`. -/
theorem staticTrapEigenvec_def (q : unitInterval) (L k : ℕ) :
    staticTrapEigenvec q L k =
      ∑ j ∈ Finset.range (L - k),
        ((1 - (q : ℝ)) / staticTrapRoot q L) * ((q : ℝ) / staticTrapRoot q L) ^ j :=
  rfl

/-- `staticTrapEigenvec q L k` vanishes for all `k ≥ L`. -/
@[simp]
theorem staticTrapEigenvec_of_le (q : unitInterval) {L k : ℕ} (hk : L ≤ k) :
    staticTrapEigenvec q L k = 0 := by
  rw [staticTrapEigenvec_def, Nat.sub_eq_zero_of_le hk, Finset.range_zero, Finset.sum_empty]

/-- Normalization `staticTrapEigenvec q L 0 = 1` at the origin for `0 < q < 1` and `1 ≤ L`. -/
theorem staticTrapEigenvec_zero (q : unitInterval) (L : ℕ)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hL : 1 ≤ L) :
    staticTrapEigenvec q L 0 = 1 := by
  have hr_pos : 0 < staticTrapRoot q L := (staticTrapRoot_mem_Ioo q L hq0 hq1 hL).1
  have hr_poly := staticTrapPoly_staticTrapRoot_eq_zero q L hq0 hq1 hL
  rw [staticTrapPoly_def] at hr_poly
  have hrL_eq : (staticTrapRoot q L) ^ L =
      (1 - (q : ℝ)) * ∑ k ∈ Finset.range L, (staticTrapRoot q L) ^ k * (q : ℝ) ^ (L - 1 - k) :=
    sub_eq_zero.1 hr_poly
  have hsum_eq : staticTrapEigenvec q L 0 =
      ((1 - (q : ℝ)) * ∑ k ∈ Finset.range L,
        (staticTrapRoot q L) ^ k * (q : ℝ) ^ (L - 1 - k)) / (staticTrapRoot q L) ^ L := by
    rw [staticTrapEigenvec_def, Nat.sub_zero, mul_div_assoc, Finset.sum_div,
      ← Finset.sum_range_reflect (fun k ↦
        (staticTrapRoot q L) ^ k * (q : ℝ) ^ (L - 1 - k) / (staticTrapRoot q L) ^ L) L,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hjL : L - 1 - j + (j + 1) = L := by omega
    have hpow : (staticTrapRoot q L) ^ L =
        (staticTrapRoot q L) ^ (L - 1 - j) * ((staticTrapRoot q L) ^ j * staticTrapRoot q L) := by
      rw [← pow_succ, ← pow_add, hjL]
    have hsub : L - 1 - (L - 1 - j) = j := by omega
    rw [hsub, hpow, div_pow]
    field_simp [hr_pos.ne']
  rw [hsum_eq, ← hrL_eq, div_self (pow_pos hr_pos L).ne']

/-- Two-sided uniform bounds `(1 - q) / r_L ≤ staticTrapEigenvec q L k ≤ 1` for `k < L`. -/
theorem staticTrapEigenvec_bounds (q : unitInterval) (L k : ℕ)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hL : 1 ≤ L) (hk : k < L) :
    (1 - (q : ℝ)) / staticTrapRoot q L ≤ staticTrapEigenvec q L k ∧
      staticTrapEigenvec q L k ≤ 1 := by
  have hr_pos : 0 < staticTrapRoot q L := (staticTrapRoot_mem_Ioo q L hq0 hq1 hL).1
  have hterm_nonneg : ∀ j : ℕ, 0 ≤
      ((1 - (q : ℝ)) / staticTrapRoot q L) * ((q : ℝ) / staticTrapRoot q L) ^ j := by
    intro j
    positivity [sub_nonneg.2 hq1.le, hr_pos.le, hq0.le]
  constructor
  · have hmem : 0 ∈ Finset.range (L - k) := Finset.mem_range.2 (Nat.sub_pos_of_lt hk)
    have hle := Finset.single_le_sum (fun j _ ↦ hterm_nonneg j) hmem
    simpa [staticTrapEigenvec_def] using hle
  · rw [← staticTrapEigenvec_zero q L hq0 hq1 hL, staticTrapEigenvec_def, staticTrapEigenvec_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le L k)) ?_
    intro j _ _
    exact hterm_nonneg j

private theorem staticTrapEigenvec_recurrence (q : unitInterval) (L k : ℕ)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hL : 1 ≤ L) (hk : k < L) :
    staticTrapRoot q L * staticTrapEigenvec q L k =
      (1 - (q : ℝ)) + (q : ℝ) * staticTrapEigenvec q L (k + 1) := by
  have hr_pos : 0 < staticTrapRoot q L := (staticTrapRoot_mem_Ioo q L hq0 hq1 hL).1
  have hstep_len : L - k = (L - (k + 1)) + 1 := by omega
  rw [staticTrapEigenvec_def, hstep_len, Finset.sum_range_succ', pow_zero, mul_one,
    staticTrapEigenvec_def]
  have hshift : ∑ j ∈ Finset.range (L - (k + 1)),
      ((1 - (q : ℝ)) / staticTrapRoot q L) * ((q : ℝ) / staticTrapRoot q L) ^ (j + 1) =
      ((q : ℝ) / staticTrapRoot q L) *
        ∑ j ∈ Finset.range (L - (k + 1)),
          ((1 - (q : ℝ)) / staticTrapRoot q L) * ((q : ℝ) / staticTrapRoot q L) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ']
    ring
  rw [hshift]
  field_simp [hr_pos.ne']
  ring

/-- Exact geometric evolution of the eigenvector-weighted surviving population for a static trap:
`∑_{k < L} popAt q (staticTrap L) t k * staticTrapEigenvec q L k = (staticTrapRoot q L) ^ t`. -/
theorem sum_popAt_staticTrap_mul_eigenvec (q : unitInterval) (L t : ℕ)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hL : 1 ≤ L) :
    ∑ k ∈ Finset.range L, popAt q (staticTrap L) t k * staticTrapEigenvec q L k =
      (staticTrapRoot q L) ^ t := by
  have hrange : Finset.range L = Finset.range ((L - 1) + 1) := by rw [Nat.sub_add_cancel hL]
  induction t with
  | zero =>
    rw [pow_zero]
    conv_lhs => rw [hrange, Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range (L - 1),
        popAt q (staticTrap L) 0 (k + 1) * staticTrapEigenvec q L (k + 1) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [popAt_zero]
    rw [hrest, zero_add, popAt_zero, ite_eq_left ⟨hL, rfl⟩, one_mul,
      staticTrapEigenvec_zero q L hq0 hq1 hL]
  | succ t ih =>
    have hv0 : staticTrapEigenvec q L 0 = 1 := staticTrapEigenvec_zero q L hq0 hq1 hL
    have h0 : popAt q (staticTrap L) (t + 1) 0 * staticTrapEigenvec q L 0 =
        (1 - (q : ℝ)) * ∑ k ∈ Finset.range L, popAt q (staticTrap L) t k := by
      rw [hv0, mul_one, popAt_succ_zero q (staticTrap L) t hL,
        totalPop_eq_sum_popAt, staticTrap_apply]
    have hsucc : ∑ k ∈ Finset.range (L - 1),
        popAt q (staticTrap L) (t + 1) (k + 1) * staticTrapEigenvec q L (k + 1) =
        ∑ k ∈ Finset.range L, (q : ℝ) * popAt q (staticTrap L) t k *
          staticTrapEigenvec q L (k + 1) := by
      have hcongr : ∑ k ∈ Finset.range (L - 1),
          popAt q (staticTrap L) (t + 1) (k + 1) * staticTrapEigenvec q L (k + 1) =
          ∑ k ∈ Finset.range (L - 1),
            (q : ℝ) * popAt q (staticTrap L) t k * staticTrapEigenvec q L (k + 1) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hkL : k + 1 < staticTrap L (t + 1) := by simp; omega
        rw [popAt_succ_succ q (staticTrap L) t k hkL]
      rw [hcongr]
      conv_rhs => rw [hrange, Finset.sum_range_succ]
      have htop : (L - 1) + 1 = L := Nat.sub_add_cancel hL
      rw [htop, staticTrapEigenvec_of_le q le_rfl, mul_zero, add_zero]
    have hstep_sum : ∑ k ∈ Finset.range L, popAt q (staticTrap L) (t + 1) k *
        staticTrapEigenvec q L k =
        ∑ k ∈ Finset.range L, popAt q (staticTrap L) t k *
          (staticTrapRoot q L * staticTrapEigenvec q L k) := by
      conv_lhs => rw [hrange, Finset.sum_range_succ']
      rw [add_comm, h0, hsucc, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [staticTrapEigenvec_recurrence q L k hq0 hq1 hL hk]
      ring
    rw [hstep_sum]
    have hpull : ∑ k ∈ Finset.range L, popAt q (staticTrap L) t k *
        (staticTrapRoot q L * staticTrapEigenvec q L k) =
        staticTrapRoot q L * ∑ k ∈ Finset.range L,
          popAt q (staticTrap L) t k * staticTrapEigenvec q L k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hpull, ih, pow_succ']

/-- Uniform two-sided exponential bounds on the survival probability in the presence of a static
trap at `L ≥ 1`. -/
theorem survivalProb_staticTrap_bounds (q : unitInterval) (L t : ℕ)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hL : 1 ≤ L) :
    (staticTrapRoot q L) ^ t ≤ survivalProb q (staticTrap L) t ∧
      survivalProb q (staticTrap L) t ≤
        (staticTrapRoot q L / (1 - (q : ℝ))) * (staticTrapRoot q L) ^ t := by
  set r := staticTrapRoot q L
  have hr_pos : 0 < r := (staticTrapRoot_mem_Ioo q L hq0 hq1 hL).1
  have hsum_surv : survivalProb q (staticTrap L) t =
      ∑ k ∈ Finset.range L, popAt q (staticTrap L) t k := by
    rw [survivalProb_eq_sum_popAt, staticTrap_apply]
  have heig := sum_popAt_staticTrap_mul_eigenvec q L t hq0 hq1 hL
  have hlo : r ^ t ≤ survivalProb q (staticTrap L) t := by
    rw [← heig, hsum_surv]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hv_le : staticTrapEigenvec q L k ≤ 1 :=
      (staticTrapEigenvec_bounds q L k hq0 hq1 hL (Finset.mem_range.1 hk)).2
    exact mul_le_of_le_one_right (popAt_nonneg q (staticTrap L) t k) hv_le
  have hhi_scaled : ((1 - (q : ℝ)) / r) * survivalProb q (staticTrap L) t ≤ r ^ t := by
    rw [← heig, hsum_surv, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hv_ge : (1 - (q : ℝ)) / r ≤ staticTrapEigenvec q L k :=
      (staticTrapEigenvec_bounds q L k hq0 hq1 hL (Finset.mem_range.1 hk)).1
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hv_ge (popAt_nonneg q (staticTrap L) t k)
  have hq_sub_pos : 0 < 1 - (q : ℝ) := sub_pos.2 hq1
  have hhi : survivalProb q (staticTrap L) t ≤ (r / (1 - (q : ℝ))) * r ^ t := by
    have hcoeff_pos : 0 < r / (1 - (q : ℝ)) := div_pos hr_pos hq_sub_pos
    have hmul := mul_le_mul_of_nonneg_left hhi_scaled hcoeff_pos.le
    have hcancel : r / (1 - (q : ℝ)) * (((1 - (q : ℝ)) / r) * survivalProb q (staticTrap L) t) =
        survivalProb q (staticTrap L) t := by
      field_simp [hq_sub_pos.ne', hr_pos.ne']
    rwa [hcancel] at hmul
  exact ⟨hlo, hhi⟩

/-- Exact exponential decay rate of the survival probability for a static trap at `L ≥ 1`. -/
theorem tendsto_neg_log_survivalProb_staticTrap (q : unitInterval) (L : ℕ)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hL : 1 ≤ L) :
    Tendsto (fun t : ℕ ↦ -Real.log (survivalProb q (staticTrap L) t) / t)
      atTop (𝓝 (-Real.log (staticTrapRoot q L))) := by
  set r := staticTrapRoot q L
  set C := r / (1 - (q : ℝ))
  have hr_pos : 0 < r := (staticTrapRoot_mem_Ioo q L hq0 hq1 hL).1
  have hC_pos : 0 < C := div_pos hr_pos (sub_pos.2 hq1)
  have hlo_fn : Tendsto (fun t : ℕ ↦ -Real.log r - Real.log C / t) atTop (𝓝 (-Real.log r)) := by
    have hdiv : Tendsto (fun t : ℕ ↦ Real.log C / (t : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub hdiv
  have hhi_fn : Tendsto (fun _ : ℕ ↦ -Real.log r) atTop (𝓝 (-Real.log r)) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_fn hhi_fn ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.2 ht
    have hbounds := survivalProb_staticTrap_bounds q L t hq0 hq1 hL
    have hS_pos : 0 < survivalProb q (staticTrap L) t :=
      lt_of_lt_of_le (pow_pos hr_pos t) hbounds.1
    have hlog_le : Real.log (survivalProb q (staticTrap L) t) ≤ Real.log (C * r ^ t) :=
      Real.log_le_log hS_pos hbounds.2
    rw [Real.log_mul hC_pos.ne' (pow_pos hr_pos t).ne', Real.log_pow] at hlog_le
    have hdiv : -(Real.log C + (t : ℝ) * Real.log r) / (t : ℝ) ≤
        -Real.log (survivalProb q (staticTrap L) t) / (t : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) ht_pos.le
    have heq : -Real.log r - Real.log C / (t : ℝ) =
        -(Real.log C + (t : ℝ) * Real.log r) / (t : ℝ) := by
      field_simp [ht_pos.ne']
      ring
    linarith
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.2 ht
    have hbounds := survivalProb_staticTrap_bounds q L t hq0 hq1 hL
    have hpow_pos : 0 < r ^ t := pow_pos hr_pos t
    have hle_log : Real.log (r ^ t) ≤ Real.log (survivalProb q (staticTrap L) t) :=
      Real.log_le_log hpow_pos hbounds.1
    rw [Real.log_pow] at hle_log
    rw [div_le_iff₀ ht_pos]
    linarith

private theorem tendsto_neg_log_one_sub_div :
    Tendsto (fun x : ℝ ↦ -Real.log (1 - x) / x) (𝓝[≠] 0) (𝓝 1) := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 :=
    (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
  have hlog0 : HasDerivAt Real.log ((1 - (0 : ℝ))⁻¹) (1 - (0 : ℝ)) :=
    Real.hasDerivAt_log (by norm_num)
  have hhas : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((1 - (0 : ℝ))⁻¹ * (-1)) 0 :=
    hlog0.comp 0 hlin
  rw [sub_zero, inv_one, one_mul] at hhas
  have hslope : Tendsto (fun x : ℝ ↦ Real.log (1 - x) / x) (𝓝[≠] 0) (𝓝 (-1)) := by
    simpa [slope, div_eq_inv_mul] using hhas.tendsto_slope_zero
  simpa [neg_div] using hslope.neg

private theorem tendsto_natCast_mul_pow_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun L : ℕ ↦ (L : ℝ) * q ^ L) atTop (𝓝 0) := by
  simpa [abs_of_nonneg hq0, mul_comm] using
    (tendsto_self_mul_const_pow_of_abs_lt_one (abs_lt.2 ⟨by linarith, hq1⟩))

private theorem staticTrapRoot_ge_one_sub_two_mul (q : unitInterval)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    ∀ᶠ L : ℕ in atTop,
      1 - 2 * ((1 - (q : ℝ)) * (q : ℝ) ^ L) ≤ staticTrapRoot q L := by
  have heps : Tendsto (fun L : ℕ ↦ (1 - (q : ℝ)) * (q : ℝ) ^ L) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)
  have hLeps : Tendsto (fun L : ℕ ↦ (L : ℝ) * ((1 - (q : ℝ)) * (q : ℝ) ^ L)) atTop (𝓝 0) := by
    have hq := tendsto_natCast_mul_pow_zero hq0.le hq1
    simpa [mul_left_comm, mul_assoc] using (tendsto_const_nhds (x := 1 - (q : ℝ))).mul hq
  have h2eps : Tendsto (fun L : ℕ ↦ 2 * ((1 - (q : ℝ)) * (q : ℝ) ^ L)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul heps
  have h2Leps :
      Tendsto (fun L : ℕ ↦ 2 * ((L : ℝ) * ((1 - (q : ℝ)) * (q : ℝ) ^ L))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hLeps
  have h1 : ∀ᶠ L : ℕ in atTop, 2 * ((1 - (q : ℝ)) * (q : ℝ) ^ L) < 1 - (q : ℝ) :=
    h2eps.eventually (gt_mem_nhds (sub_pos.2 hq1))
  have h2 : ∀ᶠ L : ℕ in atTop, 2 * ((L : ℝ) * ((1 - (q : ℝ)) * (q : ℝ) ^ L)) < 1 / 2 :=
    h2Leps.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [eventually_ge_atTop 1, h1, h2] with L hL hsmall hbern
  set eps : ℝ := (1 - (q : ℝ)) * (q : ℝ) ^ L
  set r0 : ℝ := 1 - 2 * eps
  have heps_pos : 0 < eps := mul_pos (sub_pos.2 hq1) (pow_pos hq0 L)
  have hr0_gt_q : (q : ℝ) < r0 := by linarith
  have hr0_pos : 0 < r0 := hq0.trans hr0_gt_q
  have hneg2eps : -2 ≤ -(2 * eps) := by
    have : 2 * eps < 1 := hsmall.trans (by linarith)
    linarith
  have hpow_ge : 1 / 2 ≤ r0 ^ L := by
    have hb := one_add_mul_le_pow hneg2eps L
    have heq : 1 + (L : ℝ) * -(2 * eps) = 1 - 2 * ((L : ℝ) * eps) := by ring
    have heq2 : 1 + -(2 * eps) = r0 := by ring
    rw [heq2, heq] at hb
    linarith
  have hprod_ge : eps ≤ r0 ^ L * (1 - r0) := by
    have h1r0 : 1 - r0 = 2 * eps := by ring
    rw [h1r0]
    nlinarith
  have hpoly_le : staticTrapPoly (q : ℝ) L r0 ≤ 0 := by
    have hid := sub_mul_staticTrapPoly (q : ℝ) r0 L
    have hnonpos : (r0 - (q : ℝ)) * staticTrapPoly (q : ℝ) L r0 ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hnonpos (sub_pos.2 hr0_gt_q)
  have hdiv_le : staticTrapPoly (q : ℝ) L r0 / r0 ^ L ≤
      staticTrapPoly (q : ℝ) L (staticTrapRoot q L) / (staticTrapRoot q L) ^ L := by
    rw [staticTrapPoly_staticTrapRoot_eq_zero q L hq0 hq1 hL, zero_div]
    exact div_nonpos_of_nonpos_of_nonneg hpoly_le (pow_pos hr0_pos L).le
  have hrL_pos : 0 < staticTrapRoot q L := (staticTrapRoot_mem_Ioo q L hq0 hq1 hL).1
  exact (strictMonoOn_staticTrapPoly_div_pow (q : ℝ) L hq0 hq1 hL).le_iff_le hr0_pos hrL_pos |>.1
    hdiv_le

/-- Large-trap asymptotic equivalence between the exact static-trap exponential decay rate and
`-Real.log (1 - q ^ L * (1 - q))`. -/
theorem tendsto_staticTrapRate_div_hod (q : unitInterval)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    Tendsto
      (fun L : ℕ ↦ (-Real.log (staticTrapRoot q L)) / (-Real.log (1 - (q : ℝ) ^ L * (1 - (q : ℝ)))))
      atTop (𝓝 1) := by
  have heps_zero : Tendsto (fun L : ℕ ↦ (1 - (q : ℝ)) * (q : ℝ) ^ L) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)
  have h2eps_zero : Tendsto (fun L : ℕ ↦ 2 * ((1 - (q : ℝ)) * (q : ℝ) ^ L)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul heps_zero
  have hLeps_zero :
      Tendsto (fun L : ℕ ↦ (L : ℝ) * ((1 - (q : ℝ)) * (q : ℝ) ^ L)) atTop (𝓝 0) := by
    have hq := tendsto_natCast_mul_pow_zero hq0.le hq1
    simpa [mul_left_comm, mul_assoc] using (tendsto_const_nhds (x := 1 - (q : ℝ))).mul hq
  have hrL_pow_tendsto : Tendsto (fun L : ℕ ↦ (staticTrapRoot q L) ^ L) atTop (𝓝 1) := by
    have hlo : Tendsto (fun L : ℕ ↦ 1 - 2 * ((L : ℝ) * ((1 - (q : ℝ)) * (q : ℝ) ^ L)))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hLeps_zero)
    have hhi : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1, staticTrapRoot_ge_one_sub_two_mul q hq0 hq1,
        h2eps_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL hge hlt1
      have hneg : -2 ≤ -(2 * ((1 - (q : ℝ)) * (q : ℝ) ^ L)) := by linarith
      have hb := one_add_mul_le_pow hneg L
      have hr0_nonneg : 0 ≤ 1 - 2 * ((1 - (q : ℝ)) * (q : ℝ) ^ L) := by linarith
      have hpow_le : (1 - 2 * ((1 - (q : ℝ)) * (q : ℝ) ^ L)) ^ L ≤ (staticTrapRoot q L) ^ L :=
        pow_le_pow_left₀ hr0_nonneg hge L
      have heq1 : 1 + (L : ℝ) * -(2 * ((1 - (q : ℝ)) * (q : ℝ) ^ L)) =
          1 - 2 * ((L : ℝ) * ((1 - (q : ℝ)) * (q : ℝ) ^ L)) := by ring
      have heq2 : 1 + -(2 * ((1 - (q : ℝ)) * (q : ℝ) ^ L)) =
          1 - 2 * ((1 - (q : ℝ)) * (q : ℝ) ^ L) := by ring
      rw [heq1, heq2] at hb
      exact hb.trans hpow_le
    · filter_upwards [eventually_ge_atTop 1] with L hL
      have hr_mem := staticTrapRoot_mem_Ioo q L hq0 hq1 hL
      exact (pow_le_one₀ hr_mem.1.le hr_mem.2.le)
  have hratio : Tendsto
      (fun L : ℕ ↦ (1 - staticTrapRoot q L) / ((1 - (q : ℝ)) * (q : ℝ) ^ L)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun L : ℕ ↦ ((staticTrapRoot q L) ^ L)⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) :=
      hrL_pow_tendsto.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hr_pos : 0 < staticTrapRoot q L := (staticTrapRoot_mem_Ioo q L hq0 hq1 hL).1
    have heps_pos : 0 < (1 - (q : ℝ)) * (q : ℝ) ^ L := mul_pos (sub_pos.2 hq1) (pow_pos hq0 L)
    have hid := staticTrapRoot_pow_mul_one_sub q L hq0 hq1 hL
    field_simp [(pow_pos hr_pos L).ne', heps_pos.ne']
    linarith
  have hone_sub_zero : Tendsto (fun L : ℕ ↦ 1 - staticTrapRoot q L) atTop (𝓝 0) := by
    have hmul := hratio.mul heps_zero
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards with L
    have heps_ne : (1 - (q : ℝ)) * (q : ℝ) ^ L ≠ 0 :=
      (mul_pos (sub_pos.2 hq1) (pow_pos hq0 L)).ne'
    field_simp [heps_ne]
  have hlog_r :
      Tendsto (fun L : ℕ ↦ -Real.log (staticTrapRoot q L) / (1 - staticTrapRoot q L))
        atTop (𝓝 1) := by
    have hnhds : Tendsto (fun L : ℕ ↦ 1 - staticTrapRoot q L) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hone_sub_zero, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with L hL
      have hr_lt : staticTrapRoot q L < 1 := (staticTrapRoot_mem_Ioo q L hq0 hq1 hL).2
      exact sub_ne_zero.2 hr_lt.ne'
    have hcomp := tendsto_neg_log_one_sub_div.comp hnhds
    refine hcomp.congr' ?_
    filter_upwards with L
    simp [sub_sub_cancel]
  have hlog_eps : Tendsto
      (fun L : ℕ ↦ -Real.log (1 - (1 - (q : ℝ)) * (q : ℝ) ^ L) / ((1 - (q : ℝ)) * (q : ℝ) ^ L))
      atTop (𝓝 1) := by
    have hnhds : Tendsto (fun L : ℕ ↦ (1 - (q : ℝ)) * (q : ℝ) ^ L) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨heps_zero, ?_⟩
      filter_upwards with L
      exact (mul_pos (sub_pos.2 hq1) (pow_pos hq0 L)).ne'
    exact tendsto_neg_log_one_sub_div.comp hnhds
  have hcomb : Tendsto (fun L : ℕ ↦
      (-Real.log (staticTrapRoot q L) / (1 - staticTrapRoot q L)) *
        ((1 - staticTrapRoot q L) / ((1 - (q : ℝ)) * (q : ℝ) ^ L)) /
        (-Real.log (1 - (1 - (q : ℝ)) * (q : ℝ) ^ L) / ((1 - (q : ℝ)) * (q : ℝ) ^ L)))
      atTop (𝓝 (1 * 1 / 1)) := (hlog_r.mul hratio).div hlog_eps one_ne_zero
  rw [mul_one, div_one] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
      heps_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL heps_lt1
  have hr_lt1 : staticTrapRoot q L < 1 := (staticTrapRoot_mem_Ioo q L hq0 hq1 hL).2
  have heps_pos : 0 < (1 - (q : ℝ)) * (q : ℝ) ^ L := mul_pos (sub_pos.2 hq1) (pow_pos hq0 L)
  have hsub_ne : 1 - staticTrapRoot q L ≠ 0 := sub_ne_zero.2 hr_lt1.ne'
  have hlog_ne : -Real.log (1 - (1 - (q : ℝ)) * (q : ℝ) ^ L) ≠ 0 := by
    have h1_sub_pos : 0 < 1 - (1 - (q : ℝ)) * (q : ℝ) ^ L := sub_pos.2 heps_lt1
    have h1_sub_lt1 : 1 - (1 - (q : ℝ)) * (q : ℝ) ^ L < 1 := by linarith
    have hneg : Real.log (1 - (1 - (q : ℝ)) * (q : ℝ) ^ L) < 0 :=
      Real.log_neg h1_sub_pos h1_sub_lt1
    linarith
  have hcomm : (q : ℝ) ^ L * (1 - (q : ℝ)) = (1 - (q : ℝ)) * (q : ℝ) ^ L := mul_comm _ _
  rw [hcomm]
  field_simp [hsub_ne, heps_pos.ne', hlog_ne]

end Papers.arxiv_2503_08171
