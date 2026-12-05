module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riya Sultana, Khushboo Agarwal, and
   Veeraruna Kavitha, "Queue or lounge: strategic design for strategic customers",
   arXiv:2504.19889 (v1, 2025-04-28), https://arxiv.org/abs/2504.19889. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs

import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bounded-Rational Customer Decisions in a Queue–Lounge System

Formalization of Sections 2–3 of Riya Sultana, Khushboo Agarwal, and Veeraruna Kavitha,
*Queue or lounge: strategic design for strategic customers* (`arXiv:2504.19889v1`):

* Customer parameters (`λ > 0`, `μ > 0`, `ν > 0`, `α > β > 0`), load factor `ρ = λ / μ < 1`,
  and lounge-viability cutoff `Δ = 1 - β / α`.
* Fluid-based and pessimally anticipated waiting costs `queueWaitCost`
  (`\eqref{eq_estimatedcost1}`), `anticipatedReturnQueue`, and `loungeWaitCost`
  (`\eqref{eq_estimatedcost2}`).
* Optimal customer choice `customerAction` (`\eqref{Eqn_Customer_decision}`) and the exact
  real-valued two-threshold characterization (`\label{lemma_threld}`, Theorem 1 /
  `\eqref{eqn_threshold}`): `customerAction = 2 ↔ A_ℝ < Q ∧ L < B_ℝ`.
* High-load rejection of the lounge facility (`Corollary 1`): if `ρ ≥ Δ`, every arriving
  customer directly joins the queue (`customerAction = 1`) for all `(Q, L)`.
* Discrepancy analysis of the integer-threshold remark (`main.tex` lines 765–768): a concrete
  counterexample satisfying all standing assumptions where replacing `A_ℝ` by `⌊A_ℝ⌋` inside
  `B` changes the decision at `(Q, L) = (1, 1)`, together with the sharp integer equivalence using
  `A_ℤ = ⌊A_ℝ⌋` and `B_ℤ = ⌈B_ℝ⌉`.

## Main declarations

* `Papers.arxiv_2504_19889.loadFactor`, `Papers.arxiv_2504_19889.comfortThreshold`:
  `ρ = λ / μ` and `Δ = 1 - β / α`.
* `Papers.arxiv_2504_19889.queueWaitCost`, `Papers.arxiv_2504_19889.anticipatedReturnQueue`,
  `Papers.arxiv_2504_19889.loungeWaitCost`:
  customer cost estimates `\eqref{eq_estimatedcost1}` and `\eqref{eq_estimatedcost2}`.
* `Papers.arxiv_2504_19889.customerAction`, `Papers.arxiv_2504_19889.queueThreshold`,
  `Papers.arxiv_2504_19889.loungeThreshold`,
  `Papers.arxiv_2504_19889.customerAction_eq_lounge_iff`,
  `Papers.arxiv_2504_19889.customerAction_eq`:
  Theorem 1 (`\label{lemma_threld}`).
* `Papers.arxiv_2504_19889.customerAction_eq_queue_of_comfortThreshold_le`: Corollary 1.
* `Papers.arxiv_2504_19889.intQueueThreshold`, `Papers.arxiv_2504_19889.paperIntLoungeThreshold`,
  `Papers.arxiv_2504_19889.sharpIntLoungeThreshold`: integer discretization thresholds.
* `Papers.arxiv_2504_19889.exists_counterexample_paperIntThreshold`,
  `Papers.arxiv_2504_19889.customerAction_eq_lounge_iff_int`: Section 3 integer-threshold
  counterexample and sharp integer characterization.

## Source correspondence

* `main.tex` (2025-04-28), Sections 2–3:
  * `\ref{a2}`: `loadFactor < 1` (`λ < μ`).
  * `\eqref{eq_estimatedcost1}`: `queueWaitCost`.
  * `\eqref{eq_first}`, `\eqref{eq_estimatedcost2}`: `anticipatedReturnQueue`, `loungeWaitCost`.
  * `\eqref{Eqn_Customer_decision}`, `\label{lemma_threld}`, `\eqref{eqn_threshold}`:
    `customerAction`, `customerAction_eq_lounge_iff`, `customerAction_eq`.
  * Corollary 1 (lines 750–758): `customerAction_eq_queue_of_comfortThreshold_le`.
  * Integer discretization remark (lines 765–768): `exists_counterexample_paperIntThreshold`,
    `customerAction_eq_lounge_iff_int`.
-/

@[expose] public section

namespace Papers.arxiv_2504_19889

section CustomerCostsAndThresholds

/-- Load factor `ρ = λ / μ`. -/
noncomputable def loadFactor (lam mu : ℝ) : ℝ := lam / mu

/-- Definitional expansion of `QueueLounge.loadFactor`. -/
theorem loadFactor_def (lam mu : ℝ) : loadFactor lam mu = lam / mu := rfl

/-- Evaluation of `QueueLounge.loadFactor`. -/
@[simp, grind =]
theorem loadFactor_eq (lam mu : ℝ) : loadFactor lam mu = lam / mu := rfl

/-- Critical load-factor comfort threshold `Δ = 1 - β / α`. -/
noncomputable def comfortThreshold (alpha beta : ℝ) : ℝ := 1 - beta / alpha

/-- Definitional expansion of `QueueLounge.comfortThreshold`. -/
theorem comfortThreshold_def (alpha beta : ℝ) :
    comfortThreshold alpha beta = 1 - beta / alpha := rfl

/-- Evaluation of `QueueLounge.comfortThreshold`. -/
@[simp, grind =]
theorem comfortThreshold_eq (alpha beta : ℝ) :
    comfortThreshold alpha beta = 1 - beta / alpha := rfl

/-- When `0 < β < α`, the comfort threshold `Δ` lies strictly in `(0, 1)`. -/
theorem comfortThreshold_mem_Ioo {alpha beta : ℝ} (hbeta : 0 < beta) (hba : beta < alpha) :
    comfortThreshold alpha beta ∈ Set.Ioo (0 : ℝ) 1 := by
  have halpha : 0 < alpha := hbeta.trans hba
  refine ⟨sub_pos.mpr ((div_lt_one halpha).mpr hba), ?_⟩
  rw [comfortThreshold_eq, sub_lt_self_iff]
  exact div_pos hbeta halpha

/-- Estimated waiting cost `C(a = 1) = α Q / μ` for joining the queue directly. -/
noncomputable def queueWaitCost (alpha mu : ℝ) (Q : ℕ) : ℝ := alpha * (Q : ℝ) / mu

/-- Definitional expansion of `QueueLounge.queueWaitCost`. -/
theorem queueWaitCost_def (alpha mu : ℝ) (Q : ℕ) :
    queueWaitCost alpha mu Q = alpha * (Q : ℝ) / mu := rfl

/-- Evaluation of `QueueLounge.queueWaitCost`. -/
@[simp, grind =]
theorem queueWaitCost_eq (alpha mu : ℝ) (Q : ℕ) :
    queueWaitCost alpha mu Q = alpha * (Q : ℝ) / mu := rfl

/-- Pessimistically anticipated queue size `(Q + L - (μ - λ) / ν)⁺` upon returning from the lounge.
-/
noncomputable def anticipatedReturnQueue (lam mu nu : ℝ) (Q L : ℕ) : ℝ :=
  max (((Q : ℝ) + (L : ℝ)) - (mu - lam) / nu) 0

/-- Definitional expansion of `QueueLounge.anticipatedReturnQueue`. -/
theorem anticipatedReturnQueue_def (lam mu nu : ℝ) (Q L : ℕ) :
    anticipatedReturnQueue lam mu nu Q L = max (((Q : ℝ) + (L : ℝ)) - (mu - lam) / nu) 0 := rfl

/-- Evaluation of `QueueLounge.anticipatedReturnQueue`. -/
@[simp, grind =]
theorem anticipatedReturnQueue_eq (lam mu nu : ℝ) (Q L : ℕ) :
    anticipatedReturnQueue lam mu nu Q L = max (((Q : ℝ) + (L : ℝ)) - (mu - lam) / nu) 0 := rfl

/-- Estimated waiting cost `C(a = 2) = β / ν + (α / μ) (Q + L - (μ - λ) / ν)⁺` for entering
the lounge. -/
noncomputable def loungeWaitCost (lam mu nu alpha beta : ℝ) (Q L : ℕ) : ℝ :=
  beta / nu + (alpha / mu) * anticipatedReturnQueue lam mu nu Q L

/-- Definitional expansion of `QueueLounge.loungeWaitCost`. -/
theorem loungeWaitCost_def (lam mu nu alpha beta : ℝ) (Q L : ℕ) :
    loungeWaitCost lam mu nu alpha beta Q L =
      beta / nu + (alpha / mu) * anticipatedReturnQueue lam mu nu Q L := rfl

/-- Evaluation of `QueueLounge.loungeWaitCost`. -/
@[simp, grind =]
theorem loungeWaitCost_eq (lam mu nu alpha beta : ℝ) (Q L : ℕ) :
    loungeWaitCost lam mu nu alpha beta Q L =
      beta / nu + (alpha / mu) * anticipatedReturnQueue lam mu nu Q L := rfl

/-- Customer decision rule `a* ∈ {1, 2}`: returns `2` (join lounge) when `C(a = 1) > C(a = 2)`,
and `1` (join queue directly, including ties) otherwise. -/
noncomputable def customerAction (lam mu nu alpha beta : ℝ) (Q L : ℕ) : ℕ := by
  classical
  exact if loungeWaitCost lam mu nu alpha beta Q L < queueWaitCost alpha mu Q then 2 else 1

/-- Definitional expansion of `QueueLounge.customerAction`. -/
theorem customerAction_def (lam mu nu alpha beta : ℝ) (Q L : ℕ) :
    customerAction lam mu nu alpha beta Q L = by
      classical
      exact if loungeWaitCost lam mu nu alpha beta Q L < queueWaitCost alpha mu Q then 2 else 1 :=
  rfl

/-- Evaluation of `QueueLounge.customerAction`. -/
@[simp, grind =]
theorem customerAction_eq_ite (lam mu nu alpha beta : ℝ) (Q L : ℕ) :
    customerAction lam mu nu alpha beta Q L = by
      classical
      exact if loungeWaitCost lam mu nu alpha beta Q L < queueWaitCost alpha mu Q then 2 else 1 :=
  rfl

/-- Real-valued queue threshold `A = μ β / (α ν)`. -/
noncomputable def queueThreshold (mu nu alpha beta : ℝ) : ℝ := (mu * beta) / (alpha * nu)

/-- Definitional expansion of `QueueLounge.queueThreshold`. -/
theorem queueThreshold_def (mu nu alpha beta : ℝ) :
    queueThreshold mu nu alpha beta = (mu * beta) / (alpha * nu) := rfl

/-- Evaluation of `QueueLounge.queueThreshold`. -/
@[simp, grind =]
theorem queueThreshold_eq (mu nu alpha beta : ℝ) :
    queueThreshold mu nu alpha beta = (mu * beta) / (alpha * nu) := rfl

/-- Real-valued lounge threshold `B = (μ - λ) / ν - μ β / (α ν)`. -/
noncomputable def loungeThreshold (lam mu nu alpha beta : ℝ) : ℝ :=
  (mu - lam) / nu - queueThreshold mu nu alpha beta

/-- Definitional expansion of `QueueLounge.loungeThreshold`. -/
theorem loungeThreshold_def (lam mu nu alpha beta : ℝ) :
    loungeThreshold lam mu nu alpha beta =
      (mu - lam) / nu - queueThreshold mu nu alpha beta := rfl

/-- Evaluation of `QueueLounge.loungeThreshold`. -/
@[simp, grind =]
theorem loungeThreshold_eq (lam mu nu alpha beta : ℝ) :
    loungeThreshold lam mu nu alpha beta =
      (mu - lam) / nu - queueThreshold mu nu alpha beta := rfl

/-- Alternative form `A + B = (μ - λ) / ν`. -/
theorem queueThreshold_add_loungeThreshold (lam mu nu alpha beta : ℝ) :
    queueThreshold mu nu alpha beta + loungeThreshold lam mu nu alpha beta = (mu - lam) / nu := by
  rw [loungeThreshold_eq]
  ring

/-- Characterization `B > 0 ↔ ρ < Δ` in terms of `loadFactor` and `comfortThreshold`. -/
theorem loungeThreshold_pos_iff {lam mu nu alpha beta : ℝ}
    (hmu : 0 < mu) (hnu : 0 < nu) (halpha : 0 < alpha) :
    0 < loungeThreshold lam mu nu alpha beta ↔
      loadFactor lam mu < comfortThreshold alpha beta := by
  rw [loungeThreshold_eq, queueThreshold_eq, loadFactor_eq, comfortThreshold_eq]
  have h1 : (mu - lam) / nu - (mu * beta) / (alpha * nu) =
      (mu / nu) * ((1 - beta / alpha) - lam / mu) := by
    field_simp [hmu.ne', hnu.ne', halpha.ne']
    ring
  rw [h1, mul_pos_iff_of_pos_left (div_pos hmu hnu), sub_pos]

/-- Two-threshold equivalence form for positive `μ`, `ν`, and `α`: an arriving customer chooses
the lounge (`a* = 2`) if and only if `Q > A` and `L < B`. -/
theorem customerAction_eq_lounge_iff {lam mu nu alpha beta : ℝ}
    (hmu : 0 < mu) (hnu : 0 < nu) (halpha : 0 < alpha) (Q L : ℕ) :
    customerAction lam mu nu alpha beta Q L = 2 ↔
      queueThreshold mu nu alpha beta < (Q : ℝ) ∧
        (L : ℝ) < loungeThreshold lam mu nu alpha beta := by
  classical
  rw [customerAction_eq_ite]
  have hlt : loungeWaitCost lam mu nu alpha beta Q L < queueWaitCost alpha mu Q ↔
      queueThreshold mu nu alpha beta < (Q : ℝ) ∧
        (L : ℝ) < loungeThreshold lam mu nu alpha beta := by
    rw [loungeWaitCost_eq, queueWaitCost_eq, anticipatedReturnQueue_eq,
      queueThreshold_eq, loungeThreshold_eq, queueThreshold_eq]
    have hq : beta / nu < alpha * (Q : ℝ) / mu ↔ (mu * beta) / (alpha * nu) < (Q : ℝ) := by
      rw [div_lt_div_iff₀ hnu hmu, div_lt_iff₀ (mul_pos halpha hnu)]
      constructor <;> intro h <;> nlinarith
    by_cases hsum : (Q : ℝ) + (L : ℝ) ≤ (mu - lam) / nu
    · rw [max_eq_right (sub_nonpos.mpr hsum), mul_zero, add_zero, hq]
      refine ⟨fun hQ ↦ ⟨hQ, ?_⟩, fun ⟨hQ, _⟩ ↦ hQ⟩
      linarith
    · push Not at hsum
      rw [max_eq_left (sub_pos.mpr hsum).le]
      have hL_lt : beta / nu + (alpha / mu) * (((Q : ℝ) + (L : ℝ)) - (mu - lam) / nu) <
          alpha * (Q : ℝ) / mu ↔
            (L : ℝ) < (mu - lam) / nu - (mu * beta) / (alpha * nu) := by
        have hdiff : alpha * (Q : ℝ) / mu -
            (beta / nu + (alpha / mu) * (((Q : ℝ) + (L : ℝ)) - (mu - lam) / nu)) =
            (alpha / mu) * (((mu - lam) / nu - (mu * beta) / (alpha * nu)) - (L : ℝ)) := by
          field_simp [hmu.ne', hnu.ne', halpha.ne']
          ring
        rw [← sub_pos, hdiff, mul_pos_iff_of_pos_left (div_pos halpha hmu), sub_pos]
      rw [hL_lt]
      refine ⟨fun hL ↦ ⟨?_, hL⟩, fun ⟨_, hL⟩ ↦ hL⟩
      linarith
  split_ifs with hcond
  · exact iff_of_true rfl (hlt.mp hcond)
  · exact iff_of_false (by decide) fun h ↦ hcond (hlt.mpr h)

/-- Piecewise two-threshold decision rule for positive `μ`, `ν`, and `α`:
`a* = 2` if `Q > A` and `L < B`, and `a* = 1` otherwise. -/
theorem customerAction_eq {lam mu nu alpha beta : ℝ}
    (hmu : 0 < mu) (hnu : 0 < nu) (halpha : 0 < alpha) (Q L : ℕ) :
    customerAction lam mu nu alpha beta Q L = by
      classical
      exact if queueThreshold mu nu alpha beta < (Q : ℝ) ∧
        (L : ℝ) < loungeThreshold lam mu nu alpha beta then 2 else 1 := by
  classical
  have hiff := customerAction_eq_lounge_iff (lam := lam) (beta := beta) hmu hnu halpha Q L
  rw [customerAction_eq_ite] at hiff ⊢
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp (ite_eq_left_iff.mpr fun h ↦ absurd h1 h)) h2
  · exfalso
    have heq : (1 : ℕ) = 2 := by
      have := hiff.mpr h2
      rwa [ite_eq_right_iff.mpr fun h ↦ absurd h h1] at this
    omega
  · rfl

/-- Bounded-rational customers always make binary choices in `{1, 2}`. -/
theorem customerAction_eq_one_or_two (lam mu nu alpha beta : ℝ) (Q L : ℕ) :
    customerAction lam mu nu alpha beta Q L = 1 ∨
      customerAction lam mu nu alpha beta Q L = 2 := by
  classical
  rw [customerAction_eq_ite]
  split_ifs <;> simp

/-- When `ρ ≥ Δ = 1 - β / α` (with `0 < μ, ν, α`), arriving customers never enter the lounge
(`a* = 1` for all queue and lounge occupancies `(Q, L)`). -/
theorem customerAction_eq_queue_of_comfortThreshold_le {lam mu nu alpha beta : ℝ}
    (hmu : 0 < mu) (hnu : 0 < nu) (halpha : 0 < alpha)
    (hload : comfortThreshold alpha beta ≤ loadFactor lam mu) (Q L : ℕ) :
    customerAction lam mu nu alpha beta Q L = 1 := by
  classical
  have hB : loungeThreshold lam mu nu alpha beta ≤ 0 := by
    by_contra hpos
    push Not at hpos
    exact hload.not_gt ((loungeThreshold_pos_iff hmu hnu halpha).mp hpos)
  rw [customerAction_eq hmu hnu halpha Q L]
  split_ifs with hcond
  · exfalso
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    linarith [hcond.2]
  · rfl

/-- Integer queue threshold `A_ℤ = ⌊μ β / (α ν)⌋`. -/
noncomputable def intQueueThreshold (mu nu alpha beta : ℝ) : ℤ :=
  ⌊queueThreshold mu nu alpha beta⌋

/-- Definitional expansion of `QueueLounge.intQueueThreshold`. -/
theorem intQueueThreshold_def (mu nu alpha beta : ℝ) :
    intQueueThreshold mu nu alpha beta = ⌊queueThreshold mu nu alpha beta⌋ := rfl

/-- Unadjusted integer lounge threshold `⌈(μ - λ) / ν - ⌊A_ℝ⌋⌉` obtained by substituting the
floored integer `⌊A_ℝ⌋` in place of `A_ℝ`. -/
noncomputable def paperIntLoungeThreshold (lam mu nu alpha beta : ℝ) : ℤ :=
  ⌈(mu - lam) / nu - (intQueueThreshold mu nu alpha beta : ℝ)⌉

/-- Definitional expansion of `QueueLounge.paperIntLoungeThreshold`. -/
theorem paperIntLoungeThreshold_def (lam mu nu alpha beta : ℝ) :
    paperIntLoungeThreshold lam mu nu alpha beta =
      ⌈(mu - lam) / nu - (intQueueThreshold mu nu alpha beta : ℝ)⌉ := rfl

/-- Sharp integer lounge threshold `B_ℤ = ⌈B_ℝ⌉ = ⌈(μ - λ) / ν - A_ℝ⌉`. -/
noncomputable def sharpIntLoungeThreshold (lam mu nu alpha beta : ℝ) : ℤ :=
  ⌈loungeThreshold lam mu nu alpha beta⌉

/-- Definitional expansion of `QueueLounge.sharpIntLoungeThreshold`. -/
theorem sharpIntLoungeThreshold_def (lam mu nu alpha beta : ℝ) :
    sharpIntLoungeThreshold lam mu nu alpha beta = ⌈loungeThreshold lam mu nu alpha beta⌉ := rfl

/-- Exact integer two-threshold characterization: using `A_ℤ = ⌊A_ℝ⌋` and `B_ℤ = ⌈B_ℝ⌉`, the
strict real conditions `Q > A_ℝ ∧ L < B_ℝ` equal `A_ℤ < Q ∧ L < B_ℤ` for all `Q, L : ℕ`. -/
theorem customerAction_eq_lounge_iff_int {lam mu nu alpha beta : ℝ}
    (hmu : 0 < mu) (hnu : 0 < nu) (halpha : 0 < alpha) (Q L : ℕ) :
    customerAction lam mu nu alpha beta Q L = 2 ↔
      intQueueThreshold mu nu alpha beta < (Q : ℤ) ∧
        (L : ℤ) < sharpIntLoungeThreshold lam mu nu alpha beta := by
  rw [customerAction_eq_lounge_iff hmu hnu halpha Q L,
    intQueueThreshold_def, sharpIntLoungeThreshold_def]
  exact and_congr
    (by rw [← Int.cast_natCast (R := ℝ) Q, Int.floor_lt])
    (by rw [← Int.cast_natCast (R := ℝ) L, Int.lt_ceil])

/-- Witness showing that replacing `A_ℝ` with `⌊A_ℝ⌋` inside `⌈(μ - λ)/ν - A⌉` strictly changes
the decision rule under all standing parameter assumptions (`λ, μ, ν > 0`, `ρ < 1`,
`α > β > 0`, and `ρ < Δ`): there exist parameters and `(Q, L)` with `A_ℤ < Q` and `L < B_paper`
for which `customerAction = 1`. -/
theorem exists_counterexample_paperIntThreshold :
    ∃ (lam mu nu alpha beta : ℝ) (Q L : ℕ),
      0 < lam ∧ 0 < mu ∧ 0 < nu ∧ 0 < beta ∧ beta < alpha ∧
      loadFactor lam mu < 1 ∧
      loadFactor lam mu < comfortThreshold alpha beta ∧
      intQueueThreshold mu nu alpha beta < (Q : ℤ) ∧
      (L : ℤ) < paperIntLoungeThreshold lam mu nu alpha beta ∧
      customerAction lam mu nu alpha beta Q L = 1 := by
  refine ⟨2, 5, 2, 10, 3, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [loadFactor], by norm_num [loadFactor, comfortThreshold], ?_, ?_, ?_⟩
  · have hfl : intQueueThreshold 5 2 10 3 = 0 := by
      rw [intQueueThreshold_def, queueThreshold_eq, Int.floor_eq_iff]
      norm_num
    rw [hfl]
    norm_num
  · have hfl : intQueueThreshold 5 2 10 3 = 0 := by
      rw [intQueueThreshold_def, queueThreshold_eq, Int.floor_eq_iff]
      norm_num
    have hcl : paperIntLoungeThreshold 2 5 2 10 3 = 2 := by
      rw [paperIntLoungeThreshold_def, hfl, Int.ceil_eq_iff]
      norm_num
    rw [hcl]
    norm_num
  · rw [customerAction_eq (by norm_num) (by norm_num) (by norm_num) 1 1]
    have hnot : ¬ (queueThreshold 5 2 10 3 < ((1 : ℕ) : ℝ) ∧
        ((1 : ℕ) : ℝ) < loungeThreshold 2 5 2 10 3) := by
      rw [queueThreshold_eq, loungeThreshold_eq, queueThreshold_eq]
      norm_num
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

end CustomerCostsAndThresholds

end Papers.arxiv_2504_19889

end
