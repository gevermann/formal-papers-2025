module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Yuntian Jiang, Chuwen Zhang, Bo Jiang, and Yinyu Ye,
"Accelerating Trust-Region Methods: An Attempt to Balance Global and Local
Efficiency", arXiv:2511.00680, https://arxiv.org/abs/2511.00680. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2511_00680/README.md. -/

public import Papers.arxiv_2511_00680.ExtragradientRB

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Accelerated Trust-Region Extragradient Method (Variant II, Outer Loop & Growth)

Formalization of Algorithm 3 (`alg.ms accelerated utr`), its estimating inequality
(`lem.ms estimate`), the weight growth bound (`lem.growth of Ak`), and the outer-loop
`O((M D₀³ / ε_f)^{2/7})` iteration complexity (`thm.outer loop complexity`) from Section 4.1–4.2.1
and Appendix C of Yuntian Jiang, Chuwen Zhang, Bo Jiang, and Yinyu Ye,
*Accelerating Trust-Region Methods: An Attempt to Balance Global and Local Efficiency*
(`main_arxiv.tex`, `arXiv:2511.00680`), on
`EuclideanSpace ℝ (Fin n)` for arbitrary `n : ℕ`.

## Main declarations

- **Boundedness constants**: `Papers.arxiv_2511_00680.msM0`, `Papers.arxiv_2511_00680.msG0`,
  `Papers.arxiv_2511_00680.msG0Ball`.
- **Algorithm 3 state machine**: `Papers.arxiv_2511_00680.MSATRState`,
  `Papers.arxiv_2511_00680.msATRInit`, `Papers.arxiv_2511_00680.msATRStep`,
  `Papers.arxiv_2511_00680.msATRRun`, `Papers.arxiv_2511_00680.msATRRun_terminated_stat`.
- **Estimating inequality & weight growth**: `Papers.arxiv_2511_00680.lem_ms_estimate_step`,
  `Papers.arxiv_2511_00680.lem_ms_estimate`, `Papers.arxiv_2511_00680.lem_growth_of_Ak`,
  `Papers.arxiv_2511_00680.lem_growth_of_Ak_run`.
- **Outer-loop complexity**: `Papers.arxiv_2511_00680.thm_outer_loop_complexity`.

## Source correspondence

- `main_arxiv.tex` (Section 4.1–4.2.1, Appendix C):
  - `\label{alg.ms accelerated utr}`,
    `\label{line.alg2-update-A}`: `MSATRState`, `msATRInit`, `msATRStep`, `msATRRun`.
  - `\label{lem.ms estimate}`, `\label{eq.ms estimate advanced}`:
    `lem_ms_estimate_step`, `lem_ms_estimate`.
  - `\label{lem.growth of Ak}`,
    `\label{eq.Ak helper 2}`: `lem_growth_of_Ak`, `lem_growth_of_Ak_run`.
  - `\label{thm.outer loop complexity}`: `thm_outer_loop_complexity`.
  - `\label{eq.bounded iterate}`, Section 4.1 ball maximum `G₀`:
    `msM0`, `msG0`, `msG0Ball`.

## Formalization Notes

None (see `ErrataCounterexamples.lean` for the stray intermediate inequality in Appendix C of
`\label{lem.growth of Ak}`, which `lem_growth_of_Ak` avoids by weighted AM-GM).
-/

@[expose] public section

open Filter Optimization Set
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2511_00680

/-! ### Section 1: Uniform Constants and Algorithm 3 (`msATRStep`, `msATRRun`) -/

section AlgorithmThree

variable {n : ℕ}

/-- Radius bound `M₀ = (4 / √(3 * γ) + 1) * D₀` from `\label{lem.bounded iterate}`. -/
noncomputable def msM0 (γ D₀ : ℝ) : ℝ := (4 / Real.sqrt (3 * γ) + 1) * D₀

lemma msM0_def (γ D₀ : ℝ) : msM0 γ D₀ = (4 / Real.sqrt (3 * γ) + 1) * D₀ := rfl
@[simp, grind =] lemma msM0_zero_right (γ : ℝ) : msM0 γ 0 = 0 := by simp [msM0_def]
lemma msM0_nonneg {γ D₀ : ℝ} (hD₀ : 0 ≤ D₀) : 0 ≤ msM0 γ D₀ := by rw [msM0_def]; positivity
lemma msM0_pos {γ D₀ : ℝ} (hD₀ : 0 < D₀) : 0 < msM0 γ D₀ := by rw [msM0_def]; positivity
lemma le_msM0 {γ D₀ : ℝ} (hD₀ : 0 ≤ D₀) : D₀ ≤ msM0 γ D₀ := by
  rw [msM0_def]
  have h1 : 1 ≤ 4 / Real.sqrt (3 * γ) + 1 := by
    linarith [show 0 ≤ 4 / Real.sqrt (3 * γ) by positivity]
  nlinarith

/-- Gradient bound `G₀ = M₀ * ‖gradHessian f xStar‖ + (M / 2) * M₀ ^ 2` from
`\label{eq.ub yk sigma}`. -/
noncomputable def msG0 (f : EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (M γ D₀ : ℝ) : ℝ :=
  msM0 γ D₀ * ‖gradHessian f xStar‖ + (M / 2 : ℝ) * (msM0 γ D₀) ^ 2

lemma msG0_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (M γ D₀ : ℝ) :
    msG0 f xStar M γ D₀ = msM0 γ D₀ * ‖gradHessian f xStar‖ + (M / 2 : ℝ) * (msM0 γ D₀) ^ 2 :=
  rfl
@[simp, grind =] lemma msG0_zero_right (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (M γ : ℝ) : msG0 f xStar M γ 0 = 0 := by
  simp [msG0_def]
lemma msG0_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    {M γ D₀ : ℝ} (hM : 0 ≤ M) (hD₀ : 0 ≤ D₀) : 0 ≤ msG0 f xStar M γ D₀ := by
  rw [msG0_def]; have h := msM0_nonneg (γ := γ) hD₀; positivity
lemma msG0_pos (f : EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    {M γ D₀ : ℝ} (hM : 0 < M) (hD₀ : 0 < D₀) : 0 < msG0 f xStar M γ D₀ := by
  rw [msG0_def]; have h := msM0_pos (γ := γ) hD₀
  have h1 : 0 ≤ msM0 γ D₀ * ‖gradHessian f xStar‖ := by positivity
  have h2 : 0 < (M / 2 : ℝ) * (msM0 γ D₀) ^ 2 := by positivity
  linarith

/-- State of Algorithm 3 (`alg.ms accelerated utr`) in dimension `n`. -/
@[ext] structure MSATRState (n : ℕ) where
  /-- Current primal iterate `x_k`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current extragradient dual-mirror iterate `v_k`. -/
  v : EuclideanSpace ℝ (Fin n)
  /-- Cumulative weight `A_k`. -/
  A : ℝ
  /-- Outer iteration index `k`. -/
  k : ℕ
  /-- Early termination flag (`true` once Subroutine 2 outputs `ET = true`). -/
  terminated : Bool
  /-- Total `(TR_+)` oracle calls executed so far. -/
  oracleCalls : ℕ

/-- Initial state of Algorithm 3 at `x₀` (`v₀ = x₀`, `A₀ = 0`, `k = 0`). -/
def msATRInit (x₀ : EuclideanSpace ℝ (Fin n)) : MSATRState n := ⟨x₀, x₀, 0, 0, false, 0⟩

lemma msATRInit_def (x₀ : EuclideanSpace ℝ (Fin n)) :
    msATRInit x₀ = ⟨x₀, x₀, 0, 0, false, 0⟩ := rfl

/-- Single iteration of Algorithm 3:
invokes Subroutine 2 (`msRBExec`) from `(st.x, st.v, st.A)`. If `ET = true`, terminates and
outputs `res.1`; otherwise updates `a_k = msAlpha st.A σ_k`,
`v_{k+1} = v_k - (γ a_k) • ∇ f x_{k+1}`, and `A_{k+1} = A_k + a_k`.
Acts as the identity once `st.terminated = true`. -/
noncomputable def msATRStep (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (M G₀ M₀ θ η γ epsG : ℝ) (st : MSATRState n) : MSATRState n :=
  if st.terminated then st else
    let res := msRBExec f st.x st.v st.A θ η G₀ M₀ M epsG
    if res.2.2.2.2.1 then
      ⟨res.1, st.v, st.A, st.k, true, st.oracleCalls + res.2.2.2.2.2⟩
    else
      let a := msAlpha st.A res.2.1
      ⟨res.1, st.v - (γ * a) • ∇ f res.1, st.A + a, st.k + 1, false,
        st.oracleCalls + res.2.2.2.2.2⟩

lemma msATRStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (M G₀ M₀ θ η γ epsG : ℝ) (st : MSATRState n) :
    msATRStep f M G₀ M₀ θ η γ epsG st =
      if st.terminated then st else
        let res := msRBExec f st.x st.v st.A θ η G₀ M₀ M epsG
        if res.2.2.2.2.1 then
          ⟨res.1, st.v, st.A, st.k, true, st.oracleCalls + res.2.2.2.2.2⟩
        else
          let a := msAlpha st.A res.2.1
          ⟨res.1, st.v - (γ * a) • ∇ f res.1, st.A + a, st.k + 1, false,
            st.oracleCalls + res.2.2.2.2.2⟩ := rfl

@[simp, grind =] lemma msATRStep_of_terminated (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (M G₀ M₀ θ η γ epsG : ℝ) {st : MSATRState n} (ht : st.terminated = true) :
    msATRStep f M G₀ M₀ θ η γ epsG st = st := by rw [msATRStep_def]; simp [ht]

lemma msATRStep_of_not_terminated_et_true {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {M G₀ M₀ θ η γ epsG : ℝ} {st : MSATRState n} (hnt : st.terminated = false)
    (het : (msRBExec f st.x st.v st.A θ η G₀ M₀ M epsG).2.2.2.2.1 = true) :
    let res := msRBExec f st.x st.v st.A θ η G₀ M₀ M epsG
    msATRStep f M G₀ M₀ θ η γ epsG st =
      ⟨res.1, st.v, st.A, st.k, true, st.oracleCalls + res.2.2.2.2.2⟩ := by
  simp only [msATRStep_def, hnt, Bool.false_eq_true, ↓reduceIte, het]

lemma msATRStep_of_not_terminated_et_false {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {M G₀ M₀ θ η γ epsG : ℝ} {st : MSATRState n} (hnt : st.terminated = false)
    (het : (msRBExec f st.x st.v st.A θ η G₀ M₀ M epsG).2.2.2.2.1 = false) :
    let res := msRBExec f st.x st.v st.A θ η G₀ M₀ M epsG
    let a := msAlpha st.A res.2.1
    msATRStep f M G₀ M₀ θ η γ epsG st =
      ⟨res.1, st.v - (γ * a) • ∇ f res.1, st.A + a, st.k + 1, false,
        st.oracleCalls + res.2.2.2.2.2⟩ := by
  simp only [msATRStep_def, hnt, Bool.false_eq_true, ↓reduceIte, het]

/-- `k`-iteration runner of Algorithm 3 initialized at `msATRInit x₀`. -/
noncomputable def msATRRun (f : EuclideanSpace ℝ (Fin n) → ℝ) (M G₀ M₀ θ η γ epsG : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → MSATRState n
  | 0 => msATRInit x₀
  | k + 1 => msATRStep f M G₀ M₀ θ η γ epsG (msATRRun f M G₀ M₀ θ η γ epsG x₀ k)

@[simp, grind =] lemma msATRRun_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (M G₀ M₀ θ η γ epsG : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    msATRRun f M G₀ M₀ θ η γ epsG x₀ 0 = msATRInit x₀ := rfl
@[simp, grind =] lemma msATRRun_succ (f : EuclideanSpace ℝ (Fin n) → ℝ) (M G₀ M₀ θ η γ epsG : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    msATRRun f M G₀ M₀ θ η γ epsG x₀ (k + 1) =
      msATRStep f M G₀ M₀ θ η γ epsG (msATRRun f M G₀ M₀ θ η γ epsG x₀ k) := rfl

lemma msATRRun_not_terminated_prev {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {M G₀ M₀ θ η γ epsG : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hnt : (msATRRun f M G₀ M₀ θ η γ epsG x₀ (k + 1)).terminated = false) :
    (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).terminated = false := by
  by_contra ht
  have htrue : (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).terminated = true :=
    Bool.eq_true_of_not_eq_false ht
  rw [msATRRun_succ, msATRStep_of_terminated _ _ _ _ _ _ _ _ htrue, htrue] at hnt
  simp at hnt

lemma msATRRun_not_terminated_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {M G₀ M₀ θ η γ epsG : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {j k : ℕ} (hjk : j ≤ k)
    (hnt : (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).terminated = false) :
    (msATRRun f M G₀ M₀ θ η γ epsG x₀ j).terminated = false := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact hnt
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact hnt
    · exact ih (Nat.lt_succ_iff.mp hlt) (msATRRun_not_terminated_prev hnt)

lemma msATRRun_A_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ) (M G₀ M₀ θ η γ epsG : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    0 ≤ (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).A := by
  induction k with
  | zero => simp [msATRRun_zero, msATRInit_def]
  | succ k ih =>
    set st := msATRRun f M G₀ M₀ θ η γ epsG x₀ k
    rw [msATRRun_succ]
    by_cases ht : st.terminated = true
    · rw [msATRStep_of_terminated _ _ _ _ _ _ _ _ ht]; exact ih
    · have hnt : st.terminated = false := Bool.eq_false_iff.mpr ht
      by_cases het : (msRBExec f st.x st.v st.A θ η G₀ M₀ M epsG).2.2.2.2.1 = true
      · rw [msATRStep_of_not_terminated_et_true hnt het]; exact ih
      · rw [msATRStep_of_not_terminated_et_false hnt (Bool.eq_false_iff.mpr het)]
        exact add_nonneg ih (msAlpha_nonneg _ _)

lemma msATRRun_k_eq {f : EuclideanSpace ℝ (Fin n) → ℝ} {M G₀ M₀ θ η γ epsG : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hnt : (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).terminated = false) :
    (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).k = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev := msATRRun_not_terminated_prev hnt
    have ihk := ih hprev
    set st := msATRRun f M G₀ M₀ θ η γ epsG x₀ k
    rw [msATRRun_succ] at hnt ⊢
    by_cases het : (msRBExec f st.x st.v st.A θ η G₀ M₀ M epsG).2.2.2.2.1 = true
    · rw [msATRStep_of_not_terminated_et_true hprev het] at hnt
      simp at hnt
    · rw [msATRStep_of_not_terminated_et_false hprev (Bool.eq_false_iff.mpr het)]
      exact congrArg (· + 1) ihk

private lemma msRBRun_earlyTerm_eq_init (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) (A M η θ : ℝ) (k : ℕ) (s : MSRBState n) :
    (msRBRun f x v A M η θ k s).earlyTerm = s.earlyTerm := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [msRBRun_succ]
    set cur := msRBRun f x v A M η θ k s
    by_cases hd : cur.done = true
    · rw [msRBStep_of_done hd]
      exact ih
    · rw [msRBStep_def, Bool.eq_false_iff.mpr hd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> exact ih

lemma msRBExec_earlyTerm_true {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    {x v : EuclideanSpace ℝ (Fin n)} {A θ η G₀ M₀ epsG : ℝ}
    (hθ : 1 < θ) (heps : 0 < epsG)
    (het : (msRBExec f x v A θ η G₀ M₀ M epsG).2.2.2.2.1 = true) :
    IsEpsStatSol f epsG (msRBExec f x v A θ η G₀ M₀ M epsG).1 ∧
      (msRBExec f x v A θ η G₀ M₀ M epsG).2.2.2.2.2 = 1 := by
  set init := msRBInit f x v A M G₀ η θ epsG
  have hinit_et : init.earlyTerm = true := by
    rw [msRBExec_def] at het
    dsimp only at het
    rwa [msRBRun_earlyTerm_eq_init] at het
  set σMin := msSigmaMin M epsG θ
  set p := trPlusPair f (msY x v A σMin) σMin (σMin / M)
  have hlam : p.2 ≤ (θ - 1) * σMin := by
    by_contra hnot
    have hinit_f : init.earlyTerm = false := by
      dsimp only [init]; rw [msRBInit_def]; dsimp only
      split_ifs with h <;> [exact absurd h hnot; rfl]
    rw [hinit_f] at hinit_et; simp at hinit_et
  have hinit_eq : init = ⟨σMin, msSigmaMax M G₀ η, σMin, p.1, p.2, true, true, 1⟩ := by
    dsimp only [init]; rw [msRBInit_def]; dsimp only
    split_ifs with h <;> [rfl; exact absurd hlam h]
  have hrun_eq : msRBRun f x v A M η θ (msRBNumSteps θ η G₀ M₀ M epsG) init = init :=
    msRBRun_of_done _ (by rw [hinit_eq])
  rw [msRBExec_def,
    show msRBRun f x v A M η θ (msRBNumSteps θ η G₀ M₀ M epsG) init = init from hrun_eq, hinit_eq]
  have hσMin_pos := msSigmaMin_pos hf.M_pos heps hθ
  have hKKT := trPlusPair_isTRPlusKKT hf_conv hf.contDiff (msY x v A σMin) hσMin_pos.le
    (Or.inl (div_pos hσMin_pos hf.M_pos))
  exact ⟨lem_early_termination_ms hf x v hθ heps hKKT hlam, rfl⟩

/-- Whenever `msATRRun` has `terminated = true`, its iterate `st.x` is an `epsG`-stationary
solution (`IsEpsStatSol f epsG st.x`). -/
theorem msATRRun_terminated_stat {f : EuclideanSpace ℝ (Fin n) → ℝ} {M G₀ M₀ θ η γ epsG : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    (hθ : 1 < θ) (heps : 0 < epsG) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ k : ℕ, (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).terminated = true →
      IsEpsStatSol f epsG (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).x := by
  intro k
  induction k with
  | zero => intro h; simp [msATRRun_zero, msATRInit_def] at h
  | succ k ih =>
    intro ht
    by_cases hprev : (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).terminated = true
    · rw [msATRRun_succ, msATRStep_of_terminated _ _ _ _ _ _ _ _ hprev]
      exact ih hprev
    · have hprev_f : (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).terminated = false :=
        Bool.eq_false_iff.mpr hprev
      set st := msATRRun f M G₀ M₀ θ η γ epsG x₀ k
      set res := msRBExec f st.x st.v st.A θ η G₀ M₀ M epsG
      have het : res.2.2.2.2.1 = true := by
        by_contra het_f
        have het_false : res.2.2.2.2.1 = false := Bool.eq_false_iff.mpr het_f
        rw [msATRRun_succ, msATRStep_of_not_terminated_et_false hprev_f het_false] at ht
        simp at ht
      have hx_eq : (msATRRun f M G₀ M₀ θ η γ epsG x₀ (k + 1)).x = res.1 := by
        rw [msATRRun_succ, msATRStep_of_not_terminated_et_true hprev_f het]
      rw [hx_eq]
      exact (msRBExec_earlyTerm_true hf hf_conv hθ heps het).1

end AlgorithmThree

/-! ### Section 2: Estimating Inequality (`lem.ms estimate`) and Weight Growth (`lem.growth of Ak`)
-/

section EstimatingAndGrowth

variable {n : ℕ}

private lemma convexOn_first_order_aux {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f) (x y : EuclideanSpace ℝ (Fin n)) :
    f x + ⟪∇ f x, y - x⟫_ℝ ≤ f y := by
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (x + s • (y - x)))
      ⟪∇ f (x + t • (y - x)), y - x⟫_ℝ t := fun t ↦ by
    have hl : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hg : HasFDerivAt f (innerSL ℝ (∇ f (x + t • (y - x)))) (x + t • (y - x)) :=
      hasGradientAt_iff_hasFDerivAt.mp
        (hf_cd.differentiable (by decide) (x + t • (y - x))).hasGradientAt
    simpa [Function.comp_def, innerSL_apply_apply] using hg.comp_hasDerivAt t hl
  have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ * (f (x + t • (y - x)) - f x) ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hc := hf_conv.2 (Set.mem_univ x) (Set.mem_univ y)
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hpt : (1 - t) • x + t • y = x + t • (y - x) := by module
    rw [hpt, smul_eq_mul, smul_eq_mul] at hc
    rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ ht.1]
    linarith
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • (y - x)) - f x))
      (𝓝[>] 0) (𝓝 ⟪∇ f x, y - x⟫_ℝ) := by
    have hs := (hline 0).tendsto_slope_zero_right
    simpa [slope_def_field, div_eq_inv_mul] using hs
  linarith [le_of_tendsto htend hslope]

/-- **Single-step estimating inequality** of Algorithm 3:
under `HasLipschitzHessian f M`, `ConvexOn ℝ Set.univ f`, `0 ≤ A`, `0 < σ`, `0 < γ ≤ 1 / θ`, and
`IsTRPlusKKT f (msY x v A σ) σ (σ / M) d lam` with `lam ≤ (θ - 1) * σ`, letting
`xNext = msY x v A σ + d`, `a = msAlpha A σ`, `vNext = v - (γ * a) • ∇ f xNext`, and
`ANext = A + a`, we obtain both the `σ ‖d‖^2` and `M ‖d‖^3` dissipative progress bounds. -/
theorem lem_ms_estimate_step {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    {x v xStar : EuclideanSpace ℝ (Fin n)} {A σ θ γ : ℝ}
    (hA : 0 ≤ A) (hσ : 0 < σ) (hγ : 0 < γ) (hγθ : γ ≤ 1 / θ)
    {d : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hKKT : IsTRPlusKKT f (msY x v A σ) σ (σ / M) d lam)
    (hlam : lam ≤ (θ - 1) * σ) :
    let y := msY x v A σ
    let xNext := y + d
    let a := msAlpha A σ
    let vNext := v - (γ * a) • ∇ f xNext
    let ANext := A + a
    (1 / 2 : ℝ) * ‖vNext - xStar‖ ^ 2 + γ * ANext * (f xNext - f xStar) +
        (3 / 8 : ℝ) * γ * ANext * σ * ‖d‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖v - xStar‖ ^ 2 + γ * A * (f x - f xStar) ∧
    (1 / 2 : ℝ) * ‖vNext - xStar‖ ^ 2 + γ * ANext * (f xNext - f xStar) +
        (3 / 8 : ℝ) * γ * M * ANext * ‖d‖ ^ 3 ≤
      (1 / 2 : ℝ) * ‖v - xStar‖ ^ 2 + γ * A * (f x - f xStar) := by
  intro y xNext a vNext ANext
  have hM := hf.M_pos
  have ha_pos : 0 < a := msAlpha_pos A hσ
  have hANext_pos : 0 < ANext := add_pos_of_nonneg_of_pos hA ha_pos
  have hθ_pos : 0 < θ := by
    by_contra hle; push Not at hle
    have h1 : 1 / θ ≤ 0 := one_div_nonpos.mpr hle
    linarith
  have hμ_lo : M * ‖d‖ ≤ σ := by
    have := mul_le_mul_of_nonneg_left hKKT.norm_le hM.le
    rwa [mul_div_cancel₀ _ hM.ne'] at this
  have hμ_ge : M * ‖d‖ ≤ σ + lam := hμ_lo.trans (by linarith [hKKT.lam_nonneg])
  have hμ_hi : σ + lam ≤ θ * σ := by linarith
  have hμ_pos : 0 < σ + lam := add_pos_of_pos_of_nonneg hσ hKKT.lam_nonneg
  have hinner_ge := inner_grad_neg_step_ge hf hKKT.stationarity_add hμ_ge
  have hy_comb := msY_eq_convex_comb x v hA hσ
  have hANext_y : ANext • y = A • x + a • v := by
    calc ANext • y = (A + a) • ((A / (A + a)) • x + (a / (A + a)) • v) := by rw [← hy_comb]
      _ = ((A + a) * (A / (A + a))) • x + ((A + a) * (a / (A + a))) • v := by
          rw [smul_add, smul_smul, smul_smul]
      _ = A • x + a • v := by
          rw [mul_div_cancel₀ _ hANext_pos.ne', mul_div_cancel₀ _ hANext_pos.ne']
  have ha_vx : a • (v - xStar) =
      ANext • (y - xNext) + A • (xNext - x) + a • (xNext - xStar) := by
    have h1 : a • (v - xStar) = ANext • y - A • x - a • xStar := by
      rw [hANext_y]; module
    rw [h1, smul_sub, smul_sub, smul_sub, show ANext = A + a from rfl]; module
  have hsub_eq : vNext - xStar = (v - xStar) - (γ * a) • ∇ f xNext := by
    dsimp only [vNext]; abel
  have hnorm_sq : ‖vNext - xStar‖ ^ 2 =
      ‖v - xStar‖ ^ 2 + γ ^ 2 * a ^ 2 * ‖∇ f xNext‖ ^ 2 -
        2 * γ * ⟪∇ f xNext, a • (v - xStar)⟫_ℝ := by
    have hin : ⟪v - xStar, (γ * a) • ∇ f xNext⟫_ℝ = γ * ⟪∇ f xNext, a • (v - xStar)⟫_ℝ := by
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm (v - xStar)]; ring
    rw [hsub_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (mul_nonneg hγ.le ha_pos.le),
      mul_pow, hin]
    ring
  have hconv_x := convexOn_first_order_aux hf_conv hf.contDiff xNext x
  have hconv_star := convexOn_first_order_aux hf_conv hf.contDiff xNext xStar
  have hinner_vx : ⟪∇ f xNext, a • (v - xStar)⟫_ℝ =
      ANext * ⟪∇ f xNext, y - xNext⟫_ℝ + A * ⟪∇ f xNext, xNext - x⟫_ℝ +
        a * ⟪∇ f xNext, xNext - xStar⟫_ℝ := by
    rw [ha_vx, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right]
  have hneg_in : ⟪∇ f xNext, xNext - x⟫_ℝ = -⟪∇ f xNext, x - xNext⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  have hneg_star : ⟪∇ f xNext, xNext - xStar⟫_ℝ = -⟪∇ f xNext, xStar - xNext⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  have hconv_comb : A * (f xNext - f x) + a * (f xNext - f xStar) ≤
      A * ⟪∇ f xNext, xNext - x⟫_ℝ + a * ⟪∇ f xNext, xNext - xStar⟫_ℝ := by
    have h1 := mul_le_mul_of_nonneg_left hconv_x hA
    have h2 := mul_le_mul_of_nonneg_left hconv_star ha_pos.le
    rw [hneg_in, hneg_star]; linarith
  have hyd : y - xNext = -d := by dsimp only [xNext]; abel
  have hinner_d : ‖∇ f xNext‖ ^ 2 / (2 * (σ + lam)) + (3 / 8 : ℝ) * (σ + lam) * ‖d‖ ^ 2 ≤
      ⟪∇ f xNext, y - xNext⟫_ℝ := by
    simpa [xNext, hyd] using hinner_ge
  have hANext_sq : σ * a ^ 2 = ANext := mul_msAlpha_sq hA hσ
  have hcoef_g : γ ^ 2 * a ^ 2 - γ * ANext / (σ + lam) ≤ 0 := by
    have h1 : γ * ANext / (θ * σ) ≤ γ * ANext / (σ + lam) :=
      div_le_div_of_nonneg_left (by positivity) hμ_pos hμ_hi
    have h2 : γ ^ 2 * a ^ 2 ≤ γ * ANext / (θ * σ) := by
      have hmul := mul_le_mul_of_nonneg_left hγθ hγ.le
      calc γ ^ 2 * a ^ 2 = γ * γ * a ^ 2 := by ring
        _ ≤ γ * (1 / θ) * a ^ 2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg a)
        _ = γ * (σ * a ^ 2) / (θ * σ) := by field_simp [hθ_pos.ne', hσ.ne']
        _ = γ * ANext / (θ * σ) := by rw [hANext_sq]
    linarith
  have hquad_d : (3 / 4 : ℝ) * γ * ANext * σ * ‖d‖ ^ 2 ≤
      (3 / 4 : ℝ) * γ * ANext * (σ + lam) * ‖d‖ ^ 2 := by
    have h1 : σ ≤ σ + lam := by linarith [hKKT.lam_nonneg]
    have hnn : 0 ≤ (3 / 4 : ℝ) * γ * ANext * ‖d‖ ^ 2 := by positivity
    nlinarith
  have hmain2 : ‖vNext - xStar‖ ^ 2 + 2 * γ * ANext * (f xNext - f xStar) +
      (3 / 4 : ℝ) * γ * ANext * σ * ‖d‖ ^ 2 ≤
      ‖v - xStar‖ ^ 2 + 2 * γ * A * (f x - f xStar) := by
    have h1 : 2 * γ * ANext * ⟪∇ f xNext, y - xNext⟫_ℝ ≥
        (γ * ANext / (σ + lam)) * ‖∇ f xNext‖ ^ 2 +
          (3 / 4 : ℝ) * γ * ANext * (σ + lam) * ‖d‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hinner_d (by positivity : 0 ≤ 2 * γ * ANext)
      refine hm.trans_eq' ?_
      field_simp [hμ_pos.ne']; ring
    have h2 : γ ^ 2 * a ^ 2 * ‖∇ f xNext‖ ^ 2 -
        (γ * ANext / (σ + lam)) * ‖∇ f xNext‖ ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg ‖∇ f xNext‖]
    have h3 : 2 * γ * (A * (f xNext - f x) + a * (f xNext - f xStar)) ≤
        2 * γ * (A * ⟪∇ f xNext, xNext - x⟫_ℝ + a * ⟪∇ f xNext, xNext - xStar⟫_ℝ) :=
      mul_le_mul_of_nonneg_left hconv_comb (by positivity)
    rw [hnorm_sq, hinner_vx]
    have heqA : ANext * (f xNext - f xStar) - A * (f x - f xStar) =
        A * (f xNext - f x) + a * (f xNext - f xStar) := by
      dsimp only [ANext]; ring
    linarith
  have hfirst : (1 / 2 : ℝ) * ‖vNext - xStar‖ ^ 2 + γ * ANext * (f xNext - f xStar) +
      (3 / 8 : ℝ) * γ * ANext * σ * ‖d‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖v - xStar‖ ^ 2 + γ * A * (f x - f xStar) := by linarith
  have hcube : (3 / 8 : ℝ) * γ * M * ANext * ‖d‖ ^ 3 ≤
      (3 / 8 : ℝ) * γ * ANext * σ * ‖d‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hμ_lo
      (by positivity : 0 ≤ (3 / 8 : ℝ) * γ * ANext * ‖d‖ ^ 2)
    calc (3 / 8 : ℝ) * γ * M * ANext * ‖d‖ ^ 3
        = (3 / 8 : ℝ) * γ * ANext * ‖d‖ ^ 2 * (M * ‖d‖) := by ring
      _ ≤ (3 / 8 : ℝ) * γ * ANext * ‖d‖ ^ 2 * σ := h1
      _ = (3 / 8 : ℝ) * γ * ANext * σ * ‖d‖ ^ 2 := by ring
  exact ⟨hfirst, by linarith⟩

/-- **Multi-step estimating inequality**: across `k` non-terminated iterations of `msATRRun`
satisfying `\eqref{eq.relation lambda sigma}`, `γ A_k (f x_k - f xStar) + (1 / 2) ‖v_k - xStar‖^2 +
(3 γ M / 8) ∑_{i < k} A_{i+1} ‖d_i‖^3 ≤ (1 / 2) ‖x₀ - xStar‖^2` and the quadratic term
`(3 γ / 8) ∑_{i < k} A_{i+1} σ_i ‖d_i‖^2` obeys the same bound. -/
theorem lem_ms_estimate {f : EuclideanSpace ℝ (Fin n) → ℝ} {M G₀ M₀ θ η γ epsG : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    {xStar x₀ : EuclideanSpace ℝ (Fin n)} (hsolv : IsSolvable f xStar)
    (hγ : 0 < γ) (hγθ : γ ≤ 1 / θ) (k : ℕ)
    (hnt : (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).terminated = false)
    (hsteps : ∀ i < k,
      let st := msATRRun f M G₀ M₀ θ η γ epsG x₀ i
      let res := msRBExec f st.x st.v st.A θ η G₀ M₀ M epsG
      res.2.2.2.2.1 = false ∧ 0 < res.2.1 ∧
        IsTRPlusKKT f (msY st.x st.v st.A res.2.1) res.2.1 (res.2.1 / M) res.2.2.1 res.2.2.2.1 ∧
        res.2.2.2.1 ≤ (θ - 1) * res.2.1) :
    let st := msATRRun f M G₀ M₀ θ η γ epsG x₀ k
    let σSeq := fun i ↦
      (msRBExec f (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).x
        (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).v
        (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).A θ η G₀ M₀ M epsG).2.1
    let dSeq := fun i ↦
      (msRBExec f (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).x
        (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).v
        (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).A θ η G₀ M₀ M epsG).2.2.1
    let ASeq := fun i ↦ (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).A
    γ * st.A * (f st.x - f xStar) + (1 / 2 : ℝ) * ‖st.v - xStar‖ ^ 2 +
        (3 * γ * M / 8 : ℝ) * ∑ i ∈ Finset.range k, ASeq (i + 1) * ‖dSeq i‖ ^ 3 ≤
      (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 ∧
    γ * st.A * (f st.x - f xStar) + (1 / 2 : ℝ) * ‖st.v - xStar‖ ^ 2 +
        (3 * γ / 8 : ℝ) * ∑ i ∈ Finset.range k, ASeq (i + 1) * σSeq i * ‖dSeq i‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 ∧
    ‖st.v - xStar‖ ≤ ‖x₀ - xStar‖ := by
  have hM := hf.M_pos
  have hmain : ∀ m ≤ k,
      let st := msATRRun f M G₀ M₀ θ η γ epsG x₀ m
      let σSeq := fun i ↦
        (msRBExec f (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).x
          (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).v
          (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).A θ η G₀ M₀ M epsG).2.1
      let dSeq := fun i ↦
        (msRBExec f (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).x
          (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).v
          (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).A θ η G₀ M₀ M epsG).2.2.1
      let ASeq := fun i ↦ (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).A
      γ * st.A * (f st.x - f xStar) + (1 / 2 : ℝ) * ‖st.v - xStar‖ ^ 2 +
          (3 * γ * M / 8 : ℝ) * ∑ i ∈ Finset.range m, ASeq (i + 1) * ‖dSeq i‖ ^ 3 ≤
        (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 ∧
      γ * st.A * (f st.x - f xStar) + (1 / 2 : ℝ) * ‖st.v - xStar‖ ^ 2 +
          (3 * γ / 8 : ℝ) * ∑ i ∈ Finset.range m, ASeq (i + 1) * σSeq i * ‖dSeq i‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 := by
    intro m hm
    induction m with
    | zero =>
      simp [msATRRun_zero, msATRInit_def]
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hm)
      have hm_nt := msATRRun_not_terminated_le (Nat.le_of_succ_le hm) hnt
      obtain ⟨het, hσ, hKKT, hlam⟩ := hsteps m hm
      set st := msATRRun f M G₀ M₀ θ η γ epsG x₀ m
      set res := msRBExec f st.x st.v st.A θ η G₀ M₀ M epsG
      have hres1 : res.1 = msY st.x st.v st.A res.2.1 + res.2.2.1 := by
        dsimp only [res]; rw [msRBExec_def]
      have hA_nn := msATRRun_A_nonneg f M G₀ M₀ θ η γ epsG x₀ m
      have hstep_res := lem_ms_estimate_step hf hf_conv (x := st.x) (v := st.v) (xStar := xStar)
        hA_nn hσ hγ hγθ hKKT hlam
      have hsucc : msATRRun f M G₀ M₀ θ η γ epsG x₀ (m + 1) =
          ⟨res.1, st.v - (γ * msAlpha st.A res.2.1) • ∇ f res.1, st.A + msAlpha st.A res.2.1,
            st.k + 1, false, st.oracleCalls + res.2.2.2.2.2⟩ := by
        rw [msATRRun_succ, msATRStep_of_not_terminated_et_false hm_nt het]
      have hs1 := hstep_res.1
      have hs2 := hstep_res.2
      rw [← hres1] at hs1 hs2
      dsimp only
      rw [Finset.sum_range_succ, mul_add, Finset.sum_range_succ, mul_add]
      have hA_succ :
          (msATRRun f M G₀ M₀ θ η γ epsG x₀ (m + 1)).A = st.A + msAlpha st.A res.2.1 := by
        rw [hsucc]
      have hx_succ : (msATRRun f M G₀ M₀ θ η γ epsG x₀ (m + 1)).x = res.1 := by rw [hsucc]
      have hv_succ : (msATRRun f M G₀ M₀ θ η γ epsG x₀ (m + 1)).v =
          st.v - (γ * msAlpha st.A res.2.1) • ∇ f res.1 := by rw [hsucc]
      rw [hA_succ, hx_succ, hv_succ]
      refine ⟨?_, ?_⟩
      · have heq : (3 * γ * M / 8 : ℝ) * ((st.A + msAlpha st.A res.2.1) * ‖res.2.2.1‖ ^ 3) =
            (3 / 8 : ℝ) * γ * M * (st.A + msAlpha st.A res.2.1) * ‖res.2.2.1‖ ^ 3 := by ring
        linarith
      · have heq : (3 * γ / 8 : ℝ) *
              ((st.A + msAlpha st.A res.2.1) * res.2.1 * ‖res.2.2.1‖ ^ 2) =
            (3 / 8 : ℝ) * γ * (st.A + msAlpha st.A res.2.1) * res.2.1 * ‖res.2.2.1‖ ^ 2 := by ring
        linarith
  obtain ⟨h1, h2⟩ := hmain k le_rfl
  refine ⟨h1, h2, ?_⟩
  set st := msATRRun f M G₀ M₀ θ η γ epsG x₀ k
  have hf_nn : 0 ≤ f st.x - f xStar := sub_nonneg.mpr (hsolv.le st.x)
  have hA_nn := msATRRun_A_nonneg f M G₀ M₀ θ η γ epsG x₀ k
  have hterm1 : 0 ≤ γ * st.A * (f st.x - f xStar) := mul_nonneg (mul_nonneg hγ.le hA_nn) hf_nn
  have hterm3 : 0 ≤ (3 * γ * M / 8 : ℝ) * ∑ i ∈ Finset.range k,
      (msATRRun f M G₀ M₀ θ η γ epsG x₀ (i + 1)).A *
        ‖(msRBExec f (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).x
          (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).v
          (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).A θ η G₀ M₀ M epsG).2.2.1‖ ^ 3 := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact mul_nonneg (msATRRun_A_nonneg _ _ _ _ _ _ _ _ _ (i + 1)) (by positivity)
  nlinarith [norm_nonneg (st.v - xStar), norm_nonneg (x₀ - xStar)]

private lemma ms_sqrt_A_sub_ge {A_i A_next σ_i : ℝ}
    (hAi : 0 ≤ A_i) (hσ : 0 < σ_i) (hstep : A_next = A_i + msAlpha A_i σ_i) :
    1 / (2 * Real.sqrt σ_i) ≤ Real.sqrt A_next - Real.sqrt A_i := by
  have hle := le_msAlpha hAi hσ
  have h4 : 1 / (4 * σ_i) ≤ 1 / (2 * σ_i) := by
    have : 2 * σ_i ≤ 4 * σ_i := by linarith
    exact one_div_le_one_div_of_le (by positivity) this
  have hs_pos : 0 < Real.sqrt σ_i := Real.sqrt_pos.mpr hσ
  have hsq : (Real.sqrt A_i + 1 / (2 * Real.sqrt σ_i)) ^ 2 =
      A_i + 1 / (4 * σ_i) + Real.sqrt (A_i / σ_i) := by
    rw [add_sq, Real.sq_sqrt hAi, div_pow, one_pow, mul_pow, Real.sq_sqrt hσ.le,
      Real.sqrt_div hAi]
    field_simp [hs_pos.ne']
    ring
  have hle_sq : (Real.sqrt A_i + 1 / (2 * Real.sqrt σ_i)) ^ 2 ≤ A_next := by
    rw [hsq, hstep]; linarith
  have hsqrt_le : Real.sqrt A_i + 1 / (2 * Real.sqrt σ_i) ≤ Real.sqrt A_next :=
    (Real.le_sqrt_of_sq_le hle_sq).trans_eq rfl
  linarith

private lemma ms_Ak_helper_one {A : ℕ → ℝ} {σ : ℕ → ℝ} {d : ℕ → EuclideanSpace ℝ (Fin n)}
    {k : ℕ} {η M : ℝ} (hM : 0 < M) (hη : 0 < η)
    (hA0 : A 0 = 0) (hA_succ : ∀ i < k, A (i + 1) = A i + msAlpha (A i) (σ i))
    (hσ_pos : ∀ i < k, 0 < σ i) (hnorm_lo : ∀ i < k, (η / M) * σ i ≤ ‖d i‖) :
    ∀ m ≤ k, 0 ≤ A m ∧
      (η / (4 * M)) * (∑ i ∈ Finset.range m, 1 / Real.sqrt ‖d i‖) ^ 2 ≤ A m := by
  intro m hm
  have hA_nn : ∀ j ≤ k, 0 ≤ A j := fun j hj ↦ by
    induction j with
    | zero => rw [hA0]
    | succ j ih =>
      rw [hA_succ j hj]
      exact add_nonneg (ih (Nat.le_of_succ_le hj)) (msAlpha_nonneg _ _)
  refine ⟨hA_nn m hm, ?_⟩
  have htele : (1 / 2 : ℝ) * ∑ i ∈ Finset.range m, 1 / Real.sqrt (σ i) ≤ Real.sqrt (A m) := by
    have hsum : ∑ i ∈ Finset.range m, (1 / (2 * Real.sqrt (σ i))) ≤
        ∑ i ∈ Finset.range m, (Real.sqrt (A (i + 1)) - Real.sqrt (A i)) :=
      Finset.sum_le_sum fun i hi ↦ by
        have hik : i < k := lt_of_lt_of_le (Finset.mem_range.mp hi) hm
        exact ms_sqrt_A_sub_ge (hA_nn i hik.le) (hσ_pos i hik) (hA_succ i hik)
    rw [Finset.sum_range_sub (fun i ↦ Real.sqrt (A i)) m, hA0, Real.sqrt_zero, sub_zero] at hsum
    refine le_trans ?_ hsum
    rw [Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hinv_le : ∑ i ∈ Finset.range m, Real.sqrt (η / M) * (1 / Real.sqrt ‖d i‖) ≤
      ∑ i ∈ Finset.range m, 1 / Real.sqrt (σ i) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i < k := lt_of_lt_of_le (Finset.mem_range.mp hi) hm
    have hσi := hσ_pos i hik
    have hdi := hnorm_lo i hik
    have hdi_pos : 0 < ‖d i‖ := lt_of_lt_of_le (by positivity) hdi
    have hfrac : (η / M) / ‖d i‖ ≤ 1 / σ i := by
      rw [div_le_div_iff₀ hdi_pos hσi]; nlinarith
    have hsqrt_le := Real.sqrt_le_sqrt hfrac
    rw [Real.sqrt_div (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt_le
    linarith [show Real.sqrt (η / M) * (1 / Real.sqrt ‖d i‖) =
      Real.sqrt (η / M) / Real.sqrt ‖d i‖ by ring]
  rw [← Finset.mul_sum] at hinv_le
  have hcomb : (1 / 2 : ℝ) * Real.sqrt (η / M) * ∑ i ∈ Finset.range m, 1 / Real.sqrt ‖d i‖ ≤
      Real.sqrt (A m) := by
    calc (1 / 2 : ℝ) * Real.sqrt (η / M) * ∑ i ∈ Finset.range m, 1 / Real.sqrt ‖d i‖
        = (1 / 2 : ℝ) * (Real.sqrt (η / M) * ∑ i ∈ Finset.range m, 1 / Real.sqrt ‖d i‖) := by
          ring
      _ ≤ (1 / 2 : ℝ) * ∑ i ∈ Finset.range m, 1 / Real.sqrt (σ i) := by gcongr
      _ ≤ Real.sqrt (A m) := htele
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range m, 1 / Real.sqrt ‖d i‖ :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  have hsq := sq_le_sq'
    (by linarith [Real.sqrt_nonneg (A m),
      show (0 : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt (η / M) *
        ∑ i ∈ Finset.range m, 1 / Real.sqrt ‖d i‖ by positivity])
    hcomb
  rw [Real.sq_sqrt (hA_nn m hm), mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
  linarith [show ((1 / 2 : ℝ) ^ 2 * (η / M)) * (∑ i ∈ Finset.range m, 1 / Real.sqrt ‖d i‖) ^ 2 =
    (η / (4 * M)) * (∑ i ∈ Finset.range m, 1 / Real.sqrt ‖d i‖) ^ 2 by ring]

private lemma ms_Ak_helper_two {A : ℕ → ℝ} {σ : ℕ → ℝ} {d : ℕ → EuclideanSpace ℝ (Fin n)}
    {k : ℕ} {η M γ D₀ : ℝ} (hM : 0 < M) (hη : 0 < η) (hγ : 0 < γ) (hD₀ : 0 < D₀)
    (hA0 : A 0 = 0) (hA_succ : ∀ i < k, A (i + 1) = A i + msAlpha (A i) (σ i))
    (hσ_pos : ∀ i < k, 0 < σ i) (hnorm_lo : ∀ i < k, (η / M) * σ i ≤ ‖d i‖)
    (hB : (3 * γ * M / 8 : ℝ) * ∑ i ∈ Finset.range k, A (i + 1) * ‖d i‖ ^ 3 ≤
      (1 / 2 : ℝ) * D₀ ^ 2) :
    let ω := (η / (4 * M)) * (3 * γ * M / (4 * D₀ ^ 2)) ^ ((1 : ℝ) / 3)
    ∀ m, 1 ≤ m → m ≤ k →
      0 < A m ∧
      ω * (∑ i ∈ Finset.range m, (A (i + 1)) ^ ((1 : ℝ) / 7)) ^ ((7 : ℝ) / 3) ≤ A m := by
  intro ω m hm1 hmk
  have hhelper1 := ms_Ak_helper_one hM hη hA0 hA_succ hσ_pos hnorm_lo
  have hA_pos_range : ∀ i < k, 0 < A (i + 1) := fun i hi ↦ by
    rw [hA_succ i hi]
    exact add_pos_of_nonneg_of_pos (hhelper1 i hi.le).1 (msAlpha_pos _ (hσ_pos i hi))
  have hAm_pos : 0 < A m := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm1
    exact hA_pos_range m' hmk
  refine ⟨hAm_pos, ?_⟩
  let D : ℝ := 4 / (3 * γ * M) * D₀ ^ 2
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  let Z : ℝ := ∑ i ∈ Finset.range m, 1 / Real.sqrt ‖d i‖
  let W : ℝ := ∑ i ∈ Finset.range m, A (i + 1) * ‖d i‖ ^ 3
  have hz_pos : ∀ i ∈ Finset.range m, 0 < 1 / Real.sqrt ‖d i‖ := fun i hi ↦ by
    have hik : i < k := lt_of_lt_of_le (Finset.mem_range.mp hi) hmk
    have hdi : 0 < ‖d i‖ := lt_of_lt_of_le (mul_pos (div_pos hη hM) (hσ_pos i hik))
      (hnorm_lo i hik)
    positivity
  have hw_pos : ∀ i ∈ Finset.range m, 0 < A (i + 1) * ‖d i‖ ^ 3 := fun i hi ↦ by
    have hik : i < k := lt_of_lt_of_le (Finset.mem_range.mp hi) hmk
    have hdi : 0 < ‖d i‖ := lt_of_lt_of_le (mul_pos (div_pos hη hM) (hσ_pos i hik))
      (hnorm_lo i hik)
    exact mul_pos (hA_pos_range i hik) (pow_pos hdi 3)
  have hZ_pos : 0 < Z := Finset.sum_pos hz_pos ⟨0, Finset.mem_range.mpr hm1⟩
  have hW_pos : 0 < W := Finset.sum_pos hw_pos ⟨0, Finset.mem_range.mpr hm1⟩
  have hW_le_D : W ≤ D := by
    have hsub : W ≤ ∑ i ∈ Finset.range k, A (i + 1) * ‖d i‖ ^ 3 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmk) fun i hi _ ↦ by
        have hik := Finset.mem_range.mp hi
        exact mul_nonneg (hA_pos_range i hik).le (by positivity)
    have hsum_D : ∑ i ∈ Finset.range k, A (i + 1) * ‖d i‖ ^ 3 ≤ D := by
      have hmul := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 8 / (3 * γ * M))
      calc ∑ i ∈ Finset.range k, A (i + 1) * ‖d i‖ ^ 3
          = (8 / (3 * γ * M)) * ((3 * γ * M / 8 : ℝ) *
              ∑ i ∈ Finset.range k, A (i + 1) * ‖d i‖ ^ 3) := by
            field_simp [hγ.ne', hM.ne']
        _ ≤ (8 / (3 * γ * M)) * ((1 / 2 : ℝ) * D₀ ^ 2) := hmul
        _ = D := by dsimp only [D]; ring
    exact hsub.trans hsum_D
  have hterm_le : ∀ i ∈ Finset.range m,
      (A (i + 1)) ^ ((1 : ℝ) / 7) / (Z ^ ((6 : ℝ) / 7) * W ^ ((1 : ℝ) / 7)) ≤
        (6 / 7 : ℝ) * ((1 / Real.sqrt ‖d i‖) / Z) +
          (1 / 7 : ℝ) * ((A (i + 1) * ‖d i‖ ^ 3) / W) := fun i hi ↦ by
    have hik : i < k := lt_of_lt_of_le (Finset.mem_range.mp hi) hmk
    have hzi := hz_pos i hi
    have hwi := hw_pos i hi
    have hAi := hA_pos_range i hik
    have hdi : 0 < ‖d i‖ := lt_of_lt_of_le (mul_pos (div_pos hη hM) (hσ_pos i hik))
      (hnorm_lo i hik)
    have ham := Real.geom_mean_le_arith_mean2_weighted (w₁ := 6 / 7) (w₂ := 1 / 7)
      (p₁ := (1 / Real.sqrt ‖d i‖) / Z) (p₂ := (A (i + 1) * ‖d i‖ ^ 3) / W)
      (by norm_num) (by norm_num) (by positivity) (by positivity) (by norm_num)
    refine le_trans (le_of_eq ?_) ham
    rw [Real.div_rpow hzi.le hZ_pos.le, Real.div_rpow hwi.le hW_pos.le]
    have hnum_eq : (1 / Real.sqrt ‖d i‖) ^ ((6 : ℝ) / 7) * (A (i + 1) * ‖d i‖ ^ 3) ^ ((1 : ℝ) / 7) =
        (A (i + 1)) ^ ((1 : ℝ) / 7) := by
      have h1 : (1 / Real.sqrt ‖d i‖) ^ ((6 : ℝ) / 7) = ‖d i‖ ^ (-(3 : ℝ) / 7) := by
        rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hdi.le, ← Real.rpow_mul hdi.le]
        congr 1; ring
      have h2 : (A (i + 1) * ‖d i‖ ^ 3) ^ ((1 : ℝ) / 7) =
          A (i + 1) ^ ((1 : ℝ) / 7) * ‖d i‖ ^ ((3 : ℝ) / 7) := by
        rw [Real.mul_rpow hAi.le (by positivity), ← Real.rpow_natCast ‖d i‖ 3,
          ← Real.rpow_mul hdi.le]
        congr 1; norm_num
      have hexp0 : (3 : ℝ) / 7 + -(3 : ℝ) / 7 = 0 := by norm_num
      rw [h1, h2, mul_comm (‖d i‖ ^ (-(3 : ℝ) / 7)), mul_assoc, ← Real.rpow_add hdi, hexp0,
        Real.rpow_zero, mul_one]
    rw [div_mul_div_comm, hnum_eq]
  have hsum_U : ∑ i ∈ Finset.range m, (A (i + 1)) ^ ((1 : ℝ) / 7) ≤
      Z ^ ((6 : ℝ) / 7) * D ^ ((1 : ℝ) / 7) := by
    have hden_pos : 0 < Z ^ ((6 : ℝ) / 7) * W ^ ((1 : ℝ) / 7) := by positivity
    have hs := Finset.sum_le_sum hterm_le
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_div, ← Finset.sum_div] at hs
    have hsumZ : Z / Z = 1 := div_self hZ_pos.ne'
    have hsumW : W / W = 1 := div_self hW_pos.ne'
    change (∑ i ∈ Finset.range m, A (i + 1) ^ ((1 : ℝ) / 7)) /
        (Z ^ ((6 : ℝ) / 7) * W ^ ((1 : ℝ) / 7)) ≤ (6 / 7 : ℝ) * (Z / Z) + (1 / 7 : ℝ) * (W / W)
      at hs
    rw [hsumZ, hsumW] at hs
    have hle1 : ∑ i ∈ Finset.range m, A (i + 1) ^ ((1 : ℝ) / 7) ≤
        Z ^ ((6 : ℝ) / 7) * W ^ ((1 : ℝ) / 7) := (div_le_one hden_pos).mp (by linarith)
    have hW_rpow : W ^ ((1 : ℝ) / 7) ≤ D ^ ((1 : ℝ) / 7) :=
      Real.rpow_le_rpow hW_pos.le hW_le_D (by norm_num)
    exact hle1.trans (mul_le_mul_of_nonneg_left hW_rpow (by positivity))
  have hU_nn : 0 ≤ ∑ i ∈ Finset.range m, (A (i + 1)) ^ ((1 : ℝ) / 7) :=
    Finset.sum_nonneg fun i hi ↦
      Real.rpow_nonneg (hA_pos_range i (lt_of_lt_of_le (Finset.mem_range.mp hi) hmk)).le _
  have hrpow := Real.rpow_le_rpow hU_nn hsum_U (by norm_num : (0 : ℝ) ≤ (7 : ℝ) / 3)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hZ_pos.le, ← Real.rpow_mul hD_pos.le] at hrpow
  norm_num at hrpow
  have hD_rpow_pos : 0 < D ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hD_pos ((1 : ℝ) / 3)
  have hZ_sq : (∑ i ∈ Finset.range m, (A (i + 1)) ^ ((1 : ℝ) / 7)) ^ ((7 : ℝ) / 3) *
      (3 * γ * M / (4 * D₀ ^ 2)) ^ ((1 : ℝ) / 3) ≤ Z ^ 2 := by
    have hinv_D : (3 * γ * M / (4 * D₀ ^ 2)) ^ ((1 : ℝ) / 3) = (D ^ ((1 : ℝ) / 3))⁻¹ := by
      rw [← Real.inv_rpow hD_pos.le]
      congr 1; dsimp only [D]; field_simp [hγ.ne', hM.ne', hD₀.ne']
    rw [hinv_D, ← div_eq_mul_inv, div_le_iff₀ hD_rpow_pos]
    exact hrpow
  have hmul := mul_le_mul_of_nonneg_left hZ_sq (by positivity : 0 ≤ η / (4 * M))
  refine le_trans (le_of_eq ?_) (hmul.trans (hhelper1 m hmk).2)
  dsimp only [ω]; ring

/-- **Weight growth bound**:
for any sequences `A, σ, d` with `A 0 = 0`, `A (i + 1) = A i + msAlpha (A i) (σ i)`, `0 < σ i`,
`(η / M) * σ i ≤ ‖d i‖`, and `(3 * γ * M / 8) * ∑_{i < k} A (i + 1) * ‖d i‖ ^ 3 ≤ (1 / 2) * D₀ ^ 2`,
for all `k ≥ 1`, `A k ≥ ((η / 4) * (3 * γ / (4 * M ^ 2 * D₀ ^ 2)) ^ (1 / 3)) ^ (3 / 2) *
((2 * k + 1) / 3) ^ (7 / 2)`. -/
theorem lem_growth_of_Ak {A σ : ℕ → ℝ} {d : ℕ → EuclideanSpace ℝ (Fin n)} {k : ℕ}
    {η M γ D₀ : ℝ} (hk : 1 ≤ k) (hη : 0 < η) (hM : 0 < M) (hγ : 0 < γ) (hD₀ : 0 ≤ D₀)
    (hA0 : A 0 = 0) (hA_succ : ∀ i < k, A (i + 1) = A i + msAlpha (A i) (σ i))
    (hσ_pos : ∀ i < k, 0 < σ i) (hnorm_lo : ∀ i < k, (η / M) * σ i ≤ ‖d i‖)
    (hB : (3 * γ * M / 8 : ℝ) * ∑ i ∈ Finset.range k, A (i + 1) * ‖d i‖ ^ 3 ≤
      (1 / 2 : ℝ) * D₀ ^ 2) :
    ((η / 4) * (3 * γ / (4 * M ^ 2 * D₀ ^ 2)) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) *
        ((2 * (k : ℝ) + 1) / 3) ^ ((7 : ℝ) / 2) ≤ A k := by
  have hhelper1 := ms_Ak_helper_one hM hη hA0 hA_succ hσ_pos hnorm_lo
  rcases eq_or_lt_of_le hD₀ with rfl | hD₀_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, div_zero,
      Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0),
      Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0), zero_mul]
    exact (hhelper1 k le_rfl).1
  obtain hhelper2 := ms_Ak_helper_two hM hη hγ hD₀_pos hA0 hA_succ hσ_pos hnorm_lo hB
  let ω : ℝ := (η / (4 * M)) * (3 * γ * M / (4 * D₀ ^ 2)) ^ ((1 : ℝ) / 3)
  have hω_pos : 0 < ω := by dsimp only [ω]; positivity
  let C : ℕ → ℝ := fun m ↦ (∑ i ∈ Finset.range m, (A (i + 1)) ^ ((1 : ℝ) / 7)) ^ ((2 : ℝ) / 3)
  have hC_pos : ∀ m, 1 ≤ m → m ≤ k → 0 < C m := fun m hm1 hmk ↦ by
    dsimp only [C]
    have hpos := Finset.sum_pos (fun i hi ↦ by
      have hik : i < k := lt_of_lt_of_le (Finset.mem_range.mp hi) hmk
      have hAi : 0 < A (i + 1) := by
        rw [hA_succ i hik]
        exact add_pos_of_nonneg_of_pos (hhelper1 i hik.le).1 (msAlpha_pos _ (hσ_pos i hik))
      exact Real.rpow_pos_of_pos hAi ((1 : ℝ) / 7)) ⟨0, Finset.mem_range.mpr hm1⟩
    exact Real.rpow_pos_of_pos hpos ((2 : ℝ) / 3)
  have hU_eq : ∀ m ≤ k, (∑ i ∈ Finset.range m, (A (i + 1)) ^ ((1 : ℝ) / 7)) = C m ^ ((3 : ℝ) / 2) :=
    fun m hm ↦ by
      have hnn : 0 ≤ ∑ i ∈ Finset.range m, (A (i + 1)) ^ ((1 : ℝ) / 7) :=
        Finset.sum_nonneg fun i hi ↦
          Real.rpow_nonneg (hhelper1 (i + 1) (lt_of_lt_of_le (Finset.mem_range.mp hi) hm)).1 _
      dsimp only [C]; rw [← Real.rpow_mul hnn]; norm_num
  have hA_ge_C : ∀ m, 1 ≤ m → m ≤ k → ω * C m ^ ((7 : ℝ) / 2) ≤ A m := fun m hm1 hmk ↦ by
    have h2 := (hhelper2 m hm1 hmk).2
    rw [hU_eq m hmk, ← Real.rpow_mul (hC_pos m hm1 hmk).le] at h2
    norm_num at h2
    exact h2
  have hC1_ge : ω ^ ((1 : ℝ) / 7) ≤ C 1 := by
    have hA1 := hA_ge_C 1 le_rfl hk
    have hC1_p := hC_pos 1 le_rfl hk
    have h1 : A 1 ^ ((1 : ℝ) / 7) = C 1 ^ ((3 : ℝ) / 2) := by
      have hu := hU_eq 1 hk; rwa [Finset.sum_range_one] at hu
    have hr := Real.rpow_le_rpow (by positivity) hA1 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 7)
    rw [h1, Real.mul_rpow hω_pos.le (by positivity), ← Real.rpow_mul hC1_p.le] at hr
    norm_num at hr
    have hsplit : C 1 ^ ((3 : ℝ) / 2) = C 1 * C 1 ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_one_add' hC1_p.le (by norm_num)]; norm_num
    rw [hsplit] at hr
    exact le_of_mul_le_mul_right hr (Real.rpow_pos_of_pos hC1_p ((1 : ℝ) / 2))
  have hC_step : ∀ m, 1 ≤ m → m + 1 ≤ k →
      (2 / 3 : ℝ) * ω ^ ((1 : ℝ) / 7) ≤ C (m + 1) - C m := fun m hm1 hm1k ↦ by
    have hCm_p := hC_pos m hm1 (Nat.le_of_succ_le hm1k)
    have hCm1_p := hC_pos (m + 1) (Nat.succ_pos m) hm1k
    have hU_diff : C (m + 1) ^ ((3 : ℝ) / 2) - C m ^ ((3 : ℝ) / 2) = A (m + 1) ^ ((1 : ℝ) / 7) := by
      rw [← hU_eq (m + 1) hm1k, ← hU_eq m (Nat.le_of_succ_le hm1k), Finset.sum_range_succ]; ring
    have hA_m1 := hA_ge_C (m + 1) (Nat.succ_pos m) hm1k
    have hr := Real.rpow_le_rpow (by positivity) hA_m1 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 7)
    rw [Real.mul_rpow hω_pos.le (by positivity), ← Real.rpow_mul hCm1_p.le] at hr
    norm_num at hr
    rw [← hU_diff] at hr
    set p : ℝ := Real.sqrt (C m)
    set q : ℝ := Real.sqrt (C (m + 1))
    have hp_p : 0 < p := Real.sqrt_pos.mpr hCm_p
    have hq_p : 0 < q := Real.sqrt_pos.mpr hCm1_p
    have hp_le_q : p ≤ q := by
      refine Real.sqrt_le_sqrt ?_
      have hU_le : C m ^ ((3 : ℝ) / 2) ≤ C (m + 1) ^ ((3 : ℝ) / 2) := by
        rw [← hU_eq m (Nat.le_of_succ_le hm1k), ← hU_eq (m + 1) hm1k, Finset.sum_range_succ]
        have hAm1_nn := Real.rpow_nonneg (hhelper1 (m + 1) hm1k).1 ((1 : ℝ) / 7)
        linarith
      have hpow := Real.rpow_le_rpow (by positivity) hU_le (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 3)
      rw [← Real.rpow_mul hCm_p.le, ← Real.rpow_mul hCm1_p.le] at hpow
      norm_num at hpow; exact hpow
    have hp2 : p ^ 2 = C m := Real.sq_sqrt hCm_p.le
    have hq2 : q ^ 2 = C (m + 1) := Real.sq_sqrt hCm1_p.le
    have hp3 : p ^ 3 = C m ^ ((3 : ℝ) / 2) := by
      calc p ^ 3 = p ^ 2 * p := by ring
        _ = C m * Real.sqrt (C m) := by rw [hp2]
        _ = C m ^ (1 : ℝ) * C m ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
        _ = C m ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_add hCm_p]; norm_num
    have hq3 : q ^ 3 = C (m + 1) ^ ((3 : ℝ) / 2) := by
      calc q ^ 3 = q ^ 2 * q := by ring
        _ = C (m + 1) * Real.sqrt (C (m + 1)) := by rw [hq2]
        _ = C (m + 1) ^ (1 : ℝ) * C (m + 1) ^ ((1 : ℝ) / 2) := by
            rw [Real.rpow_one, Real.sqrt_eq_rpow]
        _ = C (m + 1) ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_add hCm1_p]; norm_num
    have hq12 : C (m + 1) ^ ((1 : ℝ) / 2) = q := by rw [← Real.sqrt_eq_rpow]
    have hdiff_id : q ^ 3 - p ^ 3 ≤ (3 / 2 : ℝ) * q * (q ^ 2 - p ^ 2) := by
      have hgap : (3 / 2 : ℝ) * q * (q ^ 2 - p ^ 2) - (q ^ 3 - p ^ 3) =
          (1 / 2 : ℝ) * (q - p) ^ 2 * (q + 2 * p) := by ring
      have hnn : 0 ≤ (1 / 2 : ℝ) * (q - p) ^ 2 * (q + 2 * p) := by positivity
      linarith
    rw [hq3, hp3, hq2, hp2] at hdiff_id
    rw [hq12] at hr
    have hmul_q : ω ^ ((1 : ℝ) / 7) * q ≤ (3 / 2 : ℝ) * q * (C (m + 1) - C m) := hr.trans hdiff_id
    have hdiv_q : ω ^ ((1 : ℝ) / 7) ≤ (3 / 2 : ℝ) * (C (m + 1) - C m) :=
      le_of_mul_le_mul_right (by linarith) hq_p
    linarith
  have hC_ge : ∀ m, 1 ≤ m → m ≤ k → ω ^ ((1 : ℝ) / 7) * ((2 * (m : ℝ) + 1) / 3) ≤ C m := by
    intro m hm1 hmk
    obtain ⟨d_m, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    induction d_m with
    | zero =>
      norm_num
      exact hC1_ge
    | succ d_m ih =>
      have hle_k : d_m + 1 ≤ k := Nat.le_of_succ_le hmk
      have ih' := ih (Nat.succ_pos d_m) hle_k
      have hst := hC_step (d_m + 1) (Nat.succ_pos d_m) hmk
      push_cast at ih' ⊢
      linarith
  have hCk_ge := hC_ge k hk le_rfl
  have hAk_base := hA_ge_C k hk le_rfl
  have hpow72 := Real.rpow_le_rpow (by positivity) hCk_ge (by norm_num : (0 : ℝ) ≤ (7 : ℝ) / 2)
  have hAk_mid : ω ^ ((3 : ℝ) / 2) * ((2 * (k : ℝ) + 1) / 3) ^ ((7 : ℝ) / 2) ≤ A k := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hω_pos.le] at hpow72
    norm_num at hpow72
    have hmul_ω := mul_le_mul_of_nonneg_left hpow72 hω_pos.le
    refine le_trans (le_of_eq ?_) (hmul_ω.trans hAk_base)
    have hω_sq : ω * ω ^ ((1 : ℝ) / 2) = ω ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_one_add' hω_pos.le (by norm_num)]; norm_num
    rw [← mul_assoc, hω_sq]
  refine hAk_mid.trans_eq' ?_
  congr 1
  have hω_eq : ω = (η / 4) * (3 * γ / (4 * M ^ 2 * D₀ ^ 2)) ^ ((1 : ℝ) / 3) := by
    dsimp only [ω]
    have h1 : (1 / M : ℝ) = (1 / M ^ 3) ^ ((1 : ℝ) / 3) := by
      rw [one_div, one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast M 3,
        ← Real.rpow_mul hM.le]
      norm_num
    calc (η / (4 * M)) * (3 * γ * M / (4 * D₀ ^ 2)) ^ ((1 : ℝ) / 3)
        = (η / 4) * ((1 / M) * (3 * γ * M / (4 * D₀ ^ 2)) ^ ((1 : ℝ) / 3)) := by ring
      _ = (η / 4) * ((1 / M ^ 3) ^ ((1 : ℝ) / 3) * (3 * γ * M / (4 * D₀ ^ 2)) ^ ((1 : ℝ) / 3)) := by
          rw [← h1]
      _ = (η / 4) * ((1 / M ^ 3) * (3 * γ * M / (4 * D₀ ^ 2))) ^ ((1 : ℝ) / 3) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
      _ = (η / 4) * (3 * γ / (4 * M ^ 2 * D₀ ^ 2)) ^ ((1 : ℝ) / 3) := by
          congr 2; field_simp [hM.ne', hD₀_pos.ne']
  rw [hω_eq]

/-- Specialization of `lem_growth_of_Ak` to the cumulative weight `(msATRRun ... k).A` of
Algorithm 3. -/
theorem lem_growth_of_Ak_run {f : EuclideanSpace ℝ (Fin n) → ℝ} {M G₀ M₀ θ η γ epsG : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    {xStar x₀ : EuclideanSpace ℝ (Fin n)} (hsolv : IsSolvable f xStar)
    (hη : 0 < η) (hγ : 0 < γ) (hγθ : γ ≤ 1 / θ) {k : ℕ} (hk : 1 ≤ k)
    (hnt : (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).terminated = false)
    (hsteps : ∀ i < k,
      let st := msATRRun f M G₀ M₀ θ η γ epsG x₀ i
      let res := msRBExec f st.x st.v st.A θ η G₀ M₀ M epsG
      res.2.2.2.2.1 = false ∧ 0 < res.2.1 ∧
        IsTRPlusKKT f (msY st.x st.v st.A res.2.1) res.2.1 (res.2.1 / M) res.2.2.1 res.2.2.2.1 ∧
        res.2.2.2.1 ≤ (θ - 1) * res.2.1 ∧ (η / M) * res.2.1 ≤ ‖res.2.2.1‖) :
    ((η / 4) * (3 * γ / (4 * M ^ 2 * ‖x₀ - xStar‖ ^ 2)) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) *
        ((2 * (k : ℝ) + 1) / 3) ^ ((7 : ℝ) / 2) ≤
      (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).A := by
  have hest := lem_ms_estimate hf hf_conv hsolv hγ hγθ k hnt
    fun i hi ↦ ⟨(hsteps i hi).1, (hsteps i hi).2.1, (hsteps i hi).2.2.1, (hsteps i hi).2.2.2.1⟩
  refine lem_growth_of_Ak
    (A := fun i ↦ (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).A)
    (σ := fun i ↦
      (msRBExec f (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).x
        (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).v
        (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).A θ η G₀ M₀ M epsG).2.1)
    (d := fun i ↦
      (msRBExec f (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).x
        (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).v
        (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).A θ η G₀ M₀ M epsG).2.2.1)
    hk hη hf.M_pos hγ (norm_nonneg (x₀ - xStar))
    (by rw [msATRRun_zero, msATRInit_def])
    (fun i hi ↦ ?_) (fun i hi ↦ (hsteps i hi).2.1)
    (fun i hi ↦ (hsteps i hi).2.2.2.2) (hest.1.trans' ?_)
  · have hi_nt := msATRRun_not_terminated_le hi.le hnt
    rw [msATRRun_succ, msATRStep_of_not_terminated_et_false hi_nt (hsteps i hi).1]
  · have hterm1 : 0 ≤ γ * (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).A *
        (f (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).x - f xStar) :=
      mul_nonneg (mul_nonneg hγ.le (msATRRun_A_nonneg _ _ _ _ _ _ _ _ _ k))
        (sub_nonneg.mpr (hsolv.le _))
    have hterm2 : 0 ≤ (1 / 2 : ℝ) * ‖(msATRRun f M G₀ M₀ θ η γ epsG x₀ k).v - xStar‖ ^ 2 := by
      positivity
    linarith [hest.1]

/-- **Outer-loop iteration complexity**: under
`HasLipschitzHessian f M`, `ConvexOn ℝ Set.univ f`, `IsSolvable f xStar`, `0 < η`, `0 < γ ≤ 1 / θ`,
and \eqref{eq.relation lambda sigma} at every non-terminated iteration, Algorithm 3 satisfies
`0 ≤ f x_k - f xStar ≤ C * (M * D₀ ^ 3) / k ^ (7 / 2)` for `k ≥ 1`, requiring at most
`O((M D₀ ^ 3 / ε_f) ^ (2 / 7))` outer iterations to obtain an `epsF`-function-value solution. -/
theorem thm_outer_loop_complexity {f : EuclideanSpace ℝ (Fin n) → ℝ} {M G₀ M₀ θ η γ epsG : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    {xStar : EuclideanSpace ℝ (Fin n)} (hsolv : IsSolvable f xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hη : 0 < η) (hγ : 0 < γ) (hγθ : γ ≤ 1 / θ) :
    let D₀ := ‖x₀ - xStar‖
    let C_coeff := (1 / (2 * γ * (η / 4) ^ ((3 : ℝ) / 2) *
      (3 * γ / 4) ^ ((1 : ℝ) / 2))) * (3 / 2 : ℝ) ^ ((7 : ℝ) / 2)
    0 < C_coeff ∧
      (∀ (k : ℕ), 1 ≤ k → (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).terminated = false →
        (∀ i < k,
          let st := msATRRun f M G₀ M₀ θ η γ epsG x₀ i
          let res := msRBExec f st.x st.v st.A θ η G₀ M₀ M epsG
          res.2.2.2.2.1 = false ∧ 0 < res.2.1 ∧
            IsTRPlusKKT f (msY st.x st.v st.A res.2.1) res.2.1 (res.2.1 / M)
              res.2.2.1 res.2.2.2.1 ∧
            res.2.2.2.1 ≤ (θ - 1) * res.2.1 ∧ (η / M) * res.2.1 ≤ ‖res.2.2.1‖) →
        0 ≤ f (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).x - f xStar ∧
          f (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).x - f xStar ≤
            C_coeff * (M * D₀ ^ 3) / (k : ℝ) ^ ((7 : ℝ) / 2)) ∧
      (∀ {epsF : ℝ}, 0 < epsF →
        let K := Nat.ceil ((C_coeff * (M * D₀ ^ 3 / epsF)) ^ ((2 : ℝ) / 7)) + 1
        1 ≤ K ∧
          (K : ℝ) ≤ (C_coeff ^ ((2 : ℝ) / 7)) * (M * D₀ ^ 3 / epsF) ^ ((2 : ℝ) / 7) + 2 ∧
          ((msATRRun f M G₀ M₀ θ η γ epsG x₀ K).terminated = false →
            (∀ i < K,
              let st := msATRRun f M G₀ M₀ θ η γ epsG x₀ i
              let res := msRBExec f st.x st.v st.A θ η G₀ M₀ M epsG
              res.2.2.2.2.1 = false ∧ 0 < res.2.1 ∧
                IsTRPlusKKT f (msY st.x st.v st.A res.2.1) res.2.1 (res.2.1 / M)
                  res.2.2.1 res.2.2.2.1 ∧
                res.2.2.2.1 ≤ (θ - 1) * res.2.1 ∧ (η / M) * res.2.1 ≤ ‖res.2.2.1‖) →
            IsEpsFunSol f (f xStar) epsF (msATRRun f M G₀ M₀ θ η γ epsG x₀ K).x)) := by
  intro D₀ C_coeff
  have hM := hf.M_pos
  have hC_pos : 0 < C_coeff := by dsimp only [C_coeff]; positivity
  have hD₀_nn : 0 ≤ D₀ := norm_nonneg _
  have hrate : ∀ k : ℕ, 1 ≤ k → (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).terminated = false →
      (∀ i < k,
        let st := msATRRun f M G₀ M₀ θ η γ epsG x₀ i
        let res := msRBExec f st.x st.v st.A θ η G₀ M₀ M epsG
        res.2.2.2.2.1 = false ∧ 0 < res.2.1 ∧
          IsTRPlusKKT f (msY st.x st.v st.A res.2.1) res.2.1 (res.2.1 / M)
            res.2.2.1 res.2.2.2.1 ∧
          res.2.2.2.1 ≤ (θ - 1) * res.2.1 ∧ (η / M) * res.2.1 ≤ ‖res.2.2.1‖) →
      0 ≤ f (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).x - f xStar ∧
        f (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).x - f xStar ≤
          C_coeff * (M * D₀ ^ 3) / (k : ℝ) ^ ((7 : ℝ) / 2) := by
    intro k hk hnt hsteps
    refine ⟨sub_nonneg.mpr (hsolv.le _), ?_⟩
    have hest := lem_ms_estimate hf hf_conv hsolv hγ hγθ k hnt
      fun i hi ↦ ⟨(hsteps i hi).1, (hsteps i hi).2.1, (hsteps i hi).2.2.1, (hsteps i hi).2.2.2.1⟩
    rcases eq_or_lt_of_le hD₀_nn with hD0 | hD_pos
    · have hgap0 : γ * (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).A *
          (f (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).x - f xStar) ≤ 0 := by
        have ht2 : 0 ≤ (1 / 2 : ℝ) * ‖(msATRRun f M G₀ M₀ θ η γ epsG x₀ k).v - xStar‖ ^ 2 := by
          positivity
        have ht3 : 0 ≤ (3 * γ * M / 8 : ℝ) * ∑ i ∈ Finset.range k,
            (msATRRun f M G₀ M₀ θ η γ epsG x₀ (i + 1)).A *
              ‖(msRBExec f (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).x
                (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).v
                (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).A θ η G₀ M₀ M epsG).2.2.1‖ ^ 3 :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
            mul_nonneg (msATRRun_A_nonneg _ _ _ _ _ _ _ _ _ (i + 1)) (by positivity))
        have h1 := hest.1
        change _ ≤ (1 / 2 : ℝ) * D₀ ^ 2 at h1
        rw [← hD0] at h1
        linarith
      have hAk_pos : 0 < (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).A := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
        have hnt' := msATRRun_not_terminated_le (Nat.le_succ k') hnt
        rw [msATRRun_succ, msATRStep_of_not_terminated_et_false hnt'
          (hsteps k' (Nat.lt_succ_self k')).1]
        exact add_pos_of_nonneg_of_pos (msATRRun_A_nonneg _ _ _ _ _ _ _ _ _ k')
          (msAlpha_pos _ (hsteps k' (Nat.lt_succ_self k')).2.1)
      have hgap_le0 : f (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).x - f xStar ≤ 0 :=
        nonpos_of_mul_nonpos_right hgap0 (mul_pos hγ hAk_pos)
      rw [← hD0]; simp [hgap_le0]
    · have hAk_lb := lem_growth_of_Ak_run hf hf_conv hsolv hη hγ hγθ hk hnt hsteps
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
      have hk_frac_ge : ((2 / 3 : ℝ) * (k : ℝ)) ≤ (2 * (k : ℝ) + 1) / 3 := by linarith
      have hrpow_k : ((2 / 3 : ℝ) * (k : ℝ)) ^ ((7 : ℝ) / 2) ≤
          ((2 * (k : ℝ) + 1) / 3) ^ ((7 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) hk_frac_ge (by positivity)
      have hω_pos :
          0 < ((η / 4) * (3 * γ / (4 * M ^ 2 * D₀ ^ 2)) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) := by
        positivity
      have hAk_simple : ((η / 4) * (3 * γ / (4 * M ^ 2 * D₀ ^ 2)) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) *
          ((2 / 3 : ℝ) * (k : ℝ)) ^ ((7 : ℝ) / 2) ≤ (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).A :=
        (mul_le_mul_of_nonneg_left hrpow_k hω_pos.le).trans hAk_lb
      have hAk_pos : 0 < (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).A :=
        lt_of_lt_of_le (mul_pos hω_pos (by positivity)) hAk_simple
      have hgap_mul : γ * (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).A *
          (f (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).x - f xStar) ≤ (1 / 2 : ℝ) * D₀ ^ 2 := by
        have ht2 : 0 ≤ (1 / 2 : ℝ) * ‖(msATRRun f M G₀ M₀ θ η γ epsG x₀ k).v - xStar‖ ^ 2 := by
          positivity
        have ht3 : 0 ≤ (3 * γ * M / 8 : ℝ) * ∑ i ∈ Finset.range k,
            (msATRRun f M G₀ M₀ θ η γ epsG x₀ (i + 1)).A *
              ‖(msRBExec f (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).x
                (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).v
                (msATRRun f M G₀ M₀ θ η γ epsG x₀ i).A θ η G₀ M₀ M epsG).2.2.1‖ ^ 3 :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
            mul_nonneg (msATRRun_A_nonneg _ _ _ _ _ _ _ _ _ (i + 1)) (by positivity))
        linarith [hest.1]
      have hden_pos : 0 < γ * (((η / 4) * (3 * γ / (4 * M ^ 2 * D₀ ^ 2)) ^ ((1 : ℝ) / 3)) ^
          ((3 : ℝ) / 2) * ((2 / 3 : ℝ) * (k : ℝ)) ^ ((7 : ℝ) / 2)) := by positivity
      have hgap_div : f (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).x - f xStar ≤
          ((1 / 2 : ℝ) * D₀ ^ 2) / (γ * (msATRRun f M G₀ M₀ θ η γ epsG x₀ k).A) :=
        (le_div_iff₀' (mul_pos hγ hAk_pos)).mpr (by linarith)
      have hdiv_mono := div_le_div_of_nonneg_left (by positivity : 0 ≤ (1 / 2 : ℝ) * D₀ ^ 2)
        hden_pos (mul_le_mul_of_nonneg_left hAk_simple hγ.le)
      refine (hgap_div.trans hdiv_mono).trans_eq ?_
      have h13_32 : ((3 * γ / (4 * M ^ 2 * D₀ ^ 2)) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) =
          (3 * γ / 4) ^ ((1 : ℝ) / 2) * (1 / (M * D₀)) := by
        rw [← Real.rpow_mul (by positivity)]
        norm_num
        rw [show 3 * γ / (4 * M ^ 2 * D₀ ^ 2) = (3 * γ / 4) * (M ^ 2 * D₀ ^ 2)⁻¹ by ring,
          Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity)]
        have hsq : (M ^ 2 * D₀ ^ 2) ^ ((1 : ℝ) / 2) = M * D₀ := by
          rw [show M ^ 2 * D₀ ^ 2 = (M * D₀) ^ (2 : ℕ) by ring, ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity)]
          norm_num
        rw [hsq, one_div, mul_inv_rev]
      have h23_inv : ((2 / 3 : ℝ) ^ ((7 : ℝ) / 2))⁻¹ = (3 / 2 : ℝ) ^ ((7 : ℝ) / 2) := by
        rw [← Real.inv_rpow (by norm_num), inv_div]
      rw [Real.mul_rpow (by positivity) (by positivity), h13_32,
        Real.mul_rpow (by norm_num) hk_pos.le]
      dsimp only [C_coeff]
      have hne1 : ((η / 4 : ℝ) ^ ((3 : ℝ) / 2)) ≠ 0 := by positivity
      have hne2 : ((3 * γ / 4 : ℝ) ^ ((1 : ℝ) / 2)) ≠ 0 := by positivity
      have hne3 : (2 / 3 : ℝ) ^ ((7 : ℝ) / 2) ≠ 0 := by positivity
      have hne4 : (k : ℝ) ^ ((7 : ℝ) / 2) ≠ 0 := by positivity
      rw [← h23_inv]
      field_simp [hγ.ne', hM.ne', hD_pos.ne', hne1, hne2, hne3, hne4]
  refine ⟨hC_pos, hrate, fun {epsF} hepsF ↦ ?_⟩
  intro K
  have hK1 : 1 ≤ K := Nat.le_add_left 1 _
  have harg_nn : 0 ≤ C_coeff * (M * D₀ ^ 3 / epsF) := by positivity
  have hpow_eq : (C_coeff * (M * D₀ ^ 3 / epsF)) ^ ((2 : ℝ) / 7) =
      C_coeff ^ ((2 : ℝ) / 7) * (M * D₀ ^ 3 / epsF) ^ ((2 : ℝ) / 7) :=
    Real.mul_rpow hC_pos.le (by positivity)
  have hK_ub : (K : ℝ) ≤ (C_coeff ^ ((2 : ℝ) / 7)) * (M * D₀ ^ 3 / epsF) ^ ((2 : ℝ) / 7) + 2 := by
    have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg harg_nn ((2 : ℝ) / 7))
    rw [hpow_eq] at hceil
    dsimp only [K]; rw [hpow_eq]; push_cast; linarith
  refine ⟨hK1, hK_ub, fun hnt hsteps ↦ ?_⟩
  rw [isEpsFunSol_iff]
  have hrateK := (hrate K hK1 hnt hsteps).2
  have hK_ge : (C_coeff * (M * D₀ ^ 3 / epsF)) ^ ((2 : ℝ) / 7) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp only [K]; push_cast; linarith)
  have hK_rpow : C_coeff * (M * D₀ ^ 3 / epsF) ≤ (K : ℝ) ^ ((7 : ℝ) / 2) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg harg_nn ((2 : ℝ) / 7)) hK_ge
      (by norm_num : (0 : ℝ) ≤ (7 : ℝ) / 2)
    rw [← Real.rpow_mul harg_nn] at hpow
    norm_num at hpow
    exact hpow
  have hk_pos : (0 : ℝ) < (K : ℝ) ^ ((7 : ℝ) / 2) := by positivity
  have hdiv : C_coeff * (M * D₀ ^ 3) / (K : ℝ) ^ ((7 : ℝ) / 2) ≤ epsF := by
    rw [show C_coeff * (M * D₀ ^ 3 / epsF) = (C_coeff * (M * D₀ ^ 3)) / epsF by ring] at hK_rpow
    rw [div_le_iff₀ hk_pos]
    have hmul := (div_le_iff₀ hepsF).mp hK_rpow
    linarith
  exact hrateK.trans hdiv

end EstimatingAndGrowth

end Papers.arxiv_2511_00680
