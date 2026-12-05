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

public import Papers.arxiv_2504_19889.QueueLoungeChain

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Kernel.Invariance

/-!
# Exact Stationary Distribution for the $B = 1$ Queue–Lounge System

Formalization of Section 4.2 of Riya Sultana, Khushboo Agarwal, and Veeraruna Kavitha,
*Queue or lounge: strategic design for strategic customers* (`arXiv:2504.19889v1`):

* Homogeneous second-order recurrence `b1Seq` (`m_q` in `\eqref{eq_statprob2}`), positivity and
  strict monotonicity `b1Seq_strictMono`, quadratic roots `b1RootPos`, `b1RootNeg`, and closed-form
  characteristic solution `b1Seq_closed_form` (`main.tex` lines 940–950).
* Closed-form stationary weights `b1StationaryDist` (`\eqref{eqn_stn_dist_B1}`, `main.tex` lines
  965–977) on `ActiveState 1`, including the tail ratio `\eqref{eqn_ratio}` (`π_{q+1,0} / π_{q,1}
  = ν / μ` for `q ≥ A + 1`), interior level recursion `\eqref{eq_lasteq}`, nonnegativity, and total
  mass `1`.
* Direct verification of the full discrete-time global balance equations for the uniformized kernel
  `queueLoungeKernel A 1` (`b1StationaryDist_invariant`) for every `A ≥ 0`, and identification with
  `stationaryMeasure A 1` via uniqueness (`stationaryMeasure_b1_eq`,
  `stateProb_stationaryMeasure_b1_eq`, `stateProb_b1_ratio_eq`).

## Main declarations

* `Papers.arxiv_2504_19889.b1Seq`, `Papers.arxiv_2504_19889.b1Seq_pos`,
  `Papers.arxiv_2504_19889.b1Seq_strictMono`, `Papers.arxiv_2504_19889.b1Seq_closed_form`:
  recurrence `m_q` and its closed-form root expansion.
* `Papers.arxiv_2504_19889.b1StationaryDist`, `Papers.arxiv_2504_19889.b1StationaryDist_nonneg`,
  `Papers.arxiv_2504_19889.b1StationaryDist_tsum_eq_one`,
  `Papers.arxiv_2504_19889.b1StationaryDistPMF`:
  closed-form stationary law `\eqref{eqn_stn_dist_B1}` as a `PMF (ActiveState 1)`.
* `Papers.arxiv_2504_19889.b1StationaryDist_ratio_eq`,
  `Papers.arxiv_2504_19889.stateProb_b1_ratio_eq`: tail ratio `\eqref{eqn_ratio}` (`q ≥ A + 1`).
* `Papers.arxiv_2504_19889.b1StationaryDist_invariant`,
  `Papers.arxiv_2504_19889.stationaryMeasure_b1_eq`,
  `Papers.arxiv_2504_19889.stateProb_stationaryMeasure_b1_eq`: exact identification with
  `stationaryMeasure A 1`.
* `Papers.arxiv_2504_19889.stateProb_b1_tail_balance_zero`,
  `Papers.arxiv_2504_19889.stateProb_b1_tail_balance_one`,
  `Papers.arxiv_2504_19889.stateProb_b1_tail_eq`,
  `Papers.arxiv_2504_19889.stateProb_b1_l1_balance_interior`,
  `Papers.arxiv_2504_19889.stateProb_b1_l1_balance_one`,
  `Papers.arxiv_2504_19889.stateProb_b1_pi_one_one_eq`,
  `Papers.arxiv_2504_19889.stateProb_b1_l1_recurrence_eq`,
  `Papers.arxiv_2504_19889.stateProb_b1_l0_sub_eq`:
  explicit intermediate balance, tail, and recurrence equations of Section 4.2.

## Source correspondence

* `main.tex` (2025-04-28), Section 4.2 (lines 889–977):
  * Tail balance equations (lines 904–907): `stateProb_b1_tail_balance_zero`,
    `stateProb_b1_tail_balance_one`.
  * `\eqref{eqn_ratio}`: `b1StationaryDist_ratio_eq`, `stateProb_b1_ratio_eq`.
  * `\eqref{eq_statprob1}`–`\eqref{eq_lasteq}` (lines 926–960): `stateProb_b1_tail_eq`,
    `stateProb_b1_l1_balance_interior`, `stateProb_b1_l1_balance_one`, `b1Seq`,
    `b1Seq_closed_form`, `stateProb_b1_pi_one_one_eq`, `stateProb_b1_l1_recurrence_eq`,
    `stateProb_b1_l0_sub_eq`.
  * `\eqref{eqn_stn_dist_B1}`: `b1StationaryDist`, `stationaryMeasure_b1_eq`,
    `stateProb_stationaryMeasure_b1_eq`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2504_19889

/-! ### 1. Homogeneous recurrence `m_q` and its quadratic solution -/

section B1Recurrence

/-- Auxiliary second-order linear recurrence `m_q`: `m_0 = 1`, `m_1 = (λ + μ + ν) / μ`, and
`m_{q + 2} = ((λ + μ + ν) / μ) * m_{q + 1} - (λ / μ) * m_q`. -/
noncomputable def b1Seq (lam mu nu : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => (lam + mu + nu) / mu
  | q + 2 => ((lam + mu + nu) / mu) * b1Seq lam mu nu (q + 1) - (lam / mu) * b1Seq lam mu nu q

@[simp, grind =]
theorem b1Seq_zero (lam mu nu : ℝ) : b1Seq lam mu nu 0 = 1 := rfl

@[simp, grind =]
theorem b1Seq_one (lam mu nu : ℝ) : b1Seq lam mu nu 1 = (lam + mu + nu) / mu := rfl

@[simp, grind =]
theorem b1Seq_succ_succ (lam mu nu : ℝ) (q : ℕ) :
    b1Seq lam mu nu (q + 2) =
      ((lam + mu + nu) / mu) * b1Seq lam mu nu (q + 1) - (lam / mu) * b1Seq lam mu nu q := rfl

private lemma b1Seq_pos_and_lt_succ {lam mu nu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (hnu : 0 < nu) :
    ∀ q : ℕ, 0 < b1Seq lam mu nu q ∧ b1Seq lam mu nu q < b1Seq lam mu nu (q + 1) := by
  intro q
  induction q with
  | zero =>
    refine ⟨by norm_num, ?_⟩
    rw [b1Seq_zero, b1Seq_one]
    exact (one_lt_div hmu).mpr (by linarith)
  | succ k ih =>
    rcases ih with ⟨hk_pos, hk_lt⟩
    refine ⟨hk_pos.trans hk_lt, ?_⟩
    rw [b1Seq_succ_succ]
    have h1 : 0 < (nu / mu) * b1Seq lam mu nu (k + 1) :=
      mul_pos (div_pos hnu hmu) (hk_pos.trans hk_lt)
    have h2 : 0 ≤ (lam / mu) * (b1Seq lam mu nu (k + 1) - b1Seq lam mu nu k) :=
      mul_nonneg (div_nonneg hlam hmu.le) (sub_nonneg.mpr hk_lt.le)
    have hid :
        ((lam + mu + nu) / mu) * b1Seq lam mu nu (k + 1) - (lam / mu) * b1Seq lam mu nu k -
          b1Seq lam mu nu (k + 1) =
        (nu / mu) * b1Seq lam mu nu (k + 1) +
          (lam / mu) * (b1Seq lam mu nu (k + 1) - b1Seq lam mu nu k) := by
      field_simp [hmu.ne']
      ring
    linarith

/-- Positivity `0 < b1Seq lam mu nu q` for `0 ≤ λ`, `0 < μ`, `0 < ν`. -/
theorem b1Seq_pos {lam mu nu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (hnu : 0 < nu) (q : ℕ) :
    0 < b1Seq lam mu nu q :=
  (b1Seq_pos_and_lt_succ hlam hmu hnu q).1

/-- Strict monotonicity of `q ↦ b1Seq lam mu nu q` for `0 ≤ λ`, `0 < μ`, `0 < ν`. -/
theorem b1Seq_strictMono {lam mu nu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (hnu : 0 < nu) :
    StrictMono (b1Seq lam mu nu) :=
  strictMono_nat_of_lt_succ fun q ↦ (b1Seq_pos_and_lt_succ hlam hmu hnu q).2

/-- Discriminant `((λ + μ + ν) / μ)^2 - 4 * (λ / μ)` of the characteristic polynomial of `b1Seq`. -/
noncomputable def b1Discriminant (lam mu nu : ℝ) : ℝ :=
  ((lam + mu + nu) / mu) ^ 2 - 4 * (lam / mu)

/-- Definitional expansion of `QueueLounge.b1Discriminant`. -/
theorem b1Discriminant_def (lam mu nu : ℝ) :
    b1Discriminant lam mu nu = ((lam + mu + nu) / mu) ^ 2 - 4 * (lam / mu) := rfl

/-- Positivity of `b1Discriminant` for `0 ≤ λ`, `0 < μ`, `0 < ν`. -/
theorem b1Discriminant_pos {lam mu nu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (hnu : 0 < nu) :
    0 < b1Discriminant lam mu nu := by
  rw [b1Discriminant_def]
  have hid : ((lam + mu + nu) / mu) ^ 2 - 4 * (lam / mu) =
      ((mu - lam) ^ 2 + 2 * (lam + mu) * nu + nu ^ 2) / mu ^ 2 := by
    field_simp [hmu.ne']
    ring
  rw [hid]
  positivity

/-- Larger characteristic root `α` of the recurrence characteristic polynomial
`x^2 - ((λ + μ + ν) / μ) x + λ / μ`. -/
noncomputable def b1RootPos (lam mu nu : ℝ) : ℝ :=
  (((lam + mu + nu) / mu) + Real.sqrt (b1Discriminant lam mu nu)) / 2

/-- Definitional expansion of `QueueLounge.b1RootPos`. -/
theorem b1RootPos_def (lam mu nu : ℝ) :
    b1RootPos lam mu nu = (((lam + mu + nu) / mu) + Real.sqrt (b1Discriminant lam mu nu)) / 2 :=
  rfl

/-- Smaller characteristic root `β` of the recurrence characteristic polynomial
`x^2 - ((λ + μ + ν) / μ) x + λ / μ`. -/
noncomputable def b1RootNeg (lam mu nu : ℝ) : ℝ :=
  (((lam + mu + nu) / mu) - Real.sqrt (b1Discriminant lam mu nu)) / 2

/-- Definitional expansion of `QueueLounge.b1RootNeg`. -/
theorem b1RootNeg_def (lam mu nu : ℝ) :
    b1RootNeg lam mu nu = (((lam + mu + nu) / mu) - Real.sqrt (b1Discriminant lam mu nu)) / 2 :=
  rfl

private lemma b1RootPos_sub_b1RootNeg {lam mu nu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (hnu : 0 < nu) : 0 < b1RootPos lam mu nu - b1RootNeg lam mu nu := by
  rw [b1RootPos_def, b1RootNeg_def]
  have hsq : 0 < Real.sqrt (b1Discriminant lam mu nu) :=
    Real.sqrt_pos.mpr (b1Discriminant_pos hlam hmu hnu)
  linarith

private lemma b1Roots_char_poly {lam mu nu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (hnu : 0 < nu) :
    b1RootPos lam mu nu + b1RootNeg lam mu nu = (lam + mu + nu) / mu ∧
      b1RootPos lam mu nu * b1RootNeg lam mu nu = lam / mu := by
  have hsq : Real.sqrt (b1Discriminant lam mu nu) ^ 2 = b1Discriminant lam mu nu :=
    Real.sq_sqrt (b1Discriminant_pos hlam hmu hnu).le
  rw [b1RootPos_def, b1RootNeg_def]
  refine ⟨by ring, ?_⟩
  have hm : ((((lam + mu + nu) / mu) + Real.sqrt (b1Discriminant lam mu nu)) / 2) *
      ((((lam + mu + nu) / mu) - Real.sqrt (b1Discriminant lam mu nu)) / 2) =
      (((lam + mu + nu) / mu) ^ 2 - Real.sqrt (b1Discriminant lam mu nu) ^ 2) / 4 := by ring
  rw [hm, hsq, b1Discriminant_def]
  ring

/-- Closed-form characteristic solution for `m_q = b1Seq lam mu nu q` when `0 ≤ λ` and `0 < μ, ν`:
`m_q = (((λ + μ + ν) / μ - β) * α ^ q + (α - (λ + μ + ν) / μ) * β ^ q) / (α - β)`. -/
theorem b1Seq_closed_form {lam mu nu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (hnu : 0 < nu)
    (q : ℕ) :
    b1Seq lam mu nu q =
      (((lam + mu + nu) / mu - b1RootNeg lam mu nu) * (b1RootPos lam mu nu) ^ q +
        (b1RootPos lam mu nu - (lam + mu + nu) / mu) * (b1RootNeg lam mu nu) ^ q) /
        (b1RootPos lam mu nu - b1RootNeg lam mu nu) := by
  have hne : b1RootPos lam mu nu - b1RootNeg lam mu nu ≠ 0 :=
    (b1RootPos_sub_b1RootNeg hlam hmu hnu).ne'
  obtain ⟨hsum, hprod⟩ := b1Roots_char_poly hlam hmu hnu
  have hα2 : (b1RootPos lam mu nu) ^ 2 =
      ((lam + mu + nu) / mu) * b1RootPos lam mu nu - lam / mu := by
    linear_combination b1RootPos lam mu nu * hsum - hprod
  have hβ2 : (b1RootNeg lam mu nu) ^ 2 =
      ((lam + mu + nu) / mu) * b1RootNeg lam mu nu - lam / mu := by
    linear_combination b1RootNeg lam mu nu * hsum - hprod
  have hpow_step (r : ℝ) (hr : r ^ 2 = ((lam + mu + nu) / mu) * r - lam / mu) (k : ℕ) :
      r ^ (k + 2) = ((lam + mu + nu) / mu) * r ^ (k + 1) - (lam / mu) * r ^ k := by
    calc r ^ (k + 2) = r ^ 2 * r ^ k := by ring
      _ = (((lam + mu + nu) / mu) * r - lam / mu) * r ^ k := by rw [hr]
      _ = ((lam + mu + nu) / mu) * r ^ (k + 1) - (lam / mu) * r ^ k := by ring
  induction q using Nat.twoStepInduction with
  | zero => simp only [b1Seq_zero, pow_zero, mul_one]; field_simp [hne]; ring
  | one =>
    simp only [b1Seq_one, pow_one]
    have h1 : (((lam + mu + nu) / mu - b1RootNeg lam mu nu) * b1RootPos lam mu nu +
        (b1RootPos lam mu nu - (lam + mu + nu) / mu) * b1RootNeg lam mu nu) =
        ((lam + mu + nu) / mu) * (b1RootPos lam mu nu - b1RootNeg lam mu nu) := by ring
    rw [h1, mul_div_cancel_right₀ _ hne]
  | more k ih0 ih1 => rw [b1Seq_succ_succ, ih0, ih1, hpow_step _ hα2 k, hpow_step _ hβ2 k]; ring

private lemma b1Seq_succ_identity (lam mu nu : ℝ) (q : ℕ) :
    ((lam + mu + nu) / mu) * b1Seq lam mu nu (q + 1) =
      b1Seq lam mu nu (q + 2) + (lam / mu) * b1Seq lam mu nu q := by
  rw [b1Seq_succ_succ]
  ring

end B1Recurrence

/-! ### 2. Closed-form `B = 1` stationary distribution `\eqref{eqn_stn_dist_B1}` -/

section B1Stationary

/-- Closed-form stationary probability formula for `B = 1` indexed directly by `ActiveState 1`. -/
noncomputable def b1StationaryDist (A : ℕ) (lam mu nu : ℝ) (s : ActiveState 1) : ℝ :=
  let rho := lam / mu
  let psi := (1 - rho) / (mu + nu)
  match s.1.2 with
  | 0 =>
    if s.1.1 = 0 then 1 - rho
    else if s.1.1 = 1 then rho * (1 - rho)
    else if s.1.1 < A + 2 then
      rho ^ s.1.1 * (1 - rho) - b1Seq lam mu nu (s.1.1 - 2) * rho ^ (A + 2) * psi * mu /
        b1Seq lam mu nu A
    else rho ^ s.1.1 * psi * nu
  | _ + 1 =>
    if s.1.1 < A + 1 then
      b1Seq lam mu nu (s.1.1 - 1) * rho ^ (A + 2) * psi * mu / b1Seq lam mu nu A
    else rho ^ (s.1.1 + 1) * psi * mu

/-- Definitional expansion of `QueueLounge.b1StationaryDist`. -/
theorem b1StationaryDist_def (A : ℕ) (lam mu nu : ℝ) (s : ActiveState 1) :
    b1StationaryDist A lam mu nu s =
      let rho := lam / mu
      let psi := (1 - rho) / (mu + nu)
      match s.1.2 with
      | 0 =>
        if s.1.1 = 0 then 1 - rho
        else if s.1.1 = 1 then rho * (1 - rho)
        else if s.1.1 < A + 2 then
          rho ^ s.1.1 * (1 - rho) - b1Seq lam mu nu (s.1.1 - 2) * rho ^ (A + 2) * psi * mu /
            b1Seq lam mu nu A
        else rho ^ s.1.1 * psi * nu
      | _ + 1 =>
        if s.1.1 < A + 1 then
          b1Seq lam mu nu (s.1.1 - 1) * rho ^ (A + 2) * psi * mu / b1Seq lam mu nu A
        else rho ^ (s.1.1 + 1) * psi * mu := rfl

@[simp, grind =]
theorem b1StationaryDist_zero (A : ℕ) (lam mu nu : ℝ) :
    b1StationaryDist A lam mu nu (ActiveState.zero 1) = 1 - lam / mu := by
  rw [b1StationaryDist_def]
  simp [ActiveState.zero_val]

@[simp, grind =]
theorem b1StationaryDist_mkSucc_zero (A : ℕ) (lam mu nu : ℝ) (q : ℕ) :
    b1StationaryDist A lam mu nu (ActiveState.mkSucc q 0 (Nat.zero_le 1)) =
      if q = 0 then (lam / mu) * (1 - lam / mu)
      else if q < A + 1 then
        (lam / mu) ^ (q + 1) * (1 - lam / mu) -
          b1Seq lam mu nu (q - 1) * (lam / mu) ^ (A + 2) * ((1 - lam / mu) / (mu + nu)) * mu /
            b1Seq lam mu nu A
      else (lam / mu) ^ (q + 1) * ((1 - lam / mu) / (mu + nu)) * nu := by
  by_cases hq0 : q = 0
  · subst hq0
    simp [b1StationaryDist_def, ActiveState.mkSucc_val]
  · have h1 : q + 1 ≠ 0 := Nat.succ_ne_zero q
    have h2 : q + 1 ≠ 1 := by omega
    by_cases hA : q < A + 1
    · have h3 : q + 1 < A + 2 := by omega
      have h4 : q + 1 - 2 = q - 1 := by omega
      simp only [b1StationaryDist_def, ActiveState.mkSucc_val, h1, h2, h3, hq0, hA, h4, ↓reduceIte]
    · have h3 : ¬ (q + 1 < A + 2) := by omega
      simp only [b1StationaryDist_def, ActiveState.mkSucc_val, h1, h2, h3, hq0, hA, ↓reduceIte]

@[simp, grind =]
theorem b1StationaryDist_mkSucc_one (A : ℕ) (lam mu nu : ℝ) (q : ℕ) :
    b1StationaryDist A lam mu nu (ActiveState.mkSucc q 1 le_rfl) =
      if q < A then
        b1Seq lam mu nu q * (lam / mu) ^ (A + 2) * ((1 - lam / mu) / (mu + nu)) * mu /
          b1Seq lam mu nu A
      else (lam / mu) ^ (q + 2) * ((1 - lam / mu) / (mu + nu)) * mu := by
  by_cases hA : q < A
  · have h1 : q + 1 < A + 1 := by omega
    simp only [b1StationaryDist_def, ActiveState.mkSucc_val, h1, hA, ↓reduceIte,
      Nat.add_sub_cancel]
  · have h1 : ¬ (q + 1 < A + 1) := by omega
    simp only [b1StationaryDist_def, ActiveState.mkSucc_val, h1, hA, ↓reduceIte]

/-- Tail ratio identity for `b1StationaryDist` under `0 < λ < μ`, `0 < ν`, and `A + 1 ≤ q`:
`π_{q + 1, 0} / π_{q, 1} = ν / μ`. -/
theorem b1StationaryDist_ratio_eq {A q : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) (hq : A + 1 ≤ q) :
    b1StationaryDist A lam mu nu (ActiveState.mkSucc q 0 (Nat.zero_le 1)) /
      b1StationaryDist A lam mu nu (ActiveState.mkSucc (q - 1) 1 le_rfl) = nu / mu := by
  rw [b1StationaryDist_mkSucc_zero, ite_eq_right (by omega), ite_eq_right (by omega),
    b1StationaryDist_mkSucc_one, ite_eq_right (by omega), (by omega : q - 1 + 2 = q + 1)]
  have hrho_pos : 0 < lam / mu := div_pos hlam hmu
  have hpsi_pos : 0 < (1 - lam / mu) / (mu + nu) :=
    div_pos (sub_pos.mpr ((div_lt_one hmu).mpr hlt)) (add_pos hmu hnu)
  field_simp [hmu.ne', hrho_pos.ne', hpsi_pos.ne']

private lemma b1StationaryDist_level_sum (A : ℕ) (lam : ℝ) {mu nu : ℝ}
    (hmu : 0 < mu) (hnu : 0 < nu) (q : ℕ) :
    b1StationaryDist A lam mu nu (ActiveState.mkSucc q 0 (Nat.zero_le 1)) +
      (if 0 < q then
        b1StationaryDist A lam mu nu (ActiveState.mkSucc (q - 1) 1 le_rfl)
      else 0) = (lam / mu) ^ (q + 1) * (1 - lam / mu) := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  · rw [ite_eq_left (Nat.pos_of_ne_zero hq0), b1StationaryDist_mkSucc_zero, ite_eq_right hq0,
      b1StationaryDist_mkSucc_one]
    by_cases hA : q < A + 1
    · rw [ite_eq_left hA, ite_eq_left (by omega : q - 1 < A)]; ring
    · rw [ite_eq_right hA, ite_eq_right (by omega : ¬ (q - 1 < A)), (by omega : q - 1 + 2 = q + 1)]
      field_simp [(add_pos hmu hnu).ne']; ring

/-- Nonnegativity of `b1StationaryDist` on `ActiveState 1` for `0 < λ < μ`, `0 < ν`. -/
theorem b1StationaryDist_nonneg {A : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) (s : ActiveState 1) :
    0 ≤ b1StationaryDist A lam mu nu s := by
  have hrho_nn : 0 ≤ lam / mu := div_nonneg hlam.le hmu.le
  have hrho_lt : lam / mu < 1 := (div_lt_one hmu).mpr hlt
  have hpsi_nn : 0 ≤ (1 - lam / mu) / (mu + nu) :=
    div_nonneg (sub_nonneg.mpr hrho_lt.le) (add_pos hmu hnu).le
  have hmA_pos : 0 < b1Seq lam mu nu A := b1Seq_pos hlam.le hmu hnu A
  rcases Nat.eq_zero_or_pos s.1.1 with hq0 | hqpos
  · have hs0 : s = ActiveState.zero 1 := by
      ext <;> simp [ActiveState.zero_val, hq0, s.lounge_eq_zero_of_queue_zero hq0]
    rw [hs0, b1StationaryDist_zero]; linarith
  · obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero hqpos.ne'
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp s.2.1 with hl0 | hl1
    · have hs_eq : s = ActiveState.mkSucc q' 0 (Nat.zero_le 1) := by
        ext <;> simp [ActiveState.mkSucc_val, hq', hl0]
      rw [hs_eq, b1StationaryDist_mkSucc_zero]
      by_cases hq0' : q' = 0
      · rw [ite_eq_left hq0']; exact mul_nonneg hrho_nn (sub_nonneg.mpr hrho_lt.le)
      · rw [ite_eq_right hq0']
        by_cases hA : q' < A + 1
        · rw [ite_eq_left hA]
          have hfrac_le : b1Seq lam mu nu (q' - 1) / b1Seq lam mu nu A ≤ 1 :=
            (div_le_one hmA_pos).mpr ((b1Seq_strictMono hlam.le hmu hnu).monotone (by omega))
          have hpow_le : (lam / mu) ^ (A + 2) ≤ (lam / mu) ^ (q' + 1) :=
            pow_le_pow_of_le_one hrho_nn hrho_lt.le (by omega)
          have hmu_le : mu / (mu + nu) ≤ 1 := (div_le_one (add_pos hmu hnu)).mpr (by linarith)
          have hbound : b1Seq lam mu nu (q' - 1) * (lam / mu) ^ (A + 2) *
              ((1 - lam / mu) / (mu + nu)) * mu / b1Seq lam mu nu A =
              (b1Seq lam mu nu (q' - 1) / b1Seq lam mu nu A) * (mu / (mu + nu)) *
                ((lam / mu) ^ (A + 2) * (1 - lam / mu)) := by ring
          rw [hbound, sub_nonneg]
          have h1 : (b1Seq lam mu nu (q' - 1) / b1Seq lam mu nu A) * (mu / (mu + nu)) ≤ 1 :=
            (mul_le_mul_of_nonneg_right hfrac_le
              (div_nonneg hmu.le (add_pos hmu hnu).le)).trans ((one_mul _).trans_le hmu_le)
          have h2 : (lam / mu) ^ (A + 2) * (1 - lam / mu) ≤
              (lam / mu) ^ (q' + 1) * (1 - lam / mu) :=
            mul_le_mul_of_nonneg_right hpow_le (sub_nonneg.mpr hrho_lt.le)
          exact (mul_le_mul h1 h2
            (mul_nonneg (pow_nonneg hrho_nn _) (sub_nonneg.mpr hrho_lt.le)) zero_le_one).trans_eq
            (one_mul _)
        · rw [ite_eq_right hA]
          exact mul_nonneg (mul_nonneg (pow_nonneg hrho_nn _) hpsi_nn) hnu.le
    · have hs_eq : s = ActiveState.mkSucc q' 1 le_rfl := by
        ext <;> simp [ActiveState.mkSucc_val, hq', hl1]
      rw [hs_eq, b1StationaryDist_mkSucc_one]
      split_ifs
      · exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (b1Seq_pos hlam.le hmu hnu _).le (pow_nonneg hrho_nn _)) hpsi_nn) hmu.le) hmA_pos.le
      · exact mul_nonneg (mul_nonneg (pow_nonneg hrho_nn _) hpsi_nn) hmu.le

private def activeStateOneEquiv : ActiveState 1 ≃ Unit ⊕ (ℕ ⊕ ℕ) where
  toFun s := if s.1.1 = 0 then Sum.inl ()
    else if s.1.2 = 0 then Sum.inr (Sum.inl (s.1.1 - 1)) else Sum.inr (Sum.inr (s.1.1 - 1))
  invFun
    | Sum.inl () => ActiveState.zero 1
    | Sum.inr (Sum.inl q) => ActiveState.mkSucc q 0 (Nat.zero_le 1)
    | Sum.inr (Sum.inr q) => ActiveState.mkSucc q 1 le_rfl
  left_inv s := by
    dsimp only; split_ifs with hq0 hl0
    · ext <;> simp [ActiveState.zero_val, hq0, s.lounge_eq_zero_of_queue_zero hq0]
    · ext <;> dsimp only [ActiveState.mkSucc_val] <;> omega
    · have hl1 : s.1.2 = 1 := by have := s.2.1; omega
      ext <;> dsimp only [ActiveState.mkSucc_val] <;> omega
  right_inv x := by
    rcases x with ⟨⟩ | (q | q) <;> simp [ActiveState.zero_val, ActiveState.mkSucc_val]

private lemma activeStateOneEquiv_symm_inl :
    activeStateOneEquiv.symm (Sum.inl ()) = ActiveState.zero 1 := rfl

private lemma activeStateOneEquiv_symm_inr_inl (q : ℕ) :
    activeStateOneEquiv.symm (Sum.inr (Sum.inl q)) = ActiveState.mkSucc q 0 (Nat.zero_le 1) := rfl

private lemma activeStateOneEquiv_symm_inr_inr (q : ℕ) :
    activeStateOneEquiv.symm (Sum.inr (Sum.inr q)) = ActiveState.mkSucc q 1 le_rfl := rfl

private lemma b1StationaryDist_summable_and_tsum_eq_one (A : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) :
    Summable (b1StationaryDist A lam mu nu) ∧
      ∑' s : ActiveState 1, b1StationaryDist A lam mu nu s = 1 := by
  have hrho_nn : 0 ≤ lam / mu := div_nonneg hlam.le hmu.le
  have hrho_lt : lam / mu < 1 := (div_lt_one hmu).mpr hlt
  have hgeom : Summable fun q : ℕ ↦ (lam / mu) ^ (q + 1) * (1 - lam / mu) :=
    ((summable_geometric_of_lt_one hrho_nn hrho_lt).mul_left (lam / mu)).mul_right
      (1 - lam / mu) |>.congr fun q ↦ by rw [pow_succ']
  have hq0_summ : Summable fun q : ℕ ↦
      b1StationaryDist A lam mu nu (ActiveState.mkSucc q 0 (Nat.zero_le 1)) := by
    refine Summable.of_nonneg_of_le (fun q ↦ b1StationaryDist_nonneg hlam hmu hnu hlt _)
      (fun q ↦ ?_) hgeom
    have hlv := b1StationaryDist_level_sum A lam hmu hnu q
    by_cases hq : 0 < q
    · have := b1StationaryDist_nonneg (A := A) hlam hmu hnu hlt
        (ActiveState.mkSucc (q - 1) 1 le_rfl)
      rw [ite_eq_left hq] at hlv; linarith
    · rw [ite_eq_right hq, add_zero] at hlv; exact le_of_eq hlv
  have hgeom1 : Summable fun q : ℕ ↦ (lam / mu) ^ (q + 1 + 1) * (1 - lam / mu) :=
    hgeom.comp_injective Nat.succ_injective
  have hq1_summ : Summable fun q : ℕ ↦
      b1StationaryDist A lam mu nu (ActiveState.mkSucc q 1 le_rfl) := by
    refine Summable.of_nonneg_of_le (fun q ↦ b1StationaryDist_nonneg hlam hmu hnu hlt _)
      (fun q ↦ ?_) hgeom1
    have hlv := b1StationaryDist_level_sum A lam hmu hnu (q + 1)
    rw [ite_eq_left (Nat.succ_pos q), Nat.add_sub_cancel] at hlv
    have := b1StationaryDist_nonneg (A := A) hlam hmu hnu hlt
      (ActiveState.mkSucc (q + 1) 0 (Nat.zero_le 1))
    linarith
  have h0' : Summable fun q : ℕ ↦
      b1StationaryDist A lam mu nu (activeStateOneEquiv.symm (Sum.inr (Sum.inl q))) :=
    hq0_summ.congr fun q ↦ by rw [activeStateOneEquiv_symm_inr_inl]
  have h1' : Summable fun q : ℕ ↦
      b1StationaryDist A lam mu nu (activeStateOneEquiv.symm (Sum.inr (Sum.inr q))) :=
    hq1_summ.congr fun q ↦ by rw [activeStateOneEquiv_symm_inr_inr]
  have hprod_summ : Summable fun p : ℕ ⊕ ℕ ↦
      b1StationaryDist A lam mu nu (activeStateOneEquiv.symm (Sum.inr p)) := Summable.sum _ h0' h1'
  have hfin_summ : Summable fun u : Unit ↦
      b1StationaryDist A lam mu nu (activeStateOneEquiv.symm (Sum.inl u)) := Summable.of_finite
  refine ⟨(activeStateOneEquiv.symm.summable_iff).mp (Summable.sum _ hfin_summ hprod_summ), ?_⟩
  have hq1_shift : Summable (fun q : ℕ ↦ if 0 < q then
      b1StationaryDist A lam mu nu (ActiveState.mkSucc (q - 1) 1 le_rfl) else 0) := by
    refine Summable.of_nonneg_of_le (fun q ↦ ?_) (fun q ↦ ?_) hgeom
    · split_ifs
      · exact b1StationaryDist_nonneg (A := A) hlam hmu hnu hlt _
      · exact le_rfl
    · have hlv := b1StationaryDist_level_sum A lam hmu hnu q
      have := b1StationaryDist_nonneg (A := A) hlam hmu hnu hlt
        (ActiveState.mkSucc q 0 (Nat.zero_le 1))
      linarith
  have hshift : (∑' q : ℕ, if 0 < q then
      b1StationaryDist A lam mu nu (ActiveState.mkSucc (q - 1) 1 le_rfl) else 0) =
      ∑' q : ℕ, b1StationaryDist A lam mu nu (ActiveState.mkSucc q 1 le_rfl) := by
    rw [hq1_shift.tsum_eq_zero_add, ite_eq_right (Nat.not_lt_zero 0), zero_add]
    exact tsum_congr fun q ↦ by rw [ite_eq_left (Nat.succ_pos q), Nat.add_sub_cancel]
  have hsum_inr : (∑' p : ℕ ⊕ ℕ,
      b1StationaryDist A lam mu nu (activeStateOneEquiv.symm (Sum.inr p))) = lam / mu := by
    rw [Summable.tsum_sum (f := fun p : ℕ ⊕ ℕ ↦
        b1StationaryDist A lam mu nu (activeStateOneEquiv.symm (Sum.inr p))) h0' h1']
    simp_rw [activeStateOneEquiv_symm_inr_inl, activeStateOneEquiv_symm_inr_inr]
    rw [← hshift, ← hq0_summ.tsum_add hq1_shift]
    simp_rw [b1StationaryDist_level_sum A lam hmu hnu]
    calc ∑' q : ℕ, (lam / mu) ^ (q + 1) * (1 - lam / mu)
        = (lam / mu) * (1 - lam / mu) * ∑' q : ℕ, (lam / mu) ^ q := by
            rw [← tsum_mul_left]; exact tsum_congr fun q ↦ by rw [pow_succ']; ring
      _ = (lam / mu) * (1 - lam / mu) * (1 - lam / mu)⁻¹ := by
            rw [tsum_geometric_of_lt_one hrho_nn hrho_lt]
      _ = lam / mu := by rw [mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hrho_lt.ne'), mul_one]
  rw [← activeStateOneEquiv.symm.tsum_eq,
    Summable.tsum_sum (f := fun x : Unit ⊕ (ℕ ⊕ ℕ) ↦
      b1StationaryDist A lam mu nu (activeStateOneEquiv.symm x)) hfin_summ hprod_summ,
    tsum_eq_single () (fun u hu ↦ absurd (Subsingleton.elim u ()) hu),
    activeStateOneEquiv_symm_inl, b1StationaryDist_zero, hsum_inr]; ring

/-- Summability of `b1StationaryDist` on `ActiveState 1` for `0 < λ < μ`, `0 < ν`. -/
theorem b1StationaryDist_summable (A : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) :
    Summable (b1StationaryDist A lam mu nu) :=
  (b1StationaryDist_summable_and_tsum_eq_one A hlam hmu hnu hlt).1

/-- Normalization `∑' s, b1StationaryDist A lam mu nu s = 1` for `0 < λ < μ`, `0 < ν`. -/
theorem b1StationaryDist_tsum_eq_one (A : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) :
    ∑' s : ActiveState 1, b1StationaryDist A lam mu nu s = 1 :=
  (b1StationaryDist_summable_and_tsum_eq_one A hlam hmu hnu hlt).2

/-- Closed-form `B = 1` stationary distribution packaged as a genuine `PMF (ActiveState 1)`. -/
noncomputable def b1StationaryDistPMF (A : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) : PMF (ActiveState 1) :=
  ⟨fun s ↦ ENNReal.ofReal (b1StationaryDist A lam mu nu s),
    CompleteLattice.summable.hasSum_iff.mpr <| by
      rw [← ENNReal.ofReal_tsum_of_nonneg (b1StationaryDist_nonneg hlam hmu hnu hlt)
        (b1StationaryDist_summable A hlam hmu hnu hlt),
        b1StationaryDist_tsum_eq_one A hlam hmu hnu hlt, ENNReal.ofReal_one]⟩

@[simp]
theorem b1StationaryDistPMF_apply (A : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) (s : ActiveState 1) :
    b1StationaryDistPMF A hlam hmu hnu hlt s =
      ENNReal.ofReal (b1StationaryDist A lam mu nu s) := rfl

/-! ### 3. Global balance equations and identification with `stationaryMeasure A 1` -/

private lemma b1_balance_zero (A : ℕ) {lam mu nu : ℝ} (hmu : 0 < mu) :
    lam * b1StationaryDist A lam mu nu (ActiveState.zero 1) =
      mu * b1StationaryDist A lam mu nu (ActiveState.mkSucc 0 0 (Nat.zero_le 1)) := by
  rw [b1StationaryDist_zero, b1StationaryDist_mkSucc_zero, ite_eq_left rfl]
  field_simp [hmu.ne']

private lemma b1_balance_l0_one (A : ℕ) {lam mu nu : ℝ} (hmu : 0 < mu) (hnu : 0 < nu) :
    (lam + mu) * b1StationaryDist A lam mu nu (ActiveState.mkSucc 0 0 (Nat.zero_le 1)) =
      lam * b1StationaryDist A lam mu nu (ActiveState.zero 1) +
        mu * b1StationaryDist A lam mu nu (ActiveState.mkSucc 1 0 (Nat.zero_le 1)) +
        mu * b1StationaryDist A lam mu nu (ActiveState.mkSucc 0 1 le_rfl) := by
  have hsum := b1StationaryDist_level_sum A lam hmu hnu 1
  rw [ite_eq_left (Nat.succ_pos 0), Nat.sub_self] at hsum
  have hsum_mul := congrArg (fun x ↦ mu * x) hsum
  rw [b1StationaryDist_zero, b1StationaryDist_mkSucc_zero, ite_eq_left rfl]
  have hpow : mu * ((lam / mu) ^ (1 + 1) * (1 - lam / mu)) =
      (lam + mu) * ((lam / mu) * (1 - lam / mu)) - lam * (1 - lam / mu) := by
    simp only [div_pow]; field_simp [hmu.ne']; ring
  linarith [hsum_mul, hpow]

private lemma b1_balance_l1_zero (A : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) :
    (lam + mu + nu) * b1StationaryDist A lam mu nu (ActiveState.mkSucc 0 1 le_rfl) =
      mu * b1StationaryDist A lam mu nu (ActiveState.mkSucc 1 1 le_rfl) +
        (if A = 0 then lam * b1StationaryDist A lam mu nu (ActiveState.mkSucc 0 0 (Nat.zero_le 1))
         else 0) := by
  rw [b1StationaryDist_mkSucc_one, b1StationaryDist_mkSucc_one, b1StationaryDist_mkSucc_zero,
    ite_eq_left rfl]
  have hmu_ne : mu ≠ 0 := hmu.ne'
  have hmn : mu + nu ≠ 0 := (add_pos hmu hnu).ne'
  by_cases hA0 : A = 0
  · subst hA0
    rw [ite_eq_left rfl, ite_eq_right (Nat.lt_irrefl 0), ite_eq_right (by omega : ¬ (1 < 0))]
    simp only [div_pow]; field_simp [hmu_ne, hmn]; ring
  · rw [ite_eq_right hA0, add_zero, ite_eq_left (Nat.pos_of_ne_zero hA0), b1Seq_zero]
    have hmA_ne : b1Seq lam mu nu A ≠ 0 := (b1Seq_pos hlam.le hmu hnu A).ne'
    by_cases hA1 : A = 1
    · subst hA1; rw [ite_eq_right (Nat.lt_irrefl 1), b1Seq_one]; field_simp [hmu_ne, hmn]
    · rw [ite_eq_left (by omega : 1 < A), b1Seq_one]; field_simp [hmu_ne, hmn, hmA_ne]

private lemma b1_balance_l1_succ (A : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (q : ℕ) :
    (lam + mu + nu) * b1StationaryDist A lam mu nu (ActiveState.mkSucc (q + 1) 1 le_rfl) =
      lam * b1StationaryDist A lam mu nu (ActiveState.mkSucc q 1 le_rfl) +
        mu * b1StationaryDist A lam mu nu (ActiveState.mkSucc (q + 2) 1 le_rfl) +
        (if A < q + 2 then
          lam * b1StationaryDist A lam mu nu (ActiveState.mkSucc (q + 1) 0 (Nat.zero_le 1))
         else 0) := by
  have hmu_ne : mu ≠ 0 := hmu.ne'
  have hmn : mu + nu ≠ 0 := (add_pos hmu hnu).ne'
  have hmA_ne : b1Seq lam mu nu A ≠ 0 := (b1Seq_pos hlam.le hmu hnu A).ne'
  rcases lt_trichotomy (q + 1) A with hlt | heq | hgt
  · rw [b1StationaryDist_mkSucc_one, ite_eq_left hlt, b1StationaryDist_mkSucc_one,
      ite_eq_left (by omega : q < A), ite_eq_right (by omega : ¬ (A < q + 2)), add_zero]
    set C : ℝ :=
      (lam / mu) ^ (A + 2) * ((1 - lam / mu) / (mu + nu)) * mu / b1Seq lam mu nu A
    have hq2_eq : b1StationaryDist A lam mu nu (ActiveState.mkSucc (q + 2) 1 le_rfl) =
        b1Seq lam mu nu (q + 2) * C := by
      rw [b1StationaryDist_mkSucc_one]
      by_cases hq2 : q + 2 < A
      · rw [ite_eq_left hq2]; dsimp only [C]; ring
      · rw [ite_eq_right hq2, (by omega : q + 2 = A)]; dsimp only [C]; field_simp [hmA_ne]
    have hrec : (lam + mu + nu) * b1Seq lam mu nu (q + 1) =
        mu * b1Seq lam mu nu (q + 2) + lam * b1Seq lam mu nu q := by
      have hmul := congrArg (fun x ↦ mu * x) (b1Seq_succ_identity lam mu nu q)
      field_simp [hmu_ne] at hmul; linarith
    have hfac : ∀ x : ℝ,
        x * (lam / mu) ^ (A + 2) * ((1 - lam / mu) / (mu + nu)) * mu / b1Seq lam mu nu A =
          x * C := fun x ↦ by dsimp only [C]; ring
    rw [hq2_eq, hfac, hfac]
    calc (lam + mu + nu) * (b1Seq lam mu nu (q + 1) * C)
        = ((lam + mu + nu) * b1Seq lam mu nu (q + 1)) * C := by ring
      _ = (mu * b1Seq lam mu nu (q + 2) + lam * b1Seq lam mu nu q) * C := by rw [hrec]
      _ = lam * (b1Seq lam mu nu q * C) + mu * (b1Seq lam mu nu (q + 2) * C) := by ring
  · rw [b1StationaryDist_mkSucc_one, ite_eq_right heq.not_lt, b1StationaryDist_mkSucc_one,
      ite_eq_left (by omega : q < A), b1StationaryDist_mkSucc_one,
      ite_eq_right (by omega : ¬ (q + 2 < A)), ite_eq_left (by omega : A < q + 2),
      b1StationaryDist_mkSucc_zero, ite_eq_right (Nat.succ_ne_zero q),
      ite_eq_left (by omega : q + 1 < A + 1), ← heq, Nat.add_sub_cancel]
    have hpow1 : (lam / mu) ^ (q + 1 + 2) = (lam / mu) ^ (q + 2) * (lam / mu) := by ring
    have hpow2 : (lam / mu) ^ (q + 2 + 2) = (lam / mu) ^ (q + 2) * (lam / mu) ^ 2 := by ring
    have hpow3 : (lam / mu) ^ (q + 1 + 1) = (lam / mu) ^ (q + 2) := by ring
    rw [hpow1, hpow2, hpow3]; simp only [div_pow]; field_simp [hmu_ne, hmn]; ring
  · rw [b1StationaryDist_mkSucc_one, ite_eq_right (by omega : ¬ (q + 1 < A)),
      b1StationaryDist_mkSucc_one, ite_eq_right (by omega : ¬ (q < A)),
      b1StationaryDist_mkSucc_one, ite_eq_right (by omega : ¬ (q + 2 < A)),
      ite_eq_left (by omega : A < q + 2), b1StationaryDist_mkSucc_zero,
      ite_eq_right (Nat.succ_ne_zero q), ite_eq_right (by omega : ¬ (q + 1 < A + 1))]
    have hpow1 : (lam / mu) ^ (q + 1 + 2) = (lam / mu) ^ (q + 2) * (lam / mu) := by ring
    have hpow2 : (lam / mu) ^ (q + 2 + 2) = (lam / mu) ^ (q + 2) * (lam / mu) ^ 2 := by ring
    rw [hpow1, hpow2]; simp only [div_pow]; field_simp [hmu_ne, hmn]; ring

private lemma b1_balance_l0_ge2 (A : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (q : ℕ) :
    (lam + mu) * b1StationaryDist A lam mu nu (ActiveState.mkSucc (q + 1) 0 (Nat.zero_le 1)) =
      mu * b1StationaryDist A lam mu nu (ActiveState.mkSucc (q + 2) 0 (Nat.zero_le 1)) +
        nu * b1StationaryDist A lam mu nu (ActiveState.mkSucc q 1 le_rfl) +
        (if q + 1 ≤ A then
          lam * b1StationaryDist A lam mu nu (ActiveState.mkSucc q 0 (Nat.zero_le 1))
         else 0) := by
  have hmu_ne : mu ≠ 0 := hmu.ne'
  have hlv_curr := b1StationaryDist_level_sum A lam hmu hnu (q + 1)
  rw [ite_eq_left (Nat.succ_pos q), Nat.add_sub_cancel] at hlv_curr
  have hlv_next := b1StationaryDist_level_sum A lam hmu hnu (q + 2)
  rw [ite_eq_left (Nat.succ_pos (q + 1)), (by omega : q + 2 - 1 = q + 1)] at hlv_next
  have hpow_alg : (lam + mu) * ((lam / mu) ^ (q + 1 + 1) * (1 - lam / mu)) =
      mu * ((lam / mu) ^ (q + 2 + 1) * (1 - lam / mu)) +
        lam * ((lam / mu) ^ (q + 1) * (1 - lam / mu)) := by
    have h1 : (lam / mu) ^ (q + 1 + 1) = (lam / mu) ^ (q + 1) * (lam / mu) := by ring
    have h2 : (lam / mu) ^ (q + 2 + 1) = (lam / mu) ^ (q + 1) * (lam / mu) ^ 2 := by ring
    rw [h1, h2]; simp only [div_pow]; field_simp [hmu_ne]
  cases q with
  | zero =>
    have hbal := b1_balance_l1_zero A hlam hmu hnu
    have hprev := b1StationaryDist_level_sum A lam hmu hnu 0
    rw [ite_eq_right (Nat.lt_irrefl 0), add_zero] at hprev
    by_cases hA : A = 0
    · subst hA; rw [ite_eq_right (by omega : ¬ ((1 : ℕ) ≤ 0)), add_zero]
      rw [ite_eq_left rfl] at hbal
      linear_combination (lam + mu) * hlv_curr - mu * hlv_next - lam * hprev + hpow_alg - hbal
    · rw [ite_eq_left (by omega : 1 ≤ A)]; rw [ite_eq_right hA] at hbal
      linear_combination (lam + mu) * hlv_curr - mu * hlv_next - lam * hprev + hpow_alg - hbal
  | succ k =>
    have hbal := b1_balance_l1_succ A hlam hmu hnu k
    have hlv_prev := b1StationaryDist_level_sum A lam hmu hnu (k + 1)
    rw [ite_eq_left (Nat.succ_pos k), Nat.add_sub_cancel] at hlv_prev
    by_cases hle : k + 1 + 1 ≤ A
    · rw [ite_eq_left hle]; rw [ite_eq_right (by omega : ¬ (A < k + 2))] at hbal
      linear_combination (lam + mu) * hlv_curr - mu * hlv_next - lam * hlv_prev + hpow_alg - hbal
    · rw [ite_eq_right hle, add_zero]; rw [ite_eq_left (by omega : A < k + 2)] at hbal
      linear_combination (lam + mu) * hlv_curr - mu * hlv_next - lam * hlv_prev + hpow_alg - hbal

private lemma exitRate_b1_eq {B : ℕ} (lam mu nu : ℝ) (s : ActiveState B) :
    exitRate lam mu nu s =
      lam + (if s ≠ ActiveState.zero B then mu else 0) +
        (if 0 < s.1.2 then (s.1.2 : ℝ) * nu else 0) := rfl

private lemma activeState_ne_zero_iff (x : ActiveState 1) : x ≠ ActiveState.zero 1 ↔ x.1.1 ≠ 0 :=
  ⟨fun hx h0 ↦ hx (Subtype.ext (Prod.ext h0 (x.lounge_eq_zero_of_queue_zero h0))),
   fun h0 hx ↦ h0 (by
     have h1 := congrArg (fun z : ActiveState 1 ↦ z.1.1) hx
     rwa [ActiveState.zero_val] at h1)⟩

private lemma eq_arrivalTarget_b1_iff {A : ℕ} {x y : ActiveState 1} :
    y = arrivalTarget A 1 x ↔
      (A < y.1.1 ∧ y.1.2 = 1 ∧ x.1 = (y.1.1, 0)) ∨
        ((y.1.2 = 0 → y.1.1 ≤ A + 1) ∧ 1 ≤ y.1.1 ∧ x.1 = (y.1.1 - 1, y.1.2)) := by
  constructor
  · intro h
    have h1 := congrArg Subtype.val h; rw [arrivalTarget_eq] at h1
    by_cases hc : A < x.1.1 ∧ x.1.2 < 1
    · rw [ite_eq_left hc] at h1; rcases Prod.ext_iff.mp h1 with ⟨hf, hs⟩; dsimp only at hf hs
      have hx2 : x.1.2 = 0 := by have := x.2.1; omega
      exact Or.inl ⟨by omega, by omega, Prod.ext (by omega) (by omega)⟩
    · rw [ite_eq_right hc] at h1; rcases Prod.ext_iff.mp h1 with ⟨hf, hs⟩; dsimp only at hf hs
      exact Or.inr ⟨fun hy0 ↦ by omega, by omega, Prod.ext (by omega) (by omega)⟩
  · rintro (⟨hA, hy1, hx1⟩ | ⟨hA, hy1, hx1⟩) <;>
      rcases Prod.ext_iff.mp hx1 with ⟨hf, hs⟩ <;> dsimp only at hf hs
    · refine Subtype.ext ?_; rw [arrivalTarget_eq, ite_eq_left ⟨by omega, by omega⟩]
      exact Prod.ext (by omega) (by omega)
    · have hnot : ¬ (A < x.1.1 ∧ x.1.2 < 1) := fun ⟨hAx, hx2⟩ ↦ by
        have := hA (by have := y.2.1; omega); omega
      refine Subtype.ext ?_; rw [arrivalTarget_eq, ite_eq_right hnot]
      exact Prod.ext (by omega) (by omega)

private lemma ne_zero_and_eq_serviceTarget_b1_iff {x y : ActiveState 1} :
    (x ≠ ActiveState.zero 1 ∧ y = serviceTarget 1 x) ↔
      (y.1 = (1, 0) ∧ x.1 = (1, 1)) ∨ x.1 = (y.1.1 + 1, y.1.2) := by
  constructor
  · rintro ⟨hx0, h⟩
    have hxq : x.1.1 ≠ 0 := (activeState_ne_zero_iff x).mp hx0
    have h1 := congrArg Subtype.val h; rw [serviceTarget_eq, ite_eq_right hxq] at h1
    by_cases h1l : 0 < x.1.2 ∧ x.1.1 = 1
    · rw [ite_eq_left h1l] at h1; rcases Prod.ext_iff.mp h1 with ⟨hf, hs⟩; dsimp only at hf hs
      have hx2 : x.1.2 = 1 := by have := x.2.1; omega
      exact Or.inl ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩
    · rw [ite_eq_right h1l] at h1; rcases Prod.ext_iff.mp h1 with ⟨hf, hs⟩; dsimp only at hf hs
      exact Or.inr (Prod.ext (by omega) (by omega))
  · rintro (⟨hy1, hx1⟩ | hx1)
    · rcases Prod.ext_iff.mp hy1 with ⟨y1, y2⟩; rcases Prod.ext_iff.mp hx1 with ⟨x1, x2⟩
      dsimp only at y1 y2 x1 x2
      refine ⟨(activeState_ne_zero_iff x).mpr (by omega), Subtype.ext ?_⟩
      rw [serviceTarget_eq, ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]
      exact Prod.ext (by omega) (by omega)
    · rcases Prod.ext_iff.mp hx1 with ⟨x1, x2⟩; dsimp only at x1 x2
      have hnot : ¬ (0 < x.1.2 ∧ x.1.1 = 1) := fun ⟨hx2, hx1'⟩ ↦ by
        have := y.lounge_eq_zero_of_queue_zero (by omega); omega
      refine ⟨(activeState_ne_zero_iff x).mpr (by omega), Subtype.ext ?_⟩
      rw [serviceTarget_eq, ite_eq_right (by omega), ite_eq_right hnot]
      exact Prod.ext (by omega) (by omega)

private lemma lounge_pos_and_eq_loungeReturnTarget_b1_iff {x y : ActiveState 1} :
    (0 < x.1.2 ∧ y = loungeReturnTarget 1 x) ↔
      y.1.2 = 0 ∧ 2 ≤ y.1.1 ∧ x.1 = (y.1.1 - 1, 1) := by
  constructor
  · rintro ⟨hxl, h⟩
    have hx2 : x.1.2 = 1 := by have := x.2.1; omega
    have hxq : 1 ≤ x.1.1 :=
      Nat.pos_of_ne_zero fun h0 ↦ by have := x.lounge_eq_zero_of_queue_zero h0; omega
    have h1 := congrArg Subtype.val h; rw [loungeReturnTarget_eq, ite_eq_left hxl] at h1
    rcases Prod.ext_iff.mp h1 with ⟨hf, hs⟩; dsimp only at hf hs
    exact ⟨by omega, by omega, Prod.ext (by omega) (by omega)⟩
  · rintro ⟨hy2, hy1, hx1⟩
    rcases Prod.ext_iff.mp hx1 with ⟨x1, x2⟩; dsimp only at x1 x2
    refine ⟨by omega, Subtype.ext ?_⟩
    rw [loungeReturnTarget_eq, ite_eq_left (by omega)]
    exact Prod.ext (by omega) (by omega)

private def b1PredSupport (y : ActiveState 1) : Finset (ActiveState 1) :=
  {y, ActiveState.zero 1, ActiveState.mkSucc 0 1 le_rfl,
    ActiveState.mkSucc y.1.1 y.1.2 y.2.1,
    ActiveState.mkSucc (y.1.1 - 1) 0 (Nat.zero_le 1),
    ActiveState.mkSucc (y.1.1 - 2) 0 (Nat.zero_le 1),
    ActiveState.mkSucc (y.1.1 - 2) 1 le_rfl}

private lemma mem_b1PredSupport_self (y : ActiveState 1) : y ∈ b1PredSupport y := by
  simp [b1PredSupport]

private lemma queueLoungeRate_b1_eq_zero_of_notMem_support {A : ℕ} (lam mu nu : ℝ)
    {x y : ActiveState 1} (hx : x ∉ b1PredSupport y) :
    queueLoungeRate A 1 lam mu nu x y = 0 := by
  have hxy : x ≠ y := fun h ↦ hx (h ▸ mem_b1PredSupport_self y)
  have hmem : ∀ z ∈ b1PredSupport y, x.1 ≠ z.1 := fun z hz hxz ↦ hx (Subtype.ext hxz ▸ hz)
  have hnot_arr : y ≠ arrivalTarget A 1 x := by
    rw [ne_eq, eq_arrivalTarget_b1_iff]
    rintro (⟨_, hy1, hx1⟩ | ⟨_, hy1, hx1⟩)
    · have hq : 1 ≤ y.1.1 :=
        Nat.pos_of_ne_zero fun h0 ↦ by have := y.lounge_eq_zero_of_queue_zero h0; omega
      apply hmem (ActiveState.mkSucc (y.1.1 - 1) 0 (Nat.zero_le 1)) (by simp [b1PredSupport])
      rw [hx1, ActiveState.mkSucc_val, Nat.sub_add_cancel hq]
    · by_cases hy1' : y.1.1 = 1
      · have := congrArg Prod.fst hx1; dsimp only at this
        apply hmem (ActiveState.zero 1) (by simp [b1PredSupport])
        rw [ActiveState.zero_val]
        exact Prod.ext (by omega) (x.lounge_eq_zero_of_queue_zero (by omega))
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp y.2.1 with hy0 | hy1''
        · apply hmem (ActiveState.mkSucc (y.1.1 - 2) 0 (Nat.zero_le 1)) (by simp [b1PredSupport])
          rw [hx1, ActiveState.mkSucc_val]; exact Prod.ext (by omega) hy0
        · apply hmem (ActiveState.mkSucc (y.1.1 - 2) 1 le_rfl) (by simp [b1PredSupport])
          rw [hx1, ActiveState.mkSucc_val]; exact Prod.ext (by omega) hy1''
  have hnot_srv : ¬ (x ≠ ActiveState.zero 1 ∧ y = serviceTarget 1 x) := by
    rw [ne_zero_and_eq_serviceTarget_b1_iff]
    rintro (⟨_, hx1⟩ | hx1)
    · apply hmem (ActiveState.mkSucc 0 1 le_rfl) (by simp [b1PredSupport])
      rw [hx1, ActiveState.mkSucc_val]
    · apply hmem (ActiveState.mkSucc y.1.1 y.1.2 y.2.1) (by simp [b1PredSupport])
      rw [hx1, ActiveState.mkSucc_val]
  have hnot_ret : ¬ (0 < x.1.2 ∧ y = loungeReturnTarget 1 x) := by
    rw [lounge_pos_and_eq_loungeReturnTarget_b1_iff]
    rintro ⟨_, _, hx1⟩
    apply hmem (ActiveState.mkSucc (y.1.1 - 2) 1 le_rfl) (by simp [b1PredSupport])
    rw [hx1, ActiveState.mkSucc_val]; exact Prod.ext (by omega) rfl
  rw [queueLoungeRate_def, ite_eq_right hxy,
    ite_eq_right hnot_arr, ite_eq_right hnot_srv, ite_eq_right hnot_ret]; ring

private lemma sum_b1PredSupport_ite_val {y x₀ : ActiveState 1}
    (hx₀ : x₀ ∈ (b1PredSupport y).erase y) (P : ActiveState 1 → Prop) [DecidablePred P]
    (hP : ∀ x, P x ↔ x.1 = x₀.1) (g : ActiveState 1 → ℝ) :
    (∑ x ∈ (b1PredSupport y).erase y, if P x then g x else 0) = g x₀ := by
  rw [Finset.sum_eq_single x₀]
  · exact ite_eq_left ((hP x₀).mpr rfl)
  · intro x _ hne; exact ite_eq_right fun h ↦ hne (Subtype.ext ((hP x).mp h))
  · intro h; exact absurd hx₀ h

private lemma sum_b1PredSupport_disj {y : ActiveState 1}
    (P Q R : ActiveState 1 → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hiff : ∀ x, P x ↔ Q x ∨ R x) (hdisj : ∀ x, ¬ (Q x ∧ R x)) (g : ActiveState 1 → ℝ) :
    (∑ x ∈ (b1PredSupport y).erase y, if P x then g x else 0) =
      (∑ x ∈ (b1PredSupport y).erase y, if Q x then g x else 0) +
      (∑ x ∈ (b1PredSupport y).erase y, if R x then g x else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hq : Q x <;> by_cases hr : R x
  · exact absurd ⟨hq, hr⟩ (hdisj x)
  · simp [hiff x, hq, hr]
  · simp [hiff x, hq, hr]
  · simp [hiff x, hq, hr]

private def b1QueuePred (y : ActiveState 1) : ActiveState 1 :=
  if 2 ≤ y.1.1 then ActiveState.mkSucc (y.1.1 - 2) y.1.2 y.2.1 else ActiveState.zero 1

private lemma b1QueuePred_mem_erase {y : ActiveState 1}
    (hy1 : 1 ≤ y.1.1) (hnot : ¬ (y.1.1 = 1 ∧ y.1.2 = 1)) :
    b1QueuePred y ∈ (b1PredSupport y).erase y ∧ (b1QueuePred y).1 = (y.1.1 - 1, y.1.2) := by
  have hval : (b1QueuePred y).1 = (y.1.1 - 1, y.1.2) := by
    dsimp only [b1QueuePred]
    split_ifs with h2
    · rw [ActiveState.mkSucc_val]; exact Prod.ext (by omega) rfl
    · rw [ActiveState.zero_val]
      have hy2 : y.1.2 = 0 := by have := y.2.1; omega
      exact Prod.ext (by omega) hy2.symm
  refine ⟨Finset.mem_erase.mpr ⟨fun h ↦ ?_, ?_⟩, hval⟩
  · have h1 := congrArg (fun z : ActiveState 1 ↦ z.1.1) h; rw [hval] at h1; dsimp only at h1; omega
  · dsimp only [b1QueuePred]
    split_ifs with h2
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp y.2.1 with hy0 | hy1'
      · have heq : ActiveState.mkSucc (y.1.1 - 2) y.1.2 y.2.1 =
            ActiveState.mkSucc (y.1.1 - 2) 0 (Nat.zero_le 1) := by
          ext <;> simp [ActiveState.mkSucc_val, hy0]
        rw [heq]; simp [b1PredSupport]
      · have heq : ActiveState.mkSucc (y.1.1 - 2) y.1.2 y.2.1 =
            ActiveState.mkSucc (y.1.1 - 2) 1 le_rfl := by
          ext <;> simp [ActiveState.mkSucc_val, hy1']
        rw [heq]; simp [b1PredSupport]
    · simp [b1PredSupport]

private lemma b1_arrival_flux_eq (A : ℕ) (lam mu nu : ℝ) (y : ActiveState 1) :
    (∑ x ∈ (b1PredSupport y).erase y,
      if y = arrivalTarget A 1 x then b1StationaryDist A lam mu nu x * lam else 0) =
      (if A < y.1.1 ∧ y.1.2 = 1 then
        b1StationaryDist A lam mu nu (ActiveState.mkSucc (y.1.1 - 1) 0 (Nat.zero_le 1)) * lam
      else 0) +
      (if (y.1.2 = 0 → y.1.1 ≤ A + 1) ∧ 1 ≤ y.1.1 ∧ ¬ (y.1.1 = 1 ∧ y.1.2 = 1) then
        b1StationaryDist A lam mu nu (b1QueuePred y) * lam
      else 0) := by
  classical
  rw [sum_b1PredSupport_disj _
    (fun x ↦ A < y.1.1 ∧ y.1.2 = 1 ∧ x.1 = (y.1.1, 0))
    (fun x ↦ (y.1.2 = 0 → y.1.1 ≤ A + 1) ∧ 1 ≤ y.1.1 ∧ x.1 = (y.1.1 - 1, y.1.2))
    (fun _ ↦ eq_arrivalTarget_b1_iff)
    (fun x ⟨h1, h2⟩ ↦ by
      have := congrArg Prod.fst h1.2.2; have := congrArg Prod.fst h2.2.2; dsimp at *; omega)]
  congr 1
  · by_cases hc : A < y.1.1 ∧ y.1.2 = 1
    · rw [ite_eq_left hc]
      let x₀ := ActiveState.mkSucc (y.1.1 - 1) 0 (Nat.zero_le 1)
      have hq : 1 ≤ y.1.1 :=
        Nat.pos_of_ne_zero fun h0 ↦ by have := y.lounge_eq_zero_of_queue_zero h0; omega
      have hx₀_val : x₀.1 = (y.1.1, 0) := by rw [ActiveState.mkSucc_val, Nat.sub_add_cancel hq]
      have hx₀_mem : x₀ ∈ (b1PredSupport y).erase y := by
        refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, by simp [x₀, b1PredSupport]⟩
        have := congrArg (fun z : ActiveState 1 ↦ z.1.2) h; rw [hx₀_val] at this; dsimp at this
        omega
      exact sum_b1PredSupport_ite_val hx₀_mem _ (fun _ ↦ by
        rw [hx₀_val]; exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hc.1, hc.2, h⟩⟩) _
    · rw [ite_eq_right hc]
      exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun h ↦ hc ⟨h.1, h.2.1⟩
  · by_cases hc : (y.1.2 = 0 → y.1.1 ≤ A + 1) ∧ 1 ≤ y.1.1 ∧ ¬ (y.1.1 = 1 ∧ y.1.2 = 1)
    · rw [ite_eq_left hc]
      obtain ⟨hx₀_mem, hx₀_val⟩ := b1QueuePred_mem_erase hc.2.1 hc.2.2
      exact sum_b1PredSupport_ite_val hx₀_mem _ (fun _ ↦ by
        rw [hx₀_val]; exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hc.1, hc.2.1, h⟩⟩) _
    · rw [ite_eq_right hc]
      refine Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun h ↦ hc ⟨h.1, h.2.1, fun h11 ↦ ?_⟩
      have hx0 : x.1.1 = 0 := by have := congrArg Prod.fst h.2.2; dsimp only at this; omega
      have hx2 := x.lounge_eq_zero_of_queue_zero hx0
      have := congrArg Prod.snd h.2.2; dsimp only at this; omega

private lemma b1_service_flux_eq (A : ℕ) (lam mu nu : ℝ) (y : ActiveState 1) :
    (∑ x ∈ (b1PredSupport y).erase y,
      if x ≠ ActiveState.zero 1 ∧ y = serviceTarget 1 x then
        b1StationaryDist A lam mu nu x * mu
      else 0) =
      (if y.1 = (1, 0) then
        b1StationaryDist A lam mu nu (ActiveState.mkSucc 0 1 le_rfl) * mu
      else 0) +
      b1StationaryDist A lam mu nu (ActiveState.mkSucc y.1.1 y.1.2 y.2.1) * mu := by
  classical
  rw [sum_b1PredSupport_disj _
    (fun x ↦ y.1 = (1, 0) ∧ x.1 = (1, 1)) (fun x ↦ x.1 = (y.1.1 + 1, y.1.2))
    (fun _ ↦ ne_zero_and_eq_serviceTarget_b1_iff)
    (fun x ⟨h1, h2⟩ ↦ by
      have := congrArg Prod.fst h1.1; have := congrArg Prod.fst h1.2
      have := congrArg Prod.fst h2; dsimp at *; omega)]
  congr 1
  · by_cases hy : y.1 = (1, 0)
    · rw [ite_eq_left hy]
      let x₀ := ActiveState.mkSucc 0 1 le_rfl
      have hx₀_mem : x₀ ∈ (b1PredSupport y).erase y := by
        refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, by simp [x₀, b1PredSupport]⟩
        have := congrArg (fun z : ActiveState 1 ↦ z.1.2) h
        rw [hy, ActiveState.mkSucc_val] at this; dsimp only at this; omega
      exact sum_b1PredSupport_ite_val hx₀_mem _ (fun _ ↦ by
        rw [ActiveState.mkSucc_val]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hy, h⟩⟩) _
    · rw [ite_eq_right hy]
      exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun h ↦ hy h.1
  · let x₁ := ActiveState.mkSucc y.1.1 y.1.2 y.2.1
    have hx₁_mem : x₁ ∈ (b1PredSupport y).erase y := by
      refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, by simp [x₁, b1PredSupport]⟩
      have := congrArg (fun z : ActiveState 1 ↦ z.1.1) h
      rw [ActiveState.mkSucc_val] at this; dsimp only at this; omega
    exact sum_b1PredSupport_ite_val hx₁_mem _ (fun _ ↦ by rw [ActiveState.mkSucc_val]) _

private lemma b1_lounge_flux_eq (A : ℕ) (lam mu nu : ℝ) (y : ActiveState 1) :
    (∑ x ∈ (b1PredSupport y).erase y,
      if 0 < x.1.2 ∧ y = loungeReturnTarget 1 x then
        b1StationaryDist A lam mu nu x * ((x.1.2 : ℝ) * nu)
      else 0) =
      if y.1.2 = 0 ∧ 2 ≤ y.1.1 then
        b1StationaryDist A lam mu nu (ActiveState.mkSucc (y.1.1 - 2) 1 le_rfl) * nu
      else 0 := by
  by_cases hy : y.1.2 = 0 ∧ 2 ≤ y.1.1
  · rw [ite_eq_left hy]
    let x₀ := ActiveState.mkSucc (y.1.1 - 2) 1 le_rfl
    have hx₀_val : x₀.1 = (y.1.1 - 1, 1) := by
      rw [ActiveState.mkSucc_val]; exact Prod.ext (by omega) rfl
    have hx₀_mem : x₀ ∈ (b1PredSupport y).erase y := by
      refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, by simp [x₀, b1PredSupport]⟩
      have := congrArg (fun z : ActiveState 1 ↦ z.1.2) h
      rw [hx₀_val] at this; dsimp only at this; omega
    refine (sum_b1PredSupport_ite_val hx₀_mem _ (fun x ↦ ?_)
      (fun x ↦ b1StationaryDist A lam mu nu x * ((x.1.2 : ℝ) * nu))).trans ?_
    · rw [lounge_pos_and_eq_loungeReturnTarget_b1_iff, hx₀_val]
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hy.1, hy.2, h⟩⟩
    · simp [x₀, ActiveState.mkSucc_val]
  · rw [ite_eq_right hy]
    refine Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun h ↦ hy ?_
    have h' := lounge_pos_and_eq_loungeReturnTarget_b1_iff.mp h
    exact ⟨h'.1, h'.2.1⟩

private lemma b1_incoming_flux_eq (A : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (y : ActiveState 1) :
    ∑ x ∈ (b1PredSupport y).erase y,
      b1StationaryDist A lam mu nu x * queueLoungeRate A 1 lam mu nu x y =
      b1StationaryDist A lam mu nu y * exitRate lam mu nu y := by
  have hsum : ∑ x ∈ (b1PredSupport y).erase y,
        b1StationaryDist A lam mu nu x * queueLoungeRate A 1 lam mu nu x y =
      (∑ x ∈ (b1PredSupport y).erase y,
        if y = arrivalTarget A 1 x then b1StationaryDist A lam mu nu x * lam else 0) +
      (∑ x ∈ (b1PredSupport y).erase y,
        if x ≠ ActiveState.zero 1 ∧ y = serviceTarget 1 x then
          b1StationaryDist A lam mu nu x * mu else 0) +
      (∑ x ∈ (b1PredSupport y).erase y,
        if 0 < x.1.2 ∧ y = loungeReturnTarget 1 x then
          b1StationaryDist A lam mu nu x * ((x.1.2 : ℝ) * nu) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [queueLoungeRate_def, ite_eq_right (Finset.ne_of_mem_erase hx)]
    split_ifs <;> ring
  rw [hsum, b1_arrival_flux_eq, b1_service_flux_eq, b1_lounge_flux_eq]
  rcases Nat.eq_zero_or_pos y.1.1 with hq0 | hqpos
  · have hy0 : y = ActiveState.zero 1 := by
      ext <;> simp [ActiveState.zero_val, hq0, y.lounge_eq_zero_of_queue_zero hq0]
    subst hy0
    rw [exitRate_b1_eq, ite_eq_right (not_not.mpr rfl)]
    have h10 : ¬ (1 ≤ (0 : ℕ)) := by omega
    have h20 : ¬ (2 ≤ (0 : ℕ)) := by omega
    simp only [ActiveState.zero_val, h10, h20, Nat.zero_ne_one, Nat.lt_irrefl, Prod.mk.injEq,
      and_false, false_and, ↓reduceIte, zero_add, add_zero]
    linarith [b1_balance_zero A hmu (lam := lam) (nu := nu)]
  · obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero hqpos.ne'
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp y.2.1 with hl0 | hl1
    · have hy_eq : y = ActiveState.mkSucc q' 0 (Nat.zero_le 1) := by
        ext <;> simp [ActiveState.mkSucc_val, hq', hl0]
      subst hy_eq
      have hy_ne0 : ActiveState.mkSucc q' 0 (Nat.zero_le 1) ≠ ActiveState.zero 1 :=
        (activeState_ne_zero_iff _).mpr (by rw [ActiveState.mkSucc_val]; exact Nat.succ_ne_zero q')
      rw [exitRate_b1_eq, ite_eq_left hy_ne0]
      cases q' with
      | zero =>
        have hp : b1QueuePred (ActiveState.mkSucc 0 0 (Nat.zero_le 1)) = ActiveState.zero 1 := by
          simp [b1QueuePred, ActiveState.mkSucc_val]
        have h21 : ¬ (2 ≤ 0 + 1) := by omega
        simp only [ActiveState.mkSucc_val, hp, h21, Nat.zero_ne_one, Nat.le_refl,
          Nat.succ_le_succ_iff, Nat.zero_le, Nat.lt_irrefl, and_false, and_true, true_implies,
          not_false_eq_true, ↓reduceIte, zero_add, add_zero]
        linarith [b1_balance_l0_one A hmu hnu (lam := lam)]
      | succ k =>
        have hp : b1QueuePred (ActiveState.mkSucc (k + 1) 0 (Nat.zero_le 1)) =
            ActiveState.mkSucc k 0 (Nat.zero_le 1) := by simp [b1QueuePred, ActiveState.mkSucc_val]
        have hbal := b1_balance_l0_ge2 A hlam hmu hnu k
        have h1k : 1 ≤ k + 1 + 1 := by omega
        have h2k : 2 ≤ k + 1 + 1 := by omega
        have hnk : k + 1 + 1 ≠ 1 := by omega
        have hsub : k + 1 + 1 - 2 = k := by omega
        by_cases hle : k + 1 ≤ A
        · have hkA : k + 1 + 1 ≤ A + 1 := by omega
          simp only [ActiveState.mkSucc_val, hp, h1k, h2k, hnk, hsub, hkA, Nat.zero_ne_one,
            Nat.lt_irrefl, Prod.mk.injEq, and_false, and_true, true_implies, not_false_eq_true,
            ↓reduceIte, zero_add, add_zero]
          rw [ite_eq_left hle] at hbal; linarith
        · have hkA : ¬ (k + 1 + 1 ≤ A + 1) := by omega
          simp only [ActiveState.mkSucc_val, h1k, h2k, hnk, hsub, hkA, Nat.zero_ne_one,
            Nat.lt_irrefl, Prod.mk.injEq, and_false, and_true, true_implies, not_false_eq_true,
            ↓reduceIte, zero_add, add_zero]
          rw [ite_eq_right hle, add_zero] at hbal; linarith
    · have hy_eq : y = ActiveState.mkSucc q' 1 le_rfl := by
        ext <;> simp [ActiveState.mkSucc_val, hq', hl1]
      subst hy_eq
      have hy_ne0 : ActiveState.mkSucc q' 1 le_rfl ≠ ActiveState.zero 1 :=
        (activeState_ne_zero_iff _).mpr (by rw [ActiveState.mkSucc_val]; exact Nat.succ_ne_zero q')
      rw [exitRate_b1_eq, ite_eq_left hy_ne0]
      cases q' with
      | zero =>
        have hbal := b1_balance_l1_zero A hlam hmu hnu
        by_cases hA : A = 0
        · have hltA : A < 0 + 1 := by omega
          have hsub : 0 + 1 - 1 = 0 := rfl
          simp only [ActiveState.mkSucc_val, hltA, hsub, Nat.one_ne_zero, Nat.le_refl,
            Nat.zero_lt_one, Prod.mk.injEq, false_and, and_false, and_true, false_implies,
            not_true_eq_false, Nat.cast_one, one_mul, ↓reduceIte, add_zero, zero_add]
          rw [ite_eq_left hA] at hbal; linarith
        · have hltA : ¬ (A < 0 + 1) := by omega
          simp only [ActiveState.mkSucc_val, hltA, Nat.one_ne_zero, Nat.le_refl, Nat.zero_lt_one,
            Prod.mk.injEq, false_and, and_false, and_true, false_implies, not_true_eq_false,
            Nat.cast_one, one_mul, ↓reduceIte, add_zero, zero_add]
          rw [ite_eq_right hA, add_zero] at hbal; linarith
      | succ k =>
        have hp : b1QueuePred (ActiveState.mkSucc (k + 1) 1 le_rfl) =
            ActiveState.mkSucc k 1 le_rfl := by simp [b1QueuePred, ActiveState.mkSucc_val]
        have hbal := b1_balance_l1_succ A hlam hmu hnu k
        have h1k : 1 ≤ k + 1 + 1 := by omega
        have hnk : k + 1 + 1 ≠ 1 := by omega
        by_cases hltA : A < k + 2
        · have hA' : A < k + 1 + 1 := by omega
          have hsub : k + 1 + 1 - 1 = k + 1 := by omega
          simp only [ActiveState.mkSucc_val, hp, hA', h1k, hnk, hsub, Nat.one_ne_zero,
            Nat.zero_lt_one, Prod.mk.injEq, false_and, and_false, and_true, false_implies,
            not_false_eq_true, Nat.cast_one, one_mul, ↓reduceIte, zero_add, add_zero]
          rw [ite_eq_left hltA] at hbal; linarith
        · have hA' : ¬ (A < k + 1 + 1) := by omega
          simp only [ActiveState.mkSucc_val, hp, hA', h1k, hnk, Nat.one_ne_zero, Nat.zero_lt_one,
            Prod.mk.injEq, false_and, and_false, and_true, false_implies, not_false_eq_true,
            Nat.cast_one, one_mul, ↓reduceIte, zero_add, add_zero]
          rw [ite_eq_right hltA, add_zero] at hbal; linarith

/-- Exact global balance for `b1StationaryDistPMF` under the uniformized `queueLoungeKernel A 1`
for all `A : ℕ` and `0 < λ < μ`, `0 < ν`. -/
theorem b1StationaryDist_invariant (A : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) :
    (queueLoungeKernel A 1 hlam.le hmu.le hnu.le).Invariant
      (b1StationaryDistPMF A hlam hmu hnu hlt).toMeasure := by
  rw [Kernel.invariant_iff_singleton]
  intro y
  have hterm : ∀ x : ActiveState 1,
      (b1StationaryDistPMF A hlam hmu hnu hlt).toMeasure {x} *
        queueLoungeKernel A 1 hlam.le hmu.le hnu.le x {y} =
      ENNReal.ofReal
        (b1StationaryDist A lam mu nu x * queueLoungeStepWeight A 1 lam mu nu x y) := by
    intro x
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      b1StationaryDistPMF_apply, queueLoungeKernel_apply_singleton,
      ← ENNReal.ofReal_mul (b1StationaryDist_nonneg hlam hmu hnu hlt x)]
  simp_rw [hterm]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), b1StationaryDistPMF_apply]
  have hsupp : ∀ x ∉ b1PredSupport y,
      ENNReal.ofReal
        (b1StationaryDist A lam mu nu x * queueLoungeStepWeight A 1 lam mu nu x y) = 0 := by
    intro x hx
    have hxy : x ≠ y := fun h ↦ hx (h ▸ mem_b1PredSupport_self y)
    rw [queueLoungeStepWeight_def, ite_eq_right hxy.symm,
      queueLoungeRate_b1_eq_zero_of_notMem_support lam mu nu hx, zero_div, mul_zero,
      ENNReal.ofReal_zero]
  rw [tsum_eq_sum hsupp, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ mul_nonneg
    (b1StationaryDist_nonneg hlam hmu hnu hlt x)
    (queueLoungeStepWeight_nonneg hlam.le hmu.le hnu.le x y))]
  congr 1
  have hγ : queueLoungeUnifRate 1 lam mu nu ≠ 0 :=
    (queueLoungeUnifRate_pos hlam.le hmu.le hnu.le).ne'
  rw [← Finset.add_sum_erase (b1PredSupport y) _ (mem_b1PredSupport_self y),
    queueLoungeStepWeight_def, ite_eq_left rfl]
  have hrest : ∑ x ∈ (b1PredSupport y).erase y,
        b1StationaryDist A lam mu nu x * queueLoungeStepWeight A 1 lam mu nu x y =
      (∑ x ∈ (b1PredSupport y).erase y,
        b1StationaryDist A lam mu nu x * queueLoungeRate A 1 lam mu nu x y) /
        queueLoungeUnifRate 1 lam mu nu := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [queueLoungeStepWeight_def, ite_eq_right (Finset.ne_of_mem_erase hx).symm, mul_div_assoc']
  rw [hrest, b1_incoming_flux_eq A hlam hmu hnu y]
  field_simp [hγ]
  ring

/-- Identification of `stationaryMeasure A 1` with `b1StationaryDistPMF` under `0 < λ < μ` and
`0 < ν`. -/
theorem stationaryMeasure_b1_eq (A : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) :
    stationaryMeasure A 1 hlam hmu hnu hlt =
      (b1StationaryDistPMF A hlam hmu hnu hlt).toMeasure :=
  (stationaryMeasure_unique A 1 hlam hmu hnu hlt inferInstance
    (b1StationaryDist_invariant A hlam hmu hnu hlt)).symm

/-- Pointwise stationary state probability evaluation for `B = 1` under `0 < λ < μ` and
`0 < ν`. -/
theorem stateProb_stationaryMeasure_b1_eq (A : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu)
    (s : ActiveState 1) :
    stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) s.1.1 s.1.2 =
      b1StationaryDist A lam mu nu s := by
  rw [stationaryMeasure_b1_eq A hlam hmu hnu hlt, stateProb_of_valid _ s.2, Measure.real_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), b1StationaryDistPMF_apply,
    ENNReal.toReal_ofReal (b1StationaryDist_nonneg hlam hmu hnu hlt _)]

/-- Tail ratio identity for `stationaryMeasure A 1` under `0 < λ < μ`, `0 < ν`, and `A + 1 ≤ q`:
`π_{q + 1, 0} / π_{q, 1} = ν / μ`. -/
theorem stateProb_b1_ratio_eq {A q : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) (hq : A + 1 ≤ q) :
    stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) (q + 1) 0 /
      stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) q 1 = nu / mu := by
  have h1 := stateProb_stationaryMeasure_b1_eq A hlam hmu hnu hlt
    (ActiveState.mkSucc q 0 (Nat.zero_le 1))
  have h2 := stateProb_stationaryMeasure_b1_eq A hlam hmu hnu hlt
    (ActiveState.mkSucc (q - 1) 1 le_rfl)
  rw [ActiveState.mkSucc_val] at h1 h2
  have hqsub : q - 1 + 1 = q := Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left 1 A) hq)
  rw [hqsub] at h2
  change stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) (q + 1) 0 = _ at h1
  change stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) q 1 = _ at h2
  rw [h1, h2]
  exact b1StationaryDist_ratio_eq hlam hmu hnu hlt hq

/-- Tail global balance equation for `B = 1`, `l = 0`, `0 < λ < μ`, `0 < ν`, and `A + 1 ≤ q`:
`π_{q + 2, 0} = ((λ + μ + ν) / μ) * π_{q + 1, 0} - (ν / μ) * ρ ^ (q + 1) * (1 - ρ)`. -/
theorem stateProb_b1_tail_balance_zero {A q : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) (hq : A + 1 ≤ q) :
    stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) (q + 2) 0 =
      ((lam + mu + nu) / mu) *
        stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) (q + 1) 0 -
      (nu / mu) * (loadFactor lam mu) ^ (q + 1) * (1 - loadFactor lam mu) := by
  have h1 := stateProb_stationaryMeasure_b1_eq A hlam hmu hnu hlt
    (ActiveState.mkSucc (q + 1) 0 (Nat.zero_le 1))
  have h2 := stateProb_stationaryMeasure_b1_eq A hlam hmu hnu hlt
    (ActiveState.mkSucc q 0 (Nat.zero_le 1))
  rw [ActiveState.mkSucc_val] at h1 h2
  change stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) (q + 2) 0 = _ at h1
  change stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) (q + 1) 0 = _ at h2
  rw [h1, h2, b1StationaryDist_mkSucc_zero, b1StationaryDist_mkSucc_zero,
    ite_eq_right (Nat.succ_ne_zero q), ite_eq_right (by omega : ¬ (q + 1 < A + 1)),
    ite_eq_right (by omega : q ≠ 0), ite_eq_right (by omega : ¬ (q < A + 1)), loadFactor_eq,
    pow_succ (lam / mu) (q + 1)]
  have hmu_ne : mu ≠ 0 := hmu.ne'
  have hmn : mu + nu ≠ 0 := (add_pos hmu hnu).ne'
  field_simp [hmu_ne, hmn]
  ring

/-- Tail global balance equation for `B = 1`, `l = 1`, `0 < λ < μ`, `0 < ν`, and `A + 1 ≤ q`:
`π_{q + 1, 1} = ((λ + μ + ν) / μ) * π_{q, 1} - (λ / μ) * ρ ^ q * (1 - ρ)`. -/
theorem stateProb_b1_tail_balance_one {A q : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) (hq : A + 1 ≤ q) :
    stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) (q + 1) 1 =
      ((lam + mu + nu) / mu) *
        stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) q 1 -
      (lam / mu) * (loadFactor lam mu) ^ q * (1 - loadFactor lam mu) := by
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have h1 := stateProb_stationaryMeasure_b1_eq A hlam hmu hnu hlt
    (ActiveState.mkSucc (q' + 1) 1 le_rfl)
  have h2 := stateProb_stationaryMeasure_b1_eq A hlam hmu hnu hlt
    (ActiveState.mkSucc q' 1 le_rfl)
  rw [ActiveState.mkSucc_val] at h1 h2
  change stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) (q' + 1 + 1) 1 = _ at h1
  change stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) (q' + 1) 1 = _ at h2
  rw [h1, h2, b1StationaryDist_mkSucc_one, b1StationaryDist_mkSucc_one,
    ite_eq_right (by omega : ¬ (q' + 1 < A)), ite_eq_right (by omega : ¬ (q' < A)),
    loadFactor_eq, show q' + 1 + 2 = (q' + 1) + 2 by omega,
    show q' + 2 = (q' + 1) + 1 by omega, pow_add (lam / mu) (q' + 1) 2,
    pow_succ (lam / mu) (q' + 1)]
  have hmu_ne : mu ≠ 0 := hmu.ne'
  have hmn : mu + nu ≠ 0 := (add_pos hmu hnu).ne'
  field_simp [hmu_ne, hmn]
  ring

/-- Closed-form tail stationary probabilities for `B = 1`, `0 < λ < μ`, `0 < ν`, and `A + 1 ≤ q`:
`π_{q + 1, 0} = ρ ^ (q + 1) * (1 - ρ) * ν / (ν + μ)` and
`π_{q, 1} = ρ ^ (q + 1) * (1 - ρ) * μ / (ν + μ)`. -/
theorem stateProb_b1_tail_eq {A q : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) (hq : A + 1 ≤ q) :
    stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) (q + 1) 0 =
        (loadFactor lam mu) ^ (q + 1) * (1 - loadFactor lam mu) * nu / (nu + mu) ∧
      stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) q 1 =
        (loadFactor lam mu) ^ (q + 1) * (1 - loadFactor lam mu) * mu / (nu + mu) := by
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have h1 := stateProb_stationaryMeasure_b1_eq A hlam hmu hnu hlt
    (ActiveState.mkSucc (q' + 1) 0 (Nat.zero_le 1))
  have h2 := stateProb_stationaryMeasure_b1_eq A hlam hmu hnu hlt
    (ActiveState.mkSucc q' 1 le_rfl)
  rw [ActiveState.mkSucc_val] at h1 h2
  change stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) (q' + 1 + 1) 0 = _ at h1
  change stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) (q' + 1) 1 = _ at h2
  have hmn : mu + nu ≠ 0 := (add_pos hmu hnu).ne'
  have hnm : nu + mu ≠ 0 := (add_pos hnu hmu).ne'
  refine ⟨?_, ?_⟩
  · rw [h1, b1StationaryDist_mkSucc_zero, ite_eq_right (Nat.succ_ne_zero q'),
      ite_eq_right (by omega : ¬ (q' + 1 < A + 1)), loadFactor_eq]
    field_simp [hmn, hnm]; ring
  · rw [h2, b1StationaryDist_mkSucc_one, ite_eq_right (by omega : ¬ (q' < A)), loadFactor_eq]
    field_simp [hmn, hnm]; ring

/-- Interior `l = 1` global balance equation for `B = 1`, `0 < λ < μ`, `0 < ν`, and `2 ≤ q ≤ A`:
`(λ + μ + ν) * π_{q, 1} = μ * π_{q + 1, 1} + λ * π_{q - 1, 1}`. -/
theorem stateProb_b1_l1_balance_interior {A q : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu)
    (hq2 : 2 ≤ q) (hqA : q ≤ A) :
    (lam + mu + nu) * stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) q 1 =
      mu * stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) (q + 1) 1 +
      lam * stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) (q - 1) 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq2
  have hc := stateProb_stationaryMeasure_b1_eq A hlam hmu hnu hlt
    (ActiveState.mkSucc (k + 1) 1 le_rfl)
  have hr := stateProb_stationaryMeasure_b1_eq A hlam hmu hnu hlt
    (ActiveState.mkSucc (k + 2) 1 le_rfl)
  have hl := stateProb_stationaryMeasure_b1_eq A hlam hmu hnu hlt
    (ActiveState.mkSucc k 1 le_rfl)
  rw [ActiveState.mkSucc_val] at hc hr hl
  change stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) (k + 2) 1 = _ at hc
  change stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) (k + 2 + 1) 1 = _ at hr
  change stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) (k + 1) 1 = _ at hl
  have hbal := b1_balance_l1_succ A hlam hmu hnu k
  rw [ite_eq_right (by omega : ¬ (A < k + 2)), add_zero] at hbal
  rw [show k + 2 - 1 = k + 1 by omega, hc, hr, hl]
  linarith

/-- Boundary `l = 1` global balance equation at `q = 1` for `B = 1`, `0 < λ < μ`, `0 < ν`,
and `1 ≤ A`: `(λ + μ + ν) * π_{1, 1} = μ * π_{2, 1}`. -/
theorem stateProb_b1_l1_balance_one {A : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) (hA : 1 ≤ A) :
    (lam + mu + nu) * stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) 1 1 =
      mu * stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) 2 1 := by
  have h1 := stateProb_stationaryMeasure_b1_eq A hlam hmu hnu hlt
    (ActiveState.mkSucc 0 1 le_rfl)
  have h2 := stateProb_stationaryMeasure_b1_eq A hlam hmu hnu hlt
    (ActiveState.mkSucc 1 1 le_rfl)
  rw [ActiveState.mkSucc_val] at h1 h2
  change stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) 1 1 = _ at h1
  change stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) 2 1 = _ at h2
  have hbal := b1_balance_l1_zero A hlam hmu hnu
  rw [ite_eq_right (by omega : A ≠ 0), add_zero] at hbal
  rw [h1, h2]
  exact hbal

/-- Explicit formula for `π_{1, 1}` when `B = 1`, `0 < λ < μ`, and `0 < ν`:
`π_{1, 1} = ρ ^ (A + 2) * (1 - ρ) * μ / ((ν + μ) * m_A)`. -/
theorem stateProb_b1_pi_one_one_eq (A : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) :
    stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) 1 1 =
      (loadFactor lam mu) ^ (A + 2) * (1 - loadFactor lam mu) * mu /
        ((nu + mu) * b1Seq lam mu nu A) := by
  have h1 := stateProb_stationaryMeasure_b1_eq A hlam hmu hnu hlt
    (ActiveState.mkSucc 0 1 le_rfl)
  rw [ActiveState.mkSucc_val] at h1
  change stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) 1 1 = _ at h1
  have hmn : mu + nu ≠ 0 := (add_pos hmu hnu).ne'
  have hnm : nu + mu ≠ 0 := (add_pos hnu hmu).ne'
  have hmA : b1Seq lam mu nu A ≠ 0 := (b1Seq_pos hlam.le hmu hnu A).ne'
  rw [h1, b1StationaryDist_mkSucc_one, loadFactor_eq]
  by_cases hA0 : A = 0
  · subst hA0
    rw [ite_eq_right (Nat.lt_irrefl 0), b1Seq_zero, zero_add]
    field_simp [hmn, hnm]; ring
  · rw [ite_eq_left (Nat.pos_of_ne_zero hA0), b1Seq_zero]
    field_simp [hmn, hnm, hmA]; ring

/-- Recurrence representation for `l = 1` when `B = 1`, `0 < λ < μ`, `0 < ν`, and `1 ≤ q ≤ A + 1`:
`π_{q, 1} = b1Seq lam mu nu (q - 1) * π_{1, 1}`. -/
theorem stateProb_b1_l1_recurrence_eq {A q : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu)
    (hq1 : 1 ≤ q) (hqA : q ≤ A + 1) :
    stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) q 1 =
      b1Seq lam mu nu (q - 1) * stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) 1 1 := by
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hq := stateProb_stationaryMeasure_b1_eq A hlam hmu hnu hlt
    (ActiveState.mkSucc q' 1 le_rfl)
  rw [ActiveState.mkSucc_val] at hq
  change stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) (q' + 1) 1 = _ at hq
  have hmn : mu + nu ≠ 0 := (add_pos hmu hnu).ne'
  have hnm : nu + mu ≠ 0 := (add_pos hnu hmu).ne'
  have hmA : b1Seq lam mu nu A ≠ 0 := (b1Seq_pos hlam.le hmu hnu A).ne'
  rw [Nat.succ_sub_one, stateProb_b1_pi_one_one_eq A hlam hmu hnu hlt, hq,
    b1StationaryDist_mkSucc_one, loadFactor_eq]
  by_cases hltA : q' < A
  · rw [ite_eq_left hltA]; field_simp [hmn, hnm, hmA]; ring
  · have hqA_eq : q' = A := by omega
    subst hqA_eq
    rw [ite_eq_right (Nat.lt_irrefl q')]
    field_simp [hmn, hnm, hmA]; ring

/-- Level-mass subtraction identity for `B = 1`, `0 < λ < μ`, `0 < ν`, and every `1 ≤ q`:
`π_{q, 0} = ρ ^ q * (1 - ρ) - π_{q - 1, 1}`. -/
theorem stateProb_b1_l0_sub_eq {A q : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) (hq1 : 1 ≤ q) :
    stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) q 0 =
      (loadFactor lam mu) ^ q * (1 - loadFactor lam mu) -
        stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) (q - 1) 1 := by
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rw [Nat.succ_sub_one]
  have hlv := b1StationaryDist_level_sum A lam hmu hnu q'
  have h0 := stateProb_stationaryMeasure_b1_eq A hlam hmu hnu hlt
    (ActiveState.mkSucc q' 0 (Nat.zero_le 1))
  rw [ActiveState.mkSucc_val] at h0
  change stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) (q' + 1) 0 = _ at h0
  cases q' with
  | zero =>
    have hinv : stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) 0 1 = 0 :=
      stateProb_of_invalid _ (by omega)
    rw [ite_eq_right (Nat.lt_irrefl 0), add_zero] at hlv
    rw [h0, hinv, loadFactor_eq]; linarith
  | succ k =>
    have h1 := stateProb_stationaryMeasure_b1_eq A hlam hmu hnu hlt
      (ActiveState.mkSucc k 1 le_rfl)
    rw [ActiveState.mkSucc_val] at h1
    change stateProb (stationaryMeasure A 1 hlam hmu hnu hlt) (k + 1) 1 = _ at h1
    rw [ite_eq_left (Nat.succ_pos k), Nat.add_sub_cancel] at hlv
    rw [h0, h1, loadFactor_eq, Nat.succ_eq_add_one]; linarith

end B1Stationary

end Papers.arxiv_2504_19889

end
