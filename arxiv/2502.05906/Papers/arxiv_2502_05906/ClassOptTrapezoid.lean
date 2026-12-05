module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurizio D'Andrea, Marco Scarsini,
   "Strategic Queues with Priority Classes", arXiv:2502.05906 (v1),
   https://arxiv.org/abs/2502.05906. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05906.ClassOpt

import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore
import Mathlib.Algebra.Field.GeomSum

/-!
# Strategic Queues with Priority Classes: Trapezoid Boundary Systems and Section 6 Errata

This module completes the formalization of Section 6 (`\label{se:class-optimization}`) of
Maurizio D'Andrea and Marco Scarsini, *Strategic Queues with Priority Classes*
(`arXiv:2502.05906v1`),
under standard Lean axioms, proving the 7-case boundary-value linear systems for
`trapHitZeroProb` (`η`) and `trapExpectedTime` (`κ`), the 1D upper-triangle reductions, the
rectangle-system uniqueness theorems, and the five Section 6 source discrepancy witnesses.

## Main declarations

* `Papers.«arxiv-2502.05906».trapHitZeroProb_system`,
  `Papers.«arxiv-2502.05906».trapExpectedTime_system`: 7-case boundary-value systems for `η` and
  repaired `κ`.
* `Papers.«arxiv-2502.05906».upperTriProb`, `Papers.«arxiv-2502.05906».upperTriTime`,
  `Papers.«arxiv-2502.05906».trapHitZeroProb_upper_triangle`,
  `Papers.«arxiv-2502.05906».trapExpectedTime_upper_triangle`,
  `Papers.«arxiv-2502.05906».trapHitZeroProb_row`,
  `Papers.«arxiv-2502.05906».trapHitZeroProb_blue_diagonal`,
  `Papers.«arxiv-2502.05906».trapExpectedTime_row`,
  `Papers.«arxiv-2502.05906».trapExpectedTime_blue_diagonal`: 1D upper-triangle reductions.
* `Papers.«arxiv-2502.05906».trapHitZeroProb_eq_of_rect_system`,
  `Papers.«arxiv-2502.05906».trapExpectedTime_eq_of_rect_system`: uniqueness from the reduced
  rectangle system.
* `Papers.«arxiv-2502.05906».erratum_eta_in_M_add_one`,
  `Papers.«arxiv-2502.05906».erratum_E_n_planner_B_rho_one`,
  `Papers.«arxiv-2502.05906».erratum_kappa_system_missing_sojourn`,
  `Papers.«arxiv-2502.05906».erratum_kappa_rho_one_row`,
  `Papers.«arxiv-2502.05906».erratum_blue_diagonal_right_endpoint`: counterexample witnesses for
  the five Section 6 discrepancies.

## Source correspondence & errata

`multi-class-queueing.tex` (`arXiv:2502.05906v1`, Section 6):
* `\label{eq:etan-MA}`, `\label{eq:eta-in-M+1}`, `\label{eq:E-n-planner-B}`.
* Errata 1–5 documented in `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2502_05906

section TrapezoidWalk

/-! #### 7-Case Boundary-Value Linear Systems for `η` and Repaired `κ` -/

private lemma trapPt_congr {M n i₁ j₁ i₂ j₂ : ℕ}
    {hi₁ : i₁ ≤ M} {hij₁ : i₁ + j₁ ≤ n} {hi₂ : i₂ ≤ M} {hij₂ : i₂ + j₂ ≤ n}
    (hi : i₁ = i₂) (hj : j₁ = j₂) : trapPt i₁ j₁ hi₁ hij₁ = trapPt i₂ j₂ hi₂ hij₂ :=
  trapPt_eq_trapPt_iff.mpr ⟨hi, hj⟩

private lemma trap_eq_f {M n : ℕ} (f : TrapState M n → ℝ) (i₁ j₁ i₂ j₂ : ℕ)
    {hi₁ : i₁ ≤ M} {hij₁ : i₁ + j₁ ≤ n} (hi₂ : i₂ ≤ M) (hij₂ : i₂ + j₂ ≤ n)
    (hi : i₁ = i₂) (hj : j₁ = j₂) :
    f (trapPt i₁ j₁ hi₁ hij₁) = f (trapPt i₂ j₂ hi₂ hij₂) := congrArg f (trapPt_congr hi hj)

private lemma trapStepA_q_stay {M n : ℕ} {q : TrapCoord M n} (hq : q.1.1.1 = M) :
    trapStepA q = .pt q := by rw [trapStepA_def]; exact dite_eq_left hq

private lemma trapStepA_q_right {M n : ℕ} {q : TrapCoord M n} (hq : q.1.1.1 < M)
    (hn : q.1.1.1 + q.1.2.1 < n) :
    trapStepA q = trapPt (q.1.1.1 + 1) q.1.2.1 hq (by omega) := by
  rw [trapStepA_def, dite_eq_right hq.ne, dite_eq_left hn, trapPt_def, trapCoord_def]

private lemma trapStepB_q_up {M n : ℕ} {q : TrapCoord M n} (hn : q.1.1.1 + q.1.2.1 < n) :
    trapStepB q = trapPt q.1.1.1 (q.1.2.1 + 1) (Nat.lt_succ_iff.mp q.1.1.2) (by omega) := by
  rw [trapStepB_def, dite_eq_left hn, trapPt_def, trapCoord_def]

private lemma trapStepB_q_exit {M n : ℕ} {q : TrapCoord M n} (hn : q.1.1.1 + q.1.2.1 = n) :
    trapStepB q = trapExit := by rw [trapStepB_def, dite_eq_right (by omega), trapExit_def]

private lemma trapStepS_q_left {M n : ℕ} {q : TrapCoord M n} (hq : 0 < q.1.1.1) :
    trapStepS q = trapPt (q.1.1.1 - 1) q.1.2.1
      (by have := q.1.1.2; omega) (by have := q.2; omega) := by
  rw [trapStepS_def, dite_eq_left hq, trapPt_def, trapCoord_def]

private lemma trapStepS_q_down {M n : ℕ} {q : TrapCoord M n} (hq : q.1.1.1 = 0) :
    trapStepS q = trapPt 0 (q.1.2.1 - 1) (Nat.zero_le M) (by have := q.2; omega) := by
  rw [trapStepS_def, dite_eq_right (by omega), trapPt_def, trapCoord_def]
  exact congrArg TrapState.pt (Subtype.ext (Prod.ext (Fin.ext (by simpa using hq)) rfl))

private lemma trapStepA_coord_stay {M n : ℕ} (j : ℕ) (hij : M + j ≤ n) :
    trapStepA (trapCoord M n M j le_rfl hij) = trapPt M j le_rfl hij := by
  rw [trapPt_def]; exact trapStepA_q_stay (trapCoord_fst M n M j le_rfl hij)

private lemma trapStepA_coord_right {M n : ℕ} (i j : ℕ) (hi : i < M) (hij : i + j < n) :
    trapStepA (trapCoord M n i j hi.le hij.le) = trapPt (i + 1) j hi (by omega) := by
  rw [trapStepA_def, trapCoord_def, trapPt_def, trapCoord_def]
  dsimp only; rw [dite_eq_right hi.ne, dite_eq_left hij]

private lemma trapStepB_coord_up {M n : ℕ} (i j : ℕ) (hi : i ≤ M) (hij : i + j < n) :
    trapStepB (trapCoord M n i j hi hij.le) = trapPt i (j + 1) hi (by omega) := by
  rw [trapStepB_def, trapCoord_def, trapPt_def, trapCoord_def]
  dsimp only; rw [dite_eq_left hij]

private lemma trapStepS_coord_left {M n : ℕ} (i j : ℕ) (hi0 : 0 < i) (hi : i ≤ M)
    (hij : i + j ≤ n) :
    trapStepS (trapCoord M n i j hi hij) = trapPt (i - 1) j (by omega) (by omega) := by
  rw [trapStepS_def, trapCoord_def, trapPt_def, trapCoord_def]
  dsimp only; rw [dite_eq_left hi0]

private lemma trapStepS_coord_down {M n : ℕ} (j : ℕ) (hij : 0 + j ≤ n) :
    trapStepS (trapCoord M n 0 j (Nat.zero_le M) hij) =
      trapPt 0 (j - 1) (Nat.zero_le M) (by omega) := by
  rw [trapStepS_def, trapCoord_def, trapPt_def, trapCoord_def]
  dsimp only; rw [dite_eq_right (Nat.not_lt_zero 0)]

private lemma trapPt_ne_trapServ_of {M n i j : ℕ} {hi : i ≤ M} {hij : i + j ≤ n}
    (hne : i ≠ 0 ∨ j ≠ 0) : trapPt i j hi hij ≠ trapServ := by
  rw [ne_eq, trapPt_eq_trapServ_iff]; rintro ⟨h1, h2⟩; exact hne.elim (fun h ↦ h h1) (fun h ↦ h h2)

private def TrapStepEquations (M n : ℕ) (hM : 1 ≤ M) (hMn : M < n) (lamA lamB mu c₀ : ℝ)
    (f : TrapState M n → ℝ) (U : ℕ → ℝ) : Prop :=
  let r := lamA + lamB + mu
  f (trapPt 0 (n - M) (Nat.zero_le M) (by omega)) = c₀ +
      ((mu / r) * f (trapPt 0 (n - M - 1) (Nat.zero_le M) (by omega)) +
        (lamA / r) * f (trapPt 1 (n - M) hM (by omega)) + (lamB / r) * U 1) ∧
    (∀ (j : ℕ) (_ : 0 < j) (hjnM : j < n - M), f (trapPt 0 j (Nat.zero_le M) (by omega)) = c₀ +
      ((mu / r) * f (trapPt 0 (j - 1) (Nat.zero_le M) (by omega)) +
        (lamA / r) * f (trapPt 1 j hM (by omega)) +
        (lamB / r) * f (trapPt 0 (j + 1) (Nat.zero_le M) (by omega)))) ∧
    f (trapPt M (n - M) le_rfl (by omega)) = c₀ +
      ((mu / r) * f (trapPt (M - 1) (n - M) (by omega) (by omega)) +
        (lamA / r) * f (trapPt M (n - M) le_rfl (by omega))) ∧
    (∀ (i : ℕ) (_ : 0 < i) (hiM : i < M), f (trapPt i (n - M) hiM.le (by omega)) = c₀ +
      ((mu / r) * f (trapPt (i - 1) (n - M) (by omega) (by omega)) +
        (lamA / r) * f (trapPt (i + 1) (n - M) hiM (by omega)) + (lamB / r) * U (i + 1))) ∧
    (∀ (j : ℕ) (hjnM : j < n - M), f (trapPt M j le_rfl (by omega)) = c₀ +
      ((mu / r) * f (trapPt (M - 1) j (by omega) (by omega)) +
        (lamA / r) * f (trapPt M j le_rfl (by omega)) +
        (lamB / r) * f (trapPt M (j + 1) le_rfl (by omega)))) ∧
    (∀ (i j : ℕ) (_ : 0 < i) (hiM : i < M) (hjnM : j < n - M), f (trapPt i j hiM.le (by omega)) =
      c₀ + ((mu / r) * f (trapPt (i - 1) j (by omega) (by omega)) +
        (lamA / r) * f (trapPt (i + 1) j hiM (by omega)) +
        (lamB / r) * f (trapPt i (j + 1) hiM.le (by omega))))

private lemma trap_step_system_of {M n : ℕ} (hM : 1 ≤ M) (hMn : M < n) {lamA lamB mu c₀ : ℝ}
    {f : TrapState M n → ℝ} (hf_exit : f trapExit = 0)
    (hf_step : ∀ {q : TrapCoord M n}, TrapState.pt q ≠ trapServ →
      f (.pt q) = c₀ + ((lamA / (lamA + lamB + mu)) * f (trapStepA q) +
        (lamB / (lamA + lamB + mu)) * f (trapStepB q) +
        (mu / (lamA + lamB + mu)) * f (trapStepS q))) :
    TrapStepEquations M n hM hMn lamA lamB mu c₀ f
      (fun k ↦ if hk : 1 ≤ k ∧ k ≤ M then
        f (trapPt (k - 1) (n - M + 1) (by omega) (by omega)) else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hne : TrapState.pt (trapCoord M n 0 (n - M) (Nat.zero_le M) (by omega)) ≠ trapServ := by
      rw [← trapPt_def]; exact trapPt_ne_trapServ_of (Or.inr (by omega))
    have hst := hf_step hne
    rw [← trapPt_def, trapStepA_coord_right 0 (n - M) hM (by omega),
      trapStepB_coord_up 0 (n - M) (Nat.zero_le M) (by omega),
      trapStepS_coord_down (n - M) (by omega),
      trap_eq_f f (0 + 1) (n - M) 1 (n - M) hM (by omega) rfl rfl] at hst
    dsimp only; rw [dite_eq_left ⟨le_rfl, hM⟩,
      trap_eq_f f (1 - 1) (n - M + 1) 0 (n - M + 1) (Nat.zero_le M) (by omega) rfl rfl]
    linarith [hst]
  · intro j hj0 hjnM
    have hne : TrapState.pt (trapCoord M n 0 j (Nat.zero_le M) (by omega)) ≠ trapServ := by
      rw [← trapPt_def]; exact trapPt_ne_trapServ_of (Or.inr hj0.ne')
    have hst := hf_step hne
    rw [← trapPt_def, trapStepA_coord_right 0 j hM (by omega),
      trapStepB_coord_up 0 j (Nat.zero_le M) (by omega),
      trapStepS_coord_down j (by omega), trap_eq_f f (0 + 1) j 1 j hM (by omega) rfl rfl] at hst
    linarith [hst]
  · have hne : TrapState.pt (trapCoord M n M (n - M) le_rfl (by omega)) ≠ trapServ := by
      rw [← trapPt_def]; exact trapPt_ne_trapServ_of (Or.inl (by omega))
    have hst := hf_step hne
    rw [← trapPt_def, trapStepA_coord_stay (n - M) (by omega),
      trapStepB_q_exit (by rw [trapCoord_def]; dsimp only; omega),
      trapStepS_coord_left M (n - M) hM le_rfl (by omega), hf_exit, mul_zero, add_zero] at hst
    linarith [hst]
  · intro i hi0 hiM
    have hne : TrapState.pt (trapCoord M n i (n - M) hiM.le (by omega)) ≠ trapServ := by
      rw [← trapPt_def]; exact trapPt_ne_trapServ_of (Or.inl hi0.ne')
    have hst := hf_step hne
    rw [← trapPt_def, trapStepA_coord_right i (n - M) hiM (by omega),
      trapStepB_coord_up i (n - M) hiM.le (by omega),
      trapStepS_coord_left i (n - M) hi0 hiM.le (by omega)] at hst
    dsimp only; rw [dite_eq_left ⟨by omega, hiM⟩,
      trap_eq_f f (i + 1 - 1) (n - M + 1) i (n - M + 1) hiM.le (by omega) (by omega) rfl]
    linarith [hst]
  · intro j hjnM
    have hne : TrapState.pt (trapCoord M n M j le_rfl (by omega)) ≠ trapServ := by
      rw [← trapPt_def]; exact trapPt_ne_trapServ_of (Or.inl (by omega))
    have hst := hf_step hne
    rw [← trapPt_def, trapStepA_coord_stay j (by omega), trapStepB_coord_up M j le_rfl (by omega),
      trapStepS_coord_left M j hM le_rfl (by omega)] at hst
    linarith [hst]
  · intro i j hi0 hiM hjnM
    have hne : TrapState.pt (trapCoord M n i j hiM.le (by omega)) ≠ trapServ := by
      rw [← trapPt_def]; exact trapPt_ne_trapServ_of (Or.inl hi0.ne')
    have hst := hf_step hne
    rw [← trapPt_def, trapStepA_coord_right i j hiM (by omega),
      trapStepB_coord_up i j hiM.le (by omega),
      trapStepS_coord_left i j hi0 hiM.le (by omega)] at hst
    linarith [hst]

/-- Exact 7-case boundary-value linear system for `trapHitZeroProb`. -/
theorem trapHitZeroProb_system {M n : ℕ} (hM : 1 ≤ M) (hMn : M < n) {lamA lamB mu : ℝ}
    (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) :
    let η := trapHitZeroProb M n lamA lamB mu; let r := lamA + lamB + mu
    η trapServ = 1 ∧ η trapExit = 0 ∧
      η (trapPt 0 (n - M) (Nat.zero_le M) (by omega)) =
        (mu / r) * η (trapPt 0 (n - M - 1) (Nat.zero_le M) (by omega)) +
          (lamA / r) * η (trapPt 1 (n - M) hM (by omega)) +
          (lamB / r) * η (trapPt 0 (n - M + 1) (Nat.zero_le M) (by omega)) ∧
      (∀ (j : ℕ) (_ : 0 < j) (hjnM : j < n - M), η (trapPt 0 j (Nat.zero_le M) (by omega)) =
        (mu / r) * η (trapPt 0 (j - 1) (Nat.zero_le M) (by omega)) +
          (lamA / r) * η (trapPt 1 j hM (by omega)) +
          (lamB / r) * η (trapPt 0 (j + 1) (Nat.zero_le M) (by omega))) ∧
      η (trapPt M (n - M) le_rfl (by omega)) =
        (mu / r) * η (trapPt (M - 1) (n - M) (by omega) (by omega)) +
          (lamA / r) * η (trapPt M (n - M) le_rfl (by omega)) ∧
      (∀ (i : ℕ) (_ : 0 < i) (hiM : i < M), η (trapPt i (n - M) hiM.le (by omega)) =
        (mu / r) * η (trapPt (i - 1) (n - M) (by omega) (by omega)) +
          (lamA / r) * η (trapPt (i + 1) (n - M) hiM (by omega)) +
          (lamB / r) * η (trapPt i (n - M + 1) hiM.le (by omega))) ∧
      (∀ (j : ℕ) (hjnM : j < n - M), η (trapPt M j le_rfl (by omega)) =
        (mu / r) * η (trapPt (M - 1) j (by omega) (by omega)) +
          (lamA / r) * η (trapPt M j le_rfl (by omega)) +
          (lamB / r) * η (trapPt M (j + 1) le_rfl (by omega))) ∧
      (∀ (i j : ℕ) (_ : 0 < i) (hiM : i < M) (hjnM : j < n - M),
        η (trapPt i j hiM.le (by omega)) = (mu / r) * η (trapPt (i - 1) j (by omega) (by omega)) +
          (lamA / r) * η (trapPt (i + 1) j hiM (by omega)) +
          (lamB / r) * η (trapPt i (j + 1) hiM.le (by omega))) := by
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := trap_step_system_of hM hMn (c₀ := 0)
    (f := trapHitZeroProb M n lamA lamB mu) (trapHitZeroProb_trapExit M n lamA lamB mu)
    (fun hq ↦ by (conv_rhs => rw [zero_add]); exact trapHitZeroProb_eq_step hlamA hlamB hmu hq)
  dsimp only at h1 h4
  refine ⟨trapHitZeroProb_trapServ M n lamA lamB mu, trapHitZeroProb_trapExit M n lamA lamB mu,
    by (conv_rhs at h1 => rw [zero_add]); simpa [hM] using h1,
    fun j hj0 hjnM ↦ by have h := h2 j hj0 hjnM; (conv_rhs at h => rw [zero_add]); exact h,
    by (conv_rhs at h3 => rw [zero_add]); exact h3,
    fun i hi0 hiM ↦ by
      have h := h4 i hi0 hiM; (conv_rhs at h => rw [zero_add])
      simpa [hiM, Nat.add_sub_cancel] using h,
    fun j hjnM ↦ by have h := h5 j hjnM; (conv_rhs at h => rw [zero_add]); exact h,
    fun i j hi0 hiM hjnM ↦ by
      have h := h6 i j hi0 hiM hjnM; (conv_rhs at h => rw [zero_add]); exact h⟩

/-- Exact repaired 7-case boundary-value linear system for `trapExpectedTime`. -/
theorem trapExpectedTime_system {M n : ℕ} (hM : 1 ≤ M) (hMn : M < n) {lamA lamB mu : ℝ}
    (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) :
    let κ := trapExpectedTime M n lamA lamB mu; let r := lamA + lamB + mu
    κ trapServ = 0 ∧ κ trapExit = 0 ∧
      κ (trapPt 0 (n - M) (Nat.zero_le M) (by omega)) = 1 / r +
        ((mu / r) * κ (trapPt 0 (n - M - 1) (Nat.zero_le M) (by omega)) +
          (lamA / r) * κ (trapPt 1 (n - M) hM (by omega)) +
          (lamB / r) * κ (trapPt 0 (n - M + 1) (Nat.zero_le M) (by omega))) ∧
      (∀ (j : ℕ) (_ : 0 < j) (hjnM : j < n - M), κ (trapPt 0 j (Nat.zero_le M) (by omega)) =
        1 / r + ((mu / r) * κ (trapPt 0 (j - 1) (Nat.zero_le M) (by omega)) +
          (lamA / r) * κ (trapPt 1 j hM (by omega)) +
          (lamB / r) * κ (trapPt 0 (j + 1) (Nat.zero_le M) (by omega)))) ∧
      κ (trapPt M (n - M) le_rfl (by omega)) = 1 / r +
        ((mu / r) * κ (trapPt (M - 1) (n - M) (by omega) (by omega)) +
          (lamA / r) * κ (trapPt M (n - M) le_rfl (by omega))) ∧
      (∀ (i : ℕ) (_ : 0 < i) (hiM : i < M), κ (trapPt i (n - M) hiM.le (by omega)) =
        1 / r + ((mu / r) * κ (trapPt (i - 1) (n - M) (by omega) (by omega)) +
          (lamA / r) * κ (trapPt (i + 1) (n - M) hiM (by omega)) +
          (lamB / r) * κ (trapPt i (n - M + 1) hiM.le (by omega)))) ∧
      (∀ (j : ℕ) (hjnM : j < n - M), κ (trapPt M j le_rfl (by omega)) =
        1 / r + ((mu / r) * κ (trapPt (M - 1) j (by omega) (by omega)) +
          (lamA / r) * κ (trapPt M j le_rfl (by omega)) +
          (lamB / r) * κ (trapPt M (j + 1) le_rfl (by omega)))) ∧
      (∀ (i j : ℕ) (_ : 0 < i) (hiM : i < M) (hjnM : j < n - M),
        κ (trapPt i j hiM.le (by omega)) = 1 / r +
          ((mu / r) * κ (trapPt (i - 1) j (by omega) (by omega)) +
            (lamA / r) * κ (trapPt (i + 1) j hiM (by omega)) +
            (lamB / r) * κ (trapPt i (j + 1) hiM.le (by omega)))) := by
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := trap_step_system_of hM hMn (c₀ := 1 / (lamA + lamB + mu))
    (f := trapExpectedTime M n lamA lamB mu) (trapExpectedTime_trapExit M n lamA lamB mu)
    (fun hq ↦ trapExpectedTime_eq_step hlamA hlamB hmu hq)
  dsimp only at h1 h4
  refine ⟨trapExpectedTime_trapServ M n lamA lamB mu, trapExpectedTime_trapExit M n lamA lamB mu,
    by simpa [hM] using h1, h2, h3,
    fun i hi0 hiM ↦ by simpa [hiM, Nat.add_sub_cancel] using h4 i hi0 hiM, h5, h6⟩

/-! #### Upper-Triangle 1D Factorization -/

/-- Exact 1D gambler's ruin probability of reaching `0` before `M + 1` from offset `k`. -/
noncomputable def upperTriProb (lam mu : ℝ) (M k : ℕ) : ℝ :=
  if lam / mu = 1 then ((M + 1 - k : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)
  else (1 - (lam / mu) ^ (M + 1 - k)) / (1 - (lam / mu) ^ (M + 1))

/-- Definitional expansion of `upperTriProb`. -/
theorem upperTriProb_def (lam mu : ℝ) (M k : ℕ) :
    upperTriProb lam mu M k =
      if lam / mu = 1 then ((M + 1 - k : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)
      else (1 - (lam / mu) ^ (M + 1 - k)) / (1 - (lam / mu) ^ (M + 1)) := (rfl)

/-- Exact 1D expected duration before hitting `{0, M + 1}` from offset `k`. -/
noncomputable def upperTriTime (lam mu : ℝ) (M k : ℕ) : ℝ :=
  if lam / mu = 1 then (k : ℝ) * ((M + 1 - k : ℕ) : ℝ) / (2 * mu)
  else ((k : ℝ) * (1 - (lam / mu) ^ (M + 1)) -
      ((M + 1 : ℕ) : ℝ) * ((lam / mu) ^ (M + 1 - k) - (lam / mu) ^ (M + 1))) /
    (mu * (1 - lam / mu) * (1 - (lam / mu) ^ (M + 1)))

/-- Definitional expansion of `upperTriTime`. -/
theorem upperTriTime_def (lam mu : ℝ) (M k : ℕ) :
    upperTriTime lam mu M k =
      if lam / mu = 1 then (k : ℝ) * ((M + 1 - k : ℕ) : ℝ) / (2 * mu)
      else ((k : ℝ) * (1 - (lam / mu) ^ (M + 1)) -
          ((M + 1 : ℕ) : ℝ) * ((lam / mu) ^ (M + 1 - k) - (lam / mu) ^ (M + 1))) /
        (mu * (1 - lam / mu) * (1 - (lam / mu) ^ (M + 1))) := (rfl)

private lemma one_sub_rho_pow_M_succ_ne {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (h1 : lam / mu ≠ 1) (M : ℕ) : 1 - (lam / mu) ^ (M + 1) ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ h1 ((pow_eq_one_iff_of_nonneg (div_nonneg hlam hmu.le)
    (Nat.succ_ne_zero M)).mp h.symm)

@[simp]
private lemma upperTriProb_zero {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (M : ℕ) :
    upperTriProb lam mu M 0 = 1 := by
  by_cases h1 : lam / mu = 1
  · rw [upperTriProb_def, ite_eq_left h1, Nat.sub_zero, div_self (by positivity)]
  · rw [upperTriProb_def, ite_eq_right h1, Nat.sub_zero,
      div_self (one_sub_rho_pow_M_succ_ne hlam hmu h1 M)]

@[simp]
private lemma upperTriProb_succ (lam mu : ℝ) (M : ℕ) : upperTriProb lam mu M (M + 1) = 0 := by
  by_cases h1 : lam / mu = 1 <;> simp [upperTriProb_def, h1]

@[simp]
private lemma upperTriTime_zero (lam mu : ℝ) (M : ℕ) : upperTriTime lam mu M 0 = 0 := by
  by_cases h1 : lam / mu = 1 <;> simp [upperTriTime_def, h1]

@[simp]
private lemma upperTriTime_succ (lam mu : ℝ) (M : ℕ) : upperTriTime lam mu M (M + 1) = 0 := by
  by_cases h1 : lam / mu = 1
  · rw [upperTriTime_def, ite_eq_left h1, Nat.sub_self]; simp
  · rw [upperTriTime_def, ite_eq_right h1, Nat.sub_self, pow_zero]; push_cast; simp

private lemma upperTriProb_harmonic {lamA lamB mu : ℝ} (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB)
    (hmu : 0 < mu) (M : ℕ) {k : ℕ} (hk0 : 1 ≤ k) (hkM : k ≤ M) :
    upperTriProb (lamA + lamB) mu M k =
      (lamA / (lamA + lamB + mu)) * upperTriProb (lamA + lamB) mu M (k + 1) +
        (lamB / (lamA + lamB + mu)) * upperTriProb (lamA + lamB) mu M (k + 1) +
        (mu / (lamA + lamB + mu)) * upperTriProb (lamA + lamB) mu M (k - 1) := by
  have hlam : 0 ≤ lamA + lamB := add_nonneg hlamA hlamB
  have hr : 0 < lamA + lamB + mu := by linarith
  by_cases h1 : (lamA + lamB) / mu = 1
  · have hlm : lamA = mu - lamB := by have := (div_eq_one_iff_eq hmu.ne').mp h1; linarith
    rw [upperTriProb_def, upperTriProb_def, upperTriProb_def, ite_eq_left h1, ite_eq_left h1,
      ite_eq_left h1, show M + 1 - (k + 1) = M - k by omega,
      show M + 1 - (k - 1) = M - k + 2 by omega, show M + 1 - k = M - k + 1 by omega]
    have hM1 : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; rw [hlm]; field_simp [hr.ne', hM1, hmu.ne']; ring
  · have hden := one_sub_rho_pow_M_succ_ne hlam hmu h1 M
    have hlamA_eq : lamA = mu * ((lamA + lamB) / mu) - lamB := by
      have : lamA + lamB = mu * ((lamA + lamB) / mu) := by rw [mul_div_cancel₀ _ hmu.ne']
      linarith
    rw [upperTriProb_def, upperTriProb_def, upperTriProb_def, ite_eq_right h1, ite_eq_right h1,
      ite_eq_right h1]
    set m := M + 1 - (k + 1)
    rw [show M + 1 - k = m + 1 by omega, show M + 1 - (k - 1) = m + 2 by omega,
      pow_succ _ (m + 1), pow_succ _ m]
    field_simp [hr.ne', hden]; rw [hlamA_eq]; ring

private lemma upperTriTime_poisson_aux {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (M : ℕ)
    {k : ℕ} (hk0 : 1 ≤ k) (hkM : k ≤ M) :
    upperTriTime lam mu M k = 1 / (lam + mu) +
      ((lam / (lam + mu)) * upperTriTime lam mu M (k + 1) +
        (mu / (lam + mu)) * upperTriTime lam mu M (k - 1)) := by
  have hr : 0 < lam + mu := by linarith
  by_cases h1 : lam / mu = 1
  · have hlm : lam = mu := (div_eq_one_iff_eq hmu.ne').mp h1
    rw [upperTriTime_def, upperTriTime_def, upperTriTime_def, ite_eq_left h1, ite_eq_left h1,
      ite_eq_left h1, show M + 1 - (k + 1) = M - k by omega,
      show M + 1 - (k - 1) = M - k + 2 by omega, show M + 1 - k = M - k + 1 by omega]
    push_cast; rw [Nat.cast_sub hk0, Nat.cast_sub (by omega : k ≤ M), hlm]
    field_simp [hr.ne', hmu.ne']; ring
  · set ρ := lam / mu
    have hlam_eq : lam = mu * ρ := (mul_div_cancel₀ _ hmu.ne').symm
    have hden : 1 - ρ ^ (M + 1) ≠ 0 := one_sub_rho_pow_M_succ_ne hlam hmu h1 M
    have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have h1pρ : 1 + ρ ≠ 0 := by have : 0 ≤ ρ := div_nonneg hlam hmu.le; positivity
    rw [upperTriTime_def, upperTriTime_def, upperTriTime_def, ite_eq_right h1, ite_eq_right h1,
      ite_eq_right h1]
    set m := M + 1 - (k + 1)
    rw [show M + 1 - k = m + 1 by omega, show M + 1 - (k - 1) = m + 2 by omega,
      pow_succ _ (m + 1), pow_succ _ m, Nat.cast_sub hk0]
    push_cast; rw [hlam_eq]
    have hden_fac : mu * ρ + mu = mu * (1 + ρ) := by ring
    change _ = 1 / (mu * ρ + mu) + (mu * ρ / (mu * ρ + mu) * _ + mu / (mu * ρ + mu) * _)
    rw [hden_fac]; field_simp [hmu.ne', h1pρ, h1ρ, hden]; ring

private lemma upperTriTime_poisson {lamA lamB mu : ℝ} (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB)
    (hmu : 0 < mu) (M : ℕ) {k : ℕ} (hk0 : 1 ≤ k) (hkM : k ≤ M) :
    upperTriTime (lamA + lamB) mu M k = 1 / (lamA + lamB + mu) +
      ((lamA / (lamA + lamB + mu)) * upperTriTime (lamA + lamB) mu M (k + 1) +
        (lamB / (lamA + lamB + mu)) * upperTriTime (lamA + lamB) mu M (k + 1) +
        (mu / (lamA + lamB + mu)) * upperTriTime (lamA + lamB) mu M (k - 1)) := by
  rw [upperTriTime_poisson_aux (add_nonneg hlamA hlamB) hmu M hk0 hkM]; ring

/-- The lower rectangle `{ trapExit }ᶜ ∩ { j ≤ n - M }` of the trapezoid walk. -/
def trapLowerRect (M n : ℕ) : Set (TrapState M n) :=
  {x | match x with | .exit => False | .pt q => q.1.2.1 ≤ n - M}

private lemma mem_trapLowerRect_iff {M n : ℕ} (x : TrapState M n) :
    x ∈ trapLowerRect M n ↔ ∃ q : TrapCoord M n, x = .pt q ∧ q.1.2.1 ≤ n - M := by
  cases x <;> simp [trapLowerRect]

private lemma trapLowerRect_union_exit_hittingAfter_ne_top {M n : ℕ} {lamA lamB mu : ℝ}
    (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) (x : TrapState M n) :
    markovChainLaw (Measure.dirac x) (trapezoidWalkKernel M n lamA lamB mu)
      {ω | hittingAfter (fun k w ↦ w k) (trapLowerRect M n ∪ {trapExit}) 0 ω ≠ ⊤} = 1 := by
  refine (trapezoidWalkKernel M n lamA lamB mu).hittingAfter_ne_top_of_meanSetHittingTime_ne_top
    MeasurableSet.of_discrete ?_
  have hsub : ({trapServ, trapExit} : Set (TrapState M n)) ⊆ trapLowerRect M n ∪ {trapExit} := by
    intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · rw [trapServ_def]; exact Or.inl (by simp [trapLowerRect])
    · exact Or.inr rfl
  exact ne_top_of_le_ne_top (trapezoidWalk_meanSetHittingTime_ne_top hlamA hlamB hmu x)
    ((trapezoidWalkKernel M n lamA lamB mu).meanSetHittingTime_anti x hsub)

private def trapOffset (M n : ℕ) (x : TrapState M n) : ℕ :=
  match x with | .exit => M + 1 | .pt q => q.1.1.1 + q.1.2.1 - (n - M)

private lemma trapUpperTri_step_offsets {M n : ℕ} (hMn : M < n) {q : TrapCoord M n}
    (hq_up : n - M + 1 ≤ q.1.2.1) :
    let k := q.1.1.1 + q.1.2.1 - (n - M)
    1 ≤ k ∧ k ≤ M ∧ TrapState.pt q ≠ trapServ ∧
      trapOffset M n (trapStepA q) = k + 1 ∧ trapOffset M n (trapStepB q) = k + 1 ∧
      trapOffset M n (trapStepS q) = k - 1 ∧
      trapStepA q ∉ trapLowerRect M n ∧ trapStepB q ∉ trapLowerRect M n ∧
      (trapStepS q ∈ trapLowerRect M n →
        trapStepS q = trapPt 0 (n - M) (Nat.zero_le M) (by omega)) := by
  have hiM : q.1.1.1 < M := by have := q.2; omega
  have hq_serv : TrapState.pt q ≠ trapServ := fun h ↦ by
    rw [trapServ_def, trapCoord_def] at h
    have h2 : q.1.2.1 = 0 := congrArg (fun z : TrapCoord M n ↦ z.1.2.1) (TrapState.pt.inj h)
    change q.1.2.1 = 0 at h2; omega
  refine ⟨by omega, by have := q.2; omega, hq_serv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [trapStepA_def]; dsimp only [trapOffset]; rw [dite_eq_right hiM.ne]
    split_ifs <;> dsimp <;> have := q.2 <;> omega
  · rw [trapStepB_def]; dsimp only [trapOffset]; split_ifs <;> dsimp <;> have := q.2 <;> omega
  · rw [trapStepS_def]; dsimp only [trapOffset]; split_ifs <;> dsimp <;> omega
  · intro hmem; rw [trapStepA_def] at hmem; rw [dite_eq_right hiM.ne] at hmem
    split_ifs at hmem <;> simp only [trapLowerRect, Set.mem_ofPred_eq] at hmem
    · change q.1.2.1 ≤ n - M at hmem; omega
  · intro hmem; rw [trapStepB_def] at hmem
    split_ifs at hmem <;> simp only [trapLowerRect, Set.mem_ofPred_eq] at hmem
    · change q.1.2.1 + 1 ≤ n - M at hmem; omega
  · intro hmem; rw [trapStepS_def] at hmem ⊢
    split_ifs with hi0
    · rw [dite_eq_left hi0] at hmem; simp only [trapLowerRect, Set.mem_ofPred_eq] at hmem; omega
    · rw [dite_eq_right hi0] at hmem; simp only [trapLowerRect, Set.mem_ofPred_eq] at hmem
      have hi_eq : q.1.1.1 = 0 := by omega
      have hj_eq : q.1.2.1 = n - M + 1 := by omega
      rw [trapPt_def, trapCoord_def]
      exact congrArg TrapState.pt (Subtype.ext (Prod.ext
        (Fin.ext (by simpa using hi_eq)) (Fin.ext (by simp; omega))))

private lemma trapUpperTri_eval_neighbor {M n : ℕ} (hMn : M < n) {F : ℕ → ℝ}
    {q : TrapCoord M n} (hq_up : n - M + 1 ≤ q.1.2.1) (g : TrapState M n → ℝ)
    (hg_exit : g trapExit = F (M + 1))
    (hg_up : ∀ q' : TrapCoord M n, n - M + 1 ≤ q'.1.2.1 →
      g (.pt q') = F (q'.1.1.1 + q'.1.2.1 - (n - M)))
    (hg_0nM : g (trapPt 0 (n - M) (Nat.zero_le M) (by omega)) = F 0) :
    g (trapStepA q) = F (q.1.1.1 + q.1.2.1 - (n - M) + 1) ∧
      g (trapStepB q) = F (q.1.1.1 + q.1.2.1 - (n - M) + 1) ∧
      g (trapStepS q) = F (q.1.1.1 + q.1.2.1 - (n - M) - 1) := by
  obtain ⟨_, _, _, hoA, hoB, hoS, hnA, hnB, hnS⟩ := trapUpperTri_step_offsets hMn hq_up
  have eval_pt : ∀ y : TrapState M n,
      (y ∈ trapLowerRect M n → y = trapPt 0 (n - M) (Nat.zero_le M) (by omega)) →
      g y = F (trapOffset M n y) := fun y hy ↦ by
    cases y with
    | exit => dsimp only [trapOffset]; rw [← trapExit_def, hg_exit]
    | pt q' =>
      by_cases hlow : q'.1.2.1 ≤ n - M
      · have hpt := hy hlow
        have hsum : q'.1.1.1 + q'.1.2.1 = n - M := by
          rw [trapPt_def, trapCoord_def] at hpt
          have h1 : q'.1.1.1 = 0 := congrArg (fun z : TrapCoord M n ↦ z.1.1.1)
            (TrapState.pt.inj hpt)
          have h2 : q'.1.2.1 = n - M := congrArg (fun z : TrapCoord M n ↦ z.1.2.1)
            (TrapState.pt.inj hpt)
          change q'.1.1.1 = 0 at h1; change q'.1.2.1 = n - M at h2; omega
        rw [hpt, hg_0nM, trapPt_def]; dsimp only [trapOffset]
        simp only [trapCoord_fst, trapCoord_snd, Nat.zero_add, Nat.sub_self]
      · exact hg_up q' (by omega)
  exact ⟨(eval_pt (trapStepA q) (fun h ↦ False.elim (hnA h))).trans (congrArg F hoA),
    (eval_pt (trapStepB q) (fun h ↦ False.elim (hnB h))).trans (congrArg F hoB),
    (eval_pt (trapStepS q) hnS).trans (congrArg F hoS)⟩

private lemma trapUpperTri_eq_of_step {M n : ℕ} (hMn : M < n) {lamA lamB mu c₀ : ℝ}
    (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) (f : TrapState M n → ℝ) (F : ℕ → ℝ)
    (hf_exit : f trapExit = 0)
    (hf_step : ∀ {q : TrapCoord M n}, TrapState.pt q ≠ trapServ →
      f (.pt q) = c₀ + ((lamA / (lamA + lamB + mu)) * f (trapStepA q) +
        (lamB / (lamA + lamB + mu)) * f (trapStepB q) +
        (mu / (lamA + lamB + mu)) * f (trapStepS q)))
    (hF_0 : F 0 = f (trapPt 0 (n - M) (Nat.zero_le M) (by omega))) (hF_succ : F (M + 1) = 0)
    (hF_step : ∀ k : ℕ, 1 ≤ k → k ≤ M →
      F k = c₀ + ((lamA / (lamA + lamB + mu)) * F (k + 1) +
        (lamB / (lamA + lamB + mu)) * F (k + 1) + (mu / (lamA + lamB + mu)) * F (k - 1)))
    {i j : ℕ} (hi : i ≤ M) (hij : i + j ≤ n) (hj_up : n - M + 1 ≤ j) :
    f (trapPt i j hi hij) = F (i + j - (n - M)) := by
  let w : TrapState M n → ℝ := fun x ↦ match x with
    | .exit => 0
    | .pt q => if q.1.2.1 ≤ n - M then 0 else f (.pt q) - F (trapOffset M n (.pt q))
  have hhit : ∀ z : TrapState M n,
      markovChainLaw (Measure.dirac z) (trapezoidWalkKernel M n lamA lamB mu)
        {ω | hittingAfter (fun k w ↦ w k) (∅ ∪ (trapLowerRect M n ∪ {trapExit})) 0 ω ≠ ⊤} = 1 :=
    fun z ↦ by simpa only [Set.empty_union] using
      trapLowerRect_union_exit_hittingAfter_ne_top hlamA hlamB hmu z
  have hw_eq := (trapezoidWalkKernel M n lamA lamB mu).eq_hitBeforeProb_of_bounded
    MeasurableSet.empty MeasurableSet.of_discrete (by simp) hhit Measurable.of_discrete
    (trap_abs_bdd w) (fun _ hz ↦ False.elim (Set.notMem_empty _ hz))
    (fun z hz ↦ by
      rcases hz with hz | hz
      · rcases (mem_trapLowerRect_iff z).mp hz with ⟨q, rfl, hq⟩; simp [w, hq]
      · rw [Set.mem_singleton_iff.mp hz, trapExit_def])
    (fun z hz ↦ by
      rw [trapExit_def] at hz
      simp only [Set.empty_union, Set.mem_union, Set.mem_singleton_iff, not_or] at hz
      cases z with
      | exit => exact absurd rfl hz.2
      | pt q =>
        have hq_up : n - M + 1 ≤ q.1.2.1 := by
          have hnot : ¬ q.1.2.1 ≤ n - M := fun h ↦ hz.1 h; omega
        obtain ⟨hk0, hkM, hq_serv, _, _, _, _, _, _⟩ := trapUpperTri_step_offsets hMn hq_up
        let g : TrapState M n → ℝ := fun y ↦ f y - w y
        have hg_exit : g trapExit = F (M + 1) := by
          dsimp only [g]; rw [hf_exit, hF_succ, zero_sub, neg_eq_zero, trapExit_def]
        have hg_0nM : g (trapPt 0 (n - M) (Nat.zero_le M) (by omega)) = F 0 := by
          have hw0 : w (trapPt 0 (n - M) (Nat.zero_le M) (by omega)) = 0 := by
            rw [trapPt_def]; dsimp only [w]; simp only [trapCoord_snd]; exact ite_eq_left le_rfl
          dsimp only [g]; rw [hw0, sub_zero, hF_0]
        obtain ⟨hA, hB, hS⟩ := trapUpperTri_eval_neighbor hMn (F := F) hq_up g hg_exit
          (fun q' hq' ↦ by dsimp [g, w, trapOffset]; rw [ite_eq_right (by omega)]; ring) hg_0nM
        have hwg : ∀ y, w y = f y - g y := fun y ↦ by dsimp [g]; ring
        rw [trapezoidWalkKernel_integral hlamA hlamB hmu hq_serv w, hwg (trapStepA q),
          hwg (trapStepB q), hwg (trapStepS q), hA, hB, hS]
        dsimp only [w, trapOffset]
        rw [ite_eq_right (by omega : ¬ q.1.2.1 ≤ n - M), hf_step hq_serv,
          hF_step (q.1.1.1 + q.1.2.1 - (n - M)) hk0 hkM]; ring)
    (trapPt i j hi hij)
  rw [(trapezoidWalkKernel M n lamA lamB mu).hitBeforeProb_empty_left _ _] at hw_eq
  rw [trapPt_def] at hw_eq; dsimp only [w, trapOffset] at hw_eq
  simp only [trapCoord_fst, trapCoord_snd,
    ite_eq_right (by omega : ¬ j ≤ n - M), ← trapPt_def] at hw_eq
  linarith

/-- Direct hitting probability of `trapLowerRect M n` before exiting from any upper-triangle
point (`n - M + 1 ≤ j`, `i + j ≤ n`). -/
theorem trapHitLowerRectProb_eq_upperTriProb {M n : ℕ} (hMn : M < n) {lamA lamB mu : ℝ}
    (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {i j : ℕ}
    (hi : i ≤ M) (hij : i + j ≤ n) (hj_up : n - M + 1 ≤ j) :
    (trapezoidWalkKernel M n lamA lamB mu).hitBeforeProb (trapLowerRect M n) {trapExit}
        (trapPt i j hi hij) = upperTriProb (lamA + lamB) mu M (i + j - (n - M)) := by
  have hdisj : Disjoint (trapLowerRect M n) {trapExit} := Set.disjoint_left.mpr fun x hx hxt ↦ by
    rw [Set.mem_singleton_iff.mp hxt, trapExit_def] at hx; simp [trapLowerRect] at hx
  let u : TrapState M n → ℝ := fun x ↦ match x with
    | .exit => 0
    | .pt q =>
      if q.1.2.1 ≤ n - M then 1 else upperTriProb (lamA + lamB) mu M (q.1.1.1 + q.1.2.1 - (n - M))
  have hu_eq := (trapezoidWalkKernel M n lamA lamB mu).eq_hitBeforeProb_of_bounded
    MeasurableSet.of_discrete MeasurableSet.of_discrete hdisj
    (trapLowerRect_union_exit_hittingAfter_ne_top hlamA hlamB hmu) Measurable.of_discrete
    (trap_abs_bdd u)
    (fun z hz ↦ by
      obtain ⟨q, rfl, hq⟩ := (mem_trapLowerRect_iff z).mp hz
      dsimp only [u]; exact ite_eq_left hq)
    (fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz, trapExit_def])
    (fun z hz ↦ by
      rw [trapExit_def] at hz
      simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hz
      cases z with
      | exit => exact absurd rfl hz.2
      | pt q =>
        have hq_up : n - M + 1 ≤ q.1.2.1 := by
          have hnot : ¬ q.1.2.1 ≤ n - M := fun h ↦ hz.1 h; omega
        obtain ⟨hk0, hkM, hq_serv, _, _, _, _, _, _⟩ := trapUpperTri_step_offsets hMn hq_up
        obtain ⟨hA, hB, hS⟩ := trapUpperTri_eval_neighbor hMn
          (F := upperTriProb (lamA + lamB) mu M) hq_up u
          (by rw [trapExit_def]; simp [u, upperTriProb_succ])
          (fun q' hq' ↦ by dsimp [u]; rw [ite_eq_right (by omega)])
          (by
            rw [trapPt_def]; dsimp only [u]
            simp only [trapCoord_snd, upperTriProb_zero (add_nonneg hlamA hlamB) hmu]
            exact ite_eq_left le_rfl)
        rw [trapezoidWalkKernel_integral hlamA hlamB hmu hq_serv u, hA, hB, hS]
        dsimp only [u]; rw [ite_eq_right (by omega)]
        exact upperTriProb_harmonic hlamA hlamB hmu M hk0 hkM)
    (trapPt i j hi hij)
  have hu_pt : u (trapPt i j hi hij) = upperTriProb (lamA + lamB) mu M (i + j - (n - M)) := by
    rw [trapPt_def]; dsimp only [u]; simp only [trapCoord_fst, trapCoord_snd]
    exact ite_eq_right (by omega)
  rw [← hu_eq, hu_pt]

/-- **Upper-triangle 1D factorization for `trapHitZeroProb`.** -/
theorem trapHitZeroProb_upper_triangle {M n : ℕ} (_hM : 1 ≤ M) (hMn : M < n) {lamA lamB mu : ℝ}
    (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {i j : ℕ}
    (hi : i ≤ M) (hij : i + j ≤ n) (hj_up : n - M + 1 ≤ j) :
    trapHitZeroProb M n lamA lamB mu (trapPt i j hi hij) =
      upperTriProb (lamA + lamB) mu M (i + j - (n - M)) *
        trapHitZeroProb M n lamA lamB mu (trapPt 0 (n - M) (Nat.zero_le M) (by omega)) := by
  have hlam : 0 ≤ lamA + lamB := add_nonneg hlamA hlamB
  set c := trapHitZeroProb M n lamA lamB mu (trapPt 0 (n - M) (Nat.zero_le M) (by omega))
  exact trapUpperTri_eq_of_step hMn (c₀ := 0) hlamA hlamB hmu
    (trapHitZeroProb M n lamA lamB mu) (fun k ↦ upperTriProb (lamA + lamB) mu M k * c)
    (trapHitZeroProb_trapExit M n lamA lamB mu)
    (fun hq ↦ by (conv_rhs => rw [zero_add]); exact trapHitZeroProb_eq_step hlamA hlamB hmu hq)
    (by rw [upperTriProb_zero hlam hmu, one_mul]) (by rw [upperTriProb_succ, zero_mul])
    (fun k hk0 hkM ↦ by
      rw [zero_add]; nth_rw 1 [upperTriProb_harmonic hlamA hlamB hmu M hk0 hkM]; ring)
    hi hij hj_up

/-- **Upper-triangle 1D factorization for `trapExpectedTime`.** -/
theorem trapExpectedTime_upper_triangle {M n : ℕ} (_hM : 1 ≤ M) (hMn : M < n) {lamA lamB mu : ℝ}
    (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {i j : ℕ}
    (hi : i ≤ M) (hij : i + j ≤ n) (hj_up : n - M + 1 ≤ j) :
    trapExpectedTime M n lamA lamB mu (trapPt i j hi hij) =
      upperTriTime (lamA + lamB) mu M (i + j - (n - M)) +
        upperTriProb (lamA + lamB) mu M (i + j - (n - M)) *
          trapExpectedTime M n lamA lamB mu (trapPt 0 (n - M) (Nat.zero_le M) (by omega)) := by
  have hlam : 0 ≤ lamA + lamB := add_nonneg hlamA hlamB
  set c := trapExpectedTime M n lamA lamB mu (trapPt 0 (n - M) (Nat.zero_le M) (by omega))
  exact trapUpperTri_eq_of_step hMn (c₀ := 1 / (lamA + lamB + mu)) hlamA hlamB hmu
    (trapExpectedTime M n lamA lamB mu)
    (fun k ↦ upperTriTime (lamA + lamB) mu M k + upperTriProb (lamA + lamB) mu M k * c)
    (trapExpectedTime_trapExit M n lamA lamB mu)
    (fun hq ↦ trapExpectedTime_eq_step hlamA hlamB hmu hq)
    (by rw [upperTriTime_zero, upperTriProb_zero hlam hmu, zero_add, one_mul])
    (by rw [upperTriTime_succ, upperTriProb_succ, zero_mul, add_zero])
    (fun k hk0 hkM ↦ by
      nth_rw 1 [upperTriTime_poisson hlamA hlamB hmu M hk0 hkM,
        upperTriProb_harmonic hlamA hlamB hmu M hk0 hkM]; ring)
    hi hij hj_up

/-- Corrected upper-triangle row formula for `trapHitZeroProb` at `(i, n - M + 1)` (`0 ≤ i < M`). -/
theorem trapHitZeroProb_row {M n i : ℕ} (hM : 1 ≤ M) (hMn : M < n) (hi : i < M)
    {lamA lamB mu : ℝ} (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) :
    let ρ := (lamA + lamB) / mu; let η := trapHitZeroProb M n lamA lamB mu
    η (trapPt i (n - M + 1) hi.le (by omega)) =
      (if ρ = 1 then ((M - i : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)
        else (1 - ρ ^ (M - i)) / (1 - ρ ^ (M + 1))) *
        η (trapPt 0 (n - M) (Nat.zero_le M) (by omega)) := by
  dsimp only
  have h := trapHitZeroProb_upper_triangle hM hMn hlamA hlamB hmu (i := i) (j := n - M + 1)
    hi.le (by omega) (by omega)
  rw [show i + (n - M + 1) - (n - M) = i + 1 by omega] at h
  rw [h, upperTriProb_def, show M + 1 - (i + 1) = M - i by omega]

/-- Corrected blue-diagonal formula for `trapHitZeroProb` at `(i, n - i)` (`0 ≤ i < M`). -/
theorem trapHitZeroProb_blue_diagonal {M n i : ℕ} (hM : 1 ≤ M) (hMn : M < n) (hi : i < M)
    {lamA lamB mu : ℝ} (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) :
    let ρ := (lamA + lamB) / mu; let η := trapHitZeroProb M n lamA lamB mu
    η (trapPt i (n - i) hi.le (by omega)) =
      (if ρ = 1 then (1 : ℝ) / ((M + 1 : ℕ) : ℝ) else (1 - ρ) / (1 - ρ ^ (M + 1))) *
        η (trapPt 0 (n - M) (Nat.zero_le M) (by omega)) := by
  dsimp only
  have h := trapHitZeroProb_upper_triangle hM hMn hlamA hlamB hmu (i := i) (j := n - i)
    hi.le (by omega) (by omega)
  rw [show i + (n - i) - (n - M) = M by omega] at h
  rw [h, upperTriProb_def, show M + 1 - M = 1 by omega, pow_one, Nat.cast_one]

/-- Corrected upper-triangle row formula for `trapExpectedTime` at `(i, n - M + 1)` (`0 ≤ i < M`).
-/
theorem trapExpectedTime_row {M n i : ℕ} (hM : 1 ≤ M) (hMn : M < n) (hi : i < M)
    {lamA lamB mu : ℝ} (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) :
    let ρ := (lamA + lamB) / mu; let κ := trapExpectedTime M n lamA lamB mu
    κ (trapPt i (n - M + 1) hi.le (by omega)) =
      (if ρ = 1 then ((i + 1 : ℕ) : ℝ) * ((M - i : ℕ) : ℝ) / (2 * mu) +
          (((M - i : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) *
            κ (trapPt 0 (n - M) (Nat.zero_le M) (by omega))
      else (((i + 1 : ℕ) : ℝ) * (1 - ρ ^ (M + 1)) -
            ((M + 1 : ℕ) : ℝ) * (ρ ^ (M - i) - ρ ^ (M + 1))) /
          (mu * (1 - ρ) * (1 - ρ ^ (M + 1))) +
          ((1 - ρ ^ (M - i)) / (1 - ρ ^ (M + 1))) *
            κ (trapPt 0 (n - M) (Nat.zero_le M) (by omega))) := by
  dsimp only
  have h := trapExpectedTime_upper_triangle hM hMn hlamA hlamB hmu (i := i) (j := n - M + 1)
    hi.le (by omega) (by omega)
  rw [show i + (n - M + 1) - (n - M) = i + 1 by omega] at h
  rw [h, upperTriTime_def, upperTriProb_def, show M + 1 - (i + 1) = M - i by omega]
  by_cases h1 : (lamA + lamB) / mu = 1 <;> simp [h1]

/-- Corrected blue-diagonal formula for `trapExpectedTime` at `(i, n - i)` (`0 ≤ i < M`). -/
theorem trapExpectedTime_blue_diagonal {M n i : ℕ} (hM : 1 ≤ M) (hMn : M < n) (hi : i < M)
    {lamA lamB mu : ℝ} (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) :
    let ρ := (lamA + lamB) / mu; let κ := trapExpectedTime M n lamA lamB mu
    κ (trapPt i (n - i) hi.le (by omega)) =
      (if ρ = 1 then (M : ℝ) / (2 * mu) +
          ((1 : ℝ) / ((M + 1 : ℕ) : ℝ)) * κ (trapPt 0 (n - M) (Nat.zero_le M) (by omega))
      else ((M : ℝ) * (1 - ρ) - ρ * (1 - ρ ^ M)) / (mu * (1 - ρ) * (1 - ρ ^ (M + 1))) +
          ((1 - ρ) / (1 - ρ ^ (M + 1))) * κ (trapPt 0 (n - M) (Nat.zero_le M) (by omega))) := by
  dsimp only
  have h := trapExpectedTime_upper_triangle hM hMn hlamA hlamB hmu (i := i) (j := n - i)
    hi.le (by omega) (by omega)
  rw [show i + (n - i) - (n - M) = M by omega] at h
  rw [h, upperTriTime_def, upperTriProb_def, show M + 1 - M = 1 by omega]
  by_cases h1 : (lamA + lamB) / mu = 1
  · simp [h1]
  · simp only [ite_eq_right h1, pow_one, Nat.cast_one]
    congr 2; rw [pow_succ ((lamA + lamB) / mu) M]; push_cast; ring

private lemma trapRect_ext_step_eq {M n : ℕ} (hM : 1 ≤ M) (hMn : M < n)
    {lamA lamB mu c₀ : ℝ} (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu)
    {f : TrapState M n → ℝ} {U : ℕ → ℝ}
    (hU_zero : U 0 = f (trapPt 0 (n - M) (Nat.zero_le M) (by omega))) (hU_succ : U (M + 1) = 0)
    (hU_step : ∀ k : ℕ, 1 ≤ k → k ≤ M →
      U k = c₀ + ((lamA / (lamA + lamB + mu)) * U (k + 1) +
        (lamB / (lamA + lamB + mu)) * U (k + 1) + (mu / (lamA + lamB + mu)) * U (k - 1)))
    (hf_sys : TrapStepEquations M n hM hMn lamA lamB mu c₀ f U) :
    let fext : TrapState M n → ℝ := fun x ↦ match x with
      | .exit => 0
      | .pt q => if q.1.2.1 ≤ n - M then f (.pt q) else U (q.1.1.1 + q.1.2.1 - (n - M))
    ∀ x : TrapState M n, x ∉ ({trapServ, trapExit} : Set (TrapState M n)) →
      fext x = c₀ + ∫ y, fext y ∂(trapezoidWalkKernel M n lamA lamB mu x) := by
  intro fext x hx
  rcases hf_sys with ⟨hf_0nM, hf_0j, hf_MnM, hf_inM, hf_Mj, hf_ij⟩
  rw [trapExit_def] at hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  cases x with
  | exit => exact absurd rfl hx.2
  | pt q =>
    rw [trapezoidWalkKernel_integral hlamA hlamB hmu hx.1 fext]
    set a := q.1.1.1; set b := q.1.2.1; have haM : a ≤ M := Nat.lt_succ_iff.mp q.1.1.2
    have hlow_eval : ∀ {i' j' : ℕ} (hi' : i' ≤ M) (hj' : j' ≤ n - M),
        fext (trapPt i' j' hi' (by omega)) = f (trapPt i' j' hi' (by omega)) := fun hi' hj' ↦ by
      rw [trapPt_def]; dsimp only [fext]; simp only [trapCoord_snd]; exact ite_eq_left hj'
    have hup_eval : ∀ {i' j' : ℕ} (hi' : i' ≤ M) (hij' : i' + j' ≤ n) (hj' : n - M + 1 ≤ j'),
        fext (trapPt i' j' hi' hij') = U (i' + j' - (n - M)) := fun hi' hij' hj' ↦ by
      rw [trapPt_def]; dsimp only [fext]; simp only [trapCoord_fst, trapCoord_snd]
      exact ite_eq_right (by omega)
    by_cases hlow : b ≤ n - M
    · have hfq : fext (.pt q) = f (trapPt a b haM q.2) := by
        rw [trapPt_def, trapCoord_def]; dsimp only [fext]; exact ite_eq_left hlow
      rw [hfq]
      rcases eq_or_lt_of_le hlow with hb_eq | hb_lt
      · by_cases ha0 : a = 0
        · rw [trapStepA_q_right (by omega) (by omega), trapStepB_q_up (by omega),
            trapStepS_q_down ha0, hlow_eval (by omega) (by omega),
            hup_eval (by omega) (by omega) (by omega), hlow_eval (Nat.zero_le M) (by omega),
            trap_eq_f f a b 0 (n - M) (Nat.zero_le M) (by omega) ha0 hb_eq,
            trap_eq_f f (a + 1) b 1 (n - M) hM (by omega) (by omega) hb_eq,
            trap_eq_f f 0 (b - 1) 0 (n - M - 1) (Nat.zero_le M) (by omega) rfl (by omega),
            show a + (b + 1) - (n - M) = 1 by omega]; linarith [hf_0nM]
        · by_cases haM_eq : a = M
          · have eA : fext (trapStepA q) = f (trapPt M (n - M) le_rfl (by omega)) := by
              rw [trapStepA_q_stay haM_eq, hfq]
              exact trap_eq_f f a b M (n - M) le_rfl (by omega) haM_eq hb_eq
            have hfext_exit : fext trapExit = 0 := by rw [trapExit_def]
            rw [eA, trapStepB_q_exit (by omega), trapStepS_q_left (by omega), hfext_exit,
              hlow_eval (by omega) (by omega), mul_zero, add_zero,
              trap_eq_f f a b M (n - M) le_rfl (by omega) haM_eq hb_eq,
              trap_eq_f f (a - 1) b (M - 1) (n - M) (by omega) (by omega) (by omega) hb_eq]
            linarith [hf_MnM]
          · have ha0' : 0 < a := Nat.pos_of_ne_zero ha0
            have haM' : a < M := lt_of_le_of_ne haM haM_eq
            rw [trapStepA_q_right haM' (by omega), trapStepB_q_up (by omega),
              trapStepS_q_left ha0', hlow_eval haM' (by omega),
              hup_eval haM'.le (by omega) (by omega), hlow_eval (by omega) (by omega),
              trap_eq_f f a b a (n - M) haM'.le (by omega) rfl hb_eq,
              trap_eq_f f (a + 1) b (a + 1) (n - M) haM' (by omega) rfl hb_eq,
              trap_eq_f f (a - 1) b (a - 1) (n - M) (by omega) (by omega) rfl hb_eq,
              show a + (b + 1) - (n - M) = a + 1 by omega]; linarith [hf_inM a ha0' haM']
      · by_cases ha0 : a = 0
        · have hb0 : 0 < b := by
            by_contra! hb0
            have hq_serv : TrapState.pt q = trapServ := by
              rw [trapServ_def, trapCoord_def]
              exact congrArg TrapState.pt (Subtype.ext (Prod.ext (Fin.ext ha0)
                (Fin.ext (Nat.eq_zero_of_le_zero hb0))))
            exact hx.1 hq_serv
          rw [trapStepA_q_right (by omega) (by omega), trapStepB_q_up (by omega),
            trapStepS_q_down ha0, hlow_eval (by omega) hb_lt.le,
            hlow_eval haM (by omega), hlow_eval (Nat.zero_le M) (by omega),
            trap_eq_f f a b 0 b (Nat.zero_le M) (by omega) ha0 rfl,
            trap_eq_f f (a + 1) b 1 b hM (by omega) (by omega) rfl,
            trap_eq_f f a (b + 1) 0 (b + 1) (Nat.zero_le M) (by omega) ha0 rfl]
          linarith [hf_0j b hb0 hb_lt]
        · by_cases haM_eq : a = M
          · have eA : fext (trapStepA q) = f (trapPt M b le_rfl (by omega)) := by
              rw [trapStepA_q_stay haM_eq, hfq]
              exact trap_eq_f f a b M b le_rfl (by omega) haM_eq rfl
            rw [eA, trapStepB_q_up (by omega), trapStepS_q_left (by omega),
              hlow_eval haM (by omega), hlow_eval (by omega) hb_lt.le,
              trap_eq_f f a b M b le_rfl (by omega) haM_eq rfl,
              trap_eq_f f a (b + 1) M (b + 1) le_rfl (by omega) haM_eq rfl,
              trap_eq_f f (a - 1) b (M - 1) b (by omega) (by omega) (by omega) rfl]
            linarith [hf_Mj b hb_lt]
          · have ha0' : 0 < a := Nat.pos_of_ne_zero ha0
            have haM' : a < M := lt_of_le_of_ne haM haM_eq
            rw [trapStepA_q_right haM' (by omega), trapStepB_q_up (by omega),
              trapStepS_q_left ha0', hlow_eval haM' hb_lt.le, hlow_eval haM'.le (by omega),
              hlow_eval (by omega) hb_lt.le]; linarith [hf_ij a b ha0' haM' hb_lt]
    · have hq_up : n - M + 1 ≤ b := by omega
      obtain ⟨hk0, hkM, _, _, _, _, _, _, _⟩ := trapUpperTri_step_offsets hMn hq_up
      have h0_eval : fext (trapPt 0 (n - M) (Nat.zero_le M) (by omega)) = U 0 := by
        rw [trapPt_def]; dsimp only [fext]
        simp only [trapCoord_snd, ite_eq_left le_rfl, ← trapPt_def, hU_zero]
      obtain ⟨hA, hB, hS⟩ := trapUpperTri_eval_neighbor hMn (F := U) hq_up fext
        (by rw [trapExit_def]; dsimp [fext]; exact hU_succ.symm)
        (fun q' hq' ↦ by dsimp [fext]; rw [ite_eq_right (by omega)]) h0_eval
      rw [hA, hB, hS]; dsimp only [fext]; rw [ite_eq_right hlow]
      exact hU_step (a + b - (n - M)) hk0 hkM

/-- Uniqueness of the closed 7-case lower-rectangle system for `η`. -/
theorem trapHitZeroProb_eq_of_rect_system {M n : ℕ} (hM : 1 ≤ M) (hMn : M < n)
    {lamA lamB mu : ℝ} (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu)
    {u : TrapState M n → ℝ} (hu_serv : u trapServ = 1)
    (hu_0nM : u (trapPt 0 (n - M) (Nat.zero_le M) (by omega)) =
      (mu / (lamA + lamB + mu)) * u (trapPt 0 (n - M - 1) (Nat.zero_le M) (by omega)) +
        (lamA / (lamA + lamB + mu)) * u (trapPt 1 (n - M) hM (by omega)) +
        (lamB / (lamA + lamB + mu)) * (upperTriProb (lamA + lamB) mu M 1 *
          u (trapPt 0 (n - M) (Nat.zero_le M) (by omega))))
    (hu_0j : ∀ (j : ℕ) (_ : 0 < j) (hjnM : j < n - M), u (trapPt 0 j (Nat.zero_le M) (by omega)) =
      (mu / (lamA + lamB + mu)) * u (trapPt 0 (j - 1) (Nat.zero_le M) (by omega)) +
        (lamA / (lamA + lamB + mu)) * u (trapPt 1 j hM (by omega)) +
        (lamB / (lamA + lamB + mu)) * u (trapPt 0 (j + 1) (Nat.zero_le M) (by omega)))
    (hu_MnM : u (trapPt M (n - M) le_rfl (by omega)) =
      (mu / (lamA + lamB + mu)) * u (trapPt (M - 1) (n - M) (by omega) (by omega)) +
        (lamA / (lamA + lamB + mu)) * u (trapPt M (n - M) le_rfl (by omega)))
    (hu_inM : ∀ (i : ℕ) (_ : 0 < i) (hiM : i < M), u (trapPt i (n - M) hiM.le (by omega)) =
      (mu / (lamA + lamB + mu)) * u (trapPt (i - 1) (n - M) (by omega) (by omega)) +
        (lamA / (lamA + lamB + mu)) * u (trapPt (i + 1) (n - M) hiM (by omega)) +
        (lamB / (lamA + lamB + mu)) * (upperTriProb (lamA + lamB) mu M (i + 1) *
          u (trapPt 0 (n - M) (Nat.zero_le M) (by omega))))
    (hu_Mj : ∀ (j : ℕ) (hjnM : j < n - M), u (trapPt M j le_rfl (by omega)) =
      (mu / (lamA + lamB + mu)) * u (trapPt (M - 1) j (by omega) (by omega)) +
        (lamA / (lamA + lamB + mu)) * u (trapPt M j le_rfl (by omega)) +
        (lamB / (lamA + lamB + mu)) * u (trapPt M (j + 1) le_rfl (by omega)))
    (hu_ij : ∀ (i j : ℕ) (_ : 0 < i) (hiM : i < M) (hjnM : j < n - M),
      u (trapPt i j hiM.le (by omega)) =
        (mu / (lamA + lamB + mu)) * u (trapPt (i - 1) j (by omega) (by omega)) +
          (lamA / (lamA + lamB + mu)) * u (trapPt (i + 1) j hiM (by omega)) +
          (lamB / (lamA + lamB + mu)) * u (trapPt i (j + 1) hiM.le (by omega)))
    {i j : ℕ} (hi : i ≤ M) (hj : j ≤ n - M) :
    u (trapPt i j hi (by omega)) = trapHitZeroProb M n lamA lamB mu (trapPt i j hi (by omega)) := by
  have hlam : 0 ≤ lamA + lamB := add_nonneg hlamA hlamB
  set c := u (trapPt 0 (n - M) (Nat.zero_le M) (by omega))
  let U : ℕ → ℝ := fun k ↦ upperTriProb (lamA + lamB) mu M k * c
  have hsys : TrapStepEquations M n hM hMn lamA lamB mu 0 u U :=
    ⟨by (conv_rhs => rw [zero_add]); exact hu_0nM,
     fun j hj0 hjnM ↦ by (conv_rhs => rw [zero_add]); exact hu_0j j hj0 hjnM,
     by (conv_rhs => rw [zero_add]); exact hu_MnM,
     fun i hi0 hiM ↦ by (conv_rhs => rw [zero_add]); exact hu_inM i hi0 hiM,
     fun j hjnM ↦ by (conv_rhs => rw [zero_add]); exact hu_Mj j hjnM,
     fun i j hi0 hiM hjnM ↦ by (conv_rhs => rw [zero_add]); exact hu_ij i j hi0 hiM hjnM⟩
  have hstep := trapRect_ext_step_eq hM hMn (c₀ := 0) hlamA hlamB hmu (f := u) (U := U)
    (by simp [U, upperTriProb_zero hlam hmu, c]) (by simp [U, upperTriProb_succ])
    (fun k hk0 hkM ↦ by
      dsimp only [U]; rw [zero_add]; nth_rw 1 [upperTriProb_harmonic hlamA hlamB hmu M hk0 hkM]
      ring) hsys
  let uext : TrapState M n → ℝ := fun x ↦ match x with
    | .exit => 0
    | .pt q => if q.1.2.1 ≤ n - M then u (.pt q) else U (q.1.1.1 + q.1.2.1 - (n - M))
  have huext_eq := trapHitZeroProb_eq_of_system hlamA hlamB hmu (u := uext)
    (by
      rw [trapServ_def]; dsimp only [uext]
      simp only [trapCoord_snd, ite_eq_left (Nat.zero_le (n - M)), ← trapServ_def, hu_serv])
    (by rw [trapExit_def])
    (fun x hx ↦ by have h := hstep x hx; (conv_rhs at h => rw [zero_add]); exact h)
  have hpt : uext (trapPt i j hi (by omega)) = u (trapPt i j hi (by omega)) := by
    rw [trapPt_def]; dsimp only [uext]; simp only [trapCoord_snd, ite_eq_left hj, ← trapPt_def]
  rw [← hpt, huext_eq]

/-- Uniqueness of the closed 7-case lower-rectangle system for repaired `κ`. -/
theorem trapExpectedTime_eq_of_rect_system {M n : ℕ} (hM : 1 ≤ M) (hMn : M < n)
    {lamA lamB mu : ℝ} (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu)
    {v : TrapState M n → ℝ} (hv_serv : v trapServ = 0)
    (hv_0nM : v (trapPt 0 (n - M) (Nat.zero_le M) (by omega)) = 1 / (lamA + lamB + mu) +
      ((mu / (lamA + lamB + mu)) * v (trapPt 0 (n - M - 1) (Nat.zero_le M) (by omega)) +
        (lamA / (lamA + lamB + mu)) * v (trapPt 1 (n - M) hM (by omega)) +
        (lamB / (lamA + lamB + mu)) * (upperTriTime (lamA + lamB) mu M 1 +
          upperTriProb (lamA + lamB) mu M 1 * v (trapPt 0 (n - M) (Nat.zero_le M) (by omega)))))
    (hv_0j : ∀ (j : ℕ) (_ : 0 < j) (hjnM : j < n - M), v (trapPt 0 j (Nat.zero_le M) (by omega)) =
      1 / (lamA + lamB + mu) +
        ((mu / (lamA + lamB + mu)) * v (trapPt 0 (j - 1) (Nat.zero_le M) (by omega)) +
          (lamA / (lamA + lamB + mu)) * v (trapPt 1 j hM (by omega)) +
          (lamB / (lamA + lamB + mu)) * v (trapPt 0 (j + 1) (Nat.zero_le M) (by omega))))
    (hv_MnM : v (trapPt M (n - M) le_rfl (by omega)) = 1 / (lamA + lamB + mu) +
      ((mu / (lamA + lamB + mu)) * v (trapPt (M - 1) (n - M) (by omega) (by omega)) +
        (lamA / (lamA + lamB + mu)) * v (trapPt M (n - M) le_rfl (by omega))))
    (hv_inM : ∀ (i : ℕ) (_ : 0 < i) (hiM : i < M), v (trapPt i (n - M) hiM.le (by omega)) =
      1 / (lamA + lamB + mu) +
        ((mu / (lamA + lamB + mu)) * v (trapPt (i - 1) (n - M) (by omega) (by omega)) +
          (lamA / (lamA + lamB + mu)) * v (trapPt (i + 1) (n - M) hiM (by omega)) +
          (lamB / (lamA + lamB + mu)) * (upperTriTime (lamA + lamB) mu M (i + 1) +
            upperTriProb (lamA + lamB) mu M (i + 1) *
              v (trapPt 0 (n - M) (Nat.zero_le M) (by omega)))))
    (hv_Mj : ∀ (j : ℕ) (hjnM : j < n - M), v (trapPt M j le_rfl (by omega)) =
      1 / (lamA + lamB + mu) +
        ((mu / (lamA + lamB + mu)) * v (trapPt (M - 1) j (by omega) (by omega)) +
          (lamA / (lamA + lamB + mu)) * v (trapPt M j le_rfl (by omega)) +
          (lamB / (lamA + lamB + mu)) * v (trapPt M (j + 1) le_rfl (by omega))))
    (hv_ij : ∀ (i j : ℕ) (_ : 0 < i) (hiM : i < M) (hjnM : j < n - M),
      v (trapPt i j hiM.le (by omega)) = 1 / (lamA + lamB + mu) +
        ((mu / (lamA + lamB + mu)) * v (trapPt (i - 1) j (by omega) (by omega)) +
          (lamA / (lamA + lamB + mu)) * v (trapPt (i + 1) j hiM (by omega)) +
          (lamB / (lamA + lamB + mu)) * v (trapPt i (j + 1) hiM.le (by omega))))
    {i j : ℕ} (hi : i ≤ M) (hj : j ≤ n - M) :
    v (trapPt i j hi (by omega)) =
      trapExpectedTime M n lamA lamB mu (trapPt i j hi (by omega)) := by
  have hlam : 0 ≤ lamA + lamB := add_nonneg hlamA hlamB
  set c := v (trapPt 0 (n - M) (Nat.zero_le M) (by omega))
  let U : ℕ → ℝ := fun k ↦
    upperTriTime (lamA + lamB) mu M k + upperTriProb (lamA + lamB) mu M k * c
  have hstep := trapRect_ext_step_eq hM hMn (c₀ := 1 / (lamA + lamB + mu)) hlamA hlamB hmu
    (f := v) (U := U)
    (by simp [U, upperTriTime_zero, upperTriProb_zero hlam hmu, c])
    (by simp [U, upperTriTime_succ, upperTriProb_succ])
    (fun k hk0 hkM ↦ by
      dsimp only [U]
      nth_rw 1 [upperTriTime_poisson hlamA hlamB hmu M hk0 hkM,
        upperTriProb_harmonic hlamA hlamB hmu M hk0 hkM]; ring)
    ⟨hv_0nM, hv_0j, hv_MnM, hv_inM, hv_Mj, hv_ij⟩
  let vext : TrapState M n → ℝ := fun x ↦ match x with
    | .exit => 0
    | .pt q => if q.1.2.1 ≤ n - M then v (.pt q) else U (q.1.1.1 + q.1.2.1 - (n - M))
  have hvext_eq := trapExpectedTime_eq_of_system hlamA hlamB hmu (v := vext)
    (by
      rw [trapServ_def]; dsimp only [vext]
      simp only [trapCoord_snd, ite_eq_left (Nat.zero_le (n - M)), ← trapServ_def, hv_serv])
    (by rw [trapExit_def]) hstep
  have hpt : vext (trapPt i j hi (by omega)) = v (trapPt i j hi (by omega)) := by
    rw [trapPt_def]; dsimp only [vext]; simp only [trapCoord_snd, ite_eq_left hj, ← trapPt_def]
  rw [← hpt, hvext_eq]

end TrapezoidWalk

/-! ### 4. Section 6 Source Discrepancy Witnesses -/

section Section6Errata

private lemma classOptAThreshold_eq_one_of {R_A C_A lamA mu : ℝ} (hlamA : 0 < lamA)
    (hmu : 0 < mu) (hlow : 1 ≤ R_A * mu / C_A) (hhigh : R_A * mu / C_A < 2 + lamA / mu) :
    classOptAThreshold R_A C_A lamA mu = 1 := by
  have hρ : 0 < lamA / mu := div_pos hlamA hmu; have hy : 0 ≤ R_A * mu / C_A := by linarith
  have hg1 : gamma (lamA / mu) (1 : ℕ) = 1 := by rw [gamma_natCast_eq_sum]; simp
  have hg2 : gamma (lamA / mu) (2 : ℕ) = 2 + lamA / mu := by
    rw [gamma_natCast_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  have hle : ((1 : ℕ) : ℝ) ≤ gammaThreshold (lamA / mu) (R_A * mu / C_A) :=
    ((strictMonoOn_gamma hρ).le_iff_le (Set.mem_Ici.mpr (Nat.cast_nonneg _))
      (gammaThreshold_nonneg _ _)).mp (by rw [gamma_gammaThreshold hρ hy, hg1]; exact hlow)
  have hlt : gammaThreshold (lamA / mu) (R_A * mu / C_A) < ((2 : ℕ) : ℝ) :=
    ((strictMonoOn_gamma hρ).lt_iff_lt (gammaThreshold_nonneg _ _)
      (Set.mem_Ici.mpr (Nat.cast_nonneg _))).mp
      (by rw [gamma_gammaThreshold hρ hy, hg2]; exact hhigh)
  rw [classOptAThreshold_eq_floor]
  exact (Nat.floor_eq_iff (gammaThreshold_nonneg _ _)).mpr ⟨hle, by norm_num at hlt ⊢; exact hlt⟩

/-- Witness showing that the source upper-triangle formula using `1 - ρ_A^{M_A^* + 1}` fails when
`λ_B > 0` (`ρ ≠ 1`), whereas `trapHitZeroProb_row` with `1 - ρ^{M_A^* + 1}` gives `10 / 17`. -/
theorem erratum_eta_in_M_add_one :
    let M : ℕ := 1; let n : ℕ := 2; let i : ℕ := 0
    let lamA : ℝ := 1; let lamB : ℝ := 1; let mu : ℝ := 4
    let R_A : ℝ := 1; let C_A : ℝ := 2; let R_B : ℝ := 1; let C_B : ℝ := 2
    let ρ : ℝ := (lamA + lamB) / mu; let ρA : ℝ := lamA / mu
    let η := trapHitZeroProb M n lamA lamB mu
    (0 < lamA ∧ 0 < lamB ∧ 0 < mu ∧ lamA + lamB < mu ∧ 0 < C_A ∧ C_A ≤ R_A * mu ∧
      0 < C_B ∧ C_B ≤ R_B * mu ∧ R_A / C_A ≤ R_B / C_B ∧
      M = classOptAThreshold R_A C_A lamA mu ∧ M < n ∧ i < M ∧ ρ ≠ 1) ∧
      η (trapPt i (n - M + 1) (by omega) (by omega)) = 10 / 17 ∧
      ((1 - ρ ^ (M - i)) / (1 - ρA ^ (M + 1))) *
        η (trapPt 0 (n - M) (by omega) (by omega)) = 8 / 17 ∧
      η (trapPt i (n - M + 1) (by omega) (by omega)) ≠
        ((1 - ρ ^ (M - i)) / (1 - ρA ^ (M + 1))) *
          η (trapPt 0 (n - M) (by omega) (by omega)) := by
  dsimp only
  have hM : (1 : ℕ) = classOptAThreshold 1 2 1 4 :=
    (classOptAThreshold_eq_one_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm
  have hsys := trapHitZeroProb_system (M := 1) (n := 2) le_rfl (by omega)
    (lamA := 1) (lamB := 1) (mu := 4) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hsys; rcases hsys with ⟨_, _, h01, _, h11, _, _, _⟩
  have h02 := trapHitZeroProb_row (M := 1) (n := 2) (i := 0) le_rfl (by omega) (by omega)
    (lamA := 1) (lamB := 1) (mu := 4) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h02; rw [ite_eq_right (by norm_num : ((1 : ℝ) + 1) / 4 ≠ 1)] at h02
  norm_num at h01 h11 h02
  have hη01 : trapHitZeroProb 1 2 1 1 4 (trapPt 0 (2 - 1) (Nat.zero_le 1) (by omega)) = 15 / 17 :=
    by linarith
  have hη02 : trapHitZeroProb 1 2 1 1 4 (trapPt 0 (2 - 1 + 1) (by omega) (by omega)) = 10 / 17 :=
    by linarith
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hM, by omega, by omega, by norm_num⟩, hη02,
    by rw [hη01]; norm_num, by rw [hη01, hη02]; norm_num⟩

private lemma kappa_1_2_1_1_2_values :
    trapExpectedTime 1 2 1 1 2 (trapPt 0 (2 - 1) (Nat.zero_le 1) (by omega)) = 19 / 34 ∧
      trapExpectedTime 1 2 1 1 2 (trapPt 1 (2 - 1) le_rfl (by omega)) = 12 / 17 ∧
      trapExpectedTime 1 2 1 1 2 (trapPt 0 (2 - 1 + 1) (Nat.zero_le 1) (by omega)) = 9 / 17 := by
  have hsys := trapExpectedTime_system (M := 1) (n := 2) le_rfl (by omega)
    (lamA := 1) (lamB := 1) (mu := 2) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hsys; rcases hsys with ⟨_, _, h01, _, h11, _, _, _⟩
  have h02 := trapExpectedTime_row (M := 1) (n := 2) (i := 0) le_rfl (by omega) (by omega)
    (lamA := 1) (lamB := 1) (mu := 2) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h02; rw [ite_eq_left (by norm_num : ((1 : ℝ) + 1) / 2 = 1)] at h02
  norm_num at h01 h11 h02; exact ⟨by linarith, by linarith, by linarith⟩

private lemma eta_1_2_1_1_2_values :
    trapHitZeroProb 1 2 1 1 2 (trapPt 0 (2 - 1) (Nat.zero_le 1) (by omega)) = 12 / 17 ∧
      trapHitZeroProb 1 2 1 1 2 (trapPt 1 (2 - 1) le_rfl (by omega)) = 8 / 17 := by
  have hsys := trapHitZeroProb_system (M := 1) (n := 2) le_rfl (by omega)
    (lamA := 1) (lamB := 1) (mu := 2) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hsys; rcases hsys with ⟨_, _, h01, _, h11, _, _, _⟩
  have h02 := trapHitZeroProb_row (M := 1) (n := 2) (i := 0) le_rfl (by omega) (by omega)
    (lamA := 1) (lamB := 1) (mu := 2) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h02; rw [ite_eq_left (by norm_num : ((1 : ℝ) + 1) / 2 = 1)] at h02
  norm_num at h01 h11 h02; exact ⟨by linarith, by linarith⟩

/-- Witness showing that for `ρ = 1`, the source blue-diagonal formula with leading term `M_A^*`
instead of `M_A^* / (2 μ)` fails (`9/17 ≠ 87/68`). -/
theorem erratum_E_n_planner_B_rho_one :
    let M : ℕ := 1; let n : ℕ := 2; let lamA : ℝ := 1; let lamB : ℝ := 1; let mu : ℝ := 2
    let R_A : ℝ := 1; let C_A : ℝ := 1; let R_B : ℝ := 1; let C_B : ℝ := 1
    let κ := trapExpectedTime M n lamA lamB mu
    (0 < lamA ∧ 0 < lamB ∧ 0 < mu ∧ 0 < C_A ∧ C_A ≤ R_A * mu ∧ 0 < C_B ∧ C_B ≤ R_B * mu ∧
      R_A / C_A ≤ R_B / C_B ∧ M = classOptAThreshold R_A C_A lamA mu ∧ M < n ∧
      (lamA + lamB) / mu = 1) ∧
      κ (trapPt 0 n (by omega) (by omega)) = 9 / 17 ∧
      (M : ℝ) + (1 / ((M : ℝ) + 1)) * κ (trapPt 0 (n - M) (by omega) (by omega)) = 87 / 68 ∧
      κ (trapPt 0 n (by omega) (by omega)) ≠
        (M : ℝ) + (1 / ((M : ℝ) + 1)) * κ (trapPt 0 (n - M) (by omega) (by omega)) := by
  dsimp only
  have hM : (1 : ℕ) = classOptAThreshold 1 1 1 2 :=
    (classOptAThreshold_eq_one_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm
  obtain ⟨h01, _, h02⟩ := kappa_1_2_1_1_2_values
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hM, by omega, by norm_num⟩, h02,
    by rw [h01]; norm_num, by rw [h01, h02]; norm_num⟩

/-- Witness showing that the source linear system for `κ` omits the sojourn term
`+ 1 / (λ_A + λ_B + μ)` and includes a spurious `+ λ_B / (λ_A + λ_B + μ)` at `(M_A^*, n - M_A^*)`.
-/
theorem erratum_kappa_system_missing_sojourn :
    let M : ℕ := 1; let n : ℕ := 2; let lamA : ℝ := 1; let lamB : ℝ := 2; let mu : ℝ := 4
    let R_A : ℝ := 1; let C_A : ℝ := 2; let R_B : ℝ := 1; let C_B : ℝ := 2
    let r : ℝ := lamA + lamB + mu; let κ := trapExpectedTime M n lamA lamB mu
    (0 < lamA ∧ 0 < lamB ∧ 0 < mu ∧ lamA + lamB < mu ∧ 0 < C_A ∧ C_A ≤ R_A * mu ∧
      0 < C_B ∧ C_B ≤ R_B * mu ∧ R_A / C_A ≤ R_B / C_B ∧
      M = classOptAThreshold R_A C_A lamA mu ∧ M < n) ∧
      κ (trapPt 0 (n - M) (by omega) (by omega)) ≠
        (mu / r) * κ (trapPt 0 (n - M - 1) (by omega) (by omega)) +
          (lamA / r) * κ (trapPt 1 (n - M) (by omega) (by omega)) +
          (lamB / r) * κ (trapPt 0 (n - M + 1) (by omega) (by omega)) ∧
      κ (trapPt M (n - M) le_rfl (by omega)) ≠
        (mu / r) * κ (trapPt (M - 1) (n - M) (by omega) (by omega)) +
          (lamA / r) * κ (trapPt M (n - M) le_rfl (by omega)) + lamB / r := by
  dsimp only
  have hM : (1 : ℕ) = classOptAThreshold 1 2 1 4 :=
    (classOptAThreshold_eq_one_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm
  have hsys := trapExpectedTime_system (M := 1) (n := 2) le_rfl (by omega)
    (lamA := 1) (lamB := 2) (mu := 4) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hsys; rcases hsys with ⟨_, _, h01, _, h11, _, _, _⟩
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hM, by omega⟩,
    fun heq ↦ by linarith, fun heq ↦ by linarith⟩

/-- Witness showing that for `ρ = 1`, the source upper-triangle row formula for `κ` with
`(M_A^* - 1)(M_A^* + 1)` instead of `(i + 1)(M_A^* - i) / (2 μ)` fails (`9/17 ≠ 19/68`). -/
theorem erratum_kappa_rho_one_row :
    let M : ℕ := 1; let n : ℕ := 2; let i : ℕ := 0
    let lamA : ℝ := 1; let lamB : ℝ := 1; let mu : ℝ := 2
    let R_A : ℝ := 1; let C_A : ℝ := 1; let R_B : ℝ := 1; let C_B : ℝ := 1
    let κ := trapExpectedTime M n lamA lamB mu
    (0 < lamA ∧ 0 < lamB ∧ 0 < mu ∧ 0 < C_A ∧ C_A ≤ R_A * mu ∧ 0 < C_B ∧ C_B ≤ R_B * mu ∧
      R_A / C_A ≤ R_B / C_B ∧ M = classOptAThreshold R_A C_A lamA mu ∧ M < n ∧ i < M ∧
      (lamA + lamB) / mu = 1) ∧
      κ (trapPt i (n - M + 1) (by omega) (by omega)) = 9 / 17 ∧
      ((M : ℝ) - 1) * ((M : ℝ) + 1) +
        (((M - i : ℕ) : ℝ) / ((M : ℝ) + 1)) * κ (trapPt 0 (n - M) (by omega) (by omega)) =
          19 / 68 ∧
      κ (trapPt i (n - M + 1) (by omega) (by omega)) ≠
        ((M : ℝ) - 1) * ((M : ℝ) + 1) + (((M - i : ℕ) : ℝ) / ((M : ℝ) + 1)) *
          κ (trapPt 0 (n - M) (by omega) (by omega)) := by
  dsimp only
  have hM : (1 : ℕ) = classOptAThreshold 1 1 1 2 :=
    (classOptAThreshold_eq_one_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm
  obtain ⟨h01, _, h02⟩ := kappa_1_2_1_1_2_values
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hM, by omega, by omega, by norm_num⟩, h02,
    by rw [h01]; norm_num, by rw [h01, h02]; norm_num⟩

/-- Witness showing that the 1D upper-triangle reduction fails at the blue-diagonal right endpoint
`(M_A^*, n - M_A^*)` (`η(1, 1) = 8/17 ≠ 6/17`, `κ(1, 1) = 12/17 ≠ 9/17`). -/
theorem erratum_blue_diagonal_right_endpoint :
    let M : ℕ := 1; let n : ℕ := 2; let lamA : ℝ := 1; let lamB : ℝ := 1; let mu : ℝ := 2
    let R_A : ℝ := 1; let C_A : ℝ := 1; let R_B : ℝ := 1; let C_B : ℝ := 1
    let η := trapHitZeroProb M n lamA lamB mu; let κ := trapExpectedTime M n lamA lamB mu
    (0 < lamA ∧ 0 < lamB ∧ 0 < mu ∧ 0 < C_A ∧ C_A ≤ R_A * mu ∧ 0 < C_B ∧ C_B ≤ R_B * mu ∧
      R_A / C_A ≤ R_B / C_B ∧ M = classOptAThreshold R_A C_A lamA mu ∧ M < n ∧
      (lamA + lamB) / mu = 1) ∧
      η (trapPt M (n - M) le_rfl (by omega)) = 8 / 17 ∧
      (1 / ((M : ℝ) + 1)) * η (trapPt 0 (n - M) (by omega) (by omega)) = 6 / 17 ∧
      η (trapPt M (n - M) le_rfl (by omega)) ≠
        (1 / ((M : ℝ) + 1)) * η (trapPt 0 (n - M) (by omega) (by omega)) ∧
      κ (trapPt M (n - M) le_rfl (by omega)) = 12 / 17 ∧
      (M : ℝ) / (2 * mu) +
        (1 / ((M : ℝ) + 1)) * κ (trapPt 0 (n - M) (by omega) (by omega)) = 9 / 17 ∧
      κ (trapPt M (n - M) le_rfl (by omega)) ≠
        (M : ℝ) / (2 * mu) +
          (1 / ((M : ℝ) + 1)) * κ (trapPt 0 (n - M) (by omega) (by omega)) := by
  dsimp only
  have hM : (1 : ℕ) = classOptAThreshold 1 1 1 2 :=
    (classOptAThreshold_eq_one_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm
  obtain ⟨hη01, hη11⟩ := eta_1_2_1_1_2_values
  obtain ⟨hκ01, hκ11, _⟩ := kappa_1_2_1_1_2_values
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hM, by omega, by norm_num⟩, hη11,
    by rw [hη01]; norm_num, by rw [hη01, hη11]; norm_num,
    hκ11, by rw [hκ01]; norm_num, by rw [hκ01, hκ11]; norm_num⟩

end Section6Errata

end Papers.arxiv_2502_05906

end
