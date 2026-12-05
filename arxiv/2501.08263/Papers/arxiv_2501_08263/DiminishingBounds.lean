module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Sayantan Choudhury, Nicolas
   Loizou, "Multiplayer Federated Learning: Reaching Equilibrium with Less Communication",
   arXiv:2501.08263 (v1), https://arxiv.org/abs/2501.08263. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08263.Convergence

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Phase-1 and Harmonic Bounds for Diminishing Step-Size PEARL-SGD

This module defines the two-phase diminishing step-size schedule `diminishingStep` from Theorem 3
(`theorem:stochastic-plog-diminishing-stepsize`, `1_arxiv.tex:507-519, 1299-1366`) and proves the
elementary exponential/harmonic bounds together with the Phase-1 constant step-size estimate used
in `Papers.arxiv_2501_08263.DiminishingStepsize`.

## Main declarations

- `Papers.arxiv_2501_08263.diminishingStep`,
  `Papers.arxiv_2501_08263.diminishingStep_round`: two-phase step-size schedule and evaluation.
- `Papers.arxiv_2501_08263.sq_mul_exp_neg_le`: uniform bound `u² exp(-u) ≤ 4 / exp 1` on `[0, ∞)`.
- `Papers.arxiv_2501_08263.harmonic_ico_sum_le_log`: telescoping harmonic sum bound
  `∑_{p=p₁}^{R-1} 1 / (p + 1) ≤ log R`.
- `Papers.arxiv_2501_08263.pearlStoch_phase1_bound`: scaled Phase-1 bound on
  `(τ m)² 𝔼[‖x_{τm} - x⋆‖²]`.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2501_08263

section StepSchedule

/-- Two-phase diminishing step-size schedule from Theorem 3
(`theorem:stochastic-plog-diminishing-stepsize`, `1_arxiv.tex:509-512`): for round `p = k / τ`,
uses `1 / (ℓ τ (1 + 2 q))` while `p < 2(1 + 2 q) κ`, and `(2 p + 1) / (τ μ (p + 1)²)`
afterwards. -/
@[expose] noncomputable def diminishingStep (τ : ℕ) (L_max μ ℓ : ℝ) (k : ℕ) : ℝ :=
  let p : ℕ := k / τ
  let q : ℝ := qParam L_max μ ℓ
  if (p : ℝ) < 2 * (1 + 2 * q) * kappa μ ℓ then 1 / (ℓ * (τ : ℝ) * (1 + 2 * q))
  else (2 * (p : ℝ) + 1) / ((τ : ℝ) * μ * ((p : ℝ) + 1) ^ 2)

/-- Definitional formula for `diminishingStep`. -/
theorem diminishingStep_def (τ : ℕ) (L_max μ ℓ : ℝ) (k : ℕ) :
    diminishingStep τ L_max μ ℓ k =
      let p : ℕ := k / τ
      let q : ℝ := qParam L_max μ ℓ
      if (p : ℝ) < 2 * (1 + 2 * q) * kappa μ ℓ then 1 / (ℓ * (τ : ℝ) * (1 + 2 * q))
      else (2 * (p : ℝ) + 1) / ((τ : ℝ) * μ * ((p : ℝ) + 1) ^ 2) :=
  rfl

/-- Evaluation of `diminishingStep` at step `τ * p + s` inside round `p` (`s < τ`). -/
theorem diminishingStep_round {τ : ℕ} (L_max μ ℓ : ℝ) (p : ℕ) {s : ℕ} (hs : s < τ) :
    diminishingStep τ L_max μ ℓ (τ * p + s) =
      if (p : ℝ) < 2 * (1 + 2 * qParam L_max μ ℓ) * kappa μ ℓ then
        1 / (ℓ * (τ : ℝ) * (1 + 2 * qParam L_max μ ℓ))
      else (2 * (p : ℝ) + 1) / ((τ : ℝ) * μ * ((p : ℝ) + 1) ^ 2) := by
  have hτ : 0 < τ := Nat.zero_lt_of_lt hs
  have hdiv : (τ * p + s) / τ = p := by
    rw [Nat.mul_add_div hτ, Nat.div_eq_of_lt hs, add_zero]
  rw [diminishingStep_def]
  dsimp only
  rw [hdiv]

end StepSchedule

section DiminishingHelpers

private lemma exp_neg_le_one_sub {x : ℝ} : 1 - x ≤ Real.exp (-x) := by
  have h := Real.add_one_le_exp (-x)
  linarith

/-- Uniform exponential-quadratic bound `u² exp (-u) ≤ 4 / exp 1` for all `0 ≤ u`. -/
theorem sq_mul_exp_neg_le {u : ℝ} (hu : 0 ≤ u) : u ^ 2 * Real.exp (-u) ≤ 4 / Real.exp 1 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hlin : u / 2 ≤ Real.exp (u / 2 - 1) := by
    have h := Real.add_one_le_exp (u / 2 - 1)
    linarith
  rw [Real.exp_sub] at hlin
  have h1 : Real.exp 1 * (u / 2) ≤ Real.exp (u / 2) := by
    rwa [le_div_iff₀ he, mul_comm] at hlin
  have hsq : (Real.exp 1 * (u / 2)) ^ 2 ≤ Real.exp (u / 2) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg he.le (by linarith)) h1 2
  have hexp2 : Real.exp (u / 2) ^ 2 = Real.exp u := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp2] at hsq
  have hmul : (Real.exp 1) ^ 2 * (u ^ 2 * Real.exp (-u)) ≤ 4 := by
    have hpos : 0 < Real.exp (-u) := Real.exp_pos (-u)
    have hinv : Real.exp u * Real.exp (-u) = 1 := by
      rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos u).ne']
    calc
      (Real.exp 1) ^ 2 * (u ^ 2 * Real.exp (-u))
          = 4 * ((Real.exp 1 * (u / 2)) ^ 2 * Real.exp (-u)) := by ring
      _ ≤ 4 * (Real.exp u * Real.exp (-u)) := by gcongr
      _ = 4 := by rw [hinv, mul_one]
  have he1 : 1 ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have he_sq : Real.exp 1 ≤ (Real.exp 1) ^ 2 := by nlinarith
  have hmul2 : Real.exp 1 * (u ^ 2 * Real.exp (-u)) ≤
      (Real.exp 1) ^ 2 * (u ^ 2 * Real.exp (-u)) :=
    mul_le_mul_of_nonneg_right he_sq (mul_nonneg (sq_nonneg u) (Real.exp_pos (-u)).le)
  exact (le_div_iff₀ he).mpr (by linarith [hmul, hmul2])

/-- Telescoping harmonic sum upper bound `∑ p ∈ Ico p₁ R, 1 / (p + 1) ≤ Real.log R` for
`1 ≤ p₁ ≤ R`. -/
theorem harmonic_ico_sum_le_log {p₁ R : ℕ} (hp₁ : 1 ≤ p₁) (hle : p₁ ≤ R) :
    ∑ p ∈ Finset.Ico p₁ R, (1 : ℝ) / ((p : ℝ) + 1) ≤ Real.log (R : ℝ) := by
  have hterm : ∀ p ∈ Finset.Ico p₁ R,
      (1 : ℝ) / ((p : ℝ) + 1) ≤ Real.log ((p + 1 : ℕ) : ℝ) - Real.log (p : ℝ) := by
    intro p hp
    have hp_pos_nat : 1 ≤ p := hp₁.trans (Finset.mem_Ico.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos_nat
    have hp1_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hp1_pos hp_pos)
    have h1 : 1 - (((p + 1 : ℕ) : ℝ) / (p : ℝ))⁻¹ = (1 : ℝ) / ((p : ℝ) + 1) := by
      push_cast
      field_simp [hp_pos.ne']
      ring
    have h2 : Real.log (((p + 1 : ℕ) : ℝ) / (p : ℝ)) =
        Real.log ((p + 1 : ℕ) : ℝ) - Real.log (p : ℝ) :=
      Real.log_div hp1_pos.ne' hp_pos.ne'
    linarith [hlog, h1, h2]
  have hsum : ∑ p ∈ Finset.Ico p₁ R, (1 : ℝ) / ((p : ℝ) + 1) ≤
      ∑ p ∈ Finset.Ico p₁ R, (Real.log ((p + 1 : ℕ) : ℝ) - Real.log (p : ℝ)) :=
    Finset.sum_le_sum hterm
  have htele : ∑ p ∈ Finset.Ico p₁ R, (Real.log ((p + 1 : ℕ) : ℝ) - Real.log (p : ℝ)) =
      Real.log (R : ℝ) - Real.log (p₁ : ℝ) :=
    Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log (k : ℝ)) hle
  have hp1_ge1 : (1 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁
  have hlog_nn : 0 ≤ Real.log (p₁ : ℝ) := Real.log_nonneg hp1_ge1
  linarith [hsum, htele, hlog_nn]

private lemma phase1_noise_ratio_le {τ m : ℕ} (hm : 1 ≤ m)
    {q κ : ℝ} (hq : 0 ≤ q) (hκ : 1 ≤ κ)
    (hm_lt : (m : ℝ) < 2 * (1 + 2 * q) * κ + 1) :
    (m : ℝ) ^ 2 / κ * ((1 + q / 2) / (1 + 2 * q) +
        ((4 + Real.sqrt 3 * q) * q / (1 + 2 * q) ^ 2) * ((τ : ℝ) / Real.sqrt κ)) ≤
      4 * (1 + q) * (m : ℝ) +
        4 * (1 + 2 * q) ^ 2 * κ * (1 + 2 * (τ : ℝ) / Real.sqrt κ) := by
  let K : ℝ := 2 * (1 + 2 * q) * κ
  let c1 : ℝ := (4 + Real.sqrt 3 * q) * q / (1 + 2 * q) ^ 2
  have hκ_ne : κ ≠ 0 := by linarith
  have hK2 : 2 ≤ K := by dsimp [K]; nlinarith
  have h12q : 1 ≤ 1 + 2 * q := by linarith
  have hc0_le : (1 + q / 2) / (1 + 2 * q) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hsqrt3_le : Real.sqrt 3 ≤ 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsqrt3_le2 : Real.sqrt 3 ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hc1_nn : 0 ≤ c1 := by
    dsimp [c1]
    have hsq3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    positivity
  have hc1_le1 : c1 ≤ 1 := by
    dsimp [c1]
    rw [div_le_one (by positivity)]
    have hdiff : (4 + Real.sqrt 3 * q) * q ≤ (4 + 4 * q) * q := by gcongr
    nlinarith
  have hconst_part : (m : ℝ) ^ 2 / κ * ((1 + q / 2) / (1 + 2 * q)) ≤
      4 * (1 + q) * (m : ℝ) + 4 * (1 + 2 * q) ^ 2 * κ := by
    have hstep1 : (m : ℝ) ^ 2 / κ * ((1 + q / 2) / (1 + 2 * q)) ≤ (m : ℝ) ^ 2 / κ := by
      simpa using mul_le_mul_of_nonneg_left hc0_le (div_nonneg (sq_nonneg (m : ℝ)) (by linarith))
    refine hstep1.trans ?_
    rcases le_or_gt (m : ℝ) K with hmK | hKm
    · have hsq : (m : ℝ) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hmK 2
      have hdiv : (m : ℝ) ^ 2 / κ ≤ K ^ 2 / κ := div_le_div_of_nonneg_right hsq (by linarith)
      have hK_eq : K ^ 2 / κ = 4 * (1 + 2 * q) ^ 2 * κ := by
        dsimp [K]
        field_simp [hκ_ne]
        ring
      have hnn : 0 ≤ 4 * (1 + q) * (m : ℝ) := by positivity
      linarith [hdiv, hK_eq, hnn]
    · have hmsq : (m : ℝ) ^ 2 ≤ K ^ 2 + 2 * K + 1 := by
        have hsq : (m : ℝ) ^ 2 ≤ (K + 1) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg m) hm_lt.le 2
        linarith
      have hdiv : (m : ℝ) ^ 2 / κ ≤ K ^ 2 / κ + (2 * K + 1) / κ := by
        have h1 := div_le_div_of_nonneg_right hmsq (by linarith : 0 ≤ κ)
        have h2 : (K ^ 2 + 2 * K + 1) / κ = K ^ 2 / κ + (2 * K + 1) / κ := by ring
        linarith [h1, h2]
      have hK_eq : K ^ 2 / κ = 4 * (1 + 2 * q) ^ 2 * κ := by
        dsimp [K]
        field_simp [hκ_ne]
        ring
      have hrem1 : (2 * K + 1) / κ = 4 * (1 + 2 * q) + 1 / κ := by
        dsimp [K]
        field_simp [hκ_ne]
        ring
      have hκ_inv : 1 / κ ≤ 1 := div_le_one_of_le₀ hκ (by linarith)
      have hm_gt : 2 * (1 + 2 * q) < (m : ℝ) := by
        have hK_ge : 2 * (1 + 2 * q) ≤ K := by dsimp [K]; nlinarith
        linarith
      have hlin : 4 * (1 + 2 * q) + 1 ≤ 4 * (1 + q) * (m : ℝ) := by
        have hmul : 4 * (1 + q) * (2 * (1 + 2 * q)) ≤ 4 * (1 + q) * (m : ℝ) := by
          gcongr
        nlinarith
      linarith [hdiv, hK_eq, hrem1, hκ_inv, hlin]
  have hcross_part : (m : ℝ) ^ 2 * c1 ≤ 2 * K ^ 2 := by
    rcases le_or_gt (m : ℝ) K with hmK | hKm
    · have hsq : (m : ℝ) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hmK 2
      have hmul : (m : ℝ) ^ 2 * c1 ≤ K ^ 2 * 1 := mul_le_mul hsq hc1_le1 hc1_nn (sq_nonneg K)
      nlinarith [sq_nonneg K]
    · rcases le_or_gt (5 / 2 : ℝ) K with hK52 | hK_lt
      · have hKsq : (K + 1) ^ 2 ≤ 2 * K ^ 2 := by nlinarith
        have hmsq : (m : ℝ) ^ 2 ≤ (K + 1) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg m) hm_lt.le 2
        have hmul : (m : ℝ) ^ 2 * c1 ≤ (K + 1) ^ 2 * 1 :=
          mul_le_mul hmsq hc1_le1 hc1_nn (by positivity)
        linarith [hKsq, hmul]
      · have hm_lt_real : (m : ℝ) < 7 / 2 := by linarith
        have hm_gt_real : (2 : ℝ) < (m : ℝ) := by linarith
        have hm_lt_nat : m < 4 := by
          have h4 : (m : ℝ) < (4 : ℝ) := by linarith
          exact_mod_cast h4
        have hm_gt_nat : 2 < m := by
          exact_mod_cast hm_gt_real
        have hm3 : m = 3 := by omega
        have hq_lt : q < 1 / 8 := by
          have h1 : 2 * (1 + 2 * q) ≤ K := by dsimp [K]; nlinarith
          linarith
        have hc1_lt : c1 ≤ 17 / 32 := by
          have hsq1 : 1 ≤ (1 + 2 * q) ^ 2 := by nlinarith
          have hnum : (4 + Real.sqrt 3 * q) * q ≤ (4 + 2 * (1 / 8)) * (1 / 8) := by
            have : 4 + Real.sqrt 3 * q ≤ 4 + 2 * (1 / 8) := by nlinarith
            exact mul_le_mul this hq_lt.le hq (by norm_num)
          have hdiv : c1 ≤ (4 + Real.sqrt 3 * q) * q := by
            dsimp [c1]
            have hsq3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
            exact div_le_self (mul_nonneg (by positivity) hq) hsq1
          linarith [hdiv, hnum]
        rw [hm3]
        norm_num
        have hK2_sq : 4 ≤ K ^ 2 := by nlinarith
        linarith [hc1_lt, hK2_sq]
  have hcross_div : (m : ℝ) ^ 2 / κ * (c1 * ((τ : ℝ) / Real.sqrt κ)) ≤
      4 * (1 + 2 * q) ^ 2 * κ * (2 * (τ : ℝ) / Real.sqrt κ) := by
    have hτκ_nn : 0 ≤ (τ : ℝ) / Real.sqrt κ := div_nonneg (Nat.cast_nonneg τ) (Real.sqrt_nonneg κ)
    have h1 : (m : ℝ) ^ 2 / κ * (c1 * ((τ : ℝ) / Real.sqrt κ)) =
        ((m : ℝ) ^ 2 * c1) / κ * ((τ : ℝ) / Real.sqrt κ) := by ring
    have h2 : ((m : ℝ) ^ 2 * c1) / κ ≤ (2 * K ^ 2) / κ :=
      div_le_div_of_nonneg_right hcross_part (by linarith)
    have h3 : (2 * K ^ 2) / κ * ((τ : ℝ) / Real.sqrt κ) =
        4 * (1 + 2 * q) ^ 2 * κ * (2 * (τ : ℝ) / Real.sqrt κ) := by
      dsimp [K]
      field_simp [hκ_ne]
      ring
    rw [h1]
    exact (mul_le_mul_of_nonneg_right h2 hτκ_nn).trans_eq h3
  have hsplit1 : (m : ℝ) ^ 2 / κ * ((1 + q / 2) / (1 + 2 * q) + c1 * ((τ : ℝ) / Real.sqrt κ)) =
      (m : ℝ) ^ 2 / κ * ((1 + q / 2) / (1 + 2 * q)) +
        (m : ℝ) ^ 2 / κ * (c1 * ((τ : ℝ) / Real.sqrt κ)) := by
    ring
  have hsplit2 : 4 * (1 + q) * (m : ℝ) +
      4 * (1 + 2 * q) ^ 2 * κ * (1 + 2 * (τ : ℝ) / Real.sqrt κ) =
      (4 * (1 + q) * (m : ℝ) + 4 * (1 + 2 * q) ^ 2 * κ) +
        4 * (1 + 2 * q) ^ 2 * κ * (2 * (τ : ℝ) / Real.sqrt κ) := by
    ring
  dsimp [c1] at hcross_div
  linarith [hsplit1, hsplit2, hconst_part, hcross_div]

end DiminishingHelpers

section Phase1Bound

variable {ι Ω : Type*} {E : ι → Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
  [Fintype ι] [DecidableEq ι] [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)] [IsProbabilityMeasure P]

/-- Scaled Phase-1 convergence bound for the constant-step prefix of Theorem 3 (`m ≥ 1` rounds
with `m < 2(1 + 2 q) κ + 1`). -/
theorem pearlStoch_phase1_bound {ℱ : MeasureTheory.Filtration ℕ m₀} {G : MpFLGame ι E}
    {gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i} {L σ : ι → ℝ} {xStar : PiLp 2 E} {μ ℓ : ℝ}
    (hcvx : HasCVX G) (hsm : HasSM G L) (hbv : HasStochBV P ℱ G gStoch σ)
    (hqsm : HasQSM G xStar μ) (hsco : HasSCO G xStar ℓ) [Nontrivial (PiLp 2 E)]
    (γ : ℕ → ℝ) {τ : ℕ} (hτ : 1 ≤ τ) {x₀ : Ω → PiLp 2 E}
    (hx₀m : StronglyMeasurable[ℱ 0] x₀) (hx₀lp : MemLp x₀ 2 P)
    {m : ℕ} (hm : 1 ≤ m) (hm_lt : (m : ℝ) < 2 * (1 + 2 * qParam (Lmax L) μ ℓ) * kappa μ ℓ + 1)
    (hγ1 : ∀ k < τ * m, γ k = 1 / (ℓ * (τ : ℝ) * (1 + 2 * qParam (Lmax L) μ ℓ))) :
    ((τ * m : ℕ) : ℝ) ^ 2 * (∫ ω, ‖pearlStoch gStoch γ τ x₀ (τ * m) ω - xStar‖ ^ 2 ∂P) ≤
      4 * (1 + 2 * qParam (Lmax L) μ ℓ) ^ 2 * kappa μ ℓ ^ 2 * (τ : ℝ) ^ 2 *
          (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) / Real.exp 1 +
        4 * (1 + qParam (Lmax L) μ ℓ) * (τ : ℝ) * (m : ℝ) * totalVariance σ / μ ^ 2 +
        4 * (1 + 2 * qParam (Lmax L) μ ℓ) ^ 2 * kappa μ ℓ * (τ : ℝ) * totalVariance σ / μ ^ 2 *
          (1 + 2 * (τ : ℝ) / Real.sqrt (kappa μ ℓ)) := by
  let q : ℝ := qParam (Lmax L) μ ℓ
  let κ : ℝ := kappa μ ℓ
  let γ₁ : ℝ := 1 / (ℓ * (τ : ℝ) * (1 + 2 * q))
  have hμ_pos : 0 < μ := hqsm.pos
  have hℓ_pos : 0 < ℓ := hsco.pos
  have hLnn : 0 ≤ Lmax L := lmax_nonneg L
  have htv_nn : 0 ≤ totalVariance σ := totalVariance_nonneg σ
  have hμℓ : μ ≤ ℓ := mu_le_ell_of_hasQSM_hasSCO hqsm hsco
  have hqnn : 0 ≤ q := qParam_nonneg hLnn
  have hκ1 : 1 ≤ κ := one_le_kappa hμ_pos hμℓ
  have h12q : 0 < 1 + 2 * q := by linarith
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := by positivity
  have hγ₁_pos : 0 < γ₁ := by dsimp [γ₁]; positivity
  have hstep : γ₁ * (ℓ * (τ : ℝ) + 2 * ((τ : ℝ) - 1) * Lmax L * Real.sqrt κ) ≤ 1 := by
    have hLmul : Lmax L * Real.sqrt κ = q * ℓ := lmax_mul_sqrt_kappa_eq hμ_pos hℓ_pos
    have hτ_ge1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
    have h1 : ℓ * (τ : ℝ) + 2 * ((τ : ℝ) - 1) * Lmax L * Real.sqrt κ =
        ℓ * (τ : ℝ) + 2 * ((τ : ℝ) - 1) * (q * ℓ) := by
      rw [mul_assoc (2 * ((τ : ℝ) - 1)) (Lmax L), hLmul]
    have h2 : ℓ * (τ : ℝ) + 2 * ((τ : ℝ) - 1) * (q * ℓ) ≤ ℓ * (τ : ℝ) * (1 + 2 * q) := by
      have hnn : 0 ≤ q * ℓ := mul_nonneg hqnn hℓ_pos.le
      nlinarith
    dsimp [γ₁]
    rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    linarith [h1, h2]
  have hthm := theorem_stochastic_local_GDA hcvx hsm hbv hqsm hsco γ hτ hx₀m hx₀lp
    m hγ₁_pos hstep hγ1
  have hζ1 : 1 ≤ zeta τ γ₁ (Lmax L) μ ℓ :=
    one_le_zeta hτ hγ₁_pos hLnn hμ_pos hℓ_pos hstep
  have hζ_pos : 0 < zeta τ γ₁ (Lmax L) μ ℓ := lt_of_lt_of_le zero_lt_one hζ1
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  have hcontr : ((τ * m : ℕ) : ℝ) ^ 2 * (1 - γ₁ * (τ : ℝ) * μ * zeta τ γ₁ (Lmax L) μ ℓ) ^ m ≤
      4 * (1 + 2 * q) ^ 2 * κ ^ 2 * (τ : ℝ) ^ 2 / Real.exp 1 := by
    have hnn : 0 ≤ 1 - γ₁ * (τ : ℝ) * μ * zeta τ γ₁ (Lmax L) μ ℓ := by
      have := mul_zeta_le_one hτ hγ₁_pos hLnn hμ_pos hμℓ hstep
      linarith
    have hbase : 1 - γ₁ * (τ : ℝ) * μ * zeta τ γ₁ (Lmax L) μ ℓ ≤ 1 - 1 / (κ * (1 + 2 * q)) := by
      have hmul : γ₁ * (τ : ℝ) * μ ≤ γ₁ * (τ : ℝ) * μ * zeta τ γ₁ (Lmax L) μ ℓ :=
        le_mul_of_one_le_right (by positivity) hζ1
      have hid : γ₁ * (τ : ℝ) * μ = 1 / (κ * (1 + 2 * q)) := by
        dsimp [γ₁, κ]
        rw [kappa_def]
        field_simp [hμ_pos.ne', hℓ_pos.ne', hτ_pos.ne', h12q.ne']
      linarith [hmul, hid]
    have h1 : (1 - γ₁ * (τ : ℝ) * μ * zeta τ γ₁ (Lmax L) μ ℓ) ^ m ≤
        (Real.exp (-(1 / (κ * (1 + 2 * q))))) ^ m :=
      pow_le_pow_left₀ hnn (hbase.trans exp_neg_le_one_sub) m
    have h2 : (Real.exp (-(1 / (κ * (1 + 2 * q))))) ^ m =
        Real.exp (-((m : ℝ) / (κ * (1 + 2 * q)))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hu : 0 ≤ (m : ℝ) / (κ * (1 + 2 * q)) := by positivity
    have hsq_exp := sq_mul_exp_neg_le hu
    have hcast : ((τ * m : ℕ) : ℝ) ^ 2 = (τ : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
      push_cast; ring
    rw [hcast]
    calc
      (τ : ℝ) ^ 2 * (m : ℝ) ^ 2 * (1 - γ₁ * (τ : ℝ) * μ * zeta τ γ₁ (Lmax L) μ ℓ) ^ m
          ≤ (τ : ℝ) ^ 2 * ((m : ℝ) ^ 2 * Real.exp (-((m : ℝ) / (κ * (1 + 2 * q))))) := by
            have hle := h1.trans_eq h2
            nlinarith [sq_nonneg (τ : ℝ), sq_nonneg (m : ℝ)]
      _ = (τ : ℝ) ^ 2 * (κ * (1 + 2 * q)) ^ 2 *
            (((m : ℝ) / (κ * (1 + 2 * q))) ^ 2 * Real.exp (-((m : ℝ) / (κ * (1 + 2 * q))))) := by
            field_simp [hκ_pos.ne', h12q.ne']
      _ ≤ (τ : ℝ) ^ 2 * (κ * (1 + 2 * q)) ^ 2 * (4 / Real.exp 1) := by
            gcongr
      _ = 4 * (1 + 2 * q) ^ 2 * κ ^ 2 * (τ : ℝ) ^ 2 / Real.exp 1 := by ring
  have hint_nn : 0 ≤ ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hterm1 : ((τ * m : ℕ) : ℝ) ^ 2 *
      ((1 - γ₁ * (τ : ℝ) * μ * zeta τ γ₁ (Lmax L) μ ℓ) ^ m *
        (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P)) ≤
      4 * (1 + 2 * q) ^ 2 * κ ^ 2 * (τ : ℝ) ^ 2 *
        (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) / Real.exp 1 := by
    have hmul := mul_le_mul_of_nonneg_right hcontr hint_nn
    linarith [show ((τ * m : ℕ) : ℝ) ^ 2 *
        ((1 - γ₁ * (τ : ℝ) * μ * zeta τ γ₁ (Lmax L) μ ℓ) ^ m *
          (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P)) =
        (((τ * m : ℕ) : ℝ) ^ 2 * (1 - γ₁ * (τ : ℝ) * μ * zeta τ γ₁ (Lmax L) μ ℓ) ^ m) *
          (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) by ring,
      show (4 * (1 + 2 * q) ^ 2 * κ ^ 2 * (τ : ℝ) ^ 2 / Real.exp 1) *
          (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) =
        4 * (1 + 2 * q) ^ 2 * κ ^ 2 * (τ : ℝ) ^ 2 *
          (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) / Real.exp 1 by ring]
  have hterm2 : ((τ * m : ℕ) : ℝ) ^ 2 *
      ((1 + ((τ : ℝ) - 1) *
          ((4 + Real.sqrt 3 * q) * γ₁ * (τ : ℝ) * Lmax L + q / (2 * (τ : ℝ)))) *
        (γ₁ * totalVariance σ / (μ * zeta τ γ₁ (Lmax L) μ ℓ))) ≤
      4 * (1 + q) * (τ : ℝ) * (m : ℝ) * totalVariance σ / μ ^ 2 +
        4 * (1 + 2 * q) ^ 2 * κ * (τ : ℝ) * totalVariance σ / μ ^ 2 *
          (1 + 2 * (τ : ℝ) / Real.sqrt κ) := by
    have hτ1 : 0 ≤ (τ : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
      linarith
    have hγL : γ₁ * (τ : ℝ) * Lmax L = q / (Real.sqrt κ * (1 + 2 * q)) := by
      have hLmul : Lmax L * Real.sqrt κ = q * ℓ := lmax_mul_sqrt_kappa_eq hμ_pos hℓ_pos
      have hsκ : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ_pos).ne'
      have hL_eq : Lmax L = q * ℓ / Real.sqrt κ := (eq_div_iff hsκ).mpr hLmul
      dsimp [γ₁]
      rw [hL_eq]
      field_simp [hℓ_pos.ne', hτ_pos.ne', h12q.ne', hsκ]
    have hq_piece : ((τ : ℝ) - 1) * (q / (2 * (τ : ℝ))) ≤ q / 2 := by
      have h1 : ((τ : ℝ) - 1) * (q / (2 * (τ : ℝ))) ≤ (τ : ℝ) * (q / (2 * (τ : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hqnn (by positivity))
      have h2 : (τ : ℝ) * (q / (2 * (τ : ℝ))) = q / 2 := by field_simp [hτ_pos.ne']
      linarith
    have hL_piece : ((τ : ℝ) - 1) * ((4 + Real.sqrt 3 * q) * γ₁ * (τ : ℝ) * Lmax L) ≤
        ((4 + Real.sqrt 3 * q) * q / (1 + 2 * q)) * ((τ : ℝ) / Real.sqrt κ) := by
      rw [show (4 + Real.sqrt 3 * q) * γ₁ * (τ : ℝ) * Lmax L =
          (4 + Real.sqrt 3 * q) * (γ₁ * (τ : ℝ) * Lmax L) by ring, hγL]
      have hsq3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      have hnn : 0 ≤ (4 + Real.sqrt 3 * q) * (q / (Real.sqrt κ * (1 + 2 * q))) := by positivity
      have h1 := mul_le_mul_of_nonneg_right (show (τ : ℝ) - 1 ≤ (τ : ℝ) by linarith) hnn
      have hsκ : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ_pos).ne'
      exact h1.trans_eq (by field_simp [hsκ, h12q.ne'])
    have hbrack : 1 + ((τ : ℝ) - 1) *
        ((4 + Real.sqrt 3 * q) * γ₁ * (τ : ℝ) * Lmax L + q / (2 * (τ : ℝ))) ≤
        1 + q / 2 + ((4 + Real.sqrt 3 * q) * q / (1 + 2 * q)) * ((τ : ℝ) / Real.sqrt κ) := by
      linarith [hq_piece, hL_piece]
    have hdiv_z : γ₁ * totalVariance σ / (μ * zeta τ γ₁ (Lmax L) μ ℓ) ≤
        totalVariance σ / (ℓ * (τ : ℝ) * μ * (1 + 2 * q)) := by
      have hle1 : γ₁ * totalVariance σ / (μ * zeta τ γ₁ (Lmax L) μ ℓ) ≤
          γ₁ * totalVariance σ / μ := by
        rw [div_le_div_iff₀ (mul_pos hμ_pos hζ_pos) hμ_pos]
        have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hμ_pos.le hζ1)
          (mul_nonneg hγ₁_pos.le htv_nn)
        linarith
      have heq : γ₁ * totalVariance σ / μ =
          totalVariance σ / (ℓ * (τ : ℝ) * μ * (1 + 2 * q)) := by
        dsimp [γ₁]
        field_simp [hℓ_pos.ne', hτ_pos.ne', hμ_pos.ne', h12q.ne']
      exact hle1.trans_eq heq
    have hmul_b : (1 + ((τ : ℝ) - 1) *
          ((4 + Real.sqrt 3 * q) * γ₁ * (τ : ℝ) * Lmax L + q / (2 * (τ : ℝ)))) *
        (γ₁ * totalVariance σ / (μ * zeta τ γ₁ (Lmax L) μ ℓ)) ≤
        (totalVariance σ / (ℓ * (τ : ℝ) * μ)) *
          ((1 + q / 2) / (1 + 2 * q) +
            ((4 + Real.sqrt 3 * q) * q / (1 + 2 * q) ^ 2) * ((τ : ℝ) / Real.sqrt κ)) := by
      have hsq3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      have hprod := mul_le_mul hbrack hdiv_z (by positivity) (by positivity)
      refine hprod.trans_eq ?_
      have hsκ : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ_pos).ne'
      field_simp [hℓ_pos.ne', hτ_pos.ne', hμ_pos.ne', h12q.ne', hsκ]
    have hrat := phase1_noise_ratio_le (τ := τ) hm hqnn hκ1 hm_lt
    have hcast : ((τ * m : ℕ) : ℝ) ^ 2 = (τ : ℝ) ^ 2 * (m : ℝ) ^ 2 := by push_cast; ring
    have hℓμ : ℓ * μ = κ * μ ^ 2 := by
      dsimp [κ]; rw [kappa_def]; field_simp [hμ_pos.ne']
    have hfac : ((τ * m : ℕ) : ℝ) ^ 2 * (totalVariance σ / (ℓ * (τ : ℝ) * μ)) =
        ((τ : ℝ) * totalVariance σ / μ ^ 2) * ((m : ℝ) ^ 2 / κ) := by
      rw [hcast, mul_right_comm ℓ (τ : ℝ) μ, hℓμ]
      field_simp [hμ_pos.ne', hκ_pos.ne', hτ_pos.ne']
    have htv_rat_nn : 0 ≤ (τ : ℝ) * totalVariance σ / μ ^ 2 :=
      div_nonneg (mul_nonneg hτ_pos.le htv_nn) (sq_nonneg μ)
    calc
      ((τ * m : ℕ) : ℝ) ^ 2 * ((1 + ((τ : ℝ) - 1) *
          ((4 + Real.sqrt 3 * q) * γ₁ * (τ : ℝ) * Lmax L + q / (2 * (τ : ℝ)))) *
        (γ₁ * totalVariance σ / (μ * zeta τ γ₁ (Lmax L) μ ℓ)))
          ≤ ((τ * m : ℕ) : ℝ) ^ 2 * ((totalVariance σ / (ℓ * (τ : ℝ) * μ)) *
              ((1 + q / 2) / (1 + 2 * q) +
                ((4 + Real.sqrt 3 * q) * q / (1 + 2 * q) ^ 2) * ((τ : ℝ) / Real.sqrt κ))) :=
            mul_le_mul_of_nonneg_left hmul_b (sq_nonneg _)
      _ = ((τ : ℝ) * totalVariance σ / μ ^ 2) * ((m : ℝ) ^ 2 / κ * ((1 + q / 2) / (1 + 2 * q) +
            ((4 + Real.sqrt 3 * q) * q / (1 + 2 * q) ^ 2) * ((τ : ℝ) / Real.sqrt κ))) := by
            rw [← mul_assoc, hfac, mul_assoc]
      _ ≤ ((τ : ℝ) * totalVariance σ / μ ^ 2) *
            (4 * (1 + q) * (m : ℝ) + 4 * (1 + 2 * q) ^ 2 * κ * (1 + 2 * (τ : ℝ) / Real.sqrt κ)) :=
            mul_le_mul_of_nonneg_left hrat htv_rat_nn
      _ = 4 * (1 + q) * (τ : ℝ) * (m : ℝ) * totalVariance σ / μ ^ 2 +
            4 * (1 + 2 * q) ^ 2 * κ * (τ : ℝ) * totalVariance σ / μ ^ 2 *
              (1 + 2 * (τ : ℝ) / Real.sqrt κ) := by ring
  have hmul_all := mul_le_mul_of_nonneg_left hthm (sq_nonneg ((τ * m : ℕ) : ℝ))
  dsimp [q, κ, γ₁] at hterm1 hterm2
  linarith [hmul_all, hterm1, hterm2]

end Phase1Bound

end Papers.arxiv_2501_08263

end
