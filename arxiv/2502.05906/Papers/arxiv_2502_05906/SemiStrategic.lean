module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurizio D'Andrea, Marco Scarsini,
   "Strategic Queues with Priority Classes", arXiv:2502.05906 (v2),
   https://arxiv.org/abs/2502.05906. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05906.GamblerRuin
public import Papers.arxiv_2502_05906.Model

import Mathlib.Algebra.Field.GeomSum

/-!
# Strategic Queues with Priority Classes: Semi-Strategic Model and Equilibrium

This module formalizes Section 3 (`\label{se:semi-strategic}`, `\label{SubSec:SSEquilibrium}`)
of Maurizio D'Andrea and Marco Scarsini, "Strategic Queues with Priority Classes"
(`arXiv:2502.05906v2`), under standard Lean axioms.

In the semi-strategic regime, high-priority `A`-customers always join and never renege, while
low-priority `B`-customers act strategically. A `B`-customer (Bernard) in position `n = n_A + n_B`
who gets served upon reaching `0` and reneges upon reaching `n + 1` faces an embedded random walk
with step-up probability `priorityStepProb lamA mu` and exponential sojourn rate `lamA + mu`:

1. **Service probability and expected time**: uniform `semiStratServeProb` (`P_n`) and
   `semiStratExpectedTime` (`E_n`), positivity, `[0, 1]` bounds, and `γ`-factorization.
2. **Random-walk and continuous-time bridge**: spatial translation invariance of `integerWalk p`,
   exact identification of `semiStratServeProb` and `semiStratExpectedTime` (and general barriers
   `B ≥ k`) with `integerWalk (priorityStepProb lamA mu hlamA hmu)`, and connection to the
   uniformized continuous-time integral `continuousHittingTime`.
3. **Payoff factorization (`\label{le:phi-n-B}`)**: `semiStratPayoff` (`ψ_B(n)`) and
   `semiStratStatePayoff` (`φ_B(n_A, n_B)`), closed forms, `γ`-factorization, and
   `0 ≤ ψ_B(n) ↔ gamma (lamA / mu) n ≤ R_B * μ / C_B`.
4. **Equilibrium threshold and barrier optimality (`\label{theo:NetBenefitSemi-Strat}`)**:
   `semiStratRealThreshold`, `semiStratEquilibriumThreshold` (`M_B^{eq} = naorSocialOptThreshold`),
   unique real root, unique integer bracket with strict right inequality, threshold characterization
   without `λ_A < μ` (plus the `λ_A < μ`, `C_B ≤ R_B * μ` specialization), telescoping increment
   for `semiStratBarrierPayoff`, and global optimality over all barriers `B ≥ k`.

## Main declarations

* `Papers.«arxiv-2502.05906».semiStratServeProb`,
  `Papers.«arxiv-2502.05906».semiStratExpectedTime`: service probability and mean sojourn time.
* `Papers.«arxiv-2502.05906».integerWalk_hitBeforeProb_image_add`,
  `Papers.«arxiv-2502.05906».integerWalk_meanSetHittingTime_image_add`,
  `Papers.«arxiv-2502.05906».semiStratServeProb_eq_hitBeforeProb`,
  `Papers.«arxiv-2502.05906».semiStratServeProb_eq_hitBeforeProb_pos`,
  `Papers.«arxiv-2502.05906».semiStratExpectedTime_eq_meanSetHittingTime_div`,
  `Papers.«arxiv-2502.05906».semiStratExpectedTime_eq_meanSetHittingTime_div_pos`,
  `Papers.«arxiv-2502.05906».semiStratExpectedTime_eq_lintegral_continuousHittingTime`:
  translation invariance, gambler's ruin bridge, and uniformized continuous-time expectation.
* `Papers.«arxiv-2502.05906».semiStratPayoff`, `Papers.«arxiv-2502.05906».semiStratStatePayoff`,
  `Papers.«arxiv-2502.05906».semiStratPayoff_eq_of_ne`,
  `Papers.«arxiv-2502.05906».semiStratPayoff_eq_mul_gamma`,
  `Papers.«arxiv-2502.05906».semiStratPayoff_nonneg_iff`: Lemma `\label{le:phi-n-B}`.
* `Papers.«arxiv-2502.05906».semiStratRealThreshold`,
  `Papers.«arxiv-2502.05906».semiStratEquilibriumThreshold`,
  `Papers.«arxiv-2502.05906».semiStratEquilibriumThreshold_eq_naorSocialOpt`,
  `Papers.«arxiv-2502.05906».theoNetBenefitSemiStrat_unique_real`,
  `Papers.«arxiv-2502.05906».theoNetBenefitSemiStrat_bracket`,
  `Papers.«arxiv-2502.05906».theoNetBenefitSemiStrat`,
  `Papers.«arxiv-2502.05906».semiStratBarrierPayoff`,
  `Papers.«arxiv-2502.05906».semiStratBarrierPayoff_succ_sub`,
  `Papers.«arxiv-2502.05906».semiStratBarrierPayoff_optimal`: threshold and barrier optimality.

## Source correspondence

`arXiv20250314.tex` (`arXiv:2502.05906v2`, Section 3):
* `\label{se:semi-strategic}`: `\label{eq:NetBenefit0}`, `\label{eq:NetBenefit}`,
  `\label{le:phi-n-B}`, `\label{eq:Net-benefit}`, `\label{eq:P-n-1}`.
* `\label{SubSec:SSEquilibrium}`: `\label{theo:NetBenefitSemi-Strat}`,
  `\label{eq:PriorityOptEquation}`, `\label{eq:join-stay}`, `\label{eq:B-joins}`,
  `\label{eq:unique-value}` (repaired with `<` on the right).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2502_05906

/-! ### 1. Service Probability and Expected Sojourn Time -/

section ServiceProbAndExpectedTime

/-- Probability `P_n` that a low-priority customer in position `n` is served before reneging at
position `n + 1`, defined uniformly for `λ_A = μ` and `λ_A ≠ μ`. -/
noncomputable def semiStratServeProb (lamA mu : ℝ) (n : ℕ) : ℝ :=
  if lamA = mu then 1 / ((n : ℝ) + 1)
  else (1 - lamA / mu) / (1 - (lamA / mu) ^ (n + 1))

/-- Definitional expansion of `semiStratServeProb`. -/
theorem semiStratServeProb_def (lamA mu : ℝ) (n : ℕ) :
    semiStratServeProb lamA mu n =
      if lamA = mu then 1 / ((n : ℝ) + 1)
      else (1 - lamA / mu) / (1 - (lamA / mu) ^ (n + 1)) := (rfl)

/-- At position `0`, service occurs with probability `1`. -/
@[simp, grind =]
theorem semiStratServeProb_zero (lamA mu : ℝ) : semiStratServeProb lamA mu 0 = 1 := by
  by_cases hEq : lamA = mu
  · rw [semiStratServeProb_def, ite_eq_left hEq]; norm_num
  · rw [semiStratServeProb_def, ite_eq_right hEq, zero_add, pow_one]
    by_cases hmu : mu = 0
    · subst hmu; simp
    · exact div_self (sub_ne_zero.mpr fun h ↦ hEq ((div_eq_one_iff_eq hmu).mp h.symm))

/-- Closed-form formula for `semiStratServeProb` when `λ_A ≠ μ`. -/
theorem semiStratServeProb_eq_of_ne {lamA mu : ℝ} (hne : lamA ≠ mu) (n : ℕ) :
    semiStratServeProb lamA mu n = (1 - lamA / mu) / (1 - (lamA / mu) ^ (n + 1)) := by
  rw [semiStratServeProb_def, ite_eq_right hne]

/-- Closed-form formula for `semiStratServeProb` when `λ_A < μ`. -/
theorem semiStratServeProb_eq_of_lt {lamA mu : ℝ} (hlt : lamA < mu) (n : ℕ) :
    semiStratServeProb lamA mu n = (1 - lamA / mu) / (1 - (lamA / mu) ^ (n + 1)) :=
  semiStratServeProb_eq_of_ne hlt.ne n

private lemma geomSum_range_one_le {ρ : ℝ} (hρ : 0 ≤ ρ) (m : ℕ) :
    1 ≤ ∑ k ∈ Finset.range (m + 1), ρ ^ k := by
  simpa only [pow_zero] using
    Finset.single_le_sum (f := fun k ↦ ρ ^ k) (fun k _ ↦ pow_nonneg hρ k)
      (Finset.mem_range.mpr (Nat.zero_lt_succ m))

/-- Universal geometric-sum identity `semiStratServeProb lamA mu n = 1 / ∑_{k=0}^n (λ_A / μ)^k`
for `μ ≠ 0`. -/
theorem semiStratServeProb_eq_inv_sum {lamA mu : ℝ} (hmu : mu ≠ 0) (n : ℕ) :
    semiStratServeProb lamA mu n = 1 / ∑ k ∈ Finset.range (n + 1), (lamA / mu) ^ k := by
  by_cases hEq : lamA = mu
  · subst hEq
    rw [semiStratServeProb_def, ite_eq_left rfl, div_self hmu]; simp [Nat.cast_add, Nat.cast_one]
  · rw [semiStratServeProb_eq_of_ne hEq]
    have h1ρ : 1 - lamA / mu ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hEq ((div_eq_one_iff_eq hmu).mp h.symm)
    have hgeom : (∑ k ∈ Finset.range (n + 1), (lamA / mu) ^ k) * (1 - lamA / mu) =
        1 - (lamA / mu) ^ (n + 1) := by
      have hg := geom_sum_mul (lamA / mu) (n + 1); linarith
    calc (1 - lamA / mu) / (1 - (lamA / mu) ^ (n + 1))
        = (1 * (1 - lamA / mu)) / ((∑ k ∈ Finset.range (n + 1), (lamA / mu) ^ k) *
            (1 - lamA / mu)) := by rw [one_mul, hgeom]
      _ = 1 / ∑ k ∈ Finset.range (n + 1), (lamA / mu) ^ k := mul_div_mul_right 1 _ h1ρ

/-- Strict positivity of `semiStratServeProb` for `λ_A > 0` and `μ > 0`. -/
theorem semiStratServeProb_pos {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu) (n : ℕ) :
    0 < semiStratServeProb lamA mu n := by
  rw [semiStratServeProb_eq_inv_sum hmu.ne' n]
  exact one_div_pos.mpr (by linarith [geomSum_range_one_le (div_pos hlamA hmu).le n])

/-- Upper bound `semiStratServeProb lamA mu n ≤ 1` for `λ_A > 0` and `μ > 0`. -/
theorem semiStratServeProb_le_one {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu) (n : ℕ) :
    semiStratServeProb lamA mu n ≤ 1 := by
  rw [semiStratServeProb_eq_inv_sum hmu.ne' n]
  have h1 := geomSum_range_one_le (div_pos hlamA hmu).le n
  exact div_le_one_of_le₀ h1 (by linarith)

/-- Expected time `E_n` spent in the system by a low-priority customer in position `n` who gets
served at `0` and reneges upon reaching `n + 1`, defined uniformly for `λ_A = μ` and `λ_A ≠ μ`. -/
noncomputable def semiStratExpectedTime (lamA mu : ℝ) (n : ℕ) : ℝ :=
  if lamA = mu then (n : ℝ) / (2 * mu)
  else (1 / (mu * (1 - lamA / mu))) *
    (((n : ℝ) * (1 - lamA / mu) - (lamA / mu) * (1 - (lamA / mu) ^ n)) /
      (1 - (lamA / mu) ^ (n + 1)))

/-- Definitional expansion of `semiStratExpectedTime`. -/
theorem semiStratExpectedTime_def (lamA mu : ℝ) (n : ℕ) :
    semiStratExpectedTime lamA mu n =
      if lamA = mu then (n : ℝ) / (2 * mu)
      else (1 / (mu * (1 - lamA / mu))) *
        (((n : ℝ) * (1 - lamA / mu) - (lamA / mu) * (1 - (lamA / mu) ^ n)) /
          (1 - (lamA / mu) ^ (n + 1))) := (rfl)

/-- At position `0`, the expected sojourn time is `0`. -/
@[simp, grind =]
theorem semiStratExpectedTime_zero (lamA mu : ℝ) : semiStratExpectedTime lamA mu 0 = 0 := by
  by_cases hEq : lamA = mu <;> simp [semiStratExpectedTime_def, hEq]

/-- Closed-form formula for `semiStratExpectedTime` when `λ_A ≠ μ`. -/
theorem semiStratExpectedTime_eq_of_ne {lamA mu : ℝ} (hne : lamA ≠ mu) (n : ℕ) :
    semiStratExpectedTime lamA mu n =
      (1 / (mu * (1 - lamA / mu))) *
        (((n : ℝ) * (1 - lamA / mu) - (lamA / mu) * (1 - (lamA / mu) ^ n)) /
          (1 - (lamA / mu) ^ (n + 1))) := by
  rw [semiStratExpectedTime_def, ite_eq_right hne]

/-- Factorization `E_n = (1 / μ) * P_n * γ(λ_A / μ, n)` for `λ_A > 0` and `μ > 0`. -/
theorem semiStratExpectedTime_eq_mul_gamma {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu)
    (n : ℕ) :
    semiStratExpectedTime lamA mu n =
      (1 / mu) * semiStratServeProb lamA mu n * gamma (lamA / mu) n := by
  by_cases hEq : lamA = mu
  · subst hEq
    rw [semiStratExpectedTime_def, ite_eq_left rfl, semiStratServeProb_def, ite_eq_left rfl,
      div_self hmu.ne', gamma_one_eq]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hmu.ne', hn1]
  · rw [semiStratExpectedTime_eq_of_ne hEq, semiStratServeProb_eq_of_ne hEq]
    have hρ_pos : 0 < lamA / mu := div_pos hlamA hmu
    have hρ_ne : lamA / mu ≠ 1 := fun h ↦ hEq ((div_eq_one_iff_eq hmu.ne').mp h)
    have h1ρ : 1 - lamA / mu ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ_ne)
    have hpow_ne : 1 - (lamA / mu) ^ (n + 1) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hρ_ne ((pow_eq_one_iff_of_nonneg hρ_pos.le (by omega)).mp h.symm)
    rw [gamma_eq_of_ne_one hρ_ne, Real.rpow_natCast]
    field_simp [hmu.ne', h1ρ, hpow_ne]

/-- Nonnegativity of `semiStratExpectedTime` for `λ_A > 0` and `μ > 0`. -/
theorem semiStratExpectedTime_nonneg {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu) (n : ℕ) :
    0 ≤ semiStratExpectedTime lamA mu n := by
  rw [semiStratExpectedTime_eq_mul_gamma hlamA hmu n]
  exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr hmu.le)
    (semiStratServeProb_pos hlamA hmu n).le)
    (gamma_nonneg (div_pos hlamA hmu).le (Nat.cast_nonneg n))

end ServiceProbAndExpectedTime

/-! ### 2. Spatial Translation Invariance and Random-Walk / Continuous-Time Bridge -/

section RandomWalkBridge

private lemma map_integerWalk_add (p : unitInterval) (z c : ℤ) :
    (integerWalk p z).map (fun y ↦ y + c) = integerWalk p (z + c) := by
  rw [integerWalk_apply, map_bernoulliMeasure' _ _ Measurable.of_discrete, integerWalk_apply]
  congr 1 <;> ring

private lemma hittingAfter_image_add (A : Set ℤ) (c : ℤ) (ω : ℕ → ℤ) :
    hittingAfter (fun k w ↦ w k) ((· + c) '' A) 0 (fun k ↦ ω k + c) =
      hittingAfter (fun k w ↦ w k) A 0 ω := by
  apply WithTop.eq_of_forall_le_coe_iff; intro m
  simp only [hittingAfter_le_iff, Set.mem_image]
  exact exists_congr fun j ↦ and_congr_right fun _ ↦
    ⟨fun ⟨y, hy, hyj⟩ ↦ (by omega : ω j = y) ▸ hy, fun hω ↦ ⟨ω j, hω, rfl⟩⟩

private lemma markovChainLaw_map_add (p : unitInterval) (x c : ℤ) :
    (markovChainLaw (Measure.dirac x) (integerWalk p)).map (fun ω k ↦ ω k + c) =
      markovChainLaw (Measure.dirac (x + c)) (integerWalk p) := by
  rw [Measure.markovChainLaw_map_comp _ _ _ Measurable.of_discrete
      (fun z ↦ map_integerWalk_add p z c), Measure.map_dirac' Measurable.of_discrete]

/-- **Spatial translation invariance of `hitBeforeProb` for `integerWalk p`.** -/
theorem integerWalk_hitBeforeProb_image_add (p : unitInterval) (B C : Set ℤ) (x c : ℤ) :
    (integerWalk p).hitBeforeProb ((· + c) '' B) ((· + c) '' C) (x + c) =
      (integerWalk p).hitBeforeProb B C x := by
  let shiftPath : (ℕ → ℤ) → (ℕ → ℤ) := fun ω k ↦ ω k + c
  have hshiftPath : Measurable shiftPath := measurable_pi_iff.mpr fun k ↦
    (Measurable.of_discrete (f := fun z : ℤ ↦ z + c)).comp (measurable_pi_apply k)
  have hpre : shiftPath ⁻¹' hitBeforeEvent ((· + c) '' B) ((· + c) '' C) =
      hitBeforeEvent B C := by
    ext ω; rw [Set.mem_preimage, mem_hitBeforeEvent_iff, mem_hitBeforeEvent_iff]
    dsimp only [shiftPath]; rw [hittingAfter_image_add, hittingAfter_image_add]
  have hm : MeasurableSet (hitBeforeEvent ((· + c) '' B) ((· + c) '' C)) :=
    measurableSet_hitBeforeEvent MeasurableSet.of_discrete MeasurableSet.of_discrete
  rw [Kernel.hitBeforeProb_def, Kernel.hitBeforeProb_def, ← markovChainLaw_map_add p x c,
    measureReal_def, measureReal_def, Measure.map_apply hshiftPath hm, hpre]

/-- **Spatial translation invariance of `hitBeforeProb` on singleton barriers.** -/
theorem integerWalk_hitBeforeProb_add (p : unitInterval) (b a x c : ℤ) :
    (integerWalk p).hitBeforeProb {b + c} {a + c} (x + c) =
      (integerWalk p).hitBeforeProb {b} {a} x := by
  simpa only [Set.image_singleton] using integerWalk_hitBeforeProb_image_add p {b} {a} x c

/-- **Spatial translation invariance of `meanSetHittingTime` for `integerWalk p`.** -/
theorem integerWalk_meanSetHittingTime_image_add (p : unitInterval) (A : Set ℤ) (x c : ℤ) :
    (integerWalk p).meanSetHittingTime ((· + c) '' A) (x + c) =
      (integerWalk p).meanSetHittingTime A x := by
  let shiftPath : (ℕ → ℤ) → (ℕ → ℤ) := fun ω k ↦ ω k + c
  have hshiftPath : Measurable shiftPath := measurable_pi_iff.mpr fun k ↦
    (Measurable.of_discrete (f := fun z : ℤ ↦ z + c)).comp (measurable_pi_apply k)
  have hm : Measurable (fun w : ℕ → ℤ ↦
      ENat.toENNReal (hittingAfter (fun k u ↦ u k) ((· + c) '' A) 0 w)) :=
    (measurable_of_countable _).comp
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
        MeasurableSet.of_discrete).measurable'
  rw [Kernel.meanSetHittingTime_def, Kernel.meanSetHittingTime_def, ← markovChainLaw_map_add p x c,
    lintegral_map hm hshiftPath]
  exact lintegral_congr fun ω ↦ by dsimp only [shiftPath]; rw [hittingAfter_image_add]

/-- **Spatial translation invariance of `meanSetHittingTime` on two-point barriers.** -/
theorem integerWalk_meanSetHittingTime_pair_add (p : unitInterval) (a b x c : ℤ) :
    (integerWalk p).meanSetHittingTime ({a + c, b + c} : Set ℤ) (x + c) =
      (integerWalk p).meanSetHittingTime ({a, b} : Set ℤ) x := by
  simpa only [Set.image_insert_eq, Set.image_singleton] using
    integerWalk_meanSetHittingTime_image_add p ({a, b} : Set ℤ) x c

private lemma priorityStepProb_pos {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu) :
    0 < (priorityStepProb lamA mu hlamA hmu : ℝ) := by
  rw [priorityStepProb_coe]; exact div_pos hlamA (add_pos hlamA hmu)

private lemma priorityStepProb_lt_one {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu) :
    (priorityStepProb lamA mu hlamA hmu : ℝ) < 1 := by
  rw [priorityStepProb_coe, div_lt_one (add_pos hlamA hmu)]; linarith

private lemma priorityStepProb_eq_one_sub_iff {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu) :
    (priorityStepProb lamA mu hlamA hmu : ℝ) =
        1 - (priorityStepProb lamA mu hlamA hmu : ℝ) ↔ lamA = mu := by
  rw [one_sub_priorityStepProb_coe, priorityStepProb_coe]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hmul := congrArg (· * (lamA + mu)) h
  rwa [div_mul_cancel₀ _ (add_pos hlamA hmu).ne',
    div_mul_cancel₀ _ (add_pos hlamA hmu).ne'] at hmul

private lemma one_sub_priorityStepProb_div {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu) :
    (1 - (priorityStepProb lamA mu hlamA hmu : ℝ)) /
        (priorityStepProb lamA mu hlamA hmu : ℝ) = mu / lamA := by
  rw [one_sub_priorityStepProb_coe, priorityStepProb_coe]; field_simp [(add_pos hlamA hmu).ne']

private lemma inv_pow_sub_one_div {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) {L W : ℕ}
    (hLW : 0 < L + W) :
    (r⁻¹ ^ L - 1) / (r⁻¹ ^ (L + W) - 1) = (r ^ W - r ^ (L + W)) / (1 - r ^ (L + W)) := by
  have hden1 : r⁻¹ ^ (L + W) - 1 ≠ 0 := by
    rw [inv_pow]
    exact sub_ne_zero.mpr (inv_ne_one.mpr fun h ↦
      hr1 ((pow_eq_one_iff_of_nonneg hr0.le hLW.ne').mp h))
  have hden2 : 1 - r ^ (L + W) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hr1 ((pow_eq_one_iff_of_nonneg hr0.le hLW.ne').mp h.symm)
  have hpowL : r ^ L ≠ 0 := pow_ne_zero L hr0.ne'
  have hpowW : r ^ W ≠ 0 := pow_ne_zero W hr0.ne'
  rw [inv_pow] at hden1; rw [inv_pow, inv_pow]; rw [pow_add] at hden1 hden2 ⊢
  field_simp [hden1, hden2, hpowL, hpowW]

private lemma hitBeforeProb_zero_barrier_eq_half {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu)
    (hEq : lamA = mu) {k B : ℕ} (hkB : k ≤ B) (hB : 0 < B) :
    (integerWalk (priorityStepProb lamA mu hlamA hmu)).hitBeforeProb {0} {(B : ℤ)} k =
      ((B - k : ℕ) : ℝ) / B := by
  have htr := integerWalk_hitBeforeProb_add (priorityStepProb lamA mu hlamA hmu)
    (-(k : ℤ)) ((B - k : ℕ) : ℤ) 0 (k : ℤ)
  rw [neg_add_cancel, zero_add, show ((B - k : ℕ) : ℤ) + (k : ℤ) = (B : ℤ) by omega] at htr
  rw [htr, theoGamblerRuin1 (priorityStepProb_pos hlamA hmu) (priorityStepProb_lt_one hlamA hmu)
      (L := k) (W := B - k) (by omega),
    ite_eq_left ((priorityStepProb_eq_one_sub_iff hlamA hmu).mpr hEq),
    show (k : ℝ) + ((B - k : ℕ) : ℝ) = (B : ℝ) by exact_mod_cast (by omega : k + (B - k) = B)]

private lemma hitBeforeProb_zero_barrier_ne_half {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu)
    (hEq : lamA ≠ mu) {k B : ℕ} (hkB : k ≤ B) (hB : 0 < B) :
    (integerWalk (priorityStepProb lamA mu hlamA hmu)).hitBeforeProb {0} {(B : ℤ)} k =
      (1 - (lamA / mu) ^ (B - k)) / (1 - (lamA / mu) ^ B) := by
  have hp_ne : (priorityStepProb lamA mu hlamA hmu : ℝ) ≠
      1 - (priorityStepProb lamA mu hlamA hmu : ℝ) :=
    mt (priorityStepProb_eq_one_sub_iff hlamA hmu).mp hEq
  have htr := integerWalk_hitBeforeProb_add (priorityStepProb lamA mu hlamA hmu)
    (-(k : ℤ)) ((B - k : ℕ) : ℤ) 0 (k : ℤ)
  rw [neg_add_cancel, zero_add, show ((B - k : ℕ) : ℤ) + (k : ℤ) = (B : ℤ) by omega] at htr
  rw [htr, theoGamblerRuin1 (priorityStepProb_pos hlamA hmu) (priorityStepProb_lt_one hlamA hmu)
      (L := k) (W := B - k) (by omega),
    ite_eq_right hp_ne, one_sub_priorityStepProb_div]
  set ρ : ℝ := lamA / mu
  have hρ_pos : 0 < ρ := div_pos hlamA hmu
  have hρ_ne : ρ ≠ 1 := fun h ↦ hEq ((div_eq_one_iff_eq hmu.ne').mp h)
  rw [show mu / lamA = ρ⁻¹ by dsimp [ρ]; rw [inv_div],
    inv_pow_sub_one_div hρ_pos hρ_ne (by omega : 0 < k + (B - k)), show k + (B - k) = B by omega]
  have hden : 1 - ρ ^ B ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hρ_ne ((pow_eq_one_iff_of_nonneg hρ_pos.le hB.ne').mp h.symm)
  field_simp [hden]; ring

private lemma meanSetHittingTime_zero_barrier_eq_half {lamA mu : ℝ} (hlamA : 0 < lamA)
    (hmu : 0 < mu) (hEq : lamA = mu) {k B : ℕ} (hkB : k ≤ B) :
    ((integerWalk (priorityStepProb lamA mu hlamA hmu)).meanSetHittingTime
        ({0, (B : ℤ)} : Set ℤ) k).toReal / (lamA + mu) =
      (k : ℝ) * ((B - k : ℕ) : ℝ) / (2 * mu) := by
  have htr := integerWalk_meanSetHittingTime_pair_add (priorityStepProb lamA mu hlamA hmu)
    (-(k : ℤ)) ((B - k : ℕ) : ℤ) 0 (k : ℤ)
  rw [neg_add_cancel, zero_add, show ((B - k : ℕ) : ℤ) + (k : ℤ) = (B : ℤ) by omega] at htr
  rw [htr, theoGamblerRuin2 (priorityStepProb_pos hlamA hmu) (priorityStepProb_lt_one hlamA hmu)
      (L := k) (W := B - k), ite_eq_left ((priorityStepProb_eq_one_sub_iff hlamA hmu).mpr hEq)]
  subst hEq; field_simp [hmu.ne']; ring

private lemma meanSetHittingTime_zero_barrier_ne_half {lamA mu : ℝ} (hlamA : 0 < lamA)
    (hmu : 0 < mu) (hEq : lamA ≠ mu) {k B : ℕ} (hkB : k ≤ B) (hB : 0 < B) :
    ((integerWalk (priorityStepProb lamA mu hlamA hmu)).meanSetHittingTime
        ({0, (B : ℤ)} : Set ℤ) k).toReal / (lamA + mu) =
      (1 / (mu * (1 - lamA / mu))) * ((k : ℝ) - (B : ℝ) *
        (((lamA / mu) ^ (B - k) - (lamA / mu) ^ B) / (1 - (lamA / mu) ^ B))) := by
  have hp_ne : (priorityStepProb lamA mu hlamA hmu : ℝ) ≠
      1 - (priorityStepProb lamA mu hlamA hmu : ℝ) :=
    mt (priorityStepProb_eq_one_sub_iff hlamA hmu).mp hEq
  have htr := integerWalk_meanSetHittingTime_pair_add (priorityStepProb lamA mu hlamA hmu)
    (-(k : ℤ)) ((B - k : ℕ) : ℤ) 0 (k : ℤ)
  rw [neg_add_cancel, zero_add, show ((B - k : ℕ) : ℤ) + (k : ℤ) = (B : ℤ) by omega] at htr
  rw [htr, theoGamblerRuin2 (priorityStepProb_pos hlamA hmu) (priorityStepProb_lt_one hlamA hmu)
      (L := k) (W := B - k), ite_eq_right hp_ne, one_sub_priorityStepProb_div]
  have hqmp : (1 - (priorityStepProb lamA mu hlamA hmu : ℝ)) -
      priorityStepProb lamA mu hlamA hmu = (mu - lamA) / (lamA + mu) := by
    rw [one_sub_priorityStepProb_coe, priorityStepProb_coe]; field_simp [(add_pos hlamA hmu).ne']
  rw [hqmp]
  set ρ : ℝ := lamA / mu
  have hρ_pos : 0 < ρ := div_pos hlamA hmu
  have hρ_ne : ρ ≠ 1 := fun h ↦ hEq ((div_eq_one_iff_eq hmu.ne').mp h)
  rw [show mu / lamA = ρ⁻¹ by dsimp [ρ]; rw [inv_div],
    inv_pow_sub_one_div hρ_pos hρ_ne (by omega : 0 < k + (B - k)), show k + (B - k) = B by omega,
    show (k : ℝ) + ((B - k : ℕ) : ℝ) = (B : ℝ) by exact_mod_cast (by omega : k + (B - k) = B)]
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ_ne)
  have hmul_ne : mu - lamA ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hden : 1 - ρ ^ B ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hρ_ne ((pow_eq_one_iff_of_nonneg hρ_pos.le hB.ne').mp h.symm)
  have hsum_ne : lamA + mu ≠ 0 := (add_pos hlamA hmu).ne'
  have hρ_def : lamA = ρ * mu := (div_mul_cancel₀ lamA hmu.ne').symm
  field_simp [hsum_ne, hmul_ne, h1ρ, hB_ne, hden]; rw [hρ_def]; ring

/-- **Gambler's ruin probability identification (queue position `n`).** Starting from `n`, hitting
`0` (service completion) strictly before `n + 1` (reneging) under `integerWalk (priorityStepProb
lamA mu hlamA hmu)` has probability `semiStratServeProb lamA mu n`. -/
theorem semiStratServeProb_eq_hitBeforeProb_pos {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu)
    (n : ℕ) :
    (integerWalk (priorityStepProb lamA mu hlamA hmu)).hitBeforeProb {0} {((n + 1 : ℕ) : ℤ)} n =
      semiStratServeProb lamA mu n := by
  by_cases hEq : lamA = mu
  · rw [hitBeforeProb_zero_barrier_eq_half hlamA hmu hEq (Nat.le_succ n) (Nat.succ_pos n),
      semiStratServeProb_def, ite_eq_left hEq, Nat.succ_eq_add_one, Nat.add_sub_cancel_left]
    norm_num
  · rw [hitBeforeProb_zero_barrier_ne_half hlamA hmu hEq (Nat.le_succ n) (Nat.succ_pos n),
      semiStratServeProb_eq_of_ne hEq, Nat.succ_eq_add_one, Nat.add_sub_cancel_left, pow_one]

/-- **Gambler's ruin probability identification (centered at `0`).** For `λ_A > 0` and `μ > 0`,
hitting `-n` strictly before `1` from `0` under `integerWalk (priorityStepProb lamA mu hlamA hmu)`
has probability `semiStratServeProb lamA mu n`. -/
theorem semiStratServeProb_eq_hitBeforeProb {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu)
    (n : ℕ) :
    (integerWalk (priorityStepProb lamA mu hlamA hmu)).hitBeforeProb {-(n : ℤ)} {1} 0 =
      semiStratServeProb lamA mu n := by
  have htr := integerWalk_hitBeforeProb_add (priorityStepProb lamA mu hlamA hmu)
    (-(n : ℤ)) 1 0 (n : ℤ)
  rw [neg_add_cancel, zero_add, show (1 : ℤ) + (n : ℤ) = ((n + 1 : ℕ) : ℤ) by omega] at htr
  exact htr.symm.trans (semiStratServeProb_eq_hitBeforeProb_pos hlamA hmu n)

/-- **Expected sojourn time identification (queue position `n`).** For `λ_A > 0` and `μ > 0`, the
expected discrete exit time from `{0, n + 1}` started at `n` divided by `λ_A + μ` equals
`semiStratExpectedTime lamA mu n`. -/
theorem semiStratExpectedTime_eq_meanSetHittingTime_div_pos {lamA mu : ℝ} (hlamA : 0 < lamA)
    (hmu : 0 < mu) (n : ℕ) :
    ((integerWalk (priorityStepProb lamA mu hlamA hmu)).meanSetHittingTime
        ({0, ((n + 1 : ℕ) : ℤ)} : Set ℤ) n).toReal / (lamA + mu) =
      semiStratExpectedTime lamA mu n := by
  by_cases hEq : lamA = mu
  · rw [meanSetHittingTime_zero_barrier_eq_half hlamA hmu hEq (Nat.le_succ n),
      semiStratExpectedTime_def, ite_eq_left hEq, Nat.succ_eq_add_one, Nat.add_sub_cancel_left]
    norm_num
  · rw [meanSetHittingTime_zero_barrier_ne_half hlamA hmu hEq (Nat.le_succ n) (Nat.succ_pos n),
      semiStratExpectedTime_eq_of_ne hEq, Nat.succ_eq_add_one, Nat.add_sub_cancel_left, pow_one]
    set ρ : ℝ := lamA / mu
    have hρ_pos : 0 < ρ := div_pos hlamA hmu
    have hρ_ne : ρ ≠ 1 := fun h ↦ hEq ((div_eq_one_iff_eq hmu.ne').mp h)
    have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ_ne)
    have hden : 1 - ρ ^ (n + 1) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hρ_ne ((pow_eq_one_iff_of_nonneg hρ_pos.le (by omega)).mp h.symm)
    push_cast; field_simp [hmu.ne', h1ρ, hden]; rw [pow_succ]; ring

/-- **Expected sojourn time identification (centered at `0`).** For `λ_A > 0` and `μ > 0`, the
expected discrete exit time from `{-n, 1}` started at `0` divided by `λ_A + μ` equals
`semiStratExpectedTime lamA mu n`. -/
theorem semiStratExpectedTime_eq_meanSetHittingTime_div {lamA mu : ℝ} (hlamA : 0 < lamA)
    (hmu : 0 < mu) (n : ℕ) :
    ((integerWalk (priorityStepProb lamA mu hlamA hmu)).meanSetHittingTime
        ({-(n : ℤ), 1} : Set ℤ) 0).toReal / (lamA + mu) =
      semiStratExpectedTime lamA mu n := by
  have htr := integerWalk_meanSetHittingTime_pair_add (priorityStepProb lamA mu hlamA hmu)
    (-(n : ℤ)) 1 0 (n : ℤ)
  rw [neg_add_cancel, zero_add, show (1 : ℤ) + (n : ℤ) = ((n + 1 : ℕ) : ℤ) by omega] at htr
  exact (congrArg (·.toReal / (lamA + mu)) htr).symm.trans
    (semiStratExpectedTime_eq_meanSetHittingTime_div_pos hlamA hmu n)

/-- **Uniformized continuous-time sojourn expectation (`toReal` form).** Coupling the embedded
random walk `integerWalk (priorityStepProb lamA mu hlamA hmu)` started at `n` with i.i.d.
`Exp(λ_A + μ)` holding times yields `semiStratExpectedTime lamA mu n`. -/
theorem semiStratExpectedTime_eq_lintegral_continuousHittingTime_toReal {lamA mu : ℝ}
    (hlamA : 0 < lamA) (hmu : 0 < mu) (n : ℕ) :
    (∫⁻ ω, continuousHittingTime
        (hittingAfter (fun k u ↦ u k) ({0, ((n + 1 : ℕ) : ℤ)} : Set ℤ) 0 ω.1) ω.2
        ∂((markovChainLaw (Measure.dirac (n : ℤ))
            (integerWalk (priorityStepProb lamA mu hlamA hmu))).prod
            (Measure.infinitePi (fun _ : ℕ ↦ expMeasure (lamA + mu))))).toReal =
      semiStratExpectedTime lamA mu n := by
  rw [lintegral_continuousHittingTime_eq_meanSetHittingTime_div _
      MeasurableSet.of_discrete (n : ℤ) (add_pos hlamA hmu),
    ENNReal.toReal_div, ENNReal.toReal_ofReal (add_pos hlamA hmu).le]
  exact semiStratExpectedTime_eq_meanSetHittingTime_div_pos hlamA hmu n

/-- **Uniformized continuous-time sojourn expectation (`ℝ≥0∞` form).** -/
theorem semiStratExpectedTime_eq_lintegral_continuousHittingTime {lamA mu : ℝ}
    (hlamA : 0 < lamA) (hmu : 0 < mu) (n : ℕ) :
    ∫⁻ ω, continuousHittingTime
        (hittingAfter (fun k u ↦ u k) ({0, ((n + 1 : ℕ) : ℤ)} : Set ℤ) 0 ω.1) ω.2
        ∂((markovChainLaw (Measure.dirac (n : ℤ))
            (integerWalk (priorityStepProb lamA mu hlamA hmu))).prod
            (Measure.infinitePi (fun _ : ℕ ↦ expMeasure (lamA + mu)))) =
      ENNReal.ofReal (semiStratExpectedTime lamA mu n) := by
  set p := priorityStepProb lamA mu hlamA hmu
  have htr := integerWalk_meanSetHittingTime_pair_add p (-(n : ℤ)) 1 0 (n : ℤ)
  rw [neg_add_cancel, zero_add, show (1 : ℤ) + (n : ℤ) = ((n + 1 : ℕ) : ℤ) by omega] at htr
  have hne : (integerWalk p).meanSetHittingTime ({0, ((n + 1 : ℕ) : ℤ)} : Set ℤ) n ≠ ⊤ := by
    rw [htr]; exact (theoGamblerRuin2_ennreal (priorityStepProb_pos hlamA hmu)
      (priorityStepProb_lt_one hlamA hmu) (L := n) (W := 1)).1
  have hdiv_ne : (integerWalk p).meanSetHittingTime ({0, ((n + 1 : ℕ) : ℤ)} : Set ℤ) n /
      ENNReal.ofReal (lamA + mu) ≠ ⊤ :=
    ENNReal.div_ne_top hne (ENNReal.ofReal_pos.mpr (add_pos hlamA hmu)).ne'
  rw [lintegral_continuousHittingTime_eq_meanSetHittingTime_div _
      MeasurableSet.of_discrete (n : ℤ) (add_pos hlamA hmu),
    ← ENNReal.ofReal_toReal hdiv_ne, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (add_pos hlamA hmu).le,
    semiStratExpectedTime_eq_meanSetHittingTime_div_pos hlamA hmu n]

end RandomWalkBridge

/-! ### 3. Semi-Strategic Payoff and Factorization (`\label{le:phi-n-B}`) -/

section PayoffAndLemma

/-- Expected net payoff `ψ_B(n) = R_B P_n - C_B E_n` of a low-priority customer in position `n`
who gets served at `0` and reneges upon reaching `n + 1`. -/
noncomputable def semiStratPayoff (R_B C_B lamA mu : ℝ) (n : ℕ) : ℝ :=
  R_B * semiStratServeProb lamA mu n - C_B * semiStratExpectedTime lamA mu n

/-- Definitional expansion of `semiStratPayoff`. -/
theorem semiStratPayoff_def (R_B C_B lamA mu : ℝ) (n : ℕ) :
    semiStratPayoff R_B C_B lamA mu n =
      R_B * semiStratServeProb lamA mu n - C_B * semiStratExpectedTime lamA mu n := (rfl)

/-- At position `0`, `semiStratPayoff` equals the service reward `R_B`. -/
@[simp, grind =]
theorem semiStratPayoff_zero (R_B C_B lamA mu : ℝ) :
    semiStratPayoff R_B C_B lamA mu 0 = R_B := by
  simp [semiStratPayoff_def]

/-- Expected payoff `φ_B(n_A, n_B) = ψ_B(n_A + n_B)` in the semi-strategic regime as a function
of the queue state `(n_A, n_B)`. -/
noncomputable def semiStratStatePayoff (R_B C_B lamA mu : ℝ) (nA nB : ℕ) : ℝ :=
  semiStratPayoff R_B C_B lamA mu (nA + nB)

/-- Definitional expansion of `semiStratStatePayoff`. -/
theorem semiStratStatePayoff_def (R_B C_B lamA mu : ℝ) (nA nB : ℕ) :
    semiStratStatePayoff R_B C_B lamA mu nA nB =
      semiStratPayoff R_B C_B lamA mu (nA + nB) := (rfl)

/-- Random-walk expression for `semiStratStatePayoff` when `1 ≤ n_B` (`n_A + (n_B - 1)` customers
ahead and position `n_A + n_B`). -/
theorem semiStratStatePayoff_eq_walk (R_B C_B : ℝ) {lamA mu : ℝ} (hlamA : 0 < lamA)
    (hmu : 0 < mu) (nA : ℕ) {nB : ℕ} (hnB : 1 ≤ nB) :
    semiStratStatePayoff R_B C_B lamA mu nA nB =
      R_B * (integerWalk (priorityStepProb lamA mu hlamA hmu)).hitBeforeProb
          {0} {(((nA + (nB - 1) + 1 : ℕ) + 1 : ℕ) : ℤ)} (nA + (nB - 1) + 1 : ℕ) -
        C_B * (((integerWalk (priorityStepProb lamA mu hlamA hmu)).meanSetHittingTime
            ({0, (((nA + (nB - 1) + 1 : ℕ) + 1 : ℕ) : ℤ)} : Set ℤ)
              (nA + (nB - 1) + 1 : ℕ)).toReal / (lamA + mu)) := by
  rw [show nA + (nB - 1) + 1 = nA + nB by omega, semiStratStatePayoff_def, semiStratPayoff_def,
    semiStratServeProb_eq_hitBeforeProb_pos hlamA hmu,
    semiStratExpectedTime_eq_meanSetHittingTime_div_pos hlamA hmu]

/-- Exact closed form of `semiStratPayoff` when `λ_A ≠ μ`. -/
theorem semiStratPayoff_eq_of_ne (R_B C_B : ℝ) {lamA mu : ℝ} (hne : lamA ≠ mu) (n : ℕ) :
    semiStratPayoff R_B C_B lamA mu n =
      R_B * ((1 - lamA / mu) / (1 - (lamA / mu) ^ (n + 1))) -
        (C_B / (mu * (1 - lamA / mu))) *
          (((n : ℝ) * (1 - lamA / mu) - (lamA / mu) * (1 - (lamA / mu) ^ n)) /
            (1 - (lamA / mu) ^ (n + 1))) := by
  rw [semiStratPayoff_def, semiStratServeProb_eq_of_ne hne, semiStratExpectedTime_eq_of_ne hne]
  ring

/-- Exact closed form of `semiStratPayoff` when `λ_A < μ`. -/
theorem semiStratPayoff_eq_of_lt (R_B C_B : ℝ) {lamA mu : ℝ} (hlt : lamA < mu) (n : ℕ) :
    semiStratPayoff R_B C_B lamA mu n =
      R_B * ((1 - lamA / mu) / (1 - (lamA / mu) ^ (n + 1))) -
        (C_B / (mu * (1 - lamA / mu))) *
          (((n : ℝ) * (1 - lamA / mu) - (lamA / mu) * (1 - (lamA / mu) ^ n)) /
            (1 - (lamA / mu) ^ (n + 1))) :=
  semiStratPayoff_eq_of_ne R_B C_B hlt.ne n

/-- Closed form of `semiStratPayoff` at critical load `λ_A = μ`. -/
theorem semiStratPayoff_eq_of_eq (R_B C_B : ℝ) {lamA mu : ℝ} (heq : lamA = mu) (n : ℕ) :
    semiStratPayoff R_B C_B lamA mu n =
      R_B / ((n : ℝ) + 1) - C_B * (n : ℝ) / (2 * mu) := by
  rw [semiStratPayoff_def, semiStratServeProb_def, semiStratExpectedTime_def,
    ite_eq_left heq, ite_eq_left heq]; ring

/-- Factorization of `semiStratPayoff` via `semiStratServeProb` and `gamma`. -/
theorem semiStratPayoff_eq_mul_gamma (R_B C_B : ℝ) {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu)
    (n : ℕ) :
    semiStratPayoff R_B C_B lamA mu n =
      semiStratServeProb lamA mu n * (R_B - (C_B / mu) * gamma (lamA / mu) n) := by
  rw [semiStratPayoff_def, semiStratExpectedTime_eq_mul_gamma hlamA hmu n]; ring

/-- Factored payoff difference `(C_B / μ) * P_n * (R_B μ / C_B - γ(λ_A / μ, n))`. -/
theorem semiStratPayoff_eq_mul_sub_gamma (R_B : ℝ) {C_B lamA mu : ℝ} (hC_B : C_B ≠ 0)
    (hlamA : 0 < lamA) (hmu : 0 < mu) (n : ℕ) :
    semiStratPayoff R_B C_B lamA mu n =
      (C_B / mu) * semiStratServeProb lamA mu n * (R_B * mu / C_B - gamma (lamA / mu) n) := by
  rw [semiStratPayoff_eq_mul_gamma R_B C_B hlamA hmu n]; field_simp [hC_B, hmu.ne']

/-- **Nonnegativity equivalence for `semiStratPayoff`:** for `λ_A > 0`, `μ > 0`, `C_B > 0`,
`0 ≤ ψ_B(n)` holds if and only if `γ(λ_A / μ, n) ≤ R_B μ / C_B`. -/
theorem semiStratPayoff_nonneg_iff (R_B : ℝ) {C_B lamA mu : ℝ} (hC_B : 0 < C_B)
    (hlamA : 0 < lamA) (hmu : 0 < mu) (n : ℕ) :
    0 ≤ semiStratPayoff R_B C_B lamA mu n ↔ gamma (lamA / mu) n ≤ R_B * mu / C_B := by
  rw [semiStratPayoff_eq_mul_sub_gamma R_B hC_B.ne' hlamA hmu n]
  have hpref : 0 < (C_B / mu) * semiStratServeProb lamA mu n :=
    mul_pos (div_pos hC_B hmu) (semiStratServeProb_pos hlamA hmu n)
  rw [mul_nonneg_iff_of_pos_left hpref, sub_nonneg]

/-- **Strict negativity equivalence for `semiStratPayoff`.** -/
theorem semiStratPayoff_neg_iff (R_B : ℝ) {C_B lamA mu : ℝ} (hC_B : 0 < C_B)
    (hlamA : 0 < lamA) (hmu : 0 < mu) (n : ℕ) :
    semiStratPayoff R_B C_B lamA mu n < 0 ↔ R_B * mu / C_B < gamma (lamA / mu) n := by
  rw [← not_le, ← not_le, semiStratPayoff_nonneg_iff R_B hC_B hlamA hmu n]

end PayoffAndLemma

/-! ### 4. Equilibrium Threshold and Barrier Optimality (`\label{theo:NetBenefitSemi-Strat}`) -/

section EquilibriumAndOptimality

/-- Real solution threshold `γ(λ_A / μ, ·)⁻¹(R_B μ / C_B)` in the semi-strategic regime. -/
noncomputable def semiStratRealThreshold (R_B C_B lamA mu : ℝ) : ℝ :=
  gammaThreshold (lamA / mu) (R_B * mu / C_B)

/-- Definitional expansion of `semiStratRealThreshold`. -/
theorem semiStratRealThreshold_def (R_B C_B lamA mu : ℝ) :
    semiStratRealThreshold R_B C_B lamA mu = gammaThreshold (lamA / mu) (R_B * mu / C_B) := (rfl)

/-- `semiStratRealThreshold` is nonnegative. -/
theorem semiStratRealThreshold_nonneg (R_B C_B lamA mu : ℝ) :
    0 ≤ semiStratRealThreshold R_B C_B lamA mu :=
  gammaThreshold_nonneg (lamA / mu) (R_B * mu / C_B)

/-- Semi-strategic equilibrium threshold `M_B^{eq} = ⌊γ(λ_A / μ, ·)⁻¹(R_B μ / C_B)⌋`. -/
noncomputable def semiStratEquilibriumThreshold (R_B C_B lamA mu : ℝ) : ℕ :=
  Nat.floor (semiStratRealThreshold R_B C_B lamA mu)

/-- Definitional expansion of `semiStratEquilibriumThreshold`. -/
theorem semiStratEquilibriumThreshold_def (R_B C_B lamA mu : ℝ) :
    semiStratEquilibriumThreshold R_B C_B lamA mu =
      Nat.floor (semiStratRealThreshold R_B C_B lamA mu) := (rfl)

/-- `semiStratEquilibriumThreshold` coincides with Naor's socially optimal threshold
`naorSocialOptThreshold` (LCFS/Naor equivalence). -/
theorem semiStratEquilibriumThreshold_eq_naorSocialOpt (R_B C_B lamA mu : ℝ) :
    semiStratEquilibriumThreshold R_B C_B lamA mu = naorSocialOptThreshold R_B C_B lamA mu := by
  rw [semiStratEquilibriumThreshold_def, semiStratRealThreshold_def, naorSocialOptThreshold_def]

/-- Under `C_B ≤ R_B * μ`, `1 ≤ M_B^{eq}`. -/
theorem one_le_semiStratEquilibriumThreshold {R_B C_B lamA mu : ℝ} (hC_B : 0 < C_B)
    (hlamA : 0 < lamA) (hmu : 0 < mu) (hRC : C_B ≤ R_B * mu) :
    1 ≤ semiStratEquilibriumThreshold R_B C_B lamA mu := by
  rw [semiStratEquilibriumThreshold_eq_naorSocialOpt]
  exact one_le_naorSocialOptThreshold hC_B hlamA hmu hRC

/-- `semiStratRealThreshold` solves `γ(λ_A / μ, x) = R_B μ / C_B`. -/
theorem gamma_semiStratRealThreshold {R_B C_B lamA mu : ℝ} (hRB : 0 ≤ R_B) (hC_B : 0 < C_B)
    (hlamA : 0 < lamA) (hmu : 0 < mu) :
    gamma (lamA / mu) (semiStratRealThreshold R_B C_B lamA mu) = R_B * mu / C_B :=
  gamma_gammaThreshold (div_pos hlamA hmu) (div_nonneg (mul_nonneg hRB hmu.le) hC_B.le)

/-- **Unique real threshold root.** For `R_B ≥ 0`, `C_B > 0`, `λ_A > 0`, `μ > 0`, there exists a
unique `x ≥ 0` satisfying `γ(λ_A / μ, x) = R_B μ / C_B`. -/
theorem theoNetBenefitSemiStrat_unique_real {R_B C_B lamA mu : ℝ} (hRB : 0 ≤ R_B) (hC_B : 0 < C_B)
    (hlamA : 0 < lamA) (hmu : 0 < mu) :
    ∃! x : ℝ, 0 ≤ x ∧ gamma (lamA / mu) x = R_B * mu / C_B :=
  existsUnique_gamma_eq (div_pos hlamA hmu) (div_nonneg (mul_nonneg hRB hmu.le) hC_B.le)

/-- Bracket inequality for `M_B^{eq} = semiStratEquilibriumThreshold R_B C_B lamA mu`. -/
theorem semiStratEquilibriumThreshold_bracket {R_B C_B lamA mu : ℝ} (hRB : 0 ≤ R_B)
    (hC_B : 0 < C_B) (hlamA : 0 < lamA) (hmu : 0 < mu) :
    gamma (lamA / mu) (semiStratEquilibriumThreshold R_B C_B lamA mu) ≤ R_B * mu / C_B ∧
      R_B * mu / C_B < gamma (lamA / mu) (semiStratEquilibriumThreshold R_B C_B lamA mu + 1) := by
  have hρ : 0 < lamA / mu := div_pos hlamA hmu
  set xstar := semiStratRealThreshold R_B C_B lamA mu
  set m := semiStratEquilibriumThreshold R_B C_B lamA mu
  have hx0 : 0 ≤ xstar := semiStratRealThreshold_nonneg R_B C_B lamA mu
  have hroot : gamma (lamA / mu) xstar = R_B * mu / C_B :=
    gamma_semiStratRealThreshold hRB hC_B hlamA hmu
  refine ⟨?_, ?_⟩
  · rw [← hroot]
    exact (strictMonoOn_gamma hρ).monotoneOn (Nat.cast_nonneg m) hx0 (Nat.floor_le hx0)
  · rw [← hroot, show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; rfl]
    exact (strictMonoOn_gamma hρ) hx0 (Nat.cast_nonneg (m + 1))
      (by exact_mod_cast Nat.lt_floor_add_one xstar)

/-- Any `m : ℕ` satisfying the half-open bracket `γ(m) ≤ R_B μ / C_B < γ(m + 1)` equals
`semiStratEquilibriumThreshold R_B C_B lamA mu`. -/
theorem eq_semiStratEquilibriumThreshold_of_bracket {R_B C_B lamA mu : ℝ} (hRB : 0 ≤ R_B)
    (hC_B : 0 < C_B) (hlamA : 0 < lamA) (hmu : 0 < mu) {m : ℕ}
    (hm : gamma (lamA / mu) m ≤ R_B * mu / C_B ∧ R_B * mu / C_B < gamma (lamA / mu) (m + 1)) :
    m = semiStratEquilibriumThreshold R_B C_B lamA mu := by
  have hρ : 0 < lamA / mu := div_pos hlamA hmu
  have hx0 : 0 ≤ semiStratRealThreshold R_B C_B lamA mu :=
    semiStratRealThreshold_nonneg R_B C_B lamA mu
  have h1 : (m : ℝ) ≤ semiStratRealThreshold R_B C_B lamA mu := by
    by_contra! hgt
    have hlt := (strictMonoOn_gamma hρ) hx0 (Nat.cast_nonneg m) hgt
    rw [gamma_semiStratRealThreshold hRB hC_B hlamA hmu] at hlt; linarith [hm.1]
  have h2 : semiStratRealThreshold R_B C_B lamA mu < (m : ℝ) + 1 := by
    by_contra! hle
    have hle' := (strictMonoOn_gamma hρ).monotoneOn (Nat.cast_nonneg (m + 1)) hx0
      (by push_cast; exact hle)
    rw [gamma_semiStratRealThreshold hRB hC_B hlamA hmu] at hle'; push_cast at hle'; linarith [hm.2]
  rw [semiStratEquilibriumThreshold_def]
  exact ((Nat.floor_eq_iff hx0).mpr ⟨h1, h2⟩).symm

/-- **Unique bracket characterization.** There exists a unique `m : ℕ` satisfying
`γ(λ_A / μ, m) ≤ R_B μ / C_B < γ(λ_A / μ, m + 1)`, namely
`semiStratEquilibriumThreshold R_B C_B lamA mu`. -/
theorem theoNetBenefitSemiStrat_bracket {R_B C_B lamA mu : ℝ} (hRB : 0 ≤ R_B) (hC_B : 0 < C_B)
    (hlamA : 0 < lamA) (hmu : 0 < mu) :
    ∃! m : ℕ, gamma (lamA / mu) m ≤ R_B * mu / C_B ∧
      R_B * mu / C_B < gamma (lamA / mu) (m + 1) :=
  ⟨semiStratEquilibriumThreshold R_B C_B lamA mu,
    semiStratEquilibriumThreshold_bracket hRB hC_B hlamA hmu,
    fun _ hm ↦ eq_semiStratEquilibriumThreshold_of_bracket hRB hC_B hlamA hmu hm⟩

/-- **Non-uniqueness witness for the non-strict double inequality.** Under the standing assumptions
`0 < λ_A < μ`, `0 < C_B ≤ R_B μ` (with `R_B = 1`, `C_B = 2`, `λ_A = 1`, `μ = 2`), both `m = 0` and
`m = 1` satisfy `γ(λ_A / μ, m) ≤ R_B μ / C_B ≤ γ(λ_A / μ, m + 1)`. -/
theorem eq_unique_value_nonunique_le_witness :
    let R_B : ℝ := 1
    let C_B : ℝ := 2
    let lamA : ℝ := 1
    let mu : ℝ := 2
    0 < lamA ∧ lamA < mu ∧ 0 < C_B ∧ C_B ≤ R_B * mu ∧
      (gamma (lamA / mu) (0 : ℕ) ≤ R_B * mu / C_B ∧
        R_B * mu / C_B ≤ gamma (lamA / mu) (0 + 1 : ℕ)) ∧
      (gamma (lamA / mu) (1 : ℕ) ≤ R_B * mu / C_B ∧
        R_B * mu / C_B ≤ gamma (lamA / mu) (1 + 1 : ℕ)) := by
  dsimp only
  have h2 : gamma ((1 : ℝ) / 2) 2 = 5 / 2 := by rw [gamma_eq_of_ne_one (by norm_num)]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ⟨by simp, by simp⟩, ⟨by simp, ?_⟩⟩
  norm_num [h2]

/-- **Semi-strategic equilibrium threshold characterization.** Without restricting `λ_A < μ`, for
any `R_B ≥ 0`, `C_B > 0`, `λ_A > 0`, `μ > 0`, and `n : ℕ`, `0 ≤ ψ_B(n)` holds if and only if
`n ≤ M_B^{eq}`. -/
theorem theoNetBenefitSemiStrat {R_B C_B lamA mu : ℝ} (hRB : 0 ≤ R_B) (hC_B : 0 < C_B)
    (hlamA : 0 < lamA) (hmu : 0 < mu) (n : ℕ) :
    0 ≤ semiStratPayoff R_B C_B lamA mu n ↔
      n ≤ semiStratEquilibriumThreshold R_B C_B lamA mu := by
  rw [semiStratPayoff_nonneg_iff R_B hC_B hlamA hmu n, semiStratEquilibriumThreshold_def,
    semiStratRealThreshold_def]
  have hρ : 0 < lamA / mu := div_pos hlamA hmu
  have hy : 0 ≤ R_B * mu / C_B := div_nonneg (mul_nonneg hRB hmu.le) hC_B.le
  rw [Nat.le_floor_iff (gammaThreshold_nonneg (lamA / mu) (R_B * mu / C_B))]
  conv_lhs => rw [← gamma_gammaThreshold hρ hy]
  exact (strictMonoOn_gamma hρ).le_iff_le (Nat.cast_nonneg n) (gammaThreshold_nonneg (lamA / mu) _)

/-- **Strict-negativity threshold characterization.** For `R_B ≥ 0`, `C_B > 0`, `λ_A > 0`,
`μ > 0`, and `n : ℕ`, `ψ_B(n) < 0` holds if and only if `M_B^{eq} < n`. -/
theorem theoNetBenefitSemiStrat_neg {R_B C_B lamA mu : ℝ} (hRB : 0 ≤ R_B) (hC_B : 0 < C_B)
    (hlamA : 0 < lamA) (hmu : 0 < mu) (n : ℕ) :
    semiStratPayoff R_B C_B lamA mu n < 0 ↔
      semiStratEquilibriumThreshold R_B C_B lamA mu < n := by
  rw [← not_le, ← not_le, theoNetBenefitSemiStrat hRB hC_B hlamA hmu n]

/-- **Specialization of the semi-strategic equilibrium theorem under `0 < λ_A < μ` and
`0 < C_B ≤ R_B μ`.** Gives `1 ≤ M_B^{eq}`, the unique bracket, and both sign equivalences. -/
theorem theoNetBenefitSemiStrat_of_lt {R_B C_B lamA mu : ℝ} (hlamA : 0 < lamA) (hlt : lamA < mu)
    (hC_B : 0 < C_B) (hRC : C_B ≤ R_B * mu) :
    1 ≤ semiStratEquilibriumThreshold R_B C_B lamA mu ∧
      (∀ n : ℕ, 0 ≤ semiStratPayoff R_B C_B lamA mu n ↔
        n ≤ semiStratEquilibriumThreshold R_B C_B lamA mu) ∧
      (∀ n : ℕ, semiStratPayoff R_B C_B lamA mu n < 0 ↔
        semiStratEquilibriumThreshold R_B C_B lamA mu < n) ∧
      (∃! m : ℕ, gamma (lamA / mu) m ≤ R_B * mu / C_B ∧
        R_B * mu / C_B < gamma (lamA / mu) (m + 1)) := by
  have hmu : 0 < mu := hlamA.trans hlt
  have hRB : 0 ≤ R_B := by nlinarith
  exact ⟨one_le_semiStratEquilibriumThreshold hC_B hlamA hmu hRC,
    theoNetBenefitSemiStrat hRB hC_B hlamA hmu, theoNetBenefitSemiStrat_neg hRB hC_B hlamA hmu,
    theoNetBenefitSemiStrat_bracket hRB hC_B hlamA hmu⟩

/-- Expected payoff of a low-priority customer starting at queue position `k` and choosing
reneging barrier `B` (completing service at `0` and reneging at `B`), defaulting to `0` when
`λ_A ≤ 0` or `μ ≤ 0`. -/
noncomputable def semiStratBarrierPayoff (R_B C_B lamA mu : ℝ) (k B : ℕ) : ℝ :=
  if h : 0 < lamA ∧ 0 < mu then
    R_B * (integerWalk (priorityStepProb lamA mu h.1 h.2)).hitBeforeProb {0} {(B : ℤ)} k -
      C_B * (((integerWalk (priorityStepProb lamA mu h.1 h.2)).meanSetHittingTime
        ({0, (B : ℤ)} : Set ℤ) k).toReal / (lamA + mu))
  else 0

/-- Definitional expansion of `semiStratBarrierPayoff`. -/
theorem semiStratBarrierPayoff_def (R_B C_B lamA mu : ℝ) (k B : ℕ) :
    semiStratBarrierPayoff R_B C_B lamA mu k B =
      if h : 0 < lamA ∧ 0 < mu then
        R_B * (integerWalk (priorityStepProb lamA mu h.1 h.2)).hitBeforeProb {0} {(B : ℤ)} k -
          C_B * (((integerWalk (priorityStepProb lamA mu h.1 h.2)).meanSetHittingTime
            ({0, (B : ℤ)} : Set ℤ) k).toReal / (lamA + mu))
      else 0 := (rfl)

/-- Unfolding `semiStratBarrierPayoff` when `λ_A > 0` and `μ > 0`. -/
theorem semiStratBarrierPayoff_of_pos (R_B C_B : ℝ) {lamA mu : ℝ} (hlamA : 0 < lamA)
    (hmu : 0 < mu) (k B : ℕ) :
    semiStratBarrierPayoff R_B C_B lamA mu k B =
      R_B * (integerWalk (priorityStepProb lamA mu hlamA hmu)).hitBeforeProb {0} {(B : ℤ)} k -
        C_B * (((integerWalk (priorityStepProb lamA mu hlamA hmu)).meanSetHittingTime
          ({0, (B : ℤ)} : Set ℤ) k).toReal / (lamA + mu)) :=
  dite_eq_left ⟨hlamA, hmu⟩

/-- Reneging immediately (`B = k`) yields payoff `0`. -/
@[simp, grind =]
theorem semiStratBarrierPayoff_self (R_B C_B lamA mu : ℝ) (k : ℕ) :
    semiStratBarrierPayoff R_B C_B lamA mu k k = 0 := by
  by_cases h : 0 < lamA ∧ 0 < mu
  · rw [semiStratBarrierPayoff_of_pos R_B C_B h.1 h.2 k k,
      (integerWalk (priorityStepProb lamA mu h.1 h.2)).hitBeforeProb_of_mem_right
        MeasurableSet.of_discrete (Set.mem_singleton (k : ℤ)),
      (integerWalk (priorityStepProb lamA mu h.1 h.2)).meanSetHittingTime_eq_zero_of_mem
        MeasurableSet.of_discrete (by simp)]
    simp
  · rw [semiStratBarrierPayoff_def, dite_eq_right h]

/-- Choosing barrier `k + 1` at position `k` yields `semiStratPayoff R_B C_B lamA mu k`. -/
theorem semiStratBarrierPayoff_succ_self (R_B C_B : ℝ) {lamA mu : ℝ} (hlamA : 0 < lamA)
    (hmu : 0 < mu) (k : ℕ) :
    semiStratBarrierPayoff R_B C_B lamA mu k (k + 1) = semiStratPayoff R_B C_B lamA mu k := by
  rw [semiStratBarrierPayoff_of_pos R_B C_B hlamA hmu k (k + 1), semiStratPayoff_def,
    semiStratServeProb_eq_hitBeforeProb_pos hlamA hmu k,
    semiStratExpectedTime_eq_meanSetHittingTime_div_pos hlamA hmu k]

private lemma hitBeforeProb_barrier_zero_eq_one_sub {lamA mu : ℝ} (hlamA : 0 < lamA)
    (hmu : 0 < mu) {k B : ℕ} (hkB : k ≤ B) (hB : 0 < B) :
    (integerWalk (priorityStepProb lamA mu hlamA hmu)).hitBeforeProb {(B : ℤ)} {0} k =
      1 - (integerWalk (priorityStepProb lamA mu hlamA hmu)).hitBeforeProb {0} {(B : ℤ)} k := by
  have hdisj : Disjoint ({0} : Set ℤ) {(B : ℤ)} := Set.disjoint_singleton.mpr (by omega)
  have hhit : markovChainLaw (Measure.dirac (k : ℤ))
      (integerWalk (priorityStepProb lamA mu hlamA hmu))
      {ω | hittingAfter (fun n ω ↦ ω n) ({0} ∪ {(B : ℤ)}) 0 ω ≠ ⊤} = 1 := by
    rw [← Set.insert_eq]
    exact integerWalk_hittingAfter_pair_ne_top (priorityStepProb_pos hlamA hmu)
      (by omega : (0 : ℤ) < B) (by omega) (by exact_mod_cast hkB)
  linarith [(integerWalk (priorityStepProb lamA mu hlamA hmu)).hitBeforeProb_add_symm_eq_one
    MeasurableSet.of_discrete MeasurableSet.of_discrete hdisj hhit]

/-- **Telescoping barrier increment identity.** For `λ_A > 0`, `μ > 0`, and `0 < k ≤ B`,
increasing the reneging barrier from `B` to `B + 1` adds
`hitBeforeProb {B} {0} k * semiStratPayoff R_B C_B lamA mu B` to the expected payoff. -/
theorem semiStratBarrierPayoff_succ_sub (R_B C_B : ℝ) {lamA mu : ℝ} (hlamA : 0 < lamA)
    (hmu : 0 < mu) {k B : ℕ} (hk0 : 0 < k) (hkB : k ≤ B) :
    semiStratBarrierPayoff R_B C_B lamA mu k (B + 1) -
        semiStratBarrierPayoff R_B C_B lamA mu k B =
      (integerWalk (priorityStepProb lamA mu hlamA hmu)).hitBeforeProb {(B : ℤ)} {0} k *
        semiStratPayoff R_B C_B lamA mu B := by
  have hB : 0 < B := hk0.trans_le hkB
  have hB1 : 0 < B + 1 := Nat.succ_pos B
  have hkB1 : k ≤ B + 1 := hkB.trans (Nat.le_succ B)
  rw [semiStratBarrierPayoff_of_pos R_B C_B hlamA hmu k (B + 1),
    semiStratBarrierPayoff_of_pos R_B C_B hlamA hmu k B,
    hitBeforeProb_barrier_zero_eq_one_sub hlamA hmu hkB hB]
  by_cases hEq : lamA = mu
  · rw [hitBeforeProb_zero_barrier_eq_half hlamA hmu hEq hkB1 hB1,
      hitBeforeProb_zero_barrier_eq_half hlamA hmu hEq hkB hB,
      meanSetHittingTime_zero_barrier_eq_half hlamA hmu hEq hkB1,
      meanSetHittingTime_zero_barrier_eq_half hlamA hmu hEq hkB,
      semiStratPayoff_eq_of_eq R_B C_B hEq B,
      Nat.cast_sub hkB, Nat.cast_sub hkB1, Nat.cast_add, Nat.cast_one]
    have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
    have hB1_ne : (B : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hmu.ne', hB_ne, hB1_ne]; ring
  · rw [hitBeforeProb_zero_barrier_ne_half hlamA hmu hEq hkB1 hB1,
      hitBeforeProb_zero_barrier_ne_half hlamA hmu hEq hkB hB,
      meanSetHittingTime_zero_barrier_ne_half hlamA hmu hEq hkB1 hB1,
      meanSetHittingTime_zero_barrier_ne_half hlamA hmu hEq hkB hB,
      semiStratPayoff_eq_of_ne R_B C_B hEq B]
    set ρ : ℝ := lamA / mu
    have hρ_pos : 0 < ρ := div_pos hlamA hmu
    have hρ_ne : ρ ≠ 1 := fun h ↦ hEq ((div_eq_one_iff_eq hmu.ne').mp h)
    have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ_ne)
    have hdenB : 1 - ρ ^ B ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hρ_ne ((pow_eq_one_iff_of_nonneg hρ_pos.le hB.ne').mp h.symm)
    have hdenB1 : 1 - ρ ^ (B + 1) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hρ_ne ((pow_eq_one_iff_of_nonneg hρ_pos.le hB1.ne').mp h.symm)
    rw [show ρ ^ (B + 1 - k) = ρ ^ (B - k) * ρ by
      rw [show B + 1 - k = (B - k) + 1 by omega, pow_succ]]
    push_cast; field_simp [hmu.ne', h1ρ, hdenB, hdenB1]; rw [pow_succ]; ring

/-- **Global optimality of the semi-strategic equilibrium barrier.** For `R_B ≥ 0`, `C_B > 0`,
`λ_A > 0`, `μ > 0`, and queue position `k ≥ 1`, choosing barrier
`B^* = if k ≤ M_B^{eq} then M_B^{eq} + 1 else k` satisfies `k ≤ B^*`, guarantees nonnegative
expected payoff, and maximizes `semiStratBarrierPayoff R_B C_B lamA mu k B` over all barriers
`B ≥ k`. -/
theorem semiStratBarrierPayoff_optimal {R_B C_B lamA mu : ℝ} (hRB : 0 ≤ R_B) (hC_B : 0 < C_B)
    (hlamA : 0 < lamA) (hmu : 0 < mu) {k : ℕ} (hk : 1 ≤ k) :
    let M := semiStratEquilibriumThreshold R_B C_B lamA mu
    let Bstar := if k ≤ M then M + 1 else k
    k ≤ Bstar ∧
      0 ≤ semiStratBarrierPayoff R_B C_B lamA mu k Bstar ∧
      ∀ B : ℕ, k ≤ B →
        semiStratBarrierPayoff R_B C_B lamA mu k B ≤
          semiStratBarrierPayoff R_B C_B lamA mu k Bstar := by
  dsimp only
  set M := semiStratEquilibriumThreshold R_B C_B lamA mu
  set Bstar := if k ≤ M then M + 1 else k
  have hk_pos : 0 < k := hk
  have hup : ∀ {A B : ℕ}, k ≤ A → A ≤ B → B ≤ M + 1 →
      semiStratBarrierPayoff R_B C_B lamA mu k A ≤
        semiStratBarrierPayoff R_B C_B lamA mu k B := by
    intro A B hkA hAB hBM
    induction B, hAB using Nat.le_induction with
    | base => exact le_rfl
    | succ j hAj ih =>
      have hdiff := semiStratBarrierPayoff_succ_sub R_B C_B hlamA hmu hk_pos (hkA.trans hAj)
      have hprob_nn := (integerWalk (priorityStepProb lamA mu hlamA hmu)).hitBeforeProb_nonneg
        {(j : ℤ)} {0} k
      have hpay_nn := (theoNetBenefitSemiStrat hRB hC_B hlamA hmu j).mpr (by omega)
      exact (ih (by omega)).trans (by linarith [mul_nonneg hprob_nn hpay_nn])
  have hdown : ∀ {A B : ℕ}, M + 1 ≤ A → A ≤ B → k ≤ A →
      semiStratBarrierPayoff R_B C_B lamA mu k B ≤
        semiStratBarrierPayoff R_B C_B lamA mu k A := by
    intro A B hMA hAB hkA
    induction B, hAB using Nat.le_induction with
    | base => exact le_rfl
    | succ j hAj ih =>
      have hdiff := semiStratBarrierPayoff_succ_sub R_B C_B hlamA hmu hk_pos (hkA.trans hAj)
      have hprob_nn := (integerWalk (priorityStepProb lamA mu hlamA hmu)).hitBeforeProb_nonneg
        {(j : ℤ)} {0} k
      have hpay_neg := (theoNetBenefitSemiStrat_neg hRB hC_B hlamA hmu j).mpr (by omega)
      have hstep : semiStratBarrierPayoff R_B C_B lamA mu k (j + 1) ≤
          semiStratBarrierPayoff R_B C_B lamA mu k j := by
        linarith [mul_nonpos_of_nonneg_of_nonpos hprob_nn hpay_neg.le]
      exact hstep.trans ih
  by_cases hkM : k ≤ M
  · dsimp only [Bstar]; rw [ite_eq_left hkM]
    refine ⟨by omega, ?_, fun B hkB ↦ ?_⟩
    · have h0 := hup le_rfl (by omega : k ≤ M + 1) le_rfl
      rwa [semiStratBarrierPayoff_self] at h0
    · rcases le_total B (M + 1) with hle | hge
      · exact hup hkB hle le_rfl
      · exact hdown le_rfl hge (by omega)
  · dsimp only [Bstar]; rw [ite_eq_right hkM]
    exact ⟨le_rfl, (semiStratBarrierPayoff_self R_B C_B lamA mu k).symm.le,
      fun B hkB ↦ hdown (by omega) hkB le_rfl⟩

end EquilibriumAndOptimality

end Papers.arxiv_2502_05906

end
