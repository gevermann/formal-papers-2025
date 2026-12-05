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

public import Papers.arxiv_2502_05906.FullyStrategic

import Mathlib.Algebra.Field.GeomSum

/-!
# Strategic Queues with Priority Classes: Fully-Strategic Regime 1

This module formalizes Regime 1 (`R_B / C_B < E(M_A, 0)`, Theorem `\label{theo:ThresholdFS1}` and
equation `\label{eq:thresholdeqFS1}`) of Section 4 (`\label{se:fully-strategic}`) of Maurizio
D'Andrea and Marco Scarsini, *Strategic Queues with Priority Classes* (`arXiv:2502.05906v2`), in
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2502.05906».fullyStratRealRoot1`, `Papers.«arxiv-2502.05906».fullyStratThreshold1`:
  unique real root and integer threshold in Regime 1.
* `Papers.«arxiv-2502.05906».theoThresholdFS1_unique_real`,
  `Papers.«arxiv-2502.05906».theoThresholdFS1_lt_naor`,
  `Papers.«arxiv-2502.05906».theoThresholdFS1_optimal`: uniqueness, strict bound `< M_A`, and
  global 2D Bellman optimality of barrier `B^* = fullyStratThreshold1 + 2`.

## Source correspondence

`arXiv20250314.tex` (`arXiv:2502.05906v2`, Section 4):
* `\label{theo:ThresholdFS1}`, `\label{eq:thresholdeqFS1}`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2502_05906

/-! ### 3. Regime 1: `R_B / C_B < E(M_A, 0)` (`\label{theo:ThresholdFS1}`) -/

section Regime1

/-- Real threshold root `x^* = γ(λ_A / μ, ·)⁻¹(R_B μ / C_B) - 1` solving
`\label{eq:thresholdeqFS1}` in Regime 1. -/
noncomputable def fullyStratRealRoot1 (R_B C_B lamA mu : ℝ) : ℝ :=
  gammaThreshold (lamA / mu) (R_B * mu / C_B) - 1

/-- Definitional expansion of `fullyStratRealRoot1`. -/
theorem fullyStratRealRoot1_def (R_B C_B lamA mu : ℝ) :
    fullyStratRealRoot1 R_B C_B lamA mu = gammaThreshold (lamA / mu) (R_B * mu / C_B) - 1 := (rfl)

/-- Integer equilibrium threshold `M_B^{FS1} = ⌊x^*⌋` in Regime 1. -/
noncomputable def fullyStratThreshold1 (R_B C_B lamA mu : ℝ) : ℕ :=
  Nat.floor (fullyStratRealRoot1 R_B C_B lamA mu)

/-- Definitional expansion of `fullyStratThreshold1`. -/
theorem fullyStratThreshold1_def (R_B C_B lamA mu : ℝ) :
    fullyStratThreshold1 R_B C_B lamA mu =
      Nat.floor (fullyStratRealRoot1 R_B C_B lamA mu) := (rfl)

/-- Under `0 < C_B ≤ R_B μ` and `0 < λ_A, μ`, `0 ≤ fullyStratRealRoot1`. -/
theorem fullyStratRealRoot1_nonneg {R_B C_B lamA mu : ℝ} (hC_B : 0 < C_B) (hRC : C_B ≤ R_B * mu)
    (hlamA : 0 < lamA) (hmu : 0 < mu) :
    0 ≤ fullyStratRealRoot1 R_B C_B lamA mu := by
  rw [fullyStratRealRoot1_def]
  have h1 := one_le_gammaThreshold_of_one_le (div_pos hlamA hmu) ((one_le_div hC_B).mpr hRC)
  linarith

/-- Relationship `fullyStratThreshold1 + 1 = semiStratEquilibriumThreshold` under
`0 < C_B ≤ R_B μ` and `0 < λ_A, μ`. -/
theorem fullyStratThreshold1_succ_eq {R_B C_B lamA mu : ℝ} (hC_B : 0 < C_B) (hRC : C_B ≤ R_B * mu)
    (hlamA : 0 < lamA) (hmu : 0 < mu) :
    fullyStratThreshold1 R_B C_B lamA mu + 1 = semiStratEquilibriumThreshold R_B C_B lamA mu := by
  set x : ℝ := gammaThreshold (lamA / mu) (R_B * mu / C_B)
  have hx1 : 1 ≤ x :=
    one_le_gammaThreshold_of_one_le (div_pos hlamA hmu) ((one_le_div hC_B).mpr hRC)
  have hx1_nn : 0 ≤ x - 1 := by linarith
  have hfl : (Nat.floor (x - 1) : ℝ) ≤ x - 1 := Nat.floor_le hx1_nn
  have hlt : x - 1 < (Nat.floor (x - 1) : ℝ) + 1 := Nat.lt_floor_add_one (x - 1)
  rw [fullyStratThreshold1_def, fullyStratRealRoot1_def, semiStratEquilibriumThreshold_def,
    semiStratRealThreshold_def]
  symm
  refine (Nat.floor_eq_iff (by linarith)).mpr ⟨?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith

/-- **Unique real solution of `\label{eq:thresholdeqFS1}`.** Under `0 < C_B ≤ R_B μ` and
`0 < λ_A, μ`, there is a unique `x ≥ 0` solving `γ(λ_A / μ, x + 1) = R_B μ / C_B` (shown alongside
the explicit piecewise right-hand side of `\label{eq:thresholdeqFS1}`), namely
`x = fullyStratRealRoot1 R_B C_B lamA mu`. -/
theorem theoThresholdFS1_unique_real {R_B C_B lamA mu : ℝ} (hC_B : 0 < C_B)
    (hRC : C_B ≤ R_B * mu) (hlamA : 0 < lamA) (hmu : 0 < mu) :
    (∃! x : ℝ, 0 ≤ x ∧ gamma (lamA / mu) (x + 1) = R_B * mu / C_B) ∧
      gamma (lamA / mu) (fullyStratRealRoot1 R_B C_B lamA mu + 1) = R_B * mu / C_B ∧
      ∀ x : ℝ, gamma (lamA / mu) (x + 1) =
        if lamA / mu = 1 then (x + 1) * (x + 2) / 2
        else ((x + 1) * (1 - lamA / mu) - (lamA / mu) * (1 - (lamA / mu) ^ (x + 1))) /
          (1 - lamA / mu) ^ 2 := by
  have hρ : 0 < lamA / mu := div_pos hlamA hmu
  have hy : 0 ≤ R_B * mu / C_B := div_nonneg (hC_B.le.trans hRC) hC_B.le
  have hroot : gamma (lamA / mu) (fullyStratRealRoot1 R_B C_B lamA mu + 1) = R_B * mu / C_B := by
    rw [fullyStratRealRoot1_def, sub_add_cancel]
    exact gamma_gammaThreshold hρ hy
  refine ⟨⟨fullyStratRealRoot1 R_B C_B lamA mu,
      ⟨fullyStratRealRoot1_nonneg hC_B hRC hlamA hmu, hroot⟩, fun z ⟨hz0, hgz⟩ ↦ ?_⟩,
    hroot, fun x ↦ ?_⟩
  · have hz1 := (strictMonoOn_gamma hρ).injOn (by linarith : (0 : ℝ) ≤ z + 1)
      (by linarith [fullyStratRealRoot1_nonneg hC_B hRC hlamA hmu] :
        (0 : ℝ) ≤ fullyStratRealRoot1 R_B C_B lamA mu + 1)
      (hgz.trans hroot.symm)
    linarith
  · by_cases h1 : lamA / mu = 1
    · rw [ite_eq_left h1, h1, gamma_one_eq]; ring
    · rw [ite_eq_right h1, gamma_eq_of_ne_one h1]

/-- **Regime 1 threshold comparison (`M_B^{FS1} < M_A`).** Whenever `0 < C_B ≤ R_B μ`,
`0 < λ_A, μ`, and `R_B / C_B < E(M_A, 0)`, the Regime 1 threshold satisfies
`fullyStratThreshold1 < M_A` and `fullyStratThreshold1 + 1 = semiStratEquilibriumThreshold ≤ M_A`.
-/
theorem theoThresholdFS1_lt_naor {M_A : ℕ} {R_B C_B lamA mu : ℝ} (hC_B : 0 < C_B)
    (hRC : C_B ≤ R_B * mu) (hlamA : 0 < lamA) (hmu : 0 < mu)
    (hRegime1 : R_B / C_B < fullyStratNoRenegingTime M_A lamA mu M_A 0) :
    fullyStratThreshold1 R_B C_B lamA mu < M_A ∧
      fullyStratThreshold1 R_B C_B lamA mu + 1 = semiStratEquilibriumThreshold R_B C_B lamA mu ∧
      semiStratEquilibriumThreshold R_B C_B lamA mu ≤ M_A := by
  have hRB : 0 ≤ R_B := by nlinarith
  rw [fullyStratNoRenegingTime_max_zero_eq M_A hlamA hmu] at hRegime1
  have hlt_gam : R_B * mu / C_B < gamma (lamA / mu) (M_A + 1) := by
    have hmul := mul_lt_mul_of_pos_right hRegime1 hmu
    rw [div_mul_cancel₀ _ hmu.ne', div_mul_eq_mul_div, mul_comm R_B mu] at hmul
    simpa only [mul_comm mu R_B] using hmul
  have hbr := (semiStratEquilibriumThreshold_bracket hRB hC_B hlamA hmu).1
  have hlt : gamma (lamA / mu) (semiStratEquilibriumThreshold R_B C_B lamA mu) <
      gamma (lamA / mu) (M_A + 1) := hbr.trans_lt hlt_gam
  have hM_lt : (semiStratEquilibriumThreshold R_B C_B lamA mu : ℝ) < (M_A : ℝ) + 1 := by
    by_contra! hle
    have hle' := (strictMonoOn_gamma (div_pos hlamA hmu)).monotoneOn
      (Nat.cast_nonneg (M_A + 1)) (Nat.cast_nonneg _) (by push_cast; exact hle)
    push_cast at hle'
    linarith
  have hM_le : semiStratEquilibriumThreshold R_B C_B lamA mu ≤ M_A := by
    have : semiStratEquilibriumThreshold R_B C_B lamA mu < M_A + 1 := by exact_mod_cast hM_lt
    omega
  have hsucc := fullyStratThreshold1_succ_eq hC_B hRC hlamA hmu
  exact ⟨by omega, hsucc, hM_le⟩

private lemma one_sub_p_mul_semiStratPayoff_sub (R_B C_B : ℝ) {lamA mu : ℝ}
    (hlamA : 0 < lamA) (hmu : 0 < mu) (m : ℕ) :
    (1 - (priorityStepProb lamA mu hlamA hmu : ℝ)) * semiStratPayoff R_B C_B lamA mu m -
        C_B / (lamA + mu) =
      (mu / (lamA + mu)) *
        (semiStratServeProb lamA mu m / semiStratServeProb lamA mu (m + 1)) *
        semiStratPayoff R_B C_B lamA mu (m + 1) := by
  have hgam : gamma (lamA / mu) ((m + 1 : ℕ) : ℝ) =
      gamma (lamA / mu) m + (semiStratServeProb lamA mu m)⁻¹ := by
    rw [semiStratServeProb_eq_inv_sum hmu.ne' m, one_div, inv_inv,
      gamma_natCast_eq_sum, gamma_natCast_eq_sum]
    set ρ : ℝ := lamA / mu
    rw [Finset.sum_range_succ (f := fun j ↦ ((m + 1 - j : ℕ) : ℝ) * ρ ^ j),
      show m + 1 - m = 1 by omega, Nat.cast_one, one_mul,
      Finset.sum_range_succ (f := fun k ↦ ρ ^ k), ← add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    rw [show m + 1 - j = m - j + 1 by omega, Nat.cast_add, Nat.cast_one]
    ring
  have hp0 := (semiStratServeProb_pos hlamA hmu m).ne'
  have hp1 := (semiStratServeProb_pos hlamA hmu (m + 1)).ne'
  rw [one_sub_priorityStepProb_coe, semiStratPayoff_eq_mul_gamma R_B C_B hlamA hmu m,
    semiStratPayoff_eq_mul_gamma R_B C_B hlamA hmu (m + 1), hgam]
  field_simp [hp0, hp1, hmu.ne', (add_pos hlamA hmu).ne']
  ring

/-- One-step Poisson equation for `semiStratBarrierPayoff` at interior positions `0 < k < Bstar`. -/
theorem semiStratBarrierPayoff_poiss (R_B C_B : ℝ) {lamA mu : ℝ}
    (hlamA : 0 < lamA) (hmu : 0 < mu) {k Bstar : ℕ} (hk : 0 < k) (hkB : k < Bstar) :
    semiStratBarrierPayoff R_B C_B lamA mu k Bstar =
      (priorityStepProb lamA mu hlamA hmu : ℝ) *
          (if Bstar ≤ k + 1 then 0 else semiStratBarrierPayoff R_B C_B lamA mu (k + 1) Bstar) +
        (1 - (priorityStepProb lamA mu hlamA hmu : ℝ)) *
          (if Bstar ≤ k - 1 then 0 else semiStratBarrierPayoff R_B C_B lamA mu (k - 1) Bstar) -
        C_B / (lamA + mu) := by
  set p := priorityStepProb lamA mu hlamA hmu
  set A : Set ℤ := {0}
  set E : Set ℤ := {(Bstar : ℤ)}
  have hk_not : (k : ℤ) ∉ A ∪ E := by
    simp only [A, E, Set.mem_union, Set.mem_singleton_iff]; omega
  have hp_int := (integerWalk p).hitBeforeProb_eq_integral MeasurableSet.of_discrete
    MeasurableSet.of_discrete hk_not
  rw [integerWalk_apply, integral_bernoulliMeasure] at hp_int
  have hmean_ne : ∀ z : ℤ, 0 ≤ z → z ≤ Bstar →
      (integerWalk p).meanSetHittingTime ({0, (Bstar : ℤ)} : Set ℤ) z ≠ ⊤ := fun z hz0 hzB ↦
    integerWalk_meanSetHittingTime_pair_ne_top (by rw [priorityStepProb_coe]; positivity)
      (by omega : (0 : ℤ) < Bstar) hz0 hzB
  have hm_eq :
      ((integerWalk p).meanSetHittingTime ({0, (Bstar : ℤ)} : Set ℤ) k).toReal =
        1 + (p : ℝ) *
            ((integerWalk p).meanSetHittingTime ({0, (Bstar : ℤ)} : Set ℤ) (k + 1)).toReal +
          (1 - (p : ℝ)) *
            ((integerWalk p).meanSetHittingTime ({0, (Bstar : ℤ)} : Set ℤ) (k - 1)).toReal := by
    have h1 := (integerWalk p).meanSetHittingTime_eq_one_add_lintegral
      (A := ({0, (Bstar : ℤ)} : Set ℤ)) MeasurableSet.of_discrete hk_not
    rw [integerWalk_apply, bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable _),
      lintegral_dirac' _ (measurable_of_countable _)] at h1
    simp only [ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal,
      unitInterval.coe_toNNReal, unitInterval.coe_symm_eq] at h1
    have hne1 : (integerWalk p).meanSetHittingTime ({0, (Bstar : ℤ)} : Set ℤ)
        ((k : ℤ) + 1) ≠ ⊤ := hmean_ne _ (by omega) (by omega)
    have hne2 : (integerWalk p).meanSetHittingTime ({0, (Bstar : ℤ)} : Set ℤ)
        ((k : ℤ) - 1) ≠ ⊤ := hmean_ne _ (by omega) (by omega)
    have ht1 : ENNReal.ofReal (p : ℝ) *
        (integerWalk p).meanSetHittingTime ({0, (Bstar : ℤ)} : Set ℤ) ((k : ℤ) + 1) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne1
    have ht2 : ENNReal.ofReal (1 - (p : ℝ)) *
        (integerWalk p).meanSetHittingTime ({0, (Bstar : ℤ)} : Set ℤ) ((k : ℤ) - 1) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne2
    rw [h1, ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.add_ne_top.mpr ⟨ht1, ht2⟩),
      ENNReal.toReal_one, ENNReal.toReal_add ht1 ht2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (unitInterval.nonneg p),
      ENNReal.toReal_ofReal (sub_nonneg.mpr (unitInterval.le_one p))]
    ring
  have hf_succ :
      (if Bstar ≤ k + 1 then (0 : ℝ) else semiStratBarrierPayoff R_B C_B lamA mu (k + 1) Bstar) =
        semiStratBarrierPayoff R_B C_B lamA mu (k + 1) Bstar := by
    split_ifs with h
    · have hEq : k + 1 = Bstar := by omega
      subst hEq; simp [semiStratBarrierPayoff_self]
    · rfl
  have hf_pred :
      (if Bstar ≤ k - 1 then (0 : ℝ) else semiStratBarrierPayoff R_B C_B lamA mu (k - 1) Bstar) =
        semiStratBarrierPayoff R_B C_B lamA mu (k - 1) Bstar :=
    ite_eq_right (by omega)
  rw [hf_succ, hf_pred, semiStratBarrierPayoff_of_pos R_B C_B hlamA hmu k Bstar,
    semiStratBarrierPayoff_of_pos R_B C_B hlamA hmu (k + 1) Bstar,
    semiStratBarrierPayoff_of_pos R_B C_B hlamA hmu (k - 1) Bstar]
  simp only [smul_eq_mul] at hp_int
  have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
  have hcast2 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  rw [hcast1, hcast2, hp_int, hm_eq]
  have hsum_ne : lamA + mu ≠ 0 := (add_pos hlamA hmu).ne'
  field_simp [hsum_ne]
  ring

/-- **Regime 1 global 2D Bellman optimality (`\label{theo:ThresholdFS1}`).** Under
`0 < C_B ≤ R_B μ`, `0 < λ_A, μ`, and `R_B / C_B < E(M_A, 0)`, let
`M_1 = fullyStratThreshold1 R_B C_B lamA mu` and `B^* = M_1 + 2 ≤ M_A + 1`. For any state
`(n_A, n_B)` with `n_A ≤ M_A` and `n_A + n_B + 1 ≤ Hmax`:
- if `n_A + n_B ≤ M_1`, then `B^*` yields nonnegative payoff and maximizes
  `rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu n_A (n_B + 1) B` over ALL barriers
  `n_A + n_B + 1 ≤ B` (including barriers exceeding `M_A + 1`);
- if `M_1 < n_A + n_B`, then every barrier `n_A + n_B + 1 ≤ B` yields payoff `≤ 0` (and strictly
  `< 0` whenever `n_A + n_B + 1 < B`). -/
theorem theoThresholdFS1_optimal {M_A Hmax : ℕ} {R_B C_B lamA mu : ℝ} (hC_B : 0 < C_B)
    (hRC : C_B ≤ R_B * mu) (hlamA : 0 < lamA) (hmu : 0 < mu)
    (hRegime1 : R_B / C_B < fullyStratNoRenegingTime M_A lamA mu M_A 0)
    {nA nB : ℕ} (hnA : nA ≤ M_A) (hnB : nA + nB + 1 ≤ Hmax) :
    let M1 := fullyStratThreshold1 R_B C_B lamA mu
    let Bstar := M1 + 2
    Bstar ≤ M_A + 1 ∧
      (nA + nB ≤ M1 →
        0 ≤ rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA (nB + 1) Bstar ∧
          ∀ B : ℕ, nA + nB + 1 ≤ B →
            rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA (nB + 1) B ≤
              rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA (nB + 1) Bstar) ∧
      (M1 < nA + nB →
        (∀ B : ℕ, nA + nB + 1 ≤ B →
          rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA (nB + 1) B ≤ 0) ∧
        (∀ B : ℕ, nA + nB + 1 < B →
          rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA (nB + 1) B < 0)) := by
  dsimp only
  set M1 := fullyStratThreshold1 R_B C_B lamA mu
  set Bstar := M1 + 2
  have hlt_naor := theoThresholdFS1_lt_naor hC_B hRC hlamA hmu hRegime1
  have hBstar_le : Bstar ≤ M_A + 1 := by omega
  have hRB : 0 ≤ R_B := by nlinarith
  set Meq := semiStratEquilibriumThreshold R_B C_B lamA mu
  have hBstar_eq : Bstar = Meq + 1 := by omega
  set p := priorityStepProb lamA mu hlamA hmu
  set κ := rectangleWalkKernel M_A Hmax p
  let f : ℕ → ℝ := fun k ↦
    if Bstar ≤ k then 0 else semiStratBarrierPayoff R_B C_B lamA mu k Bstar
  let U : Fin (M_A + 1) × Fin (Hmax + 1) → ℝ := fun q ↦ f (q.1.1 + q.2.1)
  have h0_eq : semiStratBarrierPayoff R_B C_B lamA mu 0 Bstar = R_B := by
    rw [semiStratBarrierPayoff_of_pos R_B C_B hlamA hmu 0 Bstar, Nat.cast_zero,
      (integerWalk p).hitBeforeProb_of_mem_left MeasurableSet.of_discrete
        MeasurableSet.of_discrete (Set.mem_singleton 0)
        (by simp only [Set.mem_singleton_iff]; omega),
      (integerWalk p).meanSetHittingTime_eq_zero_of_mem MeasurableSet.of_discrete (by simp)]
    simp
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦ by
    dsimp only [f]
    split_ifs with hk
    · exact le_rfl
    · cases k with
      | zero => simpa only [h0_eq] using hRB
      | succ k' =>
        have hk_ge : 1 ≤ k' + 1 := by omega
        have hopt := semiStratBarrierPayoff_optimal hRB hC_B hlamA hmu hk_ge
        dsimp only at hopt
        rw [ite_eq_left (by omega : k' + 1 ≤ Meq), ← hBstar_eq] at hopt
        exact hopt.2.1
  have hU0 : U (0, 0) = R_B := by
    simp only [U, f, Fin.val_zero, zero_add, ite_eq_right (by omega : ¬ Bstar ≤ 0), h0_eq]
  have hU_sub : ∀ q ∈ rectValidSet M_A Hmax \ {(0, 0)},
      ∑ y : Fin (M_A + 1) × Fin (Hmax + 1), (κ q {y}).toReal * U y - C_B / (lamA + mu) ≤ U q ∧
      (q.1.1 + q.2.1 < Bstar →
        ∑ y : Fin (M_A + 1) × Fin (Hmax + 1), (κ q {y}).toReal * U y - C_B / (lamA + mu) = U q) ∧
      (Bstar ≤ q.1.1 + q.2.1 →
        ∑ y : Fin (M_A + 1) × Fin (Hmax + 1), (κ q {y}).toReal * U y - C_B / (lamA + mu) < U q) :=
    fun q ⟨hqS, hq0⟩ ↦ by
      have hq2_pos : 1 ≤ q.2.1 := (mem_rectValidSet_iff.mp hqS).resolve_left hq0
      set k := q.1.1 + q.2.1
      have hk_pos : 0 < k := by omega
      have hstep_sum :
          ∑ y : Fin (M_A + 1) × Fin (Hmax + 1), (κ q {y}).toReal * U y =
            (p : ℝ) * f (min (q.1.1 + 1) M_A + q.2.1) + (1 - (p : ℝ)) * f (k - 1) := by
        rw [sum_rectWalk_valid p U hqS hq0]
        dsimp only [U, k]
        rcases eq_or_ne q.1.1 0 with hq1 | hq1
        · rw [ite_eq_left hq1, Fin.val_zero, hq1]; simp only [Nat.zero_add]
        · rw [ite_eq_right hq1]; congr 3; omega
      rw [hstep_sum]
      by_cases hkB : k < Bstar
      · have hmin_eq : min (q.1.1 + 1) M_A + q.2.1 = k + 1 := by omega
        have hpoiss := semiStratBarrierPayoff_poiss R_B C_B hlamA hmu hk_pos hkB
        have hU_eq : U q = semiStratBarrierPayoff R_B C_B lamA mu k Bstar := by
          dsimp only [U, f, k]; exact ite_eq_right (by omega)
        rw [hmin_eq, ← hpoiss, ← hU_eq]
        exact ⟨le_rfl, fun _ ↦ rfl, fun h ↦ absurd h (not_le_of_gt hkB)⟩
      · have hk_ge : Bstar ≤ k := not_lt.mp hkB
        have hU_zero : U q = 0 := by dsimp only [U, f, k]; exact ite_eq_left hk_ge
        have hright_zero : f (min (q.1.1 + 1) M_A + q.2.1) = 0 := by
          dsimp only [f]; exact ite_eq_left (by omega)
        rw [hright_zero, mul_zero, zero_add, hU_zero]
        have hstrict : (1 - (p : ℝ)) * f (k - 1) - C_B / (lamA + mu) < 0 := by
          rcases eq_or_lt_of_le hk_ge with hk_eq | hk_gt
          · have hf_val : f (k - 1) = semiStratPayoff R_B C_B lamA mu Meq := by
              dsimp only [f]; rw [show k - 1 = Meq by omega, ite_eq_right (by omega), hBstar_eq,
                semiStratBarrierPayoff_succ_self R_B C_B hlamA hmu Meq]
            rw [hf_val, one_sub_p_mul_semiStratPayoff_sub R_B C_B hlamA hmu Meq]
            have hneg := (theoNetBenefitSemiStrat_neg hRB hC_B hlamA hmu (Meq + 1)).mpr
              (show semiStratEquilibriumThreshold R_B C_B lamA mu < Meq + 1 from Nat.lt_succ_self _)
            have hpref : 0 < (mu / (lamA + mu)) *
                (semiStratServeProb lamA mu Meq / semiStratServeProb lamA mu (Meq + 1)) :=
              mul_pos (div_pos hmu (add_pos hlamA hmu))
                (div_pos (semiStratServeProb_pos hlamA hmu Meq)
                  (semiStratServeProb_pos hlamA hmu (Meq + 1)))
            exact mul_neg_of_pos_of_neg hpref hneg
          · have hf0 : f (k - 1) = 0 := by dsimp only [f]; exact ite_eq_left (by omega)
            rw [hf0, mul_zero, zero_sub]
            exact neg_neg_of_pos (div_pos hC_B (add_pos hlamA hmu))
        exact ⟨hstrict.le, fun h ↦ absurd h (not_lt_of_ge hk_ge), fun _ ↦ hstrict⟩
  let q₀ : Fin (M_A + 1) × Fin (Hmax + 1) := (⟨nA, by omega⟩, ⟨nB + 1, by omega⟩)
  have hq₀S : q₀ ∈ rectValidSet M_A Hmax := mem_rectValidSet_iff.mpr (Or.inr (by dsimp [q₀]; omega))
  have hU_eq_Bstar :
      rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA (nB + 1) Bstar = U q₀ :=
    rect_bellman_eq_of_harmonic hlamA hmu (by omega : 1 ≤ Bstar) hU0
      (fun q ⟨_, hqE⟩ ↦ by dsimp only [U, f]; exact ite_eq_left (mem_rectExitSet_iff.mp hqE))
      (fun q ⟨hqS, hqT⟩ ↦ (hU_sub q ⟨hqS, fun h ↦ hqT (Or.inl h)⟩).2.1
        (by by_contra! hle; exact hqT (Or.inr (mem_rectExitSet_iff.mpr hle))))
      hq₀S
  have hU_le_B : ∀ B : ℕ, nA + nB + 1 ≤ B →
      rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA (nB + 1) B ≤ U q₀ := fun B hB ↦
    rect_bellman_upper_bound hlamA hmu (by omega : 1 ≤ B) hU0.symm.le
      (fun q _ ↦ hf_nn _) (fun q ⟨hqS, hqT⟩ ↦ (hU_sub q ⟨hqS, fun h ↦ hqT (Or.inl h)⟩).1) hq₀S
  refine ⟨hBstar_le, fun hle ↦ ?_, fun hlt ↦ ⟨fun B hB ↦ ?_, fun B hB ↦ ?_⟩⟩
  · rw [hU_eq_Bstar]
    exact ⟨hf_nn _, fun B hB ↦ hU_le_B B hB⟩
  · have hUq0 : U q₀ = 0 := by dsimp only [U, f, q₀]; exact ite_eq_left (by omega)
    exact (hU_le_B B hB).trans hUq0.le
  · have hq₀T :
        q₀ ∉ ({(0, 0)} : Set (Fin (M_A + 1) × Fin (Hmax + 1))) ∪ rectExitSet M_A Hmax B := by
      simp only [Set.mem_union, Set.mem_singleton_iff, mem_rectExitSet_iff, q₀]
      rintro (h0 | hE)
      · have hv := congrArg (fun z : Fin (M_A + 1) × Fin (Hmax + 1) ↦ z.2.1) h0; simp at hv
      · omega
    exact rect_bellman_strict_neg hlamA hmu (by omega : 1 ≤ B) hU0.symm.le
      (fun q _ ↦ hf_nn _) (fun q ⟨hqS, hqT'⟩ ↦ (hU_sub q ⟨hqS, fun h ↦ hqT' (Or.inl h)⟩).1)
      hq₀S hq₀T (by dsimp only [U, f, q₀]; exact ite_eq_left (by omega))
      ((hU_sub q₀ ⟨hq₀S, fun h ↦ hq₀T (Or.inl h)⟩).2.2 (by dsimp [q₀]; omega))

end Regime1

end Papers.arxiv_2502_05906
