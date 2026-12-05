module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Junke Yang, Soren L. Larsen,
   Pamela P. Martinez, Gokce Dayanikli, "Incorporating Authority Perception, Economic Status,
   and Behavioral Response in Infectious Disease Control", arXiv:2512.23188,
   https://arxiv.org/abs/2512.23188. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23188.ExistenceUniqueness
public import Papers.arxiv_2512_23188.SIRDExistence

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Explicit Counterexamples for Compiled-Source Discrepancies in `arXiv:2512.23188`

Constructive and verified counterexamples on the genuine mathematical carriers of `arXiv:2512.23188`
demonstrating that all seven errata identified in `main_arxiv.tex`
fail mathematically under the paper's standing assumptions, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `erratum_si_line481_dR_ne_gamma_R`: refutes `dR/dt = gamma * R` along the uncontrolled SIR
  solution from `calibratedSIRParams`.
* `erratum_si_assu_fbode_barLam_gt_one`: refutes `[0, 1]` admissibility when `barLam > 1` in
  `IsBoundedContinuousPolicy`, pushing follower target socialization and optimal/unclipped
  controls outside `[0, 1]`.
* `erratum_si_the_fbode_sir_alphaS_lt_zero`, `erratum_si_the_fbode_sir_nu_gt_V`,
  `erratum_si_the_fbode_sird_alphaS_lt_zero`, `erratum_si_the_fbode_sird_nu_gt_V`: show unclipped
  control formulas strictly exit `[0, 1]` and `[0, V]` on actual bounded SIR and SIRD FBODE
  equilibrium solutions.
* `erratum_si_line627_step1_forward_ineq_violated`, `erratum_si_line627_calibrated`,
  `erratum_si_line647_wrong_exp_sign`, `erratum_si_line647_calibrated`: refute the wrong-sign
  differential inequality and wrong exponential kernel in the backward Grönwall bound (both
  generically and instantiated on `calibratedSIRParams`).
* `erratum_si_line708_group_total_mismatch`: establishes that the six group counts sum to `5444`
  (matching all printed percentages) rather than `8991`.
* `erratum_si_line914_follower_objective_targets`: shows the SIRD authority-follower running-cost
  objective evaluates to `0` whereas substituting indifferent targets `1` and `xiI` yields `0.16`.
* `erratum_si_line950_terminal_condition_contradiction`: refutes the joint terminal conditions
  `u_T^k(e) = 0` on `{S, I, R}` and `u_T^k(e) = D^k` for all `e` when `deathCost = 80`.

## Source correspondence

* SI Section 1 (`main_arxiv.tex:481`, following `\label{eq:q_matrix_sir_uncontrolled}`):
  `erratum_si_line481_dR_ne_gamma_R`.
* SI Section 2 Assumption `\label{assu:fbode}` (`main_arxiv.tex:502--505`, vs. Model
  `main_arxiv.tex:138, 212`): `erratum_si_assu_fbode_barLam_gt_one`.
* Main text (`main_arxiv.tex:289--310`), SI Section 2 (`\label{the:fbode_sir}`, `\eqref{eq:alphaS}`,
  `\eqref{eq:Nu}`, `main_arxiv.tex:511--514`), and SI Section 6 (`\label{the:fbode_sird}`,
  `\eqref{eq:alphaS_d}`, `\eqref{eq:Nu_d}`, `main_arxiv.tex:924--927`):
  `erratum_si_the_fbode_sir_alphaS_lt_zero`, `erratum_si_the_fbode_sir_nu_gt_V`,
  `erratum_si_the_fbode_sird_alphaS_lt_zero`, `erratum_si_the_fbode_sird_nu_gt_V`.
* SI Section 2 Proof of `\label{the:mfg_nash_existence_uniqueness_SIR}` (Step 1,
  `main_arxiv.tex:627--647`): `erratum_si_line627_step1_forward_ineq_violated`,
  `erratum_si_line627_calibrated`, `erratum_si_line647_wrong_exp_sign`,
  `erratum_si_line647_calibrated`.
* SI Section 4 (`main_arxiv.tex:708` vs. Table `\label{table:groups}`, `main_arxiv.tex:710--728`):
  `erratum_si_line708_group_total_mismatch`.
* SI Section 6 (`main_arxiv.tex:914--915`): `erratum_si_line914_follower_objective_targets`.
* SI Section 6 Theorem `\label{the:fbode_sird}` (`\eqref{eq:FBODE_sird}`, `main_arxiv.tex:950`):
  `erratum_si_line950_terminal_condition_contradiction`.

## Formalization Notes

1. SI Section 1 (`line 481`) prints `dR/dt = \gamma R` instead of `\gamma I`.
2. SI Section 2 (`\label{assu:fbode}`, `lines 502--505`) allows `\bar{\lambda} > 1` in
   `\lambda^{k,e}: [0,T] \to [0, \bar{\lambda}]`, pushing controls outside `[0, 1]`.
3. SI Sections 2 and 6 print unclipped
   control formulas that exit `[0, 1]` and `[0, V]` on bounded equilibrium solutions.
4. SI Section 2 (`lines 627--647`) prints a forward-sign differential inequality and
   negative-exponent Grönwall kernel `exp(A₁ (t - s))` on `t ≤ s`.
5. SI Section 4 (`line 708`) states `8,991` respondents whereas Table `table:groups` sums to
   `5444`.
6. SI Section 6 (`lines 914--915`) prints indifferent targets `1` and `\xi_I` in the follower
   objective.
7. SI Section 6 (`line 950`) prints `u_T^k(e) = 0` on `{\sS,\sI,\sR}` together with unquantified
   `u_T^k(e) = \mathcal{D}^k`.
-/

public section

namespace Papers.arxiv_2512_23188

open Dynamics Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

private lemma contOn_sirCoord {T : ℝ} {f : ℝ → StateVec} (hf : ContinuousOn f (Icc 0 T))
    (e : SIRState) : ContinuousOn (fun s ↦ f s e) (Icc 0 T) :=
  (EuclideanSpace.proj (𝕜 := ℝ) e).continuous.comp_continuousOn hf

private lemma hasDerivAt_sirCoord {f : ℝ → StateVec} {f' : StateVec} {s : ℝ}
    (hd : HasDerivAt f f' s) (e : SIRState) : HasDerivAt (fun r ↦ f r e) (f' e) s :=
  (EuclideanSpace.proj (𝕜 := ℝ) e).hasFDerivAt.comp_hasDerivAt s hd

private lemma hasDerivWithinAt_sirCoord {f : ℝ → StateVec} {f' : StateVec} {S : Set ℝ} {s : ℝ}
    (hd : HasDerivWithinAt f f' S s) (e : SIRState) :
    HasDerivWithinAt (fun r ↦ f r e) (f' e) S s :=
  (EuclideanSpace.proj (𝕜 := ℝ) e).hasFDerivAt.comp_hasDerivWithinAt s hd

private lemma contOn_sirdCoord {T : ℝ} {f : ℝ → SIRDStateVec} (hf : ContinuousOn f (Icc 0 T))
    (e : SIRDState) : ContinuousOn (fun s ↦ f s e) (Icc 0 T) :=
  (EuclideanSpace.proj (𝕜 := ℝ) e).continuous.comp_continuousOn hf

private lemma hasDerivAt_sirdCoord {f : ℝ → SIRDStateVec} {f' : SIRDStateVec} {s : ℝ}
    (hd : HasDerivAt f f' s) (e : SIRDState) : HasDerivAt (fun r ↦ f r e) (f' e) s :=
  (EuclideanSpace.proj (𝕜 := ℝ) e).hasFDerivAt.comp_hasDerivAt s hd

/-! ### 1. Uncontrolled SIR Recovery Rate Counterexample -/

/-- Along the genuine uncontrolled SIR solution `p` from `existsUnique_uncontrolledSIRSol` on
`[0, 1]` with `beta = 0.4`, `gamma = 0.143`, `N = 100`, and `p₀ = (0.99, 0.01, 0)`, the rescaled
recovered count `R t = N * p t .R` satisfies `HasDerivAt R (gamma * I t) t` on `(0, 1)` and
`HasDerivWithinAt R (gamma * I 0) (Icc 0 1) 0` with `R 0 = 0`, `I 0 = 1`, and
`gamma * I 0 = 0.143 ≠ 0 = gamma * R 0`, so the equation `dR/dt = gamma * R` fails at `t = 0` and
on an initial open interval `(0, δ)`. -/
theorem erratum_si_line481_dR_ne_gamma_R :
    let beta : ℝ := 0.4
    let gamma : ℝ := 0.143
    let N : ℝ := 100
    let p₀ := calibratedSIRParams.p0 .LF
    ∃ p : ℝ → StateVec,
      ContinuousOn p (Icc 0 1) ∧ p 0 = p₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, p t ∈ ODE.massSimplex SIRState 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun s ↦ N * p s .S) (-(beta / N) * (N * p t .I) * (N * p t .S)) t ∧
        HasDerivAt (fun s ↦ N * p s .I)
          ((beta / N) * (N * p t .I) * (N * p t .S) - gamma * (N * p t .I)) t ∧
        HasDerivAt (fun s ↦ N * p s .R) (gamma * (N * p t .I)) t) ∧
      HasDerivWithinAt (fun s ↦ N * p s .R) (gamma * (N * p 0 .I)) (Icc 0 1) 0 ∧
      N * p 0 .R = 0 ∧ N * p 0 .I = 1 ∧
      ¬ HasDerivWithinAt (fun s ↦ N * p s .R) (gamma * (N * p 0 .R)) (Icc 0 1) 0 ∧
      ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) δ,
        ¬ HasDerivAt (fun s ↦ N * p s .R) (gamma * (N * p t .R)) t := by
  intro beta gamma N p₀
  have hN : N ≠ 0 := by norm_num
  obtain ⟨p, hp_c, hp0, hp_m, hp_dIcc, hp_dIoo, -⟩ := existsUnique_uncontrolledSIRSol
    (by norm_num : (0 : ℝ) ≤ beta) (by norm_num : (0 : ℝ) ≤ gamma) zero_le_one
    (isAdmissibleParams_calibratedSIRParams.p0_mem .LF)
  have hd0 : HasDerivWithinAt (fun s ↦ N * p s .R) (gamma * (N * p 0 .I)) (Icc 0 1) 0 := by
    have hmul := (hasDerivWithinAt_sirCoord (hp_dIcc 0 ⟨le_rfl, zero_le_one⟩) .R).const_mul N
    rw [uncontrolledSIRDrift_R] at hmul; convert hmul using 1; ring
  have hR0 : N * p 0 .R = 0 := by rw [hp0]; simp [N]
  have hI0 : N * p 0 .I = 1 := by rw [hp0]; simp [N]; norm_num
  have hnot0 : ¬ HasDerivWithinAt (fun s ↦ N * p s .R) (gamma * (N * p 0 .R)) (Icc 0 1) 0 := by
    intro hbad
    have heq := ((uniqueDiffOn_Icc zero_lt_one) 0 ⟨le_rfl, zero_le_one⟩).eq_deriv
      (Icc (0 : ℝ) 1) hbad hd0
    rw [hR0, hI0] at heq; norm_num [gamma] at heq
  have hcont : ContinuousWithinAt (fun t ↦ p t .I - p t .R) (Icc 0 1) 0 :=
    ((contOn_sirCoord hp_c .I).sub (contOn_sirCoord hp_c .R)).continuousWithinAt
      ⟨le_rfl, zero_le_one⟩
  have hpos0 : (0 : ℝ) < p 0 .I - p 0 .R := by rw [hp0]; simp; norm_num
  have hmem := hcont.eventually (Ioi_mem_nhds hpos0)
  rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one, Filter.Eventually,
    mem_nhdsGE_iff_exists_Ico_subset] at hmem
  obtain ⟨δ₀, hδ₀, hlt⟩ := hmem
  refine ⟨p, hp_c, hp0, hp_m, fun t ht ↦ hasDerivAt_rescaledSIR hN (hp_dIoo t ht),
    hd0, hR0, hI0, hnot0, min δ₀ 1, ⟨lt_min hδ₀ zero_lt_one, min_le_right _ _⟩,
    fun t ht hbad ↦ ?_⟩
  have hdiff : (0 : ℝ) < p t .I - p t .R := hlt ⟨ht.1.le, ht.2.trans_le (min_le_left _ _)⟩
  have heq := hbad.unique (hasDerivAt_rescaledSIR hN
    (hp_dIoo t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩)).2.2
  have : gamma * (N * p t .R) < gamma * (N * p t .I) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (sub_pos.mp hdiff) (by norm_num)) (by norm_num)
  linarith

/-! ### 2. Policy Upper-Bound Admissibility Counterexample -/

/-- For any `T ≥ 0` and `barLam > 1`, the constant policy `lam _ _ _ = barLam` satisfies
`IsBoundedContinuousPolicy lam T barLam` yet fails `IsContinuousPolicy lam T`, pushing follower
target socialization `desiredSocialization`, optimal infected and recovered controls `optAlpha` and
`sirdOptAlpha`, and unclipped susceptible controls `unclippedAlphaS` and `sirdUnclippedAlphaS`
outside `[0, 1]`. -/
theorem erratum_si_assu_fbode_barLam_gt_one {T barLam : ℝ} (hT : 0 ≤ T) (hbar : 1 < barLam) :
    let lam : Policy := fun _ _ _ ↦ barLam
    IsBoundedContinuousPolicy lam T barLam ∧
    ¬ IsContinuousPolicy lam T ∧
    desiredSocialization calibratedSIRParams lam .LF .S 0 ∉ Icc (0 : ℝ) 1 ∧
    desiredSocialization calibratedSIRParams lam .LF .I 0 ∉ Icc (0 : ℝ) 1 ∧
    desiredSocialization calibratedSIRParams lam .LF .R 0 ∉ Icc (0 : ℝ) 1 ∧
    (∀ z u, optAlpha calibratedSIRParams lam .LF 0 z u .I ∉ Icc (0 : ℝ) 1 ∧
      optAlpha calibratedSIRParams lam .LF 0 z u .R ∉ Icc (0 : ℝ) 1) ∧
    (∀ z u, sirdOptAlpha calibratedSIRDParams lam .LF 0 z u .I ∉ Icc (0 : ℝ) 1 ∧
      sirdOptAlpha calibratedSIRDParams lam .LF 0 z u .R ∉ Icc (0 : ℝ) 1) ∧
    unclippedAlphaS calibratedSIRParams lam .LF 0 0 0 ∉ Icc (0 : ℝ) 1 ∧
    sirdUnclippedAlphaS calibratedSIRDParams lam .LF 0 0 0 ∉ Icc (0 : ℝ) 1 := by
  intro lam
  have hnot : barLam ∉ Icc (0 : ℝ) 1 := fun hm ↦ hbar.not_ge hm.2
  have hbd : IsBoundedContinuousPolicy lam T barLam :=
    ⟨fun _ _ ↦ continuousOn_const, fun _ _ _ _ ↦ ⟨by linarith, le_rfl⟩⟩
  have hnc : ¬ IsContinuousPolicy lam T := fun hlam ↦
    hnot (hlam.mem_Icc .LF .S (left_mem_Icc.mpr hT))
  have hdes (e : SIRState) : desiredSocialization calibratedSIRParams lam .LF e 0 = barLam :=
    desiredSocialization_follower calibratedSIRParams lam (k := .LF) rfl e 0
  refine ⟨hbd, hnc, ?_, ?_, ?_, fun z u ↦ ⟨?_, ?_⟩, fun z u ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hdes]; exact hnot
  · rw [hdes]; exact hnot
  · rw [hdes]; exact hnot
  · simp only [optAlpha_I, hdes]; exact hnot
  · simp only [optAlpha_R, hdes]; exact hnot
  · simp only [sirdOptAlpha_I, calibratedSIRDParams_base, hdes]; exact hnot
  · simp only [sirdOptAlpha_R, calibratedSIRDParams_base, hdes]; exact hnot
  · simp only [unclippedAlphaS_def, hdes, PiLp.zero_apply, sub_self, mul_zero, zero_div, add_zero]
    exact hnot
  · simp only [sirdUnclippedAlphaS_def, calibratedSIRDParams_base, hdes, PiLp.zero_apply, sub_self,
      mul_zero, zero_div, add_zero]
    exact hnot

/-! ### 3. Shared MVT, Monotonicity, and FBODE Lower-Bound Helpers -/

private lemma sirSweepCoeff_mono_V {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {V₁ V₂ M : ℝ} (hV : V₁ ≤ V₂) :
    sirSweepCoeff P V₁ M ≤ sirSweepCoeff P V₂ M := by
  have hb := (maxBeta_pos hP).le; have hk := maxKappa_nonneg hP
  have hmc := minCostWeight_pos hP; have hcw := (maxCostWeight_pos hP).le
  have hwm := maxWeightMass_nonneg hP
  have hM : 0 ≤ max M 0 + 2 * maxCostWeight P := add_nonneg (le_max_right _ _) (by positivity)
  have hLip : sirHJBDriftLip P V₁ ≤ sirHJBDriftLip P V₂ := by
    rw [sirHJBDriftLip_def, sirHJBDriftLip_def]; gcongr
  rw [sirSweepCoeff_def, sirSweepCoeff_def]; dsimp only
  have hBu : 0 ≤ (max M 0 + 2 * maxCostWeight P) * Real.exp (sirHJBDriftLip P V₁) := by positivity
  have hCu : 0 ≤ 24 * maxBeta P *
      ((max M 0 + 2 * maxCostWeight P) * Real.exp (sirHJBDriftLip P V₁)) *
      maxWeightMass P * Real.exp (sirHJBDriftLip P V₁) := by positivity
  gcongr

private lemma sirShortTimeBound_antitone_V {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {V₁ V₂ : ℝ} (hV₁ : 0 ≤ V₁) (hV : V₁ ≤ V₂) :
    sirShortTimeBound P V₂ ≤ sirShortTimeBound P V₁ := by
  rw [sirShortTimeBound_def, sirShortTimeBound_def, sirSubintervalShortTimeBound_def,
    sirSubintervalShortTimeBound_def]
  have hsc := sirSweepCoeff_mono_V hP (M := 0) hV
  have hnn := sirSweepCoeff_nonneg hP hV₁ 0
  exact min_le_min le_rfl (one_div_le_one_div_of_le (by linarith) (by linarith))

private lemma sirdShortTimeBound_antitone_V {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {V₁ V₂ : ℝ} (hV₁ : 0 ≤ V₁) (hV : V₁ ≤ V₂) :
    sirdShortTimeBound P V₂ ≤ sirdShortTimeBound P V₁ := by
  rw [sirdShortTimeBound_def, sirdShortTimeBound_def, sirdSubintervalShortTimeBound_def,
    sirdSubintervalShortTimeBound_def, sirdSweepCoeff_eq_sirSweepCoeff,
    sirdSweepCoeff_eq_sirSweepCoeff]
  have hsc := sirSweepCoeff_mono_V hP.base_admissible (M := maxDeathCost P) hV
  have hnn := sirdSweepCoeff_nonneg hP hV₁ (maxDeathCost P)
  rw [sirdSweepCoeff_eq_sirSweepCoeff] at hnn
  exact min_le_min le_rfl (one_div_le_one_div_of_le (by linarith) (by linarith))

private lemma mvt_deriv_zero_eq_zero {f : ℝ → ℝ} {b : ℝ} (hc : ContinuousOn f (Icc 0 b))
    (hfb : f b = 0) (hd : ∀ s ∈ Ioo 0 b, HasDerivAt f 0 s) {t : ℝ} (ht : t ∈ Icc 0 b) :
    f t = 0 := by
  by_cases htb : t = b
  · exact htb ▸ hfb
  · have hlt : t < b := lt_of_le_of_ne ht.2 htb
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt
      (hc.mono (Icc_subset_Icc ht.1 le_rfl)) fun s hs ↦ hd s ⟨ht.1.trans_lt hs.1, hs.2⟩
    rw [hfb, zero_sub] at hslope
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]

private lemma mvt_exp_pos_deriv_ge {f g : ℝ → ℝ} {T μ c : ℝ} (hμ : 0 ≤ μ) (hc0 : 0 ≤ c)
    (hc : ContinuousOn f (Icc 0 T)) (hf0 : f 0 = c)
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt f (g s - μ * f s) s ∧ 0 ≤ g s)
    {t : ℝ} (ht : t ∈ Icc 0 T) : c * Real.exp (-μ * T) ≤ f t := by
  by_cases ht0 : t = 0
  · rw [ht0, hf0]; exact mul_le_of_le_one_right hc0 (Real.exp_le_one_iff.mpr (by nlinarith [ht.2]))
  · have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    let G : ℝ → ℝ := fun s ↦ Real.exp (μ * s) * f s
    let G' : ℝ → ℝ := fun s ↦ Real.exp (μ * s) * g s
    have hGc : ContinuousOn G (Icc 0 t) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hc).mono
        (Icc_subset_Icc le_rfl ht.2)
    have hGd : ∀ s ∈ Ioo 0 t, HasDerivAt G (G' s) s := fun s hs ↦ by
      have hexp : HasDerivAt (fun r ↦ Real.exp (μ * r)) (μ * Real.exp (μ * s)) s :=
        ((hasDerivAt_id' s).const_mul μ).exp.congr_deriv (by ring)
      exact (hexp.mul (hd s ⟨hs.1, hs.2.trans_le ht.2⟩).1).congr_deriv (by dsimp only [G']; ring)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope G G' hpos hGc hGd
    have hG'0 : 0 ≤ G' ξ := mul_nonneg (Real.exp_pos _).le
      (hd ξ ⟨hξ.1, hξ.2.trans_le ht.2⟩).2
    have hGt : c ≤ G t := by
      have h0 : 0 ≤ (G t - G 0) / (t - 0) := hslope ▸ hG'0
      have : 0 ≤ G t - G 0 := (div_nonneg_iff.mp h0).elim (·.1) (fun h ↦ absurd h.2 (by linarith))
      have hG0 : G 0 = c := by simp [G, hf0]
      linarith
    have hcancel : Real.exp (-μ * t) * (Real.exp (μ * t) * f t) = f t := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    have hmul := (mul_le_mul_of_nonneg_left hGt (Real.exp_pos (-μ * t)).le).trans_eq hcancel
    have hexp : Real.exp (-μ * T) ≤ Real.exp (-μ * t) := Real.exp_le_exp.mpr (by nlinarith [ht.2])
    exact (mul_le_mul_of_nonneg_left hexp hc0).trans (hmul.trans_eq' (mul_comm _ _))

private lemma mvt_exp_neg_deriv_le {f h : ℝ → ℝ} {b μ c : ℝ} (hμ : 0 ≤ μ) (hc0 : 0 ≤ c)
    (hf_c : ContinuousOn f (Icc 0 b)) (hf_nn : ∀ s ∈ Icc 0 b, 0 ≤ f s)
    (hd : ∀ s ∈ Ioo 0 b, HasDerivAt f (μ * f s - h s) s ∧ c ≤ h s)
    {t : ℝ} (ht : t ∈ Icc 0 b) : c * Real.exp (-μ * b) * (b - t) ≤ f t := by
  by_cases htb : t = b
  · rw [htb, sub_self, mul_zero]; exact hf_nn b ⟨ht.1.trans ht.2, le_rfl⟩
  · have hlt : t < b := lt_of_le_of_ne ht.2 htb
    let G : ℝ → ℝ := fun s ↦ Real.exp (-μ * s) * f s
    let G' : ℝ → ℝ := fun s ↦ Real.exp (-μ * s) * (-h s)
    have hGc : ContinuousOn G (Icc t b) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        hf_c).mono (Icc_subset_Icc ht.1 le_rfl)
    have hGd : ∀ s ∈ Ioo t b, HasDerivAt G (G' s) s := fun s hs ↦ by
      have hexp : HasDerivAt (fun r ↦ Real.exp (-μ * r)) (-μ * Real.exp (-μ * s)) s :=
        ((hasDerivAt_id' s).const_mul (-μ)).exp.congr_deriv (by ring)
      exact (hexp.mul (hd s ⟨ht.1.trans_lt hs.1, hs.2⟩).1).congr_deriv (by dsimp only [G']; ring)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope G G' hlt hGc hGd
    have hξb : ξ ∈ Ioo 0 b := ⟨ht.1.trans_lt hξ.1, hξ.2⟩
    have hexp : Real.exp (-μ * b) ≤ Real.exp (-μ * ξ) := Real.exp_le_exp.mpr (by nlinarith [hξ.2])
    have hG' : G' ξ ≤ -c * Real.exp (-μ * b) := by
      have h1 : Real.exp (-μ * b) * c ≤ Real.exp (-μ * ξ) * h ξ :=
        mul_le_mul hexp (hd ξ hξb).2 hc0 (Real.exp_pos _).le
      dsimp only [G']; linarith
    have hdiff : (G b - G t) / (b - t) ≤ -c * Real.exp (-μ * b) := hslope ▸ hG'
    have hmul := mul_le_mul_of_nonneg_right hdiff (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hmul
    have hGb : 0 ≤ G b := mul_nonneg (Real.exp_pos _).le (hf_nn b ⟨ht.1.trans ht.2, le_rfl⟩)
    have hGt : c * Real.exp (-μ * b) * (b - t) ≤ G t := by linarith
    exact hGt.trans (mul_le_of_le_one_left (hf_nn t ht)
      (Real.exp_le_one_iff.mpr (by nlinarith [ht.1])))

private lemma mvt_deriv_ge_linear {f g : ℝ → ℝ} {T C : ℝ} (hc : ContinuousOn f (Icc 0 T))
    (hfT : f T = 0) (hd : ∀ s ∈ Ioo 0 T, HasDerivAt f (g s) s ∧ -C ≤ g s)
    {t : ℝ} (ht : t ∈ Icc 0 T) : f t ≤ C * (T - t) := by
  by_cases htT : t = T
  · rw [htT, hfT, sub_self, mul_zero]
  · have hlt : t < T := lt_of_le_of_ne ht.2 htT
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f g hlt
      (hc.mono (Icc_subset_Icc ht.1 le_rfl)) fun s hs ↦ (hd s ⟨ht.1.trans_lt hs.1, hs.2⟩).1
    have hle : -C ≤ (f T - f t) / (T - t) := hslope ▸ (hd ξ ⟨ht.1.trans_lt hξ.1, hξ.2⟩).2
    have hmul := mul_le_mul_of_nonneg_right hle (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne'), hfT, zero_sub] at hmul
    linarith

private lemma mvt_deriv_ge_quad {f g : ℝ → ℝ} {T C : ℝ} (hc : ContinuousOn f (Icc 0 T))
    (hfT : f T = 0) (hd : ∀ s ∈ Ioo 0 T, HasDerivAt f (g s) s ∧ -C * (T - s) ≤ g s)
    {t : ℝ} (ht : t ∈ Icc 0 T) : f t ≤ C / 2 * (T - t) ^ 2 := by
  by_cases htT : t = T
  · rw [htT, hfT, sub_self]; norm_num
  · have hlt : t < T := lt_of_le_of_ne ht.2 htT
    let G : ℝ → ℝ := fun s ↦ f s - C / 2 * (T - s) ^ 2
    let G' : ℝ → ℝ := fun s ↦ g s + C * (T - s)
    have hGc : ContinuousOn G (Icc t T) :=
      (hc.mono (Icc_subset_Icc ht.1 le_rfl)).sub
        (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2))
    have hGd : ∀ s ∈ Ioo t T, HasDerivAt G (G' s) s := fun s hs ↦ by
      have hq : HasDerivAt (fun r ↦ C / 2 * (T - r) ^ 2) (-C * (T - s)) s :=
        ((((hasDerivAt_id' s).const_sub T).pow 2).const_mul (C / 2)).congr_deriv (by ring)
      exact ((hd s ⟨ht.1.trans_lt hs.1, hs.2⟩).1.sub hq).congr_deriv (by dsimp only [G']; ring)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope G G' hlt hGc hGd
    have hG' : 0 ≤ (G T - G t) / (T - t) := by
      have hξd := (hd ξ ⟨ht.1.trans_lt hξ.1, hξ.2⟩).2
      rw [← hslope]; dsimp only [G']; linarith
    have hle : 0 ≤ G T - G t :=
      (div_nonneg_iff.mp hG').elim (·.1) (fun h ↦ absurd h.2 (by linarith))
    have hGT : G T = 0 := by simp [G, hfT]
    dsimp only [G] at hle; linarith

private lemma calibrated_z_lb_of_pI {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (hw : P.w .LF .LI = 0.95) (hm : P.m .LI = 953 / 5444) (hxi : P.xiI = 0.97)
    {lam : Policy} {T : ℝ} (hlam : IsContinuousPolicy lam T)
    {pI : PopulationGroup → ℝ} {t : ℝ} (ht : t ∈ Icc 0 T) (hp : ∀ l, 0 ≤ pI l) :
    (0.95 : ℝ) * 0.97 * (953 / 5444) * pI .LI ≤
      ∑ l : PopulationGroup, P.w .LF l * desiredSocialization P lam l .I t * pI l * P.m l := by
  have hterm (l : PopulationGroup) :
      0 ≤ P.w .LF l * desiredSocialization P lam l .I t * pI l * P.m l :=
    mul_nonneg (mul_nonneg (mul_nonneg (hP.w_nonneg .LF l)
      (desiredSocialization_mem_Icc hP hlam l .I ht).1) (hp l)) (hP.m_nonneg l)
  rw [sum_populationGroup]
  have hLI : P.w .LF .LI * desiredSocialization P lam .LI .I t * pI .LI * P.m .LI =
      0.95 * 0.97 * (953 / 5444) * pI .LI := by
    rw [hw, desiredSocialization_indifferent_I P lam rfl, hxi, hm]; ring
  linarith [hterm .LF, hterm .MF, hterm .MI, hterm .HF, hterm .HI]

private lemma sirdAggregateZ_le_one_aux {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} {T : ℝ} (hlam : IsContinuousPolicy lam T)
    {p : PopulationGroup → ℝ → SIRDStateVec} (k : PopulationGroup) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hp : ∀ l, p l t ∈ ODE.massSimplex SIRDState 1) :
    sirdAggregateZ P (fun l s ↦ desiredSocialization P.base lam l .I s) p k t ≤ 1 := by
  rw [sirdAggregateZ_def, ← hP.base_admissible.sum_m_eq_one]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have hd := desiredSocialization_mem_Icc hP.base_admissible hlam l .I ht
  have hw :=
    (mul_le_mul (hP.base_admissible.w_le_one k l) hd.2 hd.1 zero_le_one).trans_eq (mul_one _)
  have hwp := (mul_le_mul hw (ODE.coord_le_of_mem_massSimplex (hp l) .I) ((hp l).1 .I)
    zero_le_one).trans_eq (mul_one _)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hwp (hP.base_admissible.m_nonneg l)

private lemma isAdmissibleParams_zeroEta :
    IsAdmissibleParams { calibratedSIRParams with eta := fun _ ↦ 0 } := by
  have h := (isAdmissibleParams_def _).mp isAdmissibleParams_calibratedSIRParams
  exact (isAdmissibleParams_def _).mpr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    fun _ ↦ le_rfl, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma isAdmissibleSIRDParams_zeroEta :
    IsAdmissibleSIRDParams
      { calibratedSIRDParams with base := { calibratedSIRParams with eta := fun _ ↦ 0 } } :=
  (isAdmissibleSIRDParams_iff _).mpr
    ⟨isAdmissibleParams_zeroEta, isAdmissibleSIRDParams_calibratedSIRDParams.rho_mem,
      isAdmissibleSIRDParams_calibratedSIRDParams.deathCost_nonneg,
      isAdmissibleSIRDParams_calibratedSIRDParams.p0SIRD_mem⟩

private lemma sir_stay_in_S_flow {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (k : PopulationGroup) {T : ℝ} (hT : 0 ≤ T) {z : ℝ → ℝ} (hzc : ContinuousOn z (Icc 0 T))
    (hznn : ∀ s ∈ Icc 0 T, 0 ≤ z s) :
    ∀ s ∈ Icc 0 T, agentStateFlowFrom P k T z (fun _ ↦ 0) (fun _ ↦ 0) 0 .S s =
      sirBasisVec .S := by
  let zP : ℝ → ℝ := fun r ↦ z (projIcc 0 T hT r)
  have hzP : Continuous zP :=
    hzc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun r ↦ (projIcc 0 T hT r).2
  have hgen : Matrix.IsLocallyIntegrableGenerator
      (controlledSIRGeneratorPath P k T z (fun _ ↦ 0) (fun _ ↦ 0)) := by
    have heq : controlledSIRGeneratorPath P k T z (fun _ ↦ 0) (fun _ ↦ 0) =
        controlledSIRGeneratorPath P k T zP (fun _ ↦ 0) (fun _ ↦ 0) := by
      ext t e e'; by_cases ht : t ∈ Icc 0 T
      · simp only [controlledSIRGeneratorPath_of_mem _ _ _ _ _ _ ht, zP, projIcc_of_mem hT ht]
      · simp only [controlledSIRGeneratorPath_of_notMem _ _ _ _ _ _ ht]
    rw [heq]
    refine isLocallyIntegrableGenerator_controlledSIRGeneratorPath hP k hzP.measurable
      hzP.continuousOn.integrableOn_Icc (fun r hr ↦ ?_)
      ⟨fun _ ↦ measurable_const, fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩, measurable_const,
        fun _ _ ↦ le_rfl, integrableOn_const (C := 0 ^ 2) (hs := measure_Icc_lt_top.ne)⟩
    simpa only [zP, projIcc_of_mem hT hr] using hznn r hr
  intro s hs
  have hint0 : (∫ r in (0 : ℝ)..s, ∑ j ∈ Finset.univ.erase SIRState.S,
      controlledSIRGeneratorPath P k T z (fun _ ↦ 0) (fun _ ↦ 0) r .S j) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r hr ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le hs.1] at hr
    rw [controlledSIRGeneratorPath_of_mem _ _ _ _ _ _ ⟨hr.1, hr.2.trans hs.2⟩]
    exact Finset.sum_eq_zero fun j hj ↦ by
      cases j with
      | S => exact absurd rfl (Finset.mem_erase.mp hj).1
      | I => simp | R => simp
  have hdiag := Matrix.markovEvolution_diag_ge_exp hgen le_rfl hs.1 .S
  rw [hint0, neg_zero, Real.exp_zero, ← agentStateFlowFrom_apply] at hdiag
  have hm := agentStateFlowFrom_mem_massSimplex hgen le_rfl hs.1 .S
  have hsum := hm.2; rw [sum_SIRState] at hsum
  have hI0 : agentStateFlowFrom P k T z (fun _ ↦ 0) (fun _ ↦ 0) 0 .S s .I = 0 := by
    linarith [hm.1 .I, hm.1 .R]
  have hR0 : agentStateFlowFrom P k T z (fun _ ↦ 0) (fun _ ↦ 0) 0 .S s .R = 0 := by
    linarith [hm.1 .I, hm.1 .R]
  have hS1 : agentStateFlowFrom P k T z (fun _ ↦ 0) (fun _ ↦ 0) 0 .S s .S = 1 := by linarith
  ext e; cases e <;> simp only [sirBasisVec_apply]
  · exact hS1
  · exact hI0
  · exact hR0

private lemma zero_ctrl_expectedCostFrom_S_eq_zero {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {T : ℝ} (hT : 0 ≤ T) {lam : Policy} (k : PopulationGroup) (hk : k.authority = .follower)
    (hlam0 : ∀ s ∈ Icc 0 T, lam k .S s = 0) {z : ℝ → ℝ} (hzc : ContinuousOn z (Icc 0 T))
    (hznn : ∀ s ∈ Icc 0 T, 0 ≤ z s) :
    expectedCostFrom P lam k T z (fun _ _ ↦ 0) (fun _ ↦ 0) 0 .S = 0 := by
  rw [expectedCostFrom_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
    intervalIntegral.integral_zero]
  rw [uIcc_of_le hT] at hs
  rw [sir_stay_in_S_flow hP k hT hzc hznn s hs]
  simp [sirBasisVec_apply, desiredSocialization_follower P lam hk, hlam0 s hs]

private lemma sird_stay_in_S_flow {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (k : PopulationGroup) {T : ℝ} (hT : 0 ≤ T) {z : ℝ → ℝ} (hzc : ContinuousOn z (Icc 0 T))
    (hznn : ∀ s ∈ Icc 0 T, 0 ≤ z s) :
    ∀ s ∈ Icc 0 T, sirdStateFlowFrom P k T z (fun _ ↦ 0) (fun _ ↦ 0) 0 .S s =
      sirdBasisVec .S := by
  let zP : ℝ → ℝ := fun r ↦ z (projIcc 0 T hT r)
  have hzP : Continuous zP :=
    hzc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun r ↦ (projIcc 0 T hT r).2
  have hgen : Matrix.IsLocallyIntegrableGenerator
      (controlledSIRDGeneratorPath P k T z (fun _ ↦ 0) (fun _ ↦ 0)) := by
    have heq : controlledSIRDGeneratorPath P k T z (fun _ ↦ 0) (fun _ ↦ 0) =
        controlledSIRDGeneratorPath P k T zP (fun _ ↦ 0) (fun _ ↦ 0) := by
      ext t e e'; by_cases ht : t ∈ Icc 0 T
      · simp only [controlledSIRDGeneratorPath_of_mem _ _ _ _ _ _ ht, zP, projIcc_of_mem hT ht]
      · simp only [controlledSIRDGeneratorPath_of_notMem _ _ _ _ _ _ ht]
    rw [heq]
    refine isLocallyIntegrableGenerator_controlledSIRDGeneratorPath hP k hzP.measurable
      hzP.continuousOn.integrableOn_Icc (fun r hr ↦ ?_)
      ⟨fun _ ↦ measurable_const, fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩, measurable_const,
        fun _ _ ↦ le_rfl, integrableOn_const (C := 0 ^ 2) (hs := measure_Icc_lt_top.ne)⟩
    simpa only [zP, projIcc_of_mem hT hr] using hznn r hr
  intro s hs
  have hint0 : (∫ r in (0 : ℝ)..s, ∑ j ∈ Finset.univ.erase SIRDState.S,
      controlledSIRDGeneratorPath P k T z (fun _ ↦ 0) (fun _ ↦ 0) r .S j) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r hr ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le hs.1] at hr
    rw [controlledSIRDGeneratorPath_of_mem _ _ _ _ _ _ ⟨hr.1, hr.2.trans hs.2⟩]
    exact Finset.sum_eq_zero fun j hj ↦ by
      cases j with
      | S => exact absurd rfl (Finset.mem_erase.mp hj).1
      | I => simp | R => simp | D => simp
  have hdiag := Matrix.markovEvolution_diag_ge_exp hgen le_rfl hs.1 .S
  rw [hint0, neg_zero, Real.exp_zero, ← sirdStateFlowFrom_apply] at hdiag
  have hm := sirdStateFlowFrom_mem_massSimplex hgen le_rfl hs.1 .S
  have hsum := hm.2; rw [sum_SIRDState] at hsum
  have hI0 : sirdStateFlowFrom P k T z (fun _ ↦ 0) (fun _ ↦ 0) 0 .S s .I = 0 := by
    linarith [hm.1 .I, hm.1 .R, hm.1 .D]
  have hR0 : sirdStateFlowFrom P k T z (fun _ ↦ 0) (fun _ ↦ 0) 0 .S s .R = 0 := by
    linarith [hm.1 .I, hm.1 .R, hm.1 .D]
  have hD0 : sirdStateFlowFrom P k T z (fun _ ↦ 0) (fun _ ↦ 0) 0 .S s .D = 0 := by
    linarith [hm.1 .I, hm.1 .R, hm.1 .D]
  have hS1 : sirdStateFlowFrom P k T z (fun _ ↦ 0) (fun _ ↦ 0) 0 .S s .S = 1 := by linarith
  ext e; cases e <;> simp only [sirdBasisVec_apply]
  · exact hS1
  · exact hI0
  · exact hR0
  · exact hD0

private lemma zero_ctrl_sirdExpectedCostFrom_S_eq_zero {P : SIRDParams}
    (hP : IsAdmissibleSIRDParams P) {T : ℝ} (hT : 0 ≤ T) {lam : Policy} (k : PopulationGroup)
    (hk : k.authority = .follower) (hlam0 : ∀ s ∈ Icc 0 T, lam k .S s = 0) {z : ℝ → ℝ}
    (hzc : ContinuousOn z (Icc 0 T)) (hznn : ∀ s ∈ Icc 0 T, 0 ≤ z s) :
    sirdExpectedCostFrom P lam k T z (fun _ _ ↦ 0) (fun _ ↦ 0) 0 .S = 0 := by
  rw [sirdExpectedCostFrom_def,
    intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
    intervalIntegral.integral_zero, sird_stay_in_S_flow hP k hT hzc hznn T (right_mem_Icc.mpr hT)]
  · simp [sirdBasisVec_apply]
  · rw [uIcc_of_le hT] at hs; rw [sird_stay_in_S_flow hP k hT hzc hznn s hs]
    simp [sirdBasisVec_apply, desiredSocialization_follower P.base lam hk, hlam0 s hs]

/-! ### 4. Unclipped Control Boundary Exits -/

/-- Under `calibratedSIRParams` and the continuous lockdown policy `lam = 0`, the unique genuine
bounded SIR FBODE equilibrium solution `(p, u, z)` on `[0, T]`
(`T = sirShortTimeBound P 1 / 2 > 0`, `V = 1`) satisfies
`unclippedAlphaS P lam .LF 0 (z .LF 0) (u .LF 0) < 0` at `t = 0`, strictly exiting `[0, 1]` and
differing from the projected optimal control `optAlphaS`. -/
theorem erratum_si_the_fbode_sir_alphaS_lt_zero :
    let P := calibratedSIRParams
    let lam : Policy := fun _ _ _ ↦ 0
    let T := sirShortTimeBound P 1 / 2
    0 < T ∧ IsAdmissibleParams P ∧ IsContinuousPolicy lam T ∧
    ∃ (p u : PopulationGroup → ℝ → StateVec) (z : PopulationGroup → ℝ → ℝ),
      IsBoundedSIRFBODESolution P lam T 1 zero_le_one p u z ∧
      unclippedAlphaS P lam .LF 0 (z .LF 0) (u .LF 0) < 0 ∧
      unclippedAlphaS P lam .LF 0 (z .LF 0) (u .LF 0) ∉ Icc (0 : ℝ) 1 ∧
      unclippedAlphaS P lam .LF 0 (z .LF 0) (u .LF 0) ≠
        optAlphaS P lam .LF 0 (z .LF 0) (u .LF 0) := by
  intro P lam T
  have hP := isAdmissibleParams_calibratedSIRParams
  have hb := sirShortTimeBound_pos hP zero_le_one
  have hT : 0 < T := half_pos hb
  have hlam : IsContinuousPolicy lam T := ⟨fun _ _ ↦ continuousOn_const, fun _ _ _ _ ↦ ⟨le_rfl,
    zero_le_one⟩⟩
  obtain ⟨p, u, z, hsol, hu_bnd, _⟩ :=
    existsUnique_boundedSIRFBODESolution hP zero_le_one hT.le (half_lt_self hb) hlam
  have hsol' := hsol; rw [isBoundedSIRFBODESolution_iff] at hsol'
  rcases hsol' with ⟨hp_c, hu_c, hp0, huT, hp_m, _, hu_d, hz_eq⟩
  have hzc : ContinuousOn (z .LF) (Icc 0 T) :=
    (continuousOn_aggregateInfectedSocialization P .LF
      (fun l ↦ continuousOn_desiredSocialization (P := P) hlam l .I) hp_c).congr (hz_eq .LF)
  have hznn : ∀ s ∈ Icc 0 T, 0 ≤ z .LF s := fun s hs ↦ hz_eq .LF s hs ▸
    aggregateInfectedSocialization_nonneg hP (fun l ↦ (desiredSocialization_mem_Icc hP hlam l .I
      hs).1) fun l ↦ (hp_m l s hs).1 .I
  have hu0S : u .LF 0 .S = 0 := by
    have hval := (sirFBODE_bounded_verification hP hT.le zero_le_one hlam hsol).2.1 .LF 0
      (left_mem_Icc.mpr hT.le) .S
    have hbdd :=
      bddBelow_boundedValueFun_image hP lam .LF hT.le 1 hzc hznn le_rfl hT.le .S
    have hle : boundedValueFun P lam .LF T 1 (z .LF) 0 .S ≤
        expectedCostFrom P lam .LF T (z .LF) (fun _ _ ↦ 0) (fun _ ↦ 0) 0 .S := by
      rw [boundedValueFun_def, ← costImage_def]
      refine csInf_le hbdd ?_
      rw [costImage_def]
      exact ⟨(fun _ _ ↦ 0, fun _ ↦ 0), ⟨fun _ ↦ measurable_const, fun _ _ _ ↦ ⟨le_rfl,
        zero_le_one⟩, measurable_const, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩, rfl⟩
    rw [hval, zero_ctrl_expectedCostFrom_S_eq_zero hP hT.le .LF rfl (fun _ _ ↦ rfl) hzc hznn]
      at hle
    exact le_antisymm hle (hu_bnd .LF 0 (left_mem_Icc.mpr hT.le) .S).1
  have hu0I : P.cI .LF * Real.exp (-P.gamma .LF * T) * T ≤ u .LF 0 .I := by
    have hge := mvt_exp_neg_deriv_le (b := T) (μ := P.gamma .LF) (c := P.cI .LF)
      (h := fun s ↦ P.gamma .LF * u .LF s .I -
        sirHJBDriftBounded P lam .LF zero_le_one s (z .LF s) (u .LF s) .I)
      (hP.gamma_nonneg .LF) (hP.cI_nonneg .LF) (contOn_sirCoord (hu_c .LF) .I)
      (fun s hs ↦ (hu_bnd .LF s hs .I).1) (fun s hs ↦ ?_) (left_mem_Icc.mpr hT.le)
    · simpa only [sub_zero] using hge
    · refine ⟨(hasDerivAt_sirCoord (hu_d .LF s hs) .I).congr_deriv (by ring), ?_⟩
      rw [sirHJBDriftBounded_I]
      linarith [mul_nonneg (hP.gamma_nonneg .LF) (hu_bnd .LF s (Ioo_subset_Icc_self hs) .R).1]
  have hu0I_pos : 0 < u .LF 0 .I := by
    have hci : (0 : ℝ) < P.cI .LF := by simp [P]; norm_num
    exact lt_of_lt_of_le (mul_pos (mul_pos hci (Real.exp_pos _)) hT) hu0I
  have hz0_pos : 0 < z .LF 0 := by
    have h0 := hz_eq .LF 0 (left_mem_Icc.mpr hT.le)
    rw [aggregateInfectedSocialization_def] at h0
    have hlb := calibrated_z_lb_of_pI hP (by simp) (by simp) (by simp) hlam
      (left_mem_Icc.mpr hT.le) fun l ↦ (hp_m l 0 (left_mem_Icc.mpr hT.le)).1 .I
    rw [← h0, hp0 .LI] at hlb
    have hpLI : P.p0 .LI .I = 0.01 := by simp [P]
    rw [hpLI] at hlb
    linarith
  have hneg : unclippedAlphaS P lam .LF 0 (z .LF 0) (u .LF 0) < 0 := by
    rw [unclippedAlphaS_def, desiredSocialization_follower P lam rfl, hu0S, zero_sub, zero_add]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (hP.beta_pos .LF) hz0_pos)
      (neg_lt_zero.mpr hu0I_pos)) (mul_pos zero_lt_two (hP.cLam_pos .LF))
  have hopt_nn := (optAlphaS_mem_Icc P lam .LF 0 (z .LF 0) (u .LF 0)).1
  exact ⟨hT, hP, hlam, p, u, z, hsol, hneg, fun hm ↦ hneg.not_ge hm.1, fun heq ↦ by linarith⟩

/-- Under zero-waning admissible calibrated parameters
(`P = { calibratedSIRParams with eta := fun _ ↦ 0 }`) and the constant maximal policy `lam = 1`,
there exist `T > 0`, `V ∈ (0, 1]`, and a unique genuine bounded SIR FBODE solution `(p, u, z)` on
`[0, T]` such that `V < unclippedNu P .LF (u .LF 0)` at `t = 0`, strictly exiting `[0, V]` and
differing from the projected optimal control `optNuBounded`. -/
theorem erratum_si_the_fbode_sir_nu_gt_V :
    let P := { calibratedSIRParams with eta := fun _ ↦ 0 }
    let lam : Policy := fun _ _ _ ↦ 1
    let T := sirShortTimeBound P 1 / 2
    0 < T ∧ IsAdmissibleParams P ∧ IsContinuousPolicy lam T ∧
    ∃ (V : ℝ) (hV : 0 ≤ V), 0 < V ∧ V ≤ 1 ∧
    ∃ (p u : PopulationGroup → ℝ → StateVec) (z : PopulationGroup → ℝ → ℝ),
      IsBoundedSIRFBODESolution P lam T V hV p u z ∧
      V < unclippedNu P .LF (u .LF 0) ∧
      unclippedNu P .LF (u .LF 0) ∉ Icc (0 : ℝ) V ∧
      unclippedNu P .LF (u .LF 0) ≠ optNuBounded P .LF hV (u .LF 0) := by
  intro P lam T
  have hP := isAdmissibleParams_zeroEta
  have hb := sirShortTimeBound_pos hP zero_le_one
  have hT : 0 < T := half_pos hb
  have hlam : IsContinuousPolicy lam T := ⟨fun _ _ ↦ continuousOn_const, fun _ _ _ _ ↦ ⟨zero_le_one,
    le_rfl⟩⟩
  let Z_min : ℝ := (0.95 : ℝ) * 0.97 * (953 / 5444) * (0.01 * Real.exp (-0.143 * T))
  let uI_min : ℝ := (1.05 : ℝ) * Real.exp (-0.143 * T) * (T / 2)
  let c0 : ℝ := min (1 / 4 : ℝ) (0.5 * 0.4 * Z_min * uI_min)
  let muS : ℝ := maxBeta P + maxKappa P * 1
  let delta : ℝ := c0 * Real.exp (-muS * (T / 2)) * (T / 2)
  have hZ_min : 0 < Z_min := by dsimp only [Z_min]; positivity
  have huI_min : 0 < uI_min := by dsimp only [uI_min]; positivity
  have hc0 : 0 < c0 := lt_min (by norm_num) (by positivity)
  have hmuS : 0 ≤ muS :=
    add_nonneg (maxBeta_pos hP).le (mul_nonneg (maxKappa_nonneg hP) zero_le_one)
  have hdelta : 0 < delta := by dsimp only [delta]; positivity
  let V : ℝ := min 1 (P.kappa .LF * delta / (4 * P.cNu .LF))
  have hkappa_pos : 0 < P.kappa .LF := by
    rw [show P.kappa .LF = 0.03 from calibratedSIRParams_kappa .LF]; norm_num
  have hV_pos : 0 < V := lt_min zero_lt_one (div_pos (mul_pos hkappa_pos hdelta)
    (mul_pos (by norm_num) (hP.cNu_pos .LF)))
  have hV1 : V ≤ 1 := min_le_left _ _
  have hTV : T < sirShortTimeBound P V :=
    (half_lt_self hb).trans_le (sirShortTimeBound_antitone_V hP hV_pos.le hV1)
  obtain ⟨p, u, z, hsol, hu_bnd, _⟩ :=
    existsUnique_boundedSIRFBODESolution hP hV_pos.le hT.le hTV hlam
  have hsol' := hsol; rw [isBoundedSIRFBODESolution_iff] at hsol'
  rcases hsol' with ⟨hp_c, hu_c, hp0, huT, hp_m, hp_d, hu_d, hz_eq⟩
  have hu0R : u .LF 0 .R = 0 := mvt_deriv_zero_eq_zero (contOn_sirCoord (hu_c .LF) .R)
    (by simp [huT .LF]) (fun s hs ↦ by
      have hd := hasDerivAt_sirCoord (hu_d .LF s hs) .R
      rw [sirHJBDriftBounded_R] at hd; simpa using hd) (left_mem_Icc.mpr hT.le)
  have hz_nn (l : PopulationGroup) {s : ℝ} (hs : s ∈ Icc 0 T) : 0 ≤ z l s := hz_eq l s hs ▸
    aggregateInfectedSocialization_nonneg hP (fun j ↦ (desiredSocialization_mem_Icc hP hlam j .I
      hs).1) fun j ↦ (hp_m j s hs).1 .I
  have hz_le (l : PopulationGroup) {s : ℝ} (hs : s ∈ Icc 0 T) : z l s ≤ 1 := hz_eq l s hs ▸
    aggregateInfectedSocialization_le_one hP (fun j ↦ desiredSocialization_mem_Icc hP hlam j .I hs)
      fun j ↦ hp_m j s hs
  have hpLI : ∀ s ∈ Icc 0 T, 0.01 * Real.exp (-0.143 * T) ≤ p .LI s .I := fun s hs ↦
    mvt_exp_pos_deriv_ge (T := T) (μ := 0.143) (c := 0.01)
      (g := fun r ↦ P.beta .LI * optAlphaS P lam .LI r (z .LI r) (u .LI r) *
        z .LI r * p .LI r .S)
      (by norm_num) (by norm_num)
      (contOn_sirCoord (hp_c .LI) .I)
      (by rw [hp0 .LI]; exact calibratedSIRParams_p0_I .LI) (fun r hr ↦ by
        have hd := hasDerivAt_sirCoord (hp_d .LI r hr) .I
        rw [controlledSIRDrift_I,
          show P.gamma .LI = 0.143 from calibratedSIRParams_gamma .LI] at hd
        have hr0 := Ioo_subset_Icc_self hr
        refine ⟨hd, mul_nonneg (mul_nonneg (mul_nonneg (hP.beta_nonneg .LI)
          (optAlphaS_mem_Icc _ _ _ _ _ _).1) (hz_nn .LI hr0)) ((hp_m .LI r hr0).1 .S)⟩) hs
  have hzLF_lb : ∀ s ∈ Icc 0 T, Z_min ≤ z .LF s := fun s hs ↦ by
    have h0 := hz_eq .LF s hs
    rw [aggregateInfectedSocialization_def] at h0
    have hlb := calibrated_z_lb_of_pI hP (by simp) (by simp) (by simp) hlam hs
      fun l ↦ (hp_m l s hs).1 .I
    rw [← h0] at hlb
    exact (mul_le_mul_of_nonneg_left (hpLI s hs) (by norm_num)).trans hlb
  have huI_lb : ∀ s ∈ Icc 0 (T / 2), uI_min ≤ u .LF s .I := fun s hs ↦ by
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans (half_le_self hT.le)⟩
    have hge := mvt_exp_neg_deriv_le (b := T) (μ := 0.143) (c := 1.05)
      (h := fun r ↦ 0.143 * u .LF r .I -
        sirHJBDriftBounded P lam .LF hV_pos.le r (z .LF r) (u .LF r) .I)
      (by norm_num) (by norm_num)
      (contOn_sirCoord (hu_c .LF) .I) (fun r hr ↦ (hu_bnd .LF r hr .I).1) (fun r hr ↦ by
        refine ⟨(hasDerivAt_sirCoord (hu_d .LF r hr) .I).congr_deriv (by ring), ?_⟩
        rw [sirHJBDriftBounded_I,
          show P.gamma .LF = 0.143 from calibratedSIRParams_gamma .LF,
          show P.cI .LF = 1.05 from calibratedSIRParams_cI_LF]
        linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.143)
          (hu_bnd .LF r (Ioo_subset_Icc_self hr) .R).1]) hsT
    exact (mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity)).trans hge
  have hu0S : delta ≤ u .LF 0 .S := by
    simpa only [sub_zero] using mvt_exp_neg_deriv_le (b := T / 2) (μ := muS) (c := c0)
      (h := fun s ↦ muS * u .LF s .S -
        sirHJBDriftBounded P lam .LF hV_pos.le s (z .LF s) (u .LF s) .S)
      hmuS hc0.le
      ((contOn_sirCoord (hu_c .LF) .S).mono (Icc_subset_Icc_right (half_le_self hT.le)))
      (fun s hs ↦ (hu_bnd .LF s ⟨hs.1, hs.2.trans (half_le_self hT.le)⟩ .S).1)
      (fun s hs ↦ by
        have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le (half_le_self hT.le)⟩
        have hsI : s ∈ Icc 0 T := Ioo_subset_Icc_self hsT
        have hsH : s ∈ Icc 0 (T / 2) := Ioo_subset_Icc_self hs
        have hd := hasDerivAt_sirCoord (hu_d .LF s hsT) .S
        set a := optAlphaS P lam .LF s (z .LF s) (u .LF s)
        set nu := optNuBounded P .LF hV_pos.le (u .LF s)
        have ha := optAlphaS_mem_Icc P lam .LF s (z .LF s) (u .LF s)
        have hnu := optNuBounded_mem_Icc P .LF hV_pos.le (u .LF s)
        have hz0 := hz_nn .LF hsI; have hz1 := hz_le .LF hsI
        have hrate : P.beta .LF * a * z .LF s + P.kappa .LF * nu ≤ muS := by
          have h1 : P.beta .LF * a * z .LF s ≤ maxBeta P :=
            (mul_le_of_le_one_right (mul_nonneg (hP.beta_nonneg .LF) ha.1) hz1).trans
              ((mul_le_of_le_one_right (hP.beta_nonneg .LF) ha.2).trans (le_maxBeta P .LF))
          have h2 : P.kappa .LF * nu ≤ maxKappa P * 1 :=
            mul_le_mul (le_maxKappa P .LF) (hnu.2.trans hV1) hnu.1 (maxKappa_nonneg hP)
          exact add_le_add h1 h2
        have hsub := mul_le_mul_of_nonneg_right (sub_nonneg.mpr hrate) (hu_bnd .LF s hsI .S).1
        have hcL : P.cLam .LF = 1 := calibratedSIRParams_cLam .LF
        have hbet : P.beta .LF = 0.4 := calibratedSIRParams_beta_LF
        have hc_term : c0 ≤ P.cLam .LF * (lam .LF .S s - a) ^ 2 +
            P.beta .LF * a * z .LF s * u .LF s .I := by
          rw [hcL, hbet, show lam .LF .S s = 1 from rfl, one_mul]
          rcases le_total a (1 / 2) with ha_le | ha_ge
          · have hsq : (1 / 4 : ℝ) ≤ (1 - a) ^ 2 := by nlinarith
            exact (min_le_left _ _).trans (le_add_of_le_of_nonneg hsq
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha.1) hz0)
                (hu_bnd .LF s hsI .I).1))
          · have hprod : 0.5 * 0.4 * Z_min * uI_min ≤ 0.4 * a * z .LF s * u .LF s .I := by
              have h1 : 0.5 * 0.4 * Z_min ≤ 0.4 * a * z .LF s := by
                have ha0 : 0 ≤ 0.4 * a := by linarith
                exact (mul_le_mul_of_nonneg_left (hzLF_lb s hsI) (by norm_num)).trans
                  (mul_le_mul_of_nonneg_right (by linarith) hz0)
              exact mul_le_mul h1 (huI_lb s hsH) huI_min.le (by positivity)
            exact (min_le_right _ _).trans (le_add_of_nonneg_of_le (sq_nonneg _) hprod)
        have hk_nu : 0 ≤ P.kappa .LF * nu * u .LF s .R :=
          mul_nonneg (mul_nonneg (hP.kappa_nonneg .LF) hnu.1) (hu_bnd .LF s hsI .R).1
        have hcN_nu : 0 ≤ P.cNu .LF * nu ^ 2 := mul_nonneg (hP.cNu_pos .LF).le (sq_nonneg _)
        have hval : c0 ≤ muS * u .LF s .S -
            (P.beta .LF * a * z .LF s * (u .LF s .S - u .LF s .I) +
             P.kappa .LF * nu * (u .LF s .S - u .LF s .R) -
             P.cLam .LF * (lam .LF .S s - a) ^ 2 -
             P.cNu .LF * nu ^ 2) := by linarith
        refine ⟨hd.congr_deriv (by ring), ?_⟩
        rw [sirHJBDriftBounded_S, desiredSocialization_follower P lam (k := .LF) rfl]
        exact hval)
      (left_mem_Icc.mpr (half_pos hT).le)
  have hgt : V < unclippedNu P .LF (u .LF 0) := by
    rw [unclippedNu_def, hu0R, sub_zero]
    have hV_le : V ≤ P.kappa .LF * delta / (4 * P.cNu .LF) := min_le_right _ _
    have hstrict : P.kappa .LF * delta / (4 * P.cNu .LF) < P.kappa .LF * delta / (2 * P.cNu .LF) :=
      div_lt_div_of_pos_left (mul_pos hkappa_pos hdelta) (mul_pos two_pos (hP.cNu_pos .LF))
        (by linarith [hP.cNu_pos .LF])
    exact (hV_le.trans_lt hstrict).trans_le
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu0S hkappa_pos.le)
        (mul_pos zero_lt_two (hP.cNu_pos .LF)).le)
  have hopt_le := (optNuBounded_mem_Icc P .LF hV_pos.le (u .LF 0)).2
  exact ⟨hT, hP, hlam, V, hV_pos.le, hV_pos, hV1, p, u, z, hsol, hgt,
    fun hm ↦ hgt.not_ge hm.2, fun heq ↦ by linarith⟩

/-- Under `calibratedSIRDParams` (`rho = 0.005 > 0`, `deathCost = 80 > 0`) and the constant
policy `lam = 0`, the unique genuine bounded SIRD FBODE equilibrium solution on `[0, T]`
satisfies `sirdUnclippedAlphaS P lam .LF 0 (z .LF 0) (u .LF 0) < 0` at `t = 0`, strictly exiting
`[0, 1]` and differing from `sirdOptAlphaS`. -/
theorem erratum_si_the_fbode_sird_alphaS_lt_zero :
    let P := calibratedSIRDParams
    let lam : Policy := fun _ _ _ ↦ 0
    let T := sirdShortTimeBound P 1 / 2
    0 < T ∧ IsAdmissibleSIRDParams P ∧ IsContinuousPolicy lam T ∧
    ∃ (p u : PopulationGroup → ℝ → SIRDStateVec) (z : PopulationGroup → ℝ → ℝ),
      IsBoundedSIRDFBODESolution P lam T 1 zero_le_one p u z ∧
      sirdUnclippedAlphaS P lam .LF 0 (z .LF 0) (u .LF 0) < 0 ∧
      sirdUnclippedAlphaS P lam .LF 0 (z .LF 0) (u .LF 0) ∉ Icc (0 : ℝ) 1 ∧
      sirdUnclippedAlphaS P lam .LF 0 (z .LF 0) (u .LF 0) ≠
        sirdOptAlphaS P lam .LF 0 (z .LF 0) (u .LF 0) := by
  intro P lam T
  have hP := isAdmissibleSIRDParams_calibratedSIRDParams
  have hb := sirdShortTimeBound_pos hP zero_le_one
  have hT : 0 < T := half_pos hb
  have hlam : IsContinuousPolicy lam T := ⟨fun _ _ ↦ continuousOn_const, fun _ _ _ _ ↦ ⟨le_rfl,
    zero_le_one⟩⟩
  obtain ⟨p, u, z, hsol, hu_bnd, _⟩ :=
    existsUnique_boundedSIRDFBODESolution hP zero_le_one hT.le (half_lt_self hb) hlam
  have hsol' := hsol; rw [isBoundedSIRDFBODESolution_iff, sirdFBODESolProp_iff] at hsol'
  rcases hsol' with ⟨hp_c, hu_c, hp0, huT, hp_m, _, hu_d, hz_eq⟩
  have hzc : ContinuousOn (z .LF) (Icc 0 T) :=
    (continuousOn_sirdAggregateZ_Icc P .LF
      (fun l ↦ continuousOn_desiredSocialization (P := P.base) hlam l .I) hp_c).congr (hz_eq .LF)
  have hznn : ∀ s ∈ Icc 0 T, 0 ≤ z .LF s := fun s hs ↦ hz_eq .LF s hs ▸
    sirdAggregateZ_nonneg hP (fun l ↦ (desiredSocialization_mem_Icc hP.base_admissible hlam l .I
      hs).1) fun l ↦ (hp_m l s hs).1 .I
  have hu0S : u .LF 0 .S = 0 := by
    have hval := (sirdFBODE_bounded_verification hP hT.le zero_le_one hlam hsol).2.1 .LF 0
      (left_mem_Icc.mpr hT.le) .S
    have hbdd_ne : ∀ {a nu}, IsBoundedSIRControl T 1 a nu →
        Matrix.IsLocallyIntegrableGenerator
          (controlledSIRDGeneratorPath P .LF T (z .LF) (a .S) nu) := by
      intro a nu hc
      let zP : ℝ → ℝ := fun r ↦ z .LF (projIcc 0 T hT.le r)
      have hzP : Continuous zP := hzc.comp_continuous
        (continuous_subtype_val.comp continuous_projIcc) fun r ↦ (projIcc 0 T hT.le r).2
      rw [show controlledSIRDGeneratorPath P .LF T (z .LF) (a .S) nu =
          controlledSIRDGeneratorPath P .LF T zP (a .S) nu from by
        ext t e e'; by_cases ht : t ∈ Icc 0 T
        · simp only [controlledSIRDGeneratorPath_of_mem _ _ _ _ _ _ ht, zP, projIcc_of_mem hT.le ht]
        · simp only [controlledSIRDGeneratorPath_of_notMem _ _ _ _ _ _ ht]]
      refine isLocallyIntegrableGenerator_controlledSIRDGeneratorPath hP .LF hzP.measurable
        hzP.continuousOn.integrableOn_Icc (fun s hs ↦ ?_) hc.toAdmissible
      simpa only [zP, projIcc_of_mem hT.le hs] using hznn s hs
    have hbdd : BddBelow (sirdCostImage P lam .LF T (z .LF) 0 .S
        {c | IsBoundedSIRControl T 1 c.1 c.2}) :=
      ⟨0, fun r hr ↦ by
        rw [sirdCostImage_def] at hr
        rcases hr with ⟨c, hc, hce⟩
        exact hce ▸ sirdExpectedCostFrom_nonneg hP lam (hbdd_ne hc) le_rfl hT.le .S⟩
    have hle : sirdBoundedValueFun P lam .LF T 1 (z .LF) 0 .S ≤
        sirdExpectedCostFrom P lam .LF T (z .LF) (fun _ _ ↦ 0) (fun _ ↦ 0) 0 .S := by
      rw [sirdBoundedValueFun_def]
      refine csInf_le hbdd ?_
      rw [sirdCostImage_def]
      exact ⟨(fun _ _ ↦ 0, fun _ ↦ 0), ⟨fun _ ↦ measurable_const, fun _ _ _ ↦ ⟨le_rfl,
        zero_le_one⟩, measurable_const, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩, rfl⟩
    rw [hval, zero_ctrl_sirdExpectedCostFrom_S_eq_zero hP hT.le .LF rfl (fun _ _ ↦ rfl) hzc hznn]
      at hle
    exact le_antisymm hle (hu_bnd .LF 0 (left_mem_Icc.mpr hT.le) .S).1
  have hu0I : P.base.cI .LF * Real.exp (-P.base.gamma .LF * T) * T ≤ u .LF 0 .I := by
    have hge := mvt_exp_neg_deriv_le (b := T) (μ := P.base.gamma .LF) (c := P.base.cI .LF)
      (h := fun s ↦ P.base.gamma .LF * u .LF s .I -
        sirdHJBDriftBounded P lam .LF zero_le_one s (z .LF s) (u .LF s) .I)
      (hP.base_admissible.gamma_nonneg .LF) (hP.base_admissible.cI_nonneg .LF)
      (contOn_sirdCoord (hu_c .LF) .I) (fun s hs ↦ (hu_bnd .LF s hs .I).1)
      (fun s hs ↦ ?_) (left_mem_Icc.mpr hT.le)
    · simpa only [sub_zero] using hge
    · have hsI := Ioo_subset_Icc_self hs
      refine ⟨(hasDerivAt_sirdCoord (hu_d .LF s hs) .I).congr_deriv (by ring), ?_⟩
      rw [sirdHJBDriftBounded_I]
      have h1 := mul_nonneg (mul_nonneg (hP.one_sub_rho_nonneg .LF)
        (hP.base_admissible.gamma_nonneg .LF)) (hu_bnd .LF s hsI .R).1
      have h2 := mul_nonneg (mul_nonneg (hP.rho_nonneg .LF)
        (hP.base_admissible.gamma_nonneg .LF)) (hu_bnd .LF s hsI .D).1
      linarith
  have hu0I_pos : 0 < u .LF 0 .I := by
    have hci : (0 : ℝ) < P.base.cI .LF := by
      rw [calibratedSIRDParams_base, calibratedSIRParams_cI_LF]; norm_num
    exact lt_of_lt_of_le (mul_pos (mul_pos hci (Real.exp_pos _)) hT) hu0I
  have hz0_pos : 0 < z .LF 0 := by
    have h0 := hz_eq .LF 0 (left_mem_Icc.mpr hT.le)
    rw [sirdAggregateZ_def] at h0
    have hlb := calibrated_z_lb_of_pI hP.base_admissible (by simp) (by simp) (by simp)
      hlam (left_mem_Icc.mpr hT.le) fun l ↦ (hp_m l 0 (left_mem_Icc.mpr hT.le)).1 .I
    rw [← h0, hp0 .LI] at hlb
    have hpLI : P.p0SIRD .LI .I = 0.01 := calibratedSIRDParams_p0SIRD_apply .LI .I
    rw [hpLI] at hlb; linarith
  have hneg : sirdUnclippedAlphaS P lam .LF 0 (z .LF 0) (u .LF 0) < 0 := by
    rw [sirdUnclippedAlphaS_def, desiredSocialization_follower P.base lam rfl, hu0S, zero_sub,
      zero_add]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (mul_pos (hP.base_admissible.beta_pos .LF) hz0_pos) (neg_lt_zero.mpr hu0I_pos))
      (mul_pos zero_lt_two (hP.base_admissible.cLam_pos .LF))
  have hopt_nn := (sirdOptAlphaS_mem_Icc P lam .LF 0 (z .LF 0) (u .LF 0)).1
  exact ⟨hT, hP, hlam, p, u, z, hsol, hneg, fun hm ↦ hneg.not_ge hm.1, fun heq ↦ by linarith⟩

/-- Under zero-waning positive-mortality SIRD parameters and the constant maximal policy
`lam = 1`, there exist `T > 0`, `V ∈ (0, 1]`, and a unique genuine bounded SIRD FBODE solution
`(p, u, z)` on `[0, T]` such that `V < sirdUnclippedNu P .LF (u .LF 0)` at `t = 0`, strictly
exiting `[0, V]` and differing from `sirdOptNuBounded`. -/
theorem erratum_si_the_fbode_sird_nu_gt_V :
    let P : SIRDParams :=
      { calibratedSIRDParams with base := { calibratedSIRParams with eta := fun _ ↦ 0 } }
    let lam : Policy := fun _ _ _ ↦ 1
    let T := sirdShortTimeBound P 1 / 2
    0 < T ∧ IsAdmissibleSIRDParams P ∧ IsContinuousPolicy lam T ∧
    ∃ (V : ℝ) (hV : 0 ≤ V), 0 < V ∧ V ≤ 1 ∧
    ∃ (p u : PopulationGroup → ℝ → SIRDStateVec) (z : PopulationGroup → ℝ → ℝ),
      IsBoundedSIRDFBODESolution P lam T V hV p u z ∧
      V < sirdUnclippedNu P .LF (u .LF 0) ∧
      sirdUnclippedNu P .LF (u .LF 0) ∉ Icc (0 : ℝ) V ∧
      sirdUnclippedNu P .LF (u .LF 0) ≠ sirdOptNuBounded P .LF hV (u .LF 0) := by
  intro P lam T
  have hP := isAdmissibleSIRDParams_zeroEta
  have hb := sirdShortTimeBound_pos hP zero_le_one
  have hT : 0 < T := half_pos hb
  have hlam : IsContinuousPolicy lam T := ⟨fun _ _ ↦ continuousOn_const, fun _ _ _ _ ↦ ⟨zero_le_one,
    le_rfl⟩⟩
  let Z_min : ℝ := (0.95 : ℝ) * 0.97 * (953 / 5444) * (0.01 * Real.exp (-0.143 * T))
  let uI_min : ℝ := (1.05 : ℝ) * Real.exp (-0.143 * T) * (T / 2)
  let c0 : ℝ := min (1 / 4 : ℝ) (0.5 * 0.4 * Z_min * uI_min)
  let muS : ℝ := maxBeta P.base + maxKappa P.base * 1
  let delta : ℝ := c0 * Real.exp (-muS * (T / 2)) * (T / 2)
  have hZ_min : 0 < Z_min := by dsimp only [Z_min]; positivity
  have huI_min : 0 < uI_min := by dsimp only [uI_min]; positivity
  have hc0 : 0 < c0 := lt_min (by norm_num) (by positivity)
  have hmuS : 0 ≤ muS := add_nonneg (maxBeta_pos hP.base_admissible).le
    (mul_nonneg (maxKappa_nonneg hP.base_admissible) zero_le_one)
  have hdelta : 0 < delta := by dsimp only [delta]; positivity
  let V : ℝ := min 1 (P.base.kappa .LF * delta / (4 * P.base.cNu .LF))
  have hkappa_pos : 0 < P.base.kappa .LF := by
    rw [show P.base.kappa .LF = 0.03 from calibratedSIRParams_kappa .LF]; norm_num
  have hV_pos : 0 < V := lt_min zero_lt_one (div_pos (mul_pos hkappa_pos hdelta)
    (mul_pos (by norm_num) (hP.base_admissible.cNu_pos .LF)))
  have hV1 : V ≤ 1 := min_le_left _ _
  have hTV : T < sirdShortTimeBound P V :=
    (half_lt_self hb).trans_le (sirdShortTimeBound_antitone_V hP hV_pos.le hV1)
  obtain ⟨p, u, z, hsol, hu_bnd, _⟩ :=
    existsUnique_boundedSIRDFBODESolution hP hV_pos.le hT.le hTV hlam
  have hsol' := hsol; rw [isBoundedSIRDFBODESolution_iff, sirdFBODESolProp_iff] at hsol'
  rcases hsol' with ⟨hp_c, hu_c, hp0, huT, hp_m, hp_d, hu_d, hz_eq⟩
  have hu0R : u .LF 0 .R = 0 := mvt_deriv_zero_eq_zero (contOn_sirdCoord (hu_c .LF) .R)
    (by rw [huT .LF]; simp) (fun s hs ↦ by
      have hd := hasDerivAt_sirdCoord (hu_d .LF s hs) .R
      rw [sirdHJBDriftBounded_R] at hd; simpa using hd) (left_mem_Icc.mpr hT.le)
  have hz_nn (l : PopulationGroup) {s : ℝ} (hs : s ∈ Icc 0 T) : 0 ≤ z l s := hz_eq l s hs ▸
    sirdAggregateZ_nonneg hP (fun j ↦ (desiredSocialization_mem_Icc hP.base_admissible hlam j .I
      hs).1) fun j ↦ (hp_m j s hs).1 .I
  have hz_le (l : PopulationGroup) {s : ℝ} (hs : s ∈ Icc 0 T) : z l s ≤ 1 := hz_eq l s hs ▸
    sirdAggregateZ_le_one_aux hP hlam l hs fun j ↦ hp_m j s hs
  have hpLI : ∀ s ∈ Icc 0 T, 0.01 * Real.exp (-0.143 * T) ≤ p .LI s .I := fun s hs ↦
    mvt_exp_pos_deriv_ge (T := T) (μ := 0.143) (c := 0.01)
      (g := fun r ↦ P.base.beta .LI * sirdOptAlphaS P lam .LI r (z .LI r) (u .LI r) *
        z .LI r * p .LI r .S)
      (by norm_num) (by norm_num)
      (contOn_sirdCoord (hp_c .LI) .I)
      (by rw [hp0 .LI]; exact calibratedSIRDParams_p0SIRD_apply .LI .I) (fun r hr ↦ by
        have hd := hasDerivAt_sirdCoord (hp_d .LI r hr) .I
        rw [controlledSIRDDrift_apply] at hd; dsimp only at hd
        rw [sirdOptAlpha_S,
          show P.base.gamma .LI = 0.143 from calibratedSIRParams_gamma .LI] at hd
        have hr0 := Ioo_subset_Icc_self hr
        refine ⟨hd, mul_nonneg (mul_nonneg (mul_nonneg (hP.base_admissible.beta_nonneg .LI)
          (sirdOptAlphaS_mem_Icc _ _ _ _ _ _).1) (hz_nn .LI hr0)) ((hp_m .LI r hr0).1 .S)⟩) hs
  have hzLF_lb : ∀ s ∈ Icc 0 T, Z_min ≤ z .LF s := fun s hs ↦ by
    have h0 := hz_eq .LF s hs
    rw [sirdAggregateZ_def] at h0
    have hlb := calibrated_z_lb_of_pI hP.base_admissible (by simp) (by simp) (by simp) hlam hs
      fun l ↦ (hp_m l s hs).1 .I
    rw [← h0] at hlb
    exact (mul_le_mul_of_nonneg_left (hpLI s hs) (by norm_num)).trans hlb
  have huI_lb : ∀ s ∈ Icc 0 (T / 2), uI_min ≤ u .LF s .I := fun s hs ↦ by
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans (half_le_self hT.le)⟩
    have hge := mvt_exp_neg_deriv_le (b := T) (μ := 0.143) (c := 1.05)
      (h := fun r ↦ 0.143 * u .LF r .I -
        sirdHJBDriftBounded P lam .LF hV_pos.le r (z .LF r) (u .LF r) .I)
      (by norm_num) (by norm_num)
      (contOn_sirdCoord (hu_c .LF) .I) (fun r hr ↦ (hu_bnd .LF r hr .I).1) (fun r hr ↦ by
        have hrI := Ioo_subset_Icc_self hr
        refine ⟨(hasDerivAt_sirdCoord (hu_d .LF r hr) .I).congr_deriv (by ring), ?_⟩
        rw [sirdHJBDriftBounded_I,
          show P.base.gamma .LF = 0.143 from calibratedSIRParams_gamma .LF,
          show P.base.cI .LF = 1.05 from calibratedSIRParams_cI_LF]
        have h1 := mul_nonneg
          (mul_nonneg (hP.one_sub_rho_nonneg .LF) (by norm_num : (0 : ℝ) ≤ 0.143))
          (hu_bnd .LF r hrI .R).1
        have h2 := mul_nonneg (mul_nonneg (hP.rho_nonneg .LF) (by norm_num : (0 : ℝ) ≤ 0.143))
          (hu_bnd .LF r hrI .D).1
        linarith) hsT
    exact (mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity)).trans hge
  have hu0S : delta ≤ u .LF 0 .S := by
    simpa only [sub_zero] using mvt_exp_neg_deriv_le (b := T / 2) (μ := muS) (c := c0)
      (h := fun s ↦ muS * u .LF s .S -
        sirdHJBDriftBounded P lam .LF hV_pos.le s (z .LF s) (u .LF s) .S)
      hmuS hc0.le
      ((contOn_sirdCoord (hu_c .LF) .S).mono (Icc_subset_Icc_right (half_le_self hT.le)))
      (fun s hs ↦ (hu_bnd .LF s ⟨hs.1, hs.2.trans (half_le_self hT.le)⟩ .S).1)
      (fun s hs ↦ by
      have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le (half_le_self hT.le)⟩
      have hsI : s ∈ Icc 0 T := Ioo_subset_Icc_self hsT
      have hsH : s ∈ Icc 0 (T / 2) := Ioo_subset_Icc_self hs
      have hd := hasDerivAt_sirdCoord (hu_d .LF s hsT) .S
      set a := sirdOptAlphaS P lam .LF s (z .LF s) (u .LF s)
      set nu := sirdOptNuBounded P .LF hV_pos.le (u .LF s)
      have ha := sirdOptAlphaS_mem_Icc P lam .LF s (z .LF s) (u .LF s)
      have hnu := sirdOptNuBounded_mem_Icc P .LF hV_pos.le (u .LF s)
      have hz0 := hz_nn .LF hsI; have hz1 := hz_le .LF hsI
      have hrate : P.base.beta .LF * a * z .LF s + P.base.kappa .LF * nu ≤ muS := by
        have h1 : P.base.beta .LF * a * z .LF s ≤ maxBeta P.base :=
          (mul_le_of_le_one_right (mul_nonneg (hP.base_admissible.beta_nonneg .LF) ha.1) hz1).trans
            ((mul_le_of_le_one_right (hP.base_admissible.beta_nonneg .LF) ha.2).trans
              (le_maxBeta P.base .LF))
        have h2 : P.base.kappa .LF * nu ≤ maxKappa P.base * 1 :=
          mul_le_mul (le_maxKappa P.base .LF) (hnu.2.trans hV1) hnu.1
            (maxKappa_nonneg hP.base_admissible)
        exact add_le_add h1 h2
      have hsub := mul_le_mul_of_nonneg_right (sub_nonneg.mpr hrate) (hu_bnd .LF s hsI .S).1
      have hcL : P.base.cLam .LF = 1 := calibratedSIRParams_cLam .LF
      have hbet : P.base.beta .LF = 0.4 := calibratedSIRParams_beta_LF
      have hc_term : c0 ≤ P.base.cLam .LF * (lam .LF .S s - a) ^ 2 +
          P.base.beta .LF * a * z .LF s * u .LF s .I := by
        rw [hcL, hbet, show lam .LF .S s = 1 from rfl, one_mul]
        rcases le_total a (1 / 2) with ha_le | ha_ge
        · have hsq : (1 / 4 : ℝ) ≤ (1 - a) ^ 2 := by nlinarith
          exact (min_le_left _ _).trans
            (le_add_of_le_of_nonneg hsq (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha.1) hz0)
              (hu_bnd .LF s hsI .I).1))
        · have hprod : 0.5 * 0.4 * Z_min * uI_min ≤ 0.4 * a * z .LF s * u .LF s .I := by
            have h1 : 0.5 * 0.4 * Z_min ≤ 0.4 * a * z .LF s :=
              (mul_le_mul_of_nonneg_left (hzLF_lb s hsI) (by norm_num)).trans
                (mul_le_mul_of_nonneg_right (by linarith) hz0)
            exact mul_le_mul h1 (huI_lb s hsH) huI_min.le (by positivity)
          exact (min_le_right _ _).trans (le_add_of_nonneg_of_le (sq_nonneg _) hprod)
      have hk_nu : 0 ≤ P.base.kappa .LF * nu * u .LF s .R :=
        mul_nonneg (mul_nonneg (hP.base_admissible.kappa_nonneg .LF) hnu.1) (hu_bnd .LF s hsI .R).1
      have hcN_nu : 0 ≤ P.base.cNu .LF * nu ^ 2 :=
        mul_nonneg (hP.base_admissible.cNu_pos .LF).le (sq_nonneg _)
      have hval : c0 ≤ muS * u .LF s .S -
          (P.base.beta .LF * a * z .LF s * (u .LF s .S - u .LF s .I) +
           P.base.kappa .LF * nu * (u .LF s .S - u .LF s .R) -
           P.base.cLam .LF * (lam .LF .S s - a) ^ 2 -
           P.base.cNu .LF * nu ^ 2) := by linarith
      refine ⟨hd.congr_deriv (by ring), ?_⟩
      rw [sirdHJBDriftBounded_S, desiredSocialization_follower P.base lam (k := .LF) rfl]
      exact hval)
      (left_mem_Icc.mpr (half_pos hT).le)
  have hgt : V < sirdUnclippedNu P .LF (u .LF 0) := by
    rw [sirdUnclippedNu_def, hu0R, sub_zero]
    have hV_le : V ≤ P.base.kappa .LF * delta / (4 * P.base.cNu .LF) := min_le_right _ _
    have hstrict : P.base.kappa .LF * delta / (4 * P.base.cNu .LF) <
        P.base.kappa .LF * delta / (2 * P.base.cNu .LF) :=
      div_lt_div_of_pos_left (mul_pos hkappa_pos hdelta)
        (mul_pos two_pos (hP.base_admissible.cNu_pos .LF))
        (by linarith [hP.base_admissible.cNu_pos .LF])
    exact (hV_le.trans_lt hstrict).trans_le
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu0S hkappa_pos.le)
        (mul_pos zero_lt_two (hP.base_admissible.cNu_pos .LF)).le)
  have hopt_le := (sirdOptNuBounded_mem_Icc P .LF hV_pos.le (u .LF 0)).2
  exact ⟨hT, hP, hlam, V, hV_pos.le, hV_pos, hV1, p, u, z, hsol, hgt,
    fun hm ↦ hgt.not_ge hm.2, fun heq ↦ by linarith⟩

/-! ### 5. Backward Grönwall Sign Errors -/

/-- For any `A₁, A₂, T > 0`, the forward-sign differential inequality `f'(t) ≤ A₁ f(t) + A₂ g(t)`
with terminal condition `f(T) = 0` does not imply `f(0) ≤ A₂ ∫_0^T exp(A₁ (0 - s)) g(s) ds` or
`f(0) ≤ A₂ exp(A₁ T) ∫_0^T g(s) ds` on `[0, T]`, as witnessed by `f(t) = C (T - t)` and `g = 1`. -/
theorem erratum_si_line627_step1_forward_ineq_violated
    {A₁ A₂ T : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hT : 0 < T) :
    ∃ f f' g : ℝ → ℝ,
      ContinuousOn f (Icc 0 T) ∧ ContinuousOn g (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ f t ∧ 0 ≤ g t) ∧ f T = 0 ∧
      (∀ t, HasDerivAt f (f' t) t) ∧
      (∀ t ∈ Icc 0 T, f' t ≤ A₁ * f t + A₂ * g t) ∧
      (A₂ * ∫ s in (0 : ℝ)..T, Real.exp (A₁ * (0 - s)) * g s < f 0) ∧
      (A₂ * Real.exp (A₁ * T) * ∫ s in (0 : ℝ)..T, g s < f 0) := by
  let C : ℝ := 2 * A₂ * Real.exp (A₁ * T) + 1
  let f : ℝ → ℝ := fun t ↦ C * (T - t)
  let f' : ℝ → ℝ := fun _ ↦ -C
  let g : ℝ → ℝ := fun _ ↦ 1
  have hexp1 : 1 ≤ Real.exp (A₁ * T) := Real.one_le_exp (mul_pos hA₁ hT).le
  have hC : 0 < C := by dsimp only [C]; positivity
  have hC2 : A₂ * Real.exp (A₁ * T) < C := by
    have : 0 < A₂ * Real.exp (A₁ * T) := mul_pos hA₂ (Real.exp_pos _)
    dsimp only [C]; linarith
  have hC1 : A₂ < C := by
    have : A₂ ≤ A₂ * Real.exp (A₁ * T) := le_mul_of_one_le_right hA₂.le hexp1
    linarith
  have hint_exp : (∫ s in (0 : ℝ)..T, Real.exp (A₁ * (0 - s)) * g s) ≤ T := by
    have hmono : (∫ s in (0 : ℝ)..T, Real.exp (A₁ * (0 - s)) * g s) ≤
        ∫ _ in (0 : ℝ)..T, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on hT.le ?_ intervalIntegrable_const fun s hs ↦ ?_
      · exact ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id))).mul continuous_const).intervalIntegrable 0 T
      · dsimp only [g]; rw [mul_one, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonneg_of_nonpos hA₁.le (by linarith [hs.1])
    simpa using hmono
  refine ⟨f, f', g, (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn,
    continuousOn_const, fun t ht ↦ ⟨mul_nonneg hC.le (by linarith [ht.2]), zero_le_one⟩,
    by simp [f], fun t ↦ (((hasDerivAt_id' t).const_sub T).const_mul C).congr_deriv (by ring),
    fun t ht ↦ by
      have hnn : 0 ≤ A₁ * f t := mul_nonneg hA₁.le (mul_nonneg hC.le (by linarith [ht.2]))
      dsimp only [f', g]; linarith,
    ?_, ?_⟩
  · have hm : A₂ * ∫ s in (0 : ℝ)..T, Real.exp (A₁ * (0 - s)) * g s ≤ A₂ * T :=
      mul_le_mul_of_nonneg_left hint_exp hA₂.le
    have hlt : A₂ * T < C * T := mul_lt_mul_of_pos_right hC1 hT
    simpa [f] using hm.trans_lt hlt
  · have hlt : A₂ * Real.exp (A₁ * T) * T < C * T := mul_lt_mul_of_pos_right hC2 hT
    simpa [f, g] using hlt

/-- Instantiates the forward-sign differential inequality counterexample on `calibratedSIRParams`
with `A₁ = sirHJBDriftLip calibratedSIRParams 1`,
`A₂ = 4 * maxBeta calibratedSIRParams * sirValueBound calibratedSIRParams 1 1`, and
`T = sirShortTimeBound calibratedSIRParams 1 / 2`. -/
theorem erratum_si_line627_calibrated :
    let P := calibratedSIRParams
    let A₁ := sirHJBDriftLip P 1
    let A₂ := 4 * maxBeta P * sirValueBound P 1 1
    let T := sirShortTimeBound P 1 / 2
    0 < A₁ ∧ 0 < A₂ ∧ 0 < T ∧
    ∃ f f' g : ℝ → ℝ,
      ContinuousOn f (Icc 0 T) ∧ ContinuousOn g (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ f t ∧ 0 ≤ g t) ∧ f T = 0 ∧
      (∀ t, HasDerivAt f (f' t) t) ∧
      (∀ t ∈ Icc 0 T, f' t ≤ A₁ * f t + A₂ * g t) ∧
      (A₂ * ∫ s in (0 : ℝ)..T, Real.exp (A₁ * (0 - s)) * g s < f 0) ∧
      (A₂ * Real.exp (A₁ * T) * ∫ s in (0 : ℝ)..T, g s < f 0) := by
  intro P A₁ A₂ T
  have hP := isAdmissibleParams_calibratedSIRParams
  have hA₁ : 0 < A₁ := sirHJBDriftLip_pos hP zero_le_one
  have hV : 0 < sirValueBound P 1 1 := by
    rw [sirValueBound_def]
    have := maxCostWeight_pos hP
    positivity
  have hA₂ : 0 < A₂ := mul_pos (mul_pos (by norm_num) (maxBeta_pos hP)) hV
  have hT : 0 < T := half_pos (sirShortTimeBound_pos hP zero_le_one)
  exact ⟨hA₁, hA₂, hT, erratum_si_line627_step1_forward_ineq_violated hA₁ hA₂ hT⟩

/-- Even under the sharp backward equality `f'(t) = -(A₁ f(t) + A₂ g(t))` with `f(T) = 0`
(`A₁, A₂, T > 0`, `g = 1`), the negative-exponent kernel `exp(A₁ (0 - s))` strictly
underestimates `f(0)` because `exp(A₁ T) - 1 > 1 - exp(-A₁ T)`. -/
theorem erratum_si_line647_wrong_exp_sign
    {A₁ A₂ T : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hT : 0 < T) :
    ∃ f f' g : ℝ → ℝ,
      ContinuousOn f (Icc 0 T) ∧ ContinuousOn g (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ f t ∧ 0 ≤ g t) ∧ f T = 0 ∧
      (∀ t, HasDerivAt f (f' t) t) ∧
      (∀ t ∈ Icc 0 T, f' t = -(A₁ * f t + A₂ * g t)) ∧
      (A₂ * ∫ s in (0 : ℝ)..T, Real.exp (A₁ * (0 - s)) * g s < f 0) := by
  let f : ℝ → ℝ := fun t ↦ (A₂ / A₁) * (Real.exp (A₁ * (T - t)) - 1)
  let f' : ℝ → ℝ := fun t ↦ -(A₁ * f t + A₂)
  let g : ℝ → ℝ := fun _ ↦ 1
  have hderiv (t : ℝ) : HasDerivAt f (f' t) t := by
    have h1 : HasDerivAt (fun r ↦ A₁ * (T - r)) (-A₁) t :=
      (((hasDerivAt_id' t).const_sub T).const_mul A₁).congr_deriv (by ring)
    have h2 : HasDerivAt (fun r ↦ (A₂ / A₁) * (Real.exp (A₁ * (T - r)) - 1))
        ((A₂ / A₁) * (Real.exp (A₁ * (T - t)) * (-A₁))) t :=
      (h1.exp.sub_const 1).const_mul (A₂ / A₁)
    refine h2.congr_deriv ?_
    dsimp only [f', f]; field_simp [hA₁.ne']; ring
  have hint : (∫ s in (0 : ℝ)..T, Real.exp (A₁ * (0 - s)) * g s) =
      (1 - Real.exp (-A₁ * T)) / A₁ := by
    let F : ℝ → ℝ := fun s ↦ -Real.exp (-A₁ * s) / A₁
    have hF (s : ℝ) (_ : s ∈ uIcc (0 : ℝ) T) :
        HasDerivAt F (Real.exp (A₁ * (0 - s)) * g s) s := by
      have h1 : HasDerivAt (fun r ↦ -A₁ * r) (-A₁) s :=
        ((hasDerivAt_id' s).const_mul (-A₁)).congr_deriv (by ring)
      refine ((h1.exp.neg).div_const A₁).congr_deriv ?_
      dsimp only [g]; rw [zero_sub, mul_one, ← neg_mul]; field_simp [hA₁.ne']
    have hc : IntervalIntegrable (fun s ↦ Real.exp (A₁ * (0 - s)) * g s) volume 0 T :=
      ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).mul continuous_const).intervalIntegrable 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc]
    dsimp only [F]; simp only [mul_zero, Real.exp_zero]; field_simp [hA₁.ne']; ring
  have hexp_gap : 1 - Real.exp (-A₁ * T) < Real.exp (A₁ * T) - 1 := by
    have h1 : 1 < Real.exp (A₁ * T) := Real.one_lt_exp_iff.mpr (mul_pos hA₁ hT)
    have hsq : 0 < (Real.exp (A₁ * T) - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr h1)
    have hid : Real.exp (A₁ * T) * ((Real.exp (A₁ * T) - 1) - (1 - Real.exp (-A₁ * T))) =
        (Real.exp (A₁ * T) - 1) ^ 2 := by
      have hcanc : Real.exp (A₁ * T) * Real.exp (-A₁ * T) = 1 := by
        rw [← Real.exp_add]; simp
      linear_combination hcanc
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (Real.exp_pos (A₁ * T))).mp (hid ▸ hsq))
  refine ⟨f, f', g, (continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt).continuousOn,
    continuousOn_const, fun t ht ↦ ⟨mul_nonneg (div_nonneg hA₂.le hA₁.le) (sub_nonneg.mpr
      (Real.one_le_exp (mul_nonneg hA₁.le (sub_nonneg.mpr ht.2)))), zero_le_one⟩,
    by simp [f], hderiv, fun t _ ↦ by simp [f', g], ?_⟩
  rw [hint, show f 0 = (A₂ / A₁) * (Real.exp (A₁ * T) - 1) by simp [f],
    show A₂ * ((1 - Real.exp (-A₁ * T)) / A₁) = (A₂ / A₁) * (1 - Real.exp (-A₁ * T)) by ring]
  exact mul_lt_mul_of_pos_left hexp_gap (div_pos hA₂ hA₁)

/-- Instantiates the negative-exponent backward Grönwall underestimation counterexample on
`calibratedSIRParams` with `A₁ = sirHJBDriftLip calibratedSIRParams 1`,
`A₂ = 4 * maxBeta calibratedSIRParams * sirValueBound calibratedSIRParams 1 1`, and
`T = sirShortTimeBound calibratedSIRParams 1 / 2`. -/
theorem erratum_si_line647_calibrated :
    let P := calibratedSIRParams
    let A₁ := sirHJBDriftLip P 1
    let A₂ := 4 * maxBeta P * sirValueBound P 1 1
    let T := sirShortTimeBound P 1 / 2
    0 < A₁ ∧ 0 < A₂ ∧ 0 < T ∧
    ∃ f f' g : ℝ → ℝ,
      ContinuousOn f (Icc 0 T) ∧ ContinuousOn g (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ f t ∧ 0 ≤ g t) ∧ f T = 0 ∧
      (∀ t, HasDerivAt f (f' t) t) ∧
      (∀ t ∈ Icc 0 T, f' t = -(A₁ * f t + A₂ * g t)) ∧
      (A₂ * ∫ s in (0 : ℝ)..T, Real.exp (A₁ * (0 - s)) * g s < f 0) := by
  intro P A₁ A₂ T
  have hP := isAdmissibleParams_calibratedSIRParams
  have hA₁ : 0 < A₁ := sirHJBDriftLip_pos hP zero_le_one
  have hV : 0 < sirValueBound P 1 1 := by
    rw [sirValueBound_def]
    have := maxCostWeight_pos hP
    positivity
  have hA₂ : 0 < A₂ := mul_pos (mul_pos (by norm_num) (maxBeta_pos hP)) hV
  have hT : 0 < T := half_pos (sirShortTimeBound_pos hP zero_le_one)
  exact ⟨hA₁, hA₂, hT, erratum_si_line647_wrong_exp_sign hA₁ hA₂ hT⟩

/-! ### 6. Survey Respondent Total Mismatch -/

/-- The six empirical group respondent counts sum to `5444 ≠ 8991` and match each reported group
percentage within `0.05%`, whereas using `8991` as denominator yields `< 61%` total and differs
from the low-income follower share (`14.7%`) by more than `5%`. -/
theorem erratum_si_line708_group_total_mismatch :
    surveyTotalCount = 5444 ∧ surveyTotalCount ≠ 8991 ∧ (5444 : ℝ) / 8991 < 0.61 ∧
    |(100 : ℝ) * surveyGroupCount .LF / 5444 - 14.7| < 0.05 ∧
    |(100 : ℝ) * surveyGroupCount .LI / 5444 - 17.5| < 0.05 ∧
    |(100 : ℝ) * surveyGroupCount .MF / 5444 - 15.1| < 0.05 ∧
    |(100 : ℝ) * surveyGroupCount .MI / 5444 - 16.6| < 0.05 ∧
    |(100 : ℝ) * surveyGroupCount .HF / 5444 - 18.6| < 0.05 ∧
    |(100 : ℝ) * surveyGroupCount .HI / 5444 - 17.5| < 0.05 ∧
    5 < |(100 : ℝ) * surveyGroupCount .LF / 8991 - 14.7| := by
  refine ⟨surveyTotalCount_eq, surveyTotalCount_ne_textTotal, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [surveyGroupCount_LF, surveyGroupCount_LI, surveyGroupCount_MF,
    surveyGroupCount_MI, surveyGroupCount_HF, surveyGroupCount_HI]; norm_num

/-! ### 7. SIRD Follower Objective and Terminal Condition Counterexamples -/

/-- Under the authority-follower SIRD objective for `k = .LF` with `strictPolicy`, `alpha = 0.6`,
`nu = 0`, `z = 0`, and initial state `S`, the faithful running-cost objective equals `0` whereas
substituting the authority-indifferent targets `1` and `xiI` evaluates to `0.16 ≠ 0`. -/
theorem erratum_si_line914_follower_objective_targets :
    let P := { calibratedSIRDParams with p0SIRD := fun _ ↦ sirdBasisVec .S }
    let lam := strictPolicy
    let alpha : SIRState → ℝ → ℝ := fun _ _ ↦ 0.6
    let nu : ℝ → ℝ := fun _ ↦ 0
    let z : ℝ → ℝ := fun _ ↦ 0
    let p := sirdStateFlow P .LF 1 z (alpha .S) nu (P.p0SIRD .LF)
    let printedFollowerCost : ℝ :=
      (∫ s in (0 : ℝ)..1,
        p s .S * (P.base.cLam .LF * (1 - alpha .S s) ^ 2 + P.base.cNu .LF * (nu s) ^ 2) +
        p s .I * ((P.base.xiI - alpha .I s) ^ 2 + P.base.cI .LF) +
        p s .R * (1 - alpha .R s) ^ 2) +
      p 1 .D * P.deathCost .LF
    IsAdmissibleSIRDParams P ∧
    sirdExpectedCost P lam .LF 1 z alpha nu = 0 ∧
    printedFollowerCost = 0.16 ∧
    sirdExpectedCost P lam .LF 1 z alpha nu ≠ printedFollowerCost := by
  intro P lam alpha nu z p printedFollowerCost
  have hP0 := isAdmissibleSIRDParams_calibratedSIRDParams
  have hP : IsAdmissibleSIRDParams P := (isAdmissibleSIRDParams_iff _).mpr
    ⟨hP0.base_admissible, hP0.rho_mem, hP0.deathCost_nonneg,
      fun _ ↦ sirdBasisVec_mem_massSimplex .S⟩
  have hgen : Matrix.IsLocallyIntegrableGenerator
      (controlledSIRDGeneratorPath P .LF 1 z (alpha .S) nu) :=
    isLocallyIntegrableGenerator_controlledSIRDGeneratorPath hP .LF continuous_const.measurable
      continuousOn_const.integrableOn_Icc (fun _ _ ↦ le_rfl)
      ⟨fun _ ↦ measurable_const, fun _ _ _ ↦ ⟨by norm_num [alpha], by norm_num [alpha]⟩,
        measurable_const, fun _ _ ↦ le_rfl,
        integrableOn_const (C := 0 ^ 2) (hs := measure_Icc_lt_top.ne)⟩
  have hp_flow : ∀ s ∈ Icc (0 : ℝ) 1, p s = sirdBasisVec .S := fun s hs ↦ by
    have hint0 : (∫ r in (0 : ℝ)..s, ∑ j ∈ Finset.univ.erase SIRDState.S,
        controlledSIRDGeneratorPath P .LF 1 z (alpha .S) nu r .S j) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r hr ↦ ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_le hs.1] at hr
      rw [controlledSIRDGeneratorPath_of_mem _ _ _ _ _ _ ⟨hr.1, hr.2.trans hs.2⟩]
      exact Finset.sum_eq_zero fun j hj ↦ by
        cases j with
        | S => exact absurd rfl (Finset.mem_erase.mp hj).1
        | I => simp [z]
        | R => simp [nu]
        | D => simp
    have hdiag := Matrix.markovEvolution_diag_ge_exp hgen le_rfl hs.1 .S
    have hm := sirdStateFlow_mem_simplex hgen (hP.p0SIRD_mem .LF) hs.1
    have hps_S : p s .S = Matrix.markovEvolution
        (controlledSIRDGeneratorPath P .LF 1 z (alpha .S) nu) 0 s .S .S := by
      simp [p, sirdStateFlow_def, Matrix.markovFlow_apply, P]
    rw [hint0, neg_zero, Real.exp_zero, ← hps_S] at hdiag
    have hsum := hm.2; rw [sum_SIRDState] at hsum
    have hI0 : p s .I = 0 := by linarith [hm.1 .I, hm.1 .R, hm.1 .D]
    have hR0 : p s .R = 0 := by linarith [hm.1 .I, hm.1 .R, hm.1 .D]
    have hD0 : p s .D = 0 := by linarith [hm.1 .I, hm.1 .R, hm.1 .D]
    have hS1 : p s .S = 1 := by linarith
    ext e; cases e <;> simp only [sirdBasisVec_apply]
    · exact hS1
    · exact hI0
    · exact hR0
    · exact hD0
  have hfaith : sirdExpectedCost P lam .LF 1 z alpha nu = 0 := by
    rw [sirdExpectedCost_def,
      intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
      intervalIntegral.integral_zero]
    · have hp1 : sirdStateFlow P .LF 1 z (alpha .S) nu (P.p0SIRD .LF) 1 = sirdBasisVec .S := by
        change p 1 = sirdBasisVec .S
        exact hp_flow 1 (right_mem_Icc.mpr zero_le_one)
      rw [hp1]; simp
    · rw [uIcc_of_le zero_le_one] at hs
      have hps : sirdStateFlow P .LF 1 z (alpha .S) nu (P.p0SIRD .LF) s = sirdBasisVec .S := by
        change p s = sirdBasisVec .S
        exact hp_flow s hs
      rw [hps]
      simp only [sum_SIRDState, sirdBasisVec_apply, sirdRunningCost_apply,
        sirdSocializationAt_apply, runningCost_S]
      simp [desiredSocialization_follower (k := .LF) _ _ rfl, lam, alpha, nu]
  have hprint : printedFollowerCost = 0.16 := by
    dsimp only [printedFollowerCost]
    rw [hp_flow 1 (right_mem_Icc.mpr zero_le_one),
      intervalIntegral.integral_congr (g := fun _ ↦ (0.16 : ℝ)) fun s hs ↦ ?_]
    · simp
    · rw [uIcc_of_le zero_le_one] at hs; rw [hp_flow s hs]
      simp only [sirdBasisVec_apply, P, alpha, nu, calibratedSIRDParams_base,
        calibratedSIRParams_cLam]
      norm_num
  exact ⟨hP, hfaith, hprint, by rw [hfaith, hprint]; norm_num⟩

/-- For `calibratedSIRDParams` (`deathCost = 80`), the simultaneous terminal conditions
`(∀ e ∈ {S, I, R}, u e = 0)` and `(∀ e : SIRDState, u e = calibratedSIRDParams.deathCost k)` are
inconsistent, whereas `sirdTerminalValue calibratedSIRDParams k` vanishes on `{S, I, R}` and
takes the value `80` at `.D`. -/
theorem erratum_si_line950_terminal_condition_contradiction (k : PopulationGroup) :
    (¬ ∃ u : SIRDState → ℝ,
      (∀ e ∈ ({SIRDState.S, SIRDState.I, SIRDState.R} : Set SIRDState), u e = 0) ∧
      (∀ e : SIRDState, u e = calibratedSIRDParams.deathCost k)) ∧
    ((∀ e ∈ ({SIRDState.S, SIRDState.I, SIRDState.R} : Set SIRDState),
      sirdTerminalValue calibratedSIRDParams k e = 0) ∧
      sirdTerminalValue calibratedSIRDParams k .D = 80) := by
  refine ⟨fun ⟨u, hu0, huD⟩ ↦ ?_, ⟨fun e he ↦ ?_, by simp⟩⟩
  · have h1 := hu0 .S (by simp)
    have h2 := huD .S
    simp only [calibratedSIRDParams_deathCost] at h2
    linarith
  · rcases he with rfl | rfl | rfl <;> simp

end Papers.arxiv_2512_23188
