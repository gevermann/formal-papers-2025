module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianwei Hou, Yuanwei Liu, Arumugam
   Nallanathan, "On the Performance of Uplink Pinching Antenna Systems (PASS)", arXiv:2502.12365
   (v1), https://arxiv.org/abs/2502.12365. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2502_12365.SPSU

/-!
# Single Pinching Antenna for Multiple Users (SPMU)

This module formalizes Section III-C and Appendices D, E, and F of Tianwei Hou, Yuanwei Liu, and
Arumugam Nallanathan, "On the Performance of Uplink Pinching Antenna Systems (PASS)"
(`arXiv:2502.12365v1`), including the exact two-dimensional ergodic rate integral (Theorem 3),
the exact high-SNR asymptotic characterization and compiling counterexamples to Equation `(36)`
(Corollary 4), the strict dominance of SPSU over SPMU (Proposition 7), the high-SNR slope
`1 / I` (Proposition 8), and optimal PA placement for two users (Theorem 4 and Corollary 5).

## Main declarations

- `Papers.arxiv_2502_12365.instRateSPMU`, `ergodicRateSPMU`, `theorem_ergodicRateSPMU`:
  Theorem 3, two-dimensional ergodic rate integral over the floor
  `[0, D] × [0, D]` (eq. 35).
- `Papers.arxiv_2502_12365.ergodicRateSPMU_innerIntegral_x`: exact inner `x_{ui}` evaluation
  around the center `D / 2` (Appendix D, eq. D.2).
- `Papers.arxiv_2502_12365.ergodicRateSPMUHighSNRExact`,
  `corollary_ergodicRateSPMU_highSNR_exact`, `ergodicRateSPMUPrintedApprox`,
  `ergodicRateSPMUPrintedApprox_neg_counterexample`,
  `ergodicRateSPMUPrintedApprox_lt_ergodicRateSPMU`,
  `ergodicRateSPMUPrintedApprox_not_asymptotic`: Corollary 4, exact high-SNR asymptotic
  formula and compiling counterexamples to the printed formula `(36)`.
- `Papers.arxiv_2502_12365.proposition_spsu_gt_spmu_rate`,
  `proposition_spsu_gt_spmu_sumRate`: Proposition 7, strict
  ergodic rate and sum-rate superiority of SPSU over SPMU (Appendix E).
- `Papers.arxiv_2502_12365.proposition_highSNRSlope_SPMU`: Proposition 8, high-SNR slope `1 / I`
  (eq. 37).
- `Papers.arxiv_2502_12365.twoUserSumRate`, `twoUserHighSNRSumRate`, `theorem_twoUserOptPosition`,
  `theorem_twoUserOptPosition_of_isMax`, `corollary_twoUserOptPosition_equalY_crit`,
  `corollary_twoUserOptPosition_equalY_iff`, `corollary_twoUserOptPosition_equalY_better`:
  Theorem 4 and Corollary 5, finite-SNR to high-SNR bridge, first-order optimality condition, and
  exact global-optimality threshold `((x_{u2} - x_{u1}) / 2)^2 ≤ y^2 + h^2` when `y_{u1} = y_{u2}`
  (eqs. 38–39, Appendix F).

## Source correspondence

Compiled source: `Perform_PA_LoS.tex` (`arXiv:2502.12365v1`,
Section III-C, equations `(32)`–`(39)` at `Perform_PA_LoS.tex:479-578`, and Appendices D–F).

## Formalization Notes

Documents discrepancies in Theorem 3 (Equation `(35)`), Corollary 4 (Equation `(36)`),
Proposition 7, and Corollary 5 (Equation `(39)`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2502_12365

open Filter MeasureTheory Set Topology

/-! ### Theorem 3: Exact SPMU Ergodic Rate Integral -/

/-- Instantaneous achievable rate
`(1 / I) log_2( 1 + γ P / ((D / 2 - x_u)^2 + y_u^2 + h^2) )`
of user `i` in the fixed central-PA SPMU scenario (Equation `(34)`, `Perform_PA_LoS.tex:489`). -/
noncomputable def instRateSPMU (I : ℕ) (gamma P D h x_u y_u : ℝ) : ℝ :=
  (1 / (I : ℝ)) * Real.logb 2 (1 + gamma * P / ((D / 2 - x_u) ^ 2 + y_u ^ 2 + h ^ 2))

theorem instRateSPMU_def (I : ℕ) (gamma P D h x_u y_u : ℝ) :
    instRateSPMU I gamma P D h x_u y_u =
      (1 / (I : ℝ)) * Real.logb 2 (1 + gamma * P / ((D / 2 - x_u) ^ 2 + y_u ^ 2 + h ^ 2)) := by
  unfold instRateSPMU
  rfl

/-- Exact floor-centered two-dimensional integral over `[0, D] × [0, D]` with respect to the
canonical floor area probability measure `floorAreaMeasure D`. -/
noncomputable def ergodicRateSPMU (I : ℕ) (gamma P D h : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, instRateSPMU I gamma P D h p.1 p.2 ∂floorAreaMeasure D

theorem ergodicRateSPMU_def (I : ℕ) (gamma P D h : ℝ) :
    ergodicRateSPMU I gamma P D h =
      ∫ p : ℝ × ℝ, instRateSPMU I gamma P D h p.1 p.2 ∂floorAreaMeasure D := by
  unfold ergodicRateSPMU
  rfl

/-- Translation and reflection identity relating the shifted center variable `u = x_u - D / 2`
on `[-D / 2, D / 2]` to the physical floor coordinate `x_u ∈ [0, D]`. -/
theorem integral_centered_sq_eq_floor {D : ℝ} (f : ℝ → ℝ) :
    ∫ u in (-D / 2)..(D / 2), f (u ^ 2) =
      ∫ x_u in (0 : ℝ)..D, f ((D / 2 - x_u) ^ 2) := by
  have h1 : ∫ x_u in (0 : ℝ)..D, f ((D / 2 - x_u) ^ 2) =
      ∫ x_u in (0 : ℝ)..D, f ((x_u - D / 2) ^ 2) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring_nf
  rw [h1, intervalIntegral.integral_comp_sub_right (fun u => f (u ^ 2)) (D / 2)]
  ring_nf

private theorem integrableOn_logb_add_box {D a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun p : ℝ × ℝ => Real.logb 2 ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + a))
      (Ioc 0 D ×ˢ Ioc 0 D) volume := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ =>
      Real.logb 2 ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + a)) (Icc 0 D ×ˢ Icc 0 D) := by
    unfold Real.logb
    refine (ContinuousOn.log ?_ (fun p _ => by positivity)).div_const _
    fun_prop
  exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem setIntegral_prod_Ioc {D : ℝ} (hD : 0 < D) (f : ℝ × ℝ → ℝ)
    (hf : IntegrableOn f (Ioc 0 D ×ˢ Ioc 0 D) volume) :
    ∫ p in Ioc (0 : ℝ) D ×ˢ Ioc (0 : ℝ) D, f p =
      ∫ x in (0 : ℝ)..D, ∫ y in (0 : ℝ)..D, f (x, y) := by
  have hf' : IntegrableOn f (Ioc (0 : ℝ) D ×ˢ Ioc (0 : ℝ) D) (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using hf
  have hprod := setIntegral_prod f hf'
  simpa [Measure.volume_eq_prod, intervalIntegral.integral_of_le hD.le] using hprod

private theorem volume_real_square {D : ℝ} (hD : 0 ≤ D) :
    volume.real (Ioc (0 : ℝ) D ×ˢ Ioc (0 : ℝ) D) = D ^ 2 := by
  rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hD]
  ring

/-- **Theorem 3** (`Perform_PA_LoS.tex:497-506`, Equation `(35)`):
under uniform floor placement `(x_{ui}, y_{ui}) ~ Uniform([0, D] × [0, D])`, the ergodic rate
`ergodicRateSPMU I gamma P D h` equals `(1 / (I D^2)) * (L_3 - L_4)` over `[0, D] × [0, D]`. -/
theorem theorem_ergodicRateSPMU {I : ℕ} (hI : 0 < I) {gamma P D h : ℝ} (hgamma : 0 ≤ gamma)
    (hP : 0 ≤ P) (hD : 0 < D) (hh : 0 < h) :
    ergodicRateSPMU I gamma P D h =
      (1 / ((I : ℝ) * D ^ 2)) *
        ((∫ x_u in (0 : ℝ)..D, ∫ y_u in (0 : ℝ)..D,
            Real.logb 2 ((D / 2 - x_u) ^ 2 + y_u ^ 2 + (h ^ 2 + gamma * P))) -
          (∫ x_u in (0 : ℝ)..D, ∫ y_u in (0 : ℝ)..D,
            Real.logb 2 ((D / 2 - x_u) ^ 2 + y_u ^ 2 + h ^ 2))) := by
  have hI' : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hint1 := integrableOn_logb_add_box (D := D) (a := h ^ 2 + gamma * P) (by positivity)
  have hint2 := integrableOn_logb_add_box (D := D) (a := h ^ 2) (by positivity)
  have hrew : ∀ p : ℝ × ℝ, instRateSPMU I gamma P D h p.1 p.2 =
      (1 / (I : ℝ)) * (Real.logb 2 ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + (h ^ 2 + gamma * P)) -
        Real.logb 2 ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2)) := by
    intro p
    unfold instRateSPMU
    have hd : 0 < (D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2 := by positivity
    have hn : 0 < (D / 2 - p.1) ^ 2 + p.2 ^ 2 + (h ^ 2 + gamma * P) := by positivity
    have hq : 1 + gamma * P / ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2) =
        ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + (h ^ 2 + gamma * P)) /
          ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2) := by
      field_simp [hd.ne']
      ring
    rw [hq, Real.logb_div hn.ne' hd.ne']
  unfold ergodicRateSPMU
  rw [integral_floorAreaMeasure hD]
  simp_rw [hrew, integral_const_mul]
  have hsub : ∫ p in Ioc (0 : ℝ) D ×ˢ Ioc (0 : ℝ) D,
      (Real.logb 2 ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + (h ^ 2 + gamma * P)) -
        Real.logb 2 ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2)) =
      (∫ p in Ioc (0 : ℝ) D ×ˢ Ioc (0 : ℝ) D,
        Real.logb 2 ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + (h ^ 2 + gamma * P))) -
      (∫ p in Ioc (0 : ℝ) D ×ˢ Ioc (0 : ℝ) D,
        Real.logb 2 ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2)) :=
    integral_sub hint1 hint2
  have h1 := setIntegral_prod_Ioc hD (fun p =>
      Real.logb 2 ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + (h ^ 2 + gamma * P))) hint1
  have h2 := setIntegral_prod_Ioc hD (fun p =>
      Real.logb 2 ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2)) hint2
  dsimp only at h1 h2
  rw [hsub, h1, h2]
  field_simp [hI'.ne', hD.ne']

/-! ### Appendix D & Corollary 4: Exact Inner Integral and High-SNR Asymptotic -/

/-- Exact evaluation of the inner `x_{ui}` integral over `[0, D]` around the center `D / 2`
(correcting Equation `(D.2)`, `Perform_PA_LoS.tex:834`). -/
theorem ergodicRateSPMU_innerIntegral_x {D a : ℝ} (hD : 0 < D) (ha : 0 < a) :
    ∫ x_u in (0 : ℝ)..D, Real.logb 2 ((D / 2 - x_u) ^ 2 + a) =
      D * Real.logb 2 (D ^ 2 / 4 + a) +
        (4 / Real.log 2) * Real.sqrt a * Real.arctan (D / (2 * Real.sqrt a)) -
        2 * D / Real.log 2 := by
  have hshift : ∫ x_u in (0 : ℝ)..D, Real.logb 2 ((D / 2 - x_u) ^ 2 + a) =
      ∫ u in (-D / 2)..(D / 2), Real.logb 2 (u ^ 2 + a) := by
    symm
    exact integral_centered_sq_eq_floor (fun s => Real.logb 2 (s + a))
  rw [hshift]
  have hcont : ContinuousOn (fun u : ℝ => Real.logb 2 (u ^ 2 + a)) (uIcc (-D / 2) (D / 2)) := by
    unfold Real.logb
    refine (ContinuousOn.log ?_ (fun u _ => by positivity)).div_const _
    fun_prop
  have heven : ∫ u in (-D / 2)..(D / 2), Real.logb 2 (u ^ 2 + a) =
      2 * ∫ u in (0 : ℝ)..(D / 2), Real.logb 2 (u ^ 2 + a) := by
    have h1 : IntervalIntegrable (fun u : ℝ => Real.logb 2 (u ^ 2 + a)) volume (-D / 2) 0 := by
      refine (hcont.mono ?_).intervalIntegrable
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right (by linarith)
    have h2 : IntervalIntegrable (fun u : ℝ => Real.logb 2 (u ^ 2 + a)) volume 0 (D / 2) := by
      refine (hcont.mono ?_).intervalIntegrable
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_left (by linarith)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hleft : ∫ u in (-D / 2)..(0 : ℝ), Real.logb 2 (u ^ 2 + a) =
        ∫ u in (0 : ℝ)..(D / 2), Real.logb 2 (u ^ 2 + a) := by
      have hcomp := intervalIntegral.integral_comp_neg (fun u : ℝ => Real.logb 2 (u ^ 2 + a))
        (a := -D / 2) (b := 0)
      have hneg : -(-D / 2) = D / 2 := by ring
      simpa [hneg] using hcomp
    rw [← hsplit, hleft, two_mul]
  rw [heven, integral_logb_two_sq_add (D / 2) ha]
  have hdiv : (D / 2) ^ 2 + a = D ^ 2 / 4 + a := by ring
  have harg : (D / 2) / Real.sqrt a = D / (2 * Real.sqrt a) := by ring
  rw [hdiv, harg]
  ring

/-- Exact high-SNR leading asymptotic for the SPMU ergodic rate:
`(1 / (I D^2)) * (D^2 log_2(γ P) - ∫_0^D ∫_0^D log_2((D/2 - x)^2 + y^2 + h^2) dy dx)`. -/
noncomputable def ergodicRateSPMUHighSNRExact (I : ℕ) (gamma P D h : ℝ) : ℝ :=
  (1 / ((I : ℝ) * D ^ 2)) *
    (D ^ 2 * Real.logb 2 (gamma * P) -
      ∫ x_u in (0 : ℝ)..D, ∫ y_u in (0 : ℝ)..D,
        Real.logb 2 ((D / 2 - x_u) ^ 2 + y_u ^ 2 + h ^ 2))

theorem ergodicRateSPMUHighSNRExact_def (I : ℕ) (gamma P D h : ℝ) :
    ergodicRateSPMUHighSNRExact I gamma P D h =
      (1 / ((I : ℝ) * D ^ 2)) *
        (D ^ 2 * Real.logb 2 (gamma * P) -
          ∫ x_u in (0 : ℝ)..D, ∫ y_u in (0 : ℝ)..D,
            Real.logb 2 ((D / 2 - x_u) ^ 2 + y_u ^ 2 + h ^ 2)) := by
  unfold ergodicRateSPMUHighSNRExact
  rfl

/-- Exact high-SNR asymptotic theorem for SPMU (Corollary 4 repair,
`Perform_PA_LoS.tex:510-521`):
`ergodicRateSPMU I gamma P D h - ergodicRateSPMUHighSNRExact I gamma P D h → 0` as `P → ∞`. -/
theorem corollary_ergodicRateSPMU_highSNR_exact {I : ℕ} (hI : 0 < I) {gamma D h : ℝ}
    (hgamma : 0 < gamma) (hD : 0 < D) (hh : 0 < h) :
    Tendsto (fun P => ergodicRateSPMU I gamma P D h -
        ergodicRateSPMUHighSNRExact I gamma P D h) atTop (nhds 0) := by
  have hI' : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hfin : volume (Ioc (0 : ℝ) D ×ˢ Ioc (0 : ℝ) D) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hrew : ∀ᶠ P in atTop,
      ergodicRateSPMU I gamma P D h - ergodicRateSPMUHighSNRExact I gamma P D h =
        (1 / ((I : ℝ) * D ^ 2)) *
          ∫ p : ℝ × ℝ in Ioc 0 D ×ˢ Ioc 0 D,
            Real.logb 2 (1 + ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2) / (gamma * P)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    have hgP : 0 < gamma * P := mul_pos hgamma hP
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        Real.logb 2 (1 + ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2) / (gamma * P)))
        (Icc 0 D ×ˢ Icc 0 D) := by
      unfold Real.logb
      refine (ContinuousOn.log ?_ (fun p _ => by positivity)).div_const _
      refine continuousOn_const.add (ContinuousOn.div ?_ continuousOn_const fun _ _ => hgP.ne')
      fun_prop
    have hint1 := integrableOn_logb_add_box (D := D) (a := h ^ 2 + gamma * P) (by positivity)
    have hint_diff : IntegrableOn (fun p : ℝ × ℝ =>
        Real.logb 2 (1 + ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2) / (gamma * P)))
        (Ioc 0 D ×ˢ Ioc 0 D) volume :=
      (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hconst_int : ∫ _p : ℝ × ℝ in Ioc (0 : ℝ) D ×ˢ Ioc (0 : ℝ) D, Real.logb 2 (gamma * P) =
        D ^ 2 * Real.logb 2 (gamma * P) := by
      rw [setIntegral_const, smul_eq_mul, volume_real_square hD.le]
    have heq_f : ∀ p : ℝ × ℝ,
        Real.logb 2 ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + (h ^ 2 + gamma * P)) =
          Real.logb 2 (gamma * P) +
            Real.logb 2 (1 + ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2) / (gamma * P)) := by
      intro p
      have hpos : 0 < 1 + ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2) / (gamma * P) := by positivity
      have hm : (D / 2 - p.1) ^ 2 + p.2 ^ 2 + (h ^ 2 + gamma * P) =
          (gamma * P) * (1 + ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2) / (gamma * P)) := by
        field_simp [hgP.ne']
        ring
      rw [hm, Real.logb_mul hgP.ne' hpos.ne']
    rw [theorem_ergodicRateSPMU hI hgamma.le hP.le hD hh]
    unfold ergodicRateSPMUHighSNRExact
    have hfub1 := (setIntegral_prod_Ioc hD (fun p : ℝ × ℝ =>
        Real.logb 2 ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + (h ^ 2 + gamma * P))) hint1).symm
    dsimp only at hfub1
    have hsplit : ∫ p in Ioc (0 : ℝ) D ×ˢ Ioc (0 : ℝ) D,
        Real.logb 2 ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + (h ^ 2 + gamma * P)) =
        D ^ 2 * Real.logb 2 (gamma * P) +
          ∫ p in Ioc (0 : ℝ) D ×ˢ Ioc (0 : ℝ) D,
            Real.logb 2 (1 + ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2) / (gamma * P)) := by
      simp_rw [heq_f]
      rw [integral_add (integrableOn_const (hs := hfin)) hint_diff, hconst_int]
    rw [hfub1, hsplit]
    ring
  refine Tendsto.congr' (Filter.EventuallyEq.symm hrew) ?_
  set M := (D / 2) ^ 2 + D ^ 2 + h ^ 2
  have hnonneg_all : ∀ᶠ P in atTop,
      0 ≤ (1 / ((I : ℝ) * D ^ 2)) *
        ∫ p : ℝ × ℝ in Ioc 0 D ×ˢ Ioc 0 D,
          Real.logb 2 (1 + ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2) / (gamma * P)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    have hgP : 0 < gamma * P := mul_pos hgamma hP
    refine mul_nonneg (by positivity) ?_
    refine setIntegral_nonneg (MeasurableSet.prod measurableSet_Ioc measurableSet_Ioc) ?_
    intro p _
    exact Real.logb_nonneg (by norm_num) (by linarith [div_nonneg (by positivity :
      0 ≤ (D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2) hgP.le])
  have hbound : ∀ᶠ P in atTop,
      (1 / ((I : ℝ) * D ^ 2)) *
        ∫ p : ℝ × ℝ in Ioc 0 D ×ˢ Ioc 0 D,
          Real.logb 2 (1 + ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2) / (gamma * P)) ≤
        (1 / (I : ℝ)) * Real.logb 2 (1 + M / (gamma * P)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    have hgP : 0 < gamma * P := mul_pos hgamma hP
    have hle : ∀ p ∈ Ioc (0 : ℝ) D ×ˢ Ioc (0 : ℝ) D,
        Real.logb 2 (1 + ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2) / (gamma * P)) ≤
          Real.logb 2 (1 + M / (gamma * P)) := by
      intro p hp
      have hx : |D / 2 - p.1| ≤ D / 2 := by
        rw [abs_le]
        constructor <;> linarith [hp.1.1, hp.1.2]
      have hx2 : (D / 2 - p.1) ^ 2 ≤ (D / 2) ^ 2 := by
        nlinarith [abs_le.mp hx]
      have hy2 : p.2 ^ 2 ≤ D ^ 2 := by
        nlinarith [hp.2.1, hp.2.2]
      refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
      have hnum : (D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2 ≤ M := by
        dsimp [M]
        linarith
      linarith [div_le_div_of_nonneg_right hnum hgP.le]
    have hci : IntegrableOn (fun _ : ℝ × ℝ => Real.logb 2 (1 + M / (gamma * P)))
        (Ioc 0 D ×ˢ Ioc 0 D) volume := integrableOn_const (hs := hfin)
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        Real.logb 2 (1 + ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2) / (gamma * P)))
        (Icc 0 D ×ˢ Icc 0 D) := by
      unfold Real.logb
      refine (ContinuousOn.log ?_ (fun p _ => by positivity)).div_const _
      refine continuousOn_const.add (ContinuousOn.div ?_ continuousOn_const fun _ _ => hgP.ne')
      fun_prop
    have hi : IntegrableOn (fun p : ℝ × ℝ =>
        Real.logb 2 (1 + ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2) / (gamma * P)))
        (Ioc 0 D ×ˢ Ioc 0 D) volume :=
      (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hmono := setIntegral_mono_on hi hci
      (MeasurableSet.prod measurableSet_Ioc measurableSet_Ioc) hle
    have hconst_eval : ∫ _p : ℝ × ℝ in Ioc (0 : ℝ) D ×ˢ Ioc (0 : ℝ) D,
        Real.logb 2 (1 + M / (gamma * P)) = D ^ 2 * Real.logb 2 (1 + M / (gamma * P)) := by
      rw [setIntegral_const, smul_eq_mul, volume_real_square hD.le]
    have hint_le : ∫ p : ℝ × ℝ in Ioc 0 D ×ˢ Ioc 0 D,
        Real.logb 2 (1 + ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2) / (gamma * P)) ≤
        D ^ 2 * Real.logb 2 (1 + M / (gamma * P)) := by linarith
    have hscaled := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 1 / ((I : ℝ) * D ^ 2))
    have hsimp : 1 / ((I : ℝ) * D ^ 2) * (D ^ 2 * Real.logb 2 (1 + M / (gamma * P))) =
        (1 / (I : ℝ)) * Real.logb 2 (1 + M / (gamma * P)) := by
      field_simp [hD.ne']
    linarith
  have hupper : Tendsto (fun P : ℝ => (1 / (I : ℝ)) * Real.logb 2 (1 + M / (gamma * P)))
      atTop (nhds 0) := by
    have hlog : Tendsto (fun P : ℝ => Real.log (1 + M / (gamma * P)))
        atTop (nhds (Real.log 1)) := by
      refine (Real.continuousAt_log one_ne_zero).tendsto.comp ?_
      have h0 : Tendsto (fun P : ℝ => M / (gamma * P)) atTop (nhds 0) :=
        (tendsto_const_nhds (x := M)).div_atTop (tendsto_id.const_mul_atTop hgamma)
      simpa using h0.const_add 1
    rw [Real.log_one] at hlog
    have hlogb : Tendsto (fun P : ℝ => Real.logb 2 (1 + M / (gamma * P))) atTop (nhds 0) := by
      simpa [Real.logb] using hlog.div_const (Real.log 2)
    simpa using hlogb.const_mul (1 / (I : ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper hnonneg_all hbound

/-- Printed approximation in Equation `(36)` (`Perform_PA_LoS.tex:512`), which contains an extra
factor `I` inside the square root and omits `1 / I` on the second term, making the formula
strictly negative for large `h / D` (e.g., `I = 2, D = 1, h = 10, γ = 1, P = 1`) and strictly
below the true SPMU ergodic rate by a positive constant gap for all positive parameters. -/
noncomputable def ergodicRateSPMUPrintedApprox (I : ℕ) (gamma P D h : ℝ) : ℝ :=
  (1 / (I : ℝ)) * Real.logb 2 (1 + gamma * P / (2 * D ^ 2 + h ^ 2)) -
    Real.sqrt (4 * (I : ℝ) * D ^ 2 + h ^ 2) / (D * Real.log 2) *
      Real.arctan (D / Real.sqrt (4 * D ^ 2 + h ^ 2))

theorem ergodicRateSPMUPrintedApprox_def (I : ℕ) (gamma P D h : ℝ) :
    ergodicRateSPMUPrintedApprox I gamma P D h =
      (1 / (I : ℝ)) * Real.logb 2 (1 + gamma * P / (2 * D ^ 2 + h ^ 2)) -
        Real.sqrt (4 * (I : ℝ) * D ^ 2 + h ^ 2) / (D * Real.log 2) *
          Real.arctan (D / Real.sqrt (4 * D ^ 2 + h ^ 2)) := by
  unfold ergodicRateSPMUPrintedApprox
  rfl

private theorem arctan_gt_one_div_fifteen_of_ge {x : ℝ} (hx : (1 : ℝ) / 11 ≤ x) :
    (1 : ℝ) / 15 < Real.arctan x := by
  have hmono : Real.arctan (1 / 11) ≤ Real.arctan x := Real.arctan_strictMono.monotone hx
  have htan_lt : Real.tan ((1 : ℝ) / 15) < 1 / 11 := by
    have hcos_lb : (1 : ℝ) - ((1 : ℝ) / 15) ^ 2 / 2 ≤ Real.cos ((1 : ℝ) / 15) :=
      Real.one_sub_sq_div_two_le_cos
    have hsin_ub : Real.sin ((1 : ℝ) / 15) ≤ (1 : ℝ) / 15 :=
      Real.sin_le (by norm_num)
    have hcos_pos : (0.99 : ℝ) < Real.cos ((1 : ℝ) / 15) := by linarith
    rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ (by linarith)]
    linarith
  have hmem : (1 : ℝ) / 15 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    exact ⟨by linarith, by linarith⟩
  have h1 : (1 : ℝ) / 15 < Real.arctan (1 / 11) := by
    rw [← Real.arctan_tan hmem.1 hmem.2]
    exact Real.arctan_strictMono htan_lt
  exact lt_of_lt_of_le h1 hmono

private theorem integrableOn_instRateSPMU (I : ℕ) {gamma P D h : ℝ}
    (hgamma : 0 ≤ gamma) (hP : 0 ≤ P) (hh : 0 < h) :
    IntegrableOn (fun p : ℝ × ℝ => instRateSPMU I gamma P D h p.1 p.2)
      (Ioc 0 D ×ˢ Ioc 0 D) volume := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ => instRateSPMU I gamma P D h p.1 p.2)
      (Icc 0 D ×ˢ Icc 0 D) := by
    simp_rw [instRateSPMU_def]
    unfold Real.logb
    refine ContinuousOn.mul continuousOn_const ?_
    refine (ContinuousOn.log ?_ (fun p _ => by positivity)).div_const _
    refine continuousOn_const.add (continuousOn_const.div ?_ (fun p _ => by positivity))
    fun_prop
  exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem ergodicRateSPMUPrintedApprox_neg_counterexample :
    ergodicRateSPMUPrintedApprox 2 1 1 1 10 < 0 ∧
      0 < ergodicRateSPMU 2 1 1 1 10 := by
  constructor
  · unfold ergodicRateSPMUPrintedApprox
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hlog2_lt : Real.log 2 < 0.7 := by
      have := Real.log_two_lt_d9
      linarith
    have hlog_ub : Real.logb 2 (1 + 1 * 1 / (2 * (1 : ℝ) ^ 2 + 10 ^ 2)) < 0.02 := by
      have harg : 1 + 1 * 1 / (2 * (1 : ℝ) ^ 2 + 10 ^ 2) = 103 / 102 := by norm_num
      rw [harg, Real.logb]
      have hlog1 : Real.log (103 / 102) ≤ 1 / 102 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 103 / 102)
        linarith
      rw [div_lt_iff₀ hlog2_pos]
      nlinarith
    have harctan_lb : (1 : ℝ) / 15 < Real.arctan (1 / Real.sqrt (4 * (1 : ℝ) ^ 2 + 10 ^ 2)) := by
      apply arctan_gt_one_div_fifteen_of_ge
      have hsqrt_le : Real.sqrt (4 * (1 : ℝ) ^ 2 + 10 ^ 2) ≤ 11 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hsqrt_le
    have hsqrt2_lb : (10 : ℝ) ≤ Real.sqrt (4 * ((2 : ℕ) : ℝ) * (1 : ℝ) ^ 2 + 10 ^ 2) := by
      rw [Real.le_sqrt' (by norm_num)]
      norm_num
    have hsub_lb : (10 : ℝ) / 0.7 * (1 / 15) <
        Real.sqrt (4 * ((2 : ℕ) : ℝ) * 1 ^ 2 + 10 ^ 2) / (1 * Real.log 2) *
          Real.arctan (1 / Real.sqrt (4 * 1 ^ 2 + 10 ^ 2)) := by
      have hratio_lb : (10 : ℝ) / 0.7 <
          Real.sqrt (4 * ((2 : ℕ) : ℝ) * 1 ^ 2 + 10 ^ 2) / (1 * Real.log 2) := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
        have h10_lt : 10 * Real.log 2 < 10 * 0.7 := mul_lt_mul_of_pos_left hlog2_lt (by norm_num)
        have h7_le : (0.7 : ℝ) * 10 ≤
            0.7 * Real.sqrt (4 * ((2 : ℕ) : ℝ) * 1 ^ 2 + 10 ^ 2) :=
          mul_le_mul_of_nonneg_left hsqrt2_lb (by norm_num)
        linarith
      have hpos_r : 0 < Real.sqrt (4 * ((2 : ℕ) : ℝ) * 1 ^ 2 + 10 ^ 2) / (1 * Real.log 2) := by
        positivity
      nlinarith
    norm_num at hlog_ub hsub_lb ⊢
    linarith
  · unfold ergodicRateSPMU
    rw [integral_floorAreaMeasure (by norm_num : (0 : ℝ) < 1)]
    apply mul_pos (by positivity)
    have hint : IntegrableOn (fun p : ℝ × ℝ => instRateSPMU 2 1 1 1 10 p.1 p.2)
        (Ioc 0 1 ×ˢ Ioc 0 1) volume :=
      integrableOn_instRateSPMU 2 (by norm_num) (by norm_num) (by norm_num)
    have hlb : ∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
        (1 / 2 : ℝ) * Real.logb 2 (1 + 1 / 102) ≤ instRateSPMU 2 1 1 1 10 p.1 p.2 := by
      intro p hp
      unfold instRateSPMU
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
      have hx : (1 / 2 - p.1) ^ 2 ≤ 1 / 4 := by
        nlinarith [hp.1.1, hp.1.2]
      have hy : p.2 ^ 2 ≤ 1 := by
        nlinarith [hp.2.1, hp.2.2]
      have hden_le : (1 / 2 - p.1) ^ 2 + p.2 ^ 2 + 10 ^ 2 ≤ 102 := by linarith
      have hden_pos : 0 < (1 / 2 - p.1) ^ 2 + p.2 ^ 2 + 10 ^ 2 := by positivity
      have hdiv : 1 / 102 ≤ (1 : ℝ) * 1 / ((1 / 2 - p.1) ^ 2 + p.2 ^ 2 + 10 ^ 2) := by
        rw [one_mul]
        exact one_div_le_one_div_of_le hden_pos hden_le
      linarith
    have hfin : volume (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hci : IntegrableOn (fun _ : ℝ × ℝ => (1 / 2 : ℝ) * Real.logb 2 (1 + 1 / 102))
        (Ioc 0 1 ×ˢ Ioc 0 1) volume := integrableOn_const (hs := hfin)
    have hmono := setIntegral_mono_on hci hint
      (MeasurableSet.prod measurableSet_Ioc measurableSet_Ioc) hlb
    have hc_eval : ∫ _p : ℝ × ℝ in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
        (1 / 2 : ℝ) * Real.logb 2 (1 + 1 / 102) =
        (1 / 2 : ℝ) * Real.logb 2 (1 + 1 / 102) := by
      rw [setIntegral_const, smul_eq_mul, volume_real_square (by norm_num : (0 : ℝ) ≤ 1)]
      ring
    have hpos_lb : 0 < (1 / 2 : ℝ) * Real.logb 2 (1 + 1 / 102) :=
      mul_pos (by norm_num) (Real.logb_pos (by norm_num) (by norm_num))
    linarith

/-- Universal refutation of Equation `(36)` (`Perform_PA_LoS.tex:512`): for every `I ≥ 1` and
`γ, P, D, h > 0`, the true SPMU ergodic rate strictly exceeds `ergodicRateSPMUPrintedApprox` by at
least its subtracted arctangent term. -/
theorem ergodicRateSPMUPrintedApprox_lt_ergodicRateSPMU {I : ℕ} (hI : 0 < I)
    {gamma P D h : ℝ} (hgamma : 0 < gamma) (hP : 0 < P) (hD : 0 < D) (hh : 0 < h) :
    ergodicRateSPMUPrintedApprox I gamma P D h +
      Real.sqrt (4 * (I : ℝ) * D ^ 2 + h ^ 2) / (D * Real.log 2) *
        Real.arctan (D / Real.sqrt (4 * D ^ 2 + h ^ 2)) <
      ergodicRateSPMU I gamma P D h := by
  have hI' : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  let c : ℝ := (1 / (I : ℝ)) * Real.logb 2 (1 + gamma * P / (2 * D ^ 2 + h ^ 2))
  have hc_eq :
      ergodicRateSPMUPrintedApprox I gamma P D h +
        Real.sqrt (4 * (I : ℝ) * D ^ 2 + h ^ 2) / (D * Real.log 2) *
          Real.arctan (D / Real.sqrt (4 * D ^ 2 + h ^ 2)) = c := by
    unfold ergodicRateSPMUPrintedApprox
    dsimp [c]
    ring
  rw [hc_eq]
  unfold ergodicRateSPMU
  rw [integral_floorAreaMeasure hD]
  have hint : IntegrableOn (fun p : ℝ × ℝ => instRateSPMU I gamma P D h p.1 p.2)
      (Ioc 0 D ×ˢ Ioc 0 D) volume :=
    integrableOn_instRateSPMU I hgamma.le hP.le hh
  have hlb_pt : ∀ p ∈ Ioc (0 : ℝ) D ×ˢ Ioc (0 : ℝ) D,
      c < instRateSPMU I gamma P D h p.1 p.2 := by
    intro p hp
    dsimp [c]
    rw [instRateSPMU_def]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    refine Real.logb_lt_logb (by norm_num) (by positivity) ?_
    have hx : |D / 2 - p.1| ≤ D / 2 := by
      rw [abs_le]
      constructor <;> linarith [hp.1.1, hp.1.2]
    have hx2 : (D / 2 - p.1) ^ 2 ≤ (D / 2) ^ 2 := by
      nlinarith [abs_le.mp hx]
    have hy2 : p.2 ^ 2 ≤ D ^ 2 := by nlinarith [hp.2.1, hp.2.2]
    have hden_pos : 0 < (D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2 := by positivity
    have hden_lt : (D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2 < 2 * D ^ 2 + h ^ 2 := by
      nlinarith [sq_pos_of_pos hD]
    have hfrac : gamma * P / (2 * D ^ 2 + h ^ 2) <
        gamma * P / ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2) :=
      div_lt_div_of_pos_left (mul_pos hgamma hP) hden_pos hden_lt
    linarith
  have hgap : (1 / (I : ℝ)) *
      Real.logb 2 (1 + gamma * P / ((5 / 4 : ℝ) * D ^ 2 + h ^ 2)) - c > 0 := by
    dsimp [c]
    have h1 : Real.logb 2 (1 + gamma * P / (2 * D ^ 2 + h ^ 2)) <
        Real.logb 2 (1 + gamma * P / ((5 / 4 : ℝ) * D ^ 2 + h ^ 2)) := by
      refine Real.logb_lt_logb (by norm_num) (by positivity) ?_
      have hden_pos : 0 < (5 / 4 : ℝ) * D ^ 2 + h ^ 2 := by positivity
      have hden_lt : (5 / 4 : ℝ) * D ^ 2 + h ^ 2 < 2 * D ^ 2 + h ^ 2 := by
        nlinarith [sq_pos_of_pos hD]
      linarith [div_lt_div_of_pos_left (mul_pos hgamma hP) hden_pos hden_lt]
    nlinarith [mul_lt_mul_of_pos_left h1 (by positivity : 0 < 1 / (I : ℝ))]
  let c' : ℝ := (1 / (I : ℝ)) * Real.logb 2 (1 + gamma * P / ((5 / 4 : ℝ) * D ^ 2 + h ^ 2))
  have hle_pt : ∀ p ∈ Ioc (0 : ℝ) D ×ˢ Ioc (0 : ℝ) D,
      c' ≤ instRateSPMU I gamma P D h p.1 p.2 := by
    intro p hp
    dsimp [c']
    rw [instRateSPMU_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
    have hx : |D / 2 - p.1| ≤ D / 2 := by
      rw [abs_le]
      constructor <;> linarith [hp.1.1, hp.1.2]
    have hx2 : (D / 2 - p.1) ^ 2 ≤ (D / 2) ^ 2 := by
      nlinarith [abs_le.mp hx]
    have hy2 : p.2 ^ 2 ≤ D ^ 2 := by nlinarith [hp.2.1, hp.2.2]
    have hden_pos : 0 < (D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2 := by positivity
    have hden_le : (D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2 ≤ (5 / 4 : ℝ) * D ^ 2 + h ^ 2 := by
      linarith
    linarith [div_le_div_of_nonneg_left (mul_nonneg hgamma.le hP.le) hden_pos hden_le]
  have hfin : volume (Ioc (0 : ℝ) D ×ˢ Ioc (0 : ℝ) D) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hci : IntegrableOn (fun _ : ℝ × ℝ => c') (Ioc 0 D ×ˢ Ioc 0 D) volume :=
    integrableOn_const (hs := hfin)
  have hmono := setIntegral_mono_on hci hint
    (MeasurableSet.prod measurableSet_Ioc measurableSet_Ioc) hle_pt
  have hc_eval : ∫ _p : ℝ × ℝ in Ioc (0 : ℝ) D ×ˢ Ioc (0 : ℝ) D, c' = D ^ 2 * c' := by
    rw [setIntegral_const, smul_eq_mul, volume_real_square hD.le]
  have hscaled : c' ≤ (D ^ 2)⁻¹ * ∫ p in Ioc (0 : ℝ) D ×ˢ Ioc (0 : ℝ) D,
      instRateSPMU I gamma P D h p.1 p.2 := by
    have h1 := mul_le_mul_of_nonneg_left (hc_eval ▸ hmono) (by positivity : 0 ≤ (D ^ 2)⁻¹)
    have h2 : (D ^ 2)⁻¹ * (D ^ 2 * c') = c' := by field_simp [hD.ne']
    linarith
  linarith

/-- Non-asymptoticity of Equation `(36)` (`Perform_PA_LoS.tex:512`): for all `I ≥ 1` and
`γ, D, h > 0`, `ergodicRateSPMU I γ P D h - ergodicRateSPMUPrintedApprox I γ P D h` does not
converge to `0` as `P → ∞`. -/
theorem ergodicRateSPMUPrintedApprox_not_asymptotic {I : ℕ} (hI : 0 < I)
    {gamma D h : ℝ} (hgamma : 0 < gamma) (hD : 0 < D) (hh : 0 < h) :
    ¬ Tendsto (fun P => ergodicRateSPMU I gamma P D h - ergodicRateSPMUPrintedApprox I gamma P D h)
        atTop (nhds 0) := by
  intro ht
  set gap : ℝ := Real.sqrt (4 * (I : ℝ) * D ^ 2 + h ^ 2) / (D * Real.log 2) *
    Real.arctan (D / Real.sqrt (4 * D ^ 2 + h ^ 2))
  have hgap_pos : 0 < gap := by
    have harg : 0 < D / Real.sqrt (4 * D ^ 2 + h ^ 2) := by positivity
    have harctan : 0 < Real.arctan (D / Real.sqrt (4 * D ^ 2 + h ^ 2)) :=
      Real.arctan_pos.mpr harg
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [gap]
    positivity
  have hev_lt : ∀ᶠ P in atTop,
      ergodicRateSPMU I gamma P D h - ergodicRateSPMUPrintedApprox I gamma P D h < gap :=
    ht.eventually (eventually_lt_nhds hgap_pos)
  obtain ⟨P, hP_lt, hP_pos⟩ := (hev_lt.and (eventually_gt_atTop (0 : ℝ))).exists
  have hgt := ergodicRateSPMUPrintedApprox_lt_ergodicRateSPMU hI hgamma hP_pos hD hh
  linarith

/-! ### Proposition 7 & Proposition 8: SPSU vs SPMU Comparison and SPMU High-SNR Slope -/

/-- **Proposition 7** (`Perform_PA_LoS.tex:524-529`, Appendix E):
for any `I ≥ 1`, `γ > 0`, `P > 0`, `D > 0`, `h > 0`, the exact SPSU ergodic rate strictly exceeds
the exact SPMU ergodic rate: `ergodicRateSPMU I gamma P D h < ergodicRateSPSU I gamma P D h`.
(In `Perform_PA_LoS.tex:525`, the printed sentence writes "SPSU ... than that of the SPSU
scenario", a typographical label swap resolved by Remark 6 and Appendix E.) -/
theorem proposition_spsu_gt_spmu_rate {I : ℕ} (hI : 0 < I) {gamma P D h : ℝ}
    (hgamma : 0 < gamma) (hP : 0 < P) (hD : 0 < D) (hh : 0 < h) :
    ergodicRateSPMU I gamma P D h < ergodicRateSPSU I gamma P D h := by
  have hI' : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  rw [← theorem_ergodicRateSPSU hI hgamma.le hP.le hD hh]
  unfold ergodicRateSPMU
  have hint1 : IntegrableOn (fun p : ℝ × ℝ => instRateSPMU I gamma P D h p.1 p.2)
      (Ioc 0 D ×ˢ Ioc 0 D) volume :=
    integrableOn_instRateSPMU I hgamma.le hP.le hh
  have hcont2 : ContinuousOn (fun p : ℝ × ℝ => instRateSPSU I gamma P h p.2)
      (Icc 0 D ×ˢ Icc 0 D) := by
    simp_rw [instRateSPSU_def]
    unfold Real.logb
    refine ContinuousOn.mul continuousOn_const ?_
    refine (ContinuousOn.log ?_ (fun p _ => by positivity)).div_const _
    refine continuousOn_const.add (continuousOn_const.div ?_ (fun p _ => by positivity))
    fun_prop
  have hint2 : IntegrableOn (fun p : ℝ × ℝ => instRateSPSU I gamma P h p.2)
      (Ioc 0 D ×ˢ Ioc 0 D) volume :=
    (hcont2.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [integral_floorAreaMeasure hD]
  have hspsu_2d : ∫ y, instRateSPSU I gamma P h y ∂floorCoordMeasure D =
      (D ^ 2)⁻¹ * ∫ p : ℝ × ℝ in Ioc 0 D ×ˢ Ioc 0 D, instRateSPSU I gamma P h p.2 := by
    rw [integral_floorCoordMeasure hD]
    have hfub := setIntegral_prod_Ioc hD (fun p : ℝ × ℝ => instRateSPSU I gamma P h p.2) hint2
    dsimp only at hfub
    rw [hfub, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp [hD.ne']
  rw [hspsu_2d]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have hdiff_int : IntegrableOn (fun p : ℝ × ℝ =>
      instRateSPSU I gamma P h p.2 - instRateSPMU I gamma P D h p.1 p.2)
      (Ioc 0 D ×ˢ Ioc 0 D) volume := hint2.sub hint1
  have hnonneg : ∀ p ∈ Ioc (0 : ℝ) D ×ˢ Ioc (0 : ℝ) D,
      0 ≤ instRateSPSU I gamma P h p.2 - instRateSPMU I gamma P D h p.1 p.2 := by
    intro p _
    rw [instRateSPSU_def, instRateSPMU_def]
    have hd1 : 0 < p.2 ^ 2 + h ^ 2 := by positivity
    have hd2 : p.2 ^ 2 + h ^ 2 ≤ (D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2 := by
      nlinarith [sq_nonneg (D / 2 - p.1)]
    have hlog_le : Real.logb 2 (1 + gamma * P / ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2)) ≤
        Real.logb 2 (1 + gamma * P / (p.2 ^ 2 + h ^ 2)) := by
      refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
      linarith [div_le_div_of_nonneg_left (mul_nonneg hgamma.le hP.le) hd1 hd2]
    have hdiff_nonneg : 0 ≤ Real.logb 2 (1 + gamma * P / (p.2 ^ 2 + h ^ 2)) -
        Real.logb 2 (1 + gamma * P / ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2)) :=
      sub_nonneg.mpr hlog_le
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (I : ℝ)) hdiff_nonneg]
  let lb : ℝ :=
    Real.logb 2 (1 + gamma * P * (D / 4) ^ 2 /
        (((D / 2) ^ 2 + D ^ 2 + h ^ 2 + gamma * P) * (D ^ 2 + h ^ 2))) / (I : ℝ)
  have hlb_pos : 0 < lb := by
    dsimp [lb]
    apply div_pos _ hI'
    apply Real.logb_pos (by norm_num)
    have hq : 0 < gamma * P * (D / 4) ^ 2 /
        (((D / 2) ^ 2 + D ^ 2 + h ^ 2 + gamma * P) * (D ^ 2 + h ^ 2)) := by positivity
    linarith
  have hsub_lb : ∀ p ∈ Ioc (0 : ℝ) (D / 4) ×ˢ Ioc (0 : ℝ) D,
      lb ≤ instRateSPSU I gamma P h p.2 - instRateSPMU I gamma P D h p.1 p.2 := by
    intro p hp
    rw [instRateSPSU_def, instRateSPMU_def]
    set A := p.2 ^ 2 + h ^ 2
    set B := (D / 2 - p.1) ^ 2
    set c := gamma * P
    have hc : 0 < c := mul_pos hgamma hP
    have hA : 0 < A := by positivity
    have hB0 : 0 ≤ B := sq_nonneg _
    have hB : (D / 4) ^ 2 ≤ B := by
      have h1 : D / 4 ≤ D / 2 - p.1 := by linarith [hp.1.1, hp.1.2]
      dsimp [B]
      nlinarith
    have hA_le : A ≤ D ^ 2 + h ^ 2 := by
      dsimp [A]
      nlinarith [hp.2.1, hp.2.2]
    have hB_le : B ≤ (D / 2) ^ 2 := by
      have hx : |D / 2 - p.1| ≤ D / 2 := by
        rw [abs_le]
        constructor <;> linarith [hp.1.1, hp.1.2]
      dsimp [B]
      nlinarith [abs_le.mp hx]
    have hnum1 : 0 < 1 + c / A := by positivity
    have hnum2 : 0 < 1 + c / (B + A) := by positivity
    have hquot : (1 + c / A) / (1 + c / (B + A)) =
        1 + c * B / ((B + A + c) * A) := by
      field_simp [hA.ne', (by positivity : B + A ≠ 0), (by positivity : B + A + c ≠ 0)]
      ring
    have hlog_eq : Real.logb 2 (1 + c / A) - Real.logb 2 (1 + c / (B + A)) =
        Real.logb 2 (1 + c * B / ((B + A + c) * A)) := by
      rw [← Real.logb_div hnum1.ne' hnum2.ne', hquot]
    have hden_ub : (B + A + c) * A ≤
        ((D / 2) ^ 2 + D ^ 2 + h ^ 2 + c) * (D ^ 2 + h ^ 2) :=
      mul_le_mul (by linarith) hA_le hA.le (by positivity)
    have hfrac_lb : c * (D / 4) ^ 2 /
        (((D / 2) ^ 2 + D ^ 2 + h ^ 2 + c) * (D ^ 2 + h ^ 2)) ≤
        c * B / ((B + A + c) * A) := by
      have h1 : c * (D / 4) ^ 2 ≤ c * B := mul_le_mul_of_nonneg_left hB hc.le
      have h2 := div_le_div_of_nonneg_right h1 (by positivity :
        0 ≤ ((D / 2) ^ 2 + D ^ 2 + h ^ 2 + c) * (D ^ 2 + h ^ 2))
      have h3 : c * B / (((D / 2) ^ 2 + D ^ 2 + h ^ 2 + c) * (D ^ 2 + h ^ 2)) ≤
          c * B / ((B + A + c) * A) :=
        div_le_div_of_nonneg_left (mul_nonneg hc.le hB0) (by positivity) hden_ub
      linarith
    have hlog_lb : lb * (I : ℝ) ≤ Real.logb 2 (1 + c / A) - Real.logb 2 (1 + c / (B + A)) := by
      have hlb_mul : lb * (I : ℝ) = Real.logb 2 (1 + c * (D / 4) ^ 2 /
          (((D / 2) ^ 2 + D ^ 2 + h ^ 2 + c) * (D ^ 2 + h ^ 2))) := by
        dsimp [lb, c]
        field_simp [hI'.ne']
      rw [hlb_mul, hlog_eq]
      refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
      linarith
    have hrew : (1 / (I : ℝ)) * Real.logb 2 (1 + gamma * P / (p.2 ^ 2 + h ^ 2)) -
        (1 / (I : ℝ)) * Real.logb 2 (1 + gamma * P / ((D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2)) =
        (Real.logb 2 (1 + c / A) - Real.logb 2 (1 + c / (B + A))) / (I : ℝ) := by
      dsimp [A, B, c]
      have hBA : (D / 2 - p.1) ^ 2 + (p.2 ^ 2 + h ^ 2) = (D / 2 - p.1) ^ 2 + p.2 ^ 2 + h ^ 2 := by
        ring
      rw [hBA]
      ring
    rw [hrew, le_div_iff₀ hI']
    exact hlog_lb
  have hsub_set : Ioc (0 : ℝ) (D / 4) ×ˢ Ioc (0 : ℝ) D ⊆ Ioc (0 : ℝ) D ×ˢ Ioc (0 : ℝ) D :=
    prod_mono (Ioc_subset_Ioc_right (by linarith)) Subset.rfl
  have hsub_meas : MeasurableSet (Ioc (0 : ℝ) (D / 4) ×ˢ Ioc (0 : ℝ) D) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  have hsub_int : IntegrableOn (fun p : ℝ × ℝ =>
      instRateSPSU I gamma P h p.2 - instRateSPMU I gamma P D h p.1 p.2)
      (Ioc (0 : ℝ) (D / 4) ×ˢ Ioc (0 : ℝ) D) volume :=
    hdiff_int.mono_set hsub_set
  have hfin_sub : volume (Ioc (0 : ℝ) (D / 4) ×ˢ Ioc (0 : ℝ) D) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc, sub_zero,
      sub_zero]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hci : IntegrableOn (fun _ : ℝ × ℝ => lb) (Ioc (0 : ℝ) (D / 4) ×ˢ Ioc (0 : ℝ) D) volume :=
    integrableOn_const (hs := hfin_sub)
  have hmono_sub := setIntegral_mono_on hci hsub_int hsub_meas hsub_lb
  have hci_eval : ∫ _p : ℝ × ℝ in Ioc (0 : ℝ) (D / 4) ×ˢ Ioc (0 : ℝ) D, lb =
      (D / 4) * D * lb := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc, sub_zero, sub_zero, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hD.le]
  have hsub_pos : 0 < ∫ p : ℝ × ℝ in Ioc (0 : ℝ) (D / 4) ×ˢ Ioc (0 : ℝ) D,
      (instRateSPSU I gamma P h p.2 - instRateSPMU I gamma P D h p.1 p.2) := by
    have : 0 < (D / 4) * D * lb := mul_pos (mul_pos (by linarith) hD) hlb_pos
    linarith
  have hnonneg_ae : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) D ×ˢ Ioc (0 : ℝ) D)] fun p =>
      instRateSPSU I gamma P h p.2 - instRateSPMU I gamma P D h p.1 p.2 :=
    (ae_restrict_mem (MeasurableSet.prod measurableSet_Ioc measurableSet_Ioc)).mono
      fun p hp => hnonneg p hp
  have hset_le := setIntegral_mono_set hdiff_int hnonneg_ae hsub_set.eventuallySubset
  have hpos_int : 0 < ∫ p : ℝ × ℝ in Ioc (0 : ℝ) D ×ˢ Ioc (0 : ℝ) D,
      (instRateSPSU I gamma P h p.2 - instRateSPMU I gamma P D h p.1 p.2) :=
    lt_of_lt_of_le hsub_pos hset_le
  rw [integral_sub hint2 hint1] at hpos_int
  linarith

/-- Sum-rate comparison for Proposition 7 across `I` users with positive powers `P : Fin I → ℝ`. -/
theorem proposition_spsu_gt_spmu_sumRate {I : ℕ} (hI : 0 < I) {gamma D h : ℝ}
    (hgamma : 0 < gamma) (hD : 0 < D) (hh : 0 < h) {P : Fin I → ℝ} (hP : ∀ i, 0 < P i) :
    (∑ i : Fin I, ergodicRateSPMU I gamma (P i) D h) <
      ∑ i : Fin I, ergodicRateSPSU I gamma (P i) D h := by
  have hne : Nonempty (Fin I) := ⟨⟨0, hI⟩⟩
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    fun i _ => proposition_spsu_gt_spmu_rate hI hgamma (hP i) hD hh

/-- **Proposition 8** (Equation `(37)`, `Perform_PA_LoS.tex:536-544`):
the high-SNR slope `Λ_{i,A1} = lim_{P_i → ∞} ergodicRateSPMU I gamma P D h / log_2(1 + P / σ^2)`
equals `1 / I`. -/
theorem proposition_highSNRSlope_SPMU {I : ℕ} (hI : 0 < I) {gamma D h sigma : ℝ}
    (hgamma : 0 < gamma) (hD : 0 < D) (hh : 0 < h) (hsigma : 0 < sigma) :
    Tendsto (fun P => ergodicRateSPMU I gamma P D h / Real.logb 2 (1 + P / sigma ^ 2))
      atTop (nhds (1 / (I : ℝ))) := by
  have hI' : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hb : 0 < (sigma ^ 2)⁻¹ := by positivity
  have hdenom : Tendsto (fun P => Real.logb 2 (1 + P / sigma ^ 2)) atTop atTop := by
    have hlin : Tendsto (fun P => 1 + (sigma ^ 2)⁻¹ * P) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop hb)
    have hlog : Tendsto (fun P => Real.log (1 + (sigma ^ 2)⁻¹ * P)) atTop atTop :=
      Real.tendsto_log_atTop.comp hlin
    have hrew : (fun P => Real.logb 2 (1 + P / sigma ^ 2)) =
        fun P => Real.log (1 + (sigma ^ 2)⁻¹ * P) * (Real.log 2)⁻¹ := by
      ext P
      simp [Real.logb, div_eq_mul_inv, mul_comm]
    rw [hrew]
    exact hlog.atTop_mul_const (inv_pos.mpr (Real.log_pos (by norm_num)))
  set L4 := ∫ x_u in (0 : ℝ)..D, ∫ y_u in (0 : ℝ)..D,
    Real.logb 2 ((D / 2 - x_u) ^ 2 + y_u ^ 2 + h ^ 2)
  have hgap := corollary_ergodicRateSPMU_highSNR_exact hI hgamma hD hh
  have hgap_div : Tendsto (fun P =>
      (ergodicRateSPMU I gamma P D h - ergodicRateSPMUHighSNRExact I gamma P D h) /
        Real.logb 2 (1 + P / sigma ^ 2)) atTop (nhds 0) :=
    hgap.div_atTop hdenom
  have hexact : Tendsto (fun P =>
      ergodicRateSPMUHighSNRExact I gamma P D h / Real.logb 2 (1 + P / sigma ^ 2))
      atTop (nhds (1 / (I : ℝ))) := by
    have hrew : ∀ᶠ P in atTop,
        ergodicRateSPMUHighSNRExact I gamma P D h / Real.logb 2 (1 + P / sigma ^ 2) =
          (1 / (I : ℝ)) * (Real.logb 2 (gamma * P) / Real.logb 2 (1 + P / sigma ^ 2)) -
            (L4 / ((I : ℝ) * D ^ 2)) / Real.logb 2 (1 + P / sigma ^ 2) := by
      filter_upwards [hdenom.eventually_gt_atTop 1] with P hP
      have hne : Real.logb 2 (1 + P / sigma ^ 2) ≠ 0 := by linarith
      unfold ergodicRateSPMUHighSNRExact
      simp only [L4]
      field_simp [hne, hD.ne']
    refine Tendsto.congr' (Filter.EventuallyEq.symm hrew) ?_
    have hlog_ratio : Tendsto (fun P =>
        Real.logb 2 (gamma * P) / Real.logb 2 (1 + P / sigma ^ 2)) atTop (nhds 1) := by
      have hev : ∀ᶠ P in atTop,
          Real.logb 2 (gamma * P) / Real.logb 2 (1 + P / sigma ^ 2) =
            (Real.log gamma / Real.log P + 1) /
              (Real.log (1 / P + (sigma ^ 2)⁻¹) / Real.log P + 1) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually_gt_atTop 1]
          with P hP hlogP
        have hps : 0 < 1 / P + (sigma ^ 2)⁻¹ := by positivity
        have h1ps : 1 + P / sigma ^ 2 = (1 / P + (sigma ^ 2)⁻¹) * P := by
          field_simp [hP.ne']
        have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
        have hlogP_ne : Real.log P ≠ 0 := by linarith
        simp only [Real.logb]
        rw [Real.log_mul hgamma.ne' hP.ne', h1ps, Real.log_mul hps.ne' hP.ne']
        field_simp [hln2, hlogP_ne]
      refine Tendsto.congr' (Filter.EventuallyEq.symm hev) ?_
      have hnum : Tendsto (fun P : ℝ => Real.log gamma / Real.log P + 1) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add_const 1
      have hlim_den : Tendsto (fun P : ℝ => Real.log (1 / P + (sigma ^ 2)⁻¹))
          atTop (nhds (Real.log (sigma ^ 2)⁻¹)) := by
        refine (Real.continuousAt_log hb.ne').tendsto.comp ?_
        simpa [one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).add_const _
      have hden : Tendsto (fun P : ℝ =>
          Real.log (1 / P + (sigma ^ 2)⁻¹) / Real.log P + 1) atTop (nhds 1) := by
        simpa [one_div] using (hlim_den.div_atTop Real.tendsto_log_atTop).add_const 1
      have hdiv : Tendsto (fun P : ℝ =>
          (Real.log gamma / Real.log P + 1) /
            (Real.log (1 / P + (sigma ^ 2)⁻¹) / Real.log P + 1)) atTop (nhds (1 / 1)) := by
        change Tendsto ((fun P : ℝ => Real.log gamma / Real.log P + 1) /
            (fun P : ℝ => Real.log (1 / P + (sigma ^ 2)⁻¹) / Real.log P + 1))
            atTop (nhds (1 / 1))
        exact hnum.div hden (by norm_num)
      simpa [one_div] using hdiv
    have ht1 : Tendsto (fun P => (1 / (I : ℝ)) *
        (Real.logb 2 (gamma * P) / Real.logb 2 (1 + P / sigma ^ 2)))
        atTop (nhds (1 / (I : ℝ))) := by
      simpa using hlog_ratio.const_mul (1 / (I : ℝ))
    have ht2 : Tendsto (fun P => (L4 / ((I : ℝ) * D ^ 2)) / Real.logb 2 (1 + P / sigma ^ 2))
        atTop (nhds 0) := tendsto_const_nhds.div_atTop hdenom
    simpa using ht1.sub ht2
  have hsum := hgap_div.add hexact
  have heq : (fun P =>
      (ergodicRateSPMU I gamma P D h - ergodicRateSPMUHighSNRExact I gamma P D h) /
          Real.logb 2 (1 + P / sigma ^ 2) +
        ergodicRateSPMUHighSNRExact I gamma P D h / Real.logb 2 (1 + P / sigma ^ 2)) =
      fun P => ergodicRateSPMU I gamma P D h / Real.logb 2 (1 + P / sigma ^ 2) := by
    ext P
    ring
  rw [heq] at hsum
  simpa using hsum

/-! ### Theorem 4 & Corollary 5: Optimized PA Position for Two-User SPMU (Appendix F) -/

/-- Exact finite-SNR two-user sum rate `R_{1,OPT} + R_{2,OPT}` from Appendix F,
Equations `(F.1)`–`(F.2)` (`Perform_PA_LoS.tex:930-937`), for a single PA at `[x, 0, h]`. -/
noncomputable def twoUserSumRate (gamma P1 P2 x1 y1 x2 y2 h x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 (1 + gamma * P1 / ((x - x1) ^ 2 + y1 ^ 2 + h ^ 2)) +
    (1 / 2 : ℝ) * Real.logb 2 (1 + gamma * P2 / ((x - x2) ^ 2 + y2 ^ 2 + h ^ 2))

theorem twoUserSumRate_def (gamma P1 P2 x1 y1 x2 y2 h x : ℝ) :
    twoUserSumRate gamma P1 P2 x1 y1 x2 y2 h x =
      (1 / 2 : ℝ) * Real.logb 2 (1 + gamma * P1 / ((x - x1) ^ 2 + y1 ^ 2 + h ^ 2)) +
        (1 / 2 : ℝ) * Real.logb 2 (1 + gamma * P2 / ((x - x2) ^ 2 + y2 ^ 2 + h ^ 2)) := by
  unfold twoUserSumRate
  rfl

/-- High-SNR two-user sum-rate objective `R_OPT(x)` from Appendix F, Equation `(F.4)`
(`Perform_PA_LoS.tex:949-956`):
`(1/2) log_2(γ^2 P_1 P_2) - (1/2) log_2((x - x_{u1})^2 + y_{u1}^2 + h^2) -
  (1/2) log_2((x - x_{u2})^2 + y_{u2}^2 + h^2)`. -/
noncomputable def twoUserHighSNRSumRate (gamma P1 P2 x1 y1 x2 y2 h x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 (gamma ^ 2 * P1 * P2) -
    (1 / 2 : ℝ) * Real.logb 2 ((x - x1) ^ 2 + y1 ^ 2 + h ^ 2) -
    (1 / 2 : ℝ) * Real.logb 2 ((x - x2) ^ 2 + y2 ^ 2 + h ^ 2)

theorem twoUserHighSNRSumRate_def (gamma P1 P2 x1 y1 x2 y2 h x : ℝ) :
    twoUserHighSNRSumRate gamma P1 P2 x1 y1 x2 y2 h x =
      (1 / 2 : ℝ) * Real.logb 2 (gamma ^ 2 * P1 * P2) -
        (1 / 2 : ℝ) * Real.logb 2 ((x - x1) ^ 2 + y1 ^ 2 + h ^ 2) -
        (1 / 2 : ℝ) * Real.logb 2 ((x - x2) ^ 2 + y2 ^ 2 + h ^ 2) := by
  unfold twoUserHighSNRSumRate
  rfl

/-- Appendix F high-SNR bridge (`Perform_PA_LoS.tex:948-956`): as the transmit-power scale
`S → ∞`, the difference between the finite-SNR two-user sum rate `twoUserSumRate` `(F.1)-(F.2)`
and the high-SNR approximation `twoUserHighSNRSumRate` `(F.4)` vanishes. -/
theorem tendsto_twoUserSumRate_sub_highSNR {gamma P1 P2 x1 y1 x2 y2 h x : ℝ}
    (hgamma : 0 < gamma) (hP1 : 0 < P1) (hP2 : 0 < P2) (hh : 0 < h) :
    Tendsto (fun S : ℝ =>
        twoUserSumRate gamma (S * P1) (S * P2) x1 y1 x2 y2 h x -
          twoUserHighSNRSumRate gamma (S * P1) (S * P2) x1 y1 x2 y2 h x)
      atTop (nhds 0) := by
  set d1 : ℝ := (x - x1) ^ 2 + y1 ^ 2 + h ^ 2
  set d2 : ℝ := (x - x2) ^ 2 + y2 ^ 2 + h ^ 2
  have hd1 : 0 < d1 := by positivity
  have hd2 : 0 < d2 := by positivity
  have hev : ∀ᶠ S in atTop,
      twoUserSumRate gamma (S * P1) (S * P2) x1 y1 x2 y2 h x -
        twoUserHighSNRSumRate gamma (S * P1) (S * P2) x1 y1 x2 y2 h x =
      (1 / 2 : ℝ) * Real.logb 2 (1 + d1 / (gamma * (S * P1))) +
        (1 / 2 : ℝ) * Real.logb 2 (1 + d2 / (gamma * (S * P2))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
    rw [twoUserSumRate_def, twoUserHighSNRSumRate_def]
    have ha1 : 0 < gamma * (S * P1) := by positivity
    have ha2 : 0 < gamma * (S * P2) := by positivity
    have hq1 : 1 + gamma * (S * P1) / d1 =
        (gamma * (S * P1)) * (1 + d1 / (gamma * (S * P1))) / d1 := by
      field_simp [hd1.ne', ha1.ne']
      ring
    have hq2 : 1 + gamma * (S * P2) / d2 =
        (gamma * (S * P2)) * (1 + d2 / (gamma * (S * P2))) / d2 := by
      field_simp [hd2.ne', ha2.ne']
      ring
    have hm1 : 0 < (gamma * (S * P1)) * (1 + d1 / (gamma * (S * P1))) := by positivity
    have hm2 : 0 < (gamma * (S * P2)) * (1 + d2 / (gamma * (S * P2))) := by positivity
    have hlog1 : Real.logb 2 (1 + gamma * (S * P1) / d1) =
        Real.logb 2 (gamma * (S * P1)) + Real.logb 2 (1 + d1 / (gamma * (S * P1))) -
          Real.logb 2 d1 := by
      rw [hq1, Real.logb_div hm1.ne' hd1.ne', Real.logb_mul ha1.ne' (by positivity)]
    have hlog2 : Real.logb 2 (1 + gamma * (S * P2) / d2) =
        Real.logb 2 (gamma * (S * P2)) + Real.logb 2 (1 + d2 / (gamma * (S * P2))) -
          Real.logb 2 d2 := by
      rw [hq2, Real.logb_div hm2.ne' hd2.ne', Real.logb_mul ha2.ne' (by positivity)]
    have hlog_prod : Real.logb 2 (gamma ^ 2 * (S * P1) * (S * P2)) =
        Real.logb 2 (gamma * (S * P1)) + Real.logb 2 (gamma * (S * P2)) := by
      have hmul : gamma ^ 2 * (S * P1) * (S * P2) = (gamma * (S * P1)) * (gamma * (S * P2)) := by
        ring
      rw [hmul, Real.logb_mul ha1.ne' ha2.ne']
    rw [show (x - x1) ^ 2 + y1 ^ 2 + h ^ 2 = d1 from rfl,
      show (x - x2) ^ 2 + y2 ^ 2 + h ^ 2 = d2 from rfl, hlog1, hlog2, hlog_prod]
    ring
  refine Tendsto.congr' (Filter.EventuallyEq.symm hev) ?_
  have ht_inv1 : Tendsto (fun S : ℝ => d1 / (gamma * (S * P1))) atTop (nhds 0) := by
    have hrew : (fun S : ℝ => d1 / (gamma * (S * P1))) =
        fun S : ℝ => (d1 / (gamma * P1)) / S := by
      ext S; ring
    rw [hrew]
    exact tendsto_const_nhds.div_atTop tendsto_id
  have ht_inv2 : Tendsto (fun S : ℝ => d2 / (gamma * (S * P2))) atTop (nhds 0) := by
    have hrew : (fun S : ℝ => d2 / (gamma * (S * P2))) =
        fun S : ℝ => (d2 / (gamma * P2)) / S := by
      ext S; ring
    rw [hrew]
    exact tendsto_const_nhds.div_atTop tendsto_id
  have hlogb_cont : ContinuousAt (fun t : ℝ => Real.logb 2 t) 1 := by
    unfold Real.logb
    exact (Real.continuousAt_log one_ne_zero).div_const _
  have h1 : Tendsto (fun S : ℝ => (1 / 2 : ℝ) * Real.logb 2 (1 + d1 / (gamma * (S * P1))))
      atTop (nhds 0) := by
    have hsum1 : Tendsto (fun S : ℝ => 1 + d1 / (gamma * (S * P1))) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ht_inv1
    have h := (hlogb_cont.tendsto.comp hsum1).const_mul (1 / 2 : ℝ)
    simpa [Real.logb_one] using h
  have h2 : Tendsto (fun S : ℝ => (1 / 2 : ℝ) * Real.logb 2 (1 + d2 / (gamma * (S * P2))))
      atTop (nhds 0) := by
    have hsum2 : Tendsto (fun S : ℝ => 1 + d2 / (gamma * (S * P2))) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ht_inv2
    have h := (hlogb_cont.tendsto.comp hsum2).const_mul (1 / 2 : ℝ)
    simpa [Real.logb_one] using h
  simpa using h1.add h2

/-- Equation `(F.5)` (`Perform_PA_LoS.tex:959-964`): exact derivative of
`twoUserHighSNRSumRate` with respect to `x`. -/
theorem hasDerivAt_twoUserHighSNRSumRate {gamma P1 P2 x1 y1 x2 y2 h : ℝ} (hh : 0 < h) (x : ℝ) :
    HasDerivAt (twoUserHighSNRSumRate gamma P1 P2 x1 y1 x2 y2 h)
      ((-1 / Real.log 2) *
        ((x - x1) / ((x - x1) ^ 2 + y1 ^ 2 + h ^ 2) +
          (x - x2) / ((x - x2) ^ 2 + y2 ^ 2 + h ^ 2))) x := by
  unfold twoUserHighSNRSumRate
  have hd1 : 0 < (x - x1) ^ 2 + y1 ^ 2 + h ^ 2 := by positivity
  have hd2 : 0 < (x - x2) ^ 2 + y2 ^ 2 + h ^ 2 := by positivity
  have hq1 : HasDerivAt (fun t : ℝ => (t - x1) ^ 2 + y1 ^ 2 + h ^ 2) (2 * (x - x1)) x := by
    have hs : HasDerivAt (fun t : ℝ => t - x1) 1 x := (hasDerivAt_id' x).sub_const x1
    have hsq : HasDerivAt (fun t : ℝ => (t - x1) ^ 2) (2 * (x - x1)) x := by
      have hm := hs.mul hs
      have hfn : ((fun t : ℝ => t - x1) * fun t : ℝ => t - x1) = fun t : ℝ => (t - x1) ^ 2 := by
        ext t; simp [sq]
      rw [hfn] at hm
      convert hm using 1
      ring
    simpa using (hsq.add_const (y1 ^ 2)).add_const (h ^ 2)
  have hq2 : HasDerivAt (fun t : ℝ => (t - x2) ^ 2 + y2 ^ 2 + h ^ 2) (2 * (x - x2)) x := by
    have hs : HasDerivAt (fun t : ℝ => t - x2) 1 x := (hasDerivAt_id' x).sub_const x2
    have hsq : HasDerivAt (fun t : ℝ => (t - x2) ^ 2) (2 * (x - x2)) x := by
      have hm := hs.mul hs
      have hfn : ((fun t : ℝ => t - x2) * fun t : ℝ => t - x2) = fun t : ℝ => (t - x2) ^ 2 := by
        ext t; simp [sq]
      rw [hfn] at hm
      convert hm using 1
      ring
    simpa using (hsq.add_const (y2 ^ 2)).add_const (h ^ 2)
  have hl1 : HasDerivAt (fun t : ℝ => Real.logb 2 ((t - x1) ^ 2 + y1 ^ 2 + h ^ 2))
      ((2 * (x - x1) / ((x - x1) ^ 2 + y1 ^ 2 + h ^ 2)) / Real.log 2) x :=
    (hq1.log hd1.ne').div_const (Real.log 2)
  have hl2 : HasDerivAt (fun t : ℝ => Real.logb 2 ((t - x2) ^ 2 + y2 ^ 2 + h ^ 2))
      ((2 * (x - x2) / ((x - x2) ^ 2 + y2 ^ 2 + h ^ 2)) / Real.log 2) x :=
    (hq2.log hd2.ne').div_const (Real.log 2)
  have hc := hasDerivAt_const x ((1 / 2 : ℝ) * Real.logb 2 (gamma ^ 2 * P1 * P2))
  have hcomb := (hc.sub (hl1.const_mul (1 / 2 : ℝ))).sub (hl2.const_mul (1 / 2 : ℝ))
  convert hcomb using 1
  have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hln2, hd1.ne', hd2.ne']
  ring

/-- **Theorem 4** (Equation `(38)`, `Perform_PA_LoS.tex:555-565`):
for two users at `(x_{u1}, y_{u1}, 0)` and `(x_{u2}, y_{u2}, 0)` with `x < x_{u2}` and
`h > 0`, `x` is a stationary point of `twoUserHighSNRSumRate` iff the distance-ratio identity
`(x - x_{u1}) / (x_{u2} - x) = ((x - x_{u1})^2 + y_{u1}^2 + h^2) /
((x - x_{u2})^2 + y_{u2}^2 + h^2)` holds. -/
theorem theorem_twoUserOptPosition {gamma P1 P2 x1 y1 x2 y2 h x : ℝ} (hh : 0 < h)
    (hx2 : x < x2) :
    deriv (twoUserHighSNRSumRate gamma P1 P2 x1 y1 x2 y2 h) x = 0 ↔
      (x - x1) / (x2 - x) =
        ((x - x1) ^ 2 + y1 ^ 2 + h ^ 2) / ((x - x2) ^ 2 + y2 ^ 2 + h ^ 2) := by
  rw [(hasDerivAt_twoUserHighSNRSumRate hh x).deriv]
  have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hd1 : (x - x1) ^ 2 + y1 ^ 2 + h ^ 2 ≠ 0 := by positivity
  have hd2 : (x - x2) ^ 2 + y2 ^ 2 + h ^ 2 ≠ 0 := by positivity
  have hx2' : x2 - x ≠ 0 := sub_ne_zero.mpr hx2.ne'
  have hneg : -1 / Real.log 2 ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right hneg]
  have heq : (x - x1) / ((x - x1) ^ 2 + y1 ^ 2 + h ^ 2) +
      (x - x2) / ((x - x2) ^ 2 + y2 ^ 2 + h ^ 2) = 0 ↔
      (x - x1) / ((x - x1) ^ 2 + y1 ^ 2 + h ^ 2) =
        (x2 - x) / ((x - x2) ^ 2 + y2 ^ 2 + h ^ 2) := by
    have hneg_term : (x - x2) / ((x - x2) ^ 2 + y2 ^ 2 + h ^ 2) =
        -((x2 - x) / ((x - x2) ^ 2 + y2 ^ 2 + h ^ 2)) := by
      ring
    rw [hneg_term]
    exact add_neg_eq_zero
  rw [heq, div_eq_div_iff hd1 hd2, div_eq_div_iff hx2' hd2]
  constructor <;> intro hmul <;> linarith

/-- Global-maximization form of **Theorem 4** (`Perform_PA_LoS.tex:555-565`, Appendix F
`(F.3)`–`(F.6)`): when `h > 0` and `x_{u1} < x_{u2}`, any global maximizer `x` of
`twoUserHighSNRSumRate` automatically lies strictly between `x_{u1}` and `x_{u2}` and satisfies
the distance-ratio identity `(38)`. -/
theorem theorem_twoUserOptPosition_of_isMax {gamma P1 P2 x1 y1 x2 y2 h x : ℝ} (hh : 0 < h)
    (hx12 : x1 < x2)
    (hmax : ∀ t : ℝ, twoUserHighSNRSumRate gamma P1 P2 x1 y1 x2 y2 h t ≤
      twoUserHighSNRSumRate gamma P1 P2 x1 y1 x2 y2 h x) :
    x1 < x ∧ x < x2 ∧
      (x - x1) / (x2 - x) =
        ((x - x1) ^ 2 + y1 ^ 2 + h ^ 2) / ((x - x2) ^ 2 + y2 ^ 2 + h ^ 2) := by
  have hloc : IsLocalMax (twoUserHighSNRSumRate gamma P1 P2 x1 y1 x2 y2 h) x :=
    Filter.Eventually.of_forall hmax
  have hderiv : deriv (twoUserHighSNRSumRate gamma P1 P2 x1 y1 x2 y2 h) x = 0 :=
    hloc.deriv_eq_zero
  have hderiv' := hderiv
  rw [(hasDerivAt_twoUserHighSNRSumRate hh x).deriv] at hderiv'
  have hneg : -1 / Real.log 2 ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right hneg] at hderiv'
  have hd1 : 0 < (x - x1) ^ 2 + y1 ^ 2 + h ^ 2 := by positivity
  have hd2 : 0 < (x - x2) ^ 2 + y2 ^ 2 + h ^ 2 := by positivity
  have hx1 : x1 < x := by
    by_contra hle
    rw [not_lt] at hle
    have h1 : (x - x1) / ((x - x1) ^ 2 + y1 ^ 2 + h ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hd1.le
    have h2 : (x - x2) / ((x - x2) ^ 2 + y2 ^ 2 + h ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hd2
    linarith
  have hx2 : x < x2 := by
    by_contra hle
    rw [not_lt] at hle
    have h1 : 0 < (x - x1) / ((x - x1) ^ 2 + y1 ^ 2 + h ^ 2) :=
      div_pos (by linarith) hd1
    have h2 : 0 ≤ (x - x2) / ((x - x2) ^ 2 + y2 ^ 2 + h ^ 2) :=
      div_nonneg (sub_nonneg.mpr hle) hd2.le
    linarith
  exact ⟨hx1, hx2, (theorem_twoUserOptPosition hh hx2).mp hderiv⟩

/-- **Corollary 5** (Equation `(39)`, `Perform_PA_LoS.tex:568-578`):
when the two users share the same `y`-coordinate (`y_{u1} = y_{u2}`), the midpoint
`x = (x_{u1} + x_{u2}) / 2` satisfies the first-order optimality condition `(38)`. -/
theorem corollary_twoUserOptPosition_equalY_crit {gamma P1 P2 x1 x2 y h : ℝ} (hh : 0 < h)
    (hx12 : x1 < x2) :
    let x_opt := (x1 + x2) / 2
    deriv (twoUserHighSNRSumRate gamma P1 P2 x1 y x2 y h) x_opt = 0 ∧
      (x_opt - x1) / (x2 - x_opt) =
        ((x_opt - x1) ^ 2 + y ^ 2 + h ^ 2) / ((x_opt - x2) ^ 2 + y ^ 2 + h ^ 2) := by
  intro x_opt
  have hx2 : x_opt < x2 := by dsimp [x_opt]; linarith
  have hderiv : deriv (twoUserHighSNRSumRate gamma P1 P2 x1 y x2 y h) x_opt = 0 := by
    rw [(hasDerivAt_twoUserHighSNRSumRate hh x_opt).deriv]
    have hsq : (x_opt - x1) ^ 2 = (x_opt - x2) ^ 2 := by
      have : x_opt - x2 = -(x_opt - x1) := by dsimp [x_opt]; ring
      rw [this, neg_sq]
    have hx_sum : x_opt - x1 + (x_opt - x2) = 0 := by dsimp [x_opt]; ring
    rw [hsq, ← add_div, hx_sum, zero_div, mul_zero]
  exact ⟨hderiv, (theorem_twoUserOptPosition hh hx2).mp hderiv⟩

/-- Exact global optimality criterion for the equal-`y` two-user SPMU objective:
`x = (x1 + x2) / 2` globally maximizes `twoUserHighSNRSumRate` iff
`((x2 - x1) / 2) ^ 2 ≤ y ^ 2 + h ^ 2` (equivalently `|x2 - x1| ≤ 2 √(y^2 + h^2)`).
When `y^2 + h^2 < ((x2 - x1) / 2) ^ 2`, placing the PA at `m + √(d^2 - y^2 - h^2)`
strictly beats the midpoint (`README.md#formalization-notes`). -/
theorem corollary_twoUserOptPosition_equalY_iff {gamma P1 P2 x1 x2 y h : ℝ} (hh : 0 < h) :
    (∀ x : ℝ, twoUserHighSNRSumRate gamma P1 P2 x1 y x2 y h x ≤
        twoUserHighSNRSumRate gamma P1 P2 x1 y x2 y h ((x1 + x2) / 2)) ↔
      ((x2 - x1) / 2) ^ 2 ≤ y ^ 2 + h ^ 2 := by
  set m := (x1 + x2) / 2
  set d := (x2 - x1) / 2
  set a := y ^ 2 + h ^ 2
  have ha : 0 < a := by positivity
  have hprod : ∀ x : ℝ,
      ((x - x1) ^ 2 + a) * ((x - x2) ^ 2 + a) - (d ^ 2 + a) ^ 2 =
        (x - m) ^ 2 * ((x - m) ^ 2 + 2 * (a - d ^ 2)) := by
    intro x
    dsimp [m, d, a]
    ring
  have hle_iff : ∀ x : ℝ,
      twoUserHighSNRSumRate gamma P1 P2 x1 y x2 y h x ≤
        twoUserHighSNRSumRate gamma P1 P2 x1 y x2 y h m ↔
      (d ^ 2 + a) ^ 2 ≤ ((x - x1) ^ 2 + a) * ((x - x2) ^ 2 + a) := by
    intro x
    unfold twoUserHighSNRSumRate
    have h1 : 0 < (x - x1) ^ 2 + a := by positivity
    have h2 : 0 < (x - x2) ^ 2 + a := by positivity
    have hm1 : (m - x1) ^ 2 + a = d ^ 2 + a := by dsimp [m, d, a]; ring
    have hm2 : (m - x2) ^ 2 + a = d ^ 2 + a := by dsimp [m, d, a]; ring
    have hlog_rewrite : ∀ u v : ℝ, 0 < u → 0 < v →
        (1 / 2 : ℝ) * Real.logb 2 u + (1 / 2 : ℝ) * Real.logb 2 v =
          (1 / 2 : ℝ) * Real.logb 2 (u * v) := by
      intro u v hu hv
      rw [← mul_add, Real.logb_mul hu.ne' hv.ne']
    have hsub1 : (x - x1) ^ 2 + y ^ 2 + h ^ 2 = (x - x1) ^ 2 + a := by dsimp [a]; ring
    have hsub2 : (x - x2) ^ 2 + y ^ 2 + h ^ 2 = (x - x2) ^ 2 + a := by dsimp [a]; ring
    have hsubm1 : (m - x1) ^ 2 + y ^ 2 + h ^ 2 = (m - x1) ^ 2 + a := by dsimp [a]; ring
    have hsubm2 : (m - x2) ^ 2 + y ^ 2 + h ^ 2 = (m - x2) ^ 2 + a := by dsimp [a]; ring
    rw [hsub1, hsub2, hsubm1, hsubm2]
    have hlhs : (1 / 2 : ℝ) * Real.logb 2 (gamma ^ 2 * P1 * P2) -
        (1 / 2 : ℝ) * Real.logb 2 ((x - x1) ^ 2 + a) -
        (1 / 2 : ℝ) * Real.logb 2 ((x - x2) ^ 2 + a) ≤
        (1 / 2 : ℝ) * Real.logb 2 (gamma ^ 2 * P1 * P2) -
          (1 / 2 : ℝ) * Real.logb 2 ((m - x1) ^ 2 + a) -
          (1 / 2 : ℝ) * Real.logb 2 ((m - x2) ^ 2 + a) ↔
        (1 / 2 : ℝ) * Real.logb 2 ((m - x1) ^ 2 + a) +
          (1 / 2 : ℝ) * Real.logb 2 ((m - x2) ^ 2 + a) ≤
        (1 / 2 : ℝ) * Real.logb 2 ((x - x1) ^ 2 + a) +
          (1 / 2 : ℝ) * Real.logb 2 ((x - x2) ^ 2 + a) := by
      constructor <;> intro hle <;> linarith
    rw [hlhs, hlog_rewrite _ _ (by positivity) (by positivity),
      hlog_rewrite _ _ h1 h2, hm1, hm2, ← sq]
    have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
    rw [mul_le_mul_iff_right₀ hhalf_pos]
    exact Real.logb_le_logb (by norm_num) (by positivity) (by positivity)
  constructor
  · intro hall
    by_contra hlt
    rw [not_le] at hlt
    set z := Real.sqrt (d ^ 2 - a)
    have hda : 0 < d ^ 2 - a := sub_pos.mpr hlt
    have hz2 : z ^ 2 = d ^ 2 - a := Real.sq_sqrt hda.le
    have hval := (hle_iff (m + z)).mp (hall (m + z))
    have hsub := hprod (m + z)
    have hmz : (m + z - m) ^ 2 = d ^ 2 - a := by
      have : m + z - m = z := by ring
      rw [this, hz2]
    rw [hmz] at hsub
    have hneg : (d ^ 2 - a) * (d ^ 2 - a + 2 * (a - d ^ 2)) = -((d ^ 2 - a) ^ 2) := by ring
    rw [hneg] at hsub
    nlinarith [sq_pos_of_pos hda]
  · intro hle x
    rw [hle_iff x, ← sub_nonneg, hprod x]
    exact mul_nonneg (sq_nonneg _) (by nlinarith)

/-- Global optimizer in the double-well Cassini-oval regime of Corollary 5:
when `h > 0` and `y ^ 2 + h ^ 2 < ((x2 - x1) / 2) ^ 2`, placing the PA at
`x_opt = (x1 + x2) / 2 + √(((x2 - x1) / 2) ^ 2 - (y ^ 2 + h ^ 2))` strictly beats the midpoint
and globally maximizes `twoUserHighSNRSumRate`. -/
theorem corollary_twoUserOptPosition_equalY_better {gamma P1 P2 x1 x2 y h : ℝ} (hh : 0 < h)
    (hlt : y ^ 2 + h ^ 2 < ((x2 - x1) / 2) ^ 2) :
    let m := (x1 + x2) / 2
    let d := (x2 - x1) / 2
    let x_opt := m + Real.sqrt (d ^ 2 - (y ^ 2 + h ^ 2))
    twoUserHighSNRSumRate gamma P1 P2 x1 y x2 y h m <
      twoUserHighSNRSumRate gamma P1 P2 x1 y x2 y h x_opt ∧
    ∀ x : ℝ, twoUserHighSNRSumRate gamma P1 P2 x1 y x2 y h x ≤
      twoUserHighSNRSumRate gamma P1 P2 x1 y x2 y h x_opt := by
  intro m d x_opt
  set a := y ^ 2 + h ^ 2
  have ha : 0 < a := by positivity
  have hda : 0 < d ^ 2 - a := sub_pos.mpr hlt
  have hzm : (x_opt - m) ^ 2 = d ^ 2 - a := by
    have : x_opt - m = Real.sqrt (d ^ 2 - a) := by dsimp [x_opt, a]; ring
    rw [this, Real.sq_sqrt hda.le]
  have hprod_id : ∀ x : ℝ,
      ((x - x1) ^ 2 + a) * ((x - x2) ^ 2 + a) =
        ((x - m) ^ 2 - (d ^ 2 - a)) ^ 2 + 4 * d ^ 2 * a := by
    intro x
    dsimp [m, d, a]
    ring
  have hxopt_prod : ((x_opt - x1) ^ 2 + a) * ((x_opt - x2) ^ 2 + a) = 4 * d ^ 2 * a := by
    rw [hprod_id x_opt, hzm, sub_self]
    ring
  have hrate_eq : ∀ u v : ℝ,
      Real.logb 2 (((u - x1) ^ 2 + a) * ((u - x2) ^ 2 + a)) ≤
        Real.logb 2 (((v - x1) ^ 2 + a) * ((v - x2) ^ 2 + a)) ↔
      twoUserHighSNRSumRate gamma P1 P2 x1 y x2 y h v ≤
        twoUserHighSNRSumRate gamma P1 P2 x1 y x2 y h u := by
    intro u v
    unfold twoUserHighSNRSumRate
    have hu1 : 0 < (u - x1) ^ 2 + a := by positivity
    have hu2 : 0 < (u - x2) ^ 2 + a := by positivity
    have hv1 : 0 < (v - x1) ^ 2 + a := by positivity
    have hv2 : 0 < (v - x2) ^ 2 + a := by positivity
    rw [show (u - x1) ^ 2 + y ^ 2 + h ^ 2 = (u - x1) ^ 2 + a from by dsimp [a]; ring,
      show (u - x2) ^ 2 + y ^ 2 + h ^ 2 = (u - x2) ^ 2 + a from by dsimp [a]; ring,
      show (v - x1) ^ 2 + y ^ 2 + h ^ 2 = (v - x1) ^ 2 + a from by dsimp [a]; ring,
      show (v - x2) ^ 2 + y ^ 2 + h ^ 2 = (v - x2) ^ 2 + a from by dsimp [a]; ring]
    rw [Real.logb_mul hu1.ne' hu2.ne', Real.logb_mul hv1.ne' hv2.ne']
    constructor <;> intro hle <;> linarith
  have hrate_lt : ∀ u v : ℝ,
      Real.logb 2 (((u - x1) ^ 2 + a) * ((u - x2) ^ 2 + a)) <
        Real.logb 2 (((v - x1) ^ 2 + a) * ((v - x2) ^ 2 + a)) ↔
      twoUserHighSNRSumRate gamma P1 P2 x1 y x2 y h v <
        twoUserHighSNRSumRate gamma P1 P2 x1 y x2 y h u := by
    intro u v
    unfold twoUserHighSNRSumRate
    have hu1 : 0 < (u - x1) ^ 2 + a := by positivity
    have hu2 : 0 < (u - x2) ^ 2 + a := by positivity
    have hv1 : 0 < (v - x1) ^ 2 + a := by positivity
    have hv2 : 0 < (v - x2) ^ 2 + a := by positivity
    rw [show (u - x1) ^ 2 + y ^ 2 + h ^ 2 = (u - x1) ^ 2 + a from by dsimp [a]; ring,
      show (u - x2) ^ 2 + y ^ 2 + h ^ 2 = (u - x2) ^ 2 + a from by dsimp [a]; ring,
      show (v - x1) ^ 2 + y ^ 2 + h ^ 2 = (v - x1) ^ 2 + a from by dsimp [a]; ring,
      show (v - x2) ^ 2 + y ^ 2 + h ^ 2 = (v - x2) ^ 2 + a from by dsimp [a]; ring]
    rw [Real.logb_mul hu1.ne' hu2.ne', Real.logb_mul hv1.ne' hv2.ne']
    constructor <;> intro hlt' <;> linarith
  have hxopt_pos : 0 < 4 * d ^ 2 * a := by
    have hd2_pos : 0 < d ^ 2 := by linarith
    positivity
  constructor
  · rw [← hrate_lt x_opt m]
    refine Real.logb_lt_logb (by norm_num) ?_ ?_
    · rw [hxopt_prod]; exact hxopt_pos
    · have hmid : ((m - x1) ^ 2 + a) * ((m - x2) ^ 2 + a) = (d ^ 2 - a) ^ 2 + 4 * d ^ 2 * a := by
        dsimp [m, d, a]; ring
      rw [hxopt_prod, hmid]
      nlinarith [sq_pos_of_pos hda]
  · intro x
    rw [← hrate_eq x_opt x]
    refine Real.logb_le_logb_of_le (by norm_num) ?_ ?_
    · rw [hxopt_prod]; exact hxopt_pos
    · rw [hxopt_prod, hprod_id x]
      nlinarith [sq_nonneg ((x - m) ^ 2 - (d ^ 2 - a))]

end Papers.arxiv_2502_12365
