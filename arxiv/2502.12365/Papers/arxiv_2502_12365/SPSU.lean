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

import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Papers.arxiv_2502_12365.MPSU

/-!
# Single Pinching Antenna for a Single User (SPSU)

This module formalizes Section III-B and Appendix C of Tianwei Hou, Yuanwei Liu, and Arumugam
Nallanathan, "On the Performance of Uplink Pinching Antenna Systems (PASS)" (`arXiv:2502.12365v1`),
covering the single-PA-per-user closed-form ergodic rate, Maclaurin-series representation under
`h > D`, high-SNR asymptotic rate, comparison between MPSU and SPSU sum rates, and high-SNR slope.

## Main declarations

- `Papers.arxiv_2502_12365.instRateSPSU`, `ergodicRateSPSU`, `theorem_ergodicRateSPSU`:
  Theorem 2, closed-form SPSU ergodic rate (eq. 27).
- `Papers.arxiv_2502_12365.ergodicRateSPSUSeries`, `corollary_ergodicRateSPSU_series`:
  Corollary 2, convergent series expansion for `h > D` (eq. 28 and Appendix C).
- `Papers.arxiv_2502_12365.ergodicRateSPSUHighSNR`, `corollary_ergodicRateSPSU_highSNR`:
  Corollary 3, high-SNR asymptotic rate (eq. 29).
- `Papers.arxiv_2502_12365.ergodicSumRateMPSU`, `ergodicSumRateSPSU`,
  `proposition_mpsu_gt_spsu_sumRate`: Proposition 5,
  strict ergodic sum-rate superiority of MPSU over SPSU for `N ≥ 1` (eq. 30).
- `Papers.arxiv_2502_12365.proposition_highSNRSlope_SPSU`: Proposition 6, high-SNR slope `1 / I`
  (eq. 31).

## Source correspondence

Compiled source: `Perform_PA_LoS.tex` (`arXiv:2502.12365v1`,
Section III-B, equations `(25)`–`(31)` at `Perform_PA_LoS.tex:387-468`, and Appendix C).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_12365

open Filter MeasureTheory Set Topology

/-! ### Theorem 2: SPSU Ergodic Rate -/

/-- Instantaneous achievable rate `(1 / I) log_2(1 + γ P_i / (y_{ui}^2 + h^2))` of user `i` in
the SPSU scenario (Equation `(26)`, `Perform_PA_LoS.tex:392`). -/
noncomputable def instRateSPSU (I : ℕ) (gamma P h y : ℝ) : ℝ :=
  (1 / (I : ℝ)) * Real.logb 2 (1 + gamma * P / (y ^ 2 + h ^ 2))

theorem instRateSPSU_def (I : ℕ) (gamma P h y : ℝ) :
    instRateSPSU I gamma P h y =
      (1 / (I : ℝ)) * Real.logb 2 (1 + gamma * P / (y ^ 2 + h ^ 2)) := by
  unfold instRateSPSU
  rfl

/-- Equation `(27)` (`Perform_PA_LoS.tex:402`): closed-form ergodic rate `R_{i,PAs}` of
user `i` in the SPSU scenario. -/
noncomputable def ergodicRateSPSU (I : ℕ) (gamma P D h : ℝ) : ℝ :=
  (1 / (I : ℝ)) * Real.logb 2 (1 + gamma * P / (D ^ 2 + h ^ 2)) +
    (2 / ((I : ℝ) * D * Real.log 2)) *
      (Real.sqrt (h ^ 2 + gamma * P) * Real.arctan (D / Real.sqrt (h ^ 2 + gamma * P)) -
        h * Real.arctan (D / h))

theorem ergodicRateSPSU_def (I : ℕ) (gamma P D h : ℝ) :
    ergodicRateSPSU I gamma P D h =
      (1 / (I : ℝ)) * Real.logb 2 (1 + gamma * P / (D ^ 2 + h ^ 2)) +
        (2 / ((I : ℝ) * D * Real.log 2)) *
          (Real.sqrt (h ^ 2 + gamma * P) * Real.arctan (D / Real.sqrt (h ^ 2 + gamma * P)) -
            h * Real.arctan (D / h)) := by
  unfold ergodicRateSPSU
  rfl

/-- **Theorem 2** (`Perform_PA_LoS.tex:400-411`, Equation `(27)`):
under uniform floor placement `y_{ui} ~ Uniform(0, D)`, the ergodic rate
`𝔼{instRateSPSU I gamma P h y_{ui}}` equals `ergodicRateSPSU I gamma P D h`. -/
theorem theorem_ergodicRateSPSU {I : ℕ} (hI : 0 < I) {gamma P D h : ℝ} (hgamma : 0 ≤ gamma)
    (hP : 0 ≤ P) (hD : 0 < D) (hh : 0 < h) :
    ∫ y, instRateSPSU I gamma P h y ∂floorCoordMeasure D = ergodicRateSPSU I gamma P D h := by
  have hI' : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  rw [integral_floorCoordMeasure hD]
  simp only [instRateSPSU, intervalIntegral.integral_const_mul]
  have hmain := integral_logb_two_one_add_div hD hh (c := gamma * P) (by positivity)
  calc
    D⁻¹ * ((1 / (I : ℝ)) * ∫ y in (0 : ℝ)..D,
          Real.logb 2 (1 + gamma * P / (y ^ 2 + h ^ 2)))
      = (1 / (I : ℝ)) * (D⁻¹ * ∫ y in (0 : ℝ)..D,
          Real.logb 2 (1 + gamma * P / (y ^ 2 + h ^ 2))) := by ring
    _ = (1 / (I : ℝ)) * (Real.logb 2 (1 + gamma * P / (D ^ 2 + h ^ 2)) +
          (2 / (D * Real.log 2)) *
            (Real.sqrt (h ^ 2 + gamma * P) * Real.arctan (D / Real.sqrt (h ^ 2 + gamma * P)) -
              h * Real.arctan (D / h))) := by rw [hmain]
    _ = ergodicRateSPSU I gamma P D h := by
          unfold ergodicRateSPSU
          field_simp [hI'.ne', hD.ne']

/-! ### Corollary 2: Series Representation for `h > D` (Appendix C) -/

/-- General term `( (-1)^k * D^(2k) / (2k + 1) ) * ((h^2 + γ P)^(-k) - h^(-2k))` in Equation
`(28)` (`Perform_PA_LoS.tex:417`). -/
noncomputable def spsuSeriesTerm (gamma P D h : ℝ) (k : ℕ) : ℝ :=
  ((-1 : ℝ) ^ k * D ^ (2 * k) / ((2 * k + 1 : ℕ) : ℝ)) *
    (1 / (h ^ 2 + gamma * P) ^ k - 1 / h ^ (2 * k))

theorem spsuSeriesTerm_def (gamma P D h : ℝ) (k : ℕ) :
    spsuSeriesTerm gamma P D h k =
      ((-1 : ℝ) ^ k * D ^ (2 * k) / ((2 * k + 1 : ℕ) : ℝ)) *
        (1 / (h ^ 2 + gamma * P) ^ k - 1 / h ^ (2 * k)) := by
  unfold spsuSeriesTerm
  rfl

/-- Equation `(28)` (`Perform_PA_LoS.tex:417`): infinite series expression for SPSU ergodic rate
when `h > D`. -/
noncomputable def ergodicRateSPSUSeries (I : ℕ) (gamma P D h : ℝ) : ℝ :=
  (1 / (I : ℝ)) * Real.logb 2 (1 + gamma * P / (D ^ 2 + h ^ 2)) +
    (2 / ((I : ℝ) * Real.log 2)) * ∑' k : ℕ, spsuSeriesTerm gamma P D h k

theorem ergodicRateSPSUSeries_def (I : ℕ) (gamma P D h : ℝ) :
    ergodicRateSPSUSeries I gamma P D h =
      (1 / (I : ℝ)) * Real.logb 2 (1 + gamma * P / (D ^ 2 + h ^ 2)) +
        (2 / ((I : ℝ) * Real.log 2)) * ∑' k : ℕ, spsuSeriesTerm gamma P D h k := by
  unfold ergodicRateSPSUSeries
  rfl

private theorem hasSum_sqrt_mul_arctan_div {D A : ℝ} (hD : 0 < D) (hA : D < A) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) * (D ^ (2 * k + 1) / A ^ (2 * k)))
      (A * Real.arctan (D / A)) := by
  have hApos : 0 < A := lt_trans hD hA
  have hnorm : ‖D / A‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hD hApos), div_lt_one hApos]
    exact hA
  have hs := (Real.hasSum_arctan hnorm).mul_left A
  have heq : (fun k : ℕ => A * ((-1 : ℝ) ^ k * (D / A) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))) =
      fun k : ℕ => (-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) * (D ^ (2 * k + 1) / A ^ (2 * k)) := by
    ext k
    rw [div_pow, pow_succ]
    field_simp [hApos.ne']
    ring
  rwa [heq] at hs

/-- **Corollary 2** (`Perform_PA_LoS.tex:415-426`, Equation `(28)`, Appendix C):
under `0 < D < h`, `γ ≥ 0`, and `P ≥ 0`, the exact SPSU ergodic rate equals the Maclaurin series
`ergodicRateSPSUSeries I gamma P D h`. -/
theorem corollary_ergodicRateSPSU_series {I : ℕ} (hI : 0 < I) {gamma P D h : ℝ}
    (hgamma : 0 ≤ gamma) (hP : 0 ≤ P) (hD : 0 < D) (hh : D < h) :
    ergodicRateSPSU I gamma P D h = ergodicRateSPSUSeries I gamma P D h := by
  have hI' : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hhpos : 0 < h := lt_trans hD hh
  have hsq_pos : 0 < h ^ 2 + gamma * P := by positivity
  have hA1 : D < Real.sqrt (h ^ 2 + gamma * P) := by
    calc
      D < h := hh
      _ = Real.sqrt (h ^ 2) := (Real.sqrt_sq hhpos.le).symm
      _ ≤ Real.sqrt (h ^ 2 + gamma * P) := Real.sqrt_le_sqrt (by nlinarith)
  have hs1 := hasSum_sqrt_mul_arctan_div hD hA1
  have hs2 := hasSum_sqrt_mul_arctan_div hD hh
  have hs_sub := hs1.sub hs2
  have hs_div := hs_sub.div_const D
  have hrew : (fun k : ℕ =>
      ((-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) *
          (D ^ (2 * k + 1) / (Real.sqrt (h ^ 2 + gamma * P)) ^ (2 * k)) -
        (-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) * (D ^ (2 * k + 1) / h ^ (2 * k))) / D) =
      spsuSeriesTerm gamma P D h := by
    ext k
    have hpow : (Real.sqrt (h ^ 2 + gamma * P)) ^ (2 * k) = (h ^ 2 + gamma * P) ^ k := by
      rw [pow_mul, Real.sq_sqrt hsq_pos.le]
    unfold spsuSeriesTerm
    rw [hpow, pow_succ D (2 * k)]
    field_simp [hD.ne']
  rw [hrew] at hs_div
  have htsum := hs_div.tsum_eq
  unfold ergodicRateSPSU ergodicRateSPSUSeries
  rw [htsum]
  have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hI'.ne', hD.ne', hln2]

/-! ### Corollary 3 and Propositions 5–6: High-SNR Limit, MPSU/SPSU Comparison, and Slope -/

/-- Equation `(29)` (`Perform_PA_LoS.tex:432`): high-SNR asymptotic approximation `\bar{R}_{i,PAs}`
of the SPSU ergodic rate. -/
noncomputable def ergodicRateSPSUHighSNR (I : ℕ) (gamma P D h : ℝ) : ℝ :=
  (1 / (I : ℝ)) * Real.logb 2 (1 + gamma * P / (D ^ 2 + h ^ 2)) +
    2 / ((I : ℝ) * Real.log 2) -
    2 * h / ((I : ℝ) * D * Real.log 2) * Real.arctan (D / h)

theorem ergodicRateSPSUHighSNR_def (I : ℕ) (gamma P D h : ℝ) :
    ergodicRateSPSUHighSNR I gamma P D h =
      (1 / (I : ℝ)) * Real.logb 2 (1 + gamma * P / (D ^ 2 + h ^ 2)) +
        2 / ((I : ℝ) * Real.log 2) -
        2 * h / ((I : ℝ) * D * Real.log 2) * Real.arctan (D / h) := by
  unfold ergodicRateSPSUHighSNR
  rfl

/-- **Corollary 3** (`Perform_PA_LoS.tex:430-441`, Equation `(29)`):
as `P_i → ∞`, `R_{i,PAs}(P_i) - \bar{R}_{i,PAs}(P_i) → 0`. -/
theorem corollary_ergodicRateSPSU_highSNR {I : ℕ} (hI : 0 < I) {gamma D h : ℝ}
    (hgamma : 0 < gamma) (hD : 0 < D) (hh : 0 < h) :
    Tendsto (fun P => ergodicRateSPSU I gamma P D h - ergodicRateSPSUHighSNR I gamma P D h)
      atTop (nhds 0) := by
  have hI' : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hdiff : (fun P => ergodicRateSPSU I gamma P D h - ergodicRateSPSUHighSNR I gamma P D h) =
      fun P => (2 / ((I : ℝ) * D * Real.log 2)) *
        (Real.sqrt (h ^ 2 + gamma * P) * Real.arctan (D / Real.sqrt (h ^ 2 + gamma * P)) - D) := by
    ext P
    unfold ergodicRateSPSU ergodicRateSPSUHighSNR
    field_simp [hI'.ne', hD.ne', hln2]
    ring
  rw [hdiff]
  have hbase := tendsto_sqrt_mul_arctan_div (h := h) hD (c := gamma) hgamma
  simpa using (hbase.sub_const D).const_mul (2 / ((I : ℝ) * D * Real.log 2))

/-- Equal-power MPSU ergodic sum rate `∑_{i=1}^I R_{i,mPAs} = I * ergodicRateMPSU`. -/
noncomputable def ergodicSumRateMPSU (I N : ℕ) (gamma P D h : ℝ) : ℝ :=
  (I : ℝ) * ergodicRateMPSU I N gamma P D h

theorem ergodicSumRateMPSU_def (I N : ℕ) (gamma P D h : ℝ) :
    ergodicSumRateMPSU I N gamma P D h = (I : ℝ) * ergodicRateMPSU I N gamma P D h := by
  unfold ergodicSumRateMPSU
  rfl

/-- Equal-power SPSU ergodic sum rate `∑_{i=1}^I R_{i,PAs} = I * ergodicRateSPSU`. -/
noncomputable def ergodicSumRateSPSU (I : ℕ) (gamma P D h : ℝ) : ℝ :=
  (I : ℝ) * ergodicRateSPSU I gamma P D h

theorem ergodicSumRateSPSU_def (I : ℕ) (gamma P D h : ℝ) :
    ergodicSumRateSPSU I gamma P D h = (I : ℝ) * ergodicRateSPSU I gamma P D h := by
  unfold ergodicSumRateSPSU
  rfl

/-- General multi-user MPSU ergodic sum rate `∑ i : Fin I, ergodicRateMPSU I N gamma (P i) D h`. -/
noncomputable def multiUserSumRateMPSU {I : ℕ} (N : ℕ) (gamma D h : ℝ) (P : Fin I → ℝ) : ℝ :=
  ∑ i : Fin I, ergodicRateMPSU I N gamma (P i) D h

theorem multiUserSumRateMPSU_def {I : ℕ} (N : ℕ) (gamma D h : ℝ) (P : Fin I → ℝ) :
    multiUserSumRateMPSU N gamma D h P = ∑ i : Fin I, ergodicRateMPSU I N gamma (P i) D h := by
  unfold multiUserSumRateMPSU
  rfl

/-- General multi-user SPSU ergodic sum rate `∑ i : Fin I, ergodicRateSPSU I gamma (P i) D h`. -/
noncomputable def multiUserSumRateSPSU {I : ℕ} (gamma D h : ℝ) (P : Fin I → ℝ) : ℝ :=
  ∑ i : Fin I, ergodicRateSPSU I gamma (P i) D h

theorem multiUserSumRateSPSU_def {I : ℕ} (gamma D h : ℝ) (P : Fin I → ℝ) :
    multiUserSumRateSPSU gamma D h P = ∑ i : Fin I, ergodicRateSPSU I gamma (P i) D h := by
  unfold multiUserSumRateSPSU
  rfl

/-- Monotonicity of `c ↦ √(h^2 + c) * arctan(D / √(h^2 + c))` in `c ≥ 0` for `D > 0, h > 0`,
which yields strict positivity of the full integral difference between MPSU and SPSU without
high-SNR cancellation approximations. -/
theorem strictMono_sqrt_mul_arctan_div {D h : ℝ} (hD : 0 < D) (hh : 0 < h) :
    StrictMonoOn (fun c : ℝ => Real.sqrt (h ^ 2 + c) * Real.arctan (D / Real.sqrt (h ^ 2 + c)))
      (Ici 0) := by
  let f : ℝ → ℝ := fun c => Real.sqrt (h ^ 2 + c) * Real.arctan (D / Real.sqrt (h ^ 2 + c))
  change StrictMonoOn f (Ici 0)
  have hderiv : ∀ c ∈ Ici (0 : ℝ), HasDerivAt f
      (((2 * Real.sqrt (h ^ 2 + c))⁻¹) *
        (Real.arctan (D / Real.sqrt (h ^ 2 + c)) -
          (D / Real.sqrt (h ^ 2 + c)) / (1 + (D / Real.sqrt (h ^ 2 + c)) ^ 2))) c := by
    intro c hc
    have hpos : 0 < h ^ 2 + c := by
      have : 0 ≤ c := hc
      positivity
    have hsq_pos : 0 < Real.sqrt (h ^ 2 + c) := Real.sqrt_pos.mpr hpos
    have hin : HasDerivAt (fun x : ℝ => h ^ 2 + x) 1 c := by
      simpa using (hasDerivAt_id' c).const_add (h ^ 2)
    have hs : HasDerivAt (fun x : ℝ => Real.sqrt (h ^ 2 + x))
        ((1 / (2 * Real.sqrt (h ^ 2 + c))) * 1) c :=
      (Real.hasDerivAt_sqrt hpos.ne').comp c hin
    have hinv : HasDerivAt (fun x : ℝ => D / Real.sqrt (h ^ 2 + x))
        (-D * ((1 / (2 * Real.sqrt (h ^ 2 + c))) * 1) / (Real.sqrt (h ^ 2 + c)) ^ 2) c := by
      have hd := (hasDerivAt_const c D).div hs hsq_pos.ne'
      convert hd using 1
      ring
    have harctan : HasDerivAt (fun x : ℝ => Real.arctan (D / Real.sqrt (h ^ 2 + x)))
        ((1 / (1 + (D / Real.sqrt (h ^ 2 + c)) ^ 2)) *
          (-D * ((1 / (2 * Real.sqrt (h ^ 2 + c))) * 1) / (Real.sqrt (h ^ 2 + c)) ^ 2)) c :=
      hinv.arctan
    have hprod := hs.mul harctan
    convert hprod using 1
    field_simp [hsq_pos.ne']
    ring
  intro c₁ hc₁ c₂ hc₂ hlt
  have hcont : ContinuousOn f (Icc c₁ c₂) := by
    intro c hc
    exact (hderiv c (le_trans hc₁ hc.1)).continuousAt.continuousWithinAt
  have hpos_deriv : ∀ c ∈ interior (Icc c₁ c₂), 0 < deriv f c := by
    intro c hc
    rw [interior_Icc] at hc
    have hc0 : c ∈ Ici (0 : ℝ) := le_trans hc₁ hc.1.le
    rw [(hderiv c hc0).deriv]
    have hpos : 0 < h ^ 2 + c := by
      have : 0 ≤ c := hc0
      positivity
    have hsq_pos : 0 < Real.sqrt (h ^ 2 + c) := Real.sqrt_pos.mpr hpos
    set u := D / Real.sqrt (h ^ 2 + c)
    have hu : 0 < u := div_pos hD hsq_pos
    have harctan_gt : u / (1 + u ^ 2) < Real.arctan u := by
      have haux : ∀ t ∈ Ioi (0 : ℝ), 0 < Real.arctan t - t / (1 + t ^ 2) := by
        intro t ht
        let g : ℝ → ℝ := fun z => Real.arctan z - z / (1 + z ^ 2)
        have hg0 : g 0 = 0 := by simp [g]
        have hgderiv : ∀ z : ℝ, HasDerivAt g (2 * z ^ 2 / (1 + z ^ 2) ^ 2) z := by
          intro z
          have hz : 1 + z ^ 2 ≠ 0 := by positivity
          have hd1 := Real.hasDerivAt_arctan z
          have hsq : HasDerivAt (fun w : ℝ => w ^ 2) (2 * z) z := by
            have hm := (hasDerivAt_id' z).mul (hasDerivAt_id' z)
            have hfn : ((fun w : ℝ => w) * fun w : ℝ => w) = fun w : ℝ => w ^ 2 := by
              ext w; simp [sq]
            rw [hfn] at hm
            convert hm using 1
            ring
          have hdz : HasDerivAt (fun w : ℝ => 1 + w ^ 2) (2 * z) z := by
            simpa using hsq.const_add 1
          have hd2 := (hasDerivAt_id' z).div hdz hz
          convert hd1.sub hd2 using 1
          field_simp [hz]
          ring
        have hmean := exists_hasDerivAt_eq_slope g (fun z => 2 * z ^ 2 / (1 + z ^ 2) ^ 2) ht
          (fun z _ => (hgderiv z).continuousAt.continuousWithinAt)
          (fun z _ => hgderiv z)
        rcases hmean with ⟨ξ, hξmem, hξ⟩
        have hξpos : 0 < ξ := hξmem.1
        have hslope_pos : 0 < (g t - g 0) / (t - 0) := by
          rw [← hξ]
          positivity
        rw [hg0, sub_zero, sub_zero, div_pos_iff_of_pos_right ht] at hslope_pos
        exact hslope_pos
      linarith [haux u hu]
    have hterm1 : 0 < (2 * Real.sqrt (h ^ 2 + c))⁻¹ := by positivity
    exact mul_pos hterm1 (sub_pos.mpr harctan_gt)
  exact strictMonoOn_of_deriv_pos (convex_Icc c₁ c₂) hcont hpos_deriv
    (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt

/-- **Proposition 5** (`Perform_PA_LoS.tex:449-461`, Equation `(30)`):
when `N ≥ 1`, `P_i > 0`, `γ > 0`, `D > 0`, and `h > 0`, the MPSU ergodic sum rate strictly
exceeds the SPSU ergodic sum rate (both for equal user powers and for arbitrary positive user power
profiles `P : Fin I → ℝ`). -/
theorem proposition_mpsu_gt_spsu_sumRate {I N : ℕ} (hI : 0 < I) (hN : 1 ≤ N)
    {gamma P D h : ℝ} (hgamma : 0 < gamma) (hP : 0 < P) (hD : 0 < D) (hh : 0 < h) :
    ergodicSumRateSPSU I gamma P D h < ergodicSumRateMPSU I N gamma P D h := by
  have hI' : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : gamma * P < 2 * (N : ℝ) * gamma * P := by
    nlinarith [mul_pos hgamma hP]
  have hlog_lt : Real.logb 2 (1 + gamma * P / (D ^ 2 + h ^ 2)) <
      Real.logb 2 (1 + 2 * (N : ℝ) * gamma * P / (D ^ 2 + h ^ 2)) := by
    refine Real.logb_lt_logb (by norm_num) (by positivity) ?_
    have hden : 0 < D ^ 2 + h ^ 2 := by positivity
    linarith [div_lt_div_of_pos_right h1 hden]
  have hgp_nonneg : 0 ≤ gamma * P := by positivity
  have h2ngp_nonneg : 0 ≤ 2 * (N : ℝ) * gamma * P := by positivity
  have harc_lt := strictMono_sqrt_mul_arctan_div hD hh hgp_nonneg h2ngp_nonneg h1
  unfold ergodicSumRateMPSU ergodicSumRateSPSU
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have huser : ergodicRateSPSU I gamma P D h < ergodicRateMPSU I N gamma P D h := by
    rw [ergodicRateMPSU_def]
    unfold ergodicRateSPSU
    have ht1 : (1 / (I : ℝ)) * Real.logb 2 (1 + gamma * P / (D ^ 2 + h ^ 2)) <
        (1 / (I : ℝ)) * Real.logb 2 (1 + 2 * (N : ℝ) * gamma * P / (D ^ 2 + h ^ 2)) :=
      mul_lt_mul_of_pos_left hlog_lt (by positivity)
    have ht2 : (2 / ((I : ℝ) * D * Real.log 2)) *
        (Real.sqrt (h ^ 2 + gamma * P) * Real.arctan (D / Real.sqrt (h ^ 2 + gamma * P)) -
          h * Real.arctan (D / h)) <
        (2 / ((I : ℝ) * D * Real.log 2)) *
        (Real.sqrt (h ^ 2 + 2 * (N : ℝ) * gamma * P) *
            Real.arctan (D / Real.sqrt (h ^ 2 + 2 * (N : ℝ) * gamma * P)) -
          h * Real.arctan (D / h)) := by
      apply mul_lt_mul_of_pos_left (sub_lt_sub_right harc_lt _)
      positivity
    linarith
  exact mul_lt_mul_of_pos_left huser hI'

/-- Heterogeneous-power version of Proposition 5: `multiUserSumRateSPSU < multiUserSumRateMPSU`. -/
theorem proposition_mpsu_gt_spsu_multiUserSumRate {I N : ℕ} (hI : 0 < I) (hN : 1 ≤ N)
    {gamma D h : ℝ} (hgamma : 0 < gamma) (hD : 0 < D) (hh : 0 < h)
    {P : Fin I → ℝ} (hP : ∀ i, 0 < P i) :
    multiUserSumRateSPSU gamma D h P < multiUserSumRateMPSU N gamma D h P := by
  have hne : Nonempty (Fin I) := ⟨⟨0, hI⟩⟩
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty ?_
  intro i _
  have hsingle := proposition_mpsu_gt_spsu_sumRate hI hN hgamma (hP i) hD hh
  unfold ergodicSumRateMPSU ergodicSumRateSPSU at hsingle
  exact lt_of_mul_lt_mul_left hsingle (by positivity)

/-- **Proposition 6** (`Perform_PA_LoS.tex:464-472`, Equation `(31)`):
the high-SNR slope `Λ_{i,PAs} = lim_{P_i → ∞} R_{i,PAs} / log_2(1 + P_i / σ^2)` equals `1 / I`. -/
theorem proposition_highSNRSlope_SPSU {I : ℕ} (hI : 0 < I)
    {gamma D h sigma : ℝ} (hgamma : 0 < gamma) (hD : 0 < D) (hh : 0 < h) (hsigma : 0 < sigma) :
    Tendsto (fun P => ergodicRateSPSU I gamma P D h / Real.logb 2 (1 + P / sigma ^ 2))
      atTop (nhds (1 / (I : ℝ))) := by
  have hI' : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have ha : 0 < gamma / (D ^ 2 + h ^ 2) := by positivity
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
  have hrew : ∀ᶠ P in atTop,
      ergodicRateSPSU I gamma P D h / Real.logb 2 (1 + P / sigma ^ 2) =
        (1 / (I : ℝ)) * (Real.logb 2 (1 + (gamma / (D ^ 2 + h ^ 2)) * P) /
          Real.logb 2 (1 + (sigma ^ 2)⁻¹ * P)) +
        ((2 / ((I : ℝ) * D * Real.log 2)) *
          (Real.sqrt (h ^ 2 + gamma * P) *
              Real.arctan (D / Real.sqrt (h ^ 2 + gamma * P)) -
            h * Real.arctan (D / h))) / Real.logb 2 (1 + P / sigma ^ 2) := by
    filter_upwards [hdenom.eventually_gt_atTop 1] with P hP
    have hPne : Real.logb 2 (1 + P / sigma ^ 2) ≠ 0 := by linarith
    unfold ergodicRateSPSU
    have h1 : 1 + gamma * P / (D ^ 2 + h ^ 2) = 1 + gamma / (D ^ 2 + h ^ 2) * P := by ring
    have h2 : 1 + P / sigma ^ 2 = 1 + (sigma ^ 2)⁻¹ * P := by ring
    rw [h1, h2]
    field_simp [hPne]
  refine Tendsto.congr' (Filter.EventuallyEq.symm hrew) ?_
  have hterm1 : Tendsto (fun P => (1 / (I : ℝ)) *
      (Real.logb 2 (1 + (gamma / (D ^ 2 + h ^ 2)) * P) /
        Real.logb 2 (1 + (sigma ^ 2)⁻¹ * P))) atTop (nhds (1 / (I : ℝ))) := by
    simpa using (tendsto_logb_two_ratio ha hb).const_mul (1 / (I : ℝ))
  have hnum2 : Tendsto (fun P => (2 / ((I : ℝ) * D * Real.log 2)) *
      (Real.sqrt (h ^ 2 + gamma * P) *
          Real.arctan (D / Real.sqrt (h ^ 2 + gamma * P)) -
        h * Real.arctan (D / h))) atTop
      (nhds ((2 / ((I : ℝ) * D * Real.log 2)) * (D - h * Real.arctan (D / h)))) := by
    have hbase := tendsto_sqrt_mul_arctan_div (h := h) hD (c := gamma) hgamma
    exact (hbase.sub_const (h * Real.arctan (D / h))).const_mul _
  have hterm2 : Tendsto (fun P => ((2 / ((I : ℝ) * D * Real.log 2)) *
      (Real.sqrt (h ^ 2 + gamma * P) *
          Real.arctan (D / Real.sqrt (h ^ 2 + gamma * P)) -
        h * Real.arctan (D / h))) / Real.logb 2 (1 + P / sigma ^ 2)) atTop (nhds 0) :=
    hnum2.div_atTop hdenom
  simpa using hterm1.add hterm2

end Papers.arxiv_2502_12365
