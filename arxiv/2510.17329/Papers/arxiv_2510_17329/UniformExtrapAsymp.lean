module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Godrèche, Jean-Marc Luck, "The first
   positive position of a lattice random walk", arXiv:2510.17329 (v1),
   https://arxiv.org/abs/2510.17329, DOI: https://doi.org/10.1088/1742-5468/ae2ed2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17329.Defs
public import Papers.arxiv_2510_17329.ExtrapIntegral
import Papers.arxiv_2510_17329.Factorization
import Papers.arxiv_2510_17329.UniformExtrapBounds
import Papers.arxiv_2510_17329.UniformScaling
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Large-Range Asymptotic of the Uniform Extrapolation Length

Formalizes the Section 4.2 large-`K` asymptotic formula `\ref{ellasy}`
(`ℓ = ((2 K + 1) ℓ_c + 1) / 2 + o(1)`) of `paper.tex`
(`arXiv:2510.17329v1`) for `uniformStepDist`.

## Main declarations

* `Papers.«arxiv-2510.17329».extrapolationLength_uniformStepDist_asymptotic`: large-`K`
  asymptotic expansion `uniformExtrapLength (K + 1) - ((2 (K + 1) + 1) ℓ_c + 1) / 2 → 0`.

## Source correspondence

* `paper.tex` (`arXiv:2510.17329v1`), Section `\ref{uniform}`,
  Subsection 4.2 (`\ref{ellsum1}`--`\ref{ellasy}`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2510_17329

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

public section

/-! ### Section 4.2: Extrapolation Length Asymptotic -/

private lemma group1_integral_eq :
    ∫ u in (0 : ℝ)..(Real.pi / 2), (1 / Real.sin u ^ 2 - 1 / u ^ 2) = 2 / Real.pi ∧
      ∫ u in Set.Ioi (Real.pi / 2), (1 / u ^ 2) = 2 / Real.pi := by
  have hpi2 : 0 < Real.pi / 2 := by positivity
  let H : ℝ → ℝ := fun u ↦ 1 / u - Real.cos u / Real.sin u
  have hH_tend : Tendsto H (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine squeeze_zero_norm' (a := id) ?_ continuousWithinAt_id.tendsto
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hpi2), self_mem_nhdsWithin] with u hu2 hu1
    rw [Real.norm_eq_abs]; exact one_div_sub_cot_abs_le hu1 (Set.mem_Iio.mp hu2).le
  have hleft := integral_Ioc_zero_eq_sub_of_tendsto hpi2 intervalIntegrable_one_div_sin_sq_sub
    (fun ε hε ↦ ContinuousOn.sub
      (ContinuousOn.div continuousOn_const (Real.continuous_sin.pow 2).continuousOn fun u hu ↦
        pow_ne_zero 2 (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hε.1 hu.1)
          (by linarith [Real.pi_pos, hu.2])).ne')
      (ContinuousOn.div continuousOn_const (continuous_pow 2).continuousOn
        fun u hu ↦ pow_ne_zero 2 (lt_of_lt_of_le hε.1 hu.1).ne'))
    (fun u hu ↦ by
      have hs := (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [Real.pi_pos, hu.2])).ne'
      have h1 := ((hasDerivAt_const u (1 : ℝ)).fun_div (hasDerivAt_id' u) hu.1.ne').fun_sub
        ((Real.hasDerivAt_cos u).fun_div (Real.hasDerivAt_sin u) hs)
      convert h1 using 1; field_simp [hs, hu.1.ne']; rw [Real.cos_sq']; ring) hH_tend
  rw [show H (Real.pi / 2) - 0 = 2 / Real.pi by simp [H]] at hleft
  have hright := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (fun u hu ↦ by
    convert (hasDerivAt_const u (-1 : ℝ)).fun_div (hasDerivAt_id' u)
      (lt_of_lt_of_le hpi2 hu).ne' using 1; ring) integrableOn_one_div_sq
    (by simpa using (tendsto_const_nhds (x := (-1 : ℝ))).div_atTop tendsto_id)
  rw [zero_sub, show -((-1 : ℝ) / (Real.pi / 2)) = 2 / Real.pi by
    field_simp [Real.pi_ne_zero]] at hright
  exact ⟨hleft, hright⟩

private lemma group2_integral_eq :
    (∫ u in (0 : ℝ)..(Real.pi / 2),
        (2 * Real.log (Real.sin u) / Real.sin u ^ 2 - 2 * Real.log u / u ^ 2)) -
      ∫ u in Set.Ioi (Real.pi / 2), (2 * Real.log u / u ^ 2) = -Real.pi := by
  have hpi2 : 0 < Real.pi / 2 := by positivity
  let G : ℝ → ℝ := fun u ↦ -2 * (Real.cos u / Real.sin u) * (Real.log (Real.sin u) + 1) - 2 * u +
    2 * (Real.log u + 1) / u
  have hderiv : ∀ u ∈ Set.Ioc (0 : ℝ) (Real.pi / 2), HasDerivAt G
      (2 * Real.log (Real.sin u) / Real.sin u ^ 2 - 2 * Real.log u / u ^ 2) u := fun u hu ↦ by
    have hs := (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [Real.pi_pos, hu.2])).ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ -2 * (Real.cos x / Real.sin x)) (2 / Real.sin u ^ 2) u := by
      convert ((hasDerivAt_const u (-2 : ℝ)).fun_mul
        ((Real.hasDerivAt_cos u).fun_div (Real.hasDerivAt_sin u) hs)) using 1
      field_simp [hs]; linarith [Real.sin_sq_add_cos_sq u]
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (Real.sin x) + 1) (Real.cos u / Real.sin u) u := by
      convert ((Real.hasDerivAt_sin u).log hs).fun_add (hasDerivAt_const u (1 : ℝ)) using 1; ring
    convert ((h1.fun_mul h2).fun_sub ((hasDerivAt_const u (2 : ℝ)).fun_mul
      (hasDerivAt_id' u))).fun_add (((hasDerivAt_const u (2 : ℝ)).fun_mul
        (((hasDerivAt_id' u).log hu.1.ne').fun_add (hasDerivAt_const u (1 : ℝ)))).fun_div
          (hasDerivAt_id' u) hu.1.ne') using 1
    field_simp [hs, hu.1.ne']; rw [Real.cos_sq']; ring
  have hG_tend : Tendsto G (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hlog_u : Tendsto (fun u : ℝ ↦ 2 * (u * |Real.log u|)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0) := by
      have ht : Tendsto (fun u : ℝ ↦ 2 * |Real.log u * u ^ (1 : ℝ)|)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using (tendsto_log_mul_rpow_nhdsGT_zero one_pos).abs.const_mul 2
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [Real.rpow_one, abs_mul, abs_of_pos (Set.mem_Ioi.mp hu)]; ring
    refine squeeze_zero_norm' (a := fun u ↦ 2 * (u * |Real.log u|) + (2 + 4 / 3 + 2) * u) ?_
      (by simpa using hlog_u.add ((continuousWithinAt_id.tendsto).const_mul (2 + 4 / 3 + 2)))
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hpi2), self_mem_nhdsWithin] with u hu2 hu1
    have hu1' : 0 < u := Set.mem_Ioi.mp hu1
    have hu2' : u < Real.pi / 2 := Set.mem_Iio.mp hu2
    have hsp : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu1' (by linarith [Real.pi_pos])
    have hsplit : G u = 2 * (1 / u - Real.cos u / Real.sin u) * (Real.log u + 1) -
        2 * (Real.cos u / Real.sin u) * Real.log (Real.sin u / u) - 2 * u := by
      dsimp [G]; rw [Real.log_div hsp.ne' hu1'.ne']; ring
    have ht1 : |2 * (1 / u - Real.cos u / Real.sin u) * (Real.log u + 1)| ≤
        2 * (u * |Real.log u|) + 2 * u := by
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
      have ha := one_div_sub_cot_abs_le hu1' hu2'.le
      have hb : |Real.log u + 1| ≤ |Real.log u| + 1 := (abs_add_le _ _).trans (by rw [abs_one])
      calc 2 * |1 / u - Real.cos u / Real.sin u| * |Real.log u + 1| ≤ 2 * u * (|Real.log u| + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha zero_le_two) hb (abs_nonneg _) (by positivity)
        _ = 2 * (u * |Real.log u|) + 2 * u := by ring
    have ht2 : |2 * (Real.cos u / Real.sin u) * Real.log (Real.sin u / u)| ≤ 4 / 3 * u := by
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_div, abs_of_pos hsp]
      have h1 : |Real.cos u| / Real.sin u ≤ 2 / u := by
        rw [div_le_div_iff₀ hsp hu1']
        have := Real.mul_le_sin hu1'.le hu2'.le
        have hpi : 1 / 2 ≤ 2 / Real.pi := by
          rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]
        nlinarith [Real.abs_cos_le_one u]
      have hl := abs_log_sin_div_le hu1' hu2'.le
      calc 2 * (|Real.cos u| / Real.sin u) * |Real.log (Real.sin u / u)|
          ≤ 2 * (2 / u) * (u ^ 2 / 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) hl (abs_nonneg _) (by positivity)
        _ = 4 / 3 * u := by field_simp [hu1'.ne']; ring
    rw [Real.norm_eq_abs, hsplit]
    have h3 : |2 * u| = 2 * u := abs_of_pos (mul_pos zero_lt_two hu1')
    linarith [abs_sub (2 * (1 / u - Real.cos u / Real.sin u) * (Real.log u + 1) -
      2 * (Real.cos u / Real.sin u) * Real.log (Real.sin u / u)) (2 * u),
      abs_sub (2 * (1 / u - Real.cos u / Real.sin u) * (Real.log u + 1))
        (2 * (Real.cos u / Real.sin u) * Real.log (Real.sin u / u))]
  have hleft := integral_Ioc_zero_eq_sub_of_tendsto hpi2 intervalIntegrable_two_log_sin_sub
    (fun ε hε ↦ ContinuousOn.sub
      (ContinuousOn.div (ContinuousOn.mul continuousOn_const
        (Real.continuousOn_log.comp Real.continuous_sin.continuousOn fun u hu ↦
          (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hε.1 hu.1)
            (by linarith [Real.pi_pos, hu.2])).ne'))
        (Real.continuous_sin.pow 2).continuousOn fun u hu ↦ pow_ne_zero 2
          (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hε.1 hu.1)
            (by linarith [Real.pi_pos, hu.2])).ne')
      (ContinuousOn.div (ContinuousOn.mul continuousOn_const
        (Real.continuousOn_log.comp continuousOn_id fun u hu ↦
          (lt_of_lt_of_le hε.1 hu.1).ne'))
        (continuous_pow 2).continuousOn fun u hu ↦ pow_ne_zero 2
          (lt_of_lt_of_le hε.1 hu.1).ne')) hderiv hG_tend
  rw [show G (Real.pi / 2) - 0 = -Real.pi + 2 * (Real.log (Real.pi / 2) + 1) / (Real.pi / 2) by
    simp [G]; ring] at hleft
  have hioi_tend : Tendsto (fun x : ℝ ↦ (-2 : ℝ) * (Real.log x + 1) / x) atTop (nhds 0) := by
    have h1 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    simpa using (h1.const_mul (-2 : ℝ)).congr fun x ↦ by dsimp [id]; ring
  have hright := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (fun u hu ↦ by
    have hu_ne := (lt_of_lt_of_le hpi2 hu).ne'
    convert ((hasDerivAt_const u (-2 : ℝ)).fun_mul
      (((hasDerivAt_id' u).log hu_ne).fun_add (hasDerivAt_const u (1 : ℝ)))).fun_div
        (hasDerivAt_id' u) hu_ne using 1
    field_simp [hu_ne]; ring) integrableOn_two_log_div_sq hioi_tend
  rw [zero_sub, show -((-2 : ℝ) * (Real.log (Real.pi / 2) + 1) / (Real.pi / 2)) =
      2 * (Real.log (Real.pi / 2) + 1) / (Real.pi / 2) by ring] at hright
  rw [hleft, hright]; ring

private lemma ellCont_mul_half_eq {L : ℝ} (hL : 0 < L) :
    (L * ellCont) / 2 =
      (1 / (2 * Real.pi)) *
        ((∫ u in (0 : ℝ)..(Real.pi / 2),
            (1 / u ^ 2) * Real.log ((L ^ 2 * u ^ 2 / 6) / (1 - Real.sinc (L * u)))) +
          ∫ u in Set.Ioi (Real.pi / 2),
            (1 / u ^ 2) * Real.log ((L * u) ^ 3 / (6 * (L * u - Real.sin (L * u))))) ∧
      IntervalIntegrable (fun u : ℝ ↦
        (1 / u ^ 2) * Real.log ((L ^ 2 * u ^ 2 / 6) / (1 - Real.sinc (L * u))))
        volume 0 (Real.pi / 2) ∧
      IntegrableOn (fun u : ℝ ↦
        (1 / u ^ 2) * Real.log ((L * u) ^ 3 / (6 * (L * u - Real.sin (L * u)))))
        (Set.Ioi (Real.pi / 2)) := by
  let g : ℝ → ℝ := fun q ↦ (1 / q ^ 2) * Real.log (q ^ 3 / (6 * (q - Real.sin q)))
  have hg_int_u : IntegrableOn (fun u ↦ g (L * u)) (Set.Ioi 0) :=
    (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff g 0 hL).mpr (by
      simpa [g, mul_zero] using integrableOn_ellCont)
  have hres : ∫ q in Set.Ioi (0 : ℝ), g q = L * ∫ u in Set.Ioi (0 : ℝ), g (L * u) := by
    have h1 := MeasureTheory.integral_comp_mul_left_Ioi g 0 hL
    rw [mul_zero, smul_eq_mul] at h1
    have h2 := congrArg (L * ·) h1
    rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at h2
    exact h2.symm
  have hsplit : ∫ u in Set.Ioi (0 : ℝ), g (L * u) =
      (∫ u in Set.Ioc (0 : ℝ) (Real.pi / 2), g (L * u)) +
        ∫ u in Set.Ioi (Real.pi / 2), g (L * u) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    exact MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hg_int_u.mono_set Set.Ioc_subset_Ioi_self)
      (hg_int_u.mono_set (Set.Ioi_subset_Ioi (by positivity)))
  have hrew : ∀ u : ℝ, u ≠ 0 →
      L ^ 2 * g (L * u) = (1 / u ^ 2) * Real.log ((L ^ 2 * u ^ 2 / 6) / (1 - Real.sinc (L * u))) :=
    fun u hu ↦ by
      rw [Real.sinc_of_ne_zero (mul_ne_zero hL.ne' hu)]
      dsimp [g]; rw [show (L * u) ^ 3 / (6 * (L * u - Real.sin (L * u))) =
        (L ^ 2 * u ^ 2 / 6) / (1 - Real.sin (L * u) / (L * u)) by field_simp [hL.ne', hu]]
      field_simp [hL.ne', hu]
  have hint_ioc : IntervalIntegrable (fun u ↦
      (1 / u ^ 2) * Real.log ((L ^ 2 * u ^ 2 / 6) / (1 - Real.sinc (L * u))))
      volume 0 (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    exact IntegrableOn.congr_fun ((hg_int_u.mono_set Set.Ioc_subset_Ioi_self).const_mul (L ^ 2))
      (fun u hu ↦ hrew u hu.1.ne') measurableSet_Ioc
  have hint_ioi : IntegrableOn (fun u ↦
      (1 / u ^ 2) * Real.log ((L * u) ^ 3 / (6 * (L * u - Real.sin (L * u)))))
      (Set.Ioi (Real.pi / 2)) :=
    IntegrableOn.congr_fun ((hg_int_u.mono_set (Set.Ioi_subset_Ioi (by positivity))).const_mul
      (L ^ 2)) (fun u _ ↦ by dsimp [g]; field_simp [hL.ne']) measurableSet_Ioi
  have hIoc : L ^ 2 * ∫ u in Set.Ioc (0 : ℝ) (Real.pi / 2), g (L * u) =
      ∫ u in (0 : ℝ)..(Real.pi / 2),
        (1 / u ^ 2) * Real.log ((L ^ 2 * u ^ 2 / 6) / (1 - Real.sinc (L * u))) := by
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := (0 : ℝ)))] with u hu0 _
    exact hrew u hu0
  have hIoi : L ^ 2 * ∫ u in Set.Ioi (Real.pi / 2), g (L * u) =
      ∫ u in Set.Ioi (Real.pi / 2),
        (1 / u ^ 2) * Real.log ((L * u) ^ 3 / (6 * (L * u - Real.sin (L * u)))) := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      dsimp [g]; field_simp [hL.ne']
  refine ⟨?_, hint_ioc, hint_ioi⟩
  rw [ellCont_def]; change (L * ((1 / Real.pi) * ∫ q in Set.Ioi (0 : ℝ), g q)) / 2 = _
  rw [hres, hsplit, ← hIoc, ← hIoi]; ring

private lemma uniformExtrapLength_sub_one_eq (K : ℕ) :
    uniformExtrapLength (K + 1) (by omega) - 1 =
      (1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(Real.pi / 2),
        (1 / Real.sin u ^ 2) * Real.log (((uniformSpan K ^ 2 - 1) / 6) * Real.sin u ^ 2 /
          (1 - uniformKernel (uniformSpan K) (uniformSpan K * u))) := by
  have hρ := uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1)
  obtain ⟨rf⟩ := exists_rootFactorization hρ
  rw [← extrapolationLength_uniformStepDist_eq_uniformExtrapLength (by omega : 1 ≤ K + 1) rf,
    extrapolationLength_eq_integral hρ rf, add_sub_cancel_left]
  let F : ℝ → ℝ := fun α ↦ (1 / (1 - Real.cos α)) * Real.log (2 *
    diffusionCoeff (K + 1) (uniformStepDist (K + 1)) * (1 - Real.cos α) /
    (1 - stepFourier (K + 1) (uniformStepDist (K + 1)) α))
  have hF_int : IntervalIntegrable F volume 0 (2 * Real.pi) := by
    let g : Fin (K + 1 - 1) → ℝ → ℝ := fun a α ↦ (1 / (1 - Real.cos α)) *
      (2 * Real.log ‖1 + rf.roots a‖ - Real.log ‖1 + rf.roots a * Complex.exp (Complex.I * α)‖ -
        Real.log ‖1 + rf.roots a * Complex.exp (-(Complex.I * α))‖)
    have hsum_int : IntervalIntegrable (fun α ↦ ∑ a : Fin (K + 1 - 1), g a α)
        volume 0 (2 * Real.pi) := by
      have hs := IntervalIntegrable.sum Finset.univ fun a (_ : a ∈ Finset.univ) ↦
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr
          (integrableOn_root_log_quot (rf.norm_lt_one a))
      convert hs using 1
      ext α
      simp [g]
    refine hsum_int.congr_ae ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (Real.volume_singleton
      (a := 2 * Real.pi))), ae_restrict_mem measurableSet_uIoc] with α hα hmem
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hmem
    dsimp only [F, g]
    rw [log_diffusion_ratio_eq hρ rf hmem.1 (lt_of_le_of_ne hmem.2 hα), Finset.mul_sum]
  have hF_symm : ∀ α : ℝ, F (2 * Real.pi - α) = F α := fun α ↦ by
    have hsf : stepFourier (K + 1) (uniformStepDist (K + 1)) (2 * Real.pi - α) =
        stepFourier (K + 1) (uniformStepDist (K + 1)) α := by
      simp only [stepFourier_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (k : ℝ) * (2 * Real.pi - α) = -((k : ℝ) * α) + (k : ℤ) * (2 * Real.pi) by ring,
        Real.cos_periodic.int_mul k, Real.cos_neg]
    dsimp only [F]; rw [Real.cos_two_pi_sub, hsf]
  have hhalf : ∫ α in (0 : ℝ)..(2 * Real.pi), F α = 2 * ∫ α in (0 : ℝ)..Real.pi, F α := by
    have hpi_mem : Real.pi ∈ Set.uIcc (0 : ℝ) (2 * Real.pi) :=
      Set.mem_uIcc.mpr (Or.inl ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩)
    have h1 := intervalIntegral.integral_add_adjacent_intervals (b := Real.pi)
      (hF_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hpi_mem))
      (hF_int.mono_set (Set.uIcc_subset_uIcc hpi_mem Set.right_mem_uIcc))
    have h2 : ∫ α in Real.pi..(2 * Real.pi), F α = ∫ α in (0 : ℝ)..Real.pi, F α := by
      have hcomp := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi) F (2 * Real.pi)
      rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
      rw [← hcomp]; exact intervalIntegral.integral_congr fun α _ ↦ hF_symm α
    linarith
  have hsub : ∫ α in (0 : ℝ)..Real.pi, F α = 2 * ∫ u in (0 : ℝ)..(Real.pi / 2), F (2 * u) := by
    have hcomp := intervalIntegral.integral_comp_mul_left (a := 0) (b := Real.pi / 2) F
      (two_ne_zero : (2 : ℝ) ≠ 0)
    rw [smul_eq_mul, mul_zero, show 2 * (Real.pi / 2) = Real.pi by ring] at hcomp; linarith
  have hcongr : ∫ u in (0 : ℝ)..(Real.pi / 2), F (2 * u) =
      (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..(Real.pi / 2), (1 / Real.sin u ^ 2) *
        Real.log (((uniformSpan K ^ 2 - 1) / 6) * Real.sin u ^ 2 /
          (1 - uniformKernel (uniformSpan K) (uniformSpan K * u))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := Real.pi / 2))] with u hu hmem
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hmem
    have hsin_pos : 0 < Real.sin u :=
      Real.sin_pos_of_pos_of_lt_pi hmem.1 (by linarith [Real.pi_pos, lt_of_le_of_ne hmem.2 hu])
    have hcos_id : 1 - Real.cos (2 * u) = 2 * Real.sin u ^ 2 := by
      have h1 := Real.cos_two_mul u; have h2 := Real.sin_sq_add_cos_sq u; linarith
    have hD : diffusionCoeff (K + 1) (uniformStepDist (K + 1)) =
        (uniformSpan K ^ 2 - 1) / 24 := by
      rw [diffusionCoeff_uniformStepDist, uniformSpan_def]; push_cast; ring
    have hsf : stepFourier (K + 1) (uniformStepDist (K + 1)) (2 * u) =
        uniformKernel (uniformSpan K) (uniformSpan K * u) := by
      rw [stepFourier_uniformStepDist (K + 1)
        (by rw [show 2 * u / 2 = u by ring]; exact hsin_pos.ne')]
      have hL_ne : uniformSpan K ≠ 0 := (uniformSpan_pos K).ne'
      rw [uniformKernel_def, uniformSpan_def]
      rw [show (2 * ((K + 1 : ℕ) : ℝ) + 1) * (2 * u) / 2 =
          (2 * ((K + 1 : ℕ) : ℝ) + 1) * u by ring,
        show (2 * ((K + 1 : ℕ) : ℝ) + 1) * u / (2 * ((K + 1 : ℕ) : ℝ) + 1) = u by
          field_simp [hL_ne],
        show 2 * u / 2 = u by ring]
    dsimp [F]
    rw [hcos_id, hD, hsf, show 2 * ((uniformSpan K ^ 2 - 1) / 24) * (2 * Real.sin u ^ 2) =
      ((uniformSpan K ^ 2 - 1) / 6) * Real.sin u ^ 2 by ring]; ring
  change (1 / (4 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), F α = _
  rw [hhalf, hsub, hcongr]; ring

private lemma group3_tendsto :
    Tendsto (fun K : ℕ ↦
      ∫ u in (0 : ℝ)..(Real.pi / 2), (1 / Real.sin u ^ 2 - 1 / u ^ 2) *
        (Real.log (1 - 1 / uniformSpan K ^ 2) -
          Real.log (1 - uniformKernel (uniformSpan K) (uniformSpan K * u))))
      atTop (nhds 0) ∧
      ∀ᶠ K : ℕ in atTop, IntervalIntegrable (fun u ↦ (1 / Real.sin u ^ 2 - 1 / u ^ 2) *
        (Real.log (1 - 1 / uniformSpan K ^ 2) -
          Real.log (1 - uniformKernel (uniformSpan K) (uniformSpan K * u))))
        volume 0 (Real.pi / 2) := by
  have hL100 : ∀ᶠ K : ℕ in atTop, 100 ≤ uniformSpan K := tendsto_uniformSpan.eventually_ge_atTop 100
  have hint_fn : ∀ K : ℕ, 100 ≤ uniformSpan K →
      IntervalIntegrable (fun u ↦ (1 / Real.sin u ^ 2 - 1 / u ^ 2) *
        (Real.log (1 - 1 / uniformSpan K ^ 2) -
          Real.log (1 - uniformKernel (uniformSpan K) (uniformSpan K * u))))
        volume 0 (Real.pi / 2) := fun K hLK ↦ by
    have hL_pos := uniformSpan_pos K
    have hlog_u : IntervalIntegrable
        (fun u ↦ Real.log (1 - uniformKernel (uniformSpan K) (uniformSpan K * u)))
        volume 0 (Real.pi / 2) := by
      have hc := (intervalIntegrable_log_uniformKernel hLK).comp_mul_left (c := uniformSpan K)
        eNorm_ne_top eNorm_ne_top
      rwa [zero_div, show uniformSpan K * Real.pi / 2 / uniformSpan K = Real.pi / 2 by
        field_simp [hL_pos.ne']] at hc
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp
      (intervalIntegrable_const.sub hlog_u)).bdd_mul (c := (2 : ℝ))
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    obtain ⟨h0, h2⟩ := one_div_sin_sq_sub_one_div_sq_bounds hu.1 hu.2
    rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  let C0 : ℝ := ∫ q in (0 : ℝ)..4, (2 * |Real.log q| + Real.log 200 + Real.log 3)
  have hdom_tend : Tendsto (fun K : ℕ ↦ 2 * Real.pi / uniformSpan K ^ 2 +
      (2 / uniformSpan K) * (C0 + 4 * (Real.log (uniformSpan K) + Real.log (Real.pi / 2))))
      atTop (nhds 0) := by
    have ht1 : Tendsto (fun K : ℕ ↦ 2 * Real.pi / uniformSpan K ^ 2) atTop (nhds 0) := by
      have h1 := ((tendsto_const_nhds (x := 2 * Real.pi)).div_atTop tendsto_uniformSpan).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_uniformSpan)
      simpa using h1.congr fun K ↦ by ring
    have ht2 : Tendsto (fun K : ℕ ↦ 2 * (C0 + 4 * Real.log (Real.pi / 2)) / uniformSpan K)
        atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_uniformSpan
    simpa [add_mul, mul_add] using
      (ht1.add (ht2.add (tendsto_log_uniformSpan_div.const_mul 8))).congr fun K ↦ by ring
  refine ⟨squeeze_zero_norm' ?_ hdom_tend,
    by filter_upwards [hL100] with K hLK; exact hint_fn K hLK⟩
  filter_upwards [hL100] with K hLK
  have hL_pos := uniformSpan_pos K
  have hT : 4 ≤ uniformSpan K * Real.pi / 2 := by nlinarith [Real.two_le_pi]
  have hlog_q_abs := (intervalIntegrable_log_uniformKernel hLK).abs
  have hlog_u_abs : IntervalIntegrable
      (fun u ↦ |Real.log (1 - uniformKernel (uniformSpan K) (uniformSpan K * u))|)
      volume 0 (Real.pi / 2) := by
    have hc := hlog_q_abs.comp_mul_left (c := uniformSpan K) eNorm_ne_top eNorm_ne_top
    rwa [zero_div, show uniformSpan K * Real.pi / 2 / uniformSpan K = Real.pi / 2 by
      field_simp [hL_pos.ne']] at hc
  have hbound_int : ‖∫ u in (0 : ℝ)..(Real.pi / 2), (1 / Real.sin u ^ 2 - 1 / u ^ 2) *
      (Real.log (1 - 1 / uniformSpan K ^ 2) -
        Real.log (1 - uniformKernel (uniformSpan K) (uniformSpan K * u)))‖ ≤
      ∫ u in (0 : ℝ)..(Real.pi / 2),
        (2 * |Real.log (1 - 1 / uniformSpan K ^ 2)| +
          2 * |Real.log (1 - uniformKernel (uniformSpan K) (uniformSpan K * u))|) := by
    refine (intervalIntegral.norm_integral_le_integral_norm
      (by positivity : (0 : ℝ) ≤ Real.pi / 2)).trans ?_
    simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    refine MeasureTheory.setIntegral_mono_ae_restrict
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp (hint_fn K hLK).norm)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp
        (intervalIntegrable_const.add (hlog_u_abs.const_mul 2))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    obtain ⟨h0, h2⟩ := one_div_sin_sq_sub_one_div_sq_bounds hu.1 hu.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    have htri := abs_sub (Real.log (1 - 1 / uniformSpan K ^ 2))
      (Real.log (1 - uniformKernel (uniformSpan K) (uniformSpan K * u)))
    nlinarith [abs_nonneg (Real.log (1 - 1 / uniformSpan K ^ 2)),
      abs_nonneg (Real.log (1 - uniformKernel (uniformSpan K) (uniformSpan K * u)))]
  have h4_mem : (4 : ℝ) ∈ Set.uIcc (0 : ℝ) (uniformSpan K * Real.pi / 2) :=
    Set.mem_uIcc.mpr (Or.inl ⟨by norm_num, hT⟩)
  have h04_le : ∫ q in (0 : ℝ)..4, |Real.log (1 - uniformKernel (uniformSpan K) q)| ≤ C0 := by
    have hdom : IntervalIntegrable (fun q ↦ 2 * |Real.log q| + Real.log 200 + Real.log 3)
        volume 0 4 :=
      (((intervalIntegral.intervalIntegrable_log' (a := 0) (b := 4)).abs.const_mul 2).add
        intervalIntegrable_const).add intervalIntegrable_const
    dsimp only [C0]
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4)]
    refine MeasureTheory.setIntegral_mono_ae_restrict
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
        (hlog_q_abs.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc h4_mem)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hdom) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    exact abs_log_one_sub_uniformKernel_Ioc_four hLK hq.1 hq.2
  have h4T_le : ∫ q in (4 : ℝ)..(uniformSpan K * Real.pi / 2),
      |Real.log (1 - uniformKernel (uniformSpan K) q)| ≤
      4 * (Real.log (uniformSpan K * Real.pi / 2) - Real.log 4) := by
    have hinv : IntervalIntegrable (fun q : ℝ ↦ 4 / q) volume 4 (uniformSpan K * Real.pi / 2) :=
      ContinuousOn.intervalIntegrable_of_Icc hT (ContinuousOn.div continuousOn_const
        continuousOn_id fun q hq ↦ (by linarith [hq.1] : q ≠ 0))
    have hmono := intervalIntegral.integral_mono_on hT
      (hlog_q_abs.mono_set (Set.uIcc_subset_uIcc h4_mem Set.right_mem_uIcc)) hinv fun q hq ↦ by
        have hq0 : 0 < q := by linarith [hq.1]
        have habs := abs_uniformKernel_le_two_div hL_pos hq0 hq.2
        have h2q : |-(uniformKernel (uniformSpan K) q)| ≤ 1 / 2 := by
          rw [abs_neg]; exact habs.trans ((div_le_iff₀ hq0).mpr (by linarith [hq.1]))
        have hl := abs_log_one_add_le h2q
        rw [← sub_eq_add_neg, abs_neg] at hl
        exact hl.trans (by linarith [show (2 : ℝ) * (2 / q) = 4 / q by ring])
    have hint_inv : ∫ q in (4 : ℝ)..(uniformSpan K * Real.pi / 2), 4 / q =
        4 * (Real.log (uniformSpan K * Real.pi / 2) - Real.log 4) := by
      have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun q : ℝ ↦ 4 * Real.log q)
        (fun q hq ↦ by
          rw [Set.uIcc_of_le hT] at hq
          have hq0 : q ≠ 0 := by linarith [hq.1]
          convert (hasDerivAt_const q (4 : ℝ)).fun_mul ((hasDerivAt_id' q).log hq0) using 1
          ring) hinv
      rw [hd]; ring
    linarith
  have hlog_const : |Real.log (1 - 1 / uniformSpan K ^ 2)| ≤ 2 / uniformSpan K ^ 2 := by
    have h1 := abs_log_one_add_le (x := -(1 / uniformSpan K ^ 2))
      (by
        rw [abs_neg, abs_of_pos (by positivity)]
        exact (div_le_iff₀ (by positivity)).mpr (by nlinarith))
    rw [← sub_eq_add_neg, abs_neg, abs_of_pos (by positivity : 0 < 1 / uniformSpan K ^ 2)] at h1
    exact h1.trans_eq (by ring)
  have hadj := intervalIntegral.integral_add_adjacent_intervals (b := (4 : ℝ))
    (hlog_q_abs.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc h4_mem))
    (hlog_q_abs.mono_set (Set.uIcc_subset_uIcc h4_mem Set.right_mem_uIcc))
  have hcomp := intervalIntegral.integral_comp_mul_left (a := 0) (b := Real.pi / 2)
    (fun q ↦ |Real.log (1 - uniformKernel (uniformSpan K) q)|) hL_pos.ne'
  rw [smul_eq_mul, mul_zero,
    show uniformSpan K * (Real.pi / 2) = uniformSpan K * Real.pi / 2 by ring] at hcomp
  have hadd_i : ∫ u in (0 : ℝ)..(Real.pi / 2),
      (2 * |Real.log (1 - 1 / uniformSpan K ^ 2)| +
        2 * |Real.log (1 - uniformKernel (uniformSpan K) (uniformSpan K * u))|) =
      Real.pi * |Real.log (1 - 1 / uniformSpan K ^ 2)| +
        (2 / uniformSpan K) * ∫ q in (0 : ℝ)..(uniformSpan K * Real.pi / 2),
          |Real.log (1 - uniformKernel (uniformSpan K) q)| := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hlog_u_abs.const_mul 2),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul, hcomp]; ring
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlogT : Real.log (uniformSpan K * Real.pi / 2) =
      Real.log (uniformSpan K) + Real.log (Real.pi / 2) := by
    rw [mul_div_assoc, Real.log_mul hL_pos.ne' (by positivity)]
  rw [hadd_i, ← hadj] at hbound_int
  have h4T_le' : ∫ q in (4 : ℝ)..(uniformSpan K * Real.pi / 2),
      |Real.log (1 - uniformKernel (uniformSpan K) q)| ≤
      4 * (Real.log (uniformSpan K) + Real.log (Real.pi / 2)) := by
    rw [hlogT] at h4T_le; linarith
  calc ‖∫ u in (0 : ℝ)..(Real.pi / 2), (1 / Real.sin u ^ 2 - 1 / u ^ 2) *
        (Real.log (1 - 1 / uniformSpan K ^ 2) -
          Real.log (1 - uniformKernel (uniformSpan K) (uniformSpan K * u)))‖
      ≤ Real.pi * |Real.log (1 - 1 / uniformSpan K ^ 2)| + (2 / uniformSpan K) *
          ((∫ q in (0 : ℝ)..4, |Real.log (1 - uniformKernel (uniformSpan K) q)|) +
            ∫ q in (4 : ℝ)..(uniformSpan K * Real.pi / 2),
              |Real.log (1 - uniformKernel (uniformSpan K) q)|) := hbound_int
    _ ≤ Real.pi * (2 / uniformSpan K ^ 2) + (2 / uniformSpan K) *
          (C0 + 4 * (Real.log (uniformSpan K) + Real.log (Real.pi / 2))) := by
        have := Real.pi_pos; gcongr
    _ = 2 * Real.pi / uniformSpan K ^ 2 + (2 / uniformSpan K) *
          (C0 + 4 * (Real.log (uniformSpan K) + Real.log (Real.pi / 2))) := by ring

/-- Large-`K` asymptotic `ℓ = ((2 K + 1) ℓ_c + 1) / 2 + o(1)` of the extrapolation length for
`uniformStepDist`. -/
theorem extrapolationLength_uniformStepDist_asymptotic :
    Tendsto
      (fun K : ℕ ↦
        uniformExtrapLength (K + 1) (by omega) -
          ((2 * ((K + 1 : ℕ) : ℝ) + 1) * ellCont + 1) / 2)
      atTop (nhds 0) := by
  obtain ⟨hg3, hg3_int⟩ := group3_tendsto
  obtain ⟨hg4, hg4_int⟩ := group4_tendsto
  obtain ⟨hg5, hg5_int⟩ := group5_tendsto
  have hcomb : Tendsto (fun K : ℕ ↦ (1 / (2 * Real.pi)) *
      ((∫ u in (0 : ℝ)..(Real.pi / 2), (1 / Real.sin u ^ 2 - 1 / u ^ 2) *
        (Real.log (1 - 1 / uniformSpan K ^ 2) -
          Real.log (1 - uniformKernel (uniformSpan K) (uniformSpan K * u)))) -
      (∫ u in Set.Ioi (Real.pi / 2),
        (1 / u ^ 2) *
          Real.log (uniformSpan K * u / (uniformSpan K * u - Real.sin (uniformSpan K * u)))) +
      uniformSpan K * ∫ q in (0 : ℝ)..(uniformSpan K * Real.pi / 2), (1 / q ^ 2) * Real.log
        ((1 - 1 / uniformSpan K ^ 2) * (1 - Real.sinc q) /
          (1 - uniformKernel (uniformSpan K) q))))
      atTop (nhds 0) := by
    simpa using ((hg3.sub hg4).add hg5).const_mul (1 / (2 * Real.pi))
  refine hcomb.congr' ?_
  filter_upwards [tendsto_uniformSpan.eventually_ge_atTop 100, hg3_int, hg5_int]
    with K hLK h3_int h5_int
  have hL_pos := uniformSpan_pos K
  have hpi2 : 0 < Real.pi / 2 := by positivity
  obtain ⟨hEll, hG_int, hH_int⟩ := ellCont_mul_half_eq hL_pos
  have hD1_int : IntervalIntegrable (fun u : ℝ ↦
      (1 / Real.sin u ^ 2 - 1 / u ^ 2) * Real.log (uniformSpan K ^ 2 / 6))
      volume 0 (Real.pi / 2) :=
    intervalIntegrable_one_div_sin_sq_sub.mul_const _
  have hD2_int := intervalIntegrable_two_log_sin_sub
  have hD5_int : IntervalIntegrable (fun u : ℝ ↦ (1 / u ^ 2) * Real.log
      ((1 - 1 / uniformSpan K ^ 2) * (1 - Real.sinc (uniformSpan K * u)) /
        (1 - uniformKernel (uniformSpan K) (uniformSpan K * u))))
      volume 0 (Real.pi / 2) := by
    have hc := (h5_int.comp_mul_left (c := uniformSpan K) eNorm_ne_top eNorm_ne_top).const_mul
      (uniformSpan K ^ 2)
    rw [zero_div, show uniformSpan K * Real.pi / 2 / uniformSpan K = Real.pi / 2 by
      field_simp [hL_pos.ne']] at hc
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi2.le] at hc ⊢
    exact IntegrableOn.congr_fun hc (fun u _ ↦ by field_simp [hL_pos.ne']) measurableSet_Ioc
  have hD5_eq : ∫ u in (0 : ℝ)..(Real.pi / 2), (1 / u ^ 2) * Real.log
      ((1 - 1 / uniformSpan K ^ 2) * (1 - Real.sinc (uniformSpan K * u)) /
        (1 - uniformKernel (uniformSpan K) (uniformSpan K * u))) =
      uniformSpan K * ∫ q in (0 : ℝ)..(uniformSpan K * Real.pi / 2), (1 / q ^ 2) * Real.log
        ((1 - 1 / uniformSpan K ^ 2) * (1 - Real.sinc q) /
          (1 - uniformKernel (uniformSpan K) q)) := by
    have hcomp := intervalIntegral.integral_comp_mul_left (a := 0) (b := Real.pi / 2)
      (fun q ↦ (1 / q ^ 2) * Real.log ((1 - 1 / uniformSpan K ^ 2) * (1 - Real.sinc q) /
        (1 - uniformKernel (uniformSpan K) q))) hL_pos.ne'
    rw [smul_eq_mul, mul_zero,
      show uniformSpan K * (Real.pi / 2) = uniformSpan K * Real.pi / 2 by ring] at hcomp
    have hpull : ∫ u in (0 : ℝ)..(Real.pi / 2), (1 / u ^ 2) * Real.log
        ((1 - 1 / uniformSpan K ^ 2) * (1 - Real.sinc (uniformSpan K * u)) /
          (1 - uniformKernel (uniformSpan K) (uniformSpan K * u))) =
        uniformSpan K ^ 2 * ∫ u in (0 : ℝ)..(Real.pi / 2), (1 / (uniformSpan K * u) ^ 2) *
          Real.log ((1 - 1 / uniformSpan K ^ 2) * (1 - Real.sinc (uniformSpan K * u)) /
            (1 - uniformKernel (uniformSpan K) (uniformSpan K * u))) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ ↦ by field_simp [hL_pos.ne']
    rw [hpull, hcomp]; field_simp [hL_pos.ne']
  have hF_ae : ∫ u in (0 : ℝ)..(Real.pi / 2),
      (1 / Real.sin u ^ 2) * Real.log (((uniformSpan K ^ 2 - 1) / 6) * Real.sin u ^ 2 /
        (1 - uniformKernel (uniformSpan K) (uniformSpan K * u))) =
      (∫ u in (0 : ℝ)..(Real.pi / 2),
        (1 / u ^ 2) *
          Real.log ((uniformSpan K ^ 2 * u ^ 2 / 6) / (1 - Real.sinc (uniformSpan K * u)))) +
      (∫ u in (0 : ℝ)..(Real.pi / 2),
        (1 / Real.sin u ^ 2 - 1 / u ^ 2) * Real.log (uniformSpan K ^ 2 / 6)) +
      (∫ u in (0 : ℝ)..(Real.pi / 2),
        (2 * Real.log (Real.sin u) / Real.sin u ^ 2 - 2 * Real.log u / u ^ 2)) +
      (∫ u in (0 : ℝ)..(Real.pi / 2), (1 / Real.sin u ^ 2 - 1 / u ^ 2) *
        (Real.log (1 - 1 / uniformSpan K ^ 2) -
          Real.log (1 - uniformKernel (uniformSpan K) (uniformSpan K * u)))) +
      (∫ u in (0 : ℝ)..(Real.pi / 2), (1 / u ^ 2) * Real.log ((1 - 1 / uniformSpan K ^ 2) *
        (1 - Real.sinc (uniformSpan K * u)) /
          (1 - uniformKernel (uniformSpan K) (uniformSpan K * u)))) := by
    have hsum_eq : ∫ u in (0 : ℝ)..(Real.pi / 2),
        (1 / Real.sin u ^ 2) * Real.log (((uniformSpan K ^ 2 - 1) / 6) * Real.sin u ^ 2 /
          (1 - uniformKernel (uniformSpan K) (uniformSpan K * u))) =
        ∫ u in (0 : ℝ)..(Real.pi / 2),
          (((1 / u ^ 2) * Real.log ((uniformSpan K ^ 2 * u ^ 2 / 6) /
              (1 - Real.sinc (uniformSpan K * u))) +
            (1 / Real.sin u ^ 2 - 1 / u ^ 2) * Real.log (uniformSpan K ^ 2 / 6) +
            (2 * Real.log (Real.sin u) / Real.sin u ^ 2 - 2 * Real.log u / u ^ 2) +
            (1 / Real.sin u ^ 2 - 1 / u ^ 2) * (Real.log (1 - 1 / uniformSpan K ^ 2) -
              Real.log (1 - uniformKernel (uniformSpan K) (uniformSpan K * u)))) +
            (1 / u ^ 2) * Real.log ((1 - 1 / uniformSpan K ^ 2) *
              (1 - Real.sinc (uniformSpan K * u)) /
              (1 - uniformKernel (uniformSpan K) (uniformSpan K * u)))) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with u hmem
      rw [Set.uIoc_of_le hpi2.le] at hmem
      have hu1 : 0 < u := hmem.1
      have hsp : 0 < Real.sin u :=
        Real.sin_pos_of_pos_of_lt_pi hu1 (by linarith [Real.pi_pos, hmem.2])
      have hLu_pos : 0 < uniformSpan K * u := mul_pos hL_pos hu1
      have hLu_T : uniformSpan K * u ≤ uniformSpan K * Real.pi / 2 := by nlinarith [hmem.2]
      have hker_pos := one_sub_uniformKernel_pos hLK hLu_pos hLu_T
      have hsinc_pos : 0 < 1 - Real.sinc (uniformSpan K * u) := by
        rw [Real.sinc_of_ne_zero hLu_pos.ne']
        exact sub_pos.mpr ((div_lt_one hLu_pos).mpr (Real.sin_lt hLu_pos))
      have h1mL : 0 < 1 - 1 / uniformSpan K ^ 2 := by
        have : 1 / uniformSpan K ^ 2 ≤ 1 / 10000 :=
          one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        linarith
      have hL26 : 0 < uniformSpan K ^ 2 / 6 := by positivity
      have hl1 : Real.log (((uniformSpan K ^ 2 - 1) / 6) * Real.sin u ^ 2 /
          (1 - uniformKernel (uniformSpan K) (uniformSpan K * u))) =
          Real.log (uniformSpan K ^ 2 / 6) + Real.log (1 - 1 / uniformSpan K ^ 2) +
            2 * Real.log (Real.sin u) -
            Real.log (1 - uniformKernel (uniformSpan K) (uniformSpan K * u)) := by
        rw [show ((uniformSpan K ^ 2 - 1) / 6) * Real.sin u ^ 2 /
              (1 - uniformKernel (uniformSpan K) (uniformSpan K * u)) =
            ((uniformSpan K ^ 2 / 6) * (1 - 1 / uniformSpan K ^ 2) * Real.sin u ^ 2) /
              (1 - uniformKernel (uniformSpan K) (uniformSpan K * u)) by field_simp [hL_pos.ne'],
          Real.log_div (by positivity) hker_pos.ne', Real.log_mul (by positivity) (by positivity),
          Real.log_mul hL26.ne' h1mL.ne', Real.log_pow]; push_cast; ring
      have hl2 : Real.log ((uniformSpan K ^ 2 * u ^ 2 / 6) /
            (1 - Real.sinc (uniformSpan K * u))) =
          Real.log (uniformSpan K ^ 2 / 6) + 2 * Real.log u -
            Real.log (1 - Real.sinc (uniformSpan K * u)) := by
        rw [show uniformSpan K ^ 2 * u ^ 2 / 6 = (uniformSpan K ^ 2 / 6) * u ^ 2 by ring,
          Real.log_div (by positivity) hsinc_pos.ne', Real.log_mul hL26.ne' (by positivity),
          Real.log_pow]; push_cast; ring
      have hl3 : Real.log ((1 - 1 / uniformSpan K ^ 2) * (1 - Real.sinc (uniformSpan K * u)) /
          (1 - uniformKernel (uniformSpan K) (uniformSpan K * u))) =
          Real.log (1 - 1 / uniformSpan K ^ 2) + Real.log (1 - Real.sinc (uniformSpan K * u)) -
            Real.log (1 - uniformKernel (uniformSpan K) (uniformSpan K * u)) := by
        rw [Real.log_div (by positivity) hker_pos.ne', Real.log_mul h1mL.ne' hsinc_pos.ne']
      rw [hl1, hl2, hl3]; ring
    rw [hsum_eq, intervalIntegral.integral_add
      (((hG_int.add hD1_int).add hD2_int).add h3_int) hD5_int,
      intervalIntegral.integral_add ((hG_int.add hD1_int).add hD2_int) h3_int,
      intervalIntegral.integral_add (hG_int.add hD1_int) hD2_int,
      intervalIntegral.integral_add hG_int hD1_int]
  let fC1 : ℝ → ℝ := fun u ↦ (1 / u ^ 2) * Real.log (uniformSpan K ^ 2 / 6)
  let fC2 : ℝ → ℝ := fun u ↦ 2 * Real.log u / u ^ 2
  let fC3 : ℝ → ℝ := fun u ↦ (1 / u ^ 2) *
    Real.log (uniformSpan K * u / (uniformSpan K * u - Real.sin (uniformSpan K * u)))
  have hC1_int : IntegrableOn fC1 (Set.Ioi (Real.pi / 2)) := integrableOn_one_div_sq.mul_const _
  have hC2_int : IntegrableOn fC2 (Set.Ioi (Real.pi / 2)) := integrableOn_two_log_div_sq
  have h12_int : IntegrableOn (fun u ↦ fC1 u + fC2 u) (Set.Ioi (Real.pi / 2)) :=
    hC1_int.add hC2_int
  have hC3_int : IntegrableOn fC3 (Set.Ioi (Real.pi / 2)) := hg4_int K
  have hH_eq : ∫ u in Set.Ioi (Real.pi / 2),
      (1 / u ^ 2) * Real.log ((uniformSpan K * u) ^ 3 /
        (6 * (uniformSpan K * u - Real.sin (uniformSpan K * u)))) =
      (∫ u in Set.Ioi (Real.pi / 2), (1 / u ^ 2) * Real.log (uniformSpan K ^ 2 / 6)) +
      (∫ u in Set.Ioi (Real.pi / 2), 2 * Real.log u / u ^ 2) +
      (∫ u in Set.Ioi (Real.pi / 2), (1 / u ^ 2) *
        Real.log (uniformSpan K * u / (uniformSpan K * u - Real.sin (uniformSpan K * u)))) := by
    have hcongr : ∫ u in Set.Ioi (Real.pi / 2), (1 / u ^ 2) *
        Real.log ((uniformSpan K * u) ^ 3 /
          (6 * (uniformSpan K * u - Real.sin (uniformSpan K * u)))) =
        ∫ u in Set.Ioi (Real.pi / 2), (fC1 u + fC2 u) + fC3 u := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu_pos : 0 < u := lt_trans hpi2 hu
      have hLu4 : 4 < uniformSpan K * u := by
        have := Set.mem_Ioi.mp hu; nlinarith [Real.two_le_pi]
      have hsub_pos : 0 < uniformSpan K * u - Real.sin (uniformSpan K * u) := by
        linarith [Real.abs_sin_le_one (uniformSpan K * u),
          le_abs_self (Real.sin (uniformSpan K * u))]
      rw [show (uniformSpan K * u) ^ 3 /
            (6 * (uniformSpan K * u - Real.sin (uniformSpan K * u))) =
          ((uniformSpan K ^ 2 / 6) * u ^ 2) *
            (uniformSpan K * u / (uniformSpan K * u - Real.sin (uniformSpan K * u))) by
          field_simp [hsub_pos.ne'],
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
      dsimp only [fC1, fC2, fC3]; push_cast; ring
    rw [hcongr, MeasureTheory.integral_add h12_int hC3_int,
      MeasureTheory.integral_add hC1_int hC2_int]
  have hg1 := group1_integral_eq
  have hD1_eq : ∫ u in (0 : ℝ)..(Real.pi / 2),
      (1 / Real.sin u ^ 2 - 1 / u ^ 2) * Real.log (uniformSpan K ^ 2 / 6) =
      (2 / Real.pi) * Real.log (uniformSpan K ^ 2 / 6) := by
    rw [intervalIntegral.integral_mul_const, hg1.1]
  have hC1_eq : ∫ u in Set.Ioi (Real.pi / 2),
      (1 / u ^ 2) * Real.log (uniformSpan K ^ 2 / 6) =
      (2 / Real.pi) * Real.log (uniformSpan K ^ 2 / 6) := by
    rw [MeasureTheory.integral_mul_const, hg1.2]
  have hg2 := group2_integral_eq
  have hsub := uniformExtrapLength_sub_one_eq K
  have hpi_c : (1 / (2 * Real.pi)) * (-Real.pi) + 1 / 2 = 0 := by
    field_simp [Real.pi_ne_zero]; ring
  have h2 : (1 / (2 * Real.pi)) *
      ((∫ u in (0 : ℝ)..(Real.pi / 2),
          (2 * Real.log (Real.sin u) / Real.sin u ^ 2 - 2 * Real.log u / u ^ 2)) -
        ∫ u in Set.Ioi (Real.pi / 2), (2 * Real.log u / u ^ 2)) + 1 / 2 = 0 := by
    rw [hg2]; exact hpi_c
  rw [show uniformExtrapLength (K + 1) (by omega) -
      ((2 * ((K + 1 : ℕ) : ℝ) + 1) * ellCont + 1) / 2 =
      (uniformExtrapLength (K + 1) (by omega) - 1) - (uniformSpan K * ellCont) / 2 + 1 / 2 by
      rw [uniformSpan_def]; ring,
    hsub, hEll, hF_ae, hH_eq, hD1_eq, hC1_eq, hD5_eq]
  linear_combination -h2

end

end Papers.arxiv_2510_17329
