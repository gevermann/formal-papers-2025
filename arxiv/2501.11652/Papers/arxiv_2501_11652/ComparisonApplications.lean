module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alberto Cabada and Paula Cambeses-Franco, "Reflection equation with piecewise constant
   arguments", arXiv:2501.11652 (v2), https://arxiv.org/abs/2501.11652. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_11652.Comparison
public import Papers.arxiv_2501_11652.Defs
public import Papers.arxiv_2501_11652.FirstOrderComparison
public import Papers.arxiv_2501_11652.KernelReduction
public import Papers.arxiv_2501_11652.KnownProblem
public import Papers.arxiv_2501_11652.PeriodicPiecewise
public import Papers.arxiv_2501_11652.ReflectionGreen
public import Papers.arxiv_2501_11652.SecondOrderGreen

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2501_11652.ConstantSignUnit
import Papers.arxiv_2501_11652.ConstantSignUnitMin
import Papers.arxiv_2501_11652.ConstantSignUnitRegions
import Papers.arxiv_2501_11652.ReflectionGreenSign
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Section 4 Applications: System Instantiations, `Ω^1` Bridge, and Guarded Infimum

This module instantiates the abstract comparison and fixed-point boundary framework from
`Comparison.lean`, `FirstOrderComparison.lean`, and `IntervalComparison.lean` (Sections 4.1–4.2
and Remark 4.4 of `arXiv:2501.11652v2`) on the concrete periodic kernels `reflPieceGreen`
(`\overline{H}_{m, M}`), `reflGreen` (`\overline{G}_m`), `secondOrderGreen` (`G_m`, order `n = 2`),
`simplePieceGreen` (`H_{m, M}`), and `simpleGreen` (`G_m`). It also bridges
`IsReflPiecewiseSolution` to the classical-piecewise solution space `Ω^1` and establishes the
guarded-vs-unguarded `\label{igualdadM}` discrepancy.

## Main declarations

- `Papers.arxiv_2501_11652.isReflPiecewiseSolution_iff_isGeneralNonlocalBVPSol`,
  `inOmega_of_isReflPiecewiseSolution`, `isReflPieceBVPSolution_iff_of_isPiecewiseRightCont`:
  equivalences linking `IsReflPiecewiseSolution` to `IsGeneralNonlocalBVPSol`, `InOmega 1 T`,
  and `IsReflPieceBVPSolution`.
- `Papers.arxiv_2501_11652.isParamBVPSystem_reflPieceGreen`, `isParamBVPSystem_reflGreen`,
  `isIntervalParamBVPSystem_simplePieceGreen`, `isIntervalParamBVPSystem_simpleGreen`,
  `isGeneralParamBVPSystem_secondOrderGreen`: concrete `IsParamBVPSystem`,
  `IsIntervalParamBVPSystem`, and second-order (`n = 2`) `IsGeneralParamBVPSystem` instances
  without callbacks.
- `Papers.arxiv_2501_11652.tendsto_reflPieceGreen_snd_right_everywhere`,
  `continuousAt_reflPieceGreen_snd_off_pt_break`, `reflPieceGreen_param_variation`,
  `reflPieceGreen_strictAnti_in_M_of_pos`, `param_lt_of_reflPieceGreen_neg_pos_M`,
  `param_lt_of_reflPieceGreen_neg_pos_m`, `reflPieceGreen_strictAnti_in_m_of_pos`,
  `reflPieceGreen_fixedPointOp_eq_of_zero`, `simplePieceGreen_param_variation`,
  `simplePieceGreen_strictAnti_in_M_of_pos`: Section 4.1–4.2 instantiations for
  `\overline{H}_{m, M}` and `H_{m, M}`.
- `Papers.arxiv_2501_11652.igualdadM_unguarded_discrepancy`: guarded `IsGLB` at
  `T = 1, m = π / 6, M_bar = 0, M₀ = (π / 12) * (-1 + √3)` (`M₀ ∉ S_guarded`) vs. failure of
  the unguarded infimum `\eqref{igualdadM}` due to negative solutions `M ≤ -2`.

## Source correspondence

Formalized from `arXiv:2501.11652v2` (`Artigo-reflection-piecewise-periodico-v2.tex`),
Sections 4.1–4.2 (lines 489–765), Remark 4.4 (lines 830–832), and Section 5.2 (lines
1084–1096, 1216–1266).

## Formalization Notes

In `\label{igualdadM}` (lines 705–713), omitting the lower guard `M > \overline{M}` admits
unboundedly negative fixed points (`M ≤ -2` at `T = 1, m = π / 6, s = 1 / 2`), whereas adding
`M > \overline{M} = 0` yields `IsGLB S_guarded M₀` with `M₀ = (π / 12) * (-1 + √3) ∉ S_guarded`
(`igualdadM_unguarded_discrepancy`). Verified under standard Lean axioms.
-/

open Filter MeasureTheory Set Topology
open scoped Function

namespace Papers.arxiv_2501_11652

public section

private lemma ae_ne_CA (c : ℝ) : ∀ᵐ x : ℝ, x ≠ c := by simp [ae_iff, measure_singleton]

/-! ### Solution-space equivalences and `Ω^1` bridge -/

/-- Equivalence between `IsReflPiecewiseSolution T m M h v` and the general `n = 1` nonlocal BVP
predicate `IsGeneralNonlocalBVPSol` on `[-T, T]`. -/
theorem isReflPiecewiseSolution_iff_isGeneralNonlocalBVPSol {T m M : ℝ} (hT : 0 < T)
    {h v : ℝ → ℝ} :
    IsReflPiecewiseSolution T m M h v ↔
      IsGeneralNonlocalBVPSol 1 (fun _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ -1) T
        (fun _ ↦ m) (fun _ ↦ M) h v := by
  constructor
  · rintro ⟨hac, hode, hper⟩
    refine ⟨(inSobolevW1_one_iff (by linarith : -T ≤ T)).mpr hac, ?_, fun _ ↦ ?_⟩
    · rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hode] with t ht ht_mem
      rw [linearDiffOp_def, Fin.sum_univ_one]
      simp only [Fin.isValue, Fin.val_zero, Nat.sub_self, iteratedDerivWithin_one,
        iteratedDerivWithin_zero, Pi.zero_apply, zero_mul, add_zero, Fin.sum_univ_one]
      rw [(ht ht_mem).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by linarith : -T < T) t
        ht_mem)]
      ring
    · rw [twoPointBC_def, Fin.sum_univ_one]
      simp only [Fin.isValue, Fin.val_zero, iteratedDerivWithin_zero, one_mul, neg_one_mul]
      linarith
  · rintro ⟨hw1, hode, hbc⟩
    have hac := (inSobolevW1_one_iff (by linarith : -T ≤ T)).mp hw1
    refine ⟨hac, ?_, ?_⟩
    · have hdiff := hac.ae_differentiableAt; rw [uIcc_of_le (by linarith : -T ≤ T)] at hdiff
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hode, hdiff,
        ae_ne_CA (-T), ae_ne_CA T] with t ht hd ht1 ht2 ht_mem
      have hd1 := (hd (Ioo_subset_Icc_self ⟨ht_mem.1.lt_of_ne' ht1,
        ht_mem.2.lt_of_ne ht2⟩)).hasDerivAt
      have ht1' := ht ht_mem
      rw [linearDiffOp_def, Fin.sum_univ_one] at ht1'
      simp only [Fin.isValue, Fin.val_zero, Nat.sub_self, iteratedDerivWithin_one,
        iteratedDerivWithin_zero, Pi.zero_apply, zero_mul, add_zero, Fin.sum_univ_one] at ht1'
      rw [hd1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by linarith : -T < T) t ht_mem)]
        at ht1'
      exact hd1.congr_deriv (by linarith)
    · have hbc0 := hbc 0
      rw [twoPointBC_def, Fin.sum_univ_one] at hbc0
      simp only [Fin.isValue, Fin.val_zero, iteratedDerivWithin_zero, one_mul, neg_one_mul]
        at hbc0
      linarith

private noncomputable def truncRC (T t : ℝ) : ℤ :=
  if t < 0 then ⌊t⌋ + 1 else if t = T ∧ (⌊T⌋ : ℝ) = T then ⌊T⌋ - 1 else ⌊t⌋

private lemma truncRC_eq_of_neg {T t : ℝ} (ht : t < 0) : truncRC T t = ⌊t⌋ + 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

private lemma truncRC_eq_of_nonneg_lt {T t : ℝ} (ht0 : 0 ≤ t) (htT : t < T) :
    truncRC T t = ⌊t⌋ := by
  simp only [truncRC, not_lt.mpr ht0, ↓reduceIte, htT.ne, false_and]

private lemma truncRC_eq_of_nonneg_ne_int {T t : ℝ} (ht0 : 0 ≤ t) (hT : (⌊T⌋ : ℝ) ≠ T) :
    truncRC T t = ⌊t⌋ := by
  simp only [truncRC, not_lt.mpr ht0, ↓reduceIte, hT, and_false]

private lemma isPiecewiseRightCont_comp_truncRC {T : ℝ} (hT : 0 < T) (v : ℝ → ℝ) :
    IsPiecewiseRightCont T (fun t ↦ v (truncRC T t)) := by
  have hzero_ev : (fun x ↦ truncRC T x) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℤ) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (lt_min one_pos hT)] with x hx
    rcases lt_or_ge x 0 with hx0 | hx0
    · rw [truncRC_eq_of_neg hx0, show ⌊x⌋ = -1 from Int.floor_eq_iff.mpr
        ⟨by exact_mod_cast hx.1.le, by simpa using hx0⟩]; norm_num
    · rw [truncRC_eq_of_nonneg_lt hx0 (hx.2.trans_le (min_le_right _ _)),
        show ⌊x⌋ = 0 from Int.floor_eq_iff.mpr ⟨by exact_mod_cast hx0,
          by push_cast; linarith [hx.2, min_le_left (1 : ℝ) T]⟩]
  refine ⟨fun t ht hno ↦ ?_, fun k hk _ hk2 ↦ ?_, fun k hk _ hk2 ↦ ?_⟩
  · by_cases ht0 : t = 0
    · subst ht0
      refine (continuousWithinAt_const :
          ContinuousWithinAt (fun _ ↦ v ((0 : ℤ) : ℝ)) (Icc (-T) T) 0).congr_of_eventuallyEq
        ((hzero_ev.filter_mono nhdsWithin_le_nhds).mono fun x hx ↦ by simp [hx]) ?_
      simp [truncRC_eq_of_nonneg_lt le_rfl hT]
    · by_cases hint : ∃ k : ℤ, t = (k : ℝ)
      · rcases hint with ⟨k, rfl⟩
        have hk_ne : k ≠ 0 := fun h ↦ ht0 (by simp [h])
        have hnot_Ioo : ¬ (-T < (k : ℝ) ∧ (k : ℝ) < T) := fun h ↦ hno k hk_ne h.1 h.2 rfl
        rw [not_and_or, not_lt, not_lt] at hnot_Ioo
        rcases hnot_Ioo with hle | hge
        · have hkT : (k : ℝ) = -T := le_antisymm hle ht.1
          have hk_neg : k < 0 := by exact_mod_cast (by linarith : (k : ℝ) < 0)
          have hk1_le0 : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : k + 1 ≤ 0)
          refine (continuousWithinAt_const :
              ContinuousWithinAt (fun _ ↦ v ((k + 1 : ℤ) : ℝ)) (Icc (-T) T) k).congr_of_eventuallyEq
            ?_ ?_
          · have hmem : Icc (-T) T ∩ Iio ((k : ℝ) + 1) ∈ 𝓝[Icc (-T) T] (k : ℝ) :=
              inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
                (Iio_mem_nhds (by linarith)))
            filter_upwards [hmem] with x ⟨hxIcc, hxlt⟩
            have hxlt' : x < (k : ℝ) + 1 := hxlt
            have hx0 : x < 0 := hxlt'.trans_le hk1_le0
            have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hxIcc.1, hkT], hxlt'⟩
            simp [truncRC_eq_of_neg hx0, hfl]
          · have hfl : ⌊(k : ℝ)⌋ = k := Int.floor_intCast k
            simp [truncRC_eq_of_neg (by exact_mod_cast hk_neg : (k : ℝ) < 0), hfl]
        · have hkT : (k : ℝ) = T := le_antisymm ht.2 hge
          have hk_pos : 0 < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
          have hflT : (⌊T⌋ : ℝ) = T := by rw [← hkT, Int.floor_intCast]
          have hflT_int : ⌊T⌋ = k := by rw [← hkT, Int.floor_intCast]
          refine (continuousWithinAt_const :
              ContinuousWithinAt (fun _ ↦ v ((k - 1 : ℤ) : ℝ)) (Icc (-T) T) k).congr_of_eventuallyEq
            ?_ ?_
          · have hmem : Icc (-T) T ∩ Ioi ((k : ℝ) - 1) ∈ 𝓝[Icc (-T) T] (k : ℝ) :=
              inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
                (Ioi_mem_nhds (by linarith)))
            filter_upwards [hmem] with x ⟨hxIcc, hxgt⟩
            have hxgt' : (k : ℝ) - 1 < x := hxgt
            have hx0 : 0 ≤ x := by
              have : (0 : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast (by omega : (0 : ℤ) ≤ k - 1)
              linarith
            rcases eq_or_lt_of_le hxIcc.2 with rfl | hxlt
            · simp [truncRC, not_lt.mpr hx0, hkT, hflT_int]
            · have hfl : ⌊x⌋ = k - 1 := Int.floor_eq_iff.mpr
                ⟨by push_cast; linarith, by push_cast; linarith [hxlt, hkT]⟩
              simp [truncRC_eq_of_nonneg_lt hx0 hxlt, hfl]
          · simp [truncRC, not_lt.mpr hT.le, hkT, hflT_int]
      · push Not at hint
        have hfl_lt : (⌊t⌋ : ℝ) < t := (Int.floor_le t).lt_of_ne (Ne.symm (hint ⌊t⌋))
        have hlt_fl : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
        rcases lt_or_gt_of_ne ht0 with htn | htp
        · refine (continuousWithinAt_const : ContinuousWithinAt
              (fun _ ↦ v ((⌊t⌋ + 1 : ℤ) : ℝ)) (Icc (-T) T) t).congr_of_eventuallyEq ?_ ?_
          · filter_upwards [mem_nhdsWithin_of_mem_nhds
              (Ioo_mem_nhds hfl_lt (lt_min htn hlt_fl))] with x hx
            have hx0 : x < 0 := hx.2.trans_le (min_le_left _ _)
            have hfl : ⌊x⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr
              ⟨hx.1.le, hx.2.trans_le (min_le_right _ _)⟩
            simp [truncRC_eq_of_neg hx0, hfl]
          · simp [truncRC_eq_of_neg htn]
        · by_cases htT : t = T
          · subst htT
            have hflT_ne : (⌊t⌋ : ℝ) ≠ t := fun h ↦ hint ⌊t⌋ h.symm
            refine (continuousWithinAt_const :
                ContinuousWithinAt (fun _ ↦ v (⌊t⌋ : ℝ)) (Icc (-t) t) t).congr_of_eventuallyEq
              ?_ ?_
            · filter_upwards [mem_nhdsWithin_of_mem_nhds
                (Ioo_mem_nhds (max_lt htp hfl_lt) hlt_fl)] with x hx
              have hx0 : 0 ≤ x := ((le_max_left 0 (⌊t⌋ : ℝ)).trans_lt hx.1).le
              have hfl : ⌊x⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr
                ⟨(le_max_right 0 (⌊t⌋ : ℝ)).trans_lt hx.1 |>.le, hx.2⟩
              simp [truncRC_eq_of_nonneg_ne_int hx0 hflT_ne, hfl]
            · simp [truncRC_eq_of_nonneg_ne_int hT.le hflT_ne]
          · have ht_lt_T : t < T := ht.2.lt_of_ne htT
            refine (continuousWithinAt_const :
                ContinuousWithinAt (fun _ ↦ v (⌊t⌋ : ℝ)) (Icc (-T) T) t).congr_of_eventuallyEq
              ?_ ?_
            · filter_upwards [mem_nhdsWithin_of_mem_nhds
                (Ioo_mem_nhds (max_lt htp hfl_lt) (lt_min ht_lt_T hlt_fl))] with x hx
              have hx0 : 0 ≤ x := ((le_max_left 0 (⌊t⌋ : ℝ)).trans_lt hx.1).le
              have hxT : x < T := hx.2.trans_le (min_le_left _ _)
              have hfl : ⌊x⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr
                ⟨(le_max_right 0 (⌊t⌋ : ℝ)).trans_lt hx.1 |>.le,
                  hx.2.trans_le (min_le_right _ _)⟩
              simp [truncRC_eq_of_nonneg_lt hx0 hxT, hfl]
            · simp [truncRC_eq_of_nonneg_lt htp.le ht_lt_T]
  · rcases lt_or_gt_of_ne hk with hk_neg | hk_pos
    · refine ⟨v (k : ℝ), tendsto_const_nhds.congr' ?_⟩
      filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (by linarith : (k : ℝ) - 1 < k))) self_mem_nhdsWithin] with x hx
      have hxk1 : (k : ℝ) - 1 < x := hx.1
      have hxk2 : x < k := hx.2
      have hx0 : x < 0 := hxk2.trans (by exact_mod_cast hk_neg)
      have hfl : ⌊x⌋ = k - 1 := Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith, by push_cast; linarith⟩
      simp [truncRC_eq_of_neg hx0, hfl]
    · refine ⟨v ((k - 1 : ℤ) : ℝ), tendsto_const_nhds.congr' ?_⟩
      have hk1_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast (by omega : (0 : ℤ) ≤ k - 1)
      filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (by linarith : (k : ℝ) - 1 < k))) self_mem_nhdsWithin] with x hx
      have hxk1 : (k : ℝ) - 1 < x := hx.1
      have hxk2 : x < k := hx.2
      have hx0 : 0 ≤ x := hk1_nonneg.trans hxk1.le
      have hxT : x < T := hxk2.trans_le hk2
      have hfl : ⌊x⌋ = k - 1 := Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith, by push_cast; linarith⟩
      simp [truncRC_eq_of_nonneg_lt hx0 hxT, hfl]
  · rcases lt_or_gt_of_ne hk with hk_neg | hk_pos
    · refine (continuousWithinAt_const :
          ContinuousWithinAt (fun _ ↦ v ((k + 1 : ℤ) : ℝ)) (Ici (k : ℝ)) k).congr_of_eventuallyEq
        ?_ ?_
      · filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds (lt_min (by exact_mod_cast hk_neg : (k : ℝ) < 0)
            (by linarith : (k : ℝ) < k + 1))))] with x hx
        have hlt : x < min 0 ((k : ℝ) + 1) := hx.2
        have hx0 : x < 0 := hlt.trans_le (min_le_left _ _)
        have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨hx.1, hlt.trans_le (min_le_right _ _)⟩
        simp [truncRC_eq_of_neg hx0, hfl]
      · simp [truncRC_eq_of_neg (by exact_mod_cast hk_neg : (k : ℝ) < 0)]
    · refine (continuousWithinAt_const :
          ContinuousWithinAt (fun _ ↦ v (k : ℝ)) (Ici (k : ℝ)) k).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds (lt_min hk2 (by linarith : (k : ℝ) < k + 1))))] with x hx
        have hx0 : 0 ≤ x := (by exact_mod_cast hk_pos.le : (0 : ℝ) ≤ k).trans hx.1
        have hxT : x < T := hx.2.trans_le (min_le_left _ _)
        have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
        simp [truncRC_eq_of_nonneg_lt hx0 hxT, hfl]
      · simp [truncRC_eq_of_nonneg_lt (by exact_mod_cast hk_pos.le : (0 : ℝ) ≤ k) hk2]

private lemma truncRC_ae_eq_truncZero (T : ℝ) : ∀ᵐ t : ℝ, truncRC T t = truncZero t := by
  let E : Set ℝ := Set.range ((↑) : ℤ → ℝ) ∪ {T}
  have hE : volume E = 0 :=
    ((Set.countable_range _).union (Set.countable_singleton T)).measure_zero _
  have hEc : volume (Eᶜ)ᶜ = 0 := by simpa only [compl_compl] using hE
  filter_upwards [mem_ae_iff.mpr hEc] with t ht
  have htE : t ∉ E := ht
  have htT : t ≠ T := fun h ↦ htE (Or.inr h)
  have htZ : ∀ k : ℤ, t ≠ k := fun k h ↦ htE (Or.inl ⟨k, h.symm⟩)
  rcases lt_or_ge t 0 with htn | htp
  · rw [truncRC_eq_of_neg htn, truncZero_of_neg htn]
    exact (Int.ceil_eq_iff.mpr
      ⟨by push_cast; linarith [(Int.floor_le t).lt_of_ne (Ne.symm (htZ _))],
        by push_cast; exact (Int.lt_floor_add_one t).le⟩).symm
  · simp only [truncRC, not_lt.mpr htp, ↓reduceIte, htT, false_and, truncZero_of_nonneg htp]

/-- Every solution `v` of `IsReflPiecewiseSolution T m M h v` with piecewise right-continuous
forcing `h ∈ Λ` belongs to `Ω^1([-T, T])`. -/
theorem inOmega_of_isReflPiecewiseSolution {T m M : ℝ} (hT : 0 < T) {h v : ℝ → ℝ}
    (hh : IsPiecewiseRightCont T h) (hv : IsReflPiecewiseSolution T m M h v) :
    InOmega 1 T v := by
  have hv_cont : ContinuousOn v (Icc (-T) T) := by
    have h1 := hv.1.continuousOn; rwa [uIcc_of_le (by linarith : -T ≤ T)] at h1
  have hneg_cont : ContinuousOn (fun t ↦ v (-t)) (Icc (-T) T) :=
    hv_cont.comp continuous_neg.continuousOn fun _ hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  let w : ℝ → ℝ := fun t ↦ h t - m * v (-t) - M * v (truncRC T t)
  have hw_lam : IsPiecewiseRightCont T w :=
    (hh.sub ((IsPiecewiseRightCont.of_continuousOn hneg_cont).const_mul m)).sub
      ((isPiecewiseRightCont_comp_truncRC hT v).const_mul M)
  have hv_deriv : ∀ᵐ t ∂volume.restrict (Icc (-T) T), HasDerivAt v (w t) t := by
    filter_upwards [hv.2.1, ae_restrict_of_ae (truncRC_ae_eq_truncZero T)] with t hdt heq
    exact hdt.congr_deriv (by simp only [w, heq])
  exact inOmega_one_of_absolutelyContinuous_ae_hasDerivAt hT hv.1 hw_lam hv_deriv

/-- When forcing `h ∈ Λ` is piecewise right-continuous on `[-T, T]`, `IsReflPiecewiseSolution` is
equivalent to `IsReflPieceBVPSolution` (`n = 1`, `v(T) = v(-T)`) in `Ω^1([-T, T])`. -/
theorem isReflPieceBVPSolution_iff_of_isPiecewiseRightCont {T m M : ℝ} (hT : 0 < T)
    {h v : ℝ → ℝ} (hh : IsPiecewiseRightCont T h) :
    IsReflPiecewiseSolution T m M h v ↔
      IsReflPieceBVPSolution 1 (fun _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ -1) T m M h 0 v := by
  constructor
  · intro hv
    refine ⟨inOmega_of_isReflPiecewiseSolution hT hh hv, ?_, fun _ ↦ ?_⟩
    · rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hv.2.1] with t ht ht_mem
      rw [linearDiffOp_def, Fin.sum_univ_one]
      simp only [Fin.isValue, Fin.val_zero, Nat.sub_self, iteratedDerivWithin_one,
        iteratedDerivWithin_zero, Pi.zero_apply, zero_mul, add_zero]
      rw [(ht ht_mem).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by linarith : -T < T) t
        ht_mem)]
      ring
    · rw [twoPointBC_def, Fin.sum_univ_one]
      simp only [Fin.isValue, Fin.val_zero, Pi.zero_apply, iteratedDerivWithin_zero, one_mul,
        neg_one_mul]
      linarith [hv.2.2]
  · rintro ⟨hv_om, hode, hbc⟩
    have hac := (inSobolevW1_one_iff (by linarith : -T ≤ T)).mp hv_om.1
    refine ⟨hac, ?_, ?_⟩
    · have hdiff := hac.ae_differentiableAt; rw [uIcc_of_le (by linarith : -T ≤ T)] at hdiff
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hode, hdiff,
        ae_ne_CA (-T), ae_ne_CA T] with t ht hd ht1 ht2 ht_mem
      have hd1 := (hd (Ioo_subset_Icc_self ⟨ht_mem.1.lt_of_ne' ht1,
        ht_mem.2.lt_of_ne ht2⟩)).hasDerivAt
      have ht1' := ht ht_mem
      rw [linearDiffOp_def, Fin.sum_univ_one] at ht1'
      simp only [Fin.isValue, Fin.val_zero, Nat.sub_self, iteratedDerivWithin_one,
        iteratedDerivWithin_zero, Pi.zero_apply, zero_mul, add_zero] at ht1'
      rw [hd1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by linarith : -T < T) t ht_mem)]
        at ht1'
      exact hd1.congr_deriv (by linarith)
    · have hbc0 := hbc 0
      rw [twoPointBC_def, Fin.sum_univ_one] at hbc0
      simp only [Fin.isValue, Fin.val_zero, Pi.zero_apply, iteratedDerivWithin_zero, one_mul,
        neg_one_mul] at hbc0
      linarith

/-! ### `IsParamBVPSystem` and `IsIntervalParamBVPSystem` instantiations -/

/-- Instantiation of `IsParamBVPSystem` on `reflPieceGreen T m M` (`\overline{H}_{m, M}`). -/
theorem isParamBVPSystem_reflPieceGreen {T m M : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T)
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det) :
    IsParamBVPSystem (fun _ ↦ 0) 1 (-1) T m M (reflPieceGreen T m M) where
  hT := hT
  bdd := abs_reflPieceGreen_le T m M
  meas := (measurable_reflPieceGreen T m M).aestronglyMeasurable
  slice_meas _ _ :=
    ((measurable_reflPieceGreen T m M).comp (measurable_const.prodMk measurable_id)
      ).aestronglyMeasurable
  tr_slice_meas _ _ :=
    ((measurable_reflPieceGreen T m M).comp
      ((measurable_from_top.comp measurable_truncZero).prodMk measurable_const)
      ).aestronglyMeasurable
  neg_slice_meas _ _ :=
    ((measurable_reflPieceGreen T m M).comp (measurable_neg.prodMk measurable_const)
      ).aestronglyMeasurable
  neg_meas :=
    ((measurable_reflPieceGreen T m M).comp
      ((measurable_neg.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
  tr_meas :=
    ((measurable_reflPieceGreen T m M).comp
      (((measurable_from_top.comp measurable_truncZero).comp measurable_fst).prodMk
        measurable_snd)).aestronglyMeasurable
  sol _ hσ := (isReflPiecewiseSolution_iff_isGeneralNonlocalBVPSol hT).mp
    (isReflPiecewiseSolution_integral hT hm hdet hσ)
  uniq _ hσ _ _ hv hw := eqOn_of_isReflPiecewiseSolution hT hm hdet hσ
    ((isReflPiecewiseSolution_iff_isGeneralNonlocalBVPSol hT).mpr hv)
    ((isReflPiecewiseSolution_iff_isGeneralNonlocalBVPSol hT).mpr hw)

/-- Instantiation of `IsParamBVPSystem` on `reflGreen T m` (`\overline{G}_m`, `M = 0`). -/
theorem isParamBVPSystem_reflGreen {T m : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) :
    IsParamBVPSystem (fun _ ↦ 0) 1 (-1) T m 0 (reflGreen T m) where
  hT := hT
  bdd := ⟨1 / |Real.sin (m * T)|, fun _ _ _ _ ↦ abs_reflGreen_le T m _ _⟩
  meas := (measurable_reflGreen T m).aestronglyMeasurable
  slice_meas _ _ :=
    ((measurable_reflGreen T m).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  tr_slice_meas _ _ :=
    ((measurable_reflGreen T m).comp
      ((measurable_from_top.comp measurable_truncZero).prodMk measurable_const)
      ).aestronglyMeasurable
  neg_slice_meas _ _ :=
    ((measurable_reflGreen T m).comp (measurable_neg.prodMk measurable_const)).aestronglyMeasurable
  neg_meas :=
    ((measurable_reflGreen T m).comp
      ((measurable_neg.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
  tr_meas :=
    ((measurable_reflGreen T m).comp
      (((measurable_from_top.comp measurable_truncZero).comp measurable_fst).prodMk
        measurable_snd)).aestronglyMeasurable
  sol _ hσ := (isReflSolution_iff_isGeneralNonlocalBVPSol hT).mp (isReflSolution_integral hT hm hσ)
  uniq _ _ _ _ hv hw := eqOn_of_isReflSolution hT hm
    ((isReflSolution_iff_isGeneralNonlocalBVPSol hT).mpr hv)
    ((isReflSolution_iff_isGeneralNonlocalBVPSol hT).mpr hw)

private lemma measurable_simplePieceGreen (T m M : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ simplePieceGreen T m M p.1 p.2) := by
  change Measurable (fun p : ℝ × ℝ ↦
    if p.2 < p.1 then simplePieceGreenLower T m M p.1 p.2 else simplePieceGreenUpper T m M p.1 p.2)
  refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ ?_
  · by_cases hm : m = 0 <;> simp only [simplePieceGreenLower_def, hm, ↓reduceIte,
      simpleGreenLower_def, simpleGreenUpper_def] <;> fun_prop
  · by_cases hm : m = 0 <;> simp only [simplePieceGreenUpper_def, hm, ↓reduceIte,
      simpleGreenUpper_def] <;> fun_prop

private lemma measurable_simpleGreen (T m : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ simpleGreen T m p.1 p.2) := by
  change Measurable (fun p : ℝ × ℝ ↦
    if p.2 < p.1 then simpleGreenLower T m p.1 p.2 else simpleGreenUpper T m p.1 p.2)
  refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ ?_
  · simp only [simpleGreenLower_def]; fun_prop
  · simp only [simpleGreenUpper_def]; fun_prop

private lemma truncZero_mem_Icc_zero {T r : ℝ} (hr : r ∈ Icc 0 T) :
    (truncZero r : ℝ) ∈ Icc 0 T := by
  rw [truncZero_of_nonneg hr.1]
  exact ⟨by exact_mod_cast Int.floor_nonneg.mpr hr.1, (Int.floor_le r).trans hr.2⟩

/-- Instantiation of `IsIntervalParamBVPSystem` on `simplePieceGreen T m M` (`[0, T]`,
`0 < T ≤ 1`, `m + M ≠ 0`). -/
theorem isIntervalParamBVPSystem_simplePieceGreen {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmM : m + M ≠ 0) :
    IsIntervalParamBVPSystem (fun _ ↦ m) 1 (-1) 0 T M (simplePieceGreen T m M) where
  hab := hT
  trunc_mem _ hr := truncZero_mem_Icc_zero hr
  bdd := by
    have hcL : Continuous (fun p : ℝ × ℝ ↦ simplePieceGreenLower T m M p.1 p.2) := by
      by_cases hm : m = 0 <;> simp only [simplePieceGreenLower_def, hm, ↓reduceIte,
        simpleGreenLower_def, simpleGreenUpper_def] <;> fun_prop
    have hcU : Continuous (fun p : ℝ × ℝ ↦ simplePieceGreenUpper T m M p.1 p.2) := by
      by_cases hm : m = 0 <;> simp only [simplePieceGreenUpper_def, hm, ↓reduceIte,
        simpleGreenUpper_def] <;> fun_prop
    obtain ⟨C₁, hC₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      hcL.continuousOn
    obtain ⟨C₂, hC₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      hcU.continuousOn
    refine ⟨max C₁ C₂, fun t ht s hs ↦ ?_⟩
    rw [simplePieceGreen_def]; split_ifs
    · exact (hC₁ (t, s) ⟨ht, hs⟩).trans (le_max_left _ _)
    · exact (hC₂ (t, s) ⟨ht, hs⟩).trans (le_max_right _ _)
  meas := (measurable_simplePieceGreen T m M).aestronglyMeasurable
  slice_meas _ _ :=
    ((measurable_simplePieceGreen T m M).comp (measurable_const.prodMk measurable_id)
      ).aestronglyMeasurable
  tr_slice_meas _ _ :=
    ((measurable_simplePieceGreen T m M).comp
      ((measurable_from_top.comp measurable_truncZero).prodMk measurable_const)
      ).aestronglyMeasurable
  tr_meas :=
    ((measurable_simplePieceGreen T m M).comp
      (((measurable_from_top.comp measurable_truncZero).comp measurable_fst).prodMk
        measurable_snd)).aestronglyMeasurable
  sol σ hσ := by
    obtain ⟨v, hv_sol, hv_int, _⟩ := existsUnique_isSimplePiecewiseSolution hT hT1 hmM hσ
    let w : ℝ → ℝ := fun t ↦ ∫ s in (0)..T, simplePieceGreen T m M t s * σ s
    have hw_sol : IsSimplePiecewiseSolution T m M σ w := by
      refine ⟨hv_sol.1.congr fun t ht ↦ by rw [uIcc_of_le hT.le] at ht; exact hv_int t ht,
        ?_, by dsimp only [w]; rw [← hv_int 0 ⟨le_rfl, hT.le⟩,
          ← hv_int T ⟨hT.le, le_rfl⟩, hv_sol.2.2]⟩
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hv_sol.2.1, ae_ne_CA 0,
        ae_ne_CA T] with t hdt ht0 htT ht
      have hcongr := (hdt ht).congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds
        (ht.1.lt_of_ne' ht0) (ht.2.lt_of_ne htT)) fun _ hx ↦
        (hv_int _ (Ioo_subset_Icc_self hx)).symm)
      refine hcongr.congr_deriv ?_
      rw [hv_int t ht, hv_int _ (truncZero_mem_Icc_zero ht)]
    exact (isSimplePiecewiseSolution_iff_isIntervalNonlocalBVPSol hT).mp hw_sol
  uniq σ hσ v w hv hw := by
    obtain ⟨u, _, _, hu_uniq⟩ := existsUnique_isSimplePiecewiseSolution hT hT1 hmM hσ
    have hv' := (isSimplePiecewiseSolution_iff_isIntervalNonlocalBVPSol hT).mpr hv
    have hw' := (isSimplePiecewiseSolution_iff_isIntervalNonlocalBVPSol hT).mpr hw
    intro t ht; exact (hu_uniq v hv' ht).trans (hu_uniq w hw' ht).symm

/-- Instantiation of `IsIntervalParamBVPSystem` on `simpleGreen T m` (`[0, T]`, `0 < T`,
`m ≠ 0`). -/
theorem isIntervalParamBVPSystem_simpleGreen {T m : ℝ} (hT : 0 < T) (hm : m ≠ 0) :
    IsIntervalParamBVPSystem (fun _ ↦ m) 1 (-1) 0 T 0 (simpleGreen T m) where
  hab := hT
  trunc_mem _ hr := truncZero_mem_Icc_zero hr
  bdd := by
    have hcL : Continuous (fun p : ℝ × ℝ ↦ simpleGreenLower T m p.1 p.2) := by
      simp only [simpleGreenLower_def]; fun_prop
    have hcU : Continuous (fun p : ℝ × ℝ ↦ simpleGreenUpper T m p.1 p.2) := by
      simp only [simpleGreenUpper_def]; fun_prop
    obtain ⟨C₁, hC₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      hcL.continuousOn
    obtain ⟨C₂, hC₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      hcU.continuousOn
    refine ⟨max C₁ C₂, fun t ht s hs ↦ ?_⟩
    rw [simpleGreen_def]; split_ifs
    · exact (hC₁ (t, s) ⟨ht, hs⟩).trans (le_max_left _ _)
    · exact (hC₂ (t, s) ⟨ht, hs⟩).trans (le_max_right _ _)
  meas := (measurable_simpleGreen T m).aestronglyMeasurable
  slice_meas _ _ :=
    ((measurable_simpleGreen T m).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  tr_slice_meas _ _ :=
    ((measurable_simpleGreen T m).comp
      ((measurable_from_top.comp measurable_truncZero).prodMk measurable_const)
      ).aestronglyMeasurable
  tr_meas :=
    ((measurable_simpleGreen T m).comp
      (((measurable_from_top.comp measurable_truncZero).comp measurable_fst).prodMk
        measurable_snd)).aestronglyMeasurable
  sol σ hσ := by
    have hker := (isGreenKernelFor_and_isGreenFunctionOn_simpleGreen hT hm).1 σ hσ
    obtain ⟨hw1, hode, hbc⟩ := hker.1
    refine ⟨hw1, ?_, ?_⟩
    · filter_upwards [hode] with t ht; simpa only [zero_mul, add_zero] using ht
    · exact hbc 0
  uniq σ hσ v w hv hw := by
    have hker := (isGreenKernelFor_and_isGreenFunctionOn_simpleGreen hT hm).1 σ hσ
    have hconv : ∀ u : ℝ → ℝ, IsIntervalNonlocalBVPSol (fun _ ↦ m) 1 (-1) 0 T 0 σ u →
        IsLinearBVPSolution 1 (fun _ ↦ fun _ ↦ m) (fun _ _ ↦ 1) (fun _ _ ↦ -1) 0 T σ 0 u := by
      rintro u ⟨hw1, hode, hbc⟩
      refine ⟨hw1, ?_, fun _ ↦ hbc⟩
      filter_upwards [hode] with t ht; simpa only [zero_mul, add_zero] using ht
    intro t ht
    exact (hker.2 v (hconv v hv) t ht).trans (hker.2 w (hconv w hw) t ht).symm

private noncomputable def secondOrderGreenD1 (T m u s : ℝ) : ℝ :=
  if s < u then Real.sin (m * (T + s - u)) / (2 * Real.sin (m * T))
  else if u < s then -Real.sin (m * (T - s + u)) / (2 * Real.sin (m * T))
  else if u = -T then 1 / 2
  else if u = T then -(1 / 2)
  else 0

private lemma measurable_secondOrderGreen (T m : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ secondOrderGreen T m p.1 p.2) := by
  change Measurable (fun p : ℝ × ℝ ↦
    Real.cos (m * (T - |p.1 - p.2|)) / (2 * m * Real.sin (m * T)))
  fun_prop

private lemma measurable_secondOrderGreenD1 (T m : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ secondOrderGreenD1 T m p.1 p.2) := by
  change Measurable (fun p : ℝ × ℝ ↦
    if p.2 < p.1 then Real.sin (m * (T + p.2 - p.1)) / (2 * Real.sin (m * T))
    else if p.1 < p.2 then -Real.sin (m * (T - p.2 + p.1)) / (2 * Real.sin (m * T))
    else if p.1 = -T then 1 / 2
    else if p.1 = T then -(1 / 2)
    else 0)
  refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (by fun_prop)
    (Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop)
      (Measurable.ite (measurable_fst (measurableSet_singleton (-T))) (by fun_prop)
        (Measurable.ite (measurable_fst (measurableSet_singleton T)) (by fun_prop)
          measurable_const)))

private lemma abs_secondOrderGreenD1_le {T m : ℝ} (hsin : Real.sin (m * T) ≠ 0) (u s : ℝ) :
    |secondOrderGreenD1 T m u s| ≤ 1 / |2 * Real.sin (m * T)| := by
  have hhalf : (1 / 2 : ℝ) ≤ 1 / |2 * Real.sin (m * T)| := by
    have hpos : 0 < |2 * Real.sin (m * T)| := abs_pos.mpr (mul_ne_zero two_ne_zero hsin)
    have hle2 : |2 * Real.sin (m * T)| ≤ 2 := by
      rw [abs_mul, abs_two]; linarith [Real.abs_sin_le_one (m * T)]
    simpa using one_div_le_one_div_of_le hpos hle2
  dsimp only [secondOrderGreenD1]; split_ifs
  · rw [abs_div]; exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
  · rw [abs_div, abs_neg]; exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
  · simpa using hhalf
  · simpa using hhalf
  · simp

private lemma derivWithin_secondOrderGreen_diag {T m u : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hu : u ∈ Icc (-T) T) :
    derivWithin (fun τ ↦ secondOrderGreen T m τ u) (Icc (-T) T) u =
      secondOrderGreenD1 T m u u := by
  obtain ⟨hm_ne, hsin_ne⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have hab : -T < T := by linarith
  by_cases h1 : u = -T
  · rw [h1]
    have h1' : HasDerivAt (fun x ↦ m * (T + (-T) - x)) (-m) (-T) := by
      simpa using ((hasDerivAt_id (-T)).const_sub (T + -T)).const_mul m
    have hd : HasDerivAt (fun x ↦ Real.cos (m * (T + (-T) - x)) /
        (2 * m * Real.sin (m * T))) (1 / 2) (-T) :=
      (((Real.hasDerivAt_cos _).comp (-T) h1').div_const _).congr_deriv (by
        rw [show m * (T + (-T) - (-T)) = m * T by ring]
        field_simp [hm_ne, hsin_ne])
    have hdw : HasDerivWithinAt (fun τ ↦ secondOrderGreen T m τ (-T)) (1 / 2) (Icc (-T) T) (-T) :=
      hd.hasDerivWithinAt.congr (fun τ hτ ↦ secondOrderGreen_eq_of_le hτ.1)
        (secondOrderGreen_eq_of_le (T := T) (m := m) (le_refl (-T)))
    rw [hdw.derivWithin (uniqueDiffOn_Icc hab (-T) (left_mem_Icc.mpr hab.le))]
    simp [secondOrderGreenD1]
  · by_cases h2 : u = T
    · rw [h2]
      have h1' : HasDerivAt (fun x ↦ m * (T - T + x)) m T := by
        simpa using ((hasDerivAt_id T).const_add (T - T)).const_mul m
      have hd : HasDerivAt (fun x ↦ Real.cos (m * (T - T + x)) /
          (2 * m * Real.sin (m * T))) (-(1 / 2)) T :=
        (((Real.hasDerivAt_cos _).comp T h1').div_const _).congr_deriv (by
          rw [show m * (T - T + T) = m * T by ring]
          field_simp [hm_ne, hsin_ne])
      have hdw : HasDerivWithinAt (fun τ ↦ secondOrderGreen T m τ T) (-(1 / 2)) (Icc (-T) T) T :=
        hd.hasDerivWithinAt.congr (fun τ hτ ↦ secondOrderGreen_eq_of_ge hτ.2)
          (secondOrderGreen_eq_of_ge (T := T) (m := m) (le_refl T))
      rw [hdw.derivWithin (uniqueDiffOn_Icc hab T (right_mem_Icc.mpr hab.le))]
      simp [secondOrderGreenD1, show T ≠ -T by linarith]
    · have hu_oo : u ∈ Ioo (-T) T := ⟨hu.1.lt_of_ne' h1, hu.2.lt_of_ne h2⟩
      have hndiff : ¬ DifferentiableWithinAt ℝ (fun τ ↦ secondOrderGreen T m τ u)
          (Icc (-T) T) u := by
        intro hdw
        have hda := hdw.differentiableAt (Icc_mem_nhds hu_oo.1 hu_oo.2)
        have hL1 : HasDerivAt (fun x ↦ m * (T - u + x)) m u := by
          simpa using ((hasDerivAt_id u).const_add (T - u)).const_mul m
        have hdL : HasDerivAt (fun x ↦ Real.cos (m * (T - u + x)) /
            (2 * m * Real.sin (m * T))) (-(1 / 2)) u :=
          (((Real.hasDerivAt_cos _).comp u hL1).div_const _).congr_deriv (by
            rw [show m * (T - u + u) = m * T by ring]
            field_simp [hm_ne, hsin_ne])
        have hdwL : HasDerivWithinAt (fun τ ↦ secondOrderGreen T m τ u) (-(1 / 2)) (Iio u) u :=
          hdL.hasDerivWithinAt.congr (fun τ hτ ↦ secondOrderGreen_eq_of_ge hτ.le)
            (secondOrderGreen_eq_of_ge (T := T) (m := m) (le_refl u))
        have hR1 : HasDerivAt (fun x ↦ m * (T + u - x)) (-m) u := by
          simpa using ((hasDerivAt_id u).const_sub (T + u)).const_mul m
        have hdR : HasDerivAt (fun x ↦ Real.cos (m * (T + u - x)) /
            (2 * m * Real.sin (m * T))) (1 / 2) u :=
          (((Real.hasDerivAt_cos _).comp u hR1).div_const _).congr_deriv (by
            rw [show m * (T + u - u) = m * T by ring]
            field_simp [hm_ne, hsin_ne])
        have hdwR : HasDerivWithinAt (fun τ ↦ secondOrderGreen T m τ u) (1 / 2) (Ioi u) u :=
          hdR.hasDerivWithinAt.congr (fun τ hτ ↦ secondOrderGreen_eq_of_le hτ.le)
            (secondOrderGreen_eq_of_le (T := T) (m := m) (le_refl u))
        have heqL := (hda.hasDerivAt.hasDerivWithinAt (s := Iio u)).derivWithin
          (uniqueDiffWithinAt_Iio u)
        have heqR := (hda.hasDerivAt.hasDerivWithinAt (s := Ioi u)).derivWithin
          (uniqueDiffWithinAt_Ioi u)
        rw [hdwL.derivWithin (uniqueDiffWithinAt_Iio u)] at heqL
        rw [hdwR.derivWithin (uniqueDiffWithinAt_Ioi u)] at heqR
        linarith
      rw [derivWithin_zero_of_not_differentiableWithinAt hndiff]
      simp [secondOrderGreenD1, h1, h2]

private lemma derivWithin_secondOrderGreen_eq_D1 {T m u s : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hu : u ∈ Icc (-T) T) (_hs : s ∈ Icc (-T) T) :
    derivWithin (fun τ ↦ secondOrderGreen T m τ s) (Icc (-T) T) u =
      secondOrderGreenD1 T m u s := by
  obtain ⟨hm_ne, _⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have hab : -T < T := by linarith
  rcases lt_trichotomy s u with hsu | heq | hus
  · rw [(hasDerivAt_secondOrderGreen_fst hm_ne hsu.ne').hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hab u hu)]
    simp [secondOrderGreenD1, hsu]
  · rw [heq]; exact derivWithin_secondOrderGreen_diag hT hm hu
  · rw [(hasDerivAt_secondOrderGreen_fst hm_ne hus.ne).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hab u hu)]
    simp [secondOrderGreenD1, hus, hus.not_gt]

/-- Second-order (`n = 2`) instantiation of `IsGeneralParamBVPSystem` on `secondOrderGreen T m`
for `v'' + m^2 v = σ` with periodic boundary conditions `v(-T) = v(T)`, `v'(-T) = v'(T)` and
`m_v = M_v = 0`. -/
theorem isGeneralParamBVPSystem_secondOrderGreen {T m : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) :
    IsGeneralParamBVPSystem 2 ![fun _ ↦ 0, fun _ ↦ m ^ 2]
      ![![1, 0], ![0, 1]] ![![-1, 0], ![0, -1]] T 0 0 (secondOrderGreen T m) := by
  obtain ⟨_, hsin_ne⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have hmem : ∀ᵐ p ∂(volume.restrict (Icc (-T) T)).prod (volume.restrict (Icc (-T) T)),
      p.1 ∈ Icc (-T) T ∧ p.2 ∈ Icc (-T) T := by
    rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have htr : Measurable (fun r : ℝ ↦ (truncZero r : ℝ)) :=
    measurable_from_top.comp measurable_truncZero
  have hbdd0 : ∀ t s : ℝ, |secondOrderGreen T m t s| ≤ 1 / |2 * m * Real.sin (m * T)| :=
    fun t s ↦ by
      rw [secondOrderGreen_def, abs_div]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
  have hiff : ∀ σ v : ℝ → ℝ,
      IsGeneralNonlocalBVPSol 2 ![fun _ ↦ 0, fun _ ↦ m ^ 2]
        ![![1, 0], ![0, 1]] ![![-1, 0], ![0, -1]] T 0 0 σ v ↔
      IsLinearBVPSolution 2 ![fun _ ↦ 0, fun _ ↦ m ^ 2]
        ![![1, 0], ![0, 1]] ![![-1, 0], ![0, -1]] (-T) T σ 0 v := fun σ v ↦ by
    simp only [isGeneralNonlocalBVPSol_def, isLinearBVPSolution_def, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]
  refine
    { hT := hT.le
      bdd := ⟨1 / |2 * m * Real.sin (m * T)|, fun t _ s _ ↦ hbdd0 t s⟩
      meas := (measurable_secondOrderGreen T m).aestronglyMeasurable
      slice_meas := fun _ _ ↦ ((measurable_secondOrderGreen T m).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      deriv_bdd := fun i ↦ by
        fin_cases i
        · exact ⟨1 / |2 * m * Real.sin (m * T)|, fun u _ s _ ↦ by
            simpa [iteratedDerivWithin_zero] using hbdd0 u s⟩
        · refine ⟨1 / |2 * Real.sin (m * T)|, fun u hu s hs ↦ ?_⟩
          simp only [iteratedDerivWithin_one, derivWithin_secondOrderGreen_eq_D1 hT hm hu hs]
          exact abs_secondOrderGreenD1_le hsin_ne u s
      deriv_neg_slice_meas := fun s hs i ↦ by
        fin_cases i
        · simp only [iteratedDerivWithin_zero]
          exact Measurable.aestronglyMeasurable (by simp only [secondOrderGreen_def]; fun_prop)
        · refine (((measurable_secondOrderGreenD1 T m).comp
              (measurable_neg.prodMk (measurable_const (a := s)))).aestronglyMeasurable).congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
          simp only [iteratedDerivWithin_one, Function.comp_apply]
          exact (derivWithin_secondOrderGreen_eq_D1 hT hm
            ⟨by linarith [hr.2], by linarith [hr.1]⟩ hs).symm
      deriv_tr_slice_meas := fun s hs i ↦ by
        fin_cases i
        · simp only [iteratedDerivWithin_zero]
          exact Measurable.aestronglyMeasurable (by simp only [secondOrderGreen_def]; fun_prop)
        · refine (((measurable_secondOrderGreenD1 T m).comp
              (htr.prodMk (measurable_const (a := s)))).aestronglyMeasurable).congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
          simp only [iteratedDerivWithin_one, Function.comp_apply]
          exact (derivWithin_secondOrderGreen_eq_D1 hT hm
            (pieceIndex_coe_mem_Icc ⟨truncZero r, truncZero_mem_Icc hr⟩) hs).symm
      deriv_neg_meas := fun i ↦ by
        fin_cases i
        · simp only [iteratedDerivWithin_zero]
          exact Measurable.aestronglyMeasurable (by
            simp only [Function.uncurry_def, secondOrderGreen_def]; fun_prop)
        · refine (((measurable_secondOrderGreenD1 T m).comp
              ((measurable_neg.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
            ).congr ?_
          filter_upwards [hmem] with p ⟨hp1, hp2⟩
          simp only [iteratedDerivWithin_one, Function.comp_apply]
          exact (derivWithin_secondOrderGreen_eq_D1 hT hm
            ⟨by linarith [hp1.2], by linarith [hp1.1]⟩ hp2).symm
      deriv_tr_meas := fun i ↦ by
        fin_cases i
        · simp only [iteratedDerivWithin_zero]
          have htr_fst : Measurable (fun p : ℝ × ℝ ↦ (truncZero p.1 : ℝ)) :=
            htr.comp measurable_fst
          exact Measurable.aestronglyMeasurable (by
            simp only [Function.uncurry_def, secondOrderGreen_def]; fun_prop)
        · refine (((measurable_secondOrderGreenD1 T m).comp
              ((htr.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable).congr ?_
          filter_upwards [hmem] with p ⟨hp1, hp2⟩
          simp only [iteratedDerivWithin_one, Function.comp_apply]
          exact (derivWithin_secondOrderGreen_eq_D1 hT hm
            (pieceIndex_coe_mem_Icc ⟨truncZero p.1, truncZero_mem_Icc hp1⟩) hp2).symm
      sol := fun σ hσ ↦ (hiff σ _).mpr (isGreenKernelFor_secondOrderGreen hT hm σ hσ).1
      uniq := fun σ hσ v w hv hw t ht ↦ by
        have hker := (isGreenKernelFor_secondOrderGreen hT hm σ hσ).2
        exact (hker v ((hiff σ v).mp hv) t ht).trans (hker w ((hiff σ w).mp hw) t ht).symm
      deriv_integral := fun σ hσ i u hu ↦ by
        fin_cases i
        · simp only [iteratedDerivWithin_zero]
        · simp only [iteratedDerivWithin_one]
          rw [derivWithin_integral_secondOrderGreen hT hm hσ hu]
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [ae_ne_CA u] with s hsu hs
          rw [uIoc_of_le (by linarith)] at hs
          rw [derivWithin_secondOrderGreen_eq_D1 hT hm hu (Ioc_subset_Icc_self hs)]
          rcases lt_trichotomy s u with hlt | rfl | hgt
          · simp [secondOrderGreenD1, hlt]
          · exact absurd rfl hsu
          · simp [secondOrderGreenD1, hgt, hgt.not_gt] }

/-! ### Right-continuity, interior continuity, and Section 4.1–4.2 instantiations -/

/-- At `M = 0`, `reflPieceGreen T m 0` reduces identically to `reflGreen T m`. -/
theorem reflPieceGreen_zero_M (T m : ℝ) : reflPieceGreen T m 0 = reflGreen T m := by
  ext t s; simp [reflPieceGreen_def, combinedKernel_def]

private lemma tendsto_reflGreen_snd_right_ca (T m a s : ℝ) :
    Tendsto (reflGreen T m a) (𝓝[>] s) (𝓝 (reflGreen T m a s)) := by
  rcases lt_or_ge s a with hsa | has
  · rw [reflGreen_of_lt hsa]
    exact (((continuous_reflGreenLower T m).comp
      (continuous_const.prodMk continuous_id)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' (Eventually.mono (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hsa))
        fun _ hy ↦ (reflGreen_of_lt hy).symm)
  · rw [reflGreen_of_le has]
    exact (((continuous_reflGreenUpper T m).comp
      (continuous_const.prodMk continuous_id)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' (Eventually.mono self_mem_nhdsWithin fun _ (hy : s < _) ↦
        (reflGreen_of_le (has.trans hy.le)).symm)

/-- Unconditional right-continuity in the second variable `s` of `\overline{H}_{m, M}(t, s)`
for every `T ≥ 0` and every `(t, s) ∈ ℝ × ℝ` (including `s = t` and `s ∈ reflBreakSet T`). -/
theorem tendsto_reflPieceGreen_snd_right_everywhere {T : ℝ} (hT : 0 ≤ T) (m M t s : ℝ) :
    Tendsto (reflPieceGreen T m M t) (𝓝[>] s) (𝓝 (reflPieceGreen T m M t s)) := by
  have heq : reflPieceGreen T m M t = fun u ↦ reflGreen T m t u - M * ∑ j : PieceIndex T,
      ∑ i : PieceIndex T, reflGreen T m j.1 u * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
        ∫ r in pieceInterval T i.1, reflGreen T m t r := by
    ext u; exact reflPieceGreen_eq_sum_pieceInterval hT m M t u
  rw [heq]
  exact (tendsto_reflGreen_snd_right_ca T m t s).sub (tendsto_const_nhds.mul
    (tendsto_finsetSum Finset.univ fun (j : PieceIndex T) _ ↦ tendsto_finsetSum Finset.univ
      fun _ _ ↦ ((tendsto_reflGreen_snd_right_ca T m j.1 s).mul tendsto_const_nhds).mul
        tendsto_const_nhds))

/-- Interior continuity in `s` of `\overline{H}_{m, M}(t, s)` off `{t} ∪ reflBreakSet T`. -/
theorem continuousAt_reflPieceGreen_snd_off_pt_break {T : ℝ} (hT : 0 ≤ T) (m M t s : ℝ)
    (hs : s ∈ Ioo (-T) T) (hst : s ≠ t) (hsD : s ∉ reflBreakSet T) :
    ContinuousAt (reflPieceGreen T m M t) s := by
  have hc := continuousOn_reflPieceGreen_snd_off_pt_break hT m M t s
    ⟨Ioo_subset_Icc_self hs, fun h ↦ h.elim hst hsD⟩
  refine hc.continuousAt ?_
  have hfin : ({t} ∪ reflBreakSet T : Set ℝ).Finite :=
    (Set.finite_singleton t).union (Set.finite_range (fun k : PieceIndex T ↦ (k.1 : ℝ)) |>.subset
      fun _ ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩)
  exact Filter.mem_of_superset ((isOpen_Ioo.sdiff hfin.isClosed).mem_nhds
      ⟨hs, fun h ↦ h.elim hst hsD⟩)
    fun _ hx ↦ ⟨Ioo_subset_Icc_self hx.1, hx.2⟩

private lemma integrableOn_reflPieceGreen_slice {T : ℝ} (m M t : ℝ)
    (ht : t ∈ Icc (-T) T) : IntegrableOn (reflPieceGreen T m M t) (Icc (-T) T) := by
  obtain ⟨C, hC⟩ := abs_reflPieceGreen_le T m M
  refine Integrable.mono' (integrableOn_const (C := max C 0) measure_Icc_lt_top.ne)
    ((measurable_reflPieceGreen T m M).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  rw [Real.norm_eq_abs]; exact (hC t ht r hr).trans (le_max_left _ _)

private lemma tendsto_reflPieceGreen_tr_int_right {T : ℝ} (hT : 0 ≤ T) (m₀ m₁ M₀ M₁ : ℝ)
    {t : ℝ} (ht : t ∈ Icc (-T) T) (s : ℝ) :
    Tendsto (fun u ↦ ∫ r in (-T)..T,
      reflPieceGreen T m₁ M₁ t r * reflPieceGreen T m₀ M₀ (truncZero r) u)
      (𝓝[>] s) (𝓝 (∫ r in (-T)..T,
        reflPieceGreen T m₁ M₁ t r * reflPieceGreen T m₀ M₀ (truncZero r) s)) := by
  have hi := integrableOn_reflPieceGreen_slice m₁ M₁ t ht
  have heq : (fun u ↦ ∫ r in (-T)..T,
      reflPieceGreen T m₁ M₁ t r * reflPieceGreen T m₀ M₀ (truncZero r) u) =
      fun u ↦ ∑ k : PieceIndex T, reflPieceGreen T m₀ M₀ k.1 u *
        ∫ r in pieceInterval T k.1, reflPieceGreen T m₁ M₁ t r := by
    ext u
    exact intervalIntegral_mul_truncZero hT
      (v := fun k : ℤ ↦ reflPieceGreen T m₀ M₀ (k : ℝ) u) hi
  rw [heq, intervalIntegral_mul_truncZero hT
    (v := fun k : ℤ ↦ reflPieceGreen T m₀ M₀ (k : ℝ) s) hi]
  exact tendsto_finsetSum Finset.univ fun (k : PieceIndex T) _ ↦
    (tendsto_reflPieceGreen_snd_right_everywhere hT m₀ M₀ k.1 s).mul tendsto_const_nhds

private lemma continuousAt_reflPieceGreen_tr_int {T : ℝ} (hT : 0 < T) (m₀ m₁ M₀ M₁ : ℝ)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T) (hsD : s ∉ reflBreakSet T) :
    ContinuousAt (fun u ↦ ∫ r in (-T)..T,
      reflPieceGreen T m₁ M₁ t r * reflPieceGreen T m₀ M₀ (truncZero r) u) s := by
  have hi := integrableOn_reflPieceGreen_slice m₁ M₁ t ht
  have heq : (fun u ↦ ∫ r in (-T)..T,
      reflPieceGreen T m₁ M₁ t r * reflPieceGreen T m₀ M₀ (truncZero r) u) =
      fun u ↦ ∑ k : PieceIndex T, reflPieceGreen T m₀ M₀ k.1 u *
        ∫ r in pieceInterval T k.1, reflPieceGreen T m₁ M₁ t r := by
    ext u
    exact intervalIntegral_mul_truncZero hT.le
      (v := fun k : ℤ ↦ reflPieceGreen T m₀ M₀ (k : ℝ) u) hi
  rw [heq]
  exact tendsto_finsetSum Finset.univ fun (k : PieceIndex T) _ ↦
    (continuousAt_reflPieceGreen_snd_off_pt_break hT.le m₀ M₀ k.1 s hs
      (fun h ↦ hsD ⟨k, h⟩) hsD).tendsto.mul tendsto_const_nhds

private lemma tendsto_reflPieceGreen_neg_int_right {T : ℝ} (hT : 0 < T) (m₀ m₁ M₀ M₁ : ℝ)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T) :
    Tendsto (fun u ↦ ∫ r in (-T)..T,
      reflPieceGreen T m₁ M₁ t r * reflPieceGreen T m₀ M₀ (-r) u)
      (𝓝[>] s) (𝓝 (∫ r in (-T)..T,
        reflPieceGreen T m₁ M₁ t r * reflPieceGreen T m₀ M₀ (-r) s)) := by
  simp_rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  obtain ⟨C₁, hC₁⟩ := abs_reflPieceGreen_le T m₁ M₁
  obtain ⟨C₀, hC₀⟩ := abs_reflPieceGreen_le T m₀ M₀
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max C₁ 0 * max C₀ 0)
    (Eventually.of_forall fun u ↦ (((measurable_reflPieceGreen T m₁ M₁).comp
      (measurable_const.prodMk measurable_id)).mul ((measurable_reflPieceGreen T m₀ M₀).comp
        (measurable_neg.prodMk measurable_const))).aestronglyMeasurable) ?_
    (integrableOn_const measure_Ioc_lt_top.ne) ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hs.1 hs.2)] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr_cc := Ioc_subset_Icc_self hr
    have hr_neg : -r ∈ Icc (-T) T := ⟨by linarith [hr_cc.2], by linarith [hr_cc.1]⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hC₁ t ht r hr_cc).trans (le_max_left _ _))
      ((hC₀ (-r) hr_neg u (Ioo_subset_Icc_self hu)).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  · filter_upwards with r
    exact tendsto_const_nhds.mul (tendsto_reflPieceGreen_snd_right_everywhere hT.le m₀ M₀ (-r) s)

private lemma continuousAt_reflPieceGreen_neg_int {T : ℝ} (hT : 0 < T) (m₀ m₁ M₀ M₁ : ℝ)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T) (hsD : s ∉ reflBreakSet T) :
    ContinuousAt (fun u ↦ ∫ r in (-T)..T,
      reflPieceGreen T m₁ M₁ t r * reflPieceGreen T m₀ M₀ (-r) u) s := by
  simp_rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  obtain ⟨C₁, hC₁⟩ := abs_reflPieceGreen_le T m₁ M₁
  obtain ⟨C₀, hC₀⟩ := abs_reflPieceGreen_le T m₀ M₀
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max C₁ 0 * max C₀ 0)
    (Eventually.of_forall fun u ↦ (((measurable_reflPieceGreen T m₁ M₁).comp
      (measurable_const.prodMk measurable_id)).mul ((measurable_reflPieceGreen T m₀ M₀).comp
        (measurable_neg.prodMk measurable_const))).aestronglyMeasurable) ?_
    (integrableOn_const measure_Ioc_lt_top.ne) ?_
  · filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr_cc := Ioc_subset_Icc_self hr
    have hr_neg : -r ∈ Icc (-T) T := ⟨by linarith [hr_cc.2], by linarith [hr_cc.1]⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hC₁ t ht r hr_cc).trans (le_max_left _ _))
      ((hC₀ (-r) hr_neg u (Ioo_subset_Icc_self hu)).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  · filter_upwards [ae_restrict_of_ae (ae_ne_CA (-s))] with r hr
    exact tendsto_const_nhds.mul (continuousAt_reflPieceGreen_snd_off_pt_break hT.le m₀ M₀ (-r) s
      hs (fun h ↦ hr (by linarith)) hsD).tendsto

private lemma tendsto_reflPieceGreen_varRHS_right {T : ℝ} (hT : 0 < T) (m₀ m₁ M₀ M₁ : ℝ)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T) :
    Tendsto (fun u ↦
      reflPieceGreen T m₁ M₁ t u +
      ((m₁ - m₀) * ∫ r in (-T)..T, reflPieceGreen T m₁ M₁ t r * reflPieceGreen T m₀ M₀ (-r) u) +
      (M₁ - M₀) * ∫ r in (-T)..T,
        reflPieceGreen T m₁ M₁ t r * reflPieceGreen T m₀ M₀ (truncZero r) u)
      (𝓝[>] s) (𝓝 (reflPieceGreen T m₁ M₁ t s +
        ((m₁ - m₀) *
          ∫ r in (-T)..T, reflPieceGreen T m₁ M₁ t r * reflPieceGreen T m₀ M₀ (-r) s) +
        (M₁ - M₀) * ∫ r in (-T)..T,
          reflPieceGreen T m₁ M₁ t r * reflPieceGreen T m₀ M₀ (truncZero r) s)) :=
  ((tendsto_reflPieceGreen_snd_right_everywhere hT.le m₁ M₁ t s).add (tendsto_const_nhds.mul
    (tendsto_reflPieceGreen_neg_int_right hT m₀ m₁ M₀ M₁ ht hs))).add (tendsto_const_nhds.mul
      (tendsto_reflPieceGreen_tr_int_right hT.le m₀ m₁ M₀ M₁ ht s))

private lemma continuousAt_reflPieceGreen_varRHS {T : ℝ} (hT : 0 < T) (m₀ m₁ M₀ M₁ : ℝ)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T) (hst : s ≠ t)
    (hsD : s ∉ reflBreakSet T) :
    ContinuousAt (fun u ↦
      reflPieceGreen T m₁ M₁ t u +
      ((m₁ - m₀) * ∫ r in (-T)..T, reflPieceGreen T m₁ M₁ t r * reflPieceGreen T m₀ M₀ (-r) u) +
      (M₁ - M₀) * ∫ r in (-T)..T,
        reflPieceGreen T m₁ M₁ t r * reflPieceGreen T m₀ M₀ (truncZero r) u) s :=
  ((continuousAt_reflPieceGreen_snd_off_pt_break hT.le m₁ M₁ t s hs hst hsD).add
    (continuousAt_const.mul (continuousAt_reflPieceGreen_neg_int hT m₀ m₁ M₀ M₁ ht hs hsD))).add
    (continuousAt_const.mul (continuousAt_reflPieceGreen_tr_int hT m₀ m₁ M₀ M₁ ht hs hsD))

/-- Full pointwise parameter-variation identity for `\overline{H}_{m, M}` at every `t ∈ [-T, T]`
and every `s ∈ (-T, T)` (via `greenKernel_firstOrder_param_variation_of_tendsto_right`). -/
theorem reflPieceGreen_param_variation {T m₀ m₁ M₀ M₁ : ℝ} (hT : 0 < T)
    (hm₀ : ∀ k : ℤ, m₀ ≠ k * Real.pi / T) (hm₁ : ∀ k : ℤ, m₁ ≠ k * Real.pi / T)
    (hdet₀ : IsUnit (pieceMatrix T M₀ (reflGreen T m₀)).det)
    (hdet₁ : IsUnit (pieceMatrix T M₁ (reflGreen T m₁)).det)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T) :
    reflPieceGreen T m₀ M₀ t s =
      reflPieceGreen T m₁ M₁ t s +
      ((m₁ - m₀) * ∫ r in (-T)..T, reflPieceGreen T m₁ M₁ t r * reflPieceGreen T m₀ M₀ (-r) s) +
      (M₁ - M₀) * ∫ r in (-T)..T,
        reflPieceGreen T m₁ M₁ t r * reflPieceGreen T m₀ M₀ (truncZero r) s :=
  greenKernel_firstOrder_param_variation_of_tendsto_right
    (isParamBVPSystem_reflPieceGreen hT hm₀ hdet₀)
    (isParamBVPSystem_reflPieceGreen hT hm₁ hdet₁) ht hs
    (tendsto_reflPieceGreen_snd_right_everywhere hT.le m₀ M₀ t s)
    (tendsto_reflPieceGreen_varRHS_right hT m₀ m₁ M₀ M₁ ht hs)

/-- Strict decrease of `\overline{H}_{m, M}` in `M` for positive kernels at any continuity point
`s ∈ (-T, T) \ ({t} ∪ D)` via `greenKernel_firstOrder_strictAnti_in_M_of_pos`. -/
theorem reflPieceGreen_strictAnti_in_M_of_pos {T m M₀ M₁ : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T)
    (hdet₀ : IsUnit (pieceMatrix T M₀ (reflGreen T m)).det)
    (hdet₁ : IsUnit (pieceMatrix T M₁ (reflGreen T m)).det)
    (hM : M₀ < M₁) {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hst : s ≠ t) (hsD : s ∉ reflBreakSet T)
    (hH₁_pos : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < reflPieceGreen T m M₁ t r)
    (hH₀_pos : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < reflPieceGreen T m M₀ (truncZero r) s) :
    reflPieceGreen T m M₁ t s < reflPieceGreen T m M₀ t s := by
  have hcR := continuousAt_reflPieceGreen_varRHS hT m m M₀ M₁ ht hs hst hsD
  simp only [sub_self, zero_mul, add_zero] at hcR
  exact greenKernel_firstOrder_strictAnti_in_M_of_pos
    (isParamBVPSystem_reflPieceGreen hT hm hdet₀)
    (isParamBVPSystem_reflPieceGreen hT hm hdet₁) hM ht hs
    (continuousAt_reflPieceGreen_snd_off_pt_break hT.le m M₀ t s hs hst hsD)
    hcR hH₁_pos hH₀_pos

/-- Strict decrease of `\overline{H}_{m, M}` in `M` for negative kernels at any continuity point
`s ∈ (-T, T) \ ({t} ∪ D)` via `greenKernel_firstOrder_strictAnti_in_M_of_neg`. -/
theorem reflPieceGreen_strictAnti_in_M_of_neg {T m M₀ M₁ : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T)
    (hdet₀ : IsUnit (pieceMatrix T M₀ (reflGreen T m)).det)
    (hdet₁ : IsUnit (pieceMatrix T M₁ (reflGreen T m)).det)
    (hM : M₀ < M₁) {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hst : s ≠ t) (hsD : s ∉ reflBreakSet T)
    (hH₁_neg : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), reflPieceGreen T m M₁ t r < 0)
    (hH₀_neg : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), reflPieceGreen T m M₀ (truncZero r) s < 0) :
    reflPieceGreen T m M₁ t s < reflPieceGreen T m M₀ t s := by
  have hcR := continuousAt_reflPieceGreen_varRHS hT m m M₀ M₁ ht hs hst hsD
  simp only [sub_self, zero_mul, add_zero] at hcR
  exact greenKernel_firstOrder_strictAnti_in_M_of_neg
    (isParamBVPSystem_reflPieceGreen hT hm hdet₀)
    (isParamBVPSystem_reflPieceGreen hT hm hdet₁) hM ht hs
    (continuousAt_reflPieceGreen_snd_off_pt_break hT.le m M₀ t s hs hst hsD)
    hcR hH₁_neg hH₀_neg

/-- Sign-separation parameter ordering `M₀ < M₁` for `\overline{H}_{m, M}` via
`FirstOrderComparison.param_lt_of_firstOrder_greenKernel_neg_pos_M`. -/
theorem param_lt_of_reflPieceGreen_neg_pos_M {T m M₀ M₁ : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T)
    (hdet₀ : IsUnit (pieceMatrix T M₀ (reflGreen T m)).det)
    (hdet₁ : IsUnit (pieceMatrix T M₁ (reflGreen T m)).det)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T) (hst : s ≠ t) (hsD : s ∉ reflBreakSet T)
    (hH₀_pt : reflPieceGreen T m M₀ t s < 0) (hH₁_pt : 0 < reflPieceGreen T m M₁ t s)
    (hH₁_pos : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < reflPieceGreen T m M₁ t r)
    (hH₀_neg : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), reflPieceGreen T m M₀ (truncZero r) s < 0) :
    M₀ < M₁ := by
  have hcR := continuousAt_reflPieceGreen_varRHS hT m m M₀ M₁ ht hs hst hsD
  simp only [sub_self, zero_mul, add_zero] at hcR
  exact param_lt_of_firstOrder_greenKernel_neg_pos_M
    (isParamBVPSystem_reflPieceGreen hT hm hdet₀)
    (isParamBVPSystem_reflPieceGreen hT hm hdet₁) ht hs
    (continuousAt_reflPieceGreen_snd_off_pt_break hT.le m M₀ t s hs hst hsD)
    hcR hH₀_pt hH₁_pt hH₁_pos hH₀_neg

/-- Sign-separation parameter ordering `m₀ < m₁` for `\overline{H}_{m, M}` via
`FirstOrderComparison.param_lt_of_firstOrder_greenKernel_neg_pos_m`. -/
theorem param_lt_of_reflPieceGreen_neg_pos_m {T m₀ m₁ M : ℝ} (hT : 0 < T)
    (hm₀ : ∀ k : ℤ, m₀ ≠ k * Real.pi / T) (hm₁ : ∀ k : ℤ, m₁ ≠ k * Real.pi / T)
    (hdet₀ : IsUnit (pieceMatrix T M (reflGreen T m₀)).det)
    (hdet₁ : IsUnit (pieceMatrix T M (reflGreen T m₁)).det)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T) (hst : s ≠ t) (hsD : s ∉ reflBreakSet T)
    (hH₀_pt : reflPieceGreen T m₀ M t s < 0) (hH₁_pt : 0 < reflPieceGreen T m₁ M t s)
    (hH₁_pos : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < reflPieceGreen T m₁ M t r)
    (hH₀_neg : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), reflPieceGreen T m₀ M (-r) s < 0) :
    m₀ < m₁ := by
  have hcR := continuousAt_reflPieceGreen_varRHS hT m₀ m₁ M M ht hs hst hsD
  simp only [sub_self, zero_mul, add_zero] at hcR
  exact param_lt_of_firstOrder_greenKernel_neg_pos_m
    (isParamBVPSystem_reflPieceGreen hT hm₀ hdet₀)
    (isParamBVPSystem_reflPieceGreen hT hm₁ hdet₁) ht hs
    (continuousAt_reflPieceGreen_snd_off_pt_break hT.le m₀ M t s hs hst hsD)
    hcR hH₀_pt hH₁_pt hH₁_pos hH₀_neg

/-- Strict decrease of `\overline{H}_{m, M}` in `m` for positive kernels at any continuity point
`s ∈ (-T, T) \ ({t} ∪ D)` via `greenKernel_firstOrder_strictAnti_in_m_of_pos`. -/
theorem reflPieceGreen_strictAnti_in_m_of_pos {T m₀ m₁ M : ℝ} (hT : 0 < T)
    (hm₀ : ∀ k : ℤ, m₀ ≠ k * Real.pi / T) (hm₁ : ∀ k : ℤ, m₁ ≠ k * Real.pi / T)
    (hdet₀ : IsUnit (pieceMatrix T M (reflGreen T m₀)).det)
    (hdet₁ : IsUnit (pieceMatrix T M (reflGreen T m₁)).det)
    (hm : m₀ < m₁) {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hst : s ≠ t) (hsD : s ∉ reflBreakSet T)
    (hH₁_pos : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < reflPieceGreen T m₁ M t r)
    (hH₀_pos : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < reflPieceGreen T m₀ M (-r) s) :
    reflPieceGreen T m₁ M t s < reflPieceGreen T m₀ M t s := by
  have hcR := continuousAt_reflPieceGreen_varRHS hT m₀ m₁ M M ht hs hst hsD
  simp only [sub_self, zero_mul, add_zero] at hcR
  exact greenKernel_firstOrder_strictAnti_in_m_of_pos
    (isParamBVPSystem_reflPieceGreen hT hm₀ hdet₀)
    (isParamBVPSystem_reflPieceGreen hT hm₁ hdet₁) hm ht hs
    (continuousAt_reflPieceGreen_snd_off_pt_break hT.le m₀ M t s hs hst hsD)
    hcR hH₁_pos hH₀_pos

/-- Strict decrease of `\overline{H}_{m, M}` in `m` for negative kernels at any continuity point
`s ∈ (-T, T) \ ({t} ∪ D)` via `greenKernel_firstOrder_strictAnti_in_m_of_neg`. -/
theorem reflPieceGreen_strictAnti_in_m_of_neg {T m₀ m₁ M : ℝ} (hT : 0 < T)
    (hm₀ : ∀ k : ℤ, m₀ ≠ k * Real.pi / T) (hm₁ : ∀ k : ℤ, m₁ ≠ k * Real.pi / T)
    (hdet₀ : IsUnit (pieceMatrix T M (reflGreen T m₀)).det)
    (hdet₁ : IsUnit (pieceMatrix T M (reflGreen T m₁)).det)
    (hm : m₀ < m₁) {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hst : s ≠ t) (hsD : s ∉ reflBreakSet T)
    (hH₁_neg : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), reflPieceGreen T m₁ M t r < 0)
    (hH₀_neg : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), reflPieceGreen T m₀ M (-r) s < 0) :
    reflPieceGreen T m₁ M t s < reflPieceGreen T m₀ M t s := by
  have hcR := continuousAt_reflPieceGreen_varRHS hT m₀ m₁ M M ht hs hst hsD
  simp only [sub_self, zero_mul, add_zero] at hcR
  exact greenKernel_firstOrder_strictAnti_in_m_of_neg
    (isParamBVPSystem_reflPieceGreen hT hm₀ hdet₀)
    (isParamBVPSystem_reflPieceGreen hT hm₁ hdet₁) hm ht hs
    (continuousAt_reflPieceGreen_snd_off_pt_break hT.le m₀ M t s hs hst hsD)
    hcR hH₁_neg hH₀_neg

/-- Fixed-point characterization `M₀ = fixedPointOp T M₁ H_{m, M₁} H_{m, M₀} t s` when
`\overline{H}_{m, M₀}(t, s) = 0` off `{t} ∪ D`. -/
theorem reflPieceGreen_fixedPointOp_eq_of_zero {T m M₀ M₁ : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T)
    (hdet₀ : IsUnit (pieceMatrix T M₀ (reflGreen T m)).det)
    (hdet₁ : IsUnit (pieceMatrix T M₁ (reflGreen T m)).det)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T) (hst : s ≠ t) (hsD : s ∉ reflBreakSet T)
    (hI : ∫ r in (-T)..T, reflPieceGreen T m M₁ t r * reflPieceGreen T m M₀ (truncZero r) s ≠ 0)
    (hzero : reflPieceGreen T m M₀ t s = 0) :
    M₀ = fixedPointOp T M₁ (reflPieceGreen T m M₁) (reflPieceGreen T m M₀) t s := by
  have hcR := continuousAt_reflPieceGreen_varRHS hT m m M₀ M₁ ht hs hst hsD
  simp only [sub_self, zero_mul, add_zero] at hcR
  exact fixedPointOp_firstOrder_eq_of_zero
    (isParamBVPSystem_reflPieceGreen hT hm hdet₀)
    (isParamBVPSystem_reflPieceGreen hT hm hdet₁) ht hs
    (continuousAt_reflPieceGreen_snd_off_pt_break hT.le m M₀ t s hs hst hsD)
    hcR hI hzero

/-- Reference-parameter independence of `fixedPointOp` for `\overline{H}_{m, M}` at a zero. -/
theorem reflPieceGreen_fixedPointOp_indep_of_zero {T m M₀ M₁ M₂ : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T)
    (hdet₀ : IsUnit (pieceMatrix T M₀ (reflGreen T m)).det)
    (hdet₁ : IsUnit (pieceMatrix T M₁ (reflGreen T m)).det)
    (hdet₂ : IsUnit (pieceMatrix T M₂ (reflGreen T m)).det)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T) (hst : s ≠ t) (hsD : s ∉ reflBreakSet T)
    (hI₁ : ∫ r in (-T)..T, reflPieceGreen T m M₁ t r * reflPieceGreen T m M₀ (truncZero r) s ≠ 0)
    (hI₂ : ∫ r in (-T)..T, reflPieceGreen T m M₂ t r * reflPieceGreen T m M₀ (truncZero r) s ≠ 0)
    (hzero : reflPieceGreen T m M₀ t s = 0) :
    fixedPointOp T M₁ (reflPieceGreen T m M₁) (reflPieceGreen T m M₀) t s =
      fixedPointOp T M₂ (reflPieceGreen T m M₂) (reflPieceGreen T m M₀) t s :=
  (reflPieceGreen_fixedPointOp_eq_of_zero hT hm hdet₀ hdet₁ ht hs hst hsD hI₁ hzero).symm.trans
    (reflPieceGreen_fixedPointOp_eq_of_zero hT hm hdet₀ hdet₂ ht hs hst hsD hI₂ hzero)

private lemma continuousAt_simplePieceGreen_snd_off_pt {T m M t s : ℝ} (hst : s ≠ t) :
    ContinuousAt (simplePieceGreen T m M t) s := by
  have hopen : IsOpen {p : ℝ × ℝ | p.1 ≠ p.2} := isClosed_diagonal.isOpen_compl
  exact ((continuousOn_simplePieceGreen_off_diag T m M).continuousAt
    (hopen.mem_nhds hst.symm)).comp (continuous_const.prodMk continuous_id).continuousAt

private lemma integral_simplePieceGreen_truncZero {T m₀ m₁ M₀ M₁ t u : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hmM₁ : m₁ + M₁ ≠ 0) (ht : t ∈ Icc 0 T) :
    ∫ r in (0)..T, simplePieceGreen T m₁ M₁ t r * simplePieceGreen T m₀ M₀ (truncZero r) u =
      simplePieceGreen T m₀ M₀ 0 u * ∫ r in (0)..T, simplePieceGreen T m₁ M₁ t r := by
  have hcongr : (∫ r in (0)..T,
        simplePieceGreen T m₁ M₁ t r * simplePieceGreen T m₀ M₀ (truncZero r) u) =
      ∫ r in (0)..T, simplePieceGreen T m₁ M₁ t r * simplePieceGreen T m₀ M₀ 0 u := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_ne_CA T] with r hrT hr
    rw [uIoc_of_le hT.le] at hr
    rw [truncZero_eq_zero_of_abs_lt_one (abs_lt.mpr
      ⟨by linarith [hr.1], (hr.2.lt_of_ne hrT).trans_le hT1⟩), Int.cast_zero]
  rw [hcongr, intervalIntegral.integral_mul_const, integral_simplePieceGreen_eq_inv hT hT1 hmM₁ ht,
    mul_comm]

private lemma continuousAt_simplePieceGreen_varRHS {T m M₀ M₁ t s : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hmM₁ : m + M₁ ≠ 0)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Ioo 0 T) (hst : s ≠ t) :
    ContinuousAt (fun u ↦ simplePieceGreen T m M₁ t u + (M₁ - M₀) * ∫ r in (0)..T,
      simplePieceGreen T m M₁ t r * simplePieceGreen T m M₀ (truncZero r) u) s := by
  have heq : (fun u ↦ simplePieceGreen T m M₁ t u + (M₁ - M₀) * ∫ r in (0)..T,
        simplePieceGreen T m M₁ t r * simplePieceGreen T m M₀ (truncZero r) u) =
      fun u ↦ simplePieceGreen T m M₁ t u + (M₁ - M₀) *
        (simplePieceGreen T m M₀ 0 u * ∫ r in (0)..T, simplePieceGreen T m M₁ t r) := by
    ext u; rw [integral_simplePieceGreen_truncZero hT hT1 hmM₁ ht]
  rw [heq]
  exact (continuousAt_simplePieceGreen_snd_off_pt hst).add (continuousAt_const.mul
    ((continuousAt_simplePieceGreen_snd_off_pt hs.1.ne').mul continuousAt_const))

/-- Parameter-variation identity on `[0, T]` (`0 < T ≤ 1`) for `simplePieceGreen` off `s = t`
(via `Comparison.greenKernel_interval_param_variation_of_continuousAt`). -/
theorem simplePieceGreen_param_variation {T m M₀ M₁ : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmM₀ : m + M₀ ≠ 0) (hmM₁ : m + M₁ ≠ 0) {t s : ℝ}
    (ht : t ∈ Icc 0 T) (hs : s ∈ Ioo 0 T) (hst : s ≠ t) :
    simplePieceGreen T m M₀ t s = simplePieceGreen T m M₁ t s +
      (M₁ - M₀) * ∫ r in (0)..T,
        simplePieceGreen T m M₁ t r * simplePieceGreen T m M₀ (truncZero r) s :=
  greenKernel_interval_param_variation_of_continuousAt
    (isIntervalParamBVPSystem_simplePieceGreen hT hT1 hmM₀)
    (isIntervalParamBVPSystem_simplePieceGreen hT hT1 hmM₁) ht hs
    (continuousAt_simplePieceGreen_snd_off_pt hst)
    (continuousAt_simplePieceGreen_varRHS hT hT1 hmM₁ ht hs hst)

/-- Strict decrease of `simplePieceGreen` in `M` on `[0, T]` for positive kernels off `s = t`
(via `Comparison.greenKernel_interval_strictAnti_in_M_of_pos`). -/
theorem simplePieceGreen_strictAnti_in_M_of_pos {T m M₀ M₁ : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmM₀ : m + M₀ ≠ 0) (hmM₁ : m + M₁ ≠ 0) (hM : M₀ < M₁) {t s : ℝ}
    (ht : t ∈ Icc 0 T) (hs : s ∈ Ioo 0 T) (hst : s ≠ t)
    (hH₁_pos : ∀ᵐ r ∂volume.restrict (Ioo 0 T), 0 < simplePieceGreen T m M₁ t r)
    (hH₀_pos : ∀ᵐ r ∂volume.restrict (Ioo 0 T), 0 < simplePieceGreen T m M₀ (truncZero r) s) :
    simplePieceGreen T m M₁ t s < simplePieceGreen T m M₀ t s :=
  greenKernel_interval_strictAnti_in_M_of_pos
    (isIntervalParamBVPSystem_simplePieceGreen hT hT1 hmM₀)
    (isIntervalParamBVPSystem_simplePieceGreen hT hT1 hmM₁) hM ht hs
    (continuousAt_simplePieceGreen_snd_off_pt hst)
    (continuousAt_simplePieceGreen_varRHS hT hT1 hmM₁ ht hs hst) hH₁_pos hH₀_pos

/-- Strict decrease of `simplePieceGreen` in `M` on `[0, T]` for negative kernels off `s = t`
(via `Comparison.greenKernel_interval_strictAnti_in_M_of_neg`). -/
theorem simplePieceGreen_strictAnti_in_M_of_neg {T m M₀ M₁ : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmM₀ : m + M₀ ≠ 0) (hmM₁ : m + M₁ ≠ 0) (hM : M₀ < M₁) {t s : ℝ}
    (ht : t ∈ Icc 0 T) (hs : s ∈ Ioo 0 T) (hst : s ≠ t)
    (hH₁_neg : ∀ᵐ r ∂volume.restrict (Ioo 0 T), simplePieceGreen T m M₁ t r < 0)
    (hH₀_neg : ∀ᵐ r ∂volume.restrict (Ioo 0 T), simplePieceGreen T m M₀ (truncZero r) s < 0) :
    simplePieceGreen T m M₁ t s < simplePieceGreen T m M₀ t s :=
  greenKernel_interval_strictAnti_in_M_of_neg
    (isIntervalParamBVPSystem_simplePieceGreen hT hT1 hmM₀)
    (isIntervalParamBVPSystem_simplePieceGreen hT hT1 hmM₁) hM ht hs
    (continuousAt_simplePieceGreen_snd_off_pt hst)
    (continuousAt_simplePieceGreen_varRHS hT hT1 hmM₁ ht hs hst) hH₁_neg hH₀_neg

/-! ### Guarded vs. unguarded `\label{igualdadM}` discrepancy -/

private lemma integral_reflGreen_mul_reflPieceGreen_one {m M t s : ℝ}
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / 1) (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∫ r in (-1 : ℝ)..1, reflGreen 1 m t r * reflPieceGreen 1 m M (truncZero r) s =
      reflPieceGreen 1 m M 0 s / m := by
  have hcongr : (∫ r in (-1 : ℝ)..1, reflGreen 1 m t r * reflPieceGreen 1 m M (truncZero r) s) =
      ∫ r in (-1 : ℝ)..1, reflGreen 1 m t r * reflPieceGreen 1 m M 0 s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_ne_CA 1] with r hr1 hr
    rw [uIoc_of_le (by norm_num)] at hr
    rw [truncZero_eq_zero_of_abs_lt_one (abs_lt.mpr ⟨hr.1, hr.2.lt_of_ne hr1⟩), Int.cast_zero]
  rw [hcongr, intervalIntegral.integral_mul_const, integral_reflGreen_eq_inv zero_lt_one hm ht]
  ring

/-- Counterexample and guarded repair for `\label{igualdadM}` at `T = 1, m = π / 6, M_bar = 0`,
`M₀ = (π / 12) * (-1 + √3)`:
1. `reflPieceGreen 1 (π / 6) M` is strictly positive on `[-1, 1]^2` for all `M ∈ (0, M₀]`.
2. With the lower guard `0 < M`, `M₀` is the exact `IsGLB` of
   `S_guarded = { M | 0 < M ∧ ∃ (t, s) ∈ (-1, 1)^2, M = \overline{T}_m^0(M, t, s) }`,
   and `M₀ ∉ S_guarded`.
3. Without the lower guard, every `M ≤ -2` belongs to
   `S_unguarded = { M | IsUnit (det A(M)) ∧ ∃ (t, s) ∈ (-1, 1)^2, M = \overline{T}_m^0(M, t, s) }`,
   so `S_unguarded` is not bounded below, `-2 ∈ S_unguarded` with `-2 < M₀`, `M₀ ∉ S_unguarded`,
   and `¬ IsGLB S_unguarded M₀`. -/
theorem igualdadM_unguarded_discrepancy :
    let m : ℝ := Real.pi / 6
    let M₀ : ℝ := (Real.pi / 12) * (-1 + Real.sqrt 3)
    let G := reflGreen 1 m
    let H := reflPieceGreen 1 m
    let S_guarded : Set ℝ := { M : ℝ | 0 < M ∧ ∃ t ∈ Ioo (-1 : ℝ) 1, ∃ s ∈ Ioo (-1 : ℝ) 1,
      M = fixedPointOpZero 1 G (H M) t s }
    let S_unguarded : Set ℝ := { M : ℝ | IsUnit (pieceMatrix 1 M G).det ∧
      ∃ t ∈ Ioo (-1 : ℝ) 1, ∃ s ∈ Ioo (-1 : ℝ) 1, M = fixedPointOpZero 1 G (H M) t s }
    (∀ M ∈ Ioc 0 M₀, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, 0 < H M t s) ∧
    (IsGLB S_guarded M₀ ∧ M₀ ∉ S_guarded) ∧
    ((∀ M ≤ (-2 : ℝ), M ∈ S_unguarded) ∧ ¬ BddBelow S_unguarded ∧
      M₀ ∉ S_unguarded ∧ ¬ IsGLB S_unguarded M₀) := by
  intro m M₀ G H S_guarded S_unguarded
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hmT_oo : m * 1 ∈ Ioo 0 (Real.pi / 4) :=
    ⟨by dsimp [m]; positivity, by dsimp [m]; linarith [Real.pi_pos]⟩
  have hmT_sym : m * 1 ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4) :=
    ⟨by linarith [hmT_oo.1, Real.pi_pos], hmT_oo.2⟩
  have hsin_eq : Real.sin (m * 1) = 1 / 2 := by rw [mul_one, Real.sin_pi_div_six]
  have hcos_eq : Real.cos (m * 1) = Real.sqrt 3 / 2 := by rw [mul_one, Real.cos_pi_div_six]
  have hcot_eq : Real.cot (m * 1) = Real.sqrt 3 := by
    rw [Real.cot_eq_cos_div_sin, hcos_eq, hsin_eq]; ring
  have hm : ∀ k : ℤ, m ≠ k * Real.pi / 1 :=
    (nonEigenvalue_iff_ne_zero_and_sin_ne_zero zero_lt_one).mpr
      ⟨hm_pos.ne', by rw [hsin_eq]; norm_num⟩
  have hsqrt3_gt1 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hM₀_pos : 0 < M₀ := mul_pos (by positivity) (by linarith)
  have hM₀_upper : (1 / 2) * m * (-1 + Real.cot (m * 1)) = M₀ := by
    simp only [m, M₀, hcot_eq]; ring
  have hG_pos : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, 0 < G t s := fun t ht s hs ↦
    ((reflGreen_pos_of_mem_Ioo_zero_pi_div_four zero_lt_one hmT_oo.1 hmT_oo.2).2 t ht s hs).2
  have hH_pos : ∀ M, 0 < M → M ≤ M₀ → ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, 0 < H M t s :=
    fun M hM1 hM2 t ht s hs ↦ by
      have hmM : m + M ≠ 0 := by linarith
      exact (reflPieceGreen_pointwise_pos_iff_of_le_one zero_lt_one le_rfl hm hmM).mpr
        ⟨hmT_sym, by linarith, by linarith [hM₀_upper]⟩ t ht s hs
  have hsysG := isParamBVPSystem_reflGreen zero_lt_one hm
  have hsysH : ∀ M, 0 < M → IsParamBVPSystem (fun _ ↦ 0) 1 (-1) 1 m M (H M) := fun M hM ↦
    isParamBVPSystem_reflPieceGreen zero_lt_one hm
      ((isUnit_det_pieceMatrix_reflGreen_iff_of_le_one zero_lt_one le_rfl hm).mpr (by linarith))
  have hH_cont : ∀ M, 0 < M → ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Ioo (-1 : ℝ) 1,
      Tendsto (fun u ↦ H M t u) (𝓝[>] s) (𝓝 (H M t s)) ∧
      Tendsto (fun u ↦ G t u + (0 - M) * ∫ r in (-1)..1, G t r * H M (truncZero r) u)
        (𝓝[>] s) (𝓝 (G t s + (0 - M) * ∫ r in (-1)..1, G t r * H M (truncZero r) s)) := by
    intro M _ t ht s hs
    refine ⟨tendsto_reflPieceGreen_snd_right_everywhere zero_lt_one.le m M t s, ?_⟩
    have htr := tendsto_reflPieceGreen_tr_int_right zero_lt_one.le m m M 0 ht s
    simpa only [reflPieceGreen_zero_M] using
      (tendsto_reflGreen_snd_right_ca 1 m t s).add (tendsto_const_nhds.mul htr)
  have h_above : ∀ ε > 0, ∃ M ∈ Ioo M₀ (M₀ + ε), ∃ t ∈ Ioo (-1 : ℝ) 1,
      ∃ s ∈ Ioo (-1 : ℝ) 1, H M t s = 0 ∧ ∫ r in (-1)..1, G t r * H M (truncZero r) s ≠ 0 := by
    intro ε hε
    let M := M₀ + min (ε / 2) (Real.pi / 12)
    have hM_gt : M₀ < M := lt_add_of_pos_right _ (lt_min (half_pos hε) (by positivity))
    have hM_lt : M < M₀ + ε := by linarith [min_le_left (ε / 2) (Real.pi / 12)]
    have hM_lt_pi6 : M < Real.pi / 6 := by
      have : M₀ < Real.pi / 12 := by
        dsimp [M₀]; nlinarith [Real.pi_pos]
      linarith [min_le_right (ε / 2) (Real.pi / 12)]
    have hmM : m + M ≠ 0 := by linarith
    have hqL_neg : qBarZeroLeft 1 m M < 0 := by
      rw [qBarZeroLeft_eq_div hmM (by rw [hsin_eq]; norm_num), hM₀_upper]
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hlim_neg1 : 0 < reflGreenUpper 1 m (-1) 0 -
        (M / (m + M)) * reflGreenLower 1 m 0 0 := by
      have hGU : reflGreenUpper 1 m (-1) 0 = 1 := by
        rw [reflGreenUpper_def, show (-1 : ℝ) + 0 = -1 by ring, abs_neg, abs_one, sub_self,
          mul_zero, Real.cos_zero, show 1 - 0 + (-1 : ℝ) = 0 by ring, mul_zero, Real.sin_zero,
          sub_zero, hsin_eq]; norm_num
      have hsin_m : Real.sin m = 1 / 2 := Real.sin_pi_div_six
      have hcos_m : Real.cos m = Real.sqrt 3 / 2 := Real.cos_pi_div_six
      have hGL : reflGreenLower 1 m 0 0 = (Real.sqrt 3 + 1) / 2 := by
        rw [reflGreenLower_def]
        simp only [add_zero, abs_zero, sub_zero, mul_one, hcos_m, hsin_m]; ring
      rw [hGU, hGL]
      have hprod : M * (Real.sqrt 3 + 1) < 2 * (m + M) := by
        dsimp [m] at *; nlinarith [Real.pi_pos]
      have hdiv : (M / (m + M)) * ((Real.sqrt 3 + 1) / 2) < 1 := by
        rw [show (M / (m + M)) * ((Real.sqrt 3 + 1) / 2) =
          (M * (Real.sqrt 3 + 1)) / (2 * (m + M)) by field_simp [hmM]]
        exact (div_lt_one (by linarith)).mpr hprod
      linarith
    have hev_q : ∀ᶠ δ : ℝ in 𝓝[>] 0, qBar 1 m M (-δ) < 0 := by
      have hneg_t : Tendsto (fun δ : ℝ ↦ -δ) (𝓝[>] 0) (𝓝[<] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by
          simpa only [neg_zero] using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
          Eventually.mono self_mem_nhdsWithin fun _ (h : 0 < _) ↦ neg_lt_zero.mpr h⟩
      exact ((tendsto_qBar_zero_left zero_lt_one le_rfl hm hmM).comp hneg_t).eventually
        (Iio_mem_nhds hqL_neg)
    have hev_neg1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < reflGreenUpper 1 m (-1) (-δ) -
        (M / (m + M)) * reflGreenLower 1 m 0 (-δ) := by
      have hc : Continuous (fun δ : ℝ ↦ reflGreenUpper 1 m (-1) (-δ) -
          (M / (m + M)) * reflGreenLower 1 m 0 (-δ)) := by
        simp only [reflGreenUpper_def, reflGreenLower_def]; fun_prop
      have hlim := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simp only [neg_zero] at hlim
      exact hlim.eventually (Ioi_mem_nhds hlim_neg1)
    have hev_small : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo (0 : ℝ) (1 / 2) :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num)))
    obtain ⟨δ, hδ_oo, hδ_q, hδ_n1⟩ := (hev_small.and (hev_q.and hev_neg1)).exists
    let f : ℝ → ℝ := fun t ↦
      reflGreenUpper 1 m t (-δ) - (M / (m + M)) * reflGreenLower 1 m 0 (-δ)
    have hf_cont : Continuous f := by
      simp only [f, reflGreenUpper_def, reflGreenLower_def]; fun_prop
    have hf_eq : ∀ t ∈ Icc (-1 : ℝ) (-δ), f t = H M t (-δ) := fun t ht ↦ by
      have ht_cc : t ∈ Icc (-1 : ℝ) 1 := ⟨ht.1, ht.2.trans (by linarith [hδ_oo.1])⟩
      rw [show H M t (-δ) = reflPieceGreen 1 m M t (-δ) from rfl,
        reflPieceGreen_of_le_one zero_lt_one le_rfl hm hmM ht_cc, reflGreen_of_le ht.2,
        reflGreen_of_lt (neg_lt_zero.mpr hδ_oo.1)]
    have hf_negd : f (-δ) < 0 := by
      rw [hf_eq (-δ) ⟨by linarith [hδ_oo.2], le_rfl⟩]
      change reflPieceGreen 1 m M (-δ) (-δ) < 0
      rw [← qBar_eq_reflPieceGreen_diag zero_lt_one.le]
      exact hδ_q
    obtain ⟨t, ht_cc, hft⟩ := intermediate_value_Icc' (by linarith [hδ_oo.2] : (-1 : ℝ) ≤ -δ)
      hf_cont.continuousOn ⟨hf_negd.le, hδ_n1.le⟩
    have ht_ne1 : t ≠ -1 := fun h ↦ by linarith [h ▸ hft]
    have ht_ned : t ≠ -δ := fun h ↦ by linarith [h ▸ hft]
    have ht_oo : t ∈ Ioo (-1 : ℝ) 1 :=
      ⟨ht_cc.1.lt_of_ne' ht_ne1, (ht_cc.2.lt_of_ne ht_ned).trans (by linarith [hδ_oo.1])⟩
    have hs_oo : -δ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hδ_oo.2], by linarith [hδ_oo.1]⟩
    have hH0_pos : 0 < H M 0 (-δ) := by
      have h0_cc : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
      have h0_eq : H M 0 (-δ) = (m / (m + M)) * G 0 (-δ) := by
        rw [show H M 0 (-δ) = reflPieceGreen 1 m M 0 (-δ) from rfl,
          reflPieceGreen_of_le_one zero_lt_one le_rfl hm hmM h0_cc]
        change G 0 (-δ) - (M / (m + M)) * G 0 (-δ) = _
        field_simp [hmM]; ring
      rw [h0_eq]
      exact mul_pos (div_pos hm_pos (by linarith)) (hG_pos 0 h0_cc (-δ) (Ioo_subset_Icc_self hs_oo))
    have hI_ne : ∫ r in (-1 : ℝ)..1, G t r * H M (truncZero r) (-δ) ≠ 0 := by
      rw [integral_reflGreen_mul_reflPieceGreen_one hm (Ioo_subset_Icc_self ht_oo)]
      exact (div_pos hH0_pos hm_pos).ne'
    exact ⟨M, ⟨hM_gt, hM_lt⟩, t, ht_oo, -δ, hs_oo, (hf_eq t ht_cc).symm.trans hft, hI_ne⟩
  have hglb := isGLB_firstOrder_fixedPoint_guarded_inf hsysG hsysH hM₀_pos
    (fun t ht s hs ↦ hG_pos t (Ioo_subset_Icc_self ht) s (Ioo_subset_Icc_self hs))
    (fun M h1 h2 t ht s hs ↦ hH_pos M h1 h2 t (Ioo_subset_Icc_self ht) s (Ioo_subset_Icc_self hs))
    hH_cont h_above
  have hM_ung : ∀ M ≤ (-2 : ℝ), M ∈ S_unguarded := by
    intro M hM_le
    have hpi4 := Real.pi_lt_four
    have hmM : m + M ≠ 0 := by dsimp [m]; linarith
    have hdet : IsUnit (pieceMatrix 1 M G).det :=
      (isUnit_det_pieceMatrix_reflGreen_iff_of_le_one zero_lt_one le_rfl hm).mpr hmM
    let s : ℝ := 1 / 2
    have hs_oo : s ∈ Ioo (-1 : ℝ) 1 := by norm_num [s]
    have hG0_pos : 0 < G 0 s := hG_pos 0 (by norm_num) s (by norm_num [s])
    have hG0_eq : G 0 s = Real.cos (Real.pi / 12) - Real.sin (Real.pi / 12) := by
      rw [show G 0 s = reflGreen 1 m 0 s from rfl, reflGreen_of_le (by norm_num [s]),
        reflGreenUpper_def, hsin_eq]
      simp only [m, s, zero_add, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring_nf
    have hGn1_eq : G (-1) s = Real.cos (Real.pi / 12) + Real.sin (Real.pi / 12) := by
      rw [show G (-1) s = reflGreen 1 m (-1) s from rfl, reflGreen_of_le (by norm_num [s]),
        reflGreenUpper_def, hsin_eq]
      have harg1 : m * (1 - |-1 + s|) = Real.pi / 12 := by
        rw [show (-1 : ℝ) + s = -(1 / 2) by norm_num [s], abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; dsimp [m]; ring
      have harg2 : m * (1 - s + -1) = -(Real.pi / 12) := by dsimp [m, s]; ring
      rw [harg1, harg2, Real.sin_neg]; ring
    have hratio : G (-1) s / G 0 s = Real.sqrt 3 := by
      let c := Real.cos (Real.pi / 12)
      let si := Real.sin (Real.pi / 12)
      have hcs_sq : (c + si) ^ 2 = 3 / 2 := by
        have hsin2 := Real.sin_two_mul (Real.pi / 12)
        rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.sin_pi_div_six] at hsin2
        have h1 := Real.cos_sq_add_sin_sq (Real.pi / 12)
        change c ^ 2 + si ^ 2 = 1 at h1
        change 1 / 2 = 2 * si * c at hsin2
        nlinarith
      have hc2_sub_s2 : c ^ 2 - si ^ 2 = Real.sqrt 3 / 2 := by
        have hcos2 := Real.cos_two_mul' (Real.pi / 12)
        rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.cos_pi_div_six] at hcos2
        change Real.sqrt 3 / 2 = c ^ 2 - si ^ 2 at hcos2
        exact hcos2.symm
      have hcs_pos : 0 < c + si := by
        have hcsub_pos : 0 < c - si := by dsimp only [c, si]; linarith [hG0_eq, hG0_pos]
        nlinarith [hcsub_pos, hc2_sub_s2, show (0 : ℝ) < Real.sqrt 3 / 2 by positivity]
      rw [hGn1_eq, hG0_eq]
      change (c + si) / (c - si) = Real.sqrt 3
      rw [div_eq_iff (by linarith : c - si ≠ 0)]
      apply mul_left_cancel₀ hcs_pos.ne'
      have heq1 : (c + si) * (c + si) = (c + si) ^ 2 := by ring
      have heq2 : (c + si) * (Real.sqrt 3 * (c - si)) = Real.sqrt 3 * (c ^ 2 - si ^ 2) := by ring
      rw [heq1, heq2, hcs_sq, hc2_sub_s2]; nlinarith [hsqrt3_sq]
    let φ : ℝ → ℝ := fun t ↦ (m + M) * reflGreenUpper 1 m t s / G 0 s
    have hφ_cont : Continuous φ := by simp only [φ, reflGreenUpper_def]; fun_prop
    have hφ_eq : ∀ t ∈ Icc (-1 : ℝ) 0, fixedPointOpZero 1 G (H M) t s = φ t := fun t ht ↦ by
      have ht_cc : t ∈ Icc (-1 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
      have hint := integral_reflGreen_mul_reflPieceGreen_one (M := M) (s := s) hm ht_cc
      have hH0_s : reflPieceGreen 1 m M 0 s = (m / (m + M)) * G 0 s := by
        rw [reflPieceGreen_of_le_one zero_lt_one le_rfl hm hmM (by norm_num)]
        change G 0 s - (M / (m + M)) * G 0 s = _; field_simp [hmM]; ring
      rw [fixedPointOpZero_def, hint, hH0_s, show G t s = reflGreenUpper 1 m t s from
        reflGreen_of_le (ht.2.trans (by norm_num [s]))]
      dsimp only [φ]; field_simp [hm_pos.ne', hmM, hG0_pos.ne']
    have hφ_0 : M < φ 0 := by
      have h0 : reflGreenUpper 1 m 0 s = G 0 s :=
        (reflGreen_of_le (by norm_num [s])).symm
      rw [show φ 0 = (m + M) * reflGreenUpper 1 m 0 s / G 0 s from rfl, h0,
        mul_div_cancel_right₀ _ hG0_pos.ne']
      linarith
    have hφ_n1 : φ (-1) < M := by
      have hn1 : reflGreenUpper 1 m (-1) s = G (-1) s :=
        (reflGreen_of_le (by norm_num [s])).symm
      rw [show φ (-1) = (m + M) * reflGreenUpper 1 m (-1) s / G 0 s from rfl, hn1,
        mul_div_assoc, hratio]
      have h2sq : 3 < 2 * Real.sqrt 3 := by nlinarith [hsqrt3_sq, hsqrt3_gt1]
      have hm_lt_23 : m < 2 / 3 := by dsimp [m]; linarith
      have hprod_lt : m * Real.sqrt 3 < (2 / 3) * Real.sqrt 3 :=
        mul_lt_mul_of_pos_right hm_lt_23 (by positivity)
      nlinarith
    obtain ⟨t, ht_cc, hφt⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0)
      hφ_cont.continuousOn ⟨hφ_n1.le, hφ_0.le⟩
    have ht_oo : t ∈ Ioo (-1 : ℝ) 1 :=
      ⟨ht_cc.1.lt_of_ne' (fun h ↦ by linarith [h ▸ hφt]),
        (ht_cc.2.lt_of_ne (fun h ↦ by linarith [h ▸ hφt])).trans (by norm_num)⟩
    refine ⟨hdet, t, ht_oo, s, hs_oo, ?_⟩
    rw [hφ_eq t ht_cc, hφt]
  refine ⟨fun M hM ↦ hH_pos M hM.1 hM.2, hglb, hM_ung, ?_, ?_, ?_⟩
  · rintro ⟨b, hb⟩
    have hmem := hM_ung (min b (-2) - 1) (by linarith [min_le_right b (-2)])
    linarith [hb hmem, min_le_left b (-2)]
  · rintro ⟨_, t, ht, s, hs, hfix⟩
    exact hglb.2 ⟨hM₀_pos, t, ht, s, hs, hfix⟩
  · intro hglb_u
    linarith [hglb_u.1 (hM_ung (-2) le_rfl)]

end

end Papers.arxiv_2501_11652
