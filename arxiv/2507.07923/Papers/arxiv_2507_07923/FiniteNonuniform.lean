module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabhat Tamrakar, Bismark Bimpong, S. K.
   Katiyar, Sayandip Pandit, Mrinal Kanti Roychowdhury, "Optimal Sets and Quantization Errors
   under Geometric Constraints for Discrete Distributions", arXiv:2507.07923v2,
   https://arxiv.org/abs/2507.07923v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2507_07923.Basic
public import Papers.arxiv_2507_07923.FiniteTriangle
public import Papers.arxiv_2507_07923.FiniteTriangleOpt
public import Papers.arxiv_2507_07923.FiniteDistributions

/-!
# Nonuniform 7-Point Constrained Quantization (`arXiv:2507.07923v2`, `§4`)

This module formalizes Section 4 of Prabhat Tamrakar, Bismark Bimpong,
S. K. Katiyar, Sayandip Pandit, and Mrinal Kanti Roychowdhury, *"Optimal Sets and Quantization
Errors under Geometric Constraints for Discrete Distributions"* (`arXiv:2507.07923v2`) for the
nonuniform 7-point distribution on `{-3, -2, -1, 0, 1, 2, 3}`, using the kernel-verified DP engine
in `Papers.arxiv_2507_07923.FiniteDistributions`.

## Main declarations

- **Nonuniform 7-point distribution (`§4`)**:
  `Papers.arxiv_2507_07923.nonuniformWeights`,
  `Papers.arxiv_2507_07923.nonuniformMeasure`,
  `Papers.arxiv_2507_07923.nonuniformSemicircle_error_one`,
  `Papers.arxiv_2507_07923.nonuniformSemicircle_opt_one`,
  `Papers.arxiv_2507_07923.nonuniformSemicircle_error_two`,
  `Papers.arxiv_2507_07923.nonuniformSemicircle_opt_two`,
  `Papers.arxiv_2507_07923.nonuniformSemicircle_not_opt_ge3`,
  `Papers.arxiv_2507_07923.nonuniform_hanti`,
  `Papers.arxiv_2507_07923.nonuniformTri_opt_iff`,
  `Papers.arxiv_2507_07923.nonuniformTri_error_one`..
    `Papers.arxiv_2507_07923.nonuniformTri_error_seven`,
  `Papers.arxiv_2507_07923.nonuniformTri_opt_one`,
  `Papers.arxiv_2507_07923.nonuniformTri_opt_two`,
  `Papers.arxiv_2507_07923.nonuniformTri_opt_three`,
  `Papers.arxiv_2507_07923.nonuniformTri_opt_four`,
  `Papers.arxiv_2507_07923.nonuniformTri_card_five`,
  `Papers.arxiv_2507_07923.nonuniformTri_opt_five`,
  `Papers.arxiv_2507_07923.nonuniformTri_card_six`,
  `Papers.arxiv_2507_07923.nonuniformTri_opt_six`,
  `Papers.arxiv_2507_07923.nonuniformTri_opt_seven`,
  `Papers.arxiv_2507_07923.nonuniformTri_errata_counterexamples`,
  `Papers.arxiv_2507_07923.nonuniformTri_not_opt_ge8`.

## Source correspondence

- `Pbt.tex` (Section 4):
  - `§4.1` Semicircular arc: Propositions 4.1.1, 4.1.2, and `n ≥ 3`
    non-existence (`nonuniformSemicircle_*`).
  - `§4.2` Equilateral triangle: Proposition 4.2.1(1)–(7) and `n ≥ 8` non-existence
    (`nonuniformTri_*`).

## Formalization Notes

In `arXiv:2507.07923v2` (`§4.2`), Proposition 4.2.1(2)–(7) miscomputes the nonuniform triangle
quantization errors, counts, and optimal sets; exact repaired values and explicit disproofs are
formalized in `nonuniformTri_error_two`–`nonuniformTri_opt_seven` and
`nonuniformTri_errata_counterexamples`.
-/

@[expose] public section

namespace Papers.arxiv_2507_07923

section

/-- Nonuniform probability weights `1 / 2^{4+j}` (`j ∈ {-3..2}`) and `1 / 2^6` (`j = 3`). -/
def nonuniformWeights : Fin 7 → ℚ :=
  fun i ↦ if i.1 < 6 then (1 / 2) ^ (i.1 + 1) else 1 / 64

/-- Definitional equation for `nonuniformWeights`. -/
theorem nonuniformWeights_def :
    nonuniformWeights = fun i ↦ if i.1 < 6 then (1 / 2) ^ (i.1 + 1) else 1 / 64 :=
  rfl

@[simp, grind =]
theorem nonuniformWeights_apply (i : Fin 7) :
    nonuniformWeights i = if i.1 < 6 then (1 / 2) ^ (i.1 + 1) else 1 / 64 :=
  rfl

/-- Strict positivity of `nonuniformWeights`. -/
theorem nonuniformWeights_pos : ∀ i : Fin 7, 0 < nonuniformWeights i := by
  intro i
  fin_cases i <;> norm_num

/-- Total mass `1` of `nonuniformWeights`. -/
theorem nonuniformWeights_sum : ∑ i : Fin 7, nonuniformWeights i = 1 := by
  rw [Fin.sum_univ_seven]
  norm_num

end

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Section 4: Nonuniform 7-point distribution on `{-3..3}` -/

/-- Nonuniform discrete probability measure on `{-3, -2, -1, 0, 1, 2, 3}` embedded in `ℝ²`. -/
def nonuniformMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  sevenPointMeasure nonuniformWeights

/-- Definitional equation for `nonuniformMeasure`. -/
theorem nonuniformMeasure_def : nonuniformMeasure = sevenPointMeasure nonuniformWeights :=
  rfl

/-- `nonuniformMeasure` is a probability measure. -/
theorem isProbabilityMeasure_nonuniformMeasure : IsProbabilityMeasure nonuniformMeasure := by
  rw [nonuniformMeasure_def]
  exact isProbabilityMeasure_sevenPointMeasure
    nonuniformWeights nonuniformWeights_pos nonuniformWeights_sum

private def nuWZ : Fin 7 → ℤ := fun i ↦ if i.1 < 6 then 2 ^ (5 - i.1) else 1

private theorem nuReady : DPReady nuWZ 64 53329920 208320 :=
  dpReady_of_b (by decide)

private def nuTab1 : DPTable where
  f0 := (134571465, [[(false, -419895)]])
  t0 := (1102009545, [[(true, -419895)]])
  f1 := (121652370, [[(false, -214830)]])
  t1 := (369136530, [[(true, -214830)]])
  f2 := (105396900, [[(false, -13020)]])
  t2 := (112896420, [[(true, -13020)]])
  f3 := (29972040, [[(true, 182280)]])
  t3 := (29972040, [[(true, 182280)]])
  f4 := (6197520, [[(true, 364560)]])
  t4 := (6197520, [[(true, 364560)]])
  f5 := (729120, [[(true, 520800)]])
  t5 := (729120, [[(true, 520800)]])
  f6 := (0, [[(true, 624960)]])
  t6 := (0, [[(true, 624960)]])
  f7 := (dpDead, [])
  t7 := (dpDead, [])

private def nuTab2 : DPTable where
  f0 := (66160200, [[(false, -505920), (true, 182280)]])
  t0 := (1085056420, [[(true, -555520), (true, -13020)]])
  f1 := (61081160, [[(false, -347200), (true, 182280)]])
  t1 := (361061960, [[(true, -347200), (true, 182280)]])
  f2 := (49250320, [[(false, -138880), (true, 364560)]])
  t2 := (109246480, [[(true, -138880), (true, 364560)]])
  f3 := (28505120, [[(true, 69440), (true, 520800)]])
  t3 := (28505120, [[(true, 69440), (true, 520800)]])
  f4 := (5728800, [[(true, 208320), (true, 520800)]])
  t4 := (5728800, [[(true, 208320), (true, 520800)]])
  f5 := (624960, [[(true, 416640), (true, 624960)]])
  t5 := (624960, [[(true, 416640), (true, 624960)]])
  f6 := (dpDead, [])
  t6 := (dpDead, [])
  f7 := (dpDead, [])
  t7 := (dpDead, [])

private def nuTab3 : DPTable where
  f0 := (61081160, [[(false, -624960), (false, -347200), (true, 182280)]])
  t0 := (1081015880, [[(true, -624960), (true, -347200), (true, 182280)]])
  f1 := (59249680, [[(false, -416640), (false, -138880), (true, 364560)]])
  t1 := (359230480, [[(true, -416640), (true, -138880), (true, 364560)]])
  f2 := (48503840, [[(false, -208320), (true, 69440), (true, 520800)]])
  t2 := (108500000, [[(true, -208320), (true, 69440), (true, 520800)]])
  f3 := (28227360,
        [[(false, 0), (true, 208320), (true, 520800)],
         [(true, 0), (true, 208320), (true, 520800)]])
  t3 := (28227360, [[(true, 0), (true, 208320), (true, 520800)]])
  f4 := (5624640, [[(true, 208320), (true, 416640), (true, 624960)]])
  t4 := (5624640, [[(true, 208320), (true, 416640), (true, 624960)]])
  f5 := (dpDead, [])
  t5 := (dpDead, [])
  f6 := (dpDead, [])
  t6 := (dpDead, [])
  f7 := (dpDead, [])
  t7 := (dpDead, [])

private def nuTab4 : DPTable where
  f0 := (59249680, [[(false, -624960), (false, -416640), (false, -138880), (true, 364560)]])
  t0 := (1079184400, [[(true, -624960), (true, -416640), (true, -138880), (true, 364560)]])
  f1 := (58503200, [[(false, -416640), (false, -208320), (true, 69440), (true, 520800)]])
  t1 := (358484000, [[(true, -416640), (true, -208320), (true, 69440), (true, 520800)]])
  f2 := (48226080,
        [[(false, -208320), (false, 0), (true, 208320), (true, 520800)],
         [(false, -208320), (true, 0), (true, 208320), (true, 520800)]])
  t2 := (108222240, [[(true, -208320), (true, 0), (true, 208320), (true, 520800)]])
  f3 := (28123200,
        [[(false, 0), (true, 208320), (true, 416640), (true, 624960)],
         [(true, 0), (true, 208320), (true, 416640), (true, 624960)]])
  t3 := (28123200, [[(true, 0), (true, 208320), (true, 416640), (true, 624960)]])
  f4 := (dpDead, [])
  t4 := (dpDead, [])
  f5 := (dpDead, [])
  t5 := (dpDead, [])
  f6 := (dpDead, [])
  t6 := (dpDead, [])
  f7 := (dpDead, [])
  t7 := (dpDead, [])

private def nuTab5 : DPTable where
  f0 := (58503200,
        [[(false, -624960), (false, -416640), (false, -208320), (true, 69440), (true, 520800)]])
  t0 := (1078437920,
        [[(true, -624960), (true, -416640), (true, -208320), (true, 69440), (true, 520800)]])
  f1 := (58225440,
        [[(false, -416640), (false, -208320), (false, 0), (true, 208320), (true, 520800)],
         [(false, -416640), (false, -208320), (true, 0), (true, 208320), (true, 520800)]])
  t1 := (358206240,
        [[(true, -416640), (true, -208320), (true, 0), (true, 208320), (true, 520800)]])
  f2 := (48121920,
        [[(false, -208320), (false, 0), (true, 208320), (true, 416640), (true, 624960)],
         [(false, -208320), (true, 0), (true, 208320), (true, 416640), (true, 624960)]])
  t2 := (108118080,
        [[(true, -208320), (true, 0), (true, 208320), (true, 416640), (true, 624960)]])
  f3 := (dpDead, [])
  t3 := (dpDead, [])
  f4 := (dpDead, [])
  t4 := (dpDead, [])
  f5 := (dpDead, [])
  t5 := (dpDead, [])
  f6 := (dpDead, [])
  t6 := (dpDead, [])
  f7 := (dpDead, [])
  t7 := (dpDead, [])

private def nuTab6 : DPTable where
  f0 := (58225440,
        [[(false, -624960), (false, -416640), (false, -208320),
          (false, 0), (true, 208320), (true, 520800)],
         [(false, -624960), (false, -416640), (false, -208320),
          (true, 0), (true, 208320), (true, 520800)]])
  t0 := (1078160160,
        [[(true, -624960), (true, -416640), (true, -208320),
          (true, 0), (true, 208320), (true, 520800)]])
  f1 := (58121280,
        [[(false, -416640), (false, -208320), (false, 0),
          (true, 208320), (true, 416640), (true, 624960)],
         [(false, -416640), (false, -208320), (true, 0),
          (true, 208320), (true, 416640), (true, 624960)]])
  t1 := (358102080,
        [[(true, -416640), (true, -208320), (true, 0),
          (true, 208320), (true, 416640), (true, 624960)]])
  f2 := (dpDead, [])
  t2 := (dpDead, [])
  f3 := (dpDead, [])
  t3 := (dpDead, [])
  f4 := (dpDead, [])
  t4 := (dpDead, [])
  f5 := (dpDead, [])
  t5 := (dpDead, [])
  f6 := (dpDead, [])
  t6 := (dpDead, [])
  f7 := (dpDead, [])
  t7 := (dpDead, [])

private theorem nu_step1 :
    dpStep (mkErrZ nuWZ 64 53329920) (mkMeanZ nuWZ 208320) dpInit = nuTab1 := by
  decide

private theorem nu_step2 :
    dpStep (mkErrZ nuWZ 64 53329920) (mkMeanZ nuWZ 208320) nuTab1 = nuTab2 := by
  decide

private theorem nu_step3 :
    dpStep (mkErrZ nuWZ 64 53329920) (mkMeanZ nuWZ 208320) nuTab2 = nuTab3 := by
  decide

private theorem nu_step4 :
    dpStep (mkErrZ nuWZ 64 53329920) (mkMeanZ nuWZ 208320) nuTab3 = nuTab4 := by
  decide

private theorem nu_step5 :
    dpStep (mkErrZ nuWZ 64 53329920) (mkMeanZ nuWZ 208320) nuTab4 = nuTab5 := by
  decide

private theorem nu_step6 :
    dpStep (mkErrZ nuWZ 64 53329920) (mkMeanZ nuWZ 208320) nuTab5 = nuTab6 := by
  decide

private theorem nu_run1 : dpRun (mkErrZ nuWZ 64 53329920) (mkMeanZ nuWZ 208320) 1 = nuTab1 := by
  rw [dpRun_succ, dpRun_zero, nu_step1]

private theorem nu_run2 : dpRun (mkErrZ nuWZ 64 53329920) (mkMeanZ nuWZ 208320) 2 = nuTab2 := by
  rw [dpRun_succ, nu_run1, nu_step2]

private theorem nu_run3 : dpRun (mkErrZ nuWZ 64 53329920) (mkMeanZ nuWZ 208320) 3 = nuTab3 := by
  rw [dpRun_succ, nu_run2, nu_step3]

private theorem nu_run4 : dpRun (mkErrZ nuWZ 64 53329920) (mkMeanZ nuWZ 208320) 4 = nuTab4 := by
  rw [dpRun_succ, nu_run3, nu_step4]

private theorem nu_run5 : dpRun (mkErrZ nuWZ 64 53329920) (mkMeanZ nuWZ 208320) 5 = nuTab5 := by
  rw [dpRun_succ, nu_run4, nu_step5]

private theorem nu_run6 : dpRun (mkErrZ nuWZ 64 53329920) (mkMeanZ nuWZ 208320) 6 = nuTab6 := by
  rw [dpRun_succ, nu_run5, nu_step6]

private theorem nonuniform_hw (i : Fin 7) : nonuniformWeights i = (nuWZ i : ℚ) / (64 : ℕ) := by
  fin_cases i <;> simp [nonuniformWeights_apply, nuWZ] <;> norm_num

private theorem nonuniform_moment1Q : moment1Q nonuniformWeights = -129 / 64 := by
  rw [moment1Q_def, Fin.sum_univ_seven]
  norm_num [sevenPointXQ_def, nonuniformWeights_apply]

private theorem nonuniform_moment2Q : moment2Q nonuniformWeights = 375 / 64 := by
  rw [moment2Q_def, Fin.sum_univ_seven]
  norm_num [sevenPointXQ_def, nonuniformWeights_apply]

private theorem nonuniform_posMomentQ : posMomentQ nonuniformWeights = 7 / 64 := by
  rw [posMomentQ_def, Finset.sum_filter, Fin.sum_univ_seven]
  norm_num [sevenPointXQ_def, nonuniformWeights_apply]

private theorem nonuniform_negMomentQ : negMomentQ nonuniformWeights = 17 / 8 := by
  rw [negMomentQ_def, Finset.sum_filter, Fin.sum_univ_seven]
  norm_num [sevenPointXQ_def, nonuniformWeights_apply]

private theorem nonuniformSemicircle_singleton_err {b : EuclideanSpace ℝ (Fin 2)}
    (hb : b ∈ semicircleSet 0 3) :
    distortionError nonuniformMeasure ({b} : Finset (EuclideanSpace ℝ (Fin 2))) =
      (951 + 258 * b.ofLp 0) / 64 := by
  rw [nonuniformMeasure_def, distortionError_sevenPointMeasure_semicircle_singleton
    nonuniformWeights nonuniformWeights_pos nonuniformWeights_sum hb,
    nonuniform_moment1Q, nonuniform_moment2Q]
  norm_num
  ring

/-- First constrained quantization error `Q_1(nonuniformMeasure; semicircleSet 0 3) = 177 / 64`. -/
theorem nonuniformSemicircle_error_one :
    constrainedQuantizationError nonuniformMeasure (semicircleSet 0 3) 1 = 177 / 64 := by
  have ha0 : mkPlane (-3) 0 ∈ semicircleSet 0 3 := by rw [mem_semicircleSet_iff]; simp
  refine le_antisymm ?_ ?_
  · refine (constrainedQuantizationError_le (β := {mkPlane (-3) 0})
      (by simp [ha0]) (by simp) le_rfl).trans_eq ?_
    rw [nonuniformSemicircle_singleton_err ha0]
    norm_num
  · refine le_constrainedQuantizationError ⟨mkPlane (-3) 0, ha0⟩ le_rfl fun β hsub h1 hle ↦ ?_
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 (by omega : β.card = 1)
    have hb := hsub (Finset.mem_singleton_self b)
    have hbd : -3 ≤ b.ofLp 0 := by
      rw [mem_semicircleSet_iff] at hb
      nlinarith [hb.1, sq_nonneg (b.ofLp 1), sq_nonneg (b.ofLp 0 + 3)]
    rw [nonuniformSemicircle_singleton_err hb]
    linarith

/-- Unique constrained optimal `1`-point set `{(-3, 0)}` for `nonuniformMeasure` on
`semicircleSet 0 3`. -/
theorem nonuniformSemicircle_opt_one (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet nonuniformMeasure (semicircleSet 0 3) 1 β ↔
      β = {mkPlane (-3) 0} := by
  have := isProbabilityMeasure_nonuniformMeasure
  have ha0 : mkPlane (-3) 0 ∈ semicircleSet 0 3 := by rw [mem_semicircleSet_iff]; simp
  constructor
  · rintro ⟨hsub, _, hcard, hdist, _⟩
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hcard
    have hb := hsub (Finset.mem_singleton_self b)
    rw [nonuniformSemicircle_singleton_err hb, nonuniformSemicircle_error_one] at hdist
    exact congrArg singleton (mem_semicircleSet_inj_ofLp_zero hb ha0 (by simp; linarith))
  · rintro rfl
    refine isConstrainedOptimalSet_singleton ha0 ?_
    rw [nonuniformSemicircle_singleton_err ha0, nonuniformSemicircle_error_one]
    norm_num

/-- Second constrained quantization error `Q_2(nonuniformMeasure; semicircleSet 0 3) = 93 / 64`. -/
theorem nonuniformSemicircle_error_two :
    constrainedQuantizationError nonuniformMeasure (semicircleSet 0 3) 2 = 93 / 64 := by
  rw [nonuniformMeasure_def, constrainedQuantizationError_sevenPointMeasure_semicircle_two
    nonuniformWeights nonuniformWeights_pos nonuniformWeights_sum
    (by rw [nonuniform_posMomentQ]; norm_num) (by rw [nonuniform_negMomentQ]; norm_num),
    nonuniform_moment2Q, nonuniform_posMomentQ, nonuniform_negMomentQ]
  norm_num

/-- Unique constrained optimal `2`-point set `{(-3, 0), (3, 0)}` for `nonuniformMeasure` on
`semicircleSet 0 3`. -/
theorem nonuniformSemicircle_opt_two (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet nonuniformMeasure (semicircleSet 0 3) 2 β ↔
      β = {mkPlane (-3) 0, mkPlane 3 0} := by
  rw [nonuniformMeasure_def]
  exact isConstrainedOptimalSet_sevenPointMeasure_semicircle_two
    nonuniformWeights nonuniformWeights_pos nonuniformWeights_sum
    (by rw [nonuniform_posMomentQ]; norm_num) (by rw [nonuniform_negMomentQ]; norm_num) β

/-- Non-existence of constrained optimal `n`-point sets for `nonuniformMeasure` on
`semicircleSet 0 3` when `n ≥ 3`. -/
theorem nonuniformSemicircle_not_opt_ge3 {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ β : Finset (EuclideanSpace ℝ (Fin 2)),
      IsConstrainedOptimalSet nonuniformMeasure (semicircleSet 0 3) n β := by
  rw [nonuniformMeasure_def]
  exact not_exists_isConstrainedOptimalSet_sevenPointMeasure_semicircle_ge3 nonuniformWeights hn

private theorem nonuniform_dp1 :
    (dpRun (mkErrZ nuWZ 64 53329920) (mkMeanZ nuWZ 208320) 1).f0 =
      (134571465, [[(false, -419895)]]) := by
  rw [nu_run1]; rfl

private theorem nonuniform_dp2 :
    (dpRun (mkErrZ nuWZ 64 53329920) (mkMeanZ nuWZ 208320) 2).f0 =
      (66160200, [[(false, -505920), (true, 182280)]]) := by
  rw [nu_run2]; rfl

private theorem nonuniform_dp3 :
    (dpRun (mkErrZ nuWZ 64 53329920) (mkMeanZ nuWZ 208320) 3).f0 =
      (61081160, [[(false, -624960), (false, -347200), (true, 182280)]]) := by
  rw [nu_run3]; rfl

private theorem nonuniform_dp4 :
    (dpRun (mkErrZ nuWZ 64 53329920) (mkMeanZ nuWZ 208320) 4).f0 =
      (59249680, [[(false, -624960), (false, -416640), (false, -138880), (true, 364560)]]) := by
  rw [nu_run4]; rfl

private theorem nonuniform_dp5 :
    (dpRun (mkErrZ nuWZ 64 53329920) (mkMeanZ nuWZ 208320) 5).f0 =
      (58503200,
        [[(false, -624960), (false, -416640), (false, -208320),
          (true, 69440), (true, 520800)]]) := by
  rw [nu_run5]; rfl

private theorem nonuniform_dp6 :
    (dpRun (mkErrZ nuWZ 64 53329920) (mkMeanZ nuWZ 208320) 6).f0 =
      (58225440,
        [[(false, -624960), (false, -416640), (false, -208320),
          (false, 0), (true, 208320), (true, 520800)],
         [(false, -624960), (false, -416640), (false, -208320),
          (true, 0), (true, 208320), (true, 520800)]]) := by
  rw [nu_run6]; rfl

private theorem nonuniform_dp7 :
    (dpRun (mkErrZ nuWZ 64 53329920) (mkMeanZ nuWZ 208320) 7).f0 =
      (58121280,
        [[(false, -624960), (false, -416640), (false, -208320),
          (false, 0), (true, 208320), (true, 416640), (true, 624960)],
         [(false, -624960), (false, -416640), (false, -208320),
          (true, 0), (true, 208320), (true, 416640), (true, 624960)]]) := by
  rw [dpRun_succ, nu_run6]
  decide

/-- Strict decrease of `triMinErrQ nonuniformWeights` for `2 ≤ k ≤ 7`. -/
theorem nonuniform_hanti :
    ∀ k ∈ Finset.Icc 2 7,
      triMinErrQ nonuniformWeights k < triMinErrQ nonuniformWeights (k - 1) :=
  triMinErrQ_strictAnti_of_dp nuReady nonuniform_hw nonuniform_dp1 nonuniform_dp2 nonuniform_dp3
    nonuniform_dp4 nonuniform_dp5 nonuniform_dp6 nonuniform_dp7 (lt_dpDead_of_lt (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Equivalence between `IsConstrainedOptimalSet nonuniformMeasure triSet3 n` and membership in
`triOptimalSets nonuniformWeights n` for `1 ≤ n ≤ 7`. -/
theorem nonuniformTri_opt_iff {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7)
    (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet nonuniformMeasure triSet3 n β ↔
      β ∈ triOptimalSets nonuniformWeights n := by
  rw [nonuniformMeasure_def]
  exact isConstrainedOptimalSet_triSet3_iff
    nonuniformWeights nonuniformWeights_pos nonuniformWeights_sum hn1 hn7
    (fun k hk ↦ nonuniform_hanti k
      (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hk).1, (Finset.mem_Icc.1 hk).2.trans hn7⟩)) β

private theorem ncard_nonuniformTri_opt {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7) :
    {β : Finset (EuclideanSpace ℝ (Fin 2)) |
      IsConstrainedOptimalSet nonuniformMeasure triSet3 n β}.ncard =
      (triOptimalSets nonuniformWeights n).card := by
  have heq : {β : Finset (EuclideanSpace ℝ (Fin 2)) |
      IsConstrainedOptimalSet nonuniformMeasure triSet3 n β} =
      (triOptimalSets nonuniformWeights n : Set (Finset (EuclideanSpace ℝ (Fin 2)))) := by
    ext β; exact nonuniformTri_opt_iff hn1 hn7 β
  rw [heq, Set.ncard_coe_finset]

/-- First constrained quantization error `Q_1(nonuniformMeasure; triSet3) = 41343 / 16384`. -/
theorem nonuniformTri_error_one :
    constrainedQuantizationError nonuniformMeasure triSet3 1 = 41343 / 16384 :=
  triError_eq_of_dp nuReady nonuniform_hw nonuniformWeights_pos
    le_rfl (by omega) nonuniform_dp1 (lt_dpDead_of_lt (by norm_num)) (by simp) (by norm_num)

/-- Unique constrained optimal `1`-point set `{(-705/256, 63√3/256)}` for `nonuniformMeasure` on
`triSet3`. -/
theorem nonuniformTri_opt_one (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet nonuniformMeasure triSet3 1 β ↔
      β = {mkPlane (-705 / 256) (63 * Real.sqrt 3 / 256)} := by
  rw [nonuniformMeasure_def, isConstrainedOptimalSet_triSet3_of_dp nuReady nonuniform_hw
    nonuniformWeights_pos nonuniformWeights_sum le_rfl (by omega) nonuniform_hanti
    nonuniform_dp1 (lt_dpDead_of_lt (by norm_num)) (by simp) (by decide)]
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Finset.mem_singleton, Bool.false_eq_true, ↓reduceIte]
  norm_num; ring_nf

/-- Second constrained quantization error `Q_2(nonuniformMeasure; triSet3) = 17785 / 14336`. -/
theorem nonuniformTri_error_two :
    constrainedQuantizationError nonuniformMeasure triSet3 2 = 17785 / 14336 :=
  triError_eq_of_dp nuReady nonuniform_hw nonuniformWeights_pos
    (by omega) (by omega) nonuniform_dp2 (lt_dpDead_of_lt (by norm_num)) (by simp) (by norm_num)

/-- Unique constrained optimal `2`-point set for `nonuniformMeasure` on `triSet3`. -/
theorem nonuniformTri_opt_two (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet nonuniformMeasure triSet3 2 β ↔
      β = {mkPlane (-20 / 7) (Real.sqrt 3 / 7), mkPlane (79 / 32) (17 * Real.sqrt 3 / 32)} := by
  rw [nonuniformMeasure_def, isConstrainedOptimalSet_triSet3_of_dp nuReady nonuniform_hw
    nonuniformWeights_pos nonuniformWeights_sum (by omega) (by omega) nonuniform_hanti
    nonuniform_dp2 (lt_dpDead_of_lt (by norm_num)) (by simp) (by decide)]
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Finset.mem_singleton, Bool.false_eq_true, ↓reduceIte]
  norm_num; ring_nf

/-- Third constrained quantization error `Q_3(nonuniformMeasure; triSet3) = 7037 / 6144`. -/
theorem nonuniformTri_error_three :
    constrainedQuantizationError nonuniformMeasure triSet3 3 = 7037 / 6144 :=
  triError_eq_of_dp nuReady nonuniform_hw nonuniformWeights_pos
    (by omega) (by omega) nonuniform_dp3 (lt_dpDead_of_lt (by norm_num)) (by simp) (by norm_num)

/-- Unique constrained optimal `3`-point set for `nonuniformMeasure` on `triSet3`. -/
theorem nonuniformTri_opt_three (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet nonuniformMeasure triSet3 3 β ↔
      β = {mkPlane (-3) 0, mkPlane (-8 / 3) (Real.sqrt 3 / 3),
           mkPlane (79 / 32) (17 * Real.sqrt 3 / 32)} := by
  rw [nonuniformMeasure_def, isConstrainedOptimalSet_triSet3_of_dp nuReady nonuniform_hw
    nonuniformWeights_pos nonuniformWeights_sum (by omega) (by omega) nonuniform_hanti
    nonuniform_dp3 (lt_dpDead_of_lt (by norm_num)) (by simp) (by decide)]
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Finset.mem_singleton, Bool.false_eq_true, ↓reduceIte]
  norm_num; ring_nf

/-- Fourth constrained quantization error `Q_4(nonuniformMeasure; triSet3) = 3413 / 3072`. -/
theorem nonuniformTri_error_four :
    constrainedQuantizationError nonuniformMeasure triSet3 4 = 3413 / 3072 :=
  triError_eq_of_dp nuReady nonuniform_hw nonuniformWeights_pos
    (by omega) (by omega) nonuniform_dp4 (lt_dpDead_of_lt (by norm_num)) (by simp) (by norm_num)

/-- Unique constrained optimal `4`-point set for `nonuniformMeasure` on `triSet3`. -/
theorem nonuniformTri_opt_four (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet nonuniformMeasure triSet3 4 β ↔
      β = {mkPlane (-3) 0, mkPlane (-11 / 4) (Real.sqrt 3 / 4),
           mkPlane (-29 / 12) (7 * Real.sqrt 3 / 12),
           mkPlane (43 / 16) (5 * Real.sqrt 3 / 16)} := by
  rw [nonuniformMeasure_def, isConstrainedOptimalSet_triSet3_of_dp nuReady nonuniform_hw
    nonuniformWeights_pos nonuniformWeights_sum (by omega) (by omega) nonuniform_hanti
    nonuniform_dp4 (lt_dpDead_of_lt (by norm_num)) (by simp) (by decide)]
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Finset.mem_singleton, Bool.false_eq_true, ↓reduceIte]
  norm_num; ring_nf

/-- Fifth constrained quantization error `Q_5(nonuniformMeasure; triSet3) = 1685 / 1536`. -/
theorem nonuniformTri_error_five :
    constrainedQuantizationError nonuniformMeasure triSet3 5 = 1685 / 1536 :=
  triError_eq_of_dp nuReady nonuniform_hw nonuniformWeights_pos
    (by omega) (by omega) nonuniform_dp5 (lt_dpDead_of_lt (by norm_num)) (by simp) (by norm_num)

/-- Exact count `1` (and disproof of `8`) of constrained optimal `5`-point sets for
`nonuniformMeasure` on `triSet3`. -/
theorem nonuniformTri_card_five :
    {β : Finset (EuclideanSpace ℝ (Fin 2)) |
      IsConstrainedOptimalSet nonuniformMeasure triSet3 5 β}.ncard = 1 ∧
    {β : Finset (EuclideanSpace ℝ (Fin 2)) |
      IsConstrainedOptimalSet nonuniformMeasure triSet3 5 β}.ncard ≠ 8 := by
  rw [ncard_nonuniformTri_opt (by omega) (by omega)]
  have hc := (triOptimalSets_eq_of_dp nuReady nonuniform_hw nonuniformWeights_pos
    (by omega) nonuniform_dp5 (lt_dpDead_of_lt (by norm_num)) (by simp) (by decide)).2
  exact ⟨hc, by rw [hc]; decide⟩

/-- Unique constrained optimal `5`-point set for `nonuniformMeasure` on `triSet3`. -/
theorem nonuniformTri_opt_five (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet nonuniformMeasure triSet3 5 β ↔
      β = {mkPlane (-3) 0, mkPlane (-11 / 4) (Real.sqrt 3 / 4),
           mkPlane (-5 / 2) (Real.sqrt 3 / 2), mkPlane (7 / 3) (2 * Real.sqrt 3 / 3),
           mkPlane (23 / 8) (Real.sqrt 3 / 8)} := by
  rw [nonuniformMeasure_def, isConstrainedOptimalSet_triSet3_of_dp nuReady nonuniform_hw
    nonuniformWeights_pos nonuniformWeights_sum (by omega) (by omega) nonuniform_hanti
    nonuniform_dp5 (lt_dpDead_of_lt (by norm_num)) (by simp) (by decide)]
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Finset.mem_singleton, Bool.false_eq_true, ↓reduceIte]
  norm_num; ring_nf

/-- Sixth constrained quantization error `Q_6(nonuniformMeasure; triSet3) = 559 / 512`. -/
theorem nonuniformTri_error_six :
    constrainedQuantizationError nonuniformMeasure triSet3 6 = 559 / 512 :=
  triError_eq_of_dp nuReady nonuniform_hw nonuniformWeights_pos
    (by omega) (by omega) nonuniform_dp6 (lt_dpDead_of_lt (by norm_num)) (by simp) (by norm_num)

/-- Exact count `2` (and disproof of `6`) of constrained optimal `6`-point sets for
`nonuniformMeasure` on `triSet3`. -/
theorem nonuniformTri_card_six :
    {β : Finset (EuclideanSpace ℝ (Fin 2)) |
      IsConstrainedOptimalSet nonuniformMeasure triSet3 6 β}.ncard = 2 ∧
    {β : Finset (EuclideanSpace ℝ (Fin 2)) |
      IsConstrainedOptimalSet nonuniformMeasure triSet3 6 β}.ncard ≠ 6 := by
  rw [ncard_nonuniformTri_opt (by omega) (by omega)]
  have hc := (triOptimalSets_eq_of_dp nuReady nonuniform_hw nonuniformWeights_pos
    (by omega) nonuniform_dp6 (lt_dpDead_of_lt (by norm_num)) (by simp) (by decide)).2
  exact ⟨hc, by rw [hc]; decide⟩

/-- Constrained optimal `6`-point sets for `nonuniformMeasure` on `triSet3`. -/
theorem nonuniformTri_opt_six (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet nonuniformMeasure triSet3 6 β ↔
      β = {mkPlane (-3) 0, mkPlane (-11 / 4) (Real.sqrt 3 / 4),
           mkPlane (-5 / 2) (Real.sqrt 3 / 2), mkPlane (-9 / 4) (3 * Real.sqrt 3 / 4),
           mkPlane (5 / 2) (Real.sqrt 3 / 2), mkPlane (23 / 8) (Real.sqrt 3 / 8)} ∨
        β = {mkPlane (-3) 0, mkPlane (-11 / 4) (Real.sqrt 3 / 4),
             mkPlane (-5 / 2) (Real.sqrt 3 / 2), mkPlane (9 / 4) (3 * Real.sqrt 3 / 4),
             mkPlane (5 / 2) (Real.sqrt 3 / 2), mkPlane (23 / 8) (Real.sqrt 3 / 8)} := by
  rw [nonuniformMeasure_def, isConstrainedOptimalSet_triSet3_of_dp nuReady nonuniform_hw
    nonuniformWeights_pos nonuniformWeights_sum (by omega) (by omega) nonuniform_hanti
    nonuniform_dp6 (lt_dpDead_of_lt (by norm_num)) (by simp) (by decide)]
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Finset.mem_insert, Finset.mem_singleton, Bool.false_eq_true, ↓reduceIte]
  norm_num; ring_nf

/-- Seventh constrained quantization error `Q_7(nonuniformMeasure; triSet3) = 279 / 256`. -/
theorem nonuniformTri_error_seven :
    constrainedQuantizationError nonuniformMeasure triSet3 7 = 279 / 256 :=
  triError_eq_of_dp nuReady nonuniform_hw nonuniformWeights_pos
    (by omega) (by omega) nonuniform_dp7 (lt_dpDead_of_lt (by norm_num)) (by simp) (by norm_num)

/-- Constrained optimal `7`-point sets for `nonuniformMeasure` on `triSet3`. -/
theorem nonuniformTri_opt_seven (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet nonuniformMeasure triSet3 7 β ↔
      β = {mkPlane (-3) 0, mkPlane (-11 / 4) (Real.sqrt 3 / 4),
           mkPlane (-5 / 2) (Real.sqrt 3 / 2), mkPlane (-9 / 4) (3 * Real.sqrt 3 / 4),
           mkPlane (5 / 2) (Real.sqrt 3 / 2), mkPlane (11 / 4) (Real.sqrt 3 / 4), mkPlane 3 0} ∨
        β = {mkPlane (-3) 0, mkPlane (-11 / 4) (Real.sqrt 3 / 4),
             mkPlane (-5 / 2) (Real.sqrt 3 / 2), mkPlane (9 / 4) (3 * Real.sqrt 3 / 4),
             mkPlane (5 / 2) (Real.sqrt 3 / 2), mkPlane (11 / 4) (Real.sqrt 3 / 4),
             mkPlane 3 0} := by
  rw [nonuniformMeasure_def, isConstrainedOptimalSet_triSet3_of_dp nuReady nonuniform_hw
    nonuniformWeights_pos nonuniformWeights_sum (by omega) (by omega) nonuniform_hanti
    nonuniform_dp7 (lt_dpDead_of_lt (by norm_num)) (by simp) (by decide)]
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Finset.mem_insert, Finset.mem_singleton, Bool.false_eq_true, ↓reduceIte]
  norm_num; ring_nf

/-- Explicit disproofs of the miscomputed quantization errors and candidate codebooks on `triSet3`
for `nonuniformMeasure` (`2 ≤ n ≤ 7`). -/
theorem nonuniformTri_errata_counterexamples :
    constrainedQuantizationError nonuniformMeasure triSet3 2 ≠ 259 / 1024 ∧
    constrainedQuantizationError nonuniformMeasure triSet3 3 ≠ 361 / 1536 ∧
    constrainedQuantizationError nonuniformMeasure triSet3 4 ≠ 117 / 512 ∧
    constrainedQuantizationError nonuniformMeasure triSet3 5 ≠ 29 / 128 ∧
    constrainedQuantizationError nonuniformMeasure triSet3 6 ≠ 115 / 512 ∧
    constrainedQuantizationError nonuniformMeasure triSet3 7 ≠ 57 / 256 ∧
    ¬ IsConstrainedOptimalSet nonuniformMeasure triSet3 2
        {mkPlane (-45 / 16) (3 * Real.sqrt 3 / 16), mkPlane (21 / 8) (3 * Real.sqrt 3 / 8)} ∧
    ¬ IsConstrainedOptimalSet nonuniformMeasure triSet3 3
        {mkPlane (-23 / 8) (Real.sqrt 3 / 8), mkPlane (-19 / 8) (5 * Real.sqrt 3 / 8),
         mkPlane (11 / 4) (Real.sqrt 3 / 4)} ∧
    ¬ IsConstrainedOptimalSet nonuniformMeasure triSet3 4
        {mkPlane (-3) 0, mkPlane (-21 / 8) (3 * Real.sqrt 3 / 8),
         mkPlane (19 / 8) (5 * Real.sqrt 3 / 8), mkPlane (23 / 8) (Real.sqrt 3 / 8)} ∧
    ¬ IsConstrainedOptimalSet nonuniformMeasure triSet3 5
        {mkPlane (-3) 0, mkPlane (-21 / 8) (3 * Real.sqrt 3 / 8),
         mkPlane (9 / 4) (3 * Real.sqrt 3 / 4), mkPlane (5 / 2) (Real.sqrt 3 / 2),
         mkPlane (23 / 8) (Real.sqrt 3 / 8)} ∧
    ¬ IsConstrainedOptimalSet nonuniformMeasure triSet3 6
        {mkPlane (-3) 0, mkPlane (-21 / 8) (3 * Real.sqrt 3 / 8),
         mkPlane (9 / 4) (3 * Real.sqrt 3 / 4), mkPlane (5 / 2) (Real.sqrt 3 / 2),
         mkPlane (11 / 4) (Real.sqrt 3 / 4), mkPlane 3 0} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nonuniformTri_error_two]; norm_num
  · rw [nonuniformTri_error_three]; norm_num
  · rw [nonuniformTri_error_four]; norm_num
  · rw [nonuniformTri_error_five]; norm_num
  · rw [nonuniformTri_error_six]; norm_num
  · rw [nonuniformTri_error_seven]; norm_num
  · rw [nonuniformTri_opt_two]; intro h
    have hm : mkPlane (-45 / 16) (3 * Real.sqrt 3 / 16) ∈
        ({mkPlane (-20 / 7) (Real.sqrt 3 / 7),
          mkPlane (79 / 32) (17 * Real.sqrt 3 / 32)} : Finset (EuclideanSpace ℝ (Fin 2))) :=
      h ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton, mkPlane_eq_iff] at hm
    rcases hm with ⟨hx, _⟩ | ⟨hx, _⟩ <;> norm_num at hx
  · rw [nonuniformTri_opt_three]; intro h
    have hm : mkPlane (-23 / 8) (Real.sqrt 3 / 8) ∈
        ({mkPlane (-3) 0, mkPlane (-8 / 3) (Real.sqrt 3 / 3),
          mkPlane (79 / 32) (17 * Real.sqrt 3 / 32)} : Finset (EuclideanSpace ℝ (Fin 2))) :=
      h ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton, mkPlane_eq_iff] at hm
    rcases hm with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ <;> norm_num at hx
  · rw [nonuniformTri_opt_four]; intro h
    have hm : mkPlane (-21 / 8) (3 * Real.sqrt 3 / 8) ∈
        ({mkPlane (-3) 0, mkPlane (-11 / 4) (Real.sqrt 3 / 4),
          mkPlane (-29 / 12) (7 * Real.sqrt 3 / 12),
          mkPlane (43 / 16) (5 * Real.sqrt 3 / 16)} : Finset (EuclideanSpace ℝ (Fin 2))) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    simp only [Finset.mem_insert, Finset.mem_singleton, mkPlane_eq_iff] at hm
    rcases hm with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ <;> norm_num at hx
  · rw [nonuniformTri_opt_five]; intro h
    have hm : mkPlane (-21 / 8) (3 * Real.sqrt 3 / 8) ∈
        ({mkPlane (-3) 0, mkPlane (-11 / 4) (Real.sqrt 3 / 4),
          mkPlane (-5 / 2) (Real.sqrt 3 / 2), mkPlane (7 / 3) (2 * Real.sqrt 3 / 3),
          mkPlane (23 / 8) (Real.sqrt 3 / 8)} : Finset (EuclideanSpace ℝ (Fin 2))) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    simp only [Finset.mem_insert, Finset.mem_singleton, mkPlane_eq_iff] at hm
    rcases hm with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ <;> norm_num at hx
  · rw [nonuniformTri_opt_six]; intro h
    have hm : mkPlane (-21 / 8) (3 * Real.sqrt 3 / 8) ∈
        ({mkPlane (-3) 0, mkPlane (-11 / 4) (Real.sqrt 3 / 4),
          mkPlane (-5 / 2) (Real.sqrt 3 / 2), mkPlane (-9 / 4) (3 * Real.sqrt 3 / 4),
          mkPlane (5 / 2) (Real.sqrt 3 / 2), mkPlane (23 / 8) (Real.sqrt 3 / 8)} :
            Finset (EuclideanSpace ℝ (Fin 2))) ∨
        mkPlane (-21 / 8) (3 * Real.sqrt 3 / 8) ∈
        ({mkPlane (-3) 0, mkPlane (-11 / 4) (Real.sqrt 3 / 4),
          mkPlane (-5 / 2) (Real.sqrt 3 / 2), mkPlane (9 / 4) (3 * Real.sqrt 3 / 4),
          mkPlane (5 / 2) (Real.sqrt 3 / 2), mkPlane (23 / 8) (Real.sqrt 3 / 8)} :
            Finset (EuclideanSpace ℝ (Fin 2))) := by
      rcases h with h1 | h2
      · exact Or.inl (h1 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Or.inr (h2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rcases hm with hm | hm <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, mkPlane_eq_iff] at hm <;>
      rcases hm with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ <;>
      norm_num at hx

/-- Non-existence of constrained optimal `n`-point sets for `nonuniformMeasure` on `triSet3`
when `n ≥ 8`. -/
theorem nonuniformTri_not_opt_ge8 {n : ℕ} (hn : 8 ≤ n) :
    ¬ ∃ β : Finset (EuclideanSpace ℝ (Fin 2)),
      IsConstrainedOptimalSet nonuniformMeasure triSet3 n β := by
  rw [nonuniformMeasure_def]
  exact not_exists_isConstrainedOptimalSet_sevenPointMeasure_ge8 nonuniformWeights triSet3 hn

end

end Papers.arxiv_2507_07923
