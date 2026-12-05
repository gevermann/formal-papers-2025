module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengcheng Xie, Zihao Zhou, Zijian Zhou,
   "Objective Value Change and Shape-Based Accelerated Optimization for the Neural Network
   Approximation", arXiv:2508.20290 (v1), https://arxiv.org/abs/2508.20290v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20290.IVCDistance

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.NormNum

/-!
# Source Discrepancy Counterexamples for `arXiv:2508.20290v1`

This module constructs concrete, compiling counterexamples on genuine carriers satisfying all
standing hypotheses of Xie–Zhou–Zhou (`arXiv:2508.20290v1`), witnessing the exact boundary and
domain conditions required by the repaired theorems in `ValueChangeProps.lean` and
`IVCDistance.lean`.

## Main declarations

- `Papers.arxiv_2508_20290.counterexample_deriv_neg_slope`: `f(x) = -x` on `[0, 2]` at `x₀ = 1`
  has right-hand `L`-derivative `1 = |f'(1)| ≠ -1 = f'(1)` (`ex_article.tex:223-225`).
- `Papers.arxiv_2508_20290.counterexample_deriv_boundary`: `f(x) = x` on `[0, 2]` at `x₀ = 0`
  has right-hand `L`-derivative `1 / 2 ≠ 1 = f'(0)` (`ex_article.tex:223-225`).
- `Papers.arxiv_2508_20290.counterexample_linear_sub_one_large_scale`: `f(x) = x - 1` on `[0, 1]`
  with `L = 10` at `x = 1 / 2` has `VC = 1 ≠ 10` (`ex_article.tex:269`).
- `Papers.arxiv_2508_20290.counterexample_linear_vc_dirac_no_pdf`: on `[0, 2]` with `L = 1`,
  `x ↦ valueChange1D 0 2 1 (fun t ↦ t - 1) x` equals `1` identically on `[1 / 2, 3 / 2]`, so its
  law under the uniform probability measure on `[1 / 2, 3 / 2]` is `Measure.dirac 1` and admits
  no Lebesgue density `HasVCDensity` (`ex_article.tex:312`).
- `Papers.arxiv_2508_20290.counterexample_symmetry_asymmetric_box`: `f(y) = (y - 1)^2` on
  `Ω = [0, 3]` with `d = 1`, `L = 2`, `x = 2` satisfies `VC_2(f, 2) = 4 ≠ 1 = VC_2(f, 0)`
  (`ex_article.tex:415-420`).
- `Papers.arxiv_2508_20290.counterexample_ivcDist_zero_global_const`: `f₁(y) = 0` and
  `f₂(y) = max 0 (y 0 - 1)` satisfy `ivcDist = 0` on `Ω = [0, 1]` (`L ∈ [0, 1]`), yet
  `f₁` and `f₂` do not differ by a global constant on `ℝ¹` (`ex_article.tex:724, 740`).

## Source correspondence

- `ex_article.tex:223-225` (1D right-hand derivative Proposition):
  `counterexample_deriv_neg_slope`, `counterexample_deriv_boundary`.
- `ex_article.tex:269` (linear function `f(x) = x - 1` remark):
  `counterexample_linear_sub_one_large_scale`.
- `ex_article.tex:312` (degenerate linear VC density remark):
  `counterexample_linear_vc_dirac_no_pdf`.
- `ex_article.tex:415-420` (Symmetric invariance Theorem):
  `counterexample_symmetry_asymmetric_box`.
- `ex_article.tex:724, 740` (Definiteness of `Dist_IVC`):
  `counterexample_ivcDist_zero_global_const`.

## Formalization Notes

All six theorems above formalize genuine counterexamples to the unqualified statements in
`ex_article.tex` (`arXiv:2508.20290v1`), documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_20290

open Filter MeasureTheory Metric Set

section Counterexamples

/-- Counterexample to `ex_article.tex:223-225` (missing absolute value): for `f(x) = -x` on
`[0, 2]` at interior point `x₀ = 1`, `f'(1) = -1` whereas the right-hand derivative of
`L ↦ valueChange1D 0 2 L f 1` at `L = 0` is `1 ≠ -1`. -/
theorem counterexample_deriv_neg_slope :
    HasDerivAt (fun t : ℝ ↦ -t) (-1) 1 ∧
    HasDerivWithinAt (fun L ↦ valueChange1D 0 2 L (fun t : ℝ ↦ -t) 1) 1 (Set.Ioi 0) 0 ∧
    (1 : ℝ) ≠ -1 := by
  have hd : HasDerivAt (fun t : ℝ ↦ -t) (-1) 1 := hasDerivAt_neg (1 : ℝ)
  have hvc := hasDerivWithinAt_valueChange_Ioi_zero_of_mem_Ioo hd
    (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ Set.Ioo 0 2)
  rw [abs_of_neg (by norm_num : (-1 : ℝ) < 0), neg_neg] at hvc
  exact ⟨hd, hvc, by norm_num⟩

/-- Counterexample to `ex_article.tex:223-225` (missing interior condition): for `f(x) = x` on
`[0, 2]` at left endpoint `x₀ = 0`, `f'(0) = 1` whereas the right-hand derivative of
`L ↦ valueChange1D 0 2 L f 0` at `L = 0` is `1 / 2 ≠ 1`. -/
theorem counterexample_deriv_boundary :
    HasDerivAt (fun t : ℝ ↦ t) 1 0 ∧
    HasDerivWithinAt (fun L ↦ valueChange1D 0 2 L (fun t : ℝ ↦ t) 0) (1 / 2) (Set.Ioi 0) 0 ∧
    (1 / 2 : ℝ) ≠ 1 := by
  have hd : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id (0 : ℝ)
  have hvc := hasDerivWithinAt_valueChange_Ioi_zero_of_left_endpoint hd
    (by norm_num : (0 : ℝ) < 2)
  rw [abs_one] at hvc
  exact ⟨hd, hvc, by norm_num⟩

/-- Counterexample to `ex_article.tex:269` (unqualified scale `L`): for `f(x) = x - 1` on `[0, 1]`
with `L = 10` at `x = 1 / 2`, `valueChange1D 0 1 10 (fun t ↦ t - 1) (1 / 2) = 1 ≠ 10`. -/
theorem counterexample_linear_sub_one_large_scale :
    valueChange1D 0 1 10 (fun t : ℝ ↦ t - 1) (1 / 2) = 1 ∧ (1 : ℝ) ≠ 10 := by
  refine ⟨?_, by norm_num⟩
  rw [valueChange_linear_sub_one_eq]
  norm_num

/-- Counterexample / clarification for `ex_article.tex:312`: on `[0, 2]` with `L = 1`, the map
`vc(x) = valueChange1D 0 2 1 (fun t ↦ t - 1) x` equals `1` identically on `[1 / 2, 3 / 2]`. Under
the uniform probability measure `P = volume.restrict (Set.Icc (1 / 2 : ℝ) (3 / 2))`, its pushforward
distribution is `Measure.dirac 1`, so no Lebesgue density `HasVCDensity P vc F` exists. -/
theorem counterexample_linear_vc_dirac_no_pdf :
    let P : Measure ℝ := volume.restrict (Set.Icc (1 / 2 : ℝ) (3 / 2))
    let vc : ℝ → ℝ := fun x ↦ valueChange1D 0 2 1 (fun t : ℝ ↦ t - 1) x
    IsProbabilityMeasure P ∧
    P.map vc = Measure.dirac 1 ∧
    ¬ ∃ F : ℝ → ℝ, HasVCDensity P vc F := by
  intro P vc
  have hP_univ : P Set.univ = 1 := by
    simp only [P, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  have hprob : IsProbabilityMeasure P := ⟨hP_univ⟩
  have hvc_const : ∀ x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), vc x = 1 := fun x hx ↦ by
    have hsub : Set.Icc (x - 1 / 2) (x + 1 / 2) ⊆ Set.Icc (0 : ℝ) 2 := fun y hy ↦
      ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
    exact valueChange_linear_sub_one_of_subset zero_le_one hsub
  have hae_eq : vc =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    exact ae_of_all _ fun x hx ↦ hvc_const x hx
  have hmap : P.map vc = Measure.dirac 1 := by
    rw [Measure.map_congr hae_eq, Measure.map_const, hP_univ, one_smul]
  refine ⟨hprob, hmap, ?_⟩
  rintro ⟨F, hF⟩
  have hdirac_one : (Measure.dirac (1 : ℝ)) {1} = 1 :=
    Measure.dirac_apply_of_mem (Set.mem_singleton 1)
  have hwd_zero : (volume.withDensity fun t ↦ ENNReal.ofReal (F t)) {1} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton 1)]
    exact setLIntegral_measure_zero _ _ (Real.volume_singleton : volume {(1 : ℝ)} = 0)
  have heq_m := ((hasVCDensity_iff P vc F).mp hF).2.2.2.2
  rw [hmap] at heq_m
  have h10 : (1 : ENNReal) = 0 := by
    rw [← hdirac_one, heq_m, hwd_zero]
  exact one_ne_zero h10

/-- Counterexample to `ex_article.tex:415-420` (missing domain symmetry `a + b = 2 d`):
on `Ω = [0, 3]` (`a = 0`, `b = 3`), the function `f(y) = (y 0 - 1)^2` is globally symmetric about
`d = 1` (`f(y) = f(2 d - y)`), yet at `x = 2` (`2 d - x = 0`) with `L = 2`,
`valueChange a b 2 f 2 = 4 ≠ 1 = valueChange a b 2 f 0`. -/
theorem counterexample_symmetry_asymmetric_box :
    let a : Fin 1 → ℝ := fun _ ↦ 0
    let b : Fin 1 → ℝ := fun _ ↦ 3
    let d : Fin 1 → ℝ := fun _ ↦ 1
    let f : (Fin 1 → ℝ) → ℝ := fun y ↦ (y 0 - 1) ^ 2
    (∀ y : Fin 1 → ℝ, f y = f (fun i ↦ 2 * d i - y i)) ∧
    valueChange a b 2 f (fun _ ↦ 2) = 4 ∧
    valueChange a b 2 f (fun _ ↦ 0) = 1 ∧
    valueChange a b 2 f (fun _ ↦ 2) ≠ valueChange a b 2 f (fun _ ↦ 0) := by
  intro a b d f
  have hsym : ∀ y : Fin 1 → ℝ, f y = f (fun i ↦ 2 * d i - y i) := fun y ↦ by
    dsimp [f, d]
    ring
  have hvc2 : valueChange a b 2 f (fun _ ↦ 2) = 4 := by
    rw [valueChange_eq_diam]
    have hbdd : Bornology.IsBounded
        (f '' (closedBox a b ∩ localBox (fun _ ↦ 2) fun _ ↦ 2)) := by
      refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨4, ?_⟩
      rintro _ ⟨y, ⟨hyb, hyl⟩, rfl⟩
      have hb0 := mem_closedBox.mp hyb 0
      have hl0 := mem_localBox.mp hyl 0
      dsimp [a, b] at hb0
      norm_num at hl0
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_sq]
      nlinarith [hb0.1, hb0.2, hl0.1, hl0.2]
    refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le (by norm_num) ?_
      rintro _ ⟨y₁, ⟨hy₁b, hy₁l⟩, rfl⟩ _ ⟨y₂, ⟨hy₂b, hy₂l⟩, rfl⟩
      have hb₁ := mem_closedBox.mp hy₁b 0
      have hl₁ := mem_localBox.mp hy₁l 0
      have hb₂ := mem_closedBox.mp hy₂b 0
      have hl₂ := mem_localBox.mp hy₂l 0
      dsimp [a, b] at hb₁ hb₂
      norm_num at hl₁ hl₂
      rw [Real.dist_eq, abs_le]
      dsimp [f]
      constructor <;> nlinarith [hb₁.1, hb₁.2, hl₁.1, hl₁.2, hb₂.1, hb₂.2, hl₂.1, hl₂.2]
    · have h1_mem : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈
          closedBox a b ∩ localBox (fun _ ↦ 2) fun _ ↦ 2 :=
        ⟨mem_closedBox.mpr fun _ ↦ by dsimp [a, b]; norm_num,
         mem_localBox.mpr fun _ ↦ by norm_num⟩
      have h3_mem : (fun _ : Fin 1 ↦ (3 : ℝ)) ∈
          closedBox a b ∩ localBox (fun _ ↦ 2) fun _ ↦ 2 :=
        ⟨mem_closedBox.mpr fun _ ↦ by dsimp [a, b]; norm_num,
         mem_localBox.mpr fun _ ↦ by norm_num⟩
      have hd := Metric.dist_le_diam_of_mem hbdd ⟨_, h3_mem, rfl⟩ ⟨_, h1_mem, rfl⟩
      rw [Real.dist_eq] at hd
      dsimp [f] at hd
      norm_num at hd
      linarith
  have hvc0 : valueChange a b 2 f (fun _ ↦ 0) = 1 := by
    rw [valueChange_eq_diam]
    have hbdd : Bornology.IsBounded
        (f '' (closedBox a b ∩ localBox (fun _ ↦ 0) fun _ ↦ 2)) := by
      refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨1, ?_⟩
      rintro _ ⟨y, ⟨hyb, hyl⟩, rfl⟩
      have hb0 := mem_closedBox.mp hyb 0
      have hl0 := mem_localBox.mp hyl 0
      dsimp [a, b] at hb0
      norm_num at hl0
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_sq]
      nlinarith [hb0.1, hb0.2, hl0.1, hl0.2]
    refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le (by norm_num) ?_
      rintro _ ⟨y₁, ⟨hy₁b, hy₁l⟩, rfl⟩ _ ⟨y₂, ⟨hy₂b, hy₂l⟩, rfl⟩
      have hb₁ := mem_closedBox.mp hy₁b 0
      have hl₁ := mem_localBox.mp hy₁l 0
      have hb₂ := mem_closedBox.mp hy₂b 0
      have hl₂ := mem_localBox.mp hy₂l 0
      dsimp [a, b] at hb₁ hb₂
      norm_num at hl₁ hl₂
      rw [Real.dist_eq, abs_le]
      dsimp [f]
      constructor <;> nlinarith [hb₁.1, hb₁.2, hl₁.1, hl₁.2, hb₂.1, hb₂.2, hl₂.1, hl₂.2]
    · have h0_mem : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈
          closedBox a b ∩ localBox (fun _ ↦ 0) fun _ ↦ 2 :=
        ⟨mem_closedBox.mpr fun _ ↦ by dsimp [a, b]; norm_num,
         mem_localBox.mpr fun _ ↦ by norm_num⟩
      have h1_mem : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈
          closedBox a b ∩ localBox (fun _ ↦ 0) fun _ ↦ 2 :=
        ⟨mem_closedBox.mpr fun _ ↦ by dsimp [a, b]; norm_num,
         mem_localBox.mpr fun _ ↦ by norm_num⟩
      have hd := Metric.dist_le_diam_of_mem hbdd ⟨_, h0_mem, rfl⟩ ⟨_, h1_mem, rfl⟩
      rw [Real.dist_eq] at hd
      dsimp [f] at hd
      norm_num at hd
      linarith
  exact ⟨hsym, hvc2, hvc0, by rw [hvc2, hvc0]; norm_num⟩

/-- Counterexample to `ex_article.tex:724, 740` (global vs box-restricted equality):
`f₁(y) = 0` and `f₂(y) = max 0 (y 0 - 1)` are continuous on `ℝ¹` and satisfy
`ivcDist = 0` on `Ω = [0, 1]` (`L ∈ [0, 1]`), yet `f₁` and `f₂` do not differ by a global
constant on `ℝ¹`. -/
theorem counterexample_ivcDist_zero_global_const :
    let a : Fin 1 → ℝ := fun _ ↦ 0
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let f₁ : (Fin 1 → ℝ) → ℝ := fun _ ↦ 0
    let f₂ : (Fin 1 → ℝ) → ℝ := fun y ↦ max 0 (y 0 - 1)
    Continuous f₁ ∧ Continuous f₂ ∧
    ivcDist a b 0 1 f₁ f₂ = 0 ∧
    ¬ ∃ C : ℝ, ∀ y : Fin 1 → ℝ, f₁ y = f₂ y + C := by
  intro a b f₁ f₂
  have hc1 : Continuous f₁ := continuous_const
  have hc2 : Continuous f₂ := continuous_const.max ((continuous_apply 0).sub continuous_const)
  have hdist0 : ivcDist a b 0 1 f₁ f₂ = 0 := by
    have hab : ∀ i : Fin 1, a i < b i := fun _ ↦ by dsimp [a, b]; norm_num
    rw [ivcDist_eq_zero_iff_exists_add_const hab le_rfl zero_lt_one hc1.continuousOn
      hc2.continuousOn]
    refine ⟨0, fun y hy ↦ ?_⟩
    have hy0 := mem_closedBox.mp hy 0
    dsimp [a, b] at hy0
    have hmax : max (0 : ℝ) (y 0 - 1) = 0 := max_eq_left (by linarith [hy0.2])
    dsimp [f₁, f₂]
    linarith
  refine ⟨hc1, hc2, hdist0, ?_⟩
  rintro ⟨C, hC⟩
  have h0 := hC (fun _ ↦ 0)
  have h2 := hC (fun _ ↦ 2)
  dsimp [f₁, f₂] at h0 h2
  norm_num at h0 h2
  linarith

end Counterexamples

end Papers.arxiv_2508_20290
