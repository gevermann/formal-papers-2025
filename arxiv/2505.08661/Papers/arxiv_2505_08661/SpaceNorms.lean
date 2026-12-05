module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Chen, X. Zhang, "Composition Operators
   on $\bf H^{p,q,s}(B_{n})$ of $\bf \mathbb{C}^{n}$", arXiv:2505.08661,
   https://arxiv.org/abs/2505.08661. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_08661/README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.UnitBallMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2505_08661.Spaces

import PaperLib.Analysis.SeveralComplexVariables.KobayashiMetric
import PaperLib.Analysis.SeveralComplexVariables.UnitBallAutomorphism
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Real
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Norm, Triangle, and Bochner Slice Properties of `H^{p,q,s}(B_n)` (`arXiv:2505.08661`)

This module proves slice continuity/integrability, homogeneity, Minkowski and quasi-triangle
inequalities, Bochner slice integral bounds, and the expanded Möbius weight identity on `S_n`
for the general Hardy type spaces `L^{p,q,s}(B_n)` and `H^{p,q,s}(B_n)` defined in
`Papers.arxiv_2505_08661.Spaces`.

## Main declarations

* `continuous_hpqs_slice`, `integrable_hpqs_slice`: continuity and Bochner integrability of each
  `(r, a)` sphere slice integrand.
* `lpqsENorm_zero`, `lpqsNorm_zero`, `lpqsENorm_neg`, `lpqsNorm_neg`, `lpqsENorm_smul`,
  `lpqsNorm_smul`: zero, negation, and positive homogeneity properties.
* `lpqsENorm_add_rpow_le`, `lpqsNorm_add_rpow_le` (`0 < p ≤ 1`) and `lpqsENorm_add_le`,
  `lpqsNorm_add_le` (`1 ≤ p`): quasi-triangle and Minkowski triangle inequalities.
* `slice_integral_le_lpqsNorm_rpow`, `lpqsENorm_le_of_forall_slice_le`,
  `slice_integral_le_hardyNorm_rpow`: Bochner integral bridges for `lpqsNorm` and `hardyNorm`.
* `one_sub_norm_sq_ballAutomorphism_rpow_eq`: expanded Möbius weight identity on `S_n`.

## Source correspondence

Corresponds to `Composition_Operators.tex`, Definition 1.4
(lines 116–138) and the slice norm identities used in Sections 2–3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08661

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

section SpaceNormProperties

private lemma one_sub_norm_sq_pos {n : ℕ} {u : EuclideanSpace ℂ (Fin n)}
    (hu : u ∈ Metric.ball 0 1) : 0 < 1 - ‖u‖ ^ 2 := by
  rw [mem_ball_zero_iff] at hu
  nlinarith [norm_nonneg u]

private lemma smul_sphere_mem_ball {n : ℕ} {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    r • (ξ : EuclideanSpace ℂ (Fin n)) ∈ Metric.ball 0 1 := by
  rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere ξ, mul_one,
    Real.norm_of_nonneg hr.1]
  exact hr.2

private lemma continuous_ballAutomorphism_slice {n : ℕ} {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1) :
    Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) := by
  have hcont_smul : Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      r • (ξ : EuclideanSpace ℂ (Fin n))) :=
    (continuous_const (y := r)).smul continuous_subtype_val
  have hcont_phi : Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))) :=
    (Complex.differentiableOn_ballAutomorphism ha).continuousOn.comp_continuous hcont_smul
      (fun ξ ↦ smul_sphere_mem_ball hr ξ)
  exact continuous_const.sub (hcont_phi.norm.pow 2)

private lemma one_sub_ballAutomorphism_slice_pos {n : ℕ} {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1)
    (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    0 < 1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2 :=
  one_sub_norm_sq_pos (Complex.mapsTo_ballAutomorphism ha (smul_sphere_mem_ball hr ξ))

/-- On each sphere slice `r ∈ [0, 1)` and basepoint `a ∈ B_n`, the `H^{p,q,s}` integrand is
continuous on `S_n` when `f` is continuous on `B_n` and `0 < p`. -/
theorem continuous_hpqs_slice {n : ℕ} {p : ℝ} (s : ℝ) {r : ℝ} (hp : 0 < p)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1)
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : ContinuousOn f (Metric.ball 0 1)) :
    Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
        (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s) := by
  have hcont_smul : Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      r • (ξ : EuclideanSpace ℂ (Fin n))) :=
    (continuous_const (y := r)).smul continuous_subtype_val
  have hcont_f : Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      f (r • (ξ : EuclideanSpace ℂ (Fin n)))) :=
    hf.comp_continuous hcont_smul (fun ξ ↦ smul_sphere_mem_ball hr ξ)
  have h1 : Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p) :=
    hcont_f.norm.rpow_const fun _ ↦ Or.inr hp.le
  have h2 : Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s) :=
    (continuous_ballAutomorphism_slice hr ha).rpow_const fun ξ ↦
      Or.inl (one_sub_ballAutomorphism_slice_pos hr ha ξ).ne'
  exact h1.mul h2

/-- On each sphere slice `r ∈ [0, 1)` and basepoint `a ∈ B_n`, the `H^{p,q,s}` integrand is
Bochner integrable with respect to `Complex.unitSphereMeasure n` when `f` is continuous on `B_n`
and `0 < p`. -/
theorem integrable_hpqs_slice {n : ℕ} {p : ℝ} (hp : 0 < p) (s : ℝ)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1)
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : ContinuousOn f (Metric.ball 0 1)) :
    Integrable (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
        (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s)
      (Complex.unitSphereMeasure n) := by
  have _ : IsFiniteMeasure (Complex.unitSphereMeasure n) := by
    rcases eq_or_ne n 0 with rfl | hn
    · constructor
      simp
    · have _ : NeZero n := ⟨hn⟩
      infer_instance
  exact (continuous_hpqs_slice s hp hr ha hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- `lpqsENorm` of the zero function vanishes for `0 < p`. -/
theorem lpqsENorm_zero {n : ℕ} {p : ℝ} (hp : 0 < p) (q s : ℝ) :
    lpqsENorm p q s (0 : EuclideanSpace ℂ (Fin n) → ℂ) = 0 := by
  rw [lpqsENorm_def]
  have h1p : 0 < 1 / p := one_div_pos.mpr hp
  refine le_antisymm (iSup₂_le fun r _ ↦ ?_) zero_le
  rw [lpqsSliceMean_def]
  refine iSup₂_le fun a _ ↦ ?_
  simp only [Pi.zero_apply, norm_zero, Real.zero_rpow hp.ne', zero_mul, ENNReal.ofReal_zero,
    lintegral_zero, mul_zero, ENNReal.zero_rpow_of_pos h1p, le_refl]

/-- `lpqsNorm` of the zero function vanishes for `0 < p`. -/
theorem lpqsNorm_zero {n : ℕ} {p : ℝ} (hp : 0 < p) (q s : ℝ) :
    lpqsNorm p q s (0 : EuclideanSpace ℂ (Fin n) → ℂ) = 0 := by
  rw [lpqsNorm_def, lpqsENorm_zero hp q s, ENNReal.toReal_zero]

/-- Negation invariance of `lpqsENorm`. -/
theorem lpqsENorm_neg {n : ℕ} (p q s : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    lpqsENorm p q s (-f) = lpqsENorm p q s f := by
  rw [lpqsENorm_def, lpqsENorm_def]
  simp_rw [lpqsSliceMean_def]
  simp

/-- Negation invariance of `lpqsNorm`. -/
theorem lpqsNorm_neg {n : ℕ} (p q s : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    lpqsNorm p q s (-f) = lpqsNorm p q s f := by
  rw [lpqsNorm_def, lpqsNorm_def, lpqsENorm_neg]

/-- Positive homogeneity of `lpqsENorm` for `0 < p`. -/
theorem lpqsENorm_smul {n : ℕ} {p : ℝ} (hp : 0 < p) (q s : ℝ) (c : ℂ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    lpqsENorm p q s (c • f) = ENNReal.ofReal ‖c‖ * lpqsENorm p q s f := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, norm_zero, ENNReal.ofReal_zero, zero_mul, lpqsENorm_zero hp]
  · have h1p : 0 < 1 / p := one_div_pos.mpr hp
    have hslice : ∀ r : ℝ, lpqsSliceMean p q s r (c • f) =
        ENNReal.ofReal ‖c‖ * lpqsSliceMean p q s r f := fun r ↦ by
      rw [lpqsSliceMean_def, lpqsSliceMean_def, ENNReal.mul_iSup]
      refine iSup_congr fun a ↦ ?_
      rw [ENNReal.mul_iSup]
      refine iSup_congr fun _ ↦ ?_
      have hint :
          ∫⁻ ξ, ENNReal.ofReal (‖(c • f) (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
            (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s)
            ∂(Complex.unitSphereMeasure n) =
          ENNReal.ofReal (‖c‖ ^ p) *
            ∫⁻ ξ, ENNReal.ofReal (‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
              (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s)
              ∂(Complex.unitSphereMeasure n) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ξ ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg c) p)]
        congr 1
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul,
          Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]
        ring
      rw [hint, ← mul_assoc, mul_comm (ENNReal.ofReal ((1 - r ^ 2) ^ q)), mul_assoc,
        ENNReal.mul_rpow_of_nonneg _ _ h1p.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg c) p) h1p.le,
        ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]
    rw [lpqsENorm_def, lpqsENorm_def, ENNReal.mul_iSup]
    refine iSup_congr fun r ↦ ?_
    rw [ENNReal.mul_iSup]
    exact iSup_congr fun _ ↦ hslice r

/-- Positive homogeneity of `lpqsNorm` for `0 < p`. -/
theorem lpqsNorm_smul {n : ℕ} {p : ℝ} (hp : 0 < p) (q s : ℝ) (c : ℂ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    lpqsNorm p q s (c • f) = ‖c‖ * lpqsNorm p q s f := by
  rw [lpqsNorm_def, lpqsENorm_smul hp, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg c),
    lpqsNorm_def]

private lemma lpqsSliceMean_rpow_eq {n : ℕ} {p : ℝ} (hp : 0 < p) (q s r : ℝ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    (lpqsSliceMean p q s r f) ^ p =
      ⨆ a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        ENNReal.ofReal ((1 - r ^ 2) ^ q) *
          ∫⁻ ξ, ENNReal.ofReal (‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
            (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s)
            ∂(Complex.unitSphereMeasure n) := by
  let g : EuclideanSpace ℂ (Fin n) → ℝ≥0∞ := fun a ↦
    ENNReal.ofReal ((1 - r ^ 2) ^ q) *
      ∫⁻ ξ, ENNReal.ofReal (‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
        (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s)
        ∂(Complex.unitSphereMeasure n)
  refine le_antisymm ?_ ?_
  · rw [← ENNReal.rpow_le_rpow_iff (one_div_pos.mpr hp), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp.ne', ENNReal.rpow_one, lpqsSliceMean_def]
    refine iSup₂_le fun a ha ↦ ENNReal.rpow_le_rpow ?_ (one_div_pos.mpr hp).le
    exact le_biSup g ha
  · refine iSup₂_le fun a ha ↦ ?_
    have hle : (g a) ^ (1 / p) ≤ lpqsSliceMean p q s r f := by
      rw [lpqsSliceMean_def]
      exact le_biSup (fun x ↦ (g x) ^ (1 / p)) ha
    have hr := ENNReal.rpow_le_rpow hle hp.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at hr

/-- Extended quasi-triangle inequality `‖f + g‖^p ≤ ‖f‖^p + ‖g‖^p` in `L^{p,q,s}(B_n)` for
`0 < p ≤ 1`. -/
theorem lpqsENorm_add_rpow_le {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (q s : ℝ)
    {f g : EuclideanSpace ℂ (Fin n) → ℂ} (hf : ContinuousOn f (Metric.ball 0 1)) :
    (lpqsENorm p q s (f + g)) ^ p ≤ (lpqsENorm p q s f) ^ p + (lpqsENorm p q s g) ^ p := by
  have h1p : 0 < 1 / p := one_div_pos.mpr hp0
  have hsum_bound : ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      ENNReal.ofReal ((1 - r ^ 2) ^ q) *
        ∫⁻ ξ, ENNReal.ofReal (‖(f + g) (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
          (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s)
          ∂(Complex.unitSphereMeasure n) ≤
        (lpqsENorm p q s f) ^ p + (lpqsENorm p q s g) ^ p := by
    intro r hr a ha
    let w : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ := fun ξ ↦
      (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
    have hw_nn : ∀ ξ, 0 ≤ w ξ := fun ξ ↦
      (Real.rpow_nonneg (one_sub_ballAutomorphism_slice_pos hr ha ξ).le s)
    let F : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ≥0∞ := fun ξ ↦
      ENNReal.ofReal (‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p * w ξ)
    let G : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ≥0∞ := fun ξ ↦
      ENNReal.ofReal (‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p * w ξ)
    have hF_meas : Measurable F :=
      (continuous_hpqs_slice s hp0 hr ha hf).measurable.ennreal_ofReal
    have hpt : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ENNReal.ofReal (‖(f + g) (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p * w ξ) ≤
          F ξ + G ξ := fun ξ ↦ by
      rw [← ENNReal.ofReal_add
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (hw_nn ξ))
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (hw_nn ξ))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hnorm : ‖(f + g) (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p ≤
          ‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p +
            ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p := by
        calc ‖(f + g) (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p
            ≤ (‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ +
                ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖) ^ p :=
              Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp0.le
          _ ≤ ‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p +
                ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p :=
              Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hp0.le hp1
      calc ‖(f + g) (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p * w ξ
          ≤ (‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p +
              ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p) * w ξ :=
            mul_le_mul_of_nonneg_right hnorm (hw_nn ξ)
        _ = ‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p * w ξ +
              ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p * w ξ := add_mul _ _ _
    have hint_le :
        ∫⁻ ξ, ENNReal.ofReal (‖(f + g) (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p * w ξ)
          ∂(Complex.unitSphereMeasure n) ≤
        (∫⁻ ξ, F ξ ∂(Complex.unitSphereMeasure n)) +
          ∫⁻ ξ, G ξ ∂(Complex.unitSphereMeasure n) := by
      calc ∫⁻ ξ, ENNReal.ofReal (‖(f + g) (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p * w ξ)
            ∂(Complex.unitSphereMeasure n)
          ≤ ∫⁻ ξ, (F ξ + G ξ) ∂(Complex.unitSphereMeasure n) := lintegral_mono hpt
        _ = (∫⁻ ξ, F ξ ∂(Complex.unitSphereMeasure n)) +
              ∫⁻ ξ, G ξ ∂(Complex.unitSphereMeasure n) :=
            lintegral_add_left hF_meas G
    have hslice_f :
        ENNReal.ofReal ((1 - r ^ 2) ^ q) * ∫⁻ ξ, F ξ ∂(Complex.unitSphereMeasure n) ≤
          (lpqsENorm p q s f) ^ p := by
      have h1 : ENNReal.ofReal ((1 - r ^ 2) ^ q) * ∫⁻ ξ, F ξ ∂(Complex.unitSphereMeasure n) ≤
          (lpqsSliceMean p q s r f) ^ p := by
        rw [lpqsSliceMean_rpow_eq hp0]
        exact le_biSup (fun b ↦ ENNReal.ofReal ((1 - r ^ 2) ^ q) *
          ∫⁻ ξ, ENNReal.ofReal (‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
            (1 - ‖Complex.ballAutomorphism b (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s)
            ∂(Complex.unitSphereMeasure n)) ha
      exact h1.trans (ENNReal.rpow_le_rpow
        (by rw [lpqsENorm_def]; exact le_biSup (fun t ↦ lpqsSliceMean p q s t f) hr) hp0.le)
    have hslice_g :
        ENNReal.ofReal ((1 - r ^ 2) ^ q) * ∫⁻ ξ, G ξ ∂(Complex.unitSphereMeasure n) ≤
          (lpqsENorm p q s g) ^ p := by
      have h1 : ENNReal.ofReal ((1 - r ^ 2) ^ q) * ∫⁻ ξ, G ξ ∂(Complex.unitSphereMeasure n) ≤
          (lpqsSliceMean p q s r g) ^ p := by
        rw [lpqsSliceMean_rpow_eq hp0]
        exact le_biSup (fun b ↦ ENNReal.ofReal ((1 - r ^ 2) ^ q) *
          ∫⁻ ξ, ENNReal.ofReal (‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
            (1 - ‖Complex.ballAutomorphism b (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s)
            ∂(Complex.unitSphereMeasure n)) ha
      exact h1.trans (ENNReal.rpow_le_rpow
        (by rw [lpqsENorm_def]; exact le_biSup (fun t ↦ lpqsSliceMean p q s t g) hr) hp0.le)
    calc ENNReal.ofReal ((1 - r ^ 2) ^ q) *
            ∫⁻ ξ, ENNReal.ofReal (‖(f + g) (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p * w ξ)
              ∂(Complex.unitSphereMeasure n)
        ≤ ENNReal.ofReal ((1 - r ^ 2) ^ q) *
            ((∫⁻ ξ, F ξ ∂(Complex.unitSphereMeasure n)) +
              ∫⁻ ξ, G ξ ∂(Complex.unitSphereMeasure n)) :=
          mul_le_mul_right hint_le _
      _ = ENNReal.ofReal ((1 - r ^ 2) ^ q) * ∫⁻ ξ, F ξ ∂(Complex.unitSphereMeasure n) +
            ENNReal.ofReal ((1 - r ^ 2) ^ q) * ∫⁻ ξ, G ξ ∂(Complex.unitSphereMeasure n) :=
          mul_add _ _ _
      _ ≤ (lpqsENorm p q s f) ^ p + (lpqsENorm p q s g) ^ p := add_le_add hslice_f hslice_g
  rw [← ENNReal.rpow_le_rpow_iff h1p, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
    ENNReal.rpow_one, lpqsENorm_def]
  refine iSup₂_le fun r hr ↦ ?_
  rw [lpqsSliceMean_def]
  exact iSup₂_le fun a ha ↦ ENNReal.rpow_le_rpow (hsum_bound r hr a ha) h1p.le

/-- Real quasi-triangle inequality `(lpqsNorm p q s (f + g))^p ≤ (lpqsNorm p q s f)^p +
(lpqsNorm p q s g)^p` for `0 < p ≤ 1` and finite extended norms. -/
theorem lpqsNorm_add_rpow_le {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (q s : ℝ)
    {f g : EuclideanSpace ℂ (Fin n) → ℂ} (hf : ContinuousOn f (Metric.ball 0 1))
    (hf_fin : lpqsENorm p q s f < ⊤) (hg_fin : lpqsENorm p q s g < ⊤) :
    (lpqsNorm p q s (f + g)) ^ p ≤ (lpqsNorm p q s f) ^ p + (lpqsNorm p q s g) ^ p := by
  have hle := lpqsENorm_add_rpow_le hp0 hp1 q s (g := g) hf
  have htop : (lpqsENorm p q s f) ^ p + (lpqsENorm p q s g) ^ p ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨(ENNReal.rpow_lt_top_of_nonneg hp0.le hf_fin.ne).ne,
      (ENNReal.rpow_lt_top_of_nonneg hp0.le hg_fin.ne).ne⟩
  have hr := ENNReal.toReal_mono htop hle
  rw [ENNReal.toReal_add (ENNReal.rpow_lt_top_of_nonneg hp0.le hf_fin.ne).ne
    (ENNReal.rpow_lt_top_of_nonneg hp0.le hg_fin.ne).ne] at hr
  simpa [lpqsNorm_def, ENNReal.toReal_rpow] using hr

/-- Extended Minkowski triangle inequality in `L^{p,q,s}(B_n)` for `1 ≤ p`. -/
theorem lpqsENorm_add_le {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (q s : ℝ)
    {f g : EuclideanSpace ℂ (Fin n) → ℂ} (hf : ContinuousOn f (Metric.ball 0 1))
    (hg : ContinuousOn g (Metric.ball 0 1)) :
    lpqsENorm p q s (f + g) ≤ lpqsENorm p q s f + lpqsENorm p q s g := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h1p : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  rw [lpqsENorm_def]
  refine iSup₂_le fun r hr ↦ ?_
  rw [lpqsSliceMean_def]
  refine iSup₂_le fun a ha ↦ ?_
  let w : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ≥0∞ := fun ξ ↦
    ENNReal.ofReal ((1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2)
      ^ s)
  have hw_meas : Measurable w :=
    ((continuous_ballAutomorphism_slice hr ha).rpow_const fun ξ ↦
      Or.inl (one_sub_ballAutomorphism_slice_pos hr ha ξ).ne').measurable.ennreal_ofReal
  let ν : Measure (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    (Complex.unitSphereMeasure n).withDensity w
  let F : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ≥0∞ := fun ξ ↦
    ENNReal.ofReal ‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖
  let G : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ≥0∞ := fun ξ ↦
    ENNReal.ofReal ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖
  have hcont_smul : Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      r • (ξ : EuclideanSpace ℂ (Fin n))) :=
    (continuous_const (y := r)).smul continuous_subtype_val
  have hF_meas : Measurable F :=
    (hf.comp_continuous hcont_smul
      (fun ξ ↦ smul_sphere_mem_ball hr ξ)).norm.measurable.ennreal_ofReal
  have hG_meas : Measurable G :=
    (hg.comp_continuous hcont_smul
      (fun ξ ↦ smul_sphere_mem_ball hr ξ)).norm.measurable.ennreal_ofReal
  have hrewrite : ∀ {h : EuclideanSpace ℂ (Fin n) → ℂ},
      ContinuousOn h (Metric.ball 0 1) →
      ∫⁻ ξ, ENNReal.ofReal (‖h (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
        (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s)
        ∂(Complex.unitSphereMeasure n) =
      ∫⁻ ξ, (ENNReal.ofReal ‖h (r • (ξ : EuclideanSpace ℂ (Fin n)))‖) ^ p ∂ν := by
    intro h hh
    have hm_h : Measurable (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        (ENNReal.ofReal ‖h (r • (ξ : EuclideanSpace ℂ (Fin n)))‖) ^ p) :=
      ((hh.comp_continuous hcont_smul
        (fun ξ ↦ smul_sphere_mem_ball hr ξ)).norm.measurable.ennreal_ofReal).pow_const p
    have heq :
        (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          ENNReal.ofReal (‖h (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
            (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s)) =
        fun ξ ↦ w ξ * (ENNReal.ofReal ‖h (r • (ξ : EuclideanSpace ℂ (Fin n)))‖) ^ p := by
      ext ξ
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) p),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, mul_comm]
    rw [heq, lintegral_withDensity_eq_lintegral_mul _ hw_meas hm_h]
    rfl
  have hfg_le :
      ∫⁻ ξ, (ENNReal.ofReal ‖(f + g) (r • (ξ : EuclideanSpace ℂ (Fin n)))‖) ^ p ∂ν ≤
      ∫⁻ ξ, (F + G) ξ ^ p ∂ν := by
    refine lintegral_mono fun ξ ↦ ENNReal.rpow_le_rpow ?_ hp0.le
    change ENNReal.ofReal ‖f (r • ↑ξ) + g (r • ↑ξ)‖ ≤
      ENNReal.ofReal ‖f (r • ↑ξ)‖ + ENNReal.ofReal ‖g (r • ↑ξ)‖
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
  have hmink := ENNReal.lintegral_Lp_add_le (μ := ν)
    hF_meas.aemeasurable hG_meas.aemeasurable hp
  have hslice_f :
      (ENNReal.ofReal ((1 - r ^ 2) ^ q) * ∫⁻ ξ, F ξ ^ p ∂ν) ^ (1 / p) ≤ lpqsENorm p q s f := by
    rw [← hrewrite hf, lpqsENorm_def]
    refine (le_biSup (fun b ↦ (ENNReal.ofReal ((1 - r ^ 2) ^ q) *
      ∫⁻ ξ, ENNReal.ofReal (‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
        (1 - ‖Complex.ballAutomorphism b (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s)
        ∂(Complex.unitSphereMeasure n)) ^ (1 / p)) ha).trans ?_
    rw [← lpqsSliceMean_def]
    exact le_biSup (fun t ↦ lpqsSliceMean p q s t f) hr
  have hslice_g :
      (ENNReal.ofReal ((1 - r ^ 2) ^ q) * ∫⁻ ξ, G ξ ^ p ∂ν) ^ (1 / p) ≤ lpqsENorm p q s g := by
    rw [← hrewrite hg, lpqsENorm_def]
    refine (le_biSup (fun b ↦ (ENNReal.ofReal ((1 - r ^ 2) ^ q) *
      ∫⁻ ξ, ENNReal.ofReal (‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
        (1 - ‖Complex.ballAutomorphism b (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s)
        ∂(Complex.unitSphereMeasure n)) ^ (1 / p)) ha).trans ?_
    rw [← lpqsSliceMean_def]
    exact le_biSup (fun t ↦ lpqsSliceMean p q s t g) hr
  calc (ENNReal.ofReal ((1 - r ^ 2) ^ q) *
          ∫⁻ ξ, ENNReal.ofReal (‖(f + g) (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
            (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s)
            ∂(Complex.unitSphereMeasure n)) ^ (1 / p)
      = (ENNReal.ofReal ((1 - r ^ 2) ^ q)) ^ (1 / p) *
          (∫⁻ ξ, (ENNReal.ofReal ‖(f + g) (r • (ξ : EuclideanSpace ℂ (Fin n)))‖) ^ p ∂ν) ^
            (1 / p) := by
          rw [hrewrite (hf.add hg), ENNReal.mul_rpow_of_nonneg _ _ h1p]
    _ ≤ (ENNReal.ofReal ((1 - r ^ 2) ^ q)) ^ (1 / p) *
          (∫⁻ ξ, (F + G) ξ ^ p ∂ν) ^ (1 / p) :=
          mul_le_mul_right (ENNReal.rpow_le_rpow hfg_le h1p) _
    _ ≤ (ENNReal.ofReal ((1 - r ^ 2) ^ q)) ^ (1 / p) *
          ((∫⁻ ξ, F ξ ^ p ∂ν) ^ (1 / p) + (∫⁻ ξ, G ξ ^ p ∂ν) ^ (1 / p)) :=
          mul_le_mul_right hmink _
    _ = (ENNReal.ofReal ((1 - r ^ 2) ^ q) * ∫⁻ ξ, F ξ ^ p ∂ν) ^ (1 / p) +
          (ENNReal.ofReal ((1 - r ^ 2) ^ q) * ∫⁻ ξ, G ξ ^ p ∂ν) ^ (1 / p) := by
          rw [mul_add, ← ENNReal.mul_rpow_of_nonneg _ _ h1p,
            ← ENNReal.mul_rpow_of_nonneg _ _ h1p]
    _ ≤ lpqsENorm p q s f + lpqsENorm p q s g := add_le_add hslice_f hslice_g

/-- Real triangle inequality `lpqsNorm p q s (f + g) ≤ lpqsNorm p q s f + lpqsNorm p q s g` for
`1 ≤ p` and finite extended norms. -/
theorem lpqsNorm_add_le {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (q s : ℝ)
    {f g : EuclideanSpace ℂ (Fin n) → ℂ} (hf : ContinuousOn f (Metric.ball 0 1))
    (hg : ContinuousOn g (Metric.ball 0 1))
    (hf_fin : lpqsENorm p q s f < ⊤) (hg_fin : lpqsENorm p q s g < ⊤) :
    lpqsNorm p q s (f + g) ≤ lpqsNorm p q s f + lpqsNorm p q s g := by
  have hle := lpqsENorm_add_le hp q s hf hg
  have htop : lpqsENorm p q s f + lpqsENorm p q s g ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hf_fin.ne, hg_fin.ne⟩
  have hr := ENNReal.toReal_mono htop hle
  rw [ENNReal.toReal_add hf_fin.ne hg_fin.ne] at hr
  simpa only [← lpqsNorm_def] using hr

/-- Upper bound on a slice integral for `L^{p,q,s}(B_n)` in terms of `lpqsNorm`. -/
theorem slice_integral_le_lpqsNorm_rpow {n : ℕ} {p : ℝ} (hp : 0 < p) {q s : ℝ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : ContinuousOn f (Metric.ball 0 1))
    (hfin : lpqsENorm p q s f < ⊤) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1) :
    (1 - r ^ 2) ^ q * ∫ ξ, ‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
        (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
        ∂(Complex.unitSphereMeasure n) ≤
      (lpqsNorm p q s f) ^ p := by
  have hint := integrable_hpqs_slice hp s hr ha hf
  have hnn : 0 ≤ᵐ[Complex.unitSphereMeasure n]
      fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
          (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s :=
    ae_of_all _ fun ξ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
      (Real.rpow_nonneg (one_sub_ballAutomorphism_slice_pos hr ha ξ).le s)
  have hofReal :
      ENNReal.ofReal ((1 - r ^ 2) ^ q *
        ∫ ξ, ‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
          (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
          ∂(Complex.unitSphereMeasure n)) ≤
      (lpqsENorm p q s f) ^ p := by
    have h1r : 0 ≤ (1 - r ^ 2) ^ q := Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) q
    rw [ENNReal.ofReal_mul h1r, ofReal_integral_eq_lintegral_ofReal hint hnn]
    have hslice :
        ENNReal.ofReal ((1 - r ^ 2) ^ q) *
          ∫⁻ ξ, ENNReal.ofReal (‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
            (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s)
            ∂(Complex.unitSphereMeasure n) ≤
        (lpqsSliceMean p q s r f) ^ p := by
      rw [lpqsSliceMean_rpow_eq hp]
      exact le_biSup (fun b ↦ ENNReal.ofReal ((1 - r ^ 2) ^ q) *
        ∫⁻ ξ, ENNReal.ofReal (‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
          (1 - ‖Complex.ballAutomorphism b (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s)
          ∂(Complex.unitSphereMeasure n)) ha
    exact hslice.trans (ENNReal.rpow_le_rpow
      (by rw [lpqsENorm_def]; exact le_biSup (fun t ↦ lpqsSliceMean p q s t f) hr) hp.le)
  have htop : (lpqsENorm p q s f) ^ p ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hp.le hfin.ne).ne
  have hreal := ENNReal.toReal_mono htop hofReal
  have hlhs_nn : 0 ≤ (1 - r ^ 2) ^ q *
      ∫ ξ, ‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
        (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
        ∂(Complex.unitSphereMeasure n) :=
    mul_nonneg (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) q) (integral_nonneg_of_ae hnn)
  rwa [ENNReal.toReal_ofReal hlhs_nn, ← ENNReal.toReal_rpow, ← lpqsNorm_def] at hreal

/-- Upper bound on `lpqsENorm` from a uniform Bochner slice bound on `r ∈ [0, 1)`, `a ∈ B_n`. -/
theorem lpqsENorm_le_of_forall_slice_le {n : ℕ} {p : ℝ} (hp : 0 < p) {q s M : ℝ} (hM : 0 ≤ M)
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : ContinuousOn f (Metric.ball 0 1))
    (hbound : ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      (1 - r ^ 2) ^ q * ∫ ξ, ‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
          (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
          ∂(Complex.unitSphereMeasure n) ≤ M ^ p) :
    lpqsENorm p q s f ≤ ENNReal.ofReal M := by
  have h1p : 0 ≤ 1 / p := (one_div_pos.mpr hp).le
  rw [lpqsENorm_def]
  refine iSup₂_le fun r hr ↦ ?_
  rw [lpqsSliceMean_def]
  refine iSup₂_le fun a ha ↦ ?_
  have hint := integrable_hpqs_slice hp s hr ha hf
  have hnn : 0 ≤ᵐ[Complex.unitSphereMeasure n]
      fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
          (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s :=
    ae_of_all _ fun ξ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
      (Real.rpow_nonneg (one_sub_ballAutomorphism_slice_pos hr ha ξ).le s)
  have h1r : 0 ≤ (1 - r ^ 2) ^ q := Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) q
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← ENNReal.ofReal_mul h1r]
  calc (ENNReal.ofReal ((1 - r ^ 2) ^ q *
          ∫ ξ, ‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
            (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
            ∂(Complex.unitSphereMeasure n))) ^ (1 / p)
      ≤ (ENNReal.ofReal (M ^ p)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hbound r hr a ha)) h1p
    _ = ENNReal.ofReal ((M ^ p) ^ (1 / p)) :=
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hM p) h1p
    _ = ENNReal.ofReal M := by
        rw [← Real.rpow_mul hM, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Upper bound on a Hardy-space slice integral by `(hardyNorm p f) ^ p`. -/
theorem slice_integral_le_hardyNorm_rpow {n : ℕ} {p : ℝ} (hp : 0 < p)
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : ContinuousOn f (Metric.ball 0 1))
    (hfin : hardyENorm p f < ⊤) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    ∫ ξ, ‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(Complex.unitSphereMeasure n) ≤
      (hardyNorm p f) ^ p := by
  rw [← lpqsENorm_zero_zero_eq_hardyENorm] at hfin
  have h := slice_integral_le_lpqsNorm_rpow hp hf hfin hr (Metric.mem_ball_self zero_lt_one)
  simpa [Real.rpow_zero, lpqsNorm_zero_zero_eq_hardyNorm] using h

/-- Expanded Möbius weight identity on `S_n`:
`(1 - ‖ballAutomorphism a (r • ξ)‖ ^ 2) ^ s =
  (1 - r ^ 2) ^ s * (1 - ‖a‖ ^ 2) ^ s / ‖1 - ⟪r • ξ, a⟫_ℂ‖ ^ (2 * s)`. -/
theorem one_sub_norm_sq_ballAutomorphism_rpow_eq {n : ℕ} {a : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ Metric.ball 0 1) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (s : ℝ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s =
      (1 - r ^ 2) ^ s * (1 - ‖a‖ ^ 2) ^ s /
        ‖1 - ⟪r • (ξ : EuclideanSpace ℂ (Fin n)), a⟫_ℂ‖ ^ (2 * s) := by
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hrξ_norm : ‖r • (ξ : EuclideanSpace ℂ (Fin n))‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_of_nonneg hr.1]
  have hrξ_le : ‖r • (ξ : EuclideanSpace ℂ (Fin n))‖ ≤ 1 := hrξ_norm.symm ▸ hr.2.le
  rw [Complex.one_sub_norm_sq_ballAutomorphism_closedBall ha_lt hrξ_le, hrξ_norm]
  have hstar : ‖1 - ⟪a, r • (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ =
      ‖1 - ⟪r • (ξ : EuclideanSpace ℂ (Fin n)), a⟫_ℂ‖ := by
    rw [← Complex.norm_conj]
    congr 1
    rw [map_sub, map_one, inner_conj_symm]
  have h1a : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hden : 0 ≤ ‖1 - ⟪r • (ξ : EuclideanSpace ℂ (Fin n)), a⟫_ℂ‖ := norm_nonneg _
  rw [hstar, Real.div_rpow (mul_nonneg h1a h1r) (sq_nonneg _), Real.mul_rpow h1a h1r,
    ← Real.rpow_natCast ‖1 - ⟪r • (ξ : EuclideanSpace ℂ (Fin n)), a⟫_ℂ‖ 2,
    ← Real.rpow_mul hden, Nat.cast_ofNat, mul_comm (2 : ℝ) s, mul_comm ((1 - ‖a‖ ^ 2) ^ s)]

end SpaceNormProperties

end Papers.arxiv_2505_08661
