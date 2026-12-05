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

public import Papers.arxiv_2508_20290.ValueChangeProps
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.UniformSpace.Compact

/-!
# Integral Value Change Distance: Continuity, Integrability, Metric Properties, and Example 3

This module formalizes the analytic properties of Integral Value Change (`IVC`) and the `IVC`
distance (`Dist_IVC`) from Section 5 of Xie–Zhou–Zhou (`arXiv:2508.20290v1`):

1. **Uniform continuity and integrability**: for any function `f` continuous on `closedBox a b`
   (with `∀ i, a i ≤ b i`):
   - at any fixed `x ∈ closedBox a b`, `L ↦ valueChange a b L f x` is continuous on `Set.Ici 0`,
     hence `IntervalIntegrable` on `[L_min, L_max]` for `0 ≤ L_min ≤ L_max`;
   - at any fixed `L ≥ 0`, `x ↦ valueChange a b L f x` is continuous on `closedBox a b`, hence
     `x ↦ integralVC a b L_min L_max f x` is continuous on `closedBox a b` (and therefore
     `IntegrableOn (closedBox a b) volume`).
2. **Four fundamental metric properties of `Dist_IVC`** (`ex_article.tex:718-752`, corrected to
   `EqOn` constant equality on `closedBox a b`):
   - nonnegativity and finiteness (`0 ≤ ivcDist ...`, plus explicit finite upper bound),
   - definiteness up to additive constant on `closedBox a b`
     (`ivcDist = 0 ↔ ∃ C, ∀ x ∈ closedBox a b, f₁ x = f₂ x + C`),
   - symmetry (`ivcDist f₁ f₂ = ivcDist f₂ f₁`),
   - triangle inequality (`ivcDist f₁ f₃ ≤ ivcDist f₁ f₂ + ivcDist f₂ f₃`).
3. **Quotient metric modulo constants**: induces a canonical `PseudoMetricSpace` on
   `BoxContinuous a b` and a `MetricSpace` on its quotient modulo additive constants on
   `closedBox a b`.
4. **Example 3 (`\label{eg3}`, `ex_article.tex:676-682, 754-756`)**: exact `VC_L` calculation
   for `f(x) = 10x` minus the four pre-processing baselines `ψ_A(x) = -100x`, `ψ_B(x) = 100x`,
   `ψ_C(x) = -10x`, `ψ_D(x) = 0`, and the strict `IVC` distance ordering
   `Dist_IVC(f, ψ_A) > Dist_IVC(f, ψ_B) > Dist_IVC(f, ψ_C) > Dist_IVC(f, ψ_D)`.

## Source correspondence

- `ex_article.tex:676-682, 754-756`: `eg3Target`, `eg3PreA`, `eg3PreB`, `eg3PreC`,
  `eg3PreD`, `valueChange1D_eg3_interior`, `ivcDist1D_eg3_strict_ordering`.
- `ex_article.tex:718-752` (Theorem on the four properties of `Dist_IVC`):
  `ivcDist_nonneg`, `ivcDist_le_box_volume_mul_diam`, `ivcDist_eq_zero_iff_exists_add_const`,
  `ivcDist_comm`, `ivcDist_triangle`, `BoxContinuous`, `instPseudoMetricSpaceBoxContinuous`,
  `BoxModConst`, `instMetricSpaceBoxModConst`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2508_20290/Errata.lean` for the
restriction of `f₁ = f₂ + C` to `closedBox a b` (versus global equality on `ℝ^n`), plus the
missing `0 ≤ L_min < L_max` and `a i < b i` assumptions in `ex_article.tex:718-743`.
-/

public section

namespace Papers.arxiv_2508_20290

open Filter Metric MeasureTheory Set Topology

section ContinuityAndIntegrability

variable {n : ℕ}

private lemma valueChange_box_uniformContinuous_pair {a b : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℝ} (hf : ContinuousOn f (closedBox a b)) :
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃L₁ L₂ : ℝ⦄, 0 ≤ L₁ → 0 ≤ L₂ → |L₁ - L₂| < δ →
      ∀ ⦃x₁ x₂ : Fin n → ℝ⦄, x₁ ∈ closedBox a b → x₂ ∈ closedBox a b → dist x₁ x₂ < δ →
      |valueChange a b L₁ f x₁ - valueChange a b L₂ f x₂| < ε := by
  have hunif : UniformContinuousOn f (closedBox a b) :=
    (isCompact_closedBox a b).uniformContinuousOn_of_continuous hf
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 4) (by linarith)
  refine ⟨δ / 2, by linarith, fun L₁ L₂ hL₁ hL₂ hL x₁ x₂ hx₁ hx₂ hx ↦ ?_⟩
  have h_one_side : ∀ ⦃L L' : ℝ⦄, 0 ≤ L → 0 ≤ L' → |L - L'| < δ / 2 →
      ∀ ⦃x x' : Fin n → ℝ⦄, x ∈ closedBox a b → x' ∈ closedBox a b → dist x x' < δ / 2 →
      valueChange a b L f x ≤ valueChange a b L' f x' + ε / 2 := by
    intro L L' hL_nn hL'_nn hLL' x x' hx_box hx'_box hxx'
    have hbdd_all : Bornology.IsBounded (f '' closedBox a b) :=
      ((isCompact_closedBox a b).image_of_continuousOn hf).isBounded
    refine valueChange_le_of_forall
      (add_nonneg (valueChange_nonneg a b L' f x') (by linarith)) fun y₁ hy₁ y₂ hy₂ ↦ ?_
    have hclamp : ∀ y ∈ closedBox a b ∩ localBox x fun _ ↦ L,
        ∃ z ∈ closedBox a b ∩ localBox x' fun _ ↦ L', dist y z < δ := by
      intro y hy
      let z : Fin n → ℝ := fun i ↦ min (x' i + L' / 2) (max (x' i - L' / 2) (y i))
      have hz_box : z ∈ closedBox a b := mem_closedBox.mpr fun i ↦ by
        have hyi := mem_closedBox.mp hy.1 i
        have hxi' := mem_closedBox.mp hx'_box i
        have hi_lo : x' i - L' / 2 ≤ x' i + L' / 2 := by linarith
        refine ⟨?_, ?_⟩
        · dsimp [z]
          exact le_min (by linarith [hxi'.1]) (le_max_of_le_right hyi.1)
        · dsimp [z]
          exact min_le_of_right_le (max_le (by linarith [hxi'.2]) hyi.2)
      have hz_loc : z ∈ localBox x' fun _ ↦ L' := mem_localBox.mpr fun i ↦ by
        have hi_lo : x' i - L' / 2 ≤ x' i + L' / 2 := by linarith
        dsimp [z]
        exact ⟨le_min hi_lo (le_max_left _ _), min_le_left _ _⟩
      have hz_dist : dist y z < δ := by
        rw [dist_pi_lt_iff hδ_pos]
        intro i
        have hyi := mem_localBox.mp hy.2 i
        have hxi_dist : |x i - x' i| < δ / 2 := by
          simpa only [Real.dist_eq] using (dist_pi_lt_iff (by linarith : 0 < δ / 2)).mp hxx' i
        have hL_half : |L / 2 - L' / 2| < δ / 4 := by
          rw [show L / 2 - L' / 2 = (L - L') / 2 by ring, abs_div,
            abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
          linarith
        have hxi_bounds : x' i - L' / 2 - (|x i - x' i| + |L / 2 - L' / 2|) ≤ y i ∧
            y i ≤ x' i + L' / 2 + (|x i - x' i| + |L / 2 - L' / 2|) := by
          have ha1 := abs_le.mp (le_refl |x i - x' i|)
          have ha2 := abs_le.mp (le_refl |L / 2 - L' / 2|)
          exact ⟨by linarith [hyi.1, ha1.1, ha2.1], by linarith [hyi.2, ha1.2, ha2.2]⟩
        rw [Real.dist_eq]
        have hz_le : |y i - z i| ≤ |x i - x' i| + |L / 2 - L' / 2| := by
          have hlo : x' i - L' / 2 ≤ x' i + L' / 2 := by linarith
          by_cases h1 : y i < x' i - L' / 2
          · have hz_eq : z i = x' i - L' / 2 := by
              dsimp [z]
              rw [max_eq_left h1.le, min_eq_right hlo]
            rw [hz_eq, abs_of_neg (by linarith)]
            linarith [hxi_bounds.1]
          · push Not at h1
            by_cases h2 : x' i + L' / 2 < y i
            · have hz_eq : z i = x' i + L' / 2 := by
                dsimp [z]
                rw [max_eq_right h1, min_eq_left h2.le]
              rw [hz_eq, abs_of_pos (by linarith)]
              linarith [hxi_bounds.2]
            · push Not at h2
              have hz_eq : z i = y i := by
                dsimp [z]
                rw [max_eq_right h1, min_eq_right h2]
              rw [hz_eq, sub_self, abs_zero]
              positivity
        linarith
      exact ⟨z, ⟨hz_box, hz_loc⟩, hz_dist⟩
    obtain ⟨z₁, hz₁, hdz₁⟩ := hclamp y₁ hy₁
    obtain ⟨z₂, hz₂, hdz₂⟩ := hclamp y₂ hy₂
    have hf1 : |f y₁ - f z₁| < ε / 4 := by
      simpa only [Real.dist_eq] using hδ y₁ hy₁.1 z₁ hz₁.1 hdz₁
    have hf2 : |f y₂ - f z₂| < ε / 4 := by
      simpa only [Real.dist_eq] using hδ y₂ hy₂.1 z₂ hz₂.1 hdz₂
    have hvc' : |f z₁ - f z₂| ≤ valueChange a b L' f x' :=
      abs_sub_le_valueChange hbdd_all hz₁ hz₂
    have htri : |f y₁ - f y₂| ≤ |f y₁ - f z₁| + |f z₁ - f z₂| + |f z₂ - f y₂| := by
      calc
        |f y₁ - f y₂| = |(f y₁ - f z₁) + ((f z₁ - f z₂) + (f z₂ - f y₂))| := by ring_nf
        _ ≤ |f y₁ - f z₁| + |(f z₁ - f z₂) + (f z₂ - f y₂)| := abs_add_le _ _
        _ ≤ |f y₁ - f z₁| + (|f z₁ - f z₂| + |f z₂ - f y₂|) :=
            add_le_add le_rfl (abs_add_le _ _)
        _ = |f y₁ - f z₁| + |f z₁ - f z₂| + |f z₂ - f y₂| := by ring
    rw [abs_sub_comm (f z₂) (f y₂)] at htri
    linarith
  have h1 := h_one_side hL₁ hL₂ hL hx₁ hx₂ hx
  have h2 := h_one_side hL₂ hL₁ (by simpa only [abs_sub_comm] using hL) hx₂ hx₁
    (by simpa only [dist_comm] using hx)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- For `f` continuous on `closedBox a b` and any point `x ∈ closedBox a b`, the scale profile
`L ↦ valueChange a b L f x` is continuous on `Set.Ici 0`. -/
theorem continuousOn_valueChange_scale {a b : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℝ} (hf : ContinuousOn f (closedBox a b))
    {x : Fin n → ℝ} (hx : x ∈ closedBox a b) :
    ContinuousOn (fun L ↦ valueChange a b L f x) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro L hL ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := valueChange_box_uniformContinuous_pair hf ε hε
  refine ⟨δ, hδ_pos, fun L' hL' hdist ↦ ?_⟩
  simpa only [Real.dist_eq] using
    hδ hL' hL (by simpa only [Real.dist_eq] using hdist) hx hx (by simp [dist_self, hδ_pos])

/-- For `f` continuous on `closedBox a b` and `0 ≤ L_min ≤ L_max`, `L ↦ valueChange a b L f x`
is `IntervalIntegrable` on `[L_min, L_max]` at every `x ∈ closedBox a b`. -/
theorem intervalIntegrable_valueChange_scale {a b : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℝ} (hf : ContinuousOn f (closedBox a b))
    {L_min L_max : ℝ} (hLmin : 0 ≤ L_min) (hL : L_min ≤ L_max)
    {x : Fin n → ℝ} (hx : x ∈ closedBox a b) :
    IntervalIntegrable (fun L ↦ valueChange a b L f x) volume L_min L_max := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hL]
  exact (continuousOn_valueChange_scale hf hx).mono fun L hL' ↦ hLmin.trans hL'.1

/-- For `f` continuous on `closedBox a b` and fixed scale `L ≥ 0`, `x ↦ valueChange a b L f x`
is continuous on `closedBox a b`. -/
theorem continuousOn_valueChange_point {a b : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℝ} (hf : ContinuousOn f (closedBox a b)) {L : ℝ} (hL : 0 ≤ L) :
    ContinuousOn (fun x ↦ valueChange a b L f x) (closedBox a b) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := valueChange_box_uniformContinuous_pair hf ε hε
  refine ⟨δ, hδ_pos, fun x' hx' hdist ↦ ?_⟩
  simpa only [Real.dist_eq] using
    hδ hL hL (by simpa only [sub_self, abs_zero] using hδ_pos) hx' hx hdist

/-- For `f` continuous on `closedBox a b` and `0 ≤ L_min ≤ L_max`, `x ↦ integralVC ... f x` is
continuous on `closedBox a b`. -/
theorem continuousOn_integralVC {a b : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℝ} (hf : ContinuousOn f (closedBox a b))
    {L_min L_max : ℝ} (hLmin : 0 ≤ L_min) (hL : L_min ≤ L_max) :
    ContinuousOn (fun x ↦ integralVC a b L_min L_max f x) (closedBox a b) := by
  by_cases heq : L_min = L_max
  · subst heq
    have hconst : (fun x ↦ integralVC a b L_min L_min f x) = fun _ ↦ 0 := by
      ext x
      simp only [integralVC_def, sub_self, inv_zero, zero_mul]
    rw [hconst]
    exact continuousOn_const
  · have hL_lt : L_min < L_max := lt_of_le_of_ne hL heq
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    have hdiff_pos : 0 < L_max - L_min := sub_pos.mpr hL_lt
    obtain ⟨δ, hδ_pos, hδ⟩ := valueChange_box_uniformContinuous_pair hf (ε / 2) (by linarith)
    refine ⟨δ, hδ_pos, fun x' hx' hdist ↦ ?_⟩
    have hi1 : IntervalIntegrable (fun L ↦ valueChange a b L f x') volume L_min L_max :=
      intervalIntegrable_valueChange_scale hf hLmin hL hx'
    have hi2 : IntervalIntegrable (fun L ↦ valueChange a b L f x) volume L_min L_max :=
      intervalIntegrable_valueChange_scale hf hLmin hL hx
    rw [Real.dist_eq, integralVC_def, integralVC_def, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hdiff_pos), ← intervalIntegral.integral_sub hi1 hi2]
    have hbound : ∀ L ∈ Set.uIcc L_min L_max,
        ‖valueChange a b L f x' - valueChange a b L f x‖ ≤ ε / 2 := fun L hLu ↦ by
      rw [Set.uIcc_of_le hL] at hLu
      have hLnn : 0 ≤ L := hLmin.trans hLu.1
      have hlt := hδ hLnn hLnn (by simpa only [sub_self, abs_zero] using hδ_pos) hx' hx hdist
      simpa only [Real.norm_eq_abs] using hlt.le
    have hint_le : |∫ L in L_min..L_max,
        (valueChange a b L f x' - valueChange a b L f x)| ≤ (ε / 2) * |L_max - L_min| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        fun L hLu ↦ hbound L (Set.uIoc_subset_uIcc hLu)
    rw [abs_of_pos hdiff_pos] at hint_le
    calc
      (L_max - L_min)⁻¹ *
          |∫ L in L_min..L_max, (valueChange a b L f x' - valueChange a b L f x)|
          ≤ (L_max - L_min)⁻¹ * ((ε / 2) * (L_max - L_min)) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hdiff_pos.le)
      _ = ε / 2 := by field_simp [hdiff_pos.ne']
      _ < ε := by linarith

/-- For `f` continuous on `closedBox a b` and `0 ≤ L_min ≤ L_max`, `x ↦ integralVC ... f x` is
Lebesgue integrable (`IntegrableOn`) on `closedBox a b`. -/
theorem integrableOn_integralVC {a b : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℝ} (hf : ContinuousOn f (closedBox a b))
    {L_min L_max : ℝ} (hLmin : 0 ≤ L_min) (hL : L_min ≤ L_max) :
    IntegrableOn (fun x ↦ integralVC a b L_min L_max f x) (closedBox a b) volume :=
  (continuousOn_integralVC hf hLmin hL).integrableOn_compact (isCompact_closedBox a b)

end ContinuityAndIntegrability

section IVCDistanceProperties

variable {n : ℕ}

/-- Property 1 (Nonnegativity and finiteness, `ex_article.tex:725`):
for any continuous functions `f₁, f₂` on `closedBox a b` and `0 ≤ L_min ≤ L_max`,
`0 ≤ ivcDist a b L_min L_max f₁ f₂` and it is bounded above by the finite constant
`volume.real (closedBox a b) * Metric.diam ((fun y ↦ f₁ y - f₂ y) '' closedBox a b)`. -/
theorem ivcDist_le_box_volume_mul_diam {a b : Fin n → ℝ}
    {L_min L_max : ℝ} (hLmin : 0 ≤ L_min) (hL : L_min ≤ L_max)
    {f₁ f₂ : (Fin n → ℝ) → ℝ} (hf₁ : ContinuousOn f₁ (closedBox a b))
    (hf₂ : ContinuousOn f₂ (closedBox a b)) :
    ivcDist a b L_min L_max f₁ f₂ ≤
      volume.real (closedBox a b) *
        Metric.diam ((fun y ↦ f₁ y - f₂ y) '' closedBox a b) := by
  have hdiff : ContinuousOn (fun y ↦ f₁ y - f₂ y) (closedBox a b) := hf₁.sub hf₂
  have hbdd : Bornology.IsBounded ((fun y ↦ f₁ y - f₂ y) '' closedBox a b) :=
    ((isCompact_closedBox a b).image_of_continuousOn hdiff).isBounded
  set D := Metric.diam ((fun y ↦ f₁ y - f₂ y) '' closedBox a b)
  have hint : IntegrableOn (fun x ↦ integralVC a b L_min L_max (fun y ↦ f₁ y - f₂ y) x)
      (closedBox a b) volume :=
    integrableOn_integralVC hdiff hLmin hL
  have hvol_lt : volume (closedBox a b) < ⊤ :=
    (isCompact_closedBox a b).measure_lt_top
  have : Fact (volume (closedBox a b) < ⊤) := ⟨hvol_lt⟩
  have hconst_int : IntegrableOn (fun _ : Fin n → ℝ ↦ D) (closedBox a b) volume :=
    integrableOn_const (hs := hvol_lt.ne)
  have hpt : ∀ x ∈ closedBox a b,
      integralVC a b L_min L_max (fun y ↦ f₁ y - f₂ y) x ≤ D := fun x hx ↦ by
    by_cases heq : L_min = L_max
    · subst heq
      simp only [integralVC_def, sub_self, inv_zero, zero_mul]
      exact Metric.diam_nonneg
    · have hL_lt : L_min < L_max := lt_of_le_of_ne hL heq
      have hdiff_pos : 0 < L_max - L_min := sub_pos.mpr hL_lt
      rw [integralVC_def]
      have hle_L : ∀ L ∈ Set.uIcc L_min L_max,
          valueChange a b L (fun y ↦ f₁ y - f₂ y) x ≤ D := fun L _ ↦
        valueChange_le_diam_box hbdd L x
      have hint_vc : IntervalIntegrable (fun L ↦ valueChange a b L (fun y ↦ f₁ y - f₂ y) x)
          volume L_min L_max :=
        intervalIntegrable_valueChange_scale hdiff hLmin hL hx
      have hint_D : IntervalIntegrable (fun _ : ℝ ↦ D) volume L_min L_max :=
        intervalIntegrable_const
      have hmono := intervalIntegral.integral_mono_on hL hint_vc hint_D fun L hLu ↦
        hle_L L (by simpa only [Set.uIcc_of_le hL] using hLu)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      calc
        (L_max - L_min)⁻¹ * ∫ L in L_min..L_max, valueChange a b L (fun y ↦ f₁ y - f₂ y) x
            ≤ (L_max - L_min)⁻¹ * ((L_max - L_min) * D) :=
              mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hdiff_pos.le)
        _ = D := by field_simp [hdiff_pos.ne']
  rw [ivcDist_def]
  have hmono_box := setIntegral_mono_on hint hconst_int (measurableSet_closedBox a b) hpt
  simpa only [setIntegral_const, smul_eq_mul] using hmono_box

/-- Auxiliary lemma: if `g` is continuous on `closedBox a b` with `∀ i, a i < b i` and
`0 ≤ L_min < L_max` (`0 < L_max`), and `ivcDist` vanishes, then `g` is constant on
`closedBox a b`. -/
private lemma eq_const_on_closedBox_of_ivcDist_eq_zero {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {L_min L_max : ℝ} (hLmin : 0 ≤ L_min) (hL_lt : L_min < L_max)
    {g : (Fin n → ℝ) → ℝ} (hg : ContinuousOn g (closedBox a b))
    (hzero : ∫ x in closedBox a b, integralVC a b L_min L_max g x = 0) :
    ∃ C : ℝ, ∀ x ∈ closedBox a b, g x = C := by
  have hint : IntegrableOn (fun x ↦ integralVC a b L_min L_max g x) (closedBox a b) volume :=
    integrableOn_integralVC hg hLmin hL_lt.le
  have hnn : 0 ≤ᵐ[volume.restrict (closedBox a b)] fun x ↦ integralVC a b L_min L_max g x :=
    ae_of_all _ fun x ↦ integralVC_nonneg a b hL_lt.le g x
  have hae : (fun x ↦ integralVC a b L_min L_max g x) =ᵐ[volume.restrict (closedBox a b)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero
  have hivc_zero : ∀ x ∈ closedBox a b, integralVC a b L_min L_max g x = 0 := by
    intro x hx
    have hcont : ContinuousOn (fun y ↦ integralVC a b L_min L_max g y) (closedBox a b) :=
      continuousOn_integralVC hg hLmin hL_lt.le
    by_contra hx0
    obtain ⟨r, hr_pos, hrU⟩ := Metric.continuousOn_iff.mp hcont x hx
      |integralVC a b L_min L_max g x| (abs_pos.mpr hx0)
    let lo : Fin n → ℝ := fun i ↦ max (a i) (x i - r / 2)
    let hi : Fin n → ℝ := fun i ↦ min (b i) (x i + r / 2)
    have hlo_lt_hi : ∀ i, lo i < hi i := fun i ↦ by
      have hxi := mem_closedBox.mp hx i
      dsimp [lo, hi]
      exact max_lt_iff.mpr
        ⟨lt_min_iff.mpr ⟨hab i, by linarith [hxi.1]⟩,
         lt_min_iff.mpr ⟨by linarith [hxi.2], by linarith⟩⟩
    have hsub_box : closedBox lo hi ⊆ closedBox a b := fun y hy ↦ by
      have hyi := mem_closedBox.mp hy
      exact mem_closedBox.mpr fun i ↦
        ⟨le_trans (le_max_left _ _) (hyi i).1, le_trans (hyi i).2 (min_le_left _ _)⟩
    have hUne : ∀ y ∈ closedBox lo hi, integralVC a b L_min L_max g y ≠ 0 := fun y hy ↦ by
      have hyi := mem_closedBox.mp hy
      have hdist : dist y x < r := by
        rw [dist_pi_lt_iff hr_pos]
        intro i
        rw [Real.dist_eq, abs_lt]
        have hlo_ge : x i - r / 2 ≤ lo i := le_max_right _ _
        have hi_le : hi i ≤ x i + r / 2 := min_le_right _ _
        exact ⟨by linarith [(hyi i).1, hlo_ge], by linarith [(hyi i).2, hi_le]⟩
      have hd := hrU y (hsub_box hy) hdist
      intro hy0
      rw [hy0, Real.dist_eq, zero_sub, abs_neg] at hd
      exact lt_irrefl _ hd
    have hvol_pos : 0 < volume.restrict (closedBox a b) (closedBox lo hi) := by
      rw [Measure.restrict_apply (measurableSet_closedBox lo hi),
        Set.inter_eq_self_of_subset_left hsub_box, closedBox_eq_Icc, Real.volume_Icc_pi]
      exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hlo_lt_hi i))).ne')
    have hnull : volume.restrict (closedBox a b) {y | integralVC a b L_min L_max g y ≠ 0} = 0 :=
      ae_iff.mp hae
    exact hvol_pos.ne' (measure_mono_null (fun y hy ↦ hUne y hy) hnull)
  have hvc_zero : ∀ x ∈ closedBox a b, ∀ L ∈ Set.Icc L_min L_max,
      valueChange a b L g x = 0 := by
    intro x hx
    have hivc0 := hivc_zero x hx
    rw [integralVC_def, mul_eq_zero] at hivc0
    have hinv_ne : (L_max - L_min)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hL_lt.ne')
    rcases hivc0 with hinv | hint0
    · exact (hinv_ne hinv).elim
    · have hi : IntervalIntegrable (fun L ↦ valueChange a b L g x) volume L_min L_max :=
        intervalIntegrable_valueChange_scale hg hLmin hL_lt.le hx
      have hnnL : 0 ≤ᵐ[volume.restrict (Set.Ioc L_min L_max ∪ Set.Ioc L_max L_min)]
          fun L ↦ valueChange a b L g x :=
        ae_of_all _ fun L ↦ valueChange_nonneg a b L g x
      have haeL := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hnnL hi).mp hint0
      have hcontL : ContinuousOn (fun L ↦ valueChange a b L g x) (Set.Icc L_min L_max) :=
        (continuousOn_valueChange_scale hg hx).mono fun L hL ↦ hLmin.trans hL.1
      intro L hL_mem
      by_contra hL0
      obtain ⟨r, hr_pos, hrU⟩ := Metric.continuousOn_iff.mp hcontL L hL_mem
        |valueChange a b L g x| (abs_pos.mpr hL0)
      let loL := max L_min (L - r / 2)
      let hiL := min L_max (L + r / 2)
      have hlo_lt : loL < hiL := max_lt_iff.mpr
        ⟨lt_min_iff.mpr ⟨hL_lt, by linarith [hL_mem.1]⟩,
         lt_min_iff.mpr ⟨by linarith [hL_mem.2], by linarith⟩⟩
      have hsubL : Set.Ioc loL hiL ⊆
          (Set.Ioc L_min L_max ∪ Set.Ioc L_max L_min) ∩
            {t | valueChange a b t g x ≠ 0} := fun t ht ↦ by
        have ht_in : t ∈ Set.Icc L_min L_max :=
          ⟨le_trans (le_max_left _ _) ht.1.le, le_trans ht.2 (min_le_left _ _)⟩
        have ht_dist : dist t L < r := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [ht.1, le_max_right L_min (L - r / 2)],
            by linarith [ht.2, min_le_right L_max (L + r / 2)]⟩
        have ht_ne : valueChange a b t g x ≠ 0 := by
          have hd := hrU t ht_in ht_dist
          intro ht0
          rw [ht0, Real.dist_eq, zero_sub, abs_neg] at hd
          exact lt_irrefl _ hd
        exact ⟨Or.inl ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, le_trans ht.2 (min_le_left _ _)⟩,
          ht_ne⟩
      have hvolL_pos :
          0 < volume.restrict (Set.Ioc L_min L_max ∪ Set.Ioc L_max L_min) (Set.Ioc loL hiL) := by
        rw [Measure.restrict_apply measurableSet_Ioc,
          Set.inter_eq_self_of_subset_left (hsubL.trans Set.inter_subset_left), Real.volume_Ioc]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlo_lt)
      have hnullL :
          volume.restrict (Set.Ioc L_min L_max ∪ Set.Ioc L_max L_min)
            {t | valueChange a b t g x ≠ 0} = 0 := ae_iff.mp haeL
      exact hvolL_pos.ne' (measure_mono_null (hsubL.trans Set.inter_subset_right) hnullL)
  have hLmax_pos : 0 < L_max := lt_of_le_of_lt hLmin hL_lt
  have hbdd_g : Bornology.IsBounded (g '' closedBox a b) :=
    ((isCompact_closedBox a b).image_of_continuousOn hg).isBounded
  have hloc_const : ∀ x ∈ closedBox a b, ∀ y ∈ closedBox a b,
      dist x y ≤ L_max / 2 → g x = g y := by
    intro x hx y hy hdist
    have hy_loc : y ∈ localBox x (fun _ ↦ L_max) := by
      rw [localBox_const_eq_closedBall x hLmax_pos.le, Metric.mem_closedBall]
      simpa only [dist_comm] using hdist
    have hx_loc : x ∈ localBox x (fun _ ↦ L_max) := self_mem_localBox fun _ ↦ hLmax_pos.le
    have hdiff_le := abs_sub_le_valueChange hbdd_g ⟨hy, hy_loc⟩ ⟨hx, hx_loc⟩
    rw [hvc_zero x hx L_max ⟨hL_lt.le, le_rfl⟩] at hdiff_le
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp hdiff_le)).symm
  have hconst_all : ∀ x ∈ closedBox a b, g x = g a := fun x hx ↦ by
    by_cases hn : n = 0
    · subst hn
      have : x = a := Subsingleton.elim x a
      rw [this]
    · have hdist_ba : dist x a ≤ dist b a := by
        rw [dist_pi_le_iff dist_nonneg]
        intro i
        have hxi := mem_closedBox.mp hx i
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxi.1)]
        have hle := dist_le_pi_dist b a i
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hab i).le)] at hle
        linarith [hxi.2]
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * dist b a / L_max)
      let N₁ : ℕ := max N 1
      have hN₁_pos : (0 : ℝ) < N₁ :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      let path : ℕ → Fin n → ℝ := fun k i ↦
        a i + ((k : ℝ) / N₁) * (x i - a i)
      have hpath_mem : ∀ k ≤ N₁, path k ∈ closedBox a b := fun k hk ↦ mem_closedBox.mpr fun i ↦ by
        have hk0 : 0 ≤ (k : ℝ) / N₁ := div_nonneg (Nat.cast_nonneg k) hN₁_pos.le
        have hk1 : (k : ℝ) / N₁ ≤ 1 := (div_le_one hN₁_pos).mpr (by exact_mod_cast hk)
        have hxi := mem_closedBox.mp hx i
        dsimp [path]
        exact ⟨by nlinarith [hxi.1, hxi.2], by nlinarith [hxi.1, hxi.2]⟩
      have hpath_step : ∀ k < N₁, dist (path (k + 1)) (path k) ≤ L_max / 2 := fun k _ ↦ by
        rw [dist_pi_le_iff (div_nonneg hLmax_pos.le zero_le_two)]
        intro i
        rw [Real.dist_eq]
        have hstep_eq : path (k + 1) i - path k i = (x i - a i) / N₁ := by
          dsimp [path]
          push_cast
          field_simp [hN₁_pos.ne']
          ring
        rw [hstep_eq, abs_div, abs_of_pos hN₁_pos, div_le_iff₀ hN₁_pos]
        have hxa : |x i - a i| ≤ dist x a := by
          simpa only [Real.dist_eq] using dist_le_pi_dist x a i
        have hN_gt : 2 * dist b a / L_max < N₁ :=
          lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
        have hN_mul : 2 * dist b a < L_max * N₁ := by
          rw [div_lt_iff₀ hLmax_pos] at hN_gt
          linarith
        nlinarith [hxa, hdist_ba]
      have hpath_eq : ∀ k ≤ N₁, g (path k) = g a := fun k ↦ by
        induction k with
        | zero =>
          intro _
          have hp0 : path 0 = a := by ext i; simp [path]
          rw [hp0]
        | succ k ih =>
          intro hk
          have hk_lt : k < N₁ := Nat.lt_of_succ_le hk
          have hstep := hloc_const (path (k + 1)) (hpath_mem (k + 1) hk) (path k)
            (hpath_mem k hk_lt.le) (hpath_step k hk_lt)
          exact hstep.trans (ih hk_lt.le)
      have hpN : path N₁ = x := by
        ext i
        dsimp [path]
        rw [div_self hN₁_pos.ne', one_mul, add_sub_cancel]
      simpa only [hpN] using hpath_eq N₁ le_rfl
  exact ⟨g a, hconst_all⟩

/-- Property 2 (Definiteness modulo constants on `closedBox a b`, `ex_article.tex:727`,
repaired with box restriction and scale hypotheses): for continuous `f₁, f₂` on `closedBox a b`
with `∀ i, a i < b i` and `0 ≤ L_min < L_max`, `ivcDist a b L_min L_max f₁ f₂ = 0` iff there
exists a constant `C : ℝ` such that `f₁ x = f₂ x + C` for all `x ∈ closedBox a b`. -/
theorem ivcDist_eq_zero_iff_exists_add_const {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {L_min L_max : ℝ} (hLmin : 0 ≤ L_min) (hL_lt : L_min < L_max)
    {f₁ f₂ : (Fin n → ℝ) → ℝ} (hf₁ : ContinuousOn f₁ (closedBox a b))
    (hf₂ : ContinuousOn f₂ (closedBox a b)) :
    ivcDist a b L_min L_max f₁ f₂ = 0 ↔ ∃ C : ℝ, ∀ x ∈ closedBox a b, f₁ x = f₂ x + C := by
  constructor
  · intro hzero
    rw [ivcDist_def] at hzero
    obtain ⟨C, hC⟩ := eq_const_on_closedBox_of_ivcDist_eq_zero hab hLmin hL_lt (hf₁.sub hf₂) hzero
    exact ⟨C, fun x hx ↦ eq_add_of_sub_eq' (hC x hx)⟩
  · rintro ⟨C, hC⟩
    rw [ivcDist_def]
    have hcongr : ∀ x ∈ closedBox a b,
        integralVC a b L_min L_max (fun y ↦ f₁ y - f₂ y) x =
          integralVC a b L_min L_max (fun _ ↦ C) x := fun x _ ↦
      integralVC_congr_on L_min L_max (fun y hy ↦ sub_eq_iff_eq_add'.mpr (hC y hy)) x
    rw [setIntegral_congr_fun (measurableSet_closedBox a b) hcongr]
    simp only [integralVC_const, MeasureTheory.integral_zero]

/-- Property 4 (Triangle inequality, `ex_article.tex:731, 745-754`):
for any functions `f₁, f₂, f₃` continuous on `closedBox a b` and `0 ≤ L_min ≤ L_max`,
`ivcDist a b L_min L_max f₁ f₃ ≤ ivcDist a b L_min L_max f₁ f₂ + ivcDist a b L_min L_max f₂ f₃`. -/
theorem ivcDist_triangle {a b : Fin n → ℝ}
    {L_min L_max : ℝ} (hLmin : 0 ≤ L_min) (hL : L_min ≤ L_max)
    {f₁ f₂ f₃ : (Fin n → ℝ) → ℝ} (hf₁ : ContinuousOn f₁ (closedBox a b))
    (hf₂ : ContinuousOn f₂ (closedBox a b)) (hf₃ : ContinuousOn f₃ (closedBox a b)) :
    ivcDist a b L_min L_max f₁ f₃ ≤
      ivcDist a b L_min L_max f₁ f₂ + ivcDist a b L_min L_max f₂ f₃ := by
  have h12 : ContinuousOn (fun y ↦ f₁ y - f₂ y) (closedBox a b) := hf₁.sub hf₂
  have h23 : ContinuousOn (fun y ↦ f₂ y - f₃ y) (closedBox a b) := hf₂.sub hf₃
  have h13 : ContinuousOn (fun y ↦ f₁ y - f₃ y) (closedBox a b) := hf₁.sub hf₃
  have hbdd12 : Bornology.IsBounded ((fun y ↦ f₁ y - f₂ y) '' closedBox a b) :=
    ((isCompact_closedBox a b).image_of_continuousOn h12).isBounded
  have hbdd23 : Bornology.IsBounded ((fun y ↦ f₂ y - f₃ y) '' closedBox a b) :=
    ((isCompact_closedBox a b).image_of_continuousOn h23).isBounded
  have hivc_le : ∀ x ∈ closedBox a b,
      integralVC a b L_min L_max (fun y ↦ f₁ y - f₃ y) x ≤
        integralVC a b L_min L_max (fun y ↦ f₁ y - f₂ y) x +
          integralVC a b L_min L_max (fun y ↦ f₂ y - f₃ y) x := fun x hx ↦ by
    by_cases heq : L_min = L_max
    · subst heq
      simp only [integralVC_def, sub_self, inv_zero, zero_mul, add_zero, le_rfl]
    · have hL_lt : L_min < L_max := lt_of_le_of_ne hL heq
      have hdiff_pos : 0 < L_max - L_min := sub_pos.mpr hL_lt
      have hi12 : IntervalIntegrable
          (fun L ↦ valueChange a b L (fun y ↦ f₁ y - f₂ y) x) volume L_min L_max :=
        intervalIntegrable_valueChange_scale h12 hLmin hL hx
      have hi23 : IntervalIntegrable
          (fun L ↦ valueChange a b L (fun y ↦ f₂ y - f₃ y) x) volume L_min L_max :=
        intervalIntegrable_valueChange_scale h23 hLmin hL hx
      have hi13 : IntervalIntegrable
          (fun L ↦ valueChange a b L (fun y ↦ f₁ y - f₃ y) x) volume L_min L_max :=
        intervalIntegrable_valueChange_scale h13 hLmin hL hx
      have hvc_pt : ∀ L : ℝ,
          valueChange a b L (fun y ↦ f₁ y - f₃ y) x ≤
            valueChange a b L (fun y ↦ f₁ y - f₂ y) x +
              valueChange a b L (fun y ↦ f₂ y - f₃ y) x := fun L ↦ by
        have hsum : (fun y ↦ f₁ y - f₃ y) =
            fun y ↦ (f₁ y - f₂ y) + (f₂ y - f₃ y) := by ext y; ring
        rw [hsum]
        exact valueChange_add_le a b L hbdd12 hbdd23 x
      have hint_mono :
          ∫ L in L_min..L_max, valueChange a b L (fun y ↦ f₁ y - f₃ y) x ≤
            ∫ L in L_min..L_max,
              (valueChange a b L (fun y ↦ f₁ y - f₂ y) x +
                valueChange a b L (fun y ↦ f₂ y - f₃ y) x) :=
        intervalIntegral.integral_mono_on hL hi13 (hi12.add hi23) fun L _ ↦ hvc_pt L
      rw [intervalIntegral.integral_add hi12 hi23] at hint_mono
      rw [integralVC_def, integralVC_def, integralVC_def, ← mul_add]
      exact mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr hdiff_pos.le)
  have hint12 : IntegrableOn
      (fun x ↦ integralVC a b L_min L_max (fun y ↦ f₁ y - f₂ y) x) (closedBox a b) volume :=
    integrableOn_integralVC h12 hLmin hL
  have hint23 : IntegrableOn
      (fun x ↦ integralVC a b L_min L_max (fun y ↦ f₂ y - f₃ y) x) (closedBox a b) volume :=
    integrableOn_integralVC h23 hLmin hL
  have hint13 : IntegrableOn
      (fun x ↦ integralVC a b L_min L_max (fun y ↦ f₁ y - f₃ y) x) (closedBox a b) volume :=
    integrableOn_integralVC h13 hLmin hL
  rw [ivcDist_def, ivcDist_def, ivcDist_def, ← MeasureTheory.integral_add hint12.integrable
    hint23.integrable]
  exact setIntegral_mono_on hint13 (hint12.add hint23) (measurableSet_closedBox a b) hivc_le

end IVCDistanceProperties

section QuotientMetricSpace

/-- Bundled continuous function on the coordinate box `closedBox a b` equipped with its scale
interval parameters, forming a genuine metric quotient modulo additive constants. -/
@[ext]
structure BoxContinuous {n : ℕ} (a b : Fin n → ℝ) where
  /-- Underlying real-valued function on `Fin n → ℝ`. -/
  toFun : (Fin n → ℝ) → ℝ
  /-- Continuity on the compact box `closedBox a b`. -/
  continuousOn' : ContinuousOn toFun (closedBox a b)

instance {n : ℕ} {a b : Fin n → ℝ} : CoeFun (BoxContinuous a b) fun _ ↦ (Fin n → ℝ) → ℝ :=
  ⟨BoxContinuous.toFun⟩

/-- Parametric `PseudoMetricSpace` structure on `BoxContinuous a b` induced by `ivcDist`
for fixed box bounds `a, b` and scales `0 ≤ L_min ≤ L_max`. -/
@[instance_reducible]
noncomputable def ivcPseudoMetricSpace {n : ℕ} (a b : Fin n → ℝ)
    {L_min L_max : ℝ} (hLmin : 0 ≤ L_min) (hL_le : L_min ≤ L_max) :
    PseudoMetricSpace (BoxContinuous a b) where
  dist f g := ivcDist a b L_min L_max f.toFun g.toFun
  dist_self f := ivcDist_self a b L_min L_max f.toFun
  dist_comm f g := ivcDist_comm a b L_min L_max f.toFun g.toFun
  dist_triangle f g h := ivcDist_triangle hLmin hL_le
    f.continuousOn' g.continuousOn' h.continuousOn'

/-- Parametric `Setoid` identifying `BoxContinuous a b` functions that differ by an additive
constant on `closedBox a b`. -/
def ivcConstSetoid {n : ℕ} (a b : Fin n → ℝ) : Setoid (BoxContinuous a b) where
  r f g := ∃ C : ℝ, ∀ x ∈ closedBox a b, f x = g x + C
  iseqv :=
    ⟨fun _ ↦ ⟨0, fun _ _ ↦ by ring⟩,
     fun ⟨C, h⟩ ↦ ⟨-C, fun x hx ↦ by linarith [h x hx]⟩,
     fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦ ⟨C₁ + C₂, fun x hx ↦ by linarith [h₁ x hx, h₂ x hx]⟩⟩

/-- Congruence lemma showing `ivcDist` respects additive constant shifts on `closedBox a b`. -/
theorem ivcDist_eq_of_const_shift {n : ℕ} {a b : Fin n → ℝ} {L_min L_max : ℝ}
    {f₁ f₂ g₁ g₂ : (Fin n → ℝ) → ℝ}
    (h1 : ∃ C₁ : ℝ, ∀ x ∈ closedBox a b, f₁ x = g₁ x + C₁)
    (h2 : ∃ C₂ : ℝ, ∀ x ∈ closedBox a b, f₂ x = g₂ x + C₂) :
    ivcDist a b L_min L_max f₁ f₂ = ivcDist a b L_min L_max g₁ g₂ := by
  rcases h1 with ⟨C₁, hC₁⟩
  rcases h2 with ⟨C₂, hC₂⟩
  rw [ivcDist_def, ivcDist_def]
  have hcongr : ∀ x ∈ closedBox a b,
      integralVC a b L_min L_max (fun y ↦ f₁ y - f₂ y) x =
        integralVC a b L_min L_max (fun y ↦ g₁ y - g₂ y) x := fun x _ ↦ by
    rw [integralVC_def, integralVC_def]
    congr 1
    refine intervalIntegral.integral_congr fun L _ ↦ ?_
    rw [valueChange_def, valueChange_def, anisoValueChange_def, anisoValueChange_def]
    have hshift : ((fun y ↦ f₁ y - f₂ y) '' (closedBox a b ∩ localBox x fun _ ↦ L)) =
        (fun t ↦ t + (C₁ - C₂)) ''
          ((fun y ↦ g₁ y - g₂ y) '' (closedBox a b ∩ localBox x fun _ ↦ L)) := by
      ext r
      simp only [Set.mem_image, Set.mem_inter_iff]
      constructor
      · rintro ⟨y, ⟨hyb, hyl⟩, rfl⟩
        exact ⟨g₁ y - g₂ y, ⟨y, ⟨hyb, hyl⟩, rfl⟩, by linarith [hC₁ y hyb, hC₂ y hyb]⟩
      · rintro ⟨t, ⟨y, ⟨hyb, hyl⟩, rfl⟩, rfl⟩
        exact ⟨y, ⟨hyb, hyl⟩, by linarith [hC₁ y hyb, hC₂ y hyb]⟩
    rw [hshift]
    have hbdd_iff : Bornology.IsBounded
        ((fun t ↦ t + (C₁ - C₂)) ''
          ((fun y ↦ g₁ y - g₂ y) '' (closedBox a b ∩ localBox x fun _ ↦ L))) ↔
        Bornology.IsBounded
          ((fun y ↦ g₁ y - g₂ y) '' (closedBox a b ∩ localBox x fun _ ↦ L)) := by
      simp only [Metric.isBounded_iff_subset_closedBall (0 : ℝ), Set.subset_def, Set.mem_image,
        Metric.mem_closedBall, Real.dist_eq, sub_zero]
      constructor <;> rintro ⟨r, hr⟩
      · refine ⟨r + |C₁ - C₂|, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        have hmem := hr (g₁ y - g₂ y + (C₁ - C₂)) ⟨g₁ y - g₂ y, ⟨y, hy, rfl⟩, rfl⟩
        calc
          |g₁ y - g₂ y| = |(g₁ y - g₂ y + (C₁ - C₂)) - (C₁ - C₂)| := by ring_nf
          _ ≤ |g₁ y - g₂ y + (C₁ - C₂)| + |C₁ - C₂| := abs_sub _ _
          _ ≤ r + |C₁ - C₂| := add_le_add hmem le_rfl
      · refine ⟨r + |C₁ - C₂|, ?_⟩
        rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        have hmem := hr (g₁ y - g₂ y) ⟨y, hy, rfl⟩
        exact (abs_add_le _ _).trans (add_le_add hmem le_rfl)
    by_cases hb : Bornology.IsBounded
        ((fun y ↦ g₁ y - g₂ y) '' (closedBox a b ∩ localBox x fun _ ↦ L))
    · refine le_antisymm ?_ ?_
      · refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
        rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
        rw [Real.dist_eq, add_sub_add_right_eq_sub, ← Real.dist_eq]
        exact Metric.dist_le_diam_of_mem hb hu hv
      · refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
        rintro u hu v hv
        have hd := Metric.dist_le_diam_of_mem (hbdd_iff.mpr hb)
          ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
        simpa only [Real.dist_eq, add_sub_add_right_eq_sub] using hd
    · rw [Metric.diam_eq_zero_of_unbounded fun h ↦ hb (hbdd_iff.mp h),
        Metric.diam_eq_zero_of_unbounded hb]
  exact setIntegral_congr_fun (measurableSet_closedBox a b) hcongr

/-- Exact `MetricSpace` on the quotient `Quotient (ivcConstSetoid a b)` induced by `ivcDist`. -/
@[instance_reducible]
noncomputable def ivcQuotMetricSpace {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {L_min L_max : ℝ} (hLmin : 0 ≤ L_min) (hL_lt : L_min < L_max) :
    MetricSpace (Quotient (ivcConstSetoid a b)) where
  dist := Quotient.lift₂ (fun f g ↦ ivcDist a b L_min L_max f.toFun g.toFun)
    fun _ _ _ _ h1 h2 ↦ ivcDist_eq_of_const_shift h1 h2
  dist_self q := Quotient.inductionOn q fun f ↦ ivcDist_self a b L_min L_max f.toFun
  dist_comm q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun f g ↦
    ivcDist_comm a b L_min L_max f.toFun g.toFun
  dist_triangle q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun f g h ↦
    ivcDist_triangle hLmin hL_lt.le
      f.continuousOn' g.continuousOn' h.continuousOn'
  eq_of_dist_eq_zero {q₁ q₂} := Quotient.inductionOn₂ q₁ q₂ fun f g hzero ↦ by
    refine Quotient.sound ?_
    exact (ivcDist_eq_zero_iff_exists_add_const hab hLmin hL_lt
      f.continuousOn' g.continuousOn').mp hzero

end QuotientMetricSpace

section Example3

/-- Target function `f(x) = 10x` from Example 3 (`ex_article.tex:676-682`). -/
def eg3Target (v : Fin 1 → ℝ) : ℝ := 10 * v 0

/-- Pre-training baseline A: `ψ_A(x) = -100x` (`ex_article.tex:680, 755`). -/
def eg3PreA (v : Fin 1 → ℝ) : ℝ := -100 * v 0

/-- Pre-training baseline B: `ψ_B(x) = 100x` (`ex_article.tex:681, 755`). -/
def eg3PreB (v : Fin 1 → ℝ) : ℝ := 100 * v 0

/-- Pre-training baseline C: `ψ_C(x) = -10x` (`ex_article.tex:682, 755`). -/
def eg3PreC (v : Fin 1 → ℝ) : ℝ := -10 * v 0

/-- Pre-training baseline D: `ψ_D(x) = 0` (`ex_article.tex:682, 755`). -/
def eg3PreD (_ : Fin 1 → ℝ) : ℝ := 0

private lemma valueChange_slope1D {a b L x₀ c : ℝ} (hL : 0 ≤ L)
    (hsub : localBox (fun _ : Fin 1 ↦ x₀) (fun _ ↦ L) ⊆
      closedBox (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) :
    valueChange (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L (fun v ↦ c * v 0) (fun _ ↦ x₀) =
      |c| * L := by
  rw [valueChange_eq_diam, Set.inter_eq_right.mpr hsub]
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (mul_nonneg (abs_nonneg c) hL) ?_
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
    have h1 := mem_localBox.mp hy₁ 0
    have h2 := mem_localBox.mp hy₂ 0
    rw [Real.dist_eq, show c * y₁ 0 - c * y₂ 0 = c * (y₁ 0 - y₂ 0) by ring, abs_mul]
    have hdiff : |y₁ 0 - y₂ 0| ≤ L := abs_le.mpr
      ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg c)
  · have hbdd : Bornology.IsBounded
        ((fun v : Fin 1 → ℝ ↦ c * v 0) '' localBox (fun _ ↦ x₀) (fun _ ↦ L)) := by
      refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨|c| * (|x₀| + L / 2), ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have h0 := mem_localBox.mp hy 0
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul]
      have hyabs : |y 0| ≤ |x₀| + L / 2 := abs_le.mpr
        ⟨by linarith [h0.1, neg_abs_le x₀], by linarith [h0.2, le_abs_self x₀]⟩
      exact mul_le_mul_of_nonneg_left hyabs (abs_nonneg c)
    let yLo : Fin 1 → ℝ := fun _ ↦ x₀ - L / 2
    let yHi : Fin 1 → ℝ := fun _ ↦ x₀ + L / 2
    have hLo : yLo ∈ localBox (fun _ ↦ x₀) (fun _ ↦ L) := mem_localBox.mpr fun _ ↦
      ⟨le_rfl, by dsimp [yLo]; linarith⟩
    have hHi : yHi ∈ localBox (fun _ ↦ x₀) (fun _ ↦ L) := mem_localBox.mpr fun _ ↦
      ⟨by dsimp [yHi]; linarith, le_rfl⟩
    have hd := Metric.dist_le_diam_of_mem hbdd ⟨yHi, hHi, rfl⟩ ⟨yLo, hLo, rfl⟩
    have hcalc : |c * yHi 0 - c * yLo 0| = |c| * L := by
      rw [show c * yHi 0 - c * yLo 0 = c * L by dsimp [yHi, yLo]; ring, abs_mul,
        abs_of_nonneg hL]
    simpa only [Real.dist_eq, hcalc] using hd

private lemma valueChange_slope1D_general (a b L x₀ c : ℝ) :
    valueChange (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L (fun v ↦ c * v 0) (fun _ ↦ x₀) =
      |c| * max 0 (min b (x₀ + L / 2) - max a (x₀ - L / 2)) := by
  have h1d : valueChange (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L (fun v ↦ c * v 0)
      (fun _ ↦ x₀) =
      |c| * valueChange1D a b L (fun t ↦ t - 1) x₀ := by
    have heq_f : (fun v : Fin 1 → ℝ ↦ c * v 0) =
        fun v ↦ c * (v 0 - 1) + c := by ext v; ring
    have hbdd_lin : Bornology.IsBounded
        ((fun v : Fin 1 → ℝ ↦ v 0 - 1) ''
          closedBox (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) := by
      refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨max |a| |b| + 1, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      have hv0 := mem_closedBox.mp hv 0
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have habs : |v 0| ≤ max |a| |b| := abs_le.mpr
        ⟨by linarith [hv0.1, neg_abs_le a, le_max_left |a| |b|],
          by linarith [hv0.2, le_abs_self b, le_max_right |a| |b|]⟩
      linarith [abs_sub (v 0) 1, show |(1 : ℝ)| = 1 by norm_num]
    rw [heq_f, valueChange_affine _ _ L hbdd_lin c c (fun _ ↦ x₀),
      ← valueChange1D_def a b L (fun t ↦ t - 1) x₀]
  rw [h1d, valueChange_linear_sub_one_eq a b L x₀]

/-- Exact interior `VC` values for Example 3 (`ex_article.tex:755`): for `x ∈ [a + L/2, b - L/2]`,
`VC_L(f - ψ_pre, x)` equals `110 L`, `90 L`, `20 L`, and `10 L` for strategies A, B, C, D. -/
theorem valueChange1D_eg3_interior {a b L x : ℝ} (hL : 0 ≤ L)
    (hx : x ∈ Set.Icc (a + L / 2) (b - L / 2)) :
    valueChange (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L
      (fun v ↦ eg3Target v - eg3PreA v) (fun _ ↦ x) = 110 * L ∧
    valueChange (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L
      (fun v ↦ eg3Target v - eg3PreB v) (fun _ ↦ x) = 90 * L ∧
    valueChange (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L
      (fun v ↦ eg3Target v - eg3PreC v) (fun _ ↦ x) = 20 * L ∧
    valueChange (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L
      (fun v ↦ eg3Target v - eg3PreD v) (fun _ ↦ x) = 10 * L := by
  have hsub : localBox (fun _ : Fin 1 ↦ x) (fun _ ↦ L) ⊆
      closedBox (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) := fun y hy ↦ mem_closedBox.mpr fun i ↦ by
    rw [Subsingleton.elim i 0]
    have hy0 := mem_localBox.mp hy 0
    exact ⟨by linarith [hy0.1, hx.1], by linarith [hy0.2, hx.2]⟩
  have hA : (fun v ↦ eg3Target v - eg3PreA v) = fun v ↦ (110 : ℝ) * v 0 := by
    ext v; simp [eg3Target, eg3PreA]; ring
  have hB : (fun v ↦ eg3Target v - eg3PreB v) = fun v ↦ (-90 : ℝ) * v 0 := by
    ext v; simp [eg3Target, eg3PreB]; ring
  have hC : (fun v ↦ eg3Target v - eg3PreC v) = fun v ↦ (20 : ℝ) * v 0 := by
    ext v; simp [eg3Target, eg3PreC]; ring
  have hD : (fun v ↦ eg3Target v - eg3PreD v) = fun v ↦ (10 : ℝ) * v 0 := by
    ext v; simp [eg3Target, eg3PreD]
  rw [hA, hB, hC, hD]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [abs_of_pos (by norm_num : (0 : ℝ) < 110)] using valueChange_slope1D (c := 110) hL hsub
  · simpa [abs_of_neg (by norm_num : (-90 : ℝ) < 0)] using valueChange_slope1D (c := -90) hL hsub
  · simpa [abs_of_pos (by norm_num : (0 : ℝ) < 20)] using valueChange_slope1D (c := 20) hL hsub
  · simpa [abs_of_pos (by norm_num : (0 : ℝ) < 10)] using valueChange_slope1D (c := 10) hL hsub

private lemma ivcDist_slope1D_eq_scale_mul (a b L_min L_max c : ℝ) :
    ivcDist (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L_min L_max
      (fun _ ↦ 0) (fun v ↦ (-c) * v 0) =
      |c| * ivcDist (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L_min L_max
        (fun _ ↦ 0) (fun v ↦ (-1) * v 0) := by
  have heq1 : (fun y : Fin 1 → ℝ ↦ (0 : ℝ) - (-c) * y 0) = fun y ↦ c * y 0 := by
    ext y; ring
  have heq2 : (fun y : Fin 1 → ℝ ↦ (0 : ℝ) - (-1) * y 0) = fun y ↦ 1 * y 0 := by
    ext y; ring
  rw [ivcDist_def, ivcDist_def, heq1, heq2]
  have h_ivc_scale : ∀ x : Fin 1 → ℝ,
      integralVC (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L_min L_max (fun y ↦ c * y 0) x =
        |c| * integralVC (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L_min L_max
          (fun y ↦ 1 * y 0) x := fun x ↦ by
    rw [integralVC_def, integralVC_def]
    have hvc : ∀ L : ℝ,
        valueChange (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L (fun y ↦ c * y 0) x =
          |c| * valueChange (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L (fun y ↦ 1 * y 0) x :=
      fun L ↦ by
        rw [show x = (fun _ ↦ x 0) by ext i; fin_cases i; rfl]
        rw [valueChange_slope1D_general a b L (x 0) c,
          valueChange_slope1D_general a b L (x 0) 1, abs_one, one_mul]
    simp_rw [hvc, intervalIntegral.integral_const_mul]
    ring
  simp_rw [h_ivc_scale, MeasureTheory.integral_const_mul]

private lemma ivcDist_unit_slope_pos {a b : ℝ} (hab : a < b) {L_min L_max : ℝ}
    (hLmin : 0 ≤ L_min) (hL_lt : L_min < L_max) :
    0 < ivcDist (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L_min L_max
      (fun _ ↦ 0) (fun v ↦ (-1) * v 0) := by
  have hnn : 0 ≤ ivcDist (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L_min L_max
      (fun _ ↦ 0) (fun v ↦ (-1) * v 0) :=
    ivcDist_nonneg _ _ hL_lt.le _ _
  refine lt_of_le_of_ne hnn ?_
  intro hzero
  have hcont1 : ContinuousOn (fun _ : Fin 1 → ℝ ↦ (0 : ℝ))
      (closedBox (fun _ ↦ a) (fun _ ↦ b)) := continuousOn_const
  have hcont2 : ContinuousOn (fun v : Fin 1 → ℝ ↦ (-1 : ℝ) * v 0)
      (closedBox (fun _ ↦ a) (fun _ ↦ b)) :=
    continuousOn_const.mul (continuous_apply 0).continuousOn
  have hab' : ∀ i : Fin 1, (fun _ : Fin 1 ↦ a) i < (fun _ : Fin 1 ↦ b) i := fun _ ↦ hab
  obtain ⟨C, hC⟩ := (ivcDist_eq_zero_iff_exists_add_const hab' hLmin hL_lt hcont1 hcont2).mp
    hzero.symm
  have ha_mem : (fun _ : Fin 1 ↦ a) ∈ closedBox (fun _ ↦ a) (fun _ ↦ b) :=
    mem_closedBox.mpr fun _ ↦ ⟨le_rfl, hab.le⟩
  have hb_mem : (fun _ : Fin 1 ↦ b) ∈ closedBox (fun _ ↦ a) (fun _ ↦ b) :=
    mem_closedBox.mpr fun _ ↦ ⟨hab.le, le_rfl⟩
  have ha_eq := hC _ ha_mem
  have hb_eq := hC _ hb_mem
  linarith

/-- Strict IVC distance ordering for Example 3 (`ex_article.tex:755`):
for any interval `[a, b]` with `a < b` and scale interval `0 ≤ L_min < L_max`,
`Dist_IVC(f, ψ_A) > Dist_IVC(f, ψ_B) > Dist_IVC(f, ψ_C) > Dist_IVC(f, ψ_D)`. -/
theorem ivcDist1D_eg3_strict_ordering {a b : ℝ} (hab : a < b) {L_min L_max : ℝ}
    (hLmin : 0 ≤ L_min) (hL_lt : L_min < L_max) :
    ivcDist (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L_min L_max eg3Target eg3PreD <
      ivcDist (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L_min L_max eg3Target eg3PreC ∧
    ivcDist (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L_min L_max eg3Target eg3PreC <
      ivcDist (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L_min L_max eg3Target eg3PreB ∧
    ivcDist (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L_min L_max eg3Target eg3PreB <
      ivcDist (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L_min L_max eg3Target eg3PreA := by
  have hunit := ivcDist_unit_slope_pos hab hLmin hL_lt
  have hD_eq : ivcDist (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L_min L_max eg3Target eg3PreD =
      10 * ivcDist (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L_min L_max
        (fun _ ↦ 0) (fun v ↦ (-1) * v 0) := by
    have hdiff : (fun y ↦ eg3Target y - eg3PreD y) = fun y ↦ (0 : ℝ) - (-10 : ℝ) * y 0 := by
      ext y; simp [eg3Target, eg3PreD]
    rw [ivcDist_def, hdiff, ← ivcDist_def]
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 10)] using
      ivcDist_slope1D_eq_scale_mul a b L_min L_max 10
  have hC_eq : ivcDist (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L_min L_max eg3Target eg3PreC =
      20 * ivcDist (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L_min L_max
        (fun _ ↦ 0) (fun v ↦ (-1) * v 0) := by
    have hdiff : (fun y ↦ eg3Target y - eg3PreC y) = fun y ↦ (0 : ℝ) - (-20 : ℝ) * y 0 := by
      ext y; simp [eg3Target, eg3PreC]; ring
    rw [ivcDist_def, hdiff, ← ivcDist_def]
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 20)] using
      ivcDist_slope1D_eq_scale_mul a b L_min L_max 20
  have hB_eq : ivcDist (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L_min L_max eg3Target eg3PreB =
      90 * ivcDist (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L_min L_max
        (fun _ ↦ 0) (fun v ↦ (-1) * v 0) := by
    have hdiff : (fun y ↦ eg3Target y - eg3PreB y) = fun y ↦ (0 : ℝ) - (-(-90 : ℝ)) * y 0 := by
      ext y; simp [eg3Target, eg3PreB]; ring
    rw [ivcDist_def, hdiff, ← ivcDist_def]
    simpa [abs_of_neg (by norm_num : (-90 : ℝ) < 0)] using
      ivcDist_slope1D_eq_scale_mul a b L_min L_max (-90)
  have hA_eq : ivcDist (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L_min L_max eg3Target eg3PreA =
      110 * ivcDist (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) L_min L_max
        (fun _ ↦ 0) (fun v ↦ (-1) * v 0) := by
    have hdiff : (fun y ↦ eg3Target y - eg3PreA y) = fun y ↦ (0 : ℝ) - (-110 : ℝ) * y 0 := by
      ext y; simp [eg3Target, eg3PreA]; ring
    rw [ivcDist_def, hdiff, ← ivcDist_def]
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 110)] using
      ivcDist_slope1D_eq_scale_mul a b L_min L_max 110
  rw [hD_eq, hC_eq, hB_eq, hA_eq]
  exact ⟨by linarith, by linarith, by linarith⟩

end Example3

end Papers.arxiv_2508_20290
