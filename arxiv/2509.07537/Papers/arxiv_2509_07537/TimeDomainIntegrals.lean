module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Adrian Pacheco-Pozo,
   Agnieszka Wyłomańska, Krzysztof Burnecki, Diego Krapf, "Two-dimensional fractional Brownian
   motion: Analysis in time and frequency domains", arXiv:2509.07537,
   https://arxiv.org/abs/2509.07537, DOI: https://doi.org/10.1088/1751-8121/ae59d1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07537.Model

import Papers.arxiv_2509_07537.FourierIntegrals
import PaperLib.Analysis.SpecialFunctions.RieszMellin
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower

/-!
# Half-Line Trigonometric Integrals and `L²(ℝ)` Kernel Inner Products for 2D fBm

Evaluates the half-line cosine and sine Fourier integrals arising from Parseval's identity for the
causal (`fPlusLp`) and well-balanced (`wbDiffKernelLp`) moving-average kernels across all exponents
`α = H₁ + H₂ ∈ (0, 2)`, including the logarithmic `α = 1` branch, under standard Lean axioms.

## Main declarations

* `inner_fPlusLp_eq`, `norm_fPlusLp_one_sq`: exact `L²(ℝ)` inner product of two causal kernels
  `fPlusLp` and exact evaluation of `‖fPlusLp (H - 1 / 2) _ 1‖ ^ 2 = (causalConstSq H)⁻¹`.
* `inner_wbDiffKernelLp_eq`, `norm_wbDiffKernelLp_one_sq`: exact `L²(ℝ)` inner product of two
  well-balanced difference kernels `wbDiffKernelLp` and exact evaluation of
  `‖wbDiffKernelLp (H - 1 / 2) _ 1‖ ^ 2 = (wbConstSq H)⁻¹`.
-/

public section

namespace Papers.arxiv_2509_07537

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

private lemma sum_hurst_mem_Ioo {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) :
    H₁ + H₂ ∈ Ioo (0 : ℝ) 2 :=
  ⟨by linarith [hH₁.1, hH₂.1], by linarith [hH₁.2, hH₂.2]⟩

/-! ### 1. Half-Line Cosine and Sine Power Integrals (`α ∈ (0, 2)`) -/

private lemma integral_even_eq_two_mul_Ioi {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ioi 0) volume) (hf_even : ∀ ξ : ℝ, f (-ξ) = f ξ) :
    ∫ ξ : ℝ, f ξ = 2 * ∫ ξ in Ioi (0 : ℝ), f ξ := by
  have hIic : IntegrableOn f (Iic 0) volume := by
    have hpre : (Neg.neg ⁻¹' Ioi (0 : ℝ) : Set ℝ) = Iio 0 := by ext ξ; simp
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := f) (s := Ioi 0)
    rw [hpre] at hmp
    have hIio : IntegrableOn f (Iio 0) volume :=
      (hmp.mpr hf_int).congr_fun (fun ξ _ ↦ by dsimp only [Function.comp_apply]; rw [hf_even])
        measurableSet_Iio
    refine (hIio.union (integrableOn_singleton (x := (0 : ℝ)) (f := f) (hx := by simp))).mono_set
      fun ξ (hξ : ξ ≤ 0) ↦ ?_
    rcases lt_or_eq_of_le hξ with h | rfl <;> [exact Or.inl h; exact Or.inr rfl]
  have hneg : ∫ ξ in Iic (0 : ℝ), f ξ = ∫ ξ in Ioi (0 : ℝ), f ξ := by
    calc
      ∫ ξ in Iic (0 : ℝ), f ξ = ∫ ξ in Iic (0 : ℝ), f (-ξ) :=
          setIntegral_congr_fun measurableSet_Iic fun ξ _ ↦ (hf_even ξ).symm
      _ = ∫ ξ in Ioi (0 : ℝ), f ξ := by simp
  rw [← intervalIntegral.integral_Iic_add_Ioi hIic hf_int, hneg, two_mul]

private noncomputable def cosComb (t s ξ : ℝ) : ℝ :=
  (1 - Real.cos (t * ξ)) + (1 - Real.cos (s * ξ)) - (1 - Real.cos ((t - s) * ξ))

private noncomputable def sinComb (t s ξ : ℝ) : ℝ :=
  Real.sin (t * ξ) - Real.sin (s * ξ) - Real.sin ((t - s) * ξ)

private lemma integrableOn_cosComb_rpow {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (t s : ℝ) :
    IntegrableOn (fun ξ : ℝ ↦ cosComb t s ξ * ξ ^ (-(α + 1))) (Ioi 0) volume := by
  have ht := TauCeti.integrableOn_rpow_neg_mul_one_sub_cos hα₀ hα₂ (t := t)
  have hs := TauCeti.integrableOn_rpow_neg_mul_one_sub_cos hα₀ hα₂ (t := s)
  have hts := TauCeti.integrableOn_rpow_neg_mul_one_sub_cos hα₀ hα₂ (t := t - s)
  refine ((ht.add hs).sub hts).congr_fun (fun ξ _ ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.add_apply, Pi.sub_apply, cosComb]; ring

private lemma integral_cosComb_rpow {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (t s : ℝ) :
    ∫ ξ in Ioi (0 : ℝ), cosComb t s ξ * ξ ^ (-(α + 1)) =
      (|t| ^ α + |s| ^ α - |t - s| ^ α) *
        (Real.pi / (2 * Real.Gamma (α + 1) * Real.sin (Real.pi * α / 2))) := by
  have ht := TauCeti.integrableOn_rpow_neg_mul_one_sub_cos hα₀ hα₂ (t := t)
  have hs := TauCeti.integrableOn_rpow_neg_mul_one_sub_cos hα₀ hα₂ (t := s)
  have hts := TauCeti.integrableOn_rpow_neg_mul_one_sub_cos hα₀ hα₂ (t := t - s)
  have hrew : (fun ξ : ℝ ↦ cosComb t s ξ * ξ ^ (-(α + 1))) =
      fun ξ ↦ ξ ^ (-(α + 1)) * (1 - Real.cos (t * ξ)) +
        ξ ^ (-(α + 1)) * (1 - Real.cos (s * ξ)) -
        ξ ^ (-(α + 1)) * (1 - Real.cos ((t - s) * ξ)) := funext fun ξ ↦ by
    dsimp only [cosComb]; ring
  have h_eq :
      ∫ ξ in Ioi (0 : ℝ), cosComb t s ξ * ξ ^ (-(α + 1)) =
        (∫ ξ in Ioi (0 : ℝ), ξ ^ (-(α + 1)) * (1 - Real.cos (t * ξ)) +
            ξ ^ (-(α + 1)) * (1 - Real.cos (s * ξ))) -
          ∫ ξ in Ioi (0 : ℝ), ξ ^ (-(α + 1)) * (1 - Real.cos ((t - s) * ξ)) := by
    rw [hrew]
    exact integral_sub (ht.add hs) hts
  rw [h_eq, integral_add ht hs,
    TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos hα₀ hα₂ t,
    TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos hα₀ hα₂ s,
    TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos hα₀ hα₂ (t - s)]
  ring

private lemma abs_sin_mul_sub_le {a ξ : ℝ} (hξ : 0 ≤ ξ) :
    |Real.sin (a * ξ) - a * ξ| ≤ (|a| ^ 3 / 6) * ξ ^ 3 := by
  have h := Real.abs_sub_sin_le (a * ξ)
  rw [abs_sub_comm, abs_mul, abs_of_nonneg hξ, mul_pow] at h
  linarith

private lemma integrableOn_sin_sub_linear_rpow {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (a : ℝ) :
    IntegrableOn (fun ξ : ℝ ↦ (Real.sin (a * ξ) - a * ξ) * ξ ^ (-(α + 1))) (Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ (Real.sin (a * ξ) - a * ξ) * ξ ^ (-(α + 1))) volume :=
    ((((Real.continuous_sin.comp (continuous_const.mul continuous_id)).sub
      (continuous_const.mul continuous_id)).measurable.mul
      (measurable_id.pow_const (-(α + 1))))).aestronglyMeasurable
  have h01 : IntegrableOn (fun ξ : ℝ ↦ (Real.sin (a * ξ) - a * ξ) * ξ ^ (-(α + 1)))
      (Ioc 0 1) volume := by
    have hpow : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (2 - α)) (Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 - α))
    refine (hpow.const_mul (|a| ^ 3 / 6)).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
    have hξ0 : 0 < ξ := hξ.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hξ0 _)]
    calc
      |Real.sin (a * ξ) - a * ξ| * ξ ^ (-(α + 1))
          ≤ (|a| ^ 3 / 6 * ξ ^ 3) * ξ ^ (-(α + 1)) :=
            mul_le_mul_of_nonneg_right (abs_sin_mul_sub_le hξ0.le)
              (Real.rpow_nonneg hξ0.le _)
      _ = |a| ^ 3 / 6 * (ξ ^ ((3 : ℕ) : ℝ) * ξ ^ (-(α + 1))) := by
          rw [Real.rpow_natCast]; ring
      _ = |a| ^ 3 / 6 * ξ ^ (2 - α) := by
          rw [← Real.rpow_add hξ0]; congr 2; push_cast; ring
  have h1inf : IntegrableOn (fun ξ : ℝ ↦ (Real.sin (a * ξ) - a * ξ) * ξ ^ (-(α + 1)))
      (Ioi 1) volume := by
    have hp1 : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (-(α + 1))) (Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    have hp2 : IntegrableOn (fun ξ : ℝ ↦ |a| * ξ ^ (-α)) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul |a|
    refine (hp1.add hp2).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 1 < ξ)
    have hξ0 : 0 < ξ := zero_lt_one.trans hξ
    have hbd : |Real.sin (a * ξ) - a * ξ| ≤ 1 + |a| * ξ := by
      calc
        |Real.sin (a * ξ) - a * ξ| ≤ |Real.sin (a * ξ)| + |a * ξ| := abs_sub _ _
        _ ≤ 1 + |a| * ξ := by
            rw [abs_mul, abs_of_pos hξ0]; exact add_le_add (Real.abs_sin_le_one _) le_rfl
    have hmul : ξ * ξ ^ (-(α + 1)) = ξ ^ (-α) := by
      calc
        ξ * ξ ^ (-(α + 1)) = ξ ^ (1 : ℝ) * ξ ^ (-(α + 1)) := by rw [Real.rpow_one]
        _ = ξ ^ (-α) := by rw [← Real.rpow_add hξ0]; congr 1; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hξ0 _)]
    calc
      |Real.sin (a * ξ) - a * ξ| * ξ ^ (-(α + 1))
          ≤ (1 + |a| * ξ) * ξ ^ (-(α + 1)) :=
            mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hξ0.le _)
      _ = ξ ^ (-(α + 1)) + |a| * (ξ * ξ ^ (-(α + 1))) := by ring
      _ = ξ ^ (-(α + 1)) + |a| * ξ ^ (-α) := by rw [hmul]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact h01.union h1inf

private lemma integrableOn_sin_sub_sin_rpow_neg_two (a : ℝ) :
    IntegrableOn (fun ξ : ℝ ↦ (Real.sin (a * ξ) - a * Real.sin ξ) * ξ ^ (-2 : ℝ))
      (Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ (Real.sin (a * ξ) - a * Real.sin ξ) * ξ ^ (-2 : ℝ)) volume :=
    ((((Real.continuous_sin.comp (continuous_const.mul continuous_id)).sub
      (continuous_const.mul Real.continuous_sin)).measurable.mul
      (measurable_id.pow_const (-2 : ℝ)))).aestronglyMeasurable
  have h01 : IntegrableOn (fun ξ : ℝ ↦ (Real.sin (a * ξ) - a * Real.sin ξ) * ξ ^ (-2 : ℝ))
      (Ioc 0 1) volume := by
    have hc : IntegrableOn (fun _ : ℝ ↦ |a| ^ 3 / 6 + |a| / 6) (Ioc 0 1) volume :=
      integrableOn_const measure_Ioc_lt_top.ne
    refine hc.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
    have hξ0 : 0 < ξ := hξ.1
    have hξ1 : ξ ≤ 1 := hξ.2
    have hlin : Real.sin (a * ξ) - a * Real.sin ξ =
        (Real.sin (a * ξ) - a * ξ) - a * (Real.sin ξ - ξ) := by ring
    have hsin1 : |Real.sin ξ - ξ| ≤ ξ ^ 3 / 6 := by
      have h := abs_sin_mul_sub_le (a := 1) hξ0.le
      rw [one_mul, abs_one, one_pow] at h
      linarith
    have hbd : |Real.sin (a * ξ) - a * Real.sin ξ| ≤ (|a| ^ 3 / 6 + |a| / 6) * ξ ^ 2 := by
      rw [hlin]
      calc
        |(Real.sin (a * ξ) - a * ξ) - a * (Real.sin ξ - ξ)|
            ≤ |Real.sin (a * ξ) - a * ξ| + |a| * |Real.sin ξ - ξ| := by
              rw [← abs_mul]; exact abs_sub _ _
        _ ≤ (|a| ^ 3 / 6) * ξ ^ 3 + |a| * (ξ ^ 3 / 6) :=
              add_le_add (abs_sin_mul_sub_le hξ0.le)
                (mul_le_mul_of_nonneg_left hsin1 (abs_nonneg a))
        _ = (|a| ^ 3 / 6 + |a| / 6) * (ξ ^ 2 * ξ) := by ring
        _ ≤ (|a| ^ 3 / 6 + |a| / 6) * (ξ ^ 2 * 1) := by gcongr
        _ = (|a| ^ 3 / 6 + |a| / 6) * ξ ^ 2 := by rw [mul_one]
    have hpow : ξ ^ 2 * ξ ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_natCast ξ 2, ← Real.rpow_add hξ0]; norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hξ0 _)]
    calc
      |Real.sin (a * ξ) - a * Real.sin ξ| * ξ ^ (-2 : ℝ)
          ≤ ((|a| ^ 3 / 6 + |a| / 6) * ξ ^ 2) * ξ ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hξ0.le _)
      _ = (|a| ^ 3 / 6 + |a| / 6) * (ξ ^ 2 * ξ ^ (-2 : ℝ)) := by ring
      _ = |a| ^ 3 / 6 + |a| / 6 := by rw [hpow, mul_one]
  have h1inf : IntegrableOn (fun ξ : ℝ ↦ (Real.sin (a * ξ) - a * Real.sin ξ) * ξ ^ (-2 : ℝ))
      (Ioi 1) volume := by
    have hp : IntegrableOn (fun ξ : ℝ ↦ (1 + |a|) * ξ ^ (-2 : ℝ)) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul (1 + |a|)
    refine hp.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 1 < ξ)
    have hξ0 : 0 < ξ := zero_lt_one.trans hξ
    have hbd : |Real.sin (a * ξ) - a * Real.sin ξ| ≤ 1 + |a| := by
      calc
        |Real.sin (a * ξ) - a * Real.sin ξ| ≤ |Real.sin (a * ξ)| + |a * Real.sin ξ| :=
            abs_sub _ _
        _ = |Real.sin (a * ξ)| + |a| * |Real.sin ξ| := by rw [abs_mul]
        _ ≤ 1 + |a| * 1 :=
            add_le_add (Real.abs_sin_le_one _)
              (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg a))
        _ = 1 + |a| := by rw [mul_one]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hξ0 _)]
    exact mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hξ0.le _)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact h01.union h1inf

private lemma integrableOn_sinComb_rpow {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (t s : ℝ) :
    IntegrableOn (fun ξ : ℝ ↦ sinComb t s ξ * ξ ^ (-(α + 1))) (Ioi 0) volume := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · have ht := Real.integrableOn_sin_mul_div_rpow_Ioi (α := α + 1)
      (by linarith) (by linarith) t
    have hs := Real.integrableOn_sin_mul_div_rpow_Ioi (α := α + 1)
      (by linarith) (by linarith) s
    have hts := Real.integrableOn_sin_mul_div_rpow_Ioi (α := α + 1)
      (by linarith) (by linarith) (t - s)
    refine ((ht.sub hs).sub hts).congr_fun (fun ξ (hξ : 0 < ξ) ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.sub_apply, sinComb]
    rw [Real.rpow_neg hξ.le, div_eq_mul_inv]; ring
  · have ht := integrableOn_sin_sub_sin_rpow_neg_two t
    have hs := integrableOn_sin_sub_sin_rpow_neg_two s
    have hts := integrableOn_sin_sub_sin_rpow_neg_two (t - s)
    refine ((ht.sub hs).sub hts).congr_fun (fun ξ _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.sub_apply, sinComb]
    rw [show -((1 : ℝ) + 1) = (-2 : ℝ) by norm_num]; ring
  · have ht := integrableOn_sin_sub_linear_rpow hgt hα₂ t
    have hs := integrableOn_sin_sub_linear_rpow hgt hα₂ s
    have hts := integrableOn_sin_sub_linear_rpow hgt hα₂ (t - s)
    refine ((ht.sub hs).sub hts).congr_fun (fun ξ _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.sub_apply, sinComb]; ring

private lemma tendsto_intervalIntegral_inv_succ_succ {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0) volume) :
    Tendsto (fun n : ℕ ↦ ∫ ξ in (((n : ℝ) + 1)⁻¹)..((n : ℝ) + 1), f ξ)
      atTop (𝓝 (∫ ξ in Ioi (0 : ℝ), f ξ)) := by
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hab : ∀ n : ℕ, a n ≤ b n := fun n ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (inv_le_one_of_one_le₀ hn1).trans hn1
  have hEq : (fun n : ℕ ↦ ∫ ξ in (a n)..(b n), f ξ) =
      fun n : ℕ ↦ ∫ ξ in Ioi (0 : ℝ), (Ioc (a n) (b n)).indicator f ξ := by
    ext n
    rw [intervalIntegral.integral_of_le (hab n), setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr fun ξ (hξ : ξ ∈ Ioc (a n) (b n)) ↦
        Set.mem_Ioi.mpr (lt_trans (inv_pos.mpr (Nat.cast_add_one_pos n)) hξ.1)]
  rw [hEq]
  have hmeas : ∀ᶠ n : ℕ in atTop,
      AEStronglyMeasurable ((Ioc (a n) (b n)).indicator f) (volume.restrict (Ioi 0)) :=
    .of_forall fun n ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioc
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ᵐ ξ ∂(volume.restrict (Ioi 0)),
      ‖(Ioc (a n) (b n)).indicator f ξ‖ ≤ ‖f ξ‖ :=
    .of_forall fun n ↦ .of_forall fun ξ ↦ norm_indicator_le_norm_self f ξ
  have hlim : ∀ᵐ ξ ∂(volume.restrict (Ioi 0)),
      Tendsto (fun n : ℕ ↦ (Ioc (a n) (b n)).indicator f ξ) atTop (𝓝 (f ξ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
    have hna : ∀ᶠ n : ℕ in atTop, a n < ξ := by
      have ha_tend : Tendsto a atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact ha_tend.eventually (gt_mem_nhds hξ)
    have hnb : ∀ᶠ n : ℕ in atTop, ξ ≤ b n := by
      have hb_tend : Tendsto b atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact hb_tend.eventually (eventually_ge_atTop ξ)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hna, hnb] with n h1 h2
    have hmem : ξ ∈ Ioc (a n) (b n) := ⟨h1, h2⟩
    rw [Set.indicator_of_mem hmem]
  exact tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ ‖f ξ‖) hmeas hbound hf.norm hlim

private lemma tendsto_nat_inv_succ :
    Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_nat_succ :
    Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

private lemma sign_mul_abs (a : ℝ) : Real.sign a * |a| = a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

private lemma integral_sin_sub_linear_rpow {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (a : ℝ) :
    ∫ ξ in Ioi (0 : ℝ), (Real.sin (a * ξ) - a * ξ) * ξ ^ (-(α + 1)) =
      Real.sign a * |a| ^ α *
        (Real.pi / (2 * Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2))) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Real.zero_rpow (by linarith : α ≠ 0)]
  have hint_sin := integrableOn_sin_sub_linear_rpow hα₁ hα₂ a
  have hq0 : 0 < α - 1 := by linarith
  have hq2 : α - 1 < 2 := by linarith
  have hint_cos := TauCeti.integrableOn_rpow_neg_mul_one_sub_cos hq0 hq2 (t := a)
  let B : ℝ → ℝ := fun x ↦ (Real.sin (a * x) - a * x) * x ^ (-α) / α
  have h_ibp (n : ℕ) :
      ∫ ξ in (((n : ℝ) + 1)⁻¹)..((n : ℝ) + 1), (Real.sin (a * ξ) - a * ξ) * ξ ^ (-(α + 1)) =
        (-B ((n : ℝ) + 1) + B (((n : ℝ) + 1)⁻¹)) -
        (a / α) * ∫ ξ in (((n : ℝ) + 1)⁻¹)..((n : ℝ) + 1),
          ξ ^ (-((α - 1) + 1)) * (1 - Real.cos (a * ξ)) := by
    let p : ℝ := ((n : ℝ) + 1)⁻¹
    let q : ℝ := (n : ℝ) + 1
    have hp0 : 0 < p := by positivity
    have hpq : p ≤ q := by
      have h1 : (1 : ℝ) ≤ q := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (inv_le_one_of_one_le₀ h1).trans h1
    let u : ℝ → ℝ := fun ξ ↦ Real.sin (a * ξ) - a * ξ
    let u' : ℝ → ℝ := fun ξ ↦ a * (Real.cos (a * ξ) - 1)
    let v : ℝ → ℝ := fun ξ ↦ -(ξ ^ (-α) / α)
    let v' : ℝ → ℝ := fun ξ ↦ ξ ^ (-(α + 1))
    have hu_cont : ContinuousOn u (uIcc p q) :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).sub
        (continuous_const.mul continuous_id)).continuousOn
    have hv_cont : ContinuousOn v (uIcc p q) := by
      rw [uIcc_of_le hpq]
      exact (continuousOn_id.rpow_const fun ξ (hξ : ξ ∈ Icc p q) ↦
        Or.inl (lt_of_lt_of_le hp0 hξ.1).ne').div_const α |>.neg
    have hu_deriv : ∀ ξ ∈ Ioo (min p q) (max p q), HasDerivAt u (u' ξ) ξ := fun ξ _ ↦ by
      have hmul : HasDerivAt (fun t : ℝ ↦ a * t) a ξ := by
        simpa using (hasDerivAt_id ξ).const_mul a
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (a * t)) (Real.cos (a * ξ) * a) ξ :=
        (Real.hasDerivAt_sin (a * ξ)).comp ξ hmul
      convert h1.sub hmul using 1; dsimp only [u']; ring
    have hv_deriv : ∀ ξ ∈ Ioo (min p q) (max p q), HasDerivAt v (v' ξ) ξ := fun ξ hξ ↦ by
      have hξ0 : 0 < ξ := lt_trans hp0 (min_eq_left hpq ▸ hξ.1)
      have hd := (Real.hasDerivAt_rpow_const (Or.inl hξ0.ne') (p := -α)).div_const α |>.neg
      convert hd using 1; dsimp only [v']
      have hpow : ξ ^ (-α - 1) = ξ ^ (-(α + 1)) := by congr 1; ring
      rw [hpow]; field_simp [(by linarith : α ≠ 0)]
    have hu'_int : IntervalIntegrable u' volume p q :=
      (continuous_const.mul ((Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).sub continuous_const)).intervalIntegrable p q
    have hv'_int : IntervalIntegrable v' volume p q := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hpq]
      exact continuousOn_id.rpow_const fun ξ (hξ : ξ ∈ Icc p q) ↦
        Or.inl (lt_of_lt_of_le hp0 hξ.1).ne'
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
    have hright : ∫ ξ in p..q, u' ξ * v ξ =
        (a / α) * ∫ ξ in p..q, ξ ^ (-((α - 1) + 1)) * (1 - Real.cos (a * ξ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      dsimp only [u', v]; rw [show -((α - 1) + 1) = -α by ring]; ring
    rw [hibp, hright]; dsimp only [B, u, v, p, q]; ring
  have hbound_top : Tendsto (fun n : ℕ ↦ -B ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun x : ℝ ↦ (1 + |a| * x) * x ^ (-α) / α) atTop (𝓝 0) := by
      have heq : (fun x : ℝ ↦ (1 + |a| * x) * x ^ (-α) / α) =ᶠ[atTop]
          fun x ↦ (x ^ (-α) + |a| * x ^ (1 - α)) / α := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hmul : x * x ^ (-α) = x ^ (1 - α) := by
          calc
            x * x ^ (-α) = x ^ (1 : ℝ) * x ^ (-α) := by rw [Real.rpow_one]
            _ = x ^ (1 + -α) := by rw [← Real.rpow_add hx]
            _ = x ^ (1 - α) := by rw [← sub_eq_add_neg]
        calc
          (1 + |a| * x) * x ^ (-α) / α = (x ^ (-α) + |a| * (x * x ^ (-α))) / α := by ring
          _ = (x ^ (-α) + |a| * x ^ (1 - α)) / α := by rw [hmul]
      have h1 : Tendsto (fun x : ℝ ↦ x ^ (-α)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have h2 : Tendsto (fun x : ℝ ↦ |a| * x ^ (1 - α)) atTop (𝓝 0) := by
        simpa [sub_eq_add_neg, neg_add_eq_sub] using
          (tendsto_const_nhds (x := |a|)).mul
            ((tendsto_rpow_neg_atTop (by linarith : 0 < α - 1)).congr fun x ↦ by
              congr 1; ring)
      have h3 : Tendsto (fun x : ℝ ↦ (x ^ (-α) + |a| * x ^ (1 - α)) / α) atTop (𝓝 ((0 + 0) / α)) :=
        (h1.add h2).div_const α
      rw [zero_add, zero_div] at h3
      exact h3.congr' heq.symm
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (hnorm.comp tendsto_nat_succ))
    have hq : 0 < (n : ℝ) + 1 := by positivity
    dsimp only [B]
    rw [Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hq _),
      abs_of_pos (by linarith : 0 < α)]
    have hbd : |Real.sin (a * ((n : ℝ) + 1)) - a * ((n : ℝ) + 1)| ≤ 1 + |a| * ((n : ℝ) + 1) := by
      calc
        |Real.sin (a * ((n : ℝ) + 1)) - a * ((n : ℝ) + 1)|
            ≤ |Real.sin (a * ((n : ℝ) + 1))| + |a * ((n : ℝ) + 1)| := abs_sub _ _
        _ ≤ 1 + |a| * ((n : ℝ) + 1) := by
            rw [abs_mul, abs_of_pos hq]; exact add_le_add (Real.abs_sin_le_one _) le_rfl
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hq.le _)) (by linarith)
  have hbound_bot : Tendsto (fun n : ℕ ↦ B (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun p : ℝ ↦ (|a| ^ 3 / 6) * p ^ (3 - α) / α) (𝓝[>] 0) (𝓝 0) := by
      have hpow : Tendsto (fun p : ℝ ↦ p ^ (3 - α)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow (by linarith : (3 - α : ℝ) ≠ 0)] using
          ((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ 3 - α)).tendsto 0).mono_left
            nhdsWithin_le_nhds
      simpa using ((tendsto_const_nhds.mul hpow).div_const α)
    have hinv_within : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_nat_inv_succ, .of_forall fun _ ↦ Set.mem_Ioi.mpr (by positivity)⟩
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (hnorm.comp hinv_within))
    have hp : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    dsimp only [B]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp _),
      abs_of_pos (by linarith : 0 < α)]
    have hmul : (((n : ℝ) + 1)⁻¹) ^ (3 : ℕ) * (((n : ℝ) + 1)⁻¹) ^ (-α) =
        (((n : ℝ) + 1)⁻¹) ^ (3 - α) := by
      rw [← Real.rpow_natCast (((n : ℝ) + 1)⁻¹) 3, ← Real.rpow_add hp]
      congr 1
    calc
      |Real.sin (a * ((n : ℝ) + 1)⁻¹) - a * ((n : ℝ) + 1)⁻¹| * (((n : ℝ) + 1)⁻¹) ^ (-α) / α
          ≤ ((|a| ^ 3 / 6) * (((n : ℝ) + 1)⁻¹) ^ 3) * (((n : ℝ) + 1)⁻¹) ^ (-α) / α :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (abs_sin_mul_sub_le hp.le) (Real.rpow_nonneg hp.le _))
              (by linarith)
      _ = (|a| ^ 3 / 6) * ((((n : ℝ) + 1)⁻¹) ^ (3 : ℕ) * (((n : ℝ) + 1)⁻¹) ^ (-α)) / α := by ring
      _ = (|a| ^ 3 / 6) * (((n : ℝ) + 1)⁻¹) ^ (3 - α) / α := by rw [hmul]
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      (-B ((n : ℝ) + 1) + B (((n : ℝ) + 1)⁻¹)) -
      (a / α) * ∫ ξ in (((n : ℝ) + 1)⁻¹)..((n : ℝ) + 1),
        ξ ^ (-((α - 1) + 1)) * (1 - Real.cos (a * ξ))) atTop
      (𝓝 (-(a / α) * ∫ ξ in Ioi (0 : ℝ), ξ ^ (-((α - 1) + 1)) * (1 - Real.cos (a * ξ)))) := by
    have h := (hbound_top.add hbound_bot).sub
      ((tendsto_const_nhds (x := a / α)).mul (tendsto_intervalIntegral_inv_succ_succ hint_cos))
    simpa [neg_mul] using h
  have heq := tendsto_nhds_unique (tendsto_intervalIntegral_inv_succ_succ hint_sin)
    (hlim_rhs.congr fun n ↦ (h_ibp n).symm)
  rw [heq, TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos hq0 hq2 a]
  have hGa : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one (by linarith)
  have hsin : Real.sin (Real.pi * (α - 1) / 2) = -Real.cos (Real.pi * α / 2) := by
    have h1 : Real.pi * (α - 1) / 2 = -(Real.pi / 2 - Real.pi * α / 2) := by ring
    rw [h1, Real.sin_neg, Real.sin_pi_div_two_sub]
  have hsign : a * |a| ^ (α - 1) = Real.sign a * |a| ^ α := by
    have hpow : |a| * |a| ^ (α - 1) = |a| ^ α := by
      calc
        |a| * |a| ^ (α - 1) = |a| ^ (1 : ℝ) * |a| ^ (α - 1) := by rw [Real.rpow_one]
        _ = |a| ^ (1 + (α - 1)) := by rw [← Real.rpow_add (abs_pos.mpr ha)]
        _ = |a| ^ α := by congr 1; ring
    calc
      a * |a| ^ (α - 1) = (Real.sign a * |a|) * |a| ^ (α - 1) := by rw [sign_mul_abs]
      _ = Real.sign a * (|a| * |a| ^ (α - 1)) := by ring
      _ = Real.sign a * |a| ^ α := by rw [hpow]
  have hGne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hcos_ne : Real.cos (Real.pi * α / 2) ≠ 0 := by
    have hpos : 0 < Real.cos (Real.pi - Real.pi * α / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    rw [Real.cos_pi_sub] at hpos; linarith
  rw [sub_add_cancel, hGa, hsin]
  calc
    -(a / α) * (|a| ^ (α - 1) * (Real.pi / (2 * Real.Gamma α * -Real.cos (Real.pi * α / 2))))
        = (a * |a| ^ (α - 1)) * (Real.pi / (2 * (α * Real.Gamma α) * Real.cos (Real.pi * α / 2))) :=
          by field_simp [hGne, hcos_ne, (by linarith : α ≠ 0)]
    _ = Real.sign a * |a| ^ α * (Real.pi / (2 * (α * Real.Gamma α) * Real.cos (Real.pi * α / 2))) :=
          by rw [hsign]

private lemma integral_cos_div_tail_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun R : ℝ ↦ ∫ u in (a * R)..R, Real.cos u / u) atTop (𝓝 0) := by
  let m : ℝ := min a 1
  have hm : 0 < m := lt_min ha one_pos
  let K : ℝ := 2 / m + |1 - a| / m ^ 2
  have hint (R : ℝ) (hR : 1 ≤ R) :
      |∫ u in (a * R)..R, Real.cos u / u| ≤ K * R⁻¹ := by
    have hm_le : m * R ≤ min (a * R) R := le_min
      (mul_le_mul_of_nonneg_right (min_le_left a 1) (by linarith))
      (by simpa [m] using mul_le_mul_of_nonneg_right (min_le_right a 1) (by linarith))
    have hpos_uIcc : ∀ u ∈ uIcc (a * R) R, m * R ≤ u ∧ 0 < u := fun u hu ↦
      ⟨hm_le.trans hu.1, lt_of_lt_of_le (mul_pos hm (by linarith)) (hm_le.trans hu.1)⟩
    let u : ℝ → ℝ := fun x ↦ x⁻¹
    let u' : ℝ → ℝ := fun x ↦ -(x ^ 2)⁻¹
    let v : ℝ → ℝ := Real.sin
    let v' : ℝ → ℝ := Real.cos
    have hu_cont : ContinuousOn u (uIcc (a * R) R) :=
      continuousOn_id.inv₀ fun x hx ↦ (hpos_uIcc x hx).2.ne'
    have hv_cont : ContinuousOn v (uIcc (a * R) R) := Real.continuous_sin.continuousOn
    have hu_deriv : ∀ x ∈ Ioo (min (a * R) R) (max (a * R) R), HasDerivAt u (u' x) x := fun x hx ↦
      by simpa [u, u'] using hasDerivAt_inv (hpos_uIcc x ⟨hx.1.le, hx.2.le⟩).2.ne'
    have hv_deriv : ∀ x ∈ Ioo (min (a * R) R) (max (a * R) R), HasDerivAt v (v' x) x :=
      fun x _ ↦ Real.hasDerivAt_sin x
    have hu'_int : IntervalIntegrable u' volume (a * R) R :=
      ContinuousOn.intervalIntegrable
        (continuousOn_id.pow 2 |>.inv₀ (fun x hx ↦ pow_ne_zero 2 (hpos_uIcc x hx).2.ne') |>.neg)
    have hv'_int : IntervalIntegrable v' volume (a * R) R :=
      Real.continuous_cos.intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
    have heq_lhs : ∫ x in (a * R)..R, Real.cos x / x = ∫ x in (a * R)..R, u x * v' x :=
      intervalIntegral.integral_congr fun x _ ↦ by dsimp only [u, v']; ring
    have hb1 : |u R * v R| ≤ (1 / m) * R⁻¹ := by
      dsimp only [u, v]
      rw [abs_mul, abs_inv, abs_of_pos (by linarith)]
      calc
        R⁻¹ * |Real.sin R| ≤ R⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
        _ = (1 / 1) * R⁻¹ := by ring
        _ ≤ (1 / m) * R⁻¹ := mul_le_mul_of_nonneg_right
            (one_div_le_one_div_of_le hm (min_le_right a 1)) (by positivity)
    have hb2 : |u (a * R) * v (a * R)| ≤ (1 / m) * R⁻¹ := by
      dsimp only [u, v]
      rw [abs_mul, abs_inv, abs_of_pos (mul_pos ha (by linarith))]
      calc
        (a * R)⁻¹ * |Real.sin (a * R)| ≤ (a * R)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
        _ = (1 / a) * R⁻¹ := by rw [mul_inv]; ring
        _ ≤ (1 / m) * R⁻¹ := mul_le_mul_of_nonneg_right
            (one_div_le_one_div_of_le hm (min_le_left a 1)) (by positivity)
    have hb3 : |∫ x in (a * R)..R, u' x * v x| ≤ (|1 - a| / m ^ 2) * R⁻¹ := by
      have hnorm : ‖∫ x in (a * R)..R, u' x * v x‖ ≤ (1 / (m * R) ^ 2) * |R - a * R| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
        have hx_mem : x ∈ uIcc (a * R) R := uIoc_subset_uIcc hx
        have hxm : m * R ≤ x := (hpos_uIcc x hx_mem).1
        dsimp only [u', v]
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_inv, abs_of_nonneg (sq_nonneg x)]
        calc
          (x ^ 2)⁻¹ * |Real.sin x| ≤ (x ^ 2)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
          _ = 1 / x ^ 2 := by rw [mul_one, inv_eq_one_div]
          _ ≤ 1 / (m * R) ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos (mul_pos hm (by linarith)))
              (pow_le_pow_left₀ (mul_pos hm (by linarith)).le hxm 2)
      rw [Real.norm_eq_abs] at hnorm
      refine hnorm.trans_eq ?_
      rw [show R - a * R = (1 - a) * R by ring, abs_mul, abs_of_pos (by linarith : 0 < R)]
      have hRne : R ≠ 0 := by linarith
      field_simp [hRne, hm.ne']
    rw [heq_lhs, hibp]
    calc
      |u R * v R - u (a * R) * v (a * R) - ∫ x in (a * R)..R, u' x * v x|
          ≤ |u R * v R - u (a * R) * v (a * R)| + |∫ x in (a * R)..R, u' x * v x| := abs_sub _ _
      _ ≤ (|u R * v R| + |u (a * R) * v (a * R)|) + |∫ x in (a * R)..R, u' x * v x| :=
            add_le_add (abs_sub _ _) le_rfl
      _ ≤ ((1 / m) * R⁻¹ + (1 / m) * R⁻¹) + (|1 - a| / m ^ 2) * R⁻¹ :=
            add_le_add (add_le_add hb1 hb2) hb3
      _ = K * R⁻¹ := by dsimp only [K]; ring
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.mpr ⟨1, fun R hR ↦ by simpa [Real.norm_eq_abs] using hint R hR⟩) ?_)
  simpa using (tendsto_const_nhds (x := K)).mul tendsto_inv_atTop_zero

private lemma integral_cos_div_origin_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ ↦ ∫ u in (a * ε)..ε, Real.cos u / u) (𝓝[>] 0) (𝓝 (-Real.log a)) := by
  have hlog (ε : ℝ) (hε : 0 < ε) : ∫ u in (a * ε)..ε, u⁻¹ = -Real.log a := by
    rw [integral_inv_of_pos (mul_pos ha hε) hε, div_mul_cancel_right₀ hε.ne', Real.log_inv]
  have hdiff (ε : ℝ) (hε : 0 < ε) :
      ∫ u in (a * ε)..ε, Real.cos u / u =
        (∫ u in (a * ε)..ε, (Real.cos u - 1) / u) + (-Real.log a) := by
    have hpos : ∀ u ∈ uIcc (a * ε) ε, 0 < u := fun u hu ↦
      lt_of_lt_of_le (lt_min (mul_pos ha hε) hε) hu.1
    have h1 : IntervalIntegrable (fun u : ℝ ↦ (Real.cos u - 1) / u) volume (a * ε) ε :=
      ContinuousOn.intervalIntegrable
        ((Real.continuous_cos.continuousOn.sub continuousOn_const).div continuousOn_id
          fun u hu ↦ (hpos u hu).ne')
    have h2 : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume (a * ε) ε :=
      ContinuousOn.intervalIntegrable (continuousOn_id.inv₀ fun u hu ↦ (hpos u hu).ne')
    rw [← hlog ε hε, ← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hu0 : u ≠ 0 := (hpos u hu).ne'
    field_simp [hu0]; ring
  have hrem : Tendsto (fun ε : ℝ ↦ ∫ u in (a * ε)..ε, (Real.cos u - 1) / u) (𝓝[>] 0) (𝓝 0) := by
    have hbd (ε : ℝ) (hε : 0 < ε) :
        |∫ u in (a * ε)..ε, (Real.cos u - 1) / u| ≤ (max a 1 * |1 - a| / 2) * ε ^ 2 := by
      have hnorm : ‖∫ u in (a * ε)..ε, (Real.cos u - 1) / u‖ ≤
          (max a 1 * ε / 2) * |ε - a * ε| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
        have hu_mem : u ∈ uIcc (a * ε) ε := uIoc_subset_uIcc hu
        have hu0 : 0 < u := lt_of_lt_of_le (lt_min (mul_pos ha hε) hε) hu_mem.1
        have hu_le : u ≤ max a 1 * ε := hu_mem.2.trans (max_le
          (mul_le_mul_of_nonneg_right (le_max_left a 1) hε.le)
          (by simpa using mul_le_mul_of_nonneg_right (le_max_right a 1) hε.le))
        have hcos : 1 - Real.cos u ≤ u ^ 2 / 2 := by
          linarith [Real.one_sub_sq_div_two_le_cos (x := u)]
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hu0, show |Real.cos u - 1| = 1 - Real.cos u by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one u))]]
        calc
          (1 - Real.cos u) / u ≤ (u ^ 2 / 2) / u := div_le_div_of_nonneg_right hcos hu0.le
          _ = u / 2 := by field_simp [hu0.ne']
          _ ≤ max a 1 * ε / 2 := div_le_div_of_nonneg_right hu_le (by norm_num)
      rw [Real.norm_eq_abs] at hnorm
      refine hnorm.trans_eq ?_
      rw [show ε - a * ε = (1 - a) * ε by ring, abs_mul, abs_of_pos hε]; ring
    have hzero : Tendsto (fun ε : ℝ ↦ (max a 1 * |1 - a| / 2) * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous fun ε : ℝ ↦ (max a 1 * |1 - a| / 2) * ε ^ 2 :=
        continuous_const.mul (continuous_id.pow 2)
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hzero)
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simpa [Real.norm_eq_abs] using hbd ε hε
  have hsum := hrem.add (tendsto_const_nhds (x := -Real.log a))
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (hdiff ε hε).symm

private lemma integral_sin_sub_sin_rpow_neg_two_pos {a : ℝ} (ha : 0 < a) :
    ∫ ξ in Ioi (0 : ℝ), (Real.sin (a * ξ) - a * Real.sin ξ) * ξ ^ (-2 : ℝ) =
      -a * Real.log a := by
  have hint := integrableOn_sin_sub_sin_rpow_neg_two a
  let B : ℝ → ℝ := fun x ↦ (Real.sin (a * x) - a * Real.sin x) / x
  have h_ibp (n : ℕ) :
      ∫ ξ in (((n : ℝ) + 1)⁻¹)..((n : ℝ) + 1), (Real.sin (a * ξ) - a * Real.sin ξ) * ξ ^ (-2 : ℝ) =
        (-B ((n : ℝ) + 1) + B (((n : ℝ) + 1)⁻¹)) +
        a * ((∫ u in (a * ((n : ℝ) + 1)⁻¹)..(((n : ℝ) + 1)⁻¹), Real.cos u / u) -
             ∫ u in (a * ((n : ℝ) + 1))..((n : ℝ) + 1), Real.cos u / u) := by
    let p : ℝ := ((n : ℝ) + 1)⁻¹
    let q : ℝ := (n : ℝ) + 1
    have hp0 : 0 < p := by positivity
    have hpq : p ≤ q := by
      have h1 : (1 : ℝ) ≤ q := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (inv_le_one_of_one_le₀ h1).trans h1
    let u : ℝ → ℝ := fun ξ ↦ Real.sin (a * ξ) - a * Real.sin ξ
    let u' : ℝ → ℝ := fun ξ ↦ a * (Real.cos (a * ξ) - Real.cos ξ)
    let v : ℝ → ℝ := fun ξ ↦ -ξ⁻¹
    let v' : ℝ → ℝ := fun ξ ↦ ξ ^ (-2 : ℝ)
    have hu_cont : ContinuousOn u (uIcc p q) :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).sub
        (continuous_const.mul Real.continuous_sin)).continuousOn
    have hv_cont : ContinuousOn v (uIcc p q) := by
      rw [uIcc_of_le hpq]
      exact (continuousOn_id.inv₀ fun ξ (hξ : ξ ∈ Icc p q) ↦
        (lt_of_lt_of_le hp0 hξ.1).ne').neg
    have hu_deriv : ∀ ξ ∈ Ioo (min p q) (max p q), HasDerivAt u (u' ξ) ξ := fun ξ _ ↦ by
      have hmul : HasDerivAt (fun t : ℝ ↦ a * t) a ξ := by
        simpa using (hasDerivAt_id ξ).const_mul a
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (a * t)) (Real.cos (a * ξ) * a) ξ :=
        (Real.hasDerivAt_sin (a * ξ)).comp ξ hmul
      have h2 : HasDerivAt (fun t : ℝ ↦ a * Real.sin t) (a * Real.cos ξ) ξ :=
        (Real.hasDerivAt_sin ξ).const_mul a
      convert h1.sub h2 using 1; dsimp only [u']; ring
    have hv_deriv : ∀ ξ ∈ Ioo (min p q) (max p q), HasDerivAt v (v' ξ) ξ := fun ξ hξ ↦ by
      have hξ0 : 0 < ξ := lt_trans hp0 (min_eq_left hpq ▸ hξ.1)
      have hd := (hasDerivAt_inv hξ0.ne').neg
      convert hd using 1; dsimp only [v']
      rw [neg_neg, ← Real.rpow_natCast ξ 2, ← Real.rpow_neg hξ0.le]; norm_num
    have hu'_int : IntervalIntegrable u' volume p q :=
      (continuous_const.mul ((Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).sub Real.continuous_cos)).intervalIntegrable p q
    have hv'_int : IntervalIntegrable v' volume p q := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hpq]
      exact continuousOn_id.rpow_const fun ξ (hξ : ξ ∈ Icc p q) ↦
        Or.inl (lt_of_lt_of_le hp0 hξ.1).ne'
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
    have hcos_a : ∫ ξ in p..q, Real.cos (a * ξ) / ξ = ∫ u in (a * p)..(a * q), Real.cos u / u := by
      have hcomp := intervalIntegral.integral_comp_mul_left (f := fun x : ℝ ↦ Real.cos x / x)
        (a := p) (b := q) ha.ne'
      have hcomp' : a * ∫ ξ in p..q, Real.cos (a * ξ) / (a * ξ) =
          ∫ u in (a * p)..(a * q), Real.cos u / u := by
        rw [hcomp, smul_eq_mul, mul_inv_cancel_left₀ ha.ne']
      rw [← hcomp', ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      have hane : a ≠ 0 := ha.ne'; field_simp [hane]
    have hcos_diff : -(∫ ξ in p..q, u' ξ * v ξ) =
        a * ((∫ u in (a * p)..p, Real.cos u / u) - ∫ u in (a * q)..q, Real.cos u / u) := by
      have h1 : IntervalIntegrable (fun ξ : ℝ ↦ Real.cos (a * ξ) / ξ) volume p q := by
        refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hpq]
        exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.div
          continuousOn_id fun ξ (hξ : ξ ∈ Icc p q) ↦ (lt_of_lt_of_le hp0 hξ.1).ne'
      have h2 : IntervalIntegrable (fun ξ : ℝ ↦ Real.cos ξ / ξ) volume p q := by
        refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hpq]
        exact Real.continuous_cos.continuousOn.div continuousOn_id
          fun ξ (hξ : ξ ∈ Icc p q) ↦ (lt_of_lt_of_le hp0 hξ.1).ne'
      have hrew : -(∫ ξ in p..q, u' ξ * v ξ) =
          a * ((∫ ξ in p..q, Real.cos (a * ξ) / ξ) - ∫ ξ in p..q, Real.cos ξ / ξ) := by
        rw [← intervalIntegral.integral_sub h1 h2, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun ξ _ ↦ ?_; dsimp only [u', v]; ring
      have hsplit : (∫ u in (a * p)..(a * q), Real.cos u / u) - ∫ u in p..q, Real.cos u / u =
          (∫ u in (a * p)..p, Real.cos u / u) - ∫ u in (a * q)..q, Real.cos u / u := by
        have hic : ∀ {c d : ℝ}, 0 < c → 0 < d →
            IntervalIntegrable (fun u : ℝ ↦ Real.cos u / u) volume c d := fun hc hd ↦
          ContinuousOn.intervalIntegrable (Real.continuous_cos.continuousOn.div continuousOn_id
            fun u hu ↦ (lt_of_lt_of_le (lt_min hc hd) hu.1).ne')
        have h12 := intervalIntegral.integral_add_adjacent_intervals
          (hic (mul_pos ha hp0) hp0) (hic hp0 (mul_pos ha (hp0.trans_le hpq)))
        have h23 := intervalIntegral.integral_add_adjacent_intervals
          (hic hp0 (mul_pos ha (hp0.trans_le hpq)))
          (hic (mul_pos ha (hp0.trans_le hpq)) (hp0.trans_le hpq))
        linarith
      rw [hrew, hcos_a, hsplit]
    rw [hibp, sub_eq_add_neg (u q * v q - u p * v p), hcos_diff]; dsimp only [B, u, v, p, q]; ring
  have hbound_top : Tendsto (fun n : ℕ ↦ -B ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ (1 + |a|) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 1 + |a|)).mul
        (tendsto_inv_atTop_zero.comp tendsto_nat_succ)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim)
    have hq : 0 < (n : ℝ) + 1 := by positivity
    dsimp only [B]
    rw [Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos hq]
    have hbd : |Real.sin (a * ((n : ℝ) + 1)) - a * Real.sin ((n : ℝ) + 1)| ≤ 1 + |a| := by
      calc
        |Real.sin (a * ((n : ℝ) + 1)) - a * Real.sin ((n : ℝ) + 1)|
            ≤ |Real.sin (a * ((n : ℝ) + 1))| + |a * Real.sin ((n : ℝ) + 1)| := abs_sub _ _
        _ = |Real.sin (a * ((n : ℝ) + 1))| + |a| * |Real.sin ((n : ℝ) + 1)| := by rw [abs_mul]
        _ ≤ 1 + |a| * 1 := add_le_add (Real.abs_sin_le_one _)
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg a))
        _ = 1 + |a| := by rw [mul_one]
    exact (div_le_div_of_nonneg_right hbd hq.le).trans_eq (by ring)
  have hbound_bot : Tendsto (fun n : ℕ ↦ B (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    have hzero : Tendsto (fun n : ℕ ↦ (|a| ^ 3 / 6 + |a| / 6) * (((n : ℝ) + 1)⁻¹) ^ 2)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := |a| ^ 3 / 6 + |a| / 6)).mul
        (tendsto_nat_inv_succ.pow 2)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero)
    have hp : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    dsimp only [B]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp]
    have hlin : Real.sin (a * ((n : ℝ) + 1)⁻¹) - a * Real.sin (((n : ℝ) + 1)⁻¹) =
        (Real.sin (a * ((n : ℝ) + 1)⁻¹) - a * ((n : ℝ) + 1)⁻¹) -
          a * (Real.sin (((n : ℝ) + 1)⁻¹) - ((n : ℝ) + 1)⁻¹) := by ring
    have hsin1 : |Real.sin (((n : ℝ) + 1)⁻¹) - ((n : ℝ) + 1)⁻¹| ≤ (((n : ℝ) + 1)⁻¹) ^ 3 / 6 := by
      have h := abs_sin_mul_sub_le (a := 1) hp.le
      rw [one_mul, abs_one, one_pow] at h
      linarith
    have hbd : |Real.sin (a * ((n : ℝ) + 1)⁻¹) - a * Real.sin (((n : ℝ) + 1)⁻¹)| ≤
        (|a| ^ 3 / 6 + |a| / 6) * (((n : ℝ) + 1)⁻¹) ^ 3 := by
      rw [hlin]
      calc
        |(Real.sin (a * ((n : ℝ) + 1)⁻¹) - a * ((n : ℝ) + 1)⁻¹) -
            a * (Real.sin (((n : ℝ) + 1)⁻¹) - ((n : ℝ) + 1)⁻¹)|
            ≤ |Real.sin (a * ((n : ℝ) + 1)⁻¹) - a * ((n : ℝ) + 1)⁻¹| +
              |a| * |Real.sin (((n : ℝ) + 1)⁻¹) - ((n : ℝ) + 1)⁻¹| := by
              rw [← abs_mul]; exact abs_sub _ _
        _ ≤ (|a| ^ 3 / 6) * (((n : ℝ) + 1)⁻¹) ^ 3 + |a| * ((((n : ℝ) + 1)⁻¹) ^ 3 / 6) :=
              add_le_add (abs_sin_mul_sub_le hp.le)
                (mul_le_mul_of_nonneg_left hsin1 (abs_nonneg a))
        _ = (|a| ^ 3 / 6 + |a| / 6) * (((n : ℝ) + 1)⁻¹) ^ 3 := by ring
    calc
      |Real.sin (a * ((n : ℝ) + 1)⁻¹) - a * Real.sin (((n : ℝ) + 1)⁻¹)| / ((n : ℝ) + 1)⁻¹
          ≤ ((|a| ^ 3 / 6 + |a| / 6) * (((n : ℝ) + 1)⁻¹) ^ 3) / ((n : ℝ) + 1)⁻¹ :=
            div_le_div_of_nonneg_right hbd hp.le
      _ = (|a| ^ 3 / 6 + |a| / 6) * (((n : ℝ) + 1)⁻¹) ^ 2 := by
            have hpne := hp.ne'; field_simp [hpne]
  have hinv_within : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_nat_inv_succ, .of_forall fun _ ↦ Set.mem_Ioi.mpr (by positivity)⟩
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      (-B ((n : ℝ) + 1) + B (((n : ℝ) + 1)⁻¹)) +
      a * ((∫ u in (a * ((n : ℝ) + 1)⁻¹)..(((n : ℝ) + 1)⁻¹), Real.cos u / u) -
           ∫ u in (a * ((n : ℝ) + 1))..((n : ℝ) + 1), Real.cos u / u)) atTop
      (𝓝 ((0 + 0) + a * (-Real.log a - 0))) :=
    (hbound_top.add hbound_bot).add ((tendsto_const_nhds (x := a)).mul
      (((integral_cos_div_origin_tendsto ha).comp hinv_within).sub
        ((integral_cos_div_tail_tendsto ha).comp tendsto_nat_succ)))
  have heq := tendsto_nhds_unique (tendsto_intervalIntegral_inv_succ_succ hint)
    (hlim_rhs.congr fun n ↦ (h_ibp n).symm)
  simpa using heq

private lemma integral_sin_sub_sin_rpow_neg_two_eq (a : ℝ) :
    ∫ ξ in Ioi (0 : ℝ), (Real.sin (a * ξ) - a * Real.sin ξ) * ξ ^ (-2 : ℝ) =
      -(Real.sign a * |a| * Real.log |a|) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hpos := integral_sin_sub_sin_rpow_neg_two_pos (neg_pos.mpr ha)
    have hrew : (fun ξ : ℝ ↦ (Real.sin (a * ξ) - a * Real.sin ξ) * ξ ^ (-2 : ℝ)) =
        fun ξ ↦ -((Real.sin ((-a) * ξ) - (-a) * Real.sin ξ) * ξ ^ (-2 : ℝ)) := funext fun ξ ↦ by
      rw [neg_mul, Real.sin_neg]; ring
    rw [hrew, integral_neg, hpos, Real.sign_of_neg ha, abs_of_neg ha]; ring
  · simp
  · rw [integral_sin_sub_sin_rpow_neg_two_pos ha, Real.sign_of_pos ha, abs_of_pos ha]; ring

private lemma integral_sinComb_rpow {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (t s : ℝ) :
    ∫ ξ in Ioi (0 : ℝ), sinComb t s ξ * ξ ^ (-(α + 1)) =
      if α ≠ 1 then
        (Real.sign t * |t| ^ α + Real.sign (-s) * |s| ^ α -
            Real.sign (t - s) * |t - s| ^ α) *
          (Real.pi / (2 * Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2)))
      else
        -(Real.sign t * |t| * Real.log |t| + Real.sign (-s) * |s| * Real.log |s| -
            Real.sign (t - s) * |t - s| * Real.log |t - s|) := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.ne h]
    have ht := Real.integrableOn_sin_mul_div_rpow_Ioi (α := α + 1) (by linarith) (by linarith) t
    have hs := Real.integrableOn_sin_mul_div_rpow_Ioi (α := α + 1) (by linarith) (by linarith) s
    have hts := Real.integrableOn_sin_mul_div_rpow_Ioi (α := α + 1) (by linarith) (by linarith)
      (t - s)
    have hrew : EqOn (fun ξ : ℝ ↦ sinComb t s ξ * ξ ^ (-(α + 1)))
        (fun ξ ↦ Real.sin (t * ξ) / ξ ^ (α + 1) - Real.sin (s * ξ) / ξ ^ (α + 1) -
          Real.sin ((t - s) * ξ) / ξ ^ (α + 1)) (Ioi 0) := fun ξ (hξ : 0 < ξ) ↦ by
      dsimp only [sinComb]
      rw [Real.rpow_neg hξ.le, div_eq_mul_inv]; ring
    have hconst : (2 * Real.rieszFluxConst (α + 1))⁻¹ =
        Real.pi / (2 * Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2)) := by
      rw [Real.rieszFluxConst_eq_Gamma_mul_sin (by linarith)]
      have hsin : Real.sin (Real.pi * (α + 1) / 2) = Real.cos (Real.pi * α / 2) := by
        rw [show Real.pi * (α + 1) / 2 = Real.pi * α / 2 + Real.pi / 2 by ring,
          Real.sin_add_pi_div_two]
      rw [hsin]
      have hG : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hC : Real.cos (Real.pi * α / 2) ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩).ne'
      field_simp [hG, hC, Real.pi_ne_zero]
    have h_eq :
        ∫ ξ in Ioi (0 : ℝ), sinComb t s ξ * ξ ^ (-(α + 1)) =
          (∫ ξ in Ioi (0 : ℝ),
            Real.sin (t * ξ) / ξ ^ (α + 1) - Real.sin (s * ξ) / ξ ^ (α + 1)) -
            ∫ ξ in Ioi (0 : ℝ), Real.sin ((t - s) * ξ) / ξ ^ (α + 1) := by
      rw [setIntegral_congr_fun measurableSet_Ioi hrew]
      exact integral_sub (ht.sub hs) hts
    rw [h_eq, integral_sub ht hs,
      Real.integral_sin_mul_div_rpow_Ioi_real (by linarith) (by linarith) t,
      Real.integral_sin_mul_div_rpow_Ioi_real (by linarith) (by linarith) s,
      Real.integral_sin_mul_div_rpow_Ioi_real (by linarith) (by linarith) (t - s),
      add_sub_cancel_right, hconst, Real.sign_neg]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd rfl h]
    have ht := integrableOn_sin_sub_sin_rpow_neg_two t
    have hs := integrableOn_sin_sub_sin_rpow_neg_two s
    have hts := integrableOn_sin_sub_sin_rpow_neg_two (t - s)
    have hrew : (fun ξ : ℝ ↦ sinComb t s ξ * ξ ^ (-((1 : ℝ) + 1))) =
        fun ξ ↦ (Real.sin (t * ξ) - t * Real.sin ξ) * ξ ^ (-2 : ℝ) -
          (Real.sin (s * ξ) - s * Real.sin ξ) * ξ ^ (-2 : ℝ) -
          (Real.sin ((t - s) * ξ) - (t - s) * Real.sin ξ) * ξ ^ (-2 : ℝ) := funext fun ξ ↦ by
      dsimp only [sinComb]; rw [show -((1 : ℝ) + 1) = (-2 : ℝ) by norm_num]; ring
    have h_eq :
        ∫ ξ in Ioi (0 : ℝ), sinComb t s ξ * ξ ^ (-((1 : ℝ) + 1)) =
          (∫ ξ in Ioi (0 : ℝ), (Real.sin (t * ξ) - t * Real.sin ξ) * ξ ^ (-2 : ℝ) -
            (Real.sin (s * ξ) - s * Real.sin ξ) * ξ ^ (-2 : ℝ)) -
            ∫ ξ in Ioi (0 : ℝ),
              (Real.sin ((t - s) * ξ) - (t - s) * Real.sin ξ) * ξ ^ (-2 : ℝ) := by
      rw [hrew]
      exact integral_sub (ht.sub hs) hts
    rw [h_eq, integral_sub ht hs,
      integral_sin_sub_sin_rpow_neg_two_eq t,
      integral_sin_sub_sin_rpow_neg_two_eq s,
      integral_sin_sub_sin_rpow_neg_two_eq (t - s), Real.sign_neg]
    ring
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt.ne' h]
    have ht := integrableOn_sin_sub_linear_rpow hgt hα₂ t
    have hs := integrableOn_sin_sub_linear_rpow hgt hα₂ s
    have hts := integrableOn_sin_sub_linear_rpow hgt hα₂ (t - s)
    have hrew : (fun ξ : ℝ ↦ sinComb t s ξ * ξ ^ (-(α + 1))) =
        fun ξ ↦ (Real.sin (t * ξ) - t * ξ) * ξ ^ (-(α + 1)) -
          (Real.sin (s * ξ) - s * ξ) * ξ ^ (-(α + 1)) -
          (Real.sin ((t - s) * ξ) - (t - s) * ξ) * ξ ^ (-(α + 1)) := funext fun ξ ↦ by
      dsimp only [sinComb]; ring
    have h_eq :
        ∫ ξ in Ioi (0 : ℝ), sinComb t s ξ * ξ ^ (-(α + 1)) =
          (∫ ξ in Ioi (0 : ℝ), (Real.sin (t * ξ) - t * ξ) * ξ ^ (-(α + 1)) -
            (Real.sin (s * ξ) - s * ξ) * ξ ^ (-(α + 1))) -
            ∫ ξ in Ioi (0 : ℝ),
              (Real.sin ((t - s) * ξ) - (t - s) * ξ) * ξ ^ (-(α + 1)) := by
      rw [hrew]
      exact integral_sub (ht.sub hs) hts
    rw [h_eq, integral_sub ht hs,
      integral_sin_sub_linear_rpow hgt hα₂ t,
      integral_sin_sub_linear_rpow hgt hα₂ s,
      integral_sin_sub_linear_rpow hgt hα₂ (t - s), Real.sign_neg]
    ring

/-! ### 2. Exact `L²(ℝ)` Inner Products and Unit-Time Kernel Norms -/

private lemma cosComb_neg (t s ξ : ℝ) : cosComb t s (-ξ) = cosComb t s ξ := by
  simp only [cosComb, mul_neg, Real.cos_neg]

private lemma sinComb_neg (t s ξ : ℝ) : sinComb t s (-ξ) = -sinComb t s ξ := by
  simp only [sinComb, mul_neg, Real.sin_neg]; ring

/-- Exact `L²(ℝ)` inner product of two causal moving-average kernels `fPlusLp` across all
`H₁, H₂ ∈ (0, 1)` and `t, s : ℝ`. -/
theorem inner_fPlusLp_eq {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (t s : ℝ) :
    ⟪fPlusLp (H₁ - 1 / 2) (abs_sub_half_lt_half hH₁) t,
      fPlusLp (H₂ - 1 / 2) (abs_sub_half_lt_half hH₂) s⟫_ℝ =
      let α := H₁ + H₂
      (1 / 2 : ℝ) * (Real.Gamma (H₁ + 1 / 2) * Real.Gamma (H₂ + 1 / 2)) *
        ((|t| ^ α + |s| ^ α - |t - s| ^ α) * Real.cos ((H₂ - H₁) * Real.pi / 2) /
            (Real.Gamma (α + 1) * Real.sin (Real.pi * α / 2)) +
          if α ≠ 1 then
            (Real.sign t * |t| ^ α + Real.sign (-s) * |s| ^ α -
                Real.sign (t - s) * |t - s| ^ α) * Real.sin ((H₂ - H₁) * Real.pi / 2) /
              (Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2))
          else
            -(Real.sign t * |t| * Real.log |t| + Real.sign (-s) * |s| * Real.log |s| -
                Real.sign (t - s) * |t - s| * Real.log |t - s|) *
              Real.sin ((H₂ - H₁) * Real.pi / 2) / (Real.Gamma (α + 1) * (Real.pi / 2))) := by
  have hsum := sum_hurst_mem_Ioo hH₁ hH₂
  set α : ℝ := H₁ + H₂
  let C₀ : ℝ := 1 / (2 * Real.pi) * Real.Gamma (H₁ + 1 / 2) * Real.Gamma (H₂ + 1 / 2)
  let g : ℝ → ℝ := fun ξ ↦
    (star (fPlusFourier t (H₁ - 1 / 2) ξ) * fPlusFourier s (H₂ - 1 / 2) ξ).re
  have hg_eq (ξ : ℝ) : g ξ = C₀ * ((cosComb t s ξ * Real.cos ((H₂ - H₁) * Real.pi / 2) +
      Real.sign ξ * sinComb t s ξ * Real.sin ((H₂ - H₁) * Real.pi / 2)) *
      |ξ| ^ (-(α + 1))) := by
    dsimp only [g, C₀, cosComb, sinComb]
    rw [star_fPlusFourier_mul_re]
    have h1 : (H₁ - 1 / 2) + 1 = H₁ + 1 / 2 := by ring
    have h2 : (H₂ - 1 / 2) + 1 = H₂ + 1 / 2 := by ring
    have h3 : (H₂ - 1 / 2) - (H₁ - 1 / 2) = H₂ - H₁ := by ring
    have h4 : (H₁ - 1 / 2) + (H₂ - 1 / 2) + 2 = α + 1 := by simp only [α]; ring
    rw [h1, h2, h3, h4]
  have hg_even : ∀ ξ : ℝ, g (-ξ) = g ξ := fun ξ ↦ by
    rw [hg_eq (-ξ), hg_eq ξ, cosComb_neg, sinComb_neg, Real.sign_neg, abs_neg]; ring
  have hg_Ioi_eq : EqOn g (fun ξ ↦
      (C₀ * Real.cos ((H₂ - H₁) * Real.pi / 2)) * (cosComb t s ξ * ξ ^ (-(α + 1))) +
      (C₀ * Real.sin ((H₂ - H₁) * Real.pi / 2)) * (sinComb t s ξ * ξ ^ (-(α + 1))))
      (Ioi 0) := fun ξ (hξ : 0 < ξ) ↦ by
    rw [hg_eq, Real.sign_of_pos hξ, abs_of_pos hξ]; ring
  have hcos_int := integrableOn_cosComb_rpow hsum.1 hsum.2 t s
  have hsin_int := integrableOn_sinComb_rpow hsum.1 hsum.2 t s
  have hg_int : IntegrableOn g (Ioi 0) volume :=
    IntegrableOn.congr_fun ((hcos_int.const_mul _).add (hsin_int.const_mul _))
      (fun ξ hξ ↦ (hg_Ioi_eq hξ).symm) measurableSet_Ioi
  rw [inner_fPlusLp_eq_integral_fourier (abs_sub_half_lt_half hH₁) (abs_sub_half_lt_half hH₂),
    show (∫ ξ : ℝ, (star (fPlusFourier t (H₁ - 1 / 2) ξ) *
      fPlusFourier s (H₂ - 1 / 2) ξ).re) = ∫ ξ : ℝ, g ξ from rfl,
    integral_even_eq_two_mul_Ioi hg_int hg_even, setIntegral_congr_fun measurableSet_Ioi hg_Ioi_eq,
    integral_add (hcos_int.const_mul _) (hsin_int.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_cosComb_rpow hsum.1 hsum.2 t s, integral_sinComb_rpow hsum.1 hsum.2 t s]
  dsimp only [C₀]
  by_cases hα1 : α = 1
  · simp only [ne_eq, hα1, not_true_eq_false, ↓reduceIte]
    have hG2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by norm_num
    have hsin1 : Real.sin (Real.pi * 1 / 2) = 1 := by rw [mul_one, Real.sin_pi_div_two]
    rw [hG2, hsin1]
    field_simp [Real.pi_ne_zero]
  · simp only [ne_eq, hα1, not_false_eq_true, ↓reduceIte]
    have hGα : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hsum.1])).ne'
    have hsin : Real.sin (Real.pi * α / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hsum.1])
        (by nlinarith [Real.pi_pos, hsum.2])).ne'
    have hcos : Real.cos (Real.pi * α / 2) ≠ 0 := by
      rcases lt_or_gt_of_ne hα1 with h | h
      · exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hsum.1],
          by nlinarith [Real.pi_pos]⟩).ne'
      · have hp : 0 < Real.cos (Real.pi - Real.pi * α / 2) :=
          Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hsum.2], by nlinarith [Real.pi_pos]⟩
        rw [Real.cos_pi_sub] at hp; linarith
    field_simp [Real.pi_ne_zero, hGα, hsin, hcos]

/-- Exact `L²(ℝ)` norm squared of the unit-time causal kernel:
`‖fPlusLp (H - 1 / 2) _ 1‖ ^ 2 = (causalConstSq H)⁻¹`. -/
theorem norm_fPlusLp_one_sq {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) :
    ‖fPlusLp (H - 1 / 2) (abs_sub_half_lt_half hH) 1‖ ^ 2 = (causalConstSq H)⁻¹ := by
  rw [← real_inner_self_eq_norm_sq, inner_fPlusLp_eq hH hH 1 1]
  have hpos : 0 < H + H := by linarith [hH.1]
  have h1 : Real.Gamma (H + 1 / 2) * Real.Gamma (H + 1 / 2) = (Real.Gamma (H + 1 / 2)) ^ 2 := by
    ring
  have h2 : H + H = 2 * H := by ring
  have h3 : Real.pi * (2 * H) / 2 = Real.pi * H := by ring
  simp only [sub_self, abs_zero, Real.zero_rpow hpos.ne', abs_one, Real.one_rpow,
    zero_mul, zero_div, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, ite_self]
  rw [causalConstSq_def, h1, h2, h3]
  have hG : Real.Gamma (2 * H + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hH.1])).ne'
  have hGh : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hH.1])).ne'
  have hS : Real.sin (Real.pi * H) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hH.1])
      (by nlinarith [Real.pi_pos, hH.2])).ne'
  field_simp [hG, hGh, hS]; ring

/-- Exact `L²(ℝ)` inner product of two well-balanced difference kernels `wbDiffKernelLp` for all
`H₁, H₂ ∈ (0, 1)` and `t, s : ℝ`. -/
theorem inner_wbDiffKernelLp_eq {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (t s : ℝ) :
    ⟪wbDiffKernelLp (H₁ - 1 / 2) (abs_sub_half_lt_half hH₁) t,
      wbDiffKernelLp (H₂ - 1 / 2) (abs_sub_half_lt_half hH₂) s⟫_ℝ =
      2 * (Real.Gamma (H₁ + 1 / 2) * Real.Gamma (H₂ + 1 / 2) *
          Real.cos (Real.pi * (H₁ - 1 / 2) / 2) * Real.cos (Real.pi * (H₂ - 1 / 2) / 2)) /
          (Real.Gamma (H₁ + H₂ + 1) * Real.sin (Real.pi * (H₁ + H₂) / 2)) *
        (|t| ^ (H₁ + H₂) + |s| ^ (H₁ + H₂) - |t - s| ^ (H₁ + H₂)) := by
  have hsum := sum_hurst_mem_Ioo hH₁ hH₂
  set α : ℝ := H₁ + H₂
  let C₀ : ℝ := 2 / Real.pi * Real.Gamma (H₁ + 1 / 2) * Real.Gamma (H₂ + 1 / 2) *
    Real.cos (Real.pi * (H₁ - 1 / 2) / 2) * Real.cos (Real.pi * (H₂ - 1 / 2) / 2)
  let g : ℝ → ℝ := fun ξ ↦
    (star (wbDiffFourier t (H₁ - 1 / 2) ξ) * wbDiffFourier s (H₂ - 1 / 2) ξ).re
  have hg_eq (ξ : ℝ) : g ξ = C₀ * (cosComb t s ξ * |ξ| ^ (-(α + 1))) := by
    dsimp only [g, C₀, cosComb]
    rw [star_wbDiffFourier_mul_re]
    have h1 : (H₁ - 1 / 2) + 1 = H₁ + 1 / 2 := by ring
    have h2 : (H₂ - 1 / 2) + 1 = H₂ + 1 / 2 := by ring
    have h4 : (H₁ - 1 / 2) + (H₂ - 1 / 2) + 2 = α + 1 := by simp only [α]; ring
    rw [h1, h2, h4]
  have hg_even : ∀ ξ : ℝ, g (-ξ) = g ξ := fun ξ ↦ by
    rw [hg_eq (-ξ), hg_eq ξ, cosComb_neg, abs_neg]
  have hg_Ioi_eq : EqOn g (fun ξ ↦ C₀ * (cosComb t s ξ * ξ ^ (-(α + 1)))) (Ioi 0) :=
    fun ξ (hξ : 0 < ξ) ↦ by rw [hg_eq, abs_of_pos hξ]
  have hcos_int := integrableOn_cosComb_rpow hsum.1 hsum.2 t s
  have hg_int : IntegrableOn g (Ioi 0) volume :=
    IntegrableOn.congr_fun (hcos_int.const_mul _)
      (fun ξ hξ ↦ (hg_Ioi_eq hξ).symm) measurableSet_Ioi
  rw [inner_wbDiffKernelLp_eq_integral_fourier (abs_sub_half_lt_half hH₁)
      (abs_sub_half_lt_half hH₂),
    show (∫ ξ : ℝ, (star (wbDiffFourier t (H₁ - 1 / 2) ξ) *
      wbDiffFourier s (H₂ - 1 / 2) ξ).re) = ∫ ξ : ℝ, g ξ from rfl,
    integral_even_eq_two_mul_Ioi hg_int hg_even, setIntegral_congr_fun measurableSet_Ioi hg_Ioi_eq,
    integral_const_mul, integral_cosComb_rpow hsum.1 hsum.2 t s]
  dsimp only [C₀]
  have hGα : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hsum.1])).ne'
  have hsin : Real.sin (Real.pi * α / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hsum.1])
      (by nlinarith [Real.pi_pos, hsum.2])).ne'
  field_simp [Real.pi_ne_zero, hGα, hsin]

/-- Exact `L²(ℝ)` norm squared of the unit-time well-balanced difference kernel:
`‖wbDiffKernelLp (H - 1 / 2) _ 1‖ ^ 2 = (wbConstSq H)⁻¹`. -/
theorem norm_wbDiffKernelLp_one_sq {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) :
    ‖wbDiffKernelLp (H - 1 / 2) (abs_sub_half_lt_half hH) 1‖ ^ 2 = (wbConstSq H)⁻¹ := by
  rw [← real_inner_self_eq_norm_sq, inner_wbDiffKernelLp_eq hH hH 1 1]
  have hpos : 0 < H + H := by linarith [hH.1]
  have h1 : Real.Gamma (H + 1 / 2) * Real.Gamma (H + 1 / 2) = (Real.Gamma (H + 1 / 2)) ^ 2 := by
    ring
  have h2 : H + H = 2 * H := by ring
  have h3 : Real.pi * (2 * H) / 2 = Real.pi * H := by ring
  simp only [sub_self, abs_zero, Real.zero_rpow hpos.ne', abs_one, Real.one_rpow]
  rw [wbConstSq_def, h1, h2, h3]
  have hG : Real.Gamma (2 * H + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hH.1])).ne'
  have hGh : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hH.1])).ne'
  have hC : Real.cos (Real.pi * (H - 1 / 2) / 2) ≠ 0 := (cos_half_hurst_pos hH).ne'
  have hS : Real.sin (Real.pi * H) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hH.1])
      (by nlinarith [Real.pi_pos, hH.2])).ne'
  field_simp [hG, hGh, hC, hS]; ring

end Papers.arxiv_2509_07537
