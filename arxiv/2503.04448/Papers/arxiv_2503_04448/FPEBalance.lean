module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Polling on a circle with non-uniform batch arrivals", arXiv:2503.04448v1,
   https://arxiv.org/abs/2503.04448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04448.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2503_04448.CircleCalculus
import Papers.arxiv_2503_04448.CircleTransforms

/-!
# Total-Backlog Conservation and Stability Sharpness

Fubini total-backlog conservation law for solutions to the continuous polling fixed-point
equation (`lemma:unique`) and sharpness of the stability condition $\rho < 1$
(`arXiv:2503.04448`, Section 4.2 and Appendix D).

## Main declarations

* `Papers.«arxiv-2503.04448».integral_fpe_balance`: parameterized Fubini conservation identity.
* `Papers.«arxiv-2503.04448».integral_serverDensity_mul_eq_of_isFPESolution`: conservation
  `lemma:unique` for any $f \in C_\pi$ satisfying `IsFPESolution pc f`.
* `Papers.«arxiv-2503.04448».not_exists_nonneg_isFPESolution_of_one_le_rho`: stability
  sharpness showing no nonnegative bounded FPE solution exists when $\rho \ge 1$.

## Source correspondence

* Appendix D (`main.tex`, lines 2501–2540): `lemma:unique`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_04448

section FPEBalance

private lemma integrable_Icc_of_intervalIntegrable {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) : Integrable g (volume.restrict (Set.Icc a b)) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hg
  rwa [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hg

private lemma intervalIntegrable_of_integrable_Icc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : Integrable g (volume.restrict (Set.Icc a b))) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  rwa [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma integral_Icc_eq_interval {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ x in Set.Icc a b, g x = ∫ x in a..b, g x := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

private lemma integral_pi_mul_pi_eq_one {π : ℝ → ℝ}
    (hpi_int : ∫ x in (0 : ℝ)..1, π x = 1) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, π x * π y = 1 := by
  have heq : ∀ x, ∫ y in (0 : ℝ)..1, π x * π y = π x := fun x ↦ by
    rw [intervalIntegral.integral_const_mul, hpi_int, mul_one]
  simp_rw [heq]; exact hpi_int

private lemma integral_pi_mul_pi_mul_circleIntegral_eq {π : ℝ → ℝ}
    (hpi_meas : Measurable π)
    (hpi_bdd : ∃ M : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |π x| ≤ M)
    (hpi_int : ∫ x in (0 : ℝ)..1, π x = 1) (hpi_intbl : IntervalIntegrable π volume 0 1)
    (ρ : ℝ) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      π x * π y * circleIntegral x y (serverDensityFn ρ π) = 1 / 2 := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have _ : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Icc]⟩
  obtain ⟨M, hM⟩ := hpi_bdd
  let s := serverDensityFn ρ π
  have hs_eq : s = fun u ↦ ρ * π u + (1 - ρ) := funext fun u ↦ serverDensityFn_def ρ π u
  have hs_meas : Measurable s := by
    rw [hs_eq]; exact (measurable_const.mul hpi_meas).add measurable_const
  have hs_intbl : IntervalIntegrable s volume 0 1 := by
    rw [hs_eq]; exact (hpi_intbl.const_mul ρ).add intervalIntegrable_const
  have hs_int : ∫ u in (0 : ℝ)..1, s u = 1 := by
    rw [hs_eq, intervalIntegral.integral_add (hpi_intbl.const_mul ρ) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, hpi_int, intervalIntegral.integral_const]
    simp
  have hs_bdd : ∃ Ms : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1, |s u| ≤ Ms :=
    ⟨|ρ| * max 0 M + |1 - ρ|, fun u hu ↦ by
      dsimp only [s]; rw [serverDensityFn_def]
      calc |ρ * π u + (1 - ρ)| ≤ |ρ * π u| + |1 - ρ| := abs_add_le _ _
        _ = |ρ| * |π u| + |1 - ρ| := by rw [abs_mul]
        _ ≤ |ρ| * max 0 M + |1 - ρ| := add_le_add
            (mul_le_mul_of_nonneg_left ((hM u hu).trans (le_max_right 0 M)) (abs_nonneg _))
            le_rfl⟩
  obtain ⟨Ms, hMs⟩ := hs_bdd
  have hprod : Integrable (Function.uncurry fun x y : ℝ ↦
      π x * π y * circleIntegral x y s) (μ₀.prod μ₀) := by
    have hraw := integrable_circleIntegral_prod_of_bdd hpi_meas ⟨max 0 M, fun t ht ↦
      (hM t ht).trans (le_max_right 0 M)⟩
      ((hs_meas.comp measurable_snd).indicator (measurableSet_Icc.prod measurableSet_Icc))
      ⟨Ms, fun _ _ u hu ↦ hMs u hu⟩ true
    refine (hraw.bdd_mul (c := M)
      (Measurable.aestronglyMeasurable (hpi_meas.comp measurable_snd)) ?_).congr ?_
    · rw [show μ₀.prod μ₀ = (volume.prod volume).restrict
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) from
        Measure.prod_restrict (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)]
      exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun p hp ↦ by
        rw [Function.comp_apply, Real.norm_eq_abs]; exact hM p.2 hp.2
    · rw [show μ₀.prod μ₀ = (volume.prod volume).restrict
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) from
        Measure.prod_restrict (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)]
      exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun p _ ↦ by
        simp only [Function.uncurry, Function.comp_apply, ↓reduceIte, circleIntegral_smul]; ring
  have hint_fn : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable (fun y ↦ π x * π y * circleIntegral x y s) volume 0 1 := fun x hx ↦
    intervalIntegrable_of_integrable_Icc zero_le_one
      ((integrable_Icc_of_intervalIntegrable zero_le_one
        ((intervalIntegrable_mul_circleIntegral hx hpi_intbl hs_intbl).const_mul (π x))).congr
        (ae_of_all _ fun y ↦ by dsimp only; ring))
  have hswap : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, π x * π y * circleIntegral x y s =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, π x * π y * circleIntegral x y s := by
    simp_rw [← integral_Icc_eq_interval zero_le_one]
    exact MeasureTheory.integral_integral_swap hprod
  have hsum : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, π x * π y * circleIntegral x y s) +
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, π x * π y * circleIntegral x y s) = 1 := by
    have hrhs : ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, π x * π y * circleIntegral x y s =
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, π x * π y * circleIntegral y x s := by
      refine intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun y _ ↦ ?_
      ring
    nth_rw 2 [hswap]
    rw [hrhs]
    simp_rw [← integral_Icc_eq_interval zero_le_one]
    have hprod2 : Integrable (Function.uncurry fun x y : ℝ ↦
        π x * π y * circleIntegral y x s) (μ₀.prod μ₀) := by
      refine (Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hprod).congr
          (ae_of_all _ fun p ↦ ?_)
      change π p.2 * π p.1 * circleIntegral p.2 p.1 s =
        π p.1 * π p.2 * circleIntegral p.2 p.1 s
      ring
    change (∫ x, (∫ y, Function.uncurry (fun x y : ℝ ↦
        π x * π y * circleIntegral x y s) (x, y) ∂μ₀) ∂μ₀) +
      (∫ x, (∫ y, Function.uncurry (fun x y : ℝ ↦
        π x * π y * circleIntegral y x s) (x, y) ∂μ₀) ∂μ₀) = 1
    rw [← MeasureTheory.integral_add (MeasureTheory.Integrable.integral_prod_left hprod)
      (MeasureTheory.Integrable.integral_prod_left hprod2)]
    have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (∫ y, π x * π y * circleIntegral x y s ∂μ₀) +
          (∫ y, π x * π y * circleIntegral y x s ∂μ₀) = π x := fun x hx ↦ by
      have hi1 := integrable_Icc_of_intervalIntegrable zero_le_one (hint_fn x hx)
      have hi2 : Integrable (fun y ↦ π x * π y * circleIntegral y x s) μ₀ :=
        (integrable_Icc_of_intervalIntegrable zero_le_one
          ((intervalIntegrable_mul_circleIntegral_right hx hpi_intbl hs_intbl).const_mul
            (π x))).congr (ae_of_all _ fun y ↦ by dsimp only; ring)
      rw [← integral_add hi1 hi2]
      calc ∫ y, (π x * π y * circleIntegral x y s + π x * π y * circleIntegral y x s) ∂μ₀
            = ∫ y, π x * π y ∂μ₀ := by
              refine setIntegral_congr_ae measurableSet_Icc ?_
              filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hyx hy
              rw [← mul_add, circleIntegral_add_symm hx hy (Ne.symm hyx) hs_intbl, hs_int, mul_one]
        _ = π x := by
              rw [integral_Icc_eq_interval zero_le_one, intervalIntegral.integral_const_mul,
                hpi_int, mul_one]
    have hx_eq : ∀ᵐ x ∂μ₀, (∫ y, π x * π y * circleIntegral x y s ∂μ₀) +
        (∫ y, π x * π y * circleIntegral y x s ∂μ₀) = π x :=
      (ae_restrict_mem measurableSet_Icc).mono hpt
    change (∫ x, (∫ y, π x * π y * circleIntegral x y s ∂μ₀) +
        (∫ y, π x * π y * circleIntegral y x s ∂μ₀) ∂μ₀) = 1
    rw [integral_congr_ae hx_eq, integral_Icc_eq_interval zero_le_one, hpi_int]
  linarith

/-- Core Fubini integral-balance identity for the continuous polling fixed-point equation. -/
theorem integral_fpe_balance {α lam meanK meanB secondB secondFactK : ℝ}
    {pi : ℝ → ℝ} (hpi_meas : Measurable pi) (hpi_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ pi x)
    (hpi_bdd : ∃ M : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, pi x ≤ M)
    (hpi_int : ∫ x in (0 : ℝ)..1, pi x = 1)
    {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator (Function.uncurry f)))
    (hf_bdd : ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x y| ≤ C)
    (hf_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      let ρ := lam * meanK * meanB
      serverDensityFn ρ pi y * f x y = fpeKernelFn ρ pi f x y +
        fpeInhomogFn α lam meanK meanB secondB secondFactK pi x y) :
    let ρ := lam * meanK * meanB
    (1 - ρ) * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, serverDensityFn ρ pi y * f x y =
      lam * meanK / 2 * (α + ρ * secondB / meanB + meanB * (secondFactK / meanK)) := by
  classical
  let ρ := lam * meanK * meanB
  let s := serverDensityFn ρ pi
  have hs_eq : s = fun u ↦ ρ * pi u + (1 - ρ) := funext fun u ↦ serverDensityFn_def ρ pi u
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have _ : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Icc]⟩
  obtain ⟨M, hM⟩ := hpi_bdd
  obtain ⟨C, hC⟩ := hf_bdd
  let M₀ := max 0 M
  have hM₀ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |pi x| ≤ M₀ := fun x hx ↦ by
    rw [abs_of_nonneg (hpi_nonneg x hx)]; exact le_trans (hM x hx) (le_max_right 0 M)
  have hpi_intbl : IntervalIntegrable pi volume 0 1 :=
    intervalIntegrable_of_integrable_Icc zero_le_one ⟨hpi_meas.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := M₀) ((ae_restrict_mem measurableSet_Icc).mono hM₀)⟩
  have hs_meas : Measurable s := by
    rw [hs_eq]; exact (measurable_const.mul hpi_meas).add measurable_const
  let Ms := |ρ| * M₀ + |1 - ρ|
  have hMs : ∀ u ∈ Set.Icc (0 : ℝ) 1, |s u| ≤ Ms := fun u hu ↦ by
    dsimp only [s]; rw [serverDensityFn_def]
    calc |ρ * pi u + (1 - ρ)| ≤ |ρ * pi u| + |1 - ρ| := abs_add_le _ _
      _ = |ρ| * |pi u| + |1 - ρ| := by rw [abs_mul]
      _ ≤ |ρ| * M₀ + |1 - ρ| := add_le_add
          (mul_le_mul_of_nonneg_left (hM₀ u hu) (abs_nonneg _)) le_rfl
  have hkern_int := integral_circleIntegral_kernel_eq hpi_meas ⟨M₀, hM₀⟩ hpi_int hpi_intbl
    hs_meas ⟨Ms, hMs⟩ hf_meas ⟨C, hC⟩
  have hα_int := integral_pi_mul_circleIntegral_eq_half hpi_meas hpi_nonneg ⟨M₀, hM₀⟩
    hpi_int hpi_intbl ρ
  have hpi2_int := integral_pi_mul_pi_eq_one hpi_int
  have hK_int := integral_pi_mul_pi_mul_circleIntegral_eq hpi_meas ⟨M₀, hM₀⟩
    hpi_int hpi_intbl ρ
  have hint_lhs : Integrable (Function.uncurry fun x y : ℝ ↦ s y * f x y) (μ₀.prod μ₀) := by
    refine ⟨((hs_meas.comp measurable_snd).mul hf_meas).aestronglyMeasurable.congr ?_,
        HasFiniteIntegral.of_bounded (C := Ms * max 0 C) ?_⟩
    · rw [show μ₀.prod μ₀ = (volume.prod volume).restrict
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) from
        Measure.prod_restrict (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)]
      exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun p hp ↦
        congrArg (s p.2 * ·) (Set.indicator_of_mem hp (Function.uncurry f))
    · rw [show μ₀.prod μ₀ = (volume.prod volume).restrict
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) from
        Measure.prod_restrict (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)]
      exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun p hp ↦ by
        dsimp only [Function.uncurry]; rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hMs p.2 hp.2) (le_trans (hC p.1 hp.1 p.2 hp.2) (le_max_right _ _))
          (abs_nonneg _) (le_trans (abs_nonneg _) (hMs p.2 hp.2))
  have hint_kern : Integrable (Function.uncurry fun x y : ℝ ↦
      fpeKernelFn ρ pi f x y) (μ₀.prod μ₀) := by
    have hk_m : Measurable ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator
        (Function.uncurry fun a u ↦ s u * f a u)) := by
      have heq : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator
          (Function.uncurry fun a u ↦ s u * f a u) =
          fun p : ℝ × ℝ ↦ s p.2 * ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator
            (Function.uncurry f) p) := by
        ext p; by_cases hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]; rfl
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero]
      rw [heq]; exact (hs_meas.comp measurable_snd).mul hf_meas
    have hk_b : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        |s u * f a u| ≤ Ms * max 0 C := fun a ha u hu ↦ by
      rw [abs_mul]; exact mul_le_mul (hMs u hu) (le_trans (hC a ha u hu) (le_max_right _ _))
        (abs_nonneg _) (le_trans (abs_nonneg _) (hMs u hu))
    have h1 := integrable_circleIntegral_prod_of_bdd hpi_meas ⟨M₀, hM₀⟩ hk_m
      ⟨Ms * max 0 C, hk_b⟩ false
    have h2 := integrable_circleIntegral_prod_of_bdd hpi_meas ⟨M₀, hM₀⟩ hk_m
      ⟨Ms * max 0 C, hk_b⟩ true
    refine ((h1.add h2).const_mul ρ).congr ?_
    rw [show μ₀.prod μ₀ = (volume.prod volume).restrict
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) from
      Measure.prod_restrict (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    dsimp only [Function.uncurry]; rw [fpeKernelFn_def]
    have hi_fn : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ ψ_a : ℝ,
        IntervalIntegrable (fun u ↦ ψ_a * (s u * f a u)) volume 0 1 := fun a ha ψ_a ↦
      intervalIntegrable_of_integrable_Icc zero_le_one
        ⟨(Measurable.aestronglyMeasurable
            ((measurable_const (a := ψ_a)).mul ((hs_meas.comp measurable_id).mul
              (hf_meas.comp ((measurable_const (a := a)).prodMk measurable_id))))).congr
            ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ by
              dsimp only [Pi.mul_apply, Function.comp_apply, Function.uncurry, id_eq]
              rw [Set.indicator_of_mem (Set.mk_mem_prod ha hu)]; rfl),
          HasFiniteIntegral.of_bounded (C := |ψ_a| * (Ms * max 0 C))
            ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ by
              rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul le_rfl (hk_b a ha u hu)
                (abs_nonneg _) (abs_nonneg _))⟩
    have heq_u : (fun u ↦ serverDensityFn ρ pi u * (pi p.2 * f p.1 u + pi p.1 * f p.2 u)) =
        fun u ↦ pi p.2 * (s u * f p.1 u) + pi p.1 * (s u * f p.2 u) := by
      ext u; dsimp only [s]; ring
    rw [heq_u, circleIntegral_add hp.1 hp.2 (hi_fn p.1 hp.1 _) (hi_fn p.2 hp.2 _)]; rfl
  have hint_inhom : Integrable (Function.uncurry fun x y : ℝ ↦
      fpeInhomogFn α lam meanK meanB secondB secondFactK pi x y) (μ₀.prod μ₀) := by
    refine (hint_lhs.sub hint_kern).congr ?_
    rw [show μ₀.prod μ₀ = (volume.prod volume).restrict
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) from
      Measure.prod_restrict (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)]
    exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun p hp ↦ by
      dsimp only [Function.uncurry]
      change s p.2 * f p.1 p.2 - fpeKernelFn ρ pi f p.1 p.2 = _
      linarith [hf_eq p.1 hp.1 p.2 hp.2]
  have hs_intbl : IntervalIntegrable s volume 0 1 := by
    rw [hs_eq]; exact (hpi_intbl.const_mul ρ).add intervalIntegrable_const
  have ha_i : Integrable (Function.uncurry fun x y : ℝ ↦ pi x * circleIntegral x y s)
      (μ₀.prod μ₀) :=
    (integrable_circleIntegral_prod_of_bdd hpi_meas ⟨M₀, hM₀⟩
      ((hs_meas.comp measurable_snd).indicator (measurableSet_Icc.prod measurableSet_Icc))
      ⟨Ms, fun _ _ u hu ↦ hMs u hu⟩ true).congr (by
        rw [show μ₀.prod μ₀ = (volume.prod volume).restrict
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) from
          Measure.prod_restrict (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)]
        exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun p _ ↦ by
          simp only [Function.uncurry, ↓reduceIte, circleIntegral_smul])
  have hb_i : Integrable (Function.uncurry fun x y : ℝ ↦ pi x * pi y) (μ₀.prod μ₀) :=
    (integrable_Icc_of_intervalIntegrable zero_le_one hpi_intbl).mul_prod
      (integrable_Icc_of_intervalIntegrable zero_le_one hpi_intbl)
  have hc_i : Integrable (Function.uncurry fun x y : ℝ ↦
      pi x * pi y * circleIntegral x y s) (μ₀.prod μ₀) := by
    refine (ha_i.bdd_mul (c := M₀)
      (Measurable.aestronglyMeasurable (hpi_meas.comp measurable_snd)) ?_).congr ?_
    · rw [show μ₀.prod μ₀ = (volume.prod volume).restrict
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) from
        Measure.prod_restrict (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)]
      exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun p hp ↦ by
        rw [Function.comp_apply, Real.norm_eq_abs]; exact hM₀ p.2 hp.2
    · filter_upwards with p; simp only [Function.uncurry, Function.comp_apply]; ring
  have hslice_lhs : ∀ x ∈ Set.Icc (0 : ℝ) 1, Integrable (fun y ↦ s y * f x y) μ₀ := fun x hx ↦
    ⟨(Measurable.aestronglyMeasurable
        ((hs_meas.comp measurable_id).mul
          (hf_meas.comp ((measurable_const (a := x)).prodMk measurable_id)))).congr
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ by
          dsimp only [Pi.mul_apply, Function.comp_apply, Function.uncurry, id_eq]
          rw [Set.indicator_of_mem (Set.mk_mem_prod hx hy)]; rfl),
      HasFiniteIntegral.of_bounded (C := Ms * max 0 C)
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hMs y hy) (le_trans (hC x hx y hy) (le_max_right _ _))
            (abs_nonneg _) (le_trans (abs_nonneg _) (hMs y hy)))⟩
  have hslice_a : ∀ x ∈ Set.Icc (0 : ℝ) 1, Integrable (fun y ↦ pi x * circleIntegral x y s) μ₀ :=
    fun x hx ↦
    (integrable_Icc_of_intervalIntegrable zero_le_one
      ((intervalIntegrable_mul_circleIntegral hx (intervalIntegrable_const (c := 1))
        hs_intbl).const_mul (pi x))).congr (ae_of_all _ fun y ↦ by dsimp only; ring)
  have hslice_b : ∀ x ∈ Set.Icc (0 : ℝ) 1, Integrable (fun y ↦ pi x * pi y) μ₀ := fun x _ ↦
    integrable_Icc_of_intervalIntegrable zero_le_one (hpi_intbl.const_mul (pi x))
  have hslice_c : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun y ↦ pi x * pi y * circleIntegral x y s) μ₀ := fun x hx ↦
    (integrable_Icc_of_intervalIntegrable zero_le_one
      ((intervalIntegrable_mul_circleIntegral hx hpi_intbl hs_intbl).const_mul (pi x))).congr
      (ae_of_all _ fun y ↦ by dsimp only; ring)
  have hslice_inhom : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun y ↦ fpeInhomogFn α lam meanK meanB secondB secondFactK pi x y) μ₀ :=
    fun x hx ↦
    (((hslice_a x hx).const_mul (lam * meanK * α)).add
      ((hslice_b x hx).const_mul (lam * meanK * (ρ * secondB / (2 * meanB))))).add
      ((hslice_c x hx).const_mul (lam * meanK * meanB * (secondFactK / meanK))) |>.congr
      (ae_of_all _ fun y ↦ by
        dsimp only [Pi.add_apply]; rw [fpeInhomogFn_def]; dsimp only [ρ, s]; ring)
  have hslice_kern : ∀ x ∈ Set.Icc (0 : ℝ) 1, Integrable (fun y ↦ fpeKernelFn ρ pi f x y) μ₀ :=
    fun x hx ↦ ((hslice_lhs x hx).sub (hslice_inhom x hx)).congr
      ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ by
        change s y * f x y - fpeInhomogFn α lam meanK meanB secondB secondFactK pi x y = _
        linarith [hf_eq x hx y hy])
  have hLHS : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, s y * f x y =
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, fpeKernelFn ρ pi f x y) +
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        fpeInhomogFn α lam meanK meanB secondB secondFactK pi x y := by
    simp_rw [← integral_Icc_eq_interval zero_le_one]
    have hpt_x : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (∫ y in Set.Icc (0 : ℝ) 1, s y * f x y) =
          (∫ y in Set.Icc (0 : ℝ) 1, fpeKernelFn ρ pi f x y) +
          ∫ y in Set.Icc (0 : ℝ) 1, fpeInhomogFn α lam meanK meanB secondB secondFactK pi x y :=
      fun x hx ↦ by
      rw [← integral_add (hslice_kern x hx) (hslice_inhom x hx)]
      exact setIntegral_congr_fun measurableSet_Icc fun y hy ↦ hf_eq x hx y hy
    have hk_left : Integrable (fun x ↦ ∫ y, fpeKernelFn ρ pi f x y ∂μ₀) μ₀ :=
      MeasureTheory.Integrable.integral_prod_left hint_kern
    have hi_left : Integrable
        (fun x ↦ ∫ y, fpeInhomogFn α lam meanK meanB secondB secondFactK pi x y ∂μ₀) μ₀ :=
      MeasureTheory.Integrable.integral_prod_left hint_inhom
    change (∫ x, (∫ y in Set.Icc (0 : ℝ) 1, s y * f x y) ∂μ₀) =
      (∫ x, (∫ y, fpeKernelFn ρ pi f x y ∂μ₀) ∂μ₀) +
      ∫ x, (∫ y, fpeInhomogFn α lam meanK meanB secondB secondFactK pi x y ∂μ₀) ∂μ₀
    rw [setIntegral_congr_fun measurableSet_Icc hpt_x]
    exact integral_add hk_left hi_left
  have hK_eq : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, fpeKernelFn ρ pi f x y =
      ρ * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, s y * f x y := by
    have hrw : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, fpeKernelFn ρ pi f x y) =
        ρ * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          circleIntegral x y (fun u ↦ s u * (pi y * f x u + pi x * f y u)) := by
      simp only [fpeKernelFn_def, intervalIntegral.integral_const_mul]; rfl
    rw [hrw, hkern_int]
  have hInh_eq : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      fpeInhomogFn α lam meanK meanB secondB secondFactK pi x y) =
      lam * meanK / 2 * (α + ρ * secondB / meanB + meanB * (secondFactK / meanK)) := by
    have heq : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        fpeInhomogFn α lam meanK meanB secondB secondFactK pi x y) =
        (lam * meanK * α) * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, pi x * circleIntegral x y s) +
        (lam * meanK * (ρ * secondB / (2 * meanB))) *
          (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, pi x * pi y) +
        (lam * meanK * meanB * (secondFactK / meanK)) *
          (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, pi x * pi y * circleIntegral x y s) := by
      simp_rw [← integral_Icc_eq_interval zero_le_one]
      have h1 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
          (∫ y in Set.Icc (0 : ℝ) 1, fpeInhomogFn α lam meanK meanB secondB secondFactK pi x y) =
          (lam * meanK * α) * (∫ y in Set.Icc (0 : ℝ) 1, pi x * circleIntegral x y s) +
          (lam * meanK * (ρ * secondB / (2 * meanB))) *
            (∫ y in Set.Icc (0 : ℝ) 1, pi x * pi y) +
          (lam * meanK * meanB * (secondFactK / meanK)) *
            (∫ y in Set.Icc (0 : ℝ) 1, pi x * pi y * circleIntegral x y s) := fun x hx ↦ by
        have ha' := (hslice_a x hx).const_mul (lam * meanK * α)
        have hb' := (hslice_b x hx).const_mul (lam * meanK * (ρ * secondB / (2 * meanB)))
        have hc' := (hslice_c x hx).const_mul (lam * meanK * meanB * (secondFactK / meanK))
        calc (∫ y in Set.Icc (0 : ℝ) 1,
                fpeInhomogFn α lam meanK meanB secondB secondFactK pi x y)
              = ∫ y, (lam * meanK * α * (pi x * circleIntegral x y s) +
                  lam * meanK * (ρ * secondB / (2 * meanB)) * (pi x * pi y)) +
                  lam * meanK * meanB * (secondFactK / meanK) *
                    (pi x * pi y * circleIntegral x y s) ∂μ₀ := by
                  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
                  rw [fpeInhomogFn_def]; dsimp only [ρ, s]; ring
          _ = (∫ y, lam * meanK * α * (pi x * circleIntegral x y s) +
                  lam * meanK * (ρ * secondB / (2 * meanB)) * (pi x * pi y) ∂μ₀) +
                ∫ y, lam * meanK * meanB * (secondFactK / meanK) *
                  (pi x * pi y * circleIntegral x y s) ∂μ₀ :=
                integral_add (ha'.add hb') hc'
          _ = (lam * meanK * α) * (∫ y in Set.Icc (0 : ℝ) 1, pi x * circleIntegral x y s) +
                (lam * meanK * (ρ * secondB / (2 * meanB))) *
                  (∫ y in Set.Icc (0 : ℝ) 1, pi x * pi y) +
                (lam * meanK * meanB * (secondFactK / meanK)) *
                  (∫ y in Set.Icc (0 : ℝ) 1, pi x * pi y * circleIntegral x y s) := by
                rw [integral_add ha' hb']
                exact congrArg₂ (· + ·)
                  (congrArg₂ (· + ·) (integral_const_mul _ _) (integral_const_mul _ _))
                  (integral_const_mul _ _)
      have ha_l : Integrable (fun x ↦ ∫ y, pi x * circleIntegral x y s ∂μ₀) μ₀ :=
        MeasureTheory.Integrable.integral_prod_left ha_i
      have hb_l : Integrable (fun x ↦ ∫ y, pi x * pi y ∂μ₀) μ₀ :=
        MeasureTheory.Integrable.integral_prod_left hb_i
      have hc_l : Integrable (fun x ↦ ∫ y, pi x * pi y * circleIntegral x y s ∂μ₀) μ₀ :=
        MeasureTheory.Integrable.integral_prod_left hc_i
      calc (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
              fpeInhomogFn α lam meanK meanB secondB secondFactK pi x y)
            = ∫ x, ((lam * meanK * α) * (∫ y, pi x * circleIntegral x y s ∂μ₀) +
                (lam * meanK * (ρ * secondB / (2 * meanB))) * (∫ y, pi x * pi y ∂μ₀)) +
                (lam * meanK * meanB * (secondFactK / meanK)) *
                  (∫ y, pi x * pi y * circleIntegral x y s ∂μ₀) ∂μ₀ :=
                setIntegral_congr_fun measurableSet_Icc h1
        _ = (∫ x, (lam * meanK * α) * (∫ y, pi x * circleIntegral x y s ∂μ₀) +
                (lam * meanK * (ρ * secondB / (2 * meanB))) * (∫ y, pi x * pi y ∂μ₀) ∂μ₀) +
              ∫ x, (lam * meanK * meanB * (secondFactK / meanK)) *
                (∫ y, pi x * pi y * circleIntegral x y s ∂μ₀) ∂μ₀ :=
              integral_add ((ha_l.const_mul _).add (hb_l.const_mul _)) (hc_l.const_mul _)
        _ = (lam * meanK * α) * (∫ x in Set.Icc (0 : ℝ) 1,
                ∫ y in Set.Icc (0 : ℝ) 1, pi x * circleIntegral x y s) +
              (lam * meanK * (ρ * secondB / (2 * meanB))) *
                (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1, pi x * pi y) +
              (lam * meanK * meanB * (secondFactK / meanK)) *
                (∫ x in Set.Icc (0 : ℝ) 1,
                  ∫ y in Set.Icc (0 : ℝ) 1, pi x * pi y * circleIntegral x y s) := by
              rw [integral_add (ha_l.const_mul _) (hb_l.const_mul _),
                integral_const_mul, integral_const_mul, integral_const_mul]
    have hα_s : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, pi x * circleIntegral x y s = 1 / 2 := by
      simpa [← hs_eq] using hα_int
    rw [heq, hα_s, hpi2_int, hK_int]; ring
  linarith

/-- **Total-backlog conservation** (`lemma:unique`): any function $f \in C_\pi$ solving the
fixed-point integral equation integrates against $\rho \pi(y) + 1 - \rho$ to the stationary mean
number of waiting customers $\mathbb{E}[L]$. -/
theorem integral_serverDensity_mul_eq_of_isFPESolution (pc : PollingCircle)
    {f : ℝ → ℝ → ℝ} (hf_cpi : InCPi pc f) (hf_fpe : IsFPESolution pc f) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, pc.serverDensity y * f x y =
      pc.lam * pc.meanBatch / (2 * (1 - pc.rho)) *
        (pc.α + pc.rho * pc.secondService / pc.meanService +
          pc.meanService * (pc.secondFactBatch / pc.meanBatch)) := by
  rw [inCPi_iff] at hf_cpi
  rcases hf_cpi with ⟨hf_meas, hf_nn, C, _, hf_bd⟩; obtain ⟨M, hM⟩ := pc.hpi_bdd
  have h_s : pc.serverDensity =
      serverDensityFn (pc.lam * pc.meanBatch * pc.meanService) pc.pi := funext fun u ↦ by
    rw [PollingCircle.serverDensity_def, PollingCircle.rho_def, serverDensityFn_def]
  have hf_pt : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      let ρ := pc.lam * pc.meanBatch * pc.meanService
      serverDensityFn ρ pc.pi y * f x y = fpeKernelFn ρ pc.pi f x y +
        fpeInhomogFn pc.α pc.lam pc.meanBatch pc.meanService pc.secondService
          pc.secondFactBatch pc.pi x y := fun x hx y hy ↦ by
    have h := (isFPESolution_iff pc f).mp hf_fpe x hx y hy
    rw [PollingCircle.serverDensity_def, PollingCircle.fpeKernel_def,
      PollingCircle.fpeInhomog_def, PollingCircle.rho_def, h_s] at h
    dsimp only
    rw [serverDensityFn_def, fpeKernelFn_def, fpeInhomogFn_def]
    exact h
  have hbal := integral_fpe_balance pc.hpi_meas pc.hpi_nonneg ⟨M, hM⟩ pc.hpi_int
    hf_meas ⟨C * max 0 M, fun x hx y hy ↦ by
      rw [abs_of_nonneg (hf_nn x hx y hy)]
      exact (hf_bd x hx y hy).trans (mul_le_mul_of_nonneg_left
        (le_trans (hM x hx) (le_max_right _ _)) (by
          by_contra! h; have := (hf_nn x hx y hy).trans (hf_bd x hx y hy)
          nlinarith [pc.hpi_nonneg x hx]))⟩
    hf_pt
  have h_s' : serverDensityFn pc.rho pc.pi = pc.serverDensity := funext fun u ↦ by
    rw [PollingCircle.serverDensity_def, serverDensityFn_def]
  have hbal' : (1 - pc.rho) * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, pc.serverDensity y * f x y =
      pc.lam * pc.meanBatch / 2 *
        (pc.α + pc.rho * pc.secondService / pc.meanService +
          pc.meanService * (pc.secondFactBatch / pc.meanBatch)) := by
    simpa [← PollingCircle.rho_def, h_s'] using hbal
  have h1ρ : 1 - pc.rho ≠ 0 := pc.one_sub_rho_pos.ne'
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero two_ne_zero h1ρ)]
  linarith [hbal']

/-- **Sharpness of the stability condition $\rho < 1$**: when $\rho \ge 1$ and the server density
$\rho \pi(y) + 1 - \rho$ is nonnegative on $[0, 1]$, no bounded measurable nonnegative function
$f : [0, 1]^2 \to [0, \infty)$ can satisfy the fixed-point integral equation on $[0, 1]^2$. -/
theorem not_exists_nonneg_isFPESolution_of_one_le_rho
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {batchLaw : Measure ℕ} [IsProbabilityMeasure batchLaw]
    (hbatch_pos : batchLaw {0} = 0)
    (hbatch_sq : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) batchLaw)
    {serviceLaw : Measure ℝ≥0}
    (hservice_pos : 0 < ∫ b : ℝ≥0, (b : ℝ) ∂serviceLaw)
    {pi : ℝ → ℝ} (hpi_meas : Measurable pi)
    (hpi_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ pi x)
    (hpi_bdd : ∃ M : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, pi x ≤ M)
    (hpi_int : ∫ x in (0 : ℝ)..1, pi x = 1)
    (hs_nonneg : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ serverDensityFn (lam * (∫ k : ℕ, (k : ℝ) ∂batchLaw) *
        (∫ b : ℝ≥0, (b : ℝ) ∂serviceLaw)) pi y)
    (hρ : 1 ≤ lam * (∫ k : ℕ, (k : ℝ) ∂batchLaw) * (∫ b : ℝ≥0, (b : ℝ) ∂serviceLaw)) :
    ¬ ∃ f : ℝ → ℝ → ℝ,
      Measurable ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator (Function.uncurry f)) ∧
      (∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x y| ≤ C) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x y) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        let ρ := lam * (∫ k : ℕ, (k : ℝ) ∂batchLaw) * (∫ b : ℝ≥0, (b : ℝ) ∂serviceLaw)
        serverDensityFn ρ pi y * f x y =
          fpeKernelFn ρ pi f x y +
          fpeInhomogFn α lam (∫ k : ℕ, (k : ℝ) ∂batchLaw)
            (∫ b : ℝ≥0, (b : ℝ) ∂serviceLaw)
            (∫ b : ℝ≥0, (b : ℝ) ^ 2 ∂serviceLaw)
            (∫ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) ∂batchLaw) pi x y) := by
  rintro ⟨f, hf_meas, hf_bdd, hf_nn, hf_eq⟩
  let meanK := ∫ k : ℕ, (k : ℝ) ∂batchLaw
  let meanB := ∫ b : ℝ≥0, (b : ℝ) ∂serviceLaw
  let secondB := ∫ b : ℝ≥0, (b : ℝ) ^ 2 ∂serviceLaw
  let secondFactK := ∫ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) ∂batchLaw
  let ρ := lam * meanK * meanB
  have hmeanK_int : Integrable (fun k : ℕ ↦ (k : ℝ)) batchLaw :=
    hbatch_sq.mono' (by fun_prop) (ae_of_all _ fun k ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
      rcases k with _ | k
      · norm_num
      · have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by norm_cast; omega
        nlinarith)
  have hmeanK_ge : 1 ≤ meanK := by
    have hae : ∀ᵐ (k : ℕ) ∂batchLaw, (1 : ℝ) ≤ (k : ℝ) := by
      rw [ae_iff]
      have hs : ({k : ℕ | ¬ (1 : ℝ) ≤ (k : ℝ)} : Set ℕ) = {(0 : ℕ)} := by
        ext k; rcases k with _ | k <;> simp
      rw [hs, hbatch_pos]
    calc (1 : ℝ) = ∫ _ : ℕ, (1 : ℝ) ∂batchLaw := by simp
      _ ≤ meanK := integral_mono_ae (integrable_const 1) hmeanK_int hae
  have hsecondB_nn : 0 ≤ secondB := integral_nonneg fun _ ↦ sq_nonneg _
  have hsecondFactK_nn : 0 ≤ secondFactK := by
    refine integral_nonneg fun k ↦ ?_
    rw [Pi.zero_apply]
    rcases k with _ | k
    · norm_num
    · have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
      nlinarith
  have hbal := integral_fpe_balance (α := α) (lam := lam) (meanK := meanK)
    (meanB := meanB) (secondB := secondB) (secondFactK := secondFactK)
    hpi_meas hpi_nonneg hpi_bdd hpi_int hf_meas hf_bdd hf_eq
  have hI_nn : 0 ≤ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, serverDensityFn ρ pi y * f x y :=
    intervalIntegral.integral_nonneg zero_le_one fun x hx ↦
      intervalIntegral.integral_nonneg zero_le_one fun y hy ↦
        mul_nonneg (hs_nonneg y hy) (hf_nn x hx y hy)
  have hLHS_le : (1 - ρ) * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      serverDensityFn ρ pi y * f x y ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hρ) hI_nn
  have hRHS_pos : 0 < lam * meanK / 2 *
      (α + ρ * secondB / meanB + meanB * (secondFactK / meanK)) := by
    have hmeanK_pos : 0 < meanK := lt_of_lt_of_le zero_lt_one hmeanK_ge
    have hρ_pos : 0 ≤ ρ := mul_nonneg (mul_nonneg hlam.le hmeanK_pos.le) hservice_pos.le
    have ht1 : 0 ≤ ρ * secondB / meanB := div_nonneg (mul_nonneg hρ_pos hsecondB_nn) hservice_pos.le
    have ht2 : 0 ≤ meanB * (secondFactK / meanK) :=
      mul_nonneg hservice_pos.le (div_nonneg hsecondFactK_nn hmeanK_pos.le)
    exact mul_pos (div_pos (mul_pos hlam hmeanK_pos) two_pos) (by linarith)
  linarith

end FPEBalance

end Papers.arxiv_2503_04448
