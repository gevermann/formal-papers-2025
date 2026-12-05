/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.MeasureTheory.Measure.ConcentrationCompactness
public import Papers.arxiv_2502_15106.Defs
public import Papers.arxiv_2502_15106.SobolevTools

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2502_15106.Nonlinearity
import Papers.arxiv_2502_15106.QuadraticAndInfimum
import Papers.arxiv_2502_15106.VariationalCritical

/-!
# Higher-Order Boussinesq System: Exclusion of Vanishing and Dichotomy

Ruling out the vanishing and dichotomy alternatives in Lions's concentration-compactness principle
for minimizing sequences of the Nehari problem `S(ω)` in Capistrano-Filho, Muñoz, and Quintero
(`arXiv:2502.15106`, `5-KdV-existence-numerics-R2.tex`, Lemmas 2.7, 2.8, and 2.9).

## Main declarations

* `Papers.arxiv_2502_15106.lemma_2_7_no_vanishing`: Lemma 2.7, showing that no
  subsequence of a minimizing sequence for `S(ω)` satisfies vanishing.
* `Papers.arxiv_2502_15106.scaledCutoff`, `Papers.arxiv_2502_15106.contDiff_scaledCutoff`,
  `Papers.arxiv_2502_15106.hasCompactSupport_scaledCutoff`,
  `Papers.arxiv_2502_15106.exists_dichotomy_cutoff`: translated/rescaled smooth compactly
  supported cutoff functions and explicit existence via `ContDiffBump`.
* `Papers.arxiv_2502_15106.lemma_2_8_splitting`: Lemma 2.8, asymptotic
  additivity of `I_ω`, `K`, `J_ω`, `P_ω`, and `N` under smooth cutoff splitting when the annulus
  energy vanishes.
* `Papers.arxiv_2502_15106.lemma_2_9_no_dichotomy`: Lemma 2.9, ruling out the
  dichotomy alternative in `MeasureTheory.lions_concentration_compactness_trichotomy`.

## Source correspondence

* `5-KdV-existence-numerics-R2.tex` (`arXiv:2502.15106`):
  * Lemma 2.7 (`\label{n-v}`, lines 599–646): `lemma_2_7_no_vanishing`.
  * Lemma 2.8 (`\label{split}`, lines 657–707): `lemma_2_8_splitting`.
  * Lemma 2.9 (`\label{n-d}`, lines 710–761): `lemma_2_9_no_dichotomy`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2502_15106

/-! ### Section 1: Lemma 2.7 — Exclusion of Vanishing -/

private lemma iSup_closedBall_sigmaDensity_le_levyConcentration
    {a b c a₂ b₂ c₂ ω : ℝ} (hb : 0 < b) (hb₂ : 0 < b₂)
    (hω : |ω| < omegaMax a b c a₂ b₂ c₂) (w : EnergySpace) :
    ⨆ y : ℝ, ∫ x in closedBall y 1, sigmaDensity w x ≤
      (coercivityConstM1 a b c a₂ b₂ c₂ ω)⁻¹ *
        Measure.levyConcentration (energyMeasure a b c a₂ b₂ c₂ ω w) 1 := by
  set M₁ := coercivityConstM1 a b c a₂ b₂ c₂ ω
  have hM₁ : 0 < M₁ := coercivityConstM1_pos hb hb₂ hω
  have _ : IsFiniteMeasure (energyMeasure a b c a₂ b₂ c₂ ω w) :=
    isFiniteMeasure_energyMeasure a b c a₂ b₂ c₂ ω w
  refine ciSup_le fun y ↦ ?_
  have hle : M₁ * ∫ x in closedBall y 1, sigmaDensity w x ≤
      Measure.levyConcentration (energyMeasure a b c a₂ b₂ c₂ ω w) 1 := by
    calc M₁ * ∫ x in closedBall y 1, sigmaDensity w x
        = ∫ x in closedBall y 1, M₁ * sigmaDensity w x := (integral_const_mul _ _).symm
      _ ≤ ∫ x in closedBall y 1, rhoDensity a b c a₂ b₂ c₂ ω w x :=
          setIntegral_mono_on ((integrable_sigmaDensity w).const_mul M₁).integrableOn
            (integrable_rhoDensity a b c a₂ b₂ c₂ ω w).integrableOn measurableSet_closedBall
            fun x _ ↦ rhoDensity_ge_M1_mul_sigmaDensity hb.le hb₂.le w x
      _ = (energyMeasure a b c a₂ b₂ c₂ ω w (closedBall y 1)).toReal :=
          (energyMeasure_apply_toReal hb hb₂ hω w measurableSet_closedBall).symm
      _ ≤ Measure.levyConcentration (energyMeasure a b c a₂ b₂ c₂ ω w) 1 :=
          Measure.toReal_closedBall_le_levyConcentration
            (energyMeasure a b c a₂ b₂ c₂ ω w) y 1
  calc ∫ x in closedBall y 1, sigmaDensity w x
      = M₁⁻¹ * (M₁ * ∫ x in closedBall y 1, sigmaDensity w x) := by field_simp [hM₁.ne']
    _ ≤ M₁⁻¹ * Measure.levyConcentration (energyMeasure a b c a₂ b₂ c₂ ω w) 1 :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hM₁.le)

/-- **Lemma 2.7 (`\label{n-v}`, lines 599–646)**: vanishing cannot occur along any subsequence
of a minimizing sequence for `S(ω)`. -/
theorem lemma_2_7_no_vanishing
    {a b c a₂ b₂ c₂ ω : ℝ} {F : R4 → ℝ} {p q₁ q₂ C : ℝ}
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    {u : ℕ → EnergySpace} (hmin : IsMinimizingSeq a b c a₂ b₂ c₂ ω F u)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ¬ (∀ R > 0, Tendsto
      (fun k ↦ Measure.levyConcentration (energyMeasure a b c a₂ b₂ c₂ ω (u (φ k))) R)
      atTop (𝓝 0)) := by
  intro hvan
  set M₁ := coercivityConstM1 a b c a₂ b₂ c₂ ω
  have hM₁ : 0 < M₁ := coercivityConstM1_pos hb hb₂ hω
  have hsup_zero : Tendsto
      (fun k ↦ ⨆ y : ℝ, ∫ x in closedBall y 1, sigmaDensity (u (φ k)) x) atTop (𝓝 0) :=
    squeeze_zero
      (fun k ↦ Real.iSup_nonneg fun y ↦
        setIntegral_nonneg measurableSet_closedBall fun x _ ↦ sigmaDensity_nonneg _ x)
      (fun k ↦ iSup_closedBall_sigmaDensity_le_levyConcentration hb hb₂ hω (u (φ k)))
      (by simpa only [mul_zero] using (hvan 1 zero_lt_one).const_mul M₁⁻¹)
  obtain ⟨M', hM'_pos, hbdd⟩ := (lemma_2_6_bdd_Iω hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hmin).2
  have hjet_zero : ∀ {q : ℝ}, 0 < q →
      Tendsto (fun k ↦ ∫ x, ‖jet1 (u (φ k)) x‖ ^ (q + 2)) atTop (𝓝 0) := fun {q} hq ↦ by
    refine squeeze_zero
      (g := fun k ↦ (8 : ℝ) ^ (q / 2 + 1) *
        (⨆ y : ℝ, ∫ x in closedBall y 1, sigmaDensity (u (φ k)) x) ^ (q / 2) * M' ^ 2)
      (fun k ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (fun k ↦ (integral_norm_jet1_rpow_le_iSup_closedBall (u (φ k)) hq).trans ?_) ?_
    · have hsq : ‖u (φ k)‖ ^ 2 ≤ M' ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hM'_pos.le).mpr (hbdd (φ k))
      have hsup_nn : 0 ≤ ⨆ y : ℝ, ∫ x in closedBall y 1, sigmaDensity (u (φ k)) x :=
        Real.iSup_nonneg fun _ ↦
          setIntegral_nonneg measurableSet_closedBall fun x _ ↦ sigmaDensity_nonneg _ x
      exact mul_le_mul_of_nonneg_left hsq
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hsup_nn _))
    · have hrpow : Tendsto (fun x : ℝ ↦ x ^ (q / 2)) (𝓝 0) (𝓝 0) := by
        simpa only [Real.zero_rpow (by linarith : q / 2 ≠ 0)] using
          ((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ q / 2)).continuousAt
            (x := (0 : ℝ))).tendsto
      simpa only [Function.comp_apply, mul_zero, zero_mul] using
        ((hrpow.comp hsup_zero).const_mul ((8 : ℝ) ^ (q / 2 + 1))).mul_const (M' ^ 2)
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq₁₂
  have hsum_zero : Tendsto (fun k ↦ 4 * C * ((∫ x, ‖jet1 (u (φ k)) x‖ ^ (q₁ + 2)) +
      ∫ x, ‖jet1 (u (φ k)) x‖ ^ (q₂ + 2))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using ((hjet_zero hq₁).add (hjet_zero hq₂)).const_mul (4 * C)
  have hKN_bound : ∀ w : EnergySpace, |K F w| + |N F w| ≤
      4 * C * ((∫ x, ‖jet1 w x‖ ^ (q₁ + 2)) + ∫ x, ‖jet1 w x‖ ^ (q₂ + 2)) := fun w ↦ by
    have hK_int := integrable_F_jet1 hF hp hFa hq₁ hq₁₂ hC hFb hF0 w
    have hN_int := integrable_radialDeriv_jet1 hF hp hFa hq₁ hq₁₂ hC hFb w
    have hq1_int := integrable_norm_jet1_rpow hq₁.le w
    have hq2_int := integrable_norm_jet1_rpow hq₂.le w
    rw [K_def, N_def]
    have h1 : |∫ x, F (jet1 w x)| ≤ ∫ x, |F (jet1 w x)| := abs_integral_le_integral_abs
    have h2 : |∫ x, radialDeriv F (jet1 w x)| ≤ ∫ x, |radialDeriv F (jet1 w x)| :=
      abs_integral_le_integral_abs
    have h3 : (∫ x, |F (jet1 w x)|) + ∫ x, |radialDeriv F (jet1 w x)| ≤
        ∫ x, 4 * C * (‖jet1 w x‖ ^ (q₁ + 2) + ‖jet1 w x‖ ^ (q₂ + 2)) := by
      rw [← integral_add hK_int.abs hN_int.abs]
      refine integral_mono (hK_int.abs.add hN_int.abs) ((hq1_int.add hq2_int).const_mul (4 * C))
        fun x ↦ ?_
      linarith [lemma_2_1_iii hF hF0 hp hFa hq₁ hq₁₂ hC hFb (jet1 w x),
        abs_nonneg (radialDeriv (radialDeriv F) (jet1 w x))]
    rw [integral_const_mul, integral_add hq1_int hq2_int] at h3; linarith
  have hK_zero : Tendsto (fun k ↦ K F (u (φ k))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ by
      rw [Real.norm_eq_abs]; linarith [hKN_bound (u (φ k)), abs_nonneg (N F (u (φ k)))]) hsum_zero
  have hN_zero : Tendsto (fun k ↦ N F (u (φ k))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ by
      rw [Real.norm_eq_abs]; linarith [hKN_bound (u (φ k)), abs_nonneg (K F (u (φ k)))]) hsum_zero
  obtain ⟨hu_mem, hJ_lim⟩ := (isMinimizingSeq_def _ _ _ _ _ _ _ _ _).mp hmin
  have hJ_zero : Tendsto (fun k ↦ Jω a b c a₂ b₂ c₂ ω F (u (φ k))) atTop (𝓝 0) := by
    have hI_zero : Tendsto (fun k ↦ Iω a b c a₂ b₂ c₂ ω (u (φ k))) atTop (𝓝 0) :=
      hN_zero.congr fun k ↦ by
        have hP : Pω a b c a₂ b₂ c₂ ω F (u (φ k)) = 0 :=
          (mem_constraintManifold_iff _ _ _ _ _ _ _ _ _).mp (hu_mem (φ k)).1
        rw [Pω_def] at hP; linarith
    have hcomb := (hI_zero.const_mul (1 / 2 : ℝ)).sub hK_zero
    simp only [mul_zero, sub_zero] at hcomb
    exact hcomb.congr fun k ↦ (Jω_def a b c a₂ b₂ c₂ ω F (u (φ k))).symm
  have hS_eq_zero : Sω a b c a₂ b₂ c₂ ω F = 0 :=
    tendsto_nhds_unique (hJ_lim.comp hφ.tendsto_atTop) hJ_zero
  obtain ⟨δ, hδ_pos, hbar⟩ :=
    exists_norm_lower_bound_of_Pω_le_zero hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb
  have hS_ge : p / (2 * (p + 2)) * (M₁ * δ ^ 2) ≤ Sω a b c a₂ b₂ c₂ ω F := by
    refine ge_of_tendsto (hJ_lim.comp hφ.tendsto_atTop) (Eventually.of_forall fun k ↦ ?_)
    have hP : Pω a b c a₂ b₂ c₂ ω F (u (φ k)) = 0 :=
      (mem_constraintManifold_iff _ _ _ _ _ _ _ _ _).mp (hu_mem (φ k)).1
    have hsq : δ ^ 2 ≤ ‖u (φ k)‖ ^ 2 :=
      (sq_le_sq₀ hδ_pos.le (norm_nonneg _)).mpr (hbar (u (φ k)) (hu_mem (φ k)).2 hP.le)
    have hI : M₁ * δ ^ 2 ≤ Iω a b c a₂ b₂ c₂ ω (u (φ k)) :=
      (mul_le_mul_of_nonneg_left hsq hM₁.le).trans (lemma_2_3_i hb hb₂ hω (u (φ k))).2.1
    exact ((mul_le_mul_of_nonneg_left hI (by positivity)).trans
      (Jωp_ge_mul_Iω hF hF0 hp hFa hq₁ hq₁₂ hC hFb a b c a₂ b₂ c₂ ω (u (φ k)))).trans_eq
      (Jωp_eq_Jω_of_Pω_eq_zero hP)
  have hpos : 0 < p / (2 * (p + 2)) * (M₁ * δ ^ 2) := by positivity
  linarith

/-! ### Section 2: Scaled Smooth Cutoffs and Lemma 2.8 -/

/-- Translated and rescaled cutoff function `φ_{x₀, R}(t) = φ((t - x₀) / R)`. -/
def scaledCutoff (φ : ℝ → ℝ) (x₀ R : ℝ) (t : ℝ) : ℝ :=
  φ ((t - x₀) / R)

/-- Definitional formula for `scaledCutoff`. -/
theorem scaledCutoff_def (φ : ℝ → ℝ) (x₀ R t : ℝ) :
    scaledCutoff φ x₀ R t = φ ((t - x₀) / R) := (rfl)

/-- Smoothness (`C^∞`) of the translated and rescaled cutoff `scaledCutoff φ x₀ R`. -/
theorem contDiff_scaledCutoff {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {R : ℝ} (hR : 0 < R) (x₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (scaledCutoff φ x₀ R) :=
  hφ.comp ((contDiff_id.sub contDiff_const).div contDiff_const fun _ ↦ hR.ne')

/-- Support containment `tsupport (scaledCutoff φ x₀ R) ⊆ ball x₀ (2 * R)` whenever
`tsupport φ ⊆ Ioo (-2) 2` and `0 < R`. -/
theorem tsupport_scaledCutoff_subset_ball {φ : ℝ → ℝ} (hφ_supp : tsupport φ ⊆ Ioo (-2 : ℝ) 2)
    {R : ℝ} (hR : 0 < R) (x₀ : ℝ) :
    tsupport (scaledCutoff φ x₀ R) ⊆ ball x₀ (2 * R) := by
  have hcont : Continuous (fun t : ℝ ↦ (t - x₀) / R) :=
    (continuous_id.sub continuous_const).div_const R
  have hsub : Function.support (scaledCutoff φ x₀ R) ⊆
      (fun t : ℝ ↦ (t - x₀) / R) ⁻¹' tsupport φ := fun t ht ↦
    subset_tsupport φ (by simpa only [Function.mem_support, scaledCutoff_def] using ht)
  refine (closure_minimal hsub ((isClosed_tsupport φ).preimage hcont)).trans fun t ht ↦ ?_
  have hmem := hφ_supp ht
  rw [mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [(lt_div_iff₀ hR).mp hmem.1], by linarith [(div_lt_iff₀ hR).mp hmem.2]⟩

/-- Compact support of `scaledCutoff φ x₀ R` whenever `tsupport φ ⊆ Ioo (-2) 2` and `0 < R`. -/
theorem hasCompactSupport_scaledCutoff {φ : ℝ → ℝ} (hφ_supp : tsupport φ ⊆ Ioo (-2 : ℝ) 2)
    {R : ℝ} (hR : 0 < R) (x₀ : ℝ) :
    HasCompactSupport (scaledCutoff φ x₀ R) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall x₀ (2 * R)) (isClosed_tsupport _)
    ((tsupport_scaledCutoff_subset_ball hφ_supp hR x₀).trans ball_subset_closedBall)

/-- Existence of a standard nonnegative smooth dichotomy cutoff `φ ∈ C_c^∞(ℝ)` with
`tsupport φ ⊆ (-2, 2)` and `φ ≡ 1` on `(-1, 1)`. -/
theorem exists_dichotomy_cutoff :
    ∃ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ tsupport φ ⊆ Ioo (-2 : ℝ) 2 ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1, φ x = 1) ∧ ∀ x, 0 ≤ φ x := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 3 / 2, by norm_num, by norm_num⟩
  refine ⟨b, b.contDiff, ?_, ?_, fun _ ↦ b.nonneg⟩
  · rw [b.tsupport_eq]
    intro x hx
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hx
    dsimp only [b] at hx
    exact ⟨by linarith, by linarith⟩
  · intro x hx
    refine b.one_of_mem_closedBall ?_
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    dsimp only [b]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma deriv_scaledCutoff {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x₀ R t : ℝ) :
    deriv (scaledCutoff φ x₀ R) t = R⁻¹ * deriv φ ((t - x₀) / R) := by
  have hinner : HasDerivAt (fun s : ℝ ↦ (s - x₀) / R) R⁻¹ t := by
    simpa only [one_div] using ((hasDerivAt_id' t).sub_const x₀).div_const R
  have houter : HasDerivAt φ (deriv φ ((t - x₀) / R)) ((t - x₀) / R) :=
    (hφ.differentiable (by simp) ((t - x₀) / R)).hasDerivAt
  have hcomp : HasDerivAt (scaledCutoff φ x₀ R) (deriv φ ((t - x₀) / R) * R⁻¹) t :=
    houter.comp t hinner
  rw [hcomp.deriv, mul_comm]

private lemma deriv_deriv_scaledCutoff {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {R : ℝ} (hR : 0 < R) (x₀ t : ℝ) :
    deriv (deriv (scaledCutoff φ x₀ R)) t = (R ^ 2)⁻¹ * deriv (deriv φ) ((t - x₀) / R) := by
  have heq : deriv (scaledCutoff φ x₀ R) = fun s ↦ R⁻¹ * deriv φ ((s - x₀) / R) :=
    funext fun s ↦ deriv_scaledCutoff hφ x₀ R s
  rw [heq]
  have hinner : HasDerivAt (fun s : ℝ ↦ (s - x₀) / R) R⁻¹ t := by
    simpa only [one_div] using ((hasDerivAt_id' t).sub_const x₀).div_const R
  have hφ1 : ContDiff ℝ 1 (deriv φ) := (hφ.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).deriv'
  have houter : HasDerivAt (deriv φ) (deriv (deriv φ) ((t - x₀) / R)) ((t - x₀) / R) :=
    (hφ1.differentiable one_ne_zero ((t - x₀) / R)).hasDerivAt
  have hcomp := (houter.comp t hinner).const_mul R⁻¹
  have hder := hcomp.deriv
  simp only [Function.comp_def] at hder
  rw [hder]; field_simp [hR.ne']

private lemma scaledCutoff_eq_one_on_ball {φ : ℝ → ℝ} (hφ_one : ∀ x ∈ Ioo (-1 : ℝ) 1, φ x = 1)
    {R : ℝ} (hR : 0 < R) (x₀ : ℝ) {t : ℝ} (ht : t ∈ ball x₀ R) :
    scaledCutoff φ x₀ R t = 1 ∧ deriv (scaledCutoff φ x₀ R) t = 0 ∧
      deriv (deriv (scaledCutoff φ x₀ R)) t = 0 := by
  have hball : ∀ s ∈ ball x₀ R, scaledCutoff φ x₀ R s = 1 := fun s hs ↦ by
    rw [mem_ball, Real.dist_eq, abs_lt] at hs
    exact hφ_one ((s - x₀) / R)
      ⟨(lt_div_iff₀ hR).mpr (by linarith), (div_lt_iff₀ hR).mpr (by linarith)⟩
  have hev : scaledCutoff φ x₀ R =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds ht) hball
  have hev' : deriv (scaledCutoff φ x₀ R) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    hev.deriv.mono fun _ hs ↦ by simpa only [deriv_const] using hs
  exact ⟨hball t ht, hev'.self_of_nhds, by simpa only [deriv_const] using hev'.deriv.self_of_nhds⟩

private lemma scaledCutoff_eq_zero_of_notMem_closedBall {φ : ℝ → ℝ}
    (hφ_supp : tsupport φ ⊆ Ioo (-2 : ℝ) 2) {R : ℝ} (hR : 0 < R) (x₀ : ℝ) {t : ℝ}
    (ht : t ∉ closedBall x₀ (2 * R)) :
    scaledCutoff φ x₀ R t = 0 ∧ deriv (scaledCutoff φ x₀ R) t = 0 ∧
      deriv (deriv (scaledCutoff φ x₀ R)) t = 0 := by
  have hnot : t ∉ tsupport (scaledCutoff φ x₀ R) := fun hm ↦
    ht (ball_subset_closedBall (tsupport_scaledCutoff_subset_ball hφ_supp hR x₀ hm))
  exact ⟨image_eq_zero_of_notMem_tsupport hnot,
    image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (tsupport_deriv_subset hm),
    image_eq_zero_of_notMem_tsupport fun hm ↦
      hnot (tsupport_deriv_subset (tsupport_deriv_subset hm))⟩

private lemma exists_uniform_bound_of_compactSupport {g : ℝ → ℝ}
    (hg : Continuous g) (hsupp : tsupport g ⊆ closedBall (0 : ℝ) 2) :
    ∃ M ≥ 0, ∀ s : ℝ, |g s| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) 2).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun s ↦ ?_⟩
  by_cases hs : s ∈ closedBall (0 : ℝ) 2
  · exact (Real.norm_eq_abs (g s) ▸ hM s hs).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hs (hsupp hm), abs_zero]; exact le_max_right _ _

private lemma integral_eq_setIntegral_of_ae_compl_eq_zero {g : ℝ → ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hzero : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ s → g t = 0) :
    ∫ t, g t = ∫ t in s, g t := by
  rw [← integral_indicator hs]
  refine integral_congr_ae (hzero.mono fun t ht ↦ ?_)
  by_cases hts : t ∈ s
  · simp [Set.indicator_of_mem hts]
  · simp [Set.indicator_of_notMem hts, ht hts]

private lemma tendsto_potential_splitting {a b c a₂ b₂ c₂ ω C_H : ℝ}
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : tsupport φ ⊆ Ioo (-2 : ℝ) 2)
    (hφ_one : ∀ x ∈ Ioo (-1 : ℝ) 1, φ x = 1)
    {u : ℕ → EnergySpace} {x R : ℕ → ℝ} (hR_pos : ∀ n, 0 < R n)
    (hR_ge_one : ∀ᶠ n in atTop, 1 ≤ R n)
    (hann : Tendsto (fun n ↦ ∫ t in closedBall (x n) (2 * R n) \ ball (x n) (R n),
      rhoDensity a b c a₂ b₂ c₂ ω (u n) t) atTop (𝓝 0))
    {H : R4 → ℝ} (hH0 : H 0 = 0)
    (hHint : ∀ w : EnergySpace, Integrable (fun t ↦ H (jet1 w t)) volume)
    (hHbd : ∀ n, 1 ≤ R n → ∀ᵐ t ∂(volume : Measure ℝ),
      |H (jet1 (u n) t) -
        (H (jet1 (mulCutoffEnergy (contDiff_scaledCutoff hφ (hR_pos n) (x n))
            (hasCompactSupport_scaledCutoff hφ_supp (hR_pos n) (x n)) (u n)) t) +
          H (jet1 (mulOneSubCutoffEnergy (contDiff_scaledCutoff hφ (hR_pos n) (x n))
            (hasCompactSupport_scaledCutoff hφ_supp (hR_pos n) (x n)) (u n)) t))| ≤
        C_H * rhoDensity a b c a₂ b₂ c₂ ω (u n) t) :
    let u₁ : ℕ → EnergySpace := fun n ↦
      mulCutoffEnergy (contDiff_scaledCutoff hφ (hR_pos n) (x n))
        (hasCompactSupport_scaledCutoff hφ_supp (hR_pos n) (x n)) (u n)
    let u₂ : ℕ → EnergySpace := fun n ↦
      mulOneSubCutoffEnergy (contDiff_scaledCutoff hφ (hR_pos n) (x n))
        (hasCompactSupport_scaledCutoff hφ_supp (hR_pos n) (x n)) (u n)
    Tendsto (fun n ↦ (∫ t, H (jet1 (u n) t)) -
      ((∫ t, H (jet1 (u₁ n) t)) + ∫ t, H (jet1 (u₂ n) t))) atTop (𝓝 0) := by
  intro u₁ u₂
  let A : ℕ → Set ℝ := fun n ↦ closedBall (x n) (2 * R n) \ ball (x n) (R n)
  refine squeeze_zero_norm' (a := fun n ↦ C_H * ∫ t in A n, rhoDensity a b c a₂ b₂ c₂ ω (u n) t)
    ?_ (by simpa only [mul_zero] using hann.const_mul C_H)
  filter_upwards [hR_ge_one] with n hRn
  have hHu := hHint (u n); have hHu1 := hHint (u₁ n); have hHu2 := hHint (u₂ n)
  have hHu12 : Integrable (fun t ↦ H (jet1 (u₁ n) t) + H (jet1 (u₂ n) t)) volume := hHu1.add hHu2
  have hdiff_eq : (∫ t, H (jet1 (u n) t)) - ((∫ t, H (jet1 (u₁ n) t)) + ∫ t, H (jet1 (u₂ n) t)) =
      ∫ t in A n, (H (jet1 (u n) t) - (H (jet1 (u₁ n) t) + H (jet1 (u₂ n) t))) := by
    rw [← integral_add hHu1 hHu2, ← integral_sub hHu hHu12]
    refine integral_eq_setIntegral_of_ae_compl_eq_zero
      (isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet) ?_
    filter_upwards [jet1_mulCutoffEnergy_ae_of_eq_one
        (contDiff_scaledCutoff hφ (hR_pos n) (x n))
        (hasCompactSupport_scaledCutoff hφ_supp (hR_pos n) (x n)) (u n),
      jet1_mulCutoffEnergy_ae_of_eq_zero
        (contDiff_scaledCutoff hφ (hR_pos n) (x n))
        (hasCompactSupport_scaledCutoff hφ_supp (hR_pos n) (x n)) (u n)] with t h1 h0 ht
    by_cases hball : t ∈ ball (x n) (R n)
    · obtain ⟨e0, e1, _⟩ := scaledCutoff_eq_one_on_ball hφ_one (hR_pos n) (x n) hball
      obtain ⟨j1, j2⟩ := h1 e0 e1; dsimp only [u₁, u₂]; rw [j1, j2, hH0]; ring
    · have hnotcb : t ∉ closedBall (x n) (2 * R n) := fun hcb ↦ ht ⟨hcb, hball⟩
      obtain ⟨e0, e1, _⟩ :=
        scaledCutoff_eq_zero_of_notMem_closedBall hφ_supp (hR_pos n) (x n) hnotcb
      obtain ⟨j1, j2⟩ := h0 e0 e1; dsimp only [u₁, u₂]; rw [j1, j2, hH0]; ring
  rw [hdiff_eq, Real.norm_eq_abs]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  exact setIntegral_mono_ae_restrict (hHu.sub hHu12).abs.integrableOn
    ((integrable_rhoDensity a b c a₂ b₂ c₂ ω (u n)).const_mul C_H).integrableOn
    (ae_restrict_of_ae (hHbd n hRn))

/-- **Lemma 2.8 (`\label{split}`, lines 657–707)**: splitting of a bounded sequence `(u_n)_n`
via scaled smooth cutoffs `φ_n(t) = φ((t - x_n) / R_n)` when the annulus energy vanishes. -/
theorem lemma_2_8_splitting
    {a b c a₂ b₂ c₂ ω : ℝ} {F : R4 → ℝ} {p q₁ q₂ C : ℝ}
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_supp : tsupport φ ⊆ Ioo (-2 : ℝ) 2)
    (hφ_one : ∀ x ∈ Ioo (-1 : ℝ) 1, φ x = 1)
    {u : ℕ → EnergySpace} (hbdd : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M)
    {x : ℕ → ℝ} {R : ℕ → ℝ} (hR_pos : ∀ n, 0 < R n) (hR_top : Tendsto R atTop atTop)
    (hann : Tendsto
      (fun n ↦ ∫ t in closedBall (x n) (2 * R n) \ ball (x n) (R n),
        rhoDensity a b c a₂ b₂ c₂ ω (u n) t)
      atTop (𝓝 0)) :
    let u₁ : ℕ → EnergySpace := fun n ↦
      mulCutoffEnergy (contDiff_scaledCutoff hφ (hR_pos n) (x n))
        (hasCompactSupport_scaledCutoff hφ_supp (hR_pos n) (x n)) (u n)
    let u₂ : ℕ → EnergySpace := fun n ↦
      mulOneSubCutoffEnergy (contDiff_scaledCutoff hφ (hR_pos n) (x n))
        (hasCompactSupport_scaledCutoff hφ_supp (hR_pos n) (x n)) (u n)
    Tendsto (fun n ↦ Iω a b c a₂ b₂ c₂ ω (u n) -
        (Iω a b c a₂ b₂ c₂ ω (u₁ n) + Iω a b c a₂ b₂ c₂ ω (u₂ n))) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ K F (u n) - (K F (u₁ n) + K F (u₂ n))) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ Jω a b c a₂ b₂ c₂ ω F (u n) -
        (Jω a b c a₂ b₂ c₂ ω F (u₁ n) + Jω a b c a₂ b₂ c₂ ω F (u₂ n))) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ Pω a b c a₂ b₂ c₂ ω F (u n) -
        (Pω a b c a₂ b₂ c₂ ω F (u₁ n) + Pω a b c a₂ b₂ c₂ ω F (u₂ n))) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ N F (u n) - (N F (u₁ n) + N F (u₂ n))) atTop (𝓝 0) := by
  intro u₁ u₂
  have hsupp_cb : tsupport φ ⊆ closedBall (0 : ℝ) 2 := fun s hs ↦ by
    have hm := hφ_supp hs
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le]; exact ⟨hm.1.le, hm.2.le⟩
  have hφ1 : ContDiff ℝ 1 (deriv φ) := (hφ.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).deriv'
  obtain ⟨M₀, _, hM₀⟩ := exists_uniform_bound_of_compactSupport hφ.continuous hsupp_cb
  obtain ⟨M₁, _, hM₁⟩ := exists_uniform_bound_of_compactSupport hφ1.continuous
    (tsupport_deriv_subset.trans hsupp_cb)
  obtain ⟨M₂, _, hM₂⟩ := exists_uniform_bound_of_compactSupport (hφ1.continuous_deriv le_rfl)
    (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hsupp_cb))
  obtain ⟨M_raw, hM_raw⟩ := hbdd
  set M_u : ℝ := max M_raw 0
  have hM_u_nn : 0 ≤ M_u := le_max_right _ _
  have hu_bdd : ∀ n, ‖u n‖ ≤ M_u := fun n ↦ (hM_raw n).trans (le_max_left _ _)
  set M₁c := coercivityConstM1 a b c a₂ b₂ c₂ ω
  set M₂c := coercivityConstM2 a b c a₂ b₂ c₂ ω
  have hM₁c : 0 < M₁c := coercivityConstM1_pos hb hb₂ hω
  have hM₂c : 0 < M₂c := coercivityConstM2_pos a b c a₂ b₂ c₂ ω
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq₁₂
  let A : ℕ → Set ℝ := fun n ↦ closedBall (x n) (2 * R n) \ ball (x n) (R n)
  have hR_ge_one : ∀ᶠ n in atTop, (1 : ℝ) ≤ R n := hR_top.eventually (eventually_ge_atTop 1)
  have hcut_bds : ∀ n, 1 ≤ R n →
      (∀ t, |scaledCutoff φ (x n) (R n) t| ≤ M₀) ∧
      (∀ t, |deriv (scaledCutoff φ (x n) (R n)) t| ≤ M₁) ∧
      (∀ t, |deriv (deriv (scaledCutoff φ (x n) (R n))) t| ≤ M₂) := fun n hRn ↦ by
    refine ⟨fun _ ↦ hM₀ _, fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [deriv_scaledCutoff hφ (x n) (R n) t, abs_mul, abs_inv, abs_of_pos (hR_pos n)]
      exact (mul_le_mul (inv_le_one_of_one_le₀ hRn) (hM₁ _) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul M₁)
    · rw [deriv_deriv_scaledCutoff hφ (hR_pos n) (x n) t, abs_mul, abs_inv,
        abs_of_pos (sq_pos_of_pos (hR_pos n))]
      exact (mul_le_mul (inv_le_one_of_one_le₀ (by nlinarith)) (hM₂ _) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul M₂)
  set Cσ₁ : ℝ := 3 * M₀ ^ 2 + 12 * M₁ ^ 2 + 3 * M₂ ^ 2
  set Cσ₂ : ℝ := 3 * (1 + M₀) ^ 2 + 12 * M₁ ^ 2 + 3 * M₂ ^ 2
  set C_I : ℝ := 1 + M₂c * (Cσ₁ + Cσ₂) / M₁c
  have hI_lim : Tendsto (fun n ↦ Iω a b c a₂ b₂ c₂ ω (u n) -
      (Iω a b c a₂ b₂ c₂ ω (u₁ n) + Iω a b c a₂ b₂ c₂ ω (u₂ n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n ↦ C_I * ∫ t in A n, rhoDensity a b c a₂ b₂ c₂ ω (u n) t)
      ?_ (by simpa only [mul_zero] using hann.const_mul C_I)
    filter_upwards [hR_ge_one] with n hRn
    obtain ⟨hb0, hb1, hb2⟩ := hcut_bds n hRn
    have hρ := integrable_rhoDensity a b c a₂ b₂ c₂ ω (u n)
    have hρ₁ := integrable_rhoDensity a b c a₂ b₂ c₂ ω (u₁ n)
    have hρ₂ := integrable_rhoDensity a b c a₂ b₂ c₂ ω (u₂ n)
    have hρ12 : Integrable (fun t ↦ rhoDensity a b c a₂ b₂ c₂ ω (u₁ n) t +
        rhoDensity a b c a₂ b₂ c₂ ω (u₂ n) t) volume := hρ₁.add hρ₂
    have hdiff_eq : Iω a b c a₂ b₂ c₂ ω (u n) -
        (Iω a b c a₂ b₂ c₂ ω (u₁ n) + Iω a b c a₂ b₂ c₂ ω (u₂ n)) =
        ∫ t in A n, (rhoDensity a b c a₂ b₂ c₂ ω (u n) t -
          (rhoDensity a b c a₂ b₂ c₂ ω (u₁ n) t + rhoDensity a b c a₂ b₂ c₂ ω (u₂ n) t)) := by
      rw [Iω_eq_integral_rhoDensity, Iω_eq_integral_rhoDensity, Iω_eq_integral_rhoDensity,
        ← integral_add hρ₁ hρ₂, ← integral_sub hρ hρ12]
      refine integral_eq_setIntegral_of_ae_compl_eq_zero
        (isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet) ?_
      filter_upwards [densities_mulCutoffEnergy_ae_of_eq_one
          (contDiff_scaledCutoff hφ (hR_pos n) (x n))
          (hasCompactSupport_scaledCutoff hφ_supp (hR_pos n) (x n)) a b c a₂ b₂ c₂ ω (u n),
        densities_mulCutoffEnergy_ae_of_eq_zero
          (contDiff_scaledCutoff hφ (hR_pos n) (x n))
          (hasCompactSupport_scaledCutoff hφ_supp (hR_pos n) (x n)) a b c a₂ b₂ c₂ ω (u n)]
        with t h1 h0 ht
      by_cases hball : t ∈ ball (x n) (R n)
      · obtain ⟨e0, e1, e2⟩ := scaledCutoff_eq_one_on_ball hφ_one (hR_pos n) (x n) hball
        obtain ⟨_, _, r1, r2⟩ := h1 e0 e1 e2; dsimp only [u₁, u₂]; linarith
      · have hnotcb : t ∉ closedBall (x n) (2 * R n) := fun hcb ↦ ht ⟨hcb, hball⟩
        obtain ⟨e0, e1, e2⟩ :=
          scaledCutoff_eq_zero_of_notMem_closedBall hφ_supp (hR_pos n) (x n) hnotcb
        obtain ⟨_, _, r1, r2⟩ := h0 e0 e1 e2; dsimp only [u₁, u₂]; linarith
    rw [hdiff_eq, Real.norm_eq_abs]
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_ae_restrict (hρ.sub hρ12).abs.integrableOn
      (hρ.const_mul C_I).integrableOn (ae_restrict_of_ae ?_)
    filter_upwards [sigmaDensity_mulCutoffEnergy_ae_le
        (contDiff_scaledCutoff hφ (hR_pos n) (x n))
        (hasCompactSupport_scaledCutoff hφ_supp (hR_pos n) (x n)) hb0 hb1 hb2 (u n),
      sigmaDensity_mulOneSubCutoffEnergy_ae_le
        (contDiff_scaledCutoff hφ (hR_pos n) (x n))
        (hasCompactSupport_scaledCutoff hφ_supp (hR_pos n) (x n)) hb0 hb1 hb2 (u n)]
      with t hs1 hs2
    have hnn := rhoDensity_nonneg hb hb₂ hω (u n) t
    have hnn1 := rhoDensity_nonneg hb hb₂ hω (u₁ n) t
    have hnn2 := rhoDensity_nonneg hb hb₂ hω (u₂ n) t
    have hσ_le : sigmaDensity (u n) t ≤ rhoDensity a b c a₂ b₂ c₂ ω (u n) t / M₁c :=
      (le_div_iff₀' hM₁c).mpr (rhoDensity_ge_M1_mul_sigmaDensity hb.le hb₂.le (u n) t)
    have hr1 : rhoDensity a b c a₂ b₂ c₂ ω (u₁ n) t ≤
        M₂c * Cσ₁ * (rhoDensity a b c a₂ b₂ c₂ ω (u n) t / M₁c) :=
      (rhoDensity_le_M2_mul_sigmaDensity hb.le hb₂.le (u₁ n) t).trans
        ((mul_le_mul_of_nonneg_left hs1 hM₂c.le).trans (by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hσ_le (by positivity)))
    have hr2 : rhoDensity a b c a₂ b₂ c₂ ω (u₂ n) t ≤
        M₂c * Cσ₂ * (rhoDensity a b c a₂ b₂ c₂ ω (u n) t / M₁c) :=
      (rhoDensity_le_M2_mul_sigmaDensity hb.le hb₂.le (u₂ n) t).trans
        ((mul_le_mul_of_nonneg_left hs2 hM₂c.le).trans (by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hσ_le (by positivity)))
    have habs : |rhoDensity a b c a₂ b₂ c₂ ω (u n) t -
        (rhoDensity a b c a₂ b₂ c₂ ω (u₁ n) t + rhoDensity a b c a₂ b₂ c₂ ω (u₂ n) t)| ≤
        rhoDensity a b c a₂ b₂ c₂ ω (u n) t +
          rhoDensity a b c a₂ b₂ c₂ ω (u₁ n) t + rhoDensity a b c a₂ b₂ c₂ ω (u₂ n) t := by
      rw [abs_le]; constructor <;> linarith
    have halg : rhoDensity a b c a₂ b₂ c₂ ω (u n) t +
        M₂c * Cσ₁ * (rhoDensity a b c a₂ b₂ c₂ ω (u n) t / M₁c) +
        M₂c * Cσ₂ * (rhoDensity a b c a₂ b₂ c₂ ω (u n) t / M₁c) =
        C_I * rhoDensity a b c a₂ b₂ c₂ ω (u n) t := by
      simp only [C_I]; field_simp [hM₁c.ne']; ring
    linarith
  set Cj : ℝ := max 1 (max (2 * M₀ ^ 2 + 2 * M₁ ^ 2) (2 * (1 + M₀) ^ 2 + 2 * M₁ ^ 2))
  have hCj_ge : 1 ≤ Cj := le_max_left _ _
  have hCj_pos : 0 < Cj := lt_of_lt_of_le zero_lt_one hCj_ge
  set Bj : ℝ := Real.sqrt Cj * (Real.sqrt 2 * M_u)
  have hBj_nn : 0 ≤ Bj := by positivity
  set C_KN : ℝ := 12 * C * (Bj ^ q₁ + Bj ^ q₂) * (Cj / M₁c)
  have hKN_ae : ∀ n, 1 ≤ R n → ∀ᵐ t ∂(volume : Measure ℝ),
      (|F (jet1 (u n) t) - (F (jet1 (u₁ n) t) + F (jet1 (u₂ n) t))| ≤
        C_KN * rhoDensity a b c a₂ b₂ c₂ ω (u n) t) ∧
      (|radialDeriv F (jet1 (u n) t) -
        (radialDeriv F (jet1 (u₁ n) t) + radialDeriv F (jet1 (u₂ n) t))| ≤
        C_KN * rhoDensity a b c a₂ b₂ c₂ ω (u n) t) := fun n hRn ↦ by
    obtain ⟨hb0, hb1, _⟩ := hcut_bds n hRn
    filter_upwards [ae_norm_jet1_le_sqrt_two (u n),
      norm_sq_jet1_mulCutoffEnergy_ae_le (contDiff_scaledCutoff hφ (hR_pos n) (x n))
        (hasCompactSupport_scaledCutoff hφ_supp (hR_pos n) (x n)) hb0 hb1 (u n),
      norm_sq_jet1_mulOneSubCutoffEnergy_ae_le (contDiff_scaledCutoff hφ (hR_pos n) (x n))
        (hasCompactSupport_scaledCutoff hφ_supp (hR_pos n) (x n)) hb0 hb1 (u n)]
      with t hinf hj1 hj2
    have hσ_le : ‖jet1 (u n) t‖ ^ 2 ≤ rhoDensity a b c a₂ b₂ c₂ ω (u n) t / M₁c := by
      have h1 : ‖jet1 (u n) t‖ ^ 2 ≤ sigmaDensity (u n) t := by
        rw [norm_sq_jet1, sigmaDensity_def]
        linarith [sq_nonneg (h2SecondDerivL (u n).fst t), sq_nonneg (h2SecondDerivL (u n).snd t)]
      exact h1.trans ((le_div_iff₀' hM₁c).mpr
        (rhoDensity_ge_M1_mul_sigmaDensity hb.le hb₂.le (u n) t))
    have hinf_M : ‖jet1 (u n) t‖ ≤ Real.sqrt 2 * M_u :=
      hinf.trans (mul_le_mul_of_nonneg_left (hu_bdd n) (Real.sqrt_nonneg 2))
    have hbound_w : ∀ v : R4, ‖v‖ ^ 2 ≤ Cj * ‖jet1 (u n) t‖ ^ 2 →
        |F v| + |radialDeriv F v| ≤
          4 * C * (Bj ^ q₁ + Bj ^ q₂) * (Cj / M₁c) * rhoDensity a b c a₂ b₂ c₂ ω (u n) t :=
      fun v hv ↦ by
        have hv_norm : ‖v‖ ≤ Bj := (sq_le_sq₀ (norm_nonneg v) hBj_nn).mp <|
          calc ‖v‖ ^ 2 ≤ Cj * ‖jet1 (u n) t‖ ^ 2 := hv
            _ ≤ Cj * (Real.sqrt 2 * M_u) ^ 2 := mul_le_mul_of_nonneg_left
                ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hinf_M) hCj_pos.le
            _ = Bj ^ 2 := by
                simp only [Bj]; rw [mul_pow (Real.sqrt Cj), Real.sq_sqrt hCj_pos.le]
        have hpow : ∀ {q : ℝ}, 0 < q → ‖v‖ ^ (q + 2) ≤ Bj ^ q * (Cj * ‖jet1 (u n) t‖ ^ 2) :=
          fun {q} hq ↦ by
            have heq : ‖v‖ ^ (q + 2) = ‖v‖ ^ q * ‖v‖ ^ 2 := by
              rcases (norm_nonneg v).eq_or_lt with h0 | hpos
              · rw [← h0, Real.zero_rpow (by linarith), zero_pow (by norm_num), mul_zero]
              · rw [Real.rpow_add hpos, Real.rpow_two]
            rw [heq]
            exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg v) hv_norm hq.le) hv (sq_nonneg _)
              (Real.rpow_nonneg hBj_nn q)
        have hsum_pow : ‖v‖ ^ (q₁ + 2) + ‖v‖ ^ (q₂ + 2) ≤
            (Bj ^ q₁ + Bj ^ q₂) * (Cj * (rhoDensity a b c a₂ b₂ c₂ ω (u n) t / M₁c)) := by
          have h3 : (Bj ^ q₁ + Bj ^ q₂) * (Cj * ‖jet1 (u n) t‖ ^ 2) ≤
              (Bj ^ q₁ + Bj ^ q₂) * (Cj * (rhoDensity a b c a₂ b₂ c₂ ω (u n) t / M₁c)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ_le hCj_pos.le)
              (add_nonneg (Real.rpow_nonneg hBj_nn _) (Real.rpow_nonneg hBj_nn _))
          linarith [hpow hq₁, hpow hq₂]
        have h4 : 4 * C * (‖v‖ ^ (q₁ + 2) + ‖v‖ ^ (q₂ + 2)) ≤
            4 * C * (Bj ^ q₁ + Bj ^ q₂) * (Cj / M₁c) * rhoDensity a b c a₂ b₂ c₂ ω (u n) t :=
          (mul_le_mul_of_nonneg_left hsum_pow (by positivity : (0 : ℝ) ≤ 4 * C)).trans_eq
            (by ring)
        linarith [lemma_2_1_iii hF hF0 hp hFa hq₁ hq₁₂ hC hFb v,
          abs_nonneg (radialDeriv (radialDeriv F) v)]
    have hb_u := hbound_w (jet1 (u n) t) (by nlinarith [sq_nonneg ‖jet1 (u n) t‖])
    have hb_u1 := hbound_w (jet1 (u₁ n) t) (hj1.trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _)))
    have hb_u2 := hbound_w (jet1 (u₂ n) t) (hj2.trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _)))
    have halg : 3 * (4 * C * (Bj ^ q₁ + Bj ^ q₂) * (Cj / M₁c) *
        rhoDensity a b c a₂ b₂ c₂ ω (u n) t) = C_KN * rhoDensity a b c a₂ b₂ c₂ ω (u n) t := by
      simp only [C_KN]; ring
    refine ⟨?_, ?_⟩
    · linarith [abs_sub (F (jet1 (u n) t)) (F (jet1 (u₁ n) t) + F (jet1 (u₂ n) t)),
        abs_add_le (F (jet1 (u₁ n) t)) (F (jet1 (u₂ n) t)),
        abs_nonneg (radialDeriv F (jet1 (u n) t)), abs_nonneg (radialDeriv F (jet1 (u₁ n) t)),
        abs_nonneg (radialDeriv F (jet1 (u₂ n) t))]
    · linarith [abs_sub (radialDeriv F (jet1 (u n) t))
          (radialDeriv F (jet1 (u₁ n) t) + radialDeriv F (jet1 (u₂ n) t)),
        abs_add_le (radialDeriv F (jet1 (u₁ n) t)) (radialDeriv F (jet1 (u₂ n) t)),
        abs_nonneg (F (jet1 (u n) t)), abs_nonneg (F (jet1 (u₁ n) t)),
        abs_nonneg (F (jet1 (u₂ n) t))]
  have hK_lim : Tendsto (fun n ↦ K F (u n) - (K F (u₁ n) + K F (u₂ n))) atTop (𝓝 0) :=
    (tendsto_potential_splitting hφ hφ_supp hφ_one hR_pos hR_ge_one hann hF0
      (integrable_F_jet1 hF hp hFa hq₁ hq₁₂ hC hFb hF0)
      (fun n hRn ↦ (hKN_ae n hRn).mono fun _ h ↦ h.1)).congr fun _ ↦ by
        simp only [K_def, u₁, u₂]
  have hN_lim : Tendsto (fun n ↦ N F (u n) - (N F (u₁ n) + N F (u₂ n))) atTop (𝓝 0) :=
    (tendsto_potential_splitting hφ hφ_supp hφ_one hR_pos hR_ge_one hann (radialDeriv_zero F)
      (integrable_radialDeriv_jet1 hF hp hFa hq₁ hq₁₂ hC hFb)
      (fun n hRn ↦ (hKN_ae n hRn).mono fun _ h ↦ h.2)).congr fun _ ↦ by
        simp only [N_def, u₁, u₂]
  have hJ_lim : Tendsto (fun n ↦ Jω a b c a₂ b₂ c₂ ω F (u n) -
      (Jω a b c a₂ b₂ c₂ ω F (u₁ n) + Jω a b c a₂ b₂ c₂ ω F (u₂ n))) atTop (𝓝 0) := by
    have hcomb := (hI_lim.const_mul (1 / 2 : ℝ)).sub hK_lim
    simp only [mul_zero, sub_zero] at hcomb
    exact hcomb.congr fun n ↦ by rw [Jω_def, Jω_def, Jω_def]; ring
  have hP_lim : Tendsto (fun n ↦ Pω a b c a₂ b₂ c₂ ω F (u n) -
      (Pω a b c a₂ b₂ c₂ ω F (u₁ n) + Pω a b c a₂ b₂ c₂ ω F (u₂ n))) atTop (𝓝 0) := by
    have hcomb := hI_lim.sub hN_lim
    simp only [sub_zero] at hcomb
    exact hcomb.congr fun n ↦ by rw [Pω_def, Pω_def, Pω_def]; ring
  exact ⟨hI_lim, hK_lim, hJ_lim, hP_lim, hN_lim⟩

/-! ### Section 3: Annulus Estimate and Lemma 2.9 — Exclusion of Dichotomy -/

private lemma compl_closedBall_ae_eq_compl_ball (x₀ r : ℝ) :
    ((closedBall x₀ r)ᶜ : Set ℝ) =ᵐ[volume] ((ball x₀ r)ᶜ : Set ℝ) := by
  have hnull : volume (closedBall x₀ r \ ball x₀ r) = 0 := by
    refine measure_mono_null (t := ({x₀ - r, x₀ + r} : Set ℝ)) (fun t ht ↦ ?_)
      ((Set.toFinite _).measure_zero volume)
    have h1 : |t - x₀| ≤ r := by simpa only [mem_closedBall, Real.dist_eq] using ht.1
    have h2 : ¬ |t - x₀| < r := by simpa only [mem_ball, Real.dist_eq] using ht.2
    have heq : |t - x₀| = r := le_antisymm h1 (not_lt.mp h2)
    rcases (abs_eq (by linarith [abs_nonneg (t - x₀)] : 0 ≤ r)).mp heq with hpos | hneg
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (by linarith))
    · exact Set.mem_insert_iff.mpr (Or.inl (by linarith))
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · rw [Set.sdiff_eq_empty.mpr (Set.compl_subset_compl.mpr ball_subset_closedBall), measure_empty]
  · refine measure_mono_null (s := (ball x₀ r)ᶜ \ (closedBall x₀ r)ᶜ) ?_ hnull
    intro t ht
    exact ⟨not_not.mp ht.2, ht.1⟩

/-- **Annulus energy estimate** (lines 678–695): for `R < S` and `0 < S`, the energy of `w` in the
annulus `closedBall x₀ (2 * S) \ ball x₀ S` is bounded by
`(I_ω(w) - L) + |θ - (ν₁ univ).toReal| + |(L - θ) - (ν₂ univ).toReal|`. -/
private lemma annulus_integral_rhoDensity_le
    {a b c a₂ b₂ c₂ ω : ℝ} (hb : 0 < b) (hb₂ : 0 < b₂)
    (hω : |ω| < omegaMax a b c a₂ b₂ c₂) (w : EnergySpace)
    {x₀ R S L θ : ℝ} (hRS : R < S) (hS : 0 < S) :
    let ν₁ : Measure ℝ := (energyMeasure a b c a₂ b₂ c₂ ω w).restrict (closedBall x₀ R)
    let ν₂ : Measure ℝ := (energyMeasure a b c a₂ b₂ c₂ ω w).restrict (ball x₀ (2 * S))ᶜ
    ∫ t in closedBall x₀ (2 * S) \ ball x₀ S, rhoDensity a b c a₂ b₂ c₂ ω w t ≤
      (Iω a b c a₂ b₂ c₂ ω w - L) + |θ - (ν₁ univ).toReal| + |(L - θ) - (ν₂ univ).toReal| := by
  intro ν₁ ν₂
  have hρ := integrable_rhoDensity a b c a₂ b₂ c₂ ω w
  have hsub1 : ball x₀ S ⊆ closedBall x₀ (2 * S) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hsplit1 : (∫ t in ball x₀ S, rhoDensity a b c a₂ b₂ c₂ ω w t) +
      ∫ t in closedBall x₀ (2 * S) \ ball x₀ S, rhoDensity a b c a₂ b₂ c₂ ω w t =
      ∫ t in closedBall x₀ (2 * S), rhoDensity a b c a₂ b₂ c₂ ω w t := by
    rw [← setIntegral_union disjoint_sdiff_self_right
      (isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet)
      hρ.integrableOn hρ.integrableOn, Set.union_sdiff_cancel hsub1]
  have hsplit2 : (∫ t in closedBall x₀ (2 * S), rhoDensity a b c a₂ b₂ c₂ ω w t) +
      ∫ t in (closedBall x₀ (2 * S))ᶜ, rhoDensity a b c a₂ b₂ c₂ ω w t =
      Iω a b c a₂ b₂ c₂ ω w := by
    rw [← setIntegral_union disjoint_compl_right isClosed_closedBall.measurableSet.compl
      hρ.integrableOn hρ.integrableOn, Set.union_compl_self, Measure.restrict_univ,
      Iω_eq_integral_rhoDensity]
  have hν₁_le : (ν₁ univ).toReal ≤ ∫ t in ball x₀ S, rhoDensity a b c a₂ b₂ c₂ ω w t := by
    simp only [ν₁, Measure.restrict_apply_univ]
    rw [energyMeasure_apply_toReal hb hb₂ hω w isClosed_closedBall.measurableSet]
    exact setIntegral_mono_set hρ.integrableOn
      (Eventually.of_forall fun t ↦ rhoDensity_nonneg hb hb₂ hω w t)
      (Eventually.of_forall (closedBall_subset_ball hRS))
  have hν₂_eq : (ν₂ univ).toReal =
      ∫ t in (closedBall x₀ (2 * S))ᶜ, rhoDensity a b c a₂ b₂ c₂ ω w t := by
    simp only [ν₂, Measure.restrict_apply_univ]
    rw [energyMeasure_apply_toReal hb hb₂ hω w isOpen_ball.measurableSet.compl]
    exact (setIntegral_congr_set (compl_closedBall_ae_eq_compl_ball x₀ (2 * S))).symm
  linarith [le_abs_self (θ - (ν₁ univ).toReal), le_abs_self ((L - θ) - (ν₂ univ).toReal)]

private lemma contradiction_of_sum_tendsto_and_lower_bounds
    {a b d e : ℕ → ℝ} {S c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hsum : Tendsto (fun m ↦ a m + b m) atTop (𝓝 S))
    (hb : ∀ m, c * d m ≤ b m) (hd : Tendsto d atTop (𝓝 D))
    (he : Tendsto e atTop (𝓝 0)) (ha : ∀ᶠ m in atTop, S - e m ≤ a m) : False := by
  have hlim_lo : Tendsto (fun m ↦ S - e m + c * d m) atTop (𝓝 (S + c * D)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := S)).sub he).add (hd.const_mul c)
  have hle : S + c * D ≤ S :=
    le_of_tendsto_of_tendsto hlim_lo hsum (ha.mono fun m hm ↦ by linarith [hb m])
  linarith [mul_pos hc hD]

private lemma eventually_lt_of_limsup_lt_real {f : ℕ → ℝ} {γ a : ℝ}
    (hlim : limsup f atTop ≤ γ) (hγa : γ < a) (hbdd : ∃ B : ℝ, ∀ k, f k ≤ B) :
    ∀ᶠ k in atTop, f k < a := by
  by_contra hnot
  have hfreq : ∃ᶠ k in atTop, a ≤ f k := by
    simpa only [Filter.not_eventually, not_lt] using hnot
  obtain ⟨B, hB⟩ := hbdd
  exact (hlim.trans_lt hγa).not_ge (le_limsup_of_frequently_le hfreq (isBoundedUnder_of ⟨B, hB⟩))

/-- **Lemma 2.9 (`\label{n-d}`, lines 710–761)**: the dichotomy alternative of Lions's
concentration-compactness trichotomy cannot occur along a minimizing sequence for `S(ω)`. -/
theorem lemma_2_9_no_dichotomy
    {a b c a₂ b₂ c₂ ω : ℝ} {F : R4 → ℝ} {p q₁ q₂ C : ℝ}
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    {u : ℕ → EnergySpace} (hmin : IsMinimizingSeq a b c a₂ b₂ c₂ ω F u)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {L : ℝ} (hLpos : 0 < L)
    (hL : Tendsto (fun k ↦ Iω a b c a₂ b₂ c₂ ω (u (φ k))) atTop (𝓝 L)) :
    ¬ (∃ θ ∈ Ioo 0 L, ∀ γ > 0, ∃ R > 0, ∃ x : ℕ → ℝ, ∀ R' > R,
      let ν₁ : ℕ → Measure ℝ :=
        fun k ↦ (energyMeasure a b c a₂ b₂ c₂ ω (u (φ k))).restrict (closedBall (x k) R)
      let ν₂ : ℕ → Measure ℝ :=
        fun k ↦ (energyMeasure a b c a₂ b₂ c₂ ω (u (φ k))).restrict (ball (x k) R')ᶜ
      (∀ k, ν₁ k + ν₂ k ≤ energyMeasure a b c a₂ b₂ c₂ ω (u (φ k))) ∧
      limsup (fun k ↦ |θ - (ν₁ k univ).toReal| + |(L - θ) - (ν₂ k univ).toReal|) atTop ≤ γ) := by
  rintro ⟨θ, ⟨hθ_pos, hθ_lt⟩, hdich⟩
  obtain ⟨⟨M_I, _, hI_bdd⟩, ⟨M', _, hu_bdd⟩⟩ :=
    lemma_2_6_bdd_Iω hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hmin
  obtain ⟨hu_mem, hJ_lim⟩ := (isMinimizingSeq_def _ _ _ _ _ _ _ _ _).mp hmin
  choose R_raw _ x_raw hspec using fun j : ℕ ↦
    hdich (L / ((j : ℝ) + 2)) (div_pos hLpos (by positivity))
  let S : ℕ → ℝ := fun j ↦ max (R_raw j + 1) ((j : ℝ) + 1)
  have hS_pos : ∀ j, 0 < S j := fun j ↦
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (j : ℝ) + 1) (le_max_right _ _)
  have hR_lt_S : ∀ j, R_raw j < S j := fun j ↦
    lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hS_top : Tendsto S atTop atTop :=
    tendsto_atTop_mono (fun j ↦ le_max_right (R_raw j + 1) ((j : ℝ) + 1))
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hK₀_ex : ∀ j : ℕ, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      |θ - ((energyMeasure a b c a₂ b₂ c₂ ω (u (φ k))).restrict
          (closedBall (x_raw j k) (R_raw j)) univ).toReal| +
        |(L - θ) - ((energyMeasure a b c a₂ b₂ c₂ ω (u (φ k))).restrict
          (ball (x_raw j k) (2 * S j))ᶜ univ).toReal| < L / ((j : ℝ) + 1) := fun j ↦ by
    have hls := (hspec j (2 * S j) (by linarith [hR_lt_S j, hS_pos j])).2
    have hlt : L / ((j : ℝ) + 2) < L / ((j : ℝ) + 1) :=
      div_lt_div_of_pos_left hLpos (by positivity) (by linarith)
    refine eventually_atTop.mp (eventually_lt_of_limsup_lt_real hls hlt ⟨L + 2 * M_I, fun k ↦ ?_⟩)
    have _ : IsFiniteMeasure (energyMeasure a b c a₂ b₂ c₂ ω (u (φ k))) :=
      isFiniteMeasure_energyMeasure a b c a₂ b₂ c₂ ω (u (φ k))
    have hle_MI : ∀ s : Set ℝ,
        ((energyMeasure a b c a₂ b₂ c₂ ω (u (φ k))).restrict s univ).toReal ≤ M_I := fun s ↦ by
      rw [Measure.restrict_apply_univ]
      exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))).trans
        ((energyMeasure_univ_toReal hb hb₂ hω _).le.trans (hI_bdd (φ k)))
    have h1 : |θ - ((energyMeasure a b c a₂ b₂ c₂ ω (u (φ k))).restrict
        (closedBall (x_raw j k) (R_raw j)) univ).toReal| ≤ θ + M_I := by
      have hab := abs_sub θ ((energyMeasure a b c a₂ b₂ c₂ ω (u (φ k))).restrict
        (closedBall (x_raw j k) (R_raw j)) univ).toReal
      rw [abs_of_pos hθ_pos, abs_of_nonneg ENNReal.toReal_nonneg] at hab
      linarith [hle_MI (closedBall (x_raw j k) (R_raw j))]
    have h2 : |(L - θ) - ((energyMeasure a b c a₂ b₂ c₂ ω (u (φ k))).restrict
        (ball (x_raw j k) (2 * S j))ᶜ univ).toReal| ≤ (L - θ) + M_I := by
      have hab := abs_sub (L - θ) ((energyMeasure a b c a₂ b₂ c₂ ω (u (φ k))).restrict
        (ball (x_raw j k) (2 * S j))ᶜ univ).toReal
      rw [abs_of_pos (sub_pos.mpr hθ_lt), abs_of_nonneg ENNReal.toReal_nonneg] at hab
      linarith [hle_MI (ball (x_raw j k) (2 * S j))ᶜ]
    linarith
  choose K₀ hK₀ using hK₀_ex
  let ψ : ℕ → ℕ := Nat.rec (K₀ 0) fun j prev ↦ max (prev + 1) (K₀ (j + 1))
  have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun j ↦
    lt_of_lt_of_le (Nat.lt_succ_self (ψ j)) (le_max_left _ _)
  have hψ_ge : ∀ j, K₀ j ≤ ψ j := fun j ↦ by
    cases j with | zero => exact le_rfl | succ j => exact le_max_right _ _
  let w : ℕ → EnergySpace := fun j ↦ u (φ (ψ j))
  let y : ℕ → ℝ := fun j ↦ x_raw j (ψ j)
  have herr_j : ∀ j : ℕ, |θ - ((energyMeasure a b c a₂ b₂ c₂ ω (w j)).restrict
        (closedBall (y j) (R_raw j)) univ).toReal| +
      |(L - θ) - ((energyMeasure a b c a₂ b₂ c₂ ω (w j)).restrict
        (ball (y j) (2 * S j))ᶜ univ).toReal| < L / ((j : ℝ) + 1) :=
    fun j ↦ hK₀ j (ψ j) (hψ_ge j)
  have hLdiv_zero : Tendsto (fun j : ℕ ↦ L / ((j : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul L
  have hIw_lim : Tendsto (fun j ↦ Iω a b c a₂ b₂ c₂ ω (w j)) atTop (𝓝 L) :=
    hL.comp hψ_strict.tendsto_atTop
  have hJw_lim : Tendsto (fun j ↦ Jω a b c a₂ b₂ c₂ ω F (w j)) atTop
      (𝓝 (Sω a b c a₂ b₂ c₂ ω F)) := hJ_lim.comp (hφ.comp hψ_strict).tendsto_atTop
  have hann : Tendsto (fun j ↦ ∫ t in closedBall (y j) (2 * S j) \ ball (y j) (S j),
      rhoDensity a b c a₂ b₂ c₂ ω (w j) t) atTop (𝓝 0) := by
    refine squeeze_zero
      (g := fun j : ℕ ↦ |Iω a b c a₂ b₂ c₂ ω (w j) - L| + L / ((j : ℝ) + 1))
      (fun j ↦ setIntegral_nonneg
        (isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet)
        fun t _ ↦ rhoDensity_nonneg hb hb₂ hω (w j) t)
      (fun j ↦ by
        linarith [annulus_integral_rhoDensity_le hb hb₂ hω (w j) (x₀ := y j)
          (L := L) (θ := θ) (hR_lt_S j) (hS_pos j),
          le_abs_self (Iω a b c a₂ b₂ c₂ ω (w j) - L), herr_j j]) ?_
    have h1 : Tendsto (fun j ↦ |Iω a b c a₂ b₂ c₂ ω (w j) - L|) atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hIw_lim
    simpa only [add_zero] using h1.add hLdiv_zero
  obtain ⟨η, hη, hη_supp, hη_one, _⟩ := exists_dichotomy_cutoff
  let u₁ : ℕ → EnergySpace := fun j ↦
    mulCutoffEnergy (contDiff_scaledCutoff hη (hS_pos j) (y j))
      (hasCompactSupport_scaledCutoff hη_supp (hS_pos j) (y j)) (w j)
  let u₂ : ℕ → EnergySpace := fun j ↦
    mulOneSubCutoffEnergy (contDiff_scaledCutoff hη (hS_pos j) (y j))
      (hasCompactSupport_scaledCutoff hη_supp (hS_pos j) (y j)) (w j)
  obtain ⟨hsp_I, _, hsp_J, hsp_P, _⟩ :=
    lemma_2_8_splitting hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb
      hη hη_supp hη_one ⟨M', fun j ↦ hu_bdd (φ (ψ j))⟩ hS_pos hS_top hann
  have hIu₁_ge : ∀ j : ℕ, θ - L / ((j : ℝ) + 1) ≤ Iω a b c a₂ b₂ c₂ ω (u₁ j) := fun j ↦ by
    have hset_le : ∫ t in ball (y j) (S j), rhoDensity a b c a₂ b₂ c₂ ω (u₁ j) t ≤
        Iω a b c a₂ b₂ c₂ ω (u₁ j) := by
      rw [Iω_eq_integral_rhoDensity]
      exact setIntegral_le_integral (integrable_rhoDensity a b c a₂ b₂ c₂ ω (u₁ j))
        (Eventually.of_forall fun t ↦ rhoDensity_nonneg hb hb₂ hω _ t)
    have hset_eq : ∫ t in ball (y j) (S j), rhoDensity a b c a₂ b₂ c₂ ω (u₁ j) t =
        ∫ t in ball (y j) (S j), rhoDensity a b c a₂ b₂ c₂ ω (w j) t := by
      refine setIntegral_congr_ae isOpen_ball.measurableSet ?_
      filter_upwards [densities_mulCutoffEnergy_ae_of_eq_one
        (contDiff_scaledCutoff hη (hS_pos j) (y j))
        (hasCompactSupport_scaledCutoff hη_supp (hS_pos j) (y j)) a b c a₂ b₂ c₂ ω (w j)]
        with t h1 ht
      obtain ⟨e0, e1, e2⟩ := scaledCutoff_eq_one_on_ball hη_one (hS_pos j) (y j) ht
      exact (h1 e0 e1 e2).2.2.1
    have hcb_le : ((energyMeasure a b c a₂ b₂ c₂ ω (w j)).restrict
        (closedBall (y j) (R_raw j)) univ).toReal ≤
        ∫ t in ball (y j) (S j), rhoDensity a b c a₂ b₂ c₂ ω (w j) t := by
      rw [Measure.restrict_apply_univ,
        energyMeasure_apply_toReal hb hb₂ hω (w j) isClosed_closedBall.measurableSet]
      exact setIntegral_mono_set (integrable_rhoDensity a b c a₂ b₂ c₂ ω (w j)).integrableOn
        (Eventually.of_forall fun t ↦ rhoDensity_nonneg hb hb₂ hω _ t)
        (Eventually.of_forall (closedBall_subset_ball (hR_lt_S j)))
    linarith [herr_j j, le_abs_self (θ - ((energyMeasure a b c a₂ b₂ c₂ ω (w j)).restrict
        (closedBall (y j) (R_raw j)) univ).toReal),
      abs_nonneg ((L - θ) - ((energyMeasure a b c a₂ b₂ c₂ ω (w j)).restrict
        (ball (y j) (2 * S j))ᶜ univ).toReal)]
  have hIu₂_ge : ∀ j : ℕ, (L - θ) - L / ((j : ℝ) + 1) ≤ Iω a b c a₂ b₂ c₂ ω (u₂ j) := fun j ↦ by
    have hset_le : ∫ t in (closedBall (y j) (2 * S j))ᶜ, rhoDensity a b c a₂ b₂ c₂ ω (u₂ j) t ≤
        Iω a b c a₂ b₂ c₂ ω (u₂ j) := by
      rw [Iω_eq_integral_rhoDensity]
      exact setIntegral_le_integral (integrable_rhoDensity a b c a₂ b₂ c₂ ω (u₂ j))
        (Eventually.of_forall fun t ↦ rhoDensity_nonneg hb hb₂ hω _ t)
    have hset_eq : ∫ t in (closedBall (y j) (2 * S j))ᶜ, rhoDensity a b c a₂ b₂ c₂ ω (u₂ j) t =
        ∫ t in (closedBall (y j) (2 * S j))ᶜ, rhoDensity a b c a₂ b₂ c₂ ω (w j) t := by
      refine setIntegral_congr_ae isClosed_closedBall.measurableSet.compl ?_
      filter_upwards [densities_mulCutoffEnergy_ae_of_eq_zero
        (contDiff_scaledCutoff hη (hS_pos j) (y j))
        (hasCompactSupport_scaledCutoff hη_supp (hS_pos j) (y j)) a b c a₂ b₂ c₂ ω (w j)]
        with t h0 ht
      obtain ⟨e0, e1, e2⟩ :=
        scaledCutoff_eq_zero_of_notMem_closedBall hη_supp (hS_pos j) (y j) ht
      exact (h0 e0 e1 e2).2.2.2
    have hν₂_eq : ((energyMeasure a b c a₂ b₂ c₂ ω (w j)).restrict
        (ball (y j) (2 * S j))ᶜ univ).toReal =
        ∫ t in (closedBall (y j) (2 * S j))ᶜ, rhoDensity a b c a₂ b₂ c₂ ω (w j) t := by
      rw [Measure.restrict_apply_univ,
        energyMeasure_apply_toReal hb hb₂ hω (w j) isOpen_ball.measurableSet.compl]
      exact (setIntegral_congr_set (compl_closedBall_ae_eq_compl_ball (y j) (2 * S j))).symm
    linarith [herr_j j, le_abs_self ((L - θ) - ((energyMeasure a b c a₂ b₂ c₂ ω (w j)).restrict
        (ball (y j) (2 * S j))ᶜ univ).toReal),
      abs_nonneg (θ - ((energyMeasure a b c a₂ b₂ c₂ ω (w j)).restrict
        (closedBall (y j) (R_raw j)) univ).toReal)]
  have hIsum_lim : Tendsto (fun j ↦ Iω a b c a₂ b₂ c₂ ω (u₁ j) + Iω a b c a₂ b₂ c₂ ω (u₂ j))
      atTop (𝓝 L) := by
    have h := hIw_lim.sub hsp_I
    rw [sub_zero] at h
    exact h.congr fun j ↦ by dsimp only [w, u₁, u₂]; ring
  obtain ⟨B_I, hB_I⟩ :=
    isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hIsum_lim)
  have hIu₁_mem : ∀ j, Iω a b c a₂ b₂ c₂ ω (u₁ j) ∈ Icc 0 B_I := fun j ↦ by
    have hle := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hB_I _ (mem_range_self j))
    exact ⟨(lemma_2_3_i hb hb₂ hω (u₁ j)).1, by linarith [(lemma_2_3_i hb hb₂ hω (u₂ j)).1]⟩
  set M₁c := coercivityConstM1 a b c a₂ b₂ c₂ ω
  have hM₁c : 0 < M₁c := coercivityConstM1_pos hb hb₂ hω
  set B_u : ℝ := Real.sqrt (B_I / M₁c)
  have hu₁_norm : ∀ j, ‖u₁ j‖ ≤ B_u := fun j ↦ Real.sqrt_sq (norm_nonneg (u₁ j)) ▸
    Real.sqrt_le_sqrt ((le_div_iff₀' hM₁c).mpr
      ((lemma_2_3_i hb hb₂ hω (u₁ j)).2.1.trans (hIu₁_mem j).2))
  obtain ⟨C', hC'_pos, hvii⟩ := lemma_2_1_vii hF hp hFa hq₁ hq₁₂ hC hFb hF0
  set B_P : ℝ := B_I + C' * (B_u ^ (q₁ + 2) + B_u ^ (q₂ + 2))
  have hPu₁_mem : ∀ j, Pω a b c a₂ b₂ c₂ ω F (u₁ j) ∈ Icc (-B_P) B_P := fun j ↦ by
    have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq₁₂
    have hNle : |N F (u₁ j)| ≤ C' * (B_u ^ (q₁ + 2) + B_u ^ (q₂ + 2)) :=
      (by linarith [hvii (u₁ j), abs_nonneg (K F (u₁ j)),
        abs_nonneg (fderiv ℝ (N F) (u₁ j) (u₁ j))] : _ ≤ _).trans
        (mul_le_mul_of_nonneg_left (add_le_add
          (Real.rpow_le_rpow (norm_nonneg _) (hu₁_norm j) (by linarith))
          (Real.rpow_le_rpow (norm_nonneg _) (hu₁_norm j) (by linarith))) hC'_pos.le)
    refine abs_le.mp ?_
    rw [Pω_def]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (hIu₁_mem j).1]; linarith [(hIu₁_mem j).2]
  obtain ⟨L₁, _, σ₁, hσ₁, hL₁_lim⟩ := isCompact_Icc.tendsto_subseq hIu₁_mem
  obtain ⟨lam₁, _, σ₂, hσ₂, hlam₁_lim⟩ :=
    isCompact_Icc.tendsto_subseq (fun m ↦ hPu₁_mem (σ₁ m))
  let τ : ℕ → ℕ := σ₁ ∘ σ₂
  have hτ : StrictMono τ := hσ₁.comp hσ₂
  let v₁ : ℕ → EnergySpace := fun m ↦ u₁ (τ m)
  let v₂ : ℕ → EnergySpace := fun m ↦ u₂ (τ m)
  let v : ℕ → EnergySpace := fun m ↦ w (τ m)
  have hvI₁ : Tendsto (fun m ↦ Iω a b c a₂ b₂ c₂ ω (v₁ m)) atTop (𝓝 L₁) :=
    hL₁_lim.comp hσ₂.tendsto_atTop
  have hvIsum : Tendsto (fun m ↦ Iω a b c a₂ b₂ c₂ ω (v₁ m) + Iω a b c a₂ b₂ c₂ ω (v₂ m))
      atTop (𝓝 L) := hIsum_lim.comp hτ.tendsto_atTop
  set L₂ : ℝ := L - L₁
  have hvI₂ : Tendsto (fun m ↦ Iω a b c a₂ b₂ c₂ ω (v₂ m)) atTop (𝓝 L₂) := by
    simpa only [add_sub_cancel_left] using hvIsum.sub hvI₁
  have hL₁_pos : 0 < L₁ := by
    have hlo : Tendsto (fun m ↦ θ - L / ((τ m : ℝ) + 1)) atTop (𝓝 θ) := by
      simpa only [Function.comp_apply, sub_zero] using
        (tendsto_const_nhds (x := θ)).sub (hLdiv_zero.comp hτ.tendsto_atTop)
    exact lt_of_lt_of_le hθ_pos (le_of_tendsto_of_tendsto' hlo hvI₁ fun m ↦ hIu₁_ge (τ m))
  have hL₂_pos : 0 < L₂ := by
    have hlo : Tendsto (fun m ↦ (L - θ) - L / ((τ m : ℝ) + 1)) atTop (𝓝 (L - θ)) := by
      simpa only [Function.comp_apply, sub_zero] using
        (tendsto_const_nhds (x := L - θ)).sub (hLdiv_zero.comp hτ.tendsto_atTop)
    exact lt_of_lt_of_le (sub_pos.mpr hθ_lt)
      (le_of_tendsto_of_tendsto' hlo hvI₂ fun m ↦ hIu₂_ge (τ m))
  have hvP₁ : Tendsto (fun m ↦ Pω a b c a₂ b₂ c₂ ω F (v₁ m)) atTop (𝓝 lam₁) := hlam₁_lim
  have hvP_zero : ∀ m, Pω a b c a₂ b₂ c₂ ω F (v m) = 0 := fun m ↦
    (mem_constraintManifold_iff _ _ _ _ _ _ _ _ _).mp (hu_mem (φ (ψ (τ m)))).1
  have hvP₂ : Tendsto (fun m ↦ Pω a b c a₂ b₂ c₂ ω F (v₂ m)) atTop (𝓝 (-lam₁)) := by
    have hvPsum : Tendsto (fun m ↦ Pω a b c a₂ b₂ c₂ ω F (v₁ m) + Pω a b c a₂ b₂ c₂ ω F (v₂ m))
        atTop (𝓝 0) := by
      have h := (hsp_P.comp hτ.tendsto_atTop).neg
      simp only [neg_zero] at h
      exact h.congr fun m ↦ by dsimp only [Function.comp_apply, v₁, v₂]; rw [hvP_zero m]; ring
    simpa only [zero_sub, add_sub_cancel_left] using hvPsum.sub hvP₁
  have hvJp_sum : Tendsto (fun m ↦ Jωp a b c a₂ b₂ c₂ ω F p (v₁ m) +
      Jωp a b c a₂ b₂ c₂ ω F p (v₂ m)) atTop (𝓝 (Sω a b c a₂ b₂ c₂ ω F)) := by
    have hsp_Jp : Tendsto (fun m ↦ Jωp a b c a₂ b₂ c₂ ω F p (v m) -
        (Jωp a b c a₂ b₂ c₂ ω F p (v₁ m) + Jωp a b c a₂ b₂ c₂ ω F p (v₂ m))) atTop (𝓝 0) := by
      have h := (hsp_J.comp hτ.tendsto_atTop).sub
        ((hsp_P.comp hτ.tendsto_atTop).const_mul (1 / (p + 2)))
      simp only [mul_zero, sub_zero] at h
      exact h.congr fun m ↦ by
        dsimp only [Function.comp_apply, v, v₁, v₂]; rw [Jωp_def, Jωp_def, Jωp_def]; ring
    have hvJp : Tendsto (fun m ↦ Jωp a b c a₂ b₂ c₂ ω F p (v m)) atTop
        (𝓝 (Sω a b c a₂ b₂ c₂ ω F)) :=
      (hJw_lim.comp hτ.tendsto_atTop).congr fun m ↦ (Jωp_eq_Jω_of_Pω_eq_zero (hvP_zero m)).symm
    simpa only [sub_zero, sub_sub_cancel] using hvJp.sub hsp_Jp
  have hv₁_ne : ∀ᶠ m in atTop, v₁ m ≠ 0 :=
    (hvI₁.eventually (Ioi_mem_nhds hL₁_pos)).mono fun _ hm h0 ↦ by
      rw [h0, Iω_zero] at hm; linarith
  have hv₂_ne : ∀ᶠ m in atTop, v₂ m ≠ 0 :=
    (hvI₂.eventually (Ioi_mem_nhds hL₂_pos)).mono fun _ hm h0 ↦ by
      rw [h0, Iω_zero] at hm; linarith
  have hcp : 0 < p / (2 * (p + 2)) := by positivity
  rcases lt_trichotomy lam₁ 0 with hlam_neg | rfl | hlam_pos
  · refine contradiction_of_sum_tendsto_and_lower_bounds hcp hL₂_pos hvJp_sum
      (fun m ↦ Jωp_ge_mul_Iω hF hF0 hp hFa hq₁ hq₁₂ hC hFb a b c a₂ b₂ c₂ ω (v₂ m))
      hvI₂ tendsto_const_nhds ?_
    filter_upwards [hv₁_ne, hvP₁.eventually (Iio_mem_nhds hlam_neg)] with m hne hPm
    rw [sub_zero]
    exact Sω_le_Jωp_of_Pω_le_zero hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hne hPm.le
  · by_cases hfreq : ∃ᶠ m in atTop, Pω a b c a₂ b₂ c₂ ω F (v₁ m) ≤ 0
    · obtain ⟨ρ, hρ, hρ_le⟩ := Filter.extraction_of_frequently_atTop hfreq
      refine contradiction_of_sum_tendsto_and_lower_bounds hcp hL₂_pos
        (hvJp_sum.comp hρ.tendsto_atTop)
        (fun k ↦ Jωp_ge_mul_Iω hF hF0 hp hFa hq₁ hq₁₂ hC hFb a b c a₂ b₂ c₂ ω (v₂ (ρ k)))
        (hvI₂.comp hρ.tendsto_atTop) tendsto_const_nhds ?_
      filter_upwards [hρ.tendsto_atTop.eventually hv₁_ne] with k hne
      rw [sub_zero]
      exact Sω_le_Jωp_of_Pω_le_zero hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hne (hρ_le k)
    · have hP₁_pos : ∀ᶠ m in atTop, 0 < Pω a b c a₂ b₂ c₂ ω F (v₁ m) := by
        simpa only [Filter.not_frequently, not_le] using hfreq
      have hvN₁ : Tendsto (fun m ↦ N F (v₁ m)) atTop (𝓝 L₁) := by
        have h := hvI₁.sub hvP₁; simp only [sub_zero] at h
        exact h.congr fun m ↦ by rw [Pω_def]; ring
      let α : ℕ → ℝ := fun m ↦ (Iω a b c a₂ b₂ c₂ ω (v₁ m) / N F (v₁ m)) ^ (1 / p)
      have hα_lim : Tendsto α atTop (𝓝 1) := by
        have hratio : Tendsto (fun m ↦ Iω a b c a₂ b₂ c₂ ω (v₁ m) / N F (v₁ m)) atTop (𝓝 1) := by
          have h := (hvI₁.div hvN₁ hL₁_pos.ne').congr fun _ ↦ rfl
          rwa [div_self hL₁_pos.ne'] at h
        have hr : ContinuousAt (fun r : ℝ ↦ r ^ (1 / p)) 1 :=
          Real.continuousAt_rpow_const 1 (1 / p) (Or.inl one_ne_zero)
        have hc := (hr.tendsto.comp hratio).congr fun _ ↦ rfl
        rwa [Real.one_rpow] at hc
      have hα_ge : ∀ᶠ m in atTop, 1 ≤ α m := by
        filter_upwards [hP₁_pos, hvN₁.eventually (Ioi_mem_nhds hL₁_pos)] with m hPm hNm
        have hgt : 1 < Iω a b c a₂ b₂ c₂ ω (v₁ m) / N F (v₁ m) := by
          rw [one_lt_div hNm]; rw [Pω_def] at hPm; linarith
        exact Real.one_le_rpow hgt.le (by positivity)
      have hα_le : ∀ᶠ m in atTop, α m ≤ 2 :=
        (hα_lim.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun _ h ↦ h.le
      obtain ⟨C_K, _, hlip_K⟩ := abs_K_smul_sub_le hF hp hFa hq₁ hq₁₂ hC hFb hF0 B_u
      obtain ⟨C_N, _, hlip_N⟩ := abs_N_smul_sub_le hF hp hFa hq₁ hq₁₂ hC hFb B_u
      let e : ℕ → ℝ := fun m ↦
        |Jωp a b c a₂ b₂ c₂ ω F p (α m • v₁ m) - Jωp a b c a₂ b₂ c₂ ω F p (v₁ m)|
      have he_lim : Tendsto e atTop (𝓝 0) := by
        have hdom : Tendsto (fun m ↦ p / (2 * (p + 2)) * B_I * |α m ^ 2 - 1| +
            (1 / (p + 2) * C_N + C_K) * |α m - 1|) atTop (𝓝 0) := by
          have h1 : Tendsto (fun m ↦ |α m ^ 2 - 1|) atTop (𝓝 0) := by
            simpa only [one_pow, Real.norm_eq_abs] using
              tendsto_iff_norm_sub_tendsto_zero.mp (hα_lim.pow 2)
          have h2 : Tendsto (fun m ↦ |α m - 1|) atTop (𝓝 0) := by
            simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hα_lim
          simpa only [mul_zero, add_zero] using
            (h1.const_mul (p / (2 * (p + 2)) * B_I)).add (h2.const_mul (1 / (p + 2) * C_N + C_K))
        refine squeeze_zero_norm' ?_ hdom
        filter_upwards [hα_ge, hα_le] with m h1 h2
        rw [Real.norm_eq_abs, abs_abs]
        have hp2 : (0 : ℝ) < p + 2 := by linarith
        have hsplit : Jωp a b c a₂ b₂ c₂ ω F p (α m • v₁ m) - Jωp a b c a₂ b₂ c₂ ω F p (v₁ m) =
            p / (2 * (p + 2)) * Iω a b c a₂ b₂ c₂ ω (v₁ m) * (α m ^ 2 - 1) +
              (1 / (p + 2)) * (N F (α m • v₁ m) - N F (v₁ m)) -
              (K F (α m • v₁ m) - K F (v₁ m)) := by
          rw [Jωp_eq_split hp2.ne', Jωp_eq_split hp2.ne', Iω_smul]; ring
        rw [hsplit]
        have ht1 : |p / (2 * (p + 2)) * Iω a b c a₂ b₂ c₂ ω (v₁ m) * (α m ^ 2 - 1)| ≤
            p / (2 * (p + 2)) * B_I * |α m ^ 2 - 1| := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg hcp.le (hIu₁_mem (τ m)).1)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hIu₁_mem (τ m)).2 hcp.le) (abs_nonneg _)
        have ht2 : |(1 / (p + 2)) * (N F (α m • v₁ m) - N F (v₁ m))| ≤
            (1 / (p + 2)) * (C_N * |α m - 1|) := by
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hp2)]
          exact mul_le_mul_of_nonneg_left
            (hlip_N (v₁ m) (hu₁_norm (τ m)) (α m) h1 h2) (one_div_pos.mpr hp2).le
        have hK_bd := hlip_K (v₁ m) (hu₁_norm (τ m)) (α m) h1 h2
        refine (abs_sub _ _).trans ?_
        linarith [abs_add_le
          (p / (2 * (p + 2)) * Iω a b c a₂ b₂ c₂ ω (v₁ m) * (α m ^ 2 - 1))
          ((1 / (p + 2)) * (N F (α m • v₁ m) - N F (v₁ m)))]
      refine contradiction_of_sum_tendsto_and_lower_bounds hcp hL₂_pos hvJp_sum
        (fun m ↦ Jωp_ge_mul_Iω hF hF0 hp hFa hq₁ hq₁₂ hC hFb a b c a₂ b₂ c₂ ω (v₂ m))
        hvI₂ he_lim ?_
      filter_upwards [hv₁_ne, hα_ge, hvN₁.eventually (Ioi_mem_nhds hL₁_pos),
        hvI₁.eventually (Ioi_mem_nhds hL₁_pos)] with m hne hα1 hNm hIm
      have hαpos : 0 < α m := lt_of_lt_of_le zero_lt_one hα1
      have hPα : Pω a b c a₂ b₂ c₂ ω F (α m • v₁ m) ≤ 0 := by
        rw [Pω_def, Iω_smul]
        have hNge := lemma_2_1_iv_ge hF hp hFa hq₁ hq₁₂ hC hFb hα1 (v₁ m)
        have hpow : α m ^ (p + 2) = α m ^ 2 * α m ^ p := by
          rw [add_comm, Real.rpow_add hαpos, Real.rpow_two]
        have hαp : α m ^ p = Iω a b c a₂ b₂ c₂ ω (v₁ m) / N F (v₁ m) := by
          dsimp only [α]
          rw [← Real.rpow_mul (div_pos hIm hNm).le, one_div_mul_cancel hp.ne', Real.rpow_one]
        have heq : α m ^ (p + 2) * N F (v₁ m) = α m ^ 2 * Iω a b c a₂ b₂ c₂ ω (v₁ m) := by
          rw [hpow, hαp, mul_assoc, div_mul_cancel₀ _ hNm.ne']
        linarith
      have hSα := Sω_le_Jωp_of_Pω_le_zero hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb
        (smul_ne_zero hαpos.ne' hne) hPα
      have habs := le_abs_self
        (Jωp a b c a₂ b₂ c₂ ω F p (α m • v₁ m) - Jωp a b c a₂ b₂ c₂ ω F p (v₁ m))
      dsimp only [e]; linarith
  · refine contradiction_of_sum_tendsto_and_lower_bounds hcp hL₁_pos
      (hvJp_sum.congr fun m ↦ add_comm _ _)
      (fun m ↦ Jωp_ge_mul_Iω hF hF0 hp hFa hq₁ hq₁₂ hC hFb a b c a₂ b₂ c₂ ω (v₁ m))
      hvI₁ tendsto_const_nhds ?_
    filter_upwards [hv₂_ne, hvP₂.eventually (Iio_mem_nhds (neg_lt_zero.mpr hlam_pos))]
      with m hne hPm
    rw [sub_zero]
    exact Sω_le_Jωp_of_Pω_le_zero hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hne hPm.le

end Papers.arxiv_2502_15106
