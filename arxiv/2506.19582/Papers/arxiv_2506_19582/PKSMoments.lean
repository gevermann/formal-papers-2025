module

/- Source paper attribution (adapted work):
Patrick Maheux and Vittoria Pierfelice,
"Revisiting the Blow-up Criterion and the Maximal Existence Time for Solutions of the
Parabolic-Elliptic Keller-Segel System in 2D-Euclidean Space", arXiv:2506.19582 (v1),
https://arxiv.org/abs/2506.19582 (DOI: https://doi.org/10.1016/j.na.2025.114035).
Copyright (c) 2025–2026 Patrick Maheux and Vittoria Pierfelice.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors is implied. -/

public import Papers.arxiv_2506_19582.PKSModel

import PaperLib.Analysis.ParabolicCauchyRegularity.ClassicalMomentEvolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Moment Differentiation and Conservation Laws for the 2D PKS System

Formalization of Green/divergence integration by parts on `ℝ²` via smooth radial cutoffs, the
general weighted-integral differentiation identity for classical solutions of the two-dimensional
Patlak–Keller–Segel (PKS) equation `∂_t n = Δ n - ∇ · (n ∇(B_α * n))`, conservation of total mass
and center of mass, and time continuity of center of mass and variance, using standard Lean axioms.

## Main declarations

* `IsPKSSolution.hasDerivAt_weighted_integral`: weighted moment differentiation formula
  `(d/dt) ∫ φ(x) n_t(x) dx = ∫ (Δ φ)(x) n_t(x) dx + ∫ ⟨∇ φ(x), n_t(x) (∇ B_α * n_t)(x)⟩ dx` for
  any `C²` test weight `φ` of at most quadratic growth.
* `eq_at_zero_of_hasDerivAt_zero`: constancy on `[0, T)` from continuity on `[0, T)` and zero
  derivative on `(0, T)`.
* `IsPKSSolution.totalMass_eq`, `IsPKSSolution.barycenter_eq`: conservation of total mass
  `M(n_t) = M(n₀)` and center of mass `B₀(n_t) = B₀(n₀)` for `α > 0`.
* `IsPKSSolution.continuousOn_barycenter`, `IsPKSSolution.continuousOn_variance2D`: continuity in
  time of center of mass and variance on `[0, T)` for `α > 0`.

## Source correspondence

* `arXiv:2506.19582v1` (`Vitt-Pat-art2-KS-Nonlinear-Arxiv.tex`):
  - `\label{proofth}` Step 1 (Section 2.2): `IsPKSSolution.hasDerivAt_weighted_integral`,
    `IsPKSSolution.totalMass_eq`, `IsPKSSolution.barycenter_eq`,
    `IsPKSSolution.continuousOn_barycenter`, `IsPKSSolution.continuousOn_variance2D`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19582

open Filter InnerProductSpace MeasureTheory Real Set
open PaperLib.Analysis.ParabolicCauchyRegularity
open scoped Topology

/-! ### Integration by parts on `ℝ²` via smooth cutoffs -/

private lemma green_second_of_hasCompactSupport {u ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, ψ x * Laplacian.laplacian u x = ∫ x, Laplacian.laplacian ψ x * u x := by
  have h1 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
    hu (hψ.of_le one_le_two) hψc
  have h2 : ∫ x, inner ℝ (gradient u x) (gradient ψ x) = -∫ x, Laplacian.laplacian ψ x * u x := by
    let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2))
    have hψ1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
    have hdψ : ∀ i, ContDiff ℝ 1 (fun y ↦ fderiv ℝ ψ y (b i)) :=
      fun i ↦ hψ1.clm_apply contDiff_const
    have hinner : ∀ x, inner ℝ (gradient u x) (gradient ψ x) =
        ∑ i, fderiv ℝ u x (b i) * fderiv ℝ ψ x (b i) := fun x ↦ by
      rw [← b.sum_inner_mul_inner (gradient u x) (gradient ψ x)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_gradient_left, real_inner_comm (gradient ψ x), inner_gradient_left]
    have hΔ : ∀ x, Laplacian.laplacian ψ x =
        ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b i)) x (b i) := fun x ↦
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hψ1.differentiable one_ne_zero x)
    have hint : ∀ i, Integrable
        (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b i)) x (b i) * u x) := fun i ↦
      ((((hdψ i).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hu.continuous).integrable_of_hasCompactSupport
          (((hψc.fderiv_apply (𝕜 := ℝ) (b i)).fderiv_apply (𝕜 := ℝ) (b i)).mul_right)
    have hint' : ∀ i, Integrable (fun x ↦ fderiv ℝ u x (b i) * fderiv ℝ ψ x (b i)) := fun i ↦
      (((hu.continuous_fderiv (by simp)).clm_apply continuous_const).mul
        ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const))
        |>.integrable_of_hasCompactSupport ((hψc.fderiv_apply (𝕜 := ℝ) (b i)).mul_left)
    have hdir : ∀ i, ∫ x, fderiv ℝ u x (b i) * fderiv ℝ ψ x (b i) =
        -∫ x, fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b i)) x (b i) * u x := fun i ↦ by
      have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
        (f := fun y ↦ fderiv ℝ ψ y (b i)) (g := u) (v := b i)
        (hint i)
        (by simpa only [mul_comm] using hint' i)
        ((((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).mul
          hu.continuous).integrable_of_hasCompactSupport
            ((hψc.fderiv_apply (𝕜 := ℝ) (b i)).mul_right))
        (fun x _ ↦ (hdψ i).differentiable one_ne_zero x)
        (fun x _ ↦ hu.differentiable (by simp) x)
      simpa only [mul_comm (fderiv ℝ ψ _ _)] using hibp
    simp_rw [hinner, hΔ, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ ↦ hint' i, integral_finsetSum _ fun i _ ↦ hint i,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hdir i
  linarith

private lemma integral_mul_laplacian_eq {u φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (hu_int : Integrable u)
    (hφ : ContDiff ℝ 2 φ) {A : ℝ} (hA : 0 ≤ A)
    (hφ_bd : ∀ x, |φ x| ≤ A * (1 + ‖x‖ ^ 2) ∧ ‖gradient φ x‖ ≤ A * (1 + ‖x‖) ∧
      |Laplacian.laplacian φ x| ≤ A)
    (hφΔu : Integrable (fun x ↦ φ x * Laplacian.laplacian u x)) :
    ∫ x, φ x * Laplacian.laplacian u x = ∫ x, Laplacian.laplacian φ x * u x := by
  obtain ⟨C₀, hC₀⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := EuclideanSpace ℝ (Fin 2))
  set C : ℝ := max C₀ 0
  have hC : 0 ≤ C := le_max_right C₀ 0
  have hcut : ∀ k : ℕ, ∃ χ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∀ x, ‖x‖ < (k : ℝ) + 1 → χ =ᶠ[𝓝 x] fun _ ↦ 1) ∧
      (∀ x, 2 * ((k : ℝ) + 1) < ‖x‖ → χ =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      (∀ x, ‖fderiv ℝ χ x‖ ≤ C / ((k : ℝ) + 1)) ∧
      (∀ x, ‖Laplacian.laplacian χ x‖ ≤ C / ((k : ℝ) + 1) ^ 2) ∧
      ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun k ↦ by
    obtain ⟨χ, h1, h2, h3, h4, h5, h6, h7⟩ := hC₀ ((k : ℝ) + 1) (by positivity)
    exact ⟨χ, h1, h2, h3, h4, fun x ↦ (h5 x).trans (div_le_div_of_nonneg_right
      (le_max_left C₀ 0) (by positivity)),
      fun x ↦ (h6 x).trans (div_le_div_of_nonneg_right (le_max_left C₀ 0) (by positivity)), h7⟩
  choose χ hχ_cd hχ_cs hχ1 hχ0 hχ_df hχ_lap hχ_rng using hcut
  have hΔφu_int : Integrable (fun x ↦ Laplacian.laplacian φ x * u x) :=
    (hu_int.norm.const_mul A).mono'
      (hφ.continuous_laplacian.aestronglyMeasurable.mul hu_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hφ_bd x).2.2 (abs_nonneg _))
  have hgrad_bd : ∀ k x, ‖2 * inner ℝ (gradient (χ k) x) (gradient φ x) * u x‖ ≤
      6 * C * A * ‖u x‖ := fun k x ↦ by
    by_cases hx : 2 * ((k : ℝ) + 1) < ‖x‖
    · have hg0 : gradient (χ k) x = 0 := by
        rw [(hχ0 k x hx).gradient_eq, gradient_fun_const]
      rw [hg0, inner_zero_left, mul_zero, zero_mul, norm_zero]; positivity
    · push Not at hx
      set R : ℝ := (k : ℝ) + 1
      have hR1 : 1 ≤ R := by dsimp [R]; linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 : |inner ℝ (gradient (χ k) x) (gradient φ x)| ≤ (C / R) * (A * (1 + 2 * R)) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (by rw [TauCeti.norm_gradient_eq_norm_fderiv]; exact hχ_df k x)
            ((hφ_bd x).2.1.trans (mul_le_mul_of_nonneg_left (by linarith) hA))
            (norm_nonneg _) (by positivity))
      have h2 : 2 * ((C / R) * (A * (1 + 2 * R))) ≤ 6 * C * A := by
        have h1R : 1 + 2 * R ≤ 3 * R := by linarith
        have hpos : 0 < R := by linarith
        calc 2 * ((C / R) * (A * (1 + 2 * R)))
            ≤ 2 * ((C / R) * (A * (3 * R))) := by gcongr
          _ = 6 * C * A := by field_simp [hpos.ne']; ring
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num))
        (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  have hlap_bd : ∀ k x, ‖φ x * Laplacian.laplacian (χ k) x * u x‖ ≤
      5 * C * A * ‖u x‖ := fun k x ↦ by
    by_cases hx : 2 * ((k : ℝ) + 1) < ‖x‖
    · have hl0 : Laplacian.laplacian (χ k) x = 0 := by
        rw [(laplacian_congr_nhds (hχ0 k x hx)).eq_of_nhds,
          congr_fun (laplacian_const (c := (0 : ℝ))) x, Pi.zero_apply]
      rw [hl0, mul_zero, zero_mul, norm_zero]; positivity
    · push Not at hx
      set R : ℝ := (k : ℝ) + 1
      have hR1 : 1 ≤ R := by dsimp [R]; linarith
      have hRpos : 0 < R := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |φ x| * |Laplacian.laplacian (χ k) x| ≤ A * (1 + (2 * R) ^ 2) * (C / R ^ 2) :=
        mul_le_mul ((hφ_bd x).1.trans (mul_le_mul_of_nonneg_left
          (by nlinarith [norm_nonneg x]) hA)) (hχ_lap k x) (abs_nonneg _) (by positivity)
      have h2 : A * (1 + (2 * R) ^ 2) * (C / R ^ 2) ≤ 5 * C * A := by
        have hsq : 1 + (2 * R) ^ 2 ≤ 5 * R ^ 2 := by nlinarith
        calc A * (1 + (2 * R) ^ 2) * (C / R ^ 2)
            ≤ A * (5 * R ^ 2) * (C / R ^ 2) := by gcongr
          _ = 5 * C * A := by field_simp [hRpos.ne']
      exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  have hstep : ∀ k : ℕ,
      ∫ x, χ k x * (φ x * Laplacian.laplacian u x) =
        (∫ x, χ k x * (Laplacian.laplacian φ x * u x)) +
        (∫ x, 2 * inner ℝ (gradient (χ k) x) (gradient φ x) * u x) +
        (∫ x, φ x * Laplacian.laplacian (χ k) x * u x) := fun k ↦ by
    have hgreen := green_second_of_hasCompactSupport hu
      (((hχ_cd k).of_le (by simp)).mul hφ) (hχ_cs k).mul_right
    have hleib : ∀ x, Laplacian.laplacian (fun y ↦ χ k y * φ y) x * u x =
        χ k x * (Laplacian.laplacian φ x * u x) +
        2 * inner ℝ (gradient (χ k) x) (gradient φ x) * u x +
        φ x * Laplacian.laplacian (χ k) x * u x := fun x ↦ by
      rw [(((hχ_cd k).of_le (by simp)).contDiffAt).laplacian_fun_mul hφ.contDiffAt]; ring
    have hi1 : Integrable (fun x ↦ χ k x * (Laplacian.laplacian φ x * u x)) :=
      hΔφu_int.bdd_mul (hχ_cd k).continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hχ_rng k x).1]; exact (hχ_rng k x).2)
    have hi2 : Integrable (fun x ↦ 2 * inner ℝ (gradient (χ k) x) (gradient φ x) * u x) :=
      (hu_int.norm.const_mul (6 * C * A)).mono'
        (((continuous_const.mul (((hχ_cd k).continuous_gradient (by simp)).inner
          (hφ.continuous_gradient (by simp)))).aestronglyMeasurable).mul
          hu_int.aestronglyMeasurable)
        (Eventually.of_forall (hgrad_bd k))
    have hi12 : Integrable (fun x ↦ χ k x * (Laplacian.laplacian φ x * u x) +
        2 * inner ℝ (gradient (χ k) x) (gradient φ x) * u x) := hi1.add hi2
    have hi3 : Integrable (fun x ↦ φ x * Laplacian.laplacian (χ k) x * u x) :=
      (hu_int.norm.const_mul (5 * C * A)).mono'
        (((hφ.continuous.mul
          ((hχ_cd k).of_le (by simp)).continuous_laplacian).aestronglyMeasurable).mul
          hu_int.aestronglyMeasurable)
        (Eventually.of_forall (hlap_bd k))
    calc (∫ x, χ k x * (φ x * Laplacian.laplacian u x))
        = ∫ x, (χ k x * φ x) * Laplacian.laplacian u x := by
            simp_rw [mul_assoc]
      _ = ∫ x, Laplacian.laplacian (fun y ↦ χ k y * φ y) x * u x := hgreen
      _ = _ := by
          simp_rw [hleib]
          rw [integral_add hi12 hi3, integral_add hi1 hi2]
  have htend_lhs : Tendsto (fun k : ℕ ↦ ∫ x, χ k x * (φ x * Laplacian.laplacian u x)) atTop
      (𝓝 (∫ x, φ x * Laplacian.laplacian u x)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖φ x * Laplacian.laplacian u x‖)
      (fun k ↦ (hχ_cd k).continuous.aestronglyMeasurable.mul hφΔu.aestronglyMeasurable)
      hφΔu.norm
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hχ_rng k x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ_rng k x).2)
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr
        ⟨⌈‖x‖⌉₊, fun k hk ↦ by
          have hlt : ‖x‖ < (k : ℝ) + 1 := by
            have := Nat.le_ceil ‖x‖
            have : (⌈‖x‖⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
          dsimp only; rw [(hχ1 k x hlt).eq_of_nhds, one_mul]⟩))
  have htend_1 : Tendsto (fun k : ℕ ↦ ∫ x, χ k x * (Laplacian.laplacian φ x * u x)) atTop
      (𝓝 (∫ x, Laplacian.laplacian φ x * u x)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖Laplacian.laplacian φ x * u x‖)
      (fun k ↦ (hχ_cd k).continuous.aestronglyMeasurable.mul hΔφu_int.aestronglyMeasurable)
      hΔφu_int.norm
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hχ_rng k x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ_rng k x).2)
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr
        ⟨⌈‖x‖⌉₊, fun k hk ↦ by
          have hlt : ‖x‖ < (k : ℝ) + 1 := by
            have := Nat.le_ceil ‖x‖
            have : (⌈‖x‖⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
          dsimp only; rw [(hχ1 k x hlt).eq_of_nhds, one_mul]⟩))
  have htend_2 : Tendsto (fun k : ℕ ↦
      ∫ x, 2 * inner ℝ (gradient (χ k) x) (gradient φ x) * u x) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _x : EuclideanSpace ℝ (Fin 2), (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 6 * C * A * ‖u x‖)
      (fun k ↦ ((continuous_const.mul (((hχ_cd k).continuous_gradient (by simp)).inner
        (hφ.continuous_gradient (by simp)))).aestronglyMeasurable).mul hu_int.aestronglyMeasurable)
      (hu_int.norm.const_mul (6 * C * A))
      (fun k ↦ Eventually.of_forall (hgrad_bd k))
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr
        ⟨⌈‖x‖⌉₊, fun k hk ↦ by
          have hlt : ‖x‖ < (k : ℝ) + 1 := by
            have := Nat.le_ceil ‖x‖
            have : (⌈‖x‖⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
          have hg0 : gradient (χ k) x = 0 := by
            rw [(hχ1 k x hlt).gradient_eq, gradient_fun_const]
          simp [hg0]⟩))
  have htend_3 : Tendsto (fun k : ℕ ↦
      ∫ x, φ x * Laplacian.laplacian (χ k) x * u x) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _x : EuclideanSpace ℝ (Fin 2), (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 5 * C * A * ‖u x‖)
      (fun k ↦ (hφ.continuous.mul
        ((hχ_cd k).of_le (by simp)).continuous_laplacian).aestronglyMeasurable.mul
        hu_int.aestronglyMeasurable)
      (hu_int.norm.const_mul (5 * C * A))
      (fun k ↦ Eventually.of_forall (hlap_bd k))
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr
        ⟨⌈‖x‖⌉₊, fun k hk ↦ by
          have hlt : ‖x‖ < (k : ℝ) + 1 := by
            have := Nat.le_ceil ‖x‖
            have : (⌈‖x‖⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
          have hl0 : Laplacian.laplacian (χ k) x = 0 := by
            rw [(laplacian_congr_nhds (hχ1 k x hlt)).eq_of_nhds,
              congr_fun (laplacian_const (c := (1 : ℝ))) x, Pi.zero_apply]
          simp [hl0]⟩))
  have htend_rhs := (htend_1.add htend_2).add htend_3
  rw [add_zero, add_zero] at htend_rhs
  exact tendsto_nhds_unique (htend_lhs.congr hstep) htend_rhs

private lemma integral_mul_pointwiseDiv_eq {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiff ℝ 1 F) (hφ : ContDiff ℝ 1 φ)
    {A : ℝ} (hA : 0 ≤ A) (hφ_le : ∀ x, |φ x| ≤ A * (1 + ‖x‖ ^ 2))
    (hF_dom : Integrable (fun x ↦ (1 + ‖x‖) * ‖F x‖))
    (hdiv_int : Integrable (fun x ↦ φ x * TauCeti.PDE.pointwiseDiv F x))
    (hgrad_int : Integrable (fun x ↦ inner ℝ (gradient φ x) (F x))) :
    ∫ x, φ x * TauCeti.PDE.pointwiseDiv F x = -∫ x, inner ℝ (gradient φ x) (F x) := by
  obtain ⟨C_b, hCb_nn, hgrad_cut⟩ := exists_bound_gradient_radialCutoff 2
  have herr_bd : ∀ k : ℕ, ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖φ x * inner ℝ (gradient (radialCutoff ((k : ℝ) + 1)) x) (F x)‖ ≤
        2 * A * C_b * ((1 + ‖x‖) * ‖F x‖) := fun k x ↦ by
    set R : ℝ := (k : ℝ) + 1
    have hR : 0 < R := by positivity
    have hR1 : 1 ≤ R := by dsimp [R]; linarith
    by_cases hx : 2 * R < ‖x‖
    · have hev : radialCutoff R =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
        exact radialCutoff_eq_zero_of_le_norm hR hy.le
      have hg0 : gradient (radialCutoff R) x = 0 := by
        rw [hev.gradient_eq, gradient_fun_const]
      rw [hg0, inner_zero_left, mul_zero, norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (norm_nonneg _))
    · push Not at hx
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |φ x| ≤ A * (2 * R * (1 + ‖x‖)) := (hφ_le x).trans
        (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg x]) hA)
      have h2 : |inner ℝ (gradient (radialCutoff R) x) (F x)| ≤
          (C_b / R) * ‖F x‖ := (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hgrad_cut hR x) (norm_nonneg _))
      calc |φ x| * |inner ℝ (gradient (radialCutoff R) x) (F x)|
          ≤ (A * (2 * R * (1 + ‖x‖))) * ((C_b / R) * ‖F x‖) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = 2 * A * C_b * ((1 + ‖x‖) * ‖F x‖) := by field_simp [hR.ne']
  have hstep : ∀ k : ℕ,
      ∫ x, radialCutoff ((k : ℝ) + 1) x * (φ x * TauCeti.PDE.pointwiseDiv F x) =
        -(∫ x, radialCutoff ((k : ℝ) + 1) x * inner ℝ (gradient φ x) (F x)) -
        ∫ x, φ x * inner ℝ (gradient (radialCutoff ((k : ℝ) + 1)) x) (F x) := fun k ↦ by
    set R : ℝ := (k : ℝ) + 1
    have hR : 0 < R := by positivity
    set G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (radialCutoff R x * φ x) • F x
    have hG_c1 : ContDiff ℝ 1 G :=
      (((contDiff_radialCutoff R).of_le (by simp)).mul hφ).smul hF
    have hG_cs : HasCompactSupport G :=
      ((hasCompactSupport_radialCutoff hR).mul_right).smul_right
    have hdiv0 := integral_pointwiseDiv_eq_zero_of_compactSupport hG_c1 hG_cs
    have hdiv_eq : ∀ x, TauCeti.PDE.pointwiseDiv G x =
        radialCutoff R x * (φ x * TauCeti.PDE.pointwiseDiv F x) +
        radialCutoff R x * inner ℝ (gradient φ x) (F x) +
        φ x * inner ℝ (gradient (radialCutoff R) x) (F x) := fun x ↦ by
      have hcut_d := (contDiff_radialCutoff R).differentiable (by simp) x
      have hφ_d := hφ.differentiable one_ne_zero x
      have hF_d := hF.differentiable one_ne_zero x
      have hmul_d : DifferentiableAt ℝ (fun w ↦ radialCutoff R w * φ w) x :=
        hcut_d.mul hφ_d
      dsimp only [G]
      rw [pointwiseDiv_smul_apply hmul_d hF_d]
      have hgrad_prod : gradient (fun w ↦ radialCutoff R w * φ w) x =
          radialCutoff R x • gradient φ x +
            φ x • gradient (radialCutoff R) x := by
        apply (toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
        have hfd := (hcut_d.hasFDerivAt.mul hφ_d.hasFDerivAt).fderiv
        have heq : (fun w ↦ radialCutoff R w * φ w) =
            radialCutoff R * φ := funext fun _ ↦ rfl
        simp only [map_add, map_smul, toDual_gradient, heq, hfd]
      rw [hgrad_prod, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
    have hi1 : Integrable (fun x ↦
        radialCutoff R x * (φ x * TauCeti.PDE.pointwiseDiv F x)) :=
      hdiv_int.bdd_mul (contDiff_radialCutoff R).continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (radialCutoff_nonneg R x)]
          exact radialCutoff_le_one R x)
    have hi2 : Integrable (fun x ↦
        radialCutoff R x * inner ℝ (gradient φ x) (F x)) :=
      hgrad_int.bdd_mul (contDiff_radialCutoff R).continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (radialCutoff_nonneg R x)]
          exact radialCutoff_le_one R x)
    have hi12 : Integrable (fun x ↦
        radialCutoff R x * (φ x * TauCeti.PDE.pointwiseDiv F x) +
        radialCutoff R x * inner ℝ (gradient φ x) (F x)) := hi1.add hi2
    have hi3 : Integrable (fun x ↦
        φ x * inner ℝ (gradient (radialCutoff R) x) (F x)) :=
      (hF_dom.const_mul (2 * A * C_b)).mono'
        ((hφ.continuous.mul (((contDiff_radialCutoff R).continuous_gradient
          (by simp)).inner hF.continuous)).aestronglyMeasurable)
        (Eventually.of_forall (herr_bd k))
    simp_rw [hdiv_eq] at hdiv0
    rw [integral_add hi12 hi3, integral_add hi1 hi2] at hdiv0
    linarith
  have htend1 : Tendsto (fun k : ℕ ↦
      ∫ x, radialCutoff ((k : ℝ) + 1) x * (φ x * TauCeti.PDE.pointwiseDiv F x))
      atTop (𝓝 (∫ x, φ x * TauCeti.PDE.pointwiseDiv F x)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖φ x * TauCeti.PDE.pointwiseDiv F x‖)
      (fun k ↦ (contDiff_radialCutoff _).continuous.aestronglyMeasurable.mul
        hdiv_int.aestronglyMeasurable)
      hdiv_int.norm
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (radialCutoff_nonneg _ x)]
        exact mul_le_of_le_one_left (norm_nonneg _) (radialCutoff_le_one _ x))
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr
        ⟨⌈‖x‖⌉₊, fun k hk ↦ by
          have hle : ‖x‖ ≤ (k : ℝ) + 1 :=
            (Nat.le_ceil ‖x‖).trans (by exact_mod_cast Nat.le_succ_of_le hk)
          dsimp only
          rw [radialCutoff_eq_one_of_norm_le (by positivity) hle, one_mul]⟩))
  have htend2 : Tendsto (fun k : ℕ ↦
      ∫ x, radialCutoff ((k : ℝ) + 1) x * inner ℝ (gradient φ x) (F x))
      atTop (𝓝 (∫ x, inner ℝ (gradient φ x) (F x))) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖inner ℝ (gradient φ x) (F x)‖)
      (fun k ↦ (contDiff_radialCutoff _).continuous.aestronglyMeasurable.mul
        hgrad_int.aestronglyMeasurable)
      hgrad_int.norm
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (radialCutoff_nonneg _ x)]
        exact mul_le_of_le_one_left (norm_nonneg _) (radialCutoff_le_one _ x))
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr
        ⟨⌈‖x‖⌉₊, fun k hk ↦ by
          have hle : ‖x‖ ≤ (k : ℝ) + 1 :=
            (Nat.le_ceil ‖x‖).trans (by exact_mod_cast Nat.le_succ_of_le hk)
          dsimp only
          rw [radialCutoff_eq_one_of_norm_le (by positivity) hle, one_mul]⟩))
  have htend3 : Tendsto (fun k : ℕ ↦
      ∫ x, φ x * inner ℝ (gradient (radialCutoff ((k : ℝ) + 1)) x) (F x))
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _x : EuclideanSpace ℝ (Fin 2), (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 2 * A * C_b * ((1 + ‖x‖) * ‖F x‖))
      (fun k ↦ (hφ.continuous.mul (((contDiff_radialCutoff _).continuous_gradient
        (by simp)).inner hF.continuous)).aestronglyMeasurable)
      (hF_dom.const_mul (2 * A * C_b))
      (fun k ↦ Eventually.of_forall (herr_bd k))
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr
        ⟨⌈‖x‖⌉₊, fun k hk ↦ by
          have hlt : ‖x‖ < (k : ℝ) + 1 := by
            have := Nat.le_ceil ‖x‖
            have : (⌈‖x‖⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
          have hev : radialCutoff ((k : ℝ) + 1) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with y hy
            exact radialCutoff_eq_one_of_norm_le (by positivity) hy.le
          have hg0 : gradient (radialCutoff ((k : ℝ) + 1)) x = 0 := by
            rw [hev.gradient_eq, gradient_fun_const]
          simp [hg0]⟩))
  have hrhs := htend2.neg.sub htend3
  rw [sub_zero] at hrhs
  exact tendsto_nhds_unique (htend1.congr hstep) hrhs

/-! ### Weighted moment differentiation and constancy on `[0, T)` -/

/-- Weighted moment differentiation identity for a classical PKS solution with `α > 0`: for any
`C²` test function `φ` satisfying `|φ(x)| ≤ A (1 + ‖x‖²)`, `‖∇ φ(x)‖ ≤ A (1 + ‖x‖)`, and
`|Δ φ(x)| ≤ A`, and any `0 < t < T`,
`(d/dt) ∫ φ(x) n_t(x) dx = ∫ Δ φ(x) n_t(x) dx + ∫ ⟨∇ φ(x), n_t(x) (∇ B_α * n_t)(x)⟩ dx`. -/
theorem IsPKSSolution.hasDerivAt_weighted_integral {α : ℝ} (hα : 0 < α)
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ENNReal}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsPKSSolution α n₀ T n)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ 2 φ) {A : ℝ} (hA : 0 ≤ A)
    (hφ_bd : ∀ x, |φ x| ≤ A * (1 + ‖x‖ ^ 2) ∧ ‖gradient φ x‖ ≤ A * (1 + ‖x‖) ∧
      |Laplacian.laplacian φ x| ≤ A)
    {t : ℝ} (ht0 : 0 < t) (htT : ENNReal.ofReal t < T) :
    HasDerivAt (fun s ↦ ∫ x, φ x * n s x)
      ((∫ x, Laplacian.laplacian φ x * n t x) +
        ∫ x, inner ℝ (gradient φ x) (n t x • besselGradConv α (n t) x)) t := by
  have hdef := isPKSSolution_def.mp h
  obtain ⟨b, htb, hbT⟩ := exists_gt_of_ofReal_lt htT
  set a : ℝ := t / 2
  have ha0 : 0 < a := half_pos ht0
  have hat : a < t := half_lt_self ht0
  have hab : a ≤ b := hat.le.trans htb.le
  obtain ⟨⟨h₁, hh₁_int, hh₁_le⟩, hlap_int⟩ := hdef.2.2.2.2.2.2 a b ha0 hab hbT
  have ht_ab : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  obtain ⟨hnt_c2, C, hC⟩ := hdef.2.2.1 t ht0 htT
  have hC0 : 0 ≤ C := (norm_nonneg (n t 0)).trans (hC 0).1
  have hC1 : ∀ x, ‖n t x‖ ≤ C ∧ ‖fderiv ℝ (n t) x‖ ≤ C := fun x ↦ ⟨(hC x).1, (hC x).2.1⟩
  have hB_c2 : ContDiff ℝ 2 (besselConv α (n t)) := contDiff_two_besselConv hα hnt_c2 ⟨C, hC⟩
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ n t y • gradient (besselConv α (n t)) y
  have hF_c1 : ContDiff ℝ 1 F :=
    (hnt_c2.of_le one_le_two).smul (hB_c2.gradient_right (m := 1) le_rfl)
  have hF_eq : ∀ x, F x = n t x • besselGradConv α (n t) x := fun x ↦ by
    dsimp [F]; rw [gradient_besselConv_eq_besselGradConv hα (hnt_c2.of_le one_le_two) ⟨C, hC1⟩]
  have hdt_eq : ∀ x, deriv (fun s ↦ n s x) t =
      Laplacian.laplacian (n t) x - TauCeti.PDE.pointwiseDiv F x := fun x ↦
    (hdef.2.2.2.1 t ht0 htT x).deriv
  have hdt_cont : Continuous (fun x ↦ deriv (fun s ↦ n s x) t) := by
    simp_rw [hdt_eq]
    exact hnt_c2.continuous_laplacian.sub (continuous_pointwiseDiv_of_contDiff_one hF_c1)
  have hdiff_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s x ↦ φ x * n s x) (F' := fun s x ↦ φ x * deriv (fun r ↦ n r x) s)
    (s := Icc a b) (x₀ := t) (Icc_mem_nhds hat htb)
    (Eventually.mono (Icc_mem_nhds hat htb) fun s hs ↦
      hφ.continuous.aestronglyMeasurable.mul
        (h.aestronglyMeasurable (ha0.le.trans hs.1)
          (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) hbT)))
    (((h.integrable ht0.le htT).add (h.integrable_secondMoment ht0.le htT) |>.const_mul A).mono'
      (hφ.continuous.aestronglyMeasurable.mul (h.aestronglyMeasurable ht0.le htT))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hdef.2.1 t ht0.le htT x)]
        dsimp only [Pi.add_apply]
        have := (hφ_bd x).1
        have := hdef.2.1 t ht0.le htT x
        nlinarith))
    (hφ.continuous.aestronglyMeasurable.mul hdt_cont.aestronglyMeasurable)
    (Eventually.of_forall fun x s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      calc |φ x| * |deriv (fun r ↦ n r x) s|
          ≤ A * (1 + ‖x‖ ^ 2) * |deriv (fun r ↦ n r x) s| :=
            mul_le_mul_of_nonneg_right (hφ_bd x).1 (abs_nonneg _)
        _ = A * ((1 + ‖x‖ ^ 2) * |deriv (fun r ↦ n r x) s|) := by ring
        _ ≤ A * h₁ x := mul_le_mul_of_nonneg_left (hh₁_le s hs x) hA)
    (hh₁_int.const_mul A)
    (Eventually.of_forall fun x s hs ↦ by
      have hs0 : 0 < s := lt_of_lt_of_le ha0 hs.1
      have hsT : ENNReal.ofReal s < T := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) hbT
      have hd := hdef.2.2.2.1 s hs0 hsT x
      simpa only [hd.deriv] using hd.const_mul (φ x))
  have hφΔ_int : Integrable (fun x ↦ φ x * Laplacian.laplacian (n t) x) :=
    ((hlap_int t ht_ab).const_mul A).mono'
      (hφ.continuous.aestronglyMeasurable.mul hnt_c2.continuous_laplacian.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |φ x| * |Laplacian.laplacian (n t) x|
            ≤ A * (1 + ‖x‖ ^ 2) * |Laplacian.laplacian (n t) x| :=
              mul_le_mul_of_nonneg_right (hφ_bd x).1 (abs_nonneg _)
          _ = A * ((1 + ‖x‖ ^ 2) * |Laplacian.laplacian (n t) x|) := by ring)
  have hφdt_int : Integrable (fun x ↦ φ x * deriv (fun s ↦ n s x) t) := hdiff_int.1
  have hφdiv_int : Integrable (fun x ↦ φ x * TauCeti.PDE.pointwiseDiv F x) := by
    have heq : (fun x ↦ φ x * TauCeti.PDE.pointwiseDiv F x) =
        fun x ↦ φ x * Laplacian.laplacian (n t) x - φ x * deriv (fun s ↦ n s x) t :=
      funext fun x ↦ by rw [hdt_eq x]; ring
    rw [heq]; exact hφΔ_int.sub hφdt_int
  have hF_bd : ∀ x, ‖F x‖ ≤ (α⁻¹ * C) * n t x := fun x ↦ by
    dsimp [F]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hdef.2.1 t ht0.le htT x), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (norm_gradient_besselConv_le hα (hnt_c2.of_le one_le_two) hC1 x) (hdef.2.1 t ht0.le htT x)
  have hF_dom : Integrable (fun x ↦ (1 + ‖x‖) * ‖F x‖) :=
    (((h.integrable ht0.le htT).add (h.integrable_secondMoment ht0.le htT)).const_mul
      (2 * (α⁻¹ * C))).mono'
      (((continuous_const.add continuous_norm).mul hF_c1.continuous.norm).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
        dsimp only [Pi.add_apply]
        have hnn : 0 ≤ n t x := hdef.2.1 t ht0.le htT x
        have h1 : 1 + ‖x‖ ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg (‖x‖ - 1)]
        calc (1 + ‖x‖) * ‖F x‖
            ≤ (1 + ‖x‖) * (α⁻¹ * C * n t x) := mul_le_mul_of_nonneg_left (hF_bd x) (by positivity)
          _ ≤ (2 * (1 + ‖x‖ ^ 2)) * (α⁻¹ * C * n t x) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 2 * (α⁻¹ * C) * (n t x + ‖x‖ ^ 2 * n t x) := by ring)
  have hgrad_int : Integrable (fun x ↦ inner ℝ (gradient φ x) (F x)) :=
    (hF_dom.const_mul A).mono'
      (((hφ.continuous_gradient (by simp)).inner hF_c1.continuous).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        calc |inner ℝ (gradient φ x) (F x)|
            ≤ ‖gradient φ x‖ * ‖F x‖ := abs_real_inner_le_norm _ _
          _ ≤ A * (1 + ‖x‖) * ‖F x‖ :=
              mul_le_mul_of_nonneg_right (hφ_bd x).2.1 (norm_nonneg _)
          _ = A * ((1 + ‖x‖) * ‖F x‖) := by ring)
  have hval : (∫ x, φ x * deriv (fun s ↦ n s x) t) =
      (∫ x, Laplacian.laplacian φ x * n t x) +
        ∫ x, inner ℝ (gradient φ x) (n t x • besselGradConv α (n t) x) := by
    simp_rw [hdt_eq, mul_sub]
    rw [integral_sub hφΔ_int hφdiv_int,
      integral_mul_laplacian_eq hnt_c2 (h.integrable ht0.le htT) hφ hA hφ_bd hφΔ_int,
      integral_mul_pointwiseDiv_eq hF_c1 (hφ.of_le one_le_two) hA (fun x ↦ (hφ_bd x).1)
        hF_dom hφdiv_int hgrad_int, sub_neg_eq_add]
    simp_rw [hF_eq]
  rw [← hval]; exact hdiff_int.2

/-- A function continuous on `[0, T)` with zero derivative on `(0, T)` is constant on `[0, T)`. -/
theorem eq_at_zero_of_hasDerivAt_zero {f : ℝ → ℝ} {T : ENNReal}
    (hf_cont : ContinuousOn f {t | 0 ≤ t ∧ ENNReal.ofReal t < T})
    (hf_deriv : ∀ t, 0 < t → ENNReal.ofReal t < T → HasDerivAt f 0 t)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : ENNReal.ofReal t < T) : f t = f 0 := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · rfl
  · have hsub : Icc 0 t ⊆ {s | 0 ≤ s ∧ ENNReal.ofReal s < T} := fun s hs ↦
      ⟨hs.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) htT⟩
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) htpos (hf_cont.mono hsub)
      fun s hs ↦ hf_deriv s hs.1 (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2.le) htT)
    have hnum : f t - f 0 = 0 := by
      have hne : t - 0 ≠ 0 := by linarith
      exact (div_eq_zero_iff.mp hc.symm).resolve_right hne
    linarith

/-! ### Conservation of mass and center of mass -/

/-- Conservation of total mass: every classical PKS solution for `α > 0` satisfies
`totalMass (n t) = totalMass n₀` for all `t ∈ [0, T)`. -/
theorem IsPKSSolution.totalMass_eq {α : ℝ} (hα : 0 < α)
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ENNReal}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsPKSSolution α n₀ T n)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : ENNReal.ofReal t < T) :
    totalMass (n t) = totalMass n₀ := by
  have hdef := isPKSSolution_def.mp h
  have hlap1 : ∀ x : EuclideanSpace ℝ (Fin 2),
      Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) x = 0 := fun x ↦ by
    rw [congr_fun (laplacian_const (c := (1 : ℝ))) x, Pi.zero_apply]
  have hderiv : ∀ s, 0 < s → ENNReal.ofReal s < T →
      HasDerivAt (fun r ↦ totalMass (n r)) 0 s := fun s hs0 hsT ↦ by
    have h1 := h.hasDerivAt_weighted_integral hα (φ := fun _ ↦ (1 : ℝ)) contDiff_const
      zero_le_one (fun x ↦ ⟨by rw [abs_one, one_mul]; linarith [sq_nonneg ‖x‖],
        by simp only [gradient_fun_const', norm_zero, one_mul]; positivity,
        by rw [hlap1 x, abs_zero]; exact zero_le_one⟩) hs0 hsT
    simpa only [totalMass_def, one_mul, hlap1, zero_mul, gradient_fun_const,
      inner_zero_left, integral_zero, add_zero] using h1
  have heq := eq_at_zero_of_hasDerivAt_zero h.continuousOn_totalMass hderiv ht0 htT
  rw [heq, show n 0 = n₀ from funext hdef.1]

/-- Conservation of center of mass: every classical PKS solution for `α > 0` satisfies
`barycenter (n t) = barycenter n₀` for all `t ∈ [0, T)`. -/
theorem IsPKSSolution.barycenter_eq {α : ℝ} (hα : 0 < α)
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ENNReal}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsPKSSolution α n₀ T n)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : ENNReal.ofReal t < T) :
    barycenter (n t) = barycenter n₀ := by
  have hdef := isPKSSolution_def.mp h
  suffices hfirst : ∫ x, n t x • x = ∫ x, n₀ x • x by
    rw [barycenter_def, barycenter_def, h.totalMass_eq hα ht0 htT, hfirst]
  ext i
  have hproj_eq : ∀ s, 0 ≤ s → ENNReal.ofReal s < T →
      (∫ x, n s x • x) i = ∫ x, x i * n s x := fun s hs0 hsT ↦ by
    have hint := integrable_mul_id_of_secondMoment (hdef.2.1 s hs0 hsT)
      (h.integrable hs0 hsT) (h.integrable_secondMoment hs0 hsT)
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ x, n s x • x) = _
    rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i) hint]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl)
  have hcont_i : ContinuousOn (fun s ↦ ∫ x, x i * n s x) {s | 0 ≤ s ∧ ENNReal.ofReal s < T} := by
    have hc := h.continuousOn_weighted (φ := fun x : EuclideanSpace ℝ (Fin 2) ↦ x i)
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous zero_le_one fun x ↦ by
        rw [Real.norm_eq_abs]
        have h1 : |x i| ≤ ‖x‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
        nlinarith [sq_nonneg (‖x‖ - 1)]
    exact hc.congr fun s _ ↦ by
      simp only [smul_eq_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hderiv_i : ∀ s, 0 < s → ENNReal.ofReal s < T →
      HasDerivAt (fun r ↦ ∫ x, x i * n r x) 0 s := fun s hs0 hsT ↦ by
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x i
    have hφ_eq : φ = ⇑(EuclideanSpace.proj (𝕜 := ℝ) i) := rfl
    have hφ_cd : ContDiff ℝ 2 φ := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    have hφ_grad : ∀ x, gradient φ x = EuclideanSpace.single i 1 := fun x ↦ by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_gradient_left, hφ_eq, (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.fderiv,
        EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]; rfl
    have hφ_lap : ∀ x, Laplacian.laplacian φ x = 0 := fun x ↦ by
      rw [TauCeti.laplacian_eq_traceL,
        show fderiv ℝ φ = fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) i from
          funext fun _ ↦ by rw [hφ_eq]; exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.fderiv,
        fderiv_fun_const, Pi.zero_apply, map_zero]
    have hφ_bd : ∀ x, |φ x| ≤ 1 * (1 + ‖x‖ ^ 2) ∧ ‖gradient φ x‖ ≤ 1 * (1 + ‖x‖) ∧
        |Laplacian.laplacian φ x| ≤ 1 := fun x ↦ by
      refine ⟨?_, ?_, by rw [hφ_lap x, abs_zero]; exact zero_le_one⟩
      · have h1 : |x i| ≤ ‖x‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
        nlinarith [sq_nonneg (‖x‖ - 1)]
      · rw [hφ_grad x, PiLp.norm_single, norm_one]; linarith [norm_nonneg x]
    have hd := h.hasDerivAt_weighted_integral hα hφ_cd zero_le_one hφ_bd hs0 hsT
    suffices hzero : (∫ x, inner ℝ (gradient φ x) (n s x • besselGradConv α (n s) x)) = 0 by
      simpa only [hφ_lap, zero_mul, integral_zero, zero_add, hzero] using hd
    obtain ⟨-, C, hC⟩ := hdef.2.2.1 s hs0 hsT
    have hC0 : 0 ≤ C := (norm_nonneg (n s 0)).trans (hC 0).1
    have hns_nn : ∀ x, 0 ≤ n s x := hdef.2.1 s hs0.le hsT
    have hns_int := h.integrable hs0.le hsT
    have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (n s p.1 * n s p.2) * gradient (besselKernel2D α) (p.1 - p.2) i)
        (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            (n s p.1 * n s p.2) * gradient (besselKernel2D α) (p.1 - p.2) i)
          (volume.prod volume) :=
        ((hns_int.aestronglyMeasurable.comp_fst.mul hns_int.aestronglyMeasurable.comp_snd).mul
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
            ((TauCeti.measurable_gradient (besselKernel2D α)).comp
              (measurable_fst.sub measurable_snd))).aestronglyMeasurable))
      have hpt : ∀ x y, ‖(n s x * n s y) * gradient (besselKernel2D α) (x - y) i‖ ≤
          (n s x * C) * ‖gradient (besselKernel2D α) (x - y)‖ := fun x y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hns_nn x), abs_of_nonneg (hns_nn y)]
        have hi : |gradient (besselKernel2D α) (x - y) i| ≤
            ‖gradient (besselKernel2D α) (x - y)‖ := by
          simpa only [Real.norm_eq_abs] using
            PiLp.norm_apply_le (gradient (besselKernel2D α) (x - y)) i
        have hny : n s y ≤ C := by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (hns_nn y)] using (hC y).1
        exact mul_le_mul (mul_le_mul_of_nonneg_left hny (hns_nn x)) hi
          (abs_nonneg _) (mul_nonneg (hns_nn x) hC0)
      rw [integrable_prod_iff hmeas]
      refine ⟨Eventually.of_forall fun x ↦ ?_,
        (hns_int.const_mul (C * ∫ z, ‖gradient (besselKernel2D α) z‖)).mono'
          hmeas.norm.integral_prod_right' (Eventually.of_forall fun x ↦ ?_)⟩
      · have hmy : AEStronglyMeasurable
            (fun y ↦ (n s x * n s y) * gradient (besselKernel2D α) (x - y) i) volume :=
          (hns_int.aestronglyMeasurable.const_mul (n s x)).mul
            (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
              ((TauCeti.measurable_gradient (besselKernel2D α)).comp
                (measurable_const.sub measurable_id))).aestronglyMeasurable)
        exact (((integrable_gradient_besselKernel2D hα).comp_sub_left x).norm.const_mul
          (n s x * C)).mono' hmy (Eventually.of_forall (hpt x))
      · rw [norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have hle : (∫ y, ‖(n s x * n s y) * gradient (besselKernel2D α) (x - y) i‖) ≤
            ∫ y, (n s x * C) * ‖gradient (besselKernel2D α) (x - y)‖ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (((integrable_gradient_besselKernel2D hα).comp_sub_left x).norm.const_mul (n s x * C))
            (Eventually.of_forall fun y ↦ hpt x y)
        rw [integral_const_mul,
          integral_sub_left_eq_self (fun z ↦ ‖gradient (besselKernel2D α) z‖) volume x] at hle
        linarith
    have hrewrite : (∫ x, inner ℝ (gradient φ x) (n s x • besselGradConv α (n s) x)) =
        ∫ x, ∫ y, (n s x * n s y) * gradient (besselKernel2D α) (x - y) i := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hφ_grad x, real_inner_smul_right, EuclideanSpace.inner_single_left, starRingEnd_apply,
        star_one, one_mul, besselGradConv_def]
      have hy_int : Integrable (fun y ↦ n s y • gradient (besselKernel2D α) (x - y)) :=
        (((integrable_gradient_besselKernel2D hα).comp_sub_left x).norm.const_mul C).mono'
          (hns_int.aestronglyMeasurable.smul
            (((TauCeti.measurable_gradient (besselKernel2D α)).comp
              (measurable_const.sub measurable_id)).aestronglyMeasurable))
          (Eventually.of_forall fun y ↦ by
            rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC y).1 (norm_nonneg _))
      change n s x * (EuclideanSpace.proj (𝕜 := ℝ) i)
        (∫ y, n s y • gradient (besselKernel2D α) (x - y)) = _
      rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i) hy_int,
        ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by
        dsimp only
        rw [map_smul, smul_eq_mul]
        change n s x * (n s y * gradient (besselKernel2D α) (x - y) i) = _
        ring)
    rw [hrewrite]
    set J : ℝ := ∫ x, ∫ y, (n s x * n s y) * gradient (besselKernel2D α) (x - y) i
    have hJ_neg : J = -J := by
      calc J = ∫ y, ∫ x, (n s x * n s y) * gradient (besselKernel2D α) (x - y) i :=
            integral_integral_swap hprod_int
        _ = ∫ y, -(∫ x, (n s y * n s x) * gradient (besselKernel2D α) (y - x) i) := by
            refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
            dsimp only
            rw [← integral_neg]
            have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume, x ≠ y := by
              rw [ae_iff]
              simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton y
            refine integral_congr_ae (hae.mono fun x hxy ↦ ?_)
            dsimp only
            have hodd := gradient_besselKernel2D_neg hα (sub_ne_zero.mpr hxy.symm)
            rw [show x - y = -(y - x) by abel, hodd, PiLp.neg_apply]; ring
        _ = -J := by rw [integral_neg]
    linarith
  have heq := eq_at_zero_of_hasDerivAt_zero hcont_i hderiv_i ht0 htT
  rw [hproj_eq t ht0 htT, heq,
    ← hproj_eq 0 le_rfl (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht0) htT),
    show n 0 = n₀ from funext hdef.1]

/-- Center of mass `t ↦ B₀(n_t)` is continuous on `[0, T)` (in fact constant) for `α > 0`. -/
theorem IsPKSSolution.continuousOn_barycenter {α : ℝ} (hα : 0 < α)
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ENNReal}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsPKSSolution α n₀ T n) :
    ContinuousOn (fun t ↦ barycenter (n t)) {t | 0 ≤ t ∧ ENNReal.ofReal t < T} :=
  continuousOn_const.congr fun _ ht ↦ h.barycenter_eq hα ht.1 ht.2

/-- Variance `t ↦ V₂(n_t)` is continuous on `[0, T)` for `α > 0`. -/
theorem IsPKSSolution.continuousOn_variance2D {α : ℝ} (hα : 0 < α)
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ENNReal}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsPKSSolution α n₀ T n) :
    ContinuousOn (fun t ↦ variance2D (n t)) {t | 0 ≤ t ∧ ENNReal.ofReal t < T} := by
  have hdef := isPKSSolution_def.mp h
  by_cases hM : totalMass n₀ = 0
  · refine continuousOn_const (c := (0 : ℝ)).congr fun t ht ↦ ?_
    rw [variance2D_def, h.totalMass_eq hα ht.1 ht.2, hM, inv_zero, zero_mul]
  · refine ((h.continuousOn_secondMoment.div_const (totalMass n₀)).sub
      (continuousOn_const (c := ‖barycenter n₀‖ ^ 2))).congr fun t ht ↦ ?_
    rw [variance2D_eq_secondMoment_div_sub_norm_sq (hdef.2.1 t ht.1 ht.2)
      (h.integrable ht.1 ht.2) (h.integrable_secondMoment ht.1 ht.2)
      (by rwa [h.totalMass_eq hα ht.1 ht.2]),
      h.totalMass_eq hα ht.1 ht.2, h.barycenter_eq hα ht.1 ht.2]; rfl

end Papers.arxiv_2506_19582

end
