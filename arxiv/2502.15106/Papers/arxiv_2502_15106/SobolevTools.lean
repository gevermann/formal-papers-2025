/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2502_15106.Defs

import PaperLib.Analysis.Sobolev.IntervalEmbedding
import PaperLib.Analysis.Sobolev.OneDimensionalHigher
import PaperLib.Analysis.Sobolev.WkpReflexive
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Higher-Order Boussinesq System: Sobolev Estimates, Compactness, Cutoffs, and Translations

Analytic toolbox on `H²(ℝ)` and `EnergySpace = H²(ℝ) × H²(ℝ)` for the concentration-compactness
existence proof in `arXiv:2502.15106` (`5-KdV-existence-numerics-R2.tex`).

## Main declarations

* `Papers.arxiv_2502_15106.norm_h1ToLInftyL_sq_le`,
  `Papers.arxiv_2502_15106.norm_h2ToLInftyL_sq_le`,
  `Papers.arxiv_2502_15106.norm_h2DerivToLInftyL_sq_le`,
  `Papers.arxiv_2502_15106.ae_norm_jet1_le_sqrt_two`,
  `Papers.arxiv_2502_15106.integrable_norm_jet1_rpow`,
  `Papers.arxiv_2502_15106.integral_norm_jet1_rpow_le`
* `Papers.arxiv_2502_15106.integral_rpow_h1ValueL_le_iSup_closedBall`,
  `Papers.arxiv_2502_15106.integral_norm_jet1_rpow_le_iSup_closedBall`
* `Papers.arxiv_2502_15106.exists_subseq_tendsto_weak_energySpace`,
  `Papers.arxiv_2502_15106.tendsto_Bω_of_tendsto_weak`,
  `Papers.arxiv_2502_15106.Iω_le_liminf_of_tendsto_weak`,
  `Papers.arxiv_2502_15106.tendsto_setIntegral_jet1_sub_of_tendsto_weak`
* `Papers.arxiv_2502_15106.mulCutoffH2`, `Papers.arxiv_2502_15106.mulCutoffEnergy`,
  `Papers.arxiv_2502_15106.mulOneSubCutoffEnergy`,
  `Papers.arxiv_2502_15106.sigmaDensity_mulCutoffEnergy_ae_le`,
  `Papers.arxiv_2502_15106.sigmaDensity_mulOneSubCutoffEnergy_ae_le`
* `Papers.arxiv_2502_15106.norm_translateEnergy`, `Papers.arxiv_2502_15106.Iω_translateEnergy`,
  `Papers.arxiv_2502_15106.K_translateEnergy`, `Papers.arxiv_2502_15106.N_translateEnergy`,
  `Papers.arxiv_2502_15106.setIntegral_rhoDensity_translateEnergy`

## Source correspondence

* `5-KdV-existence-numerics-R2.tex` (`arXiv:2502.15106`), Section 2.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Bornology ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace Papers.arxiv_2502_15106

private lemma restrict_top_volume_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma integrable_sq_lp (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun x ↦ f x ^ 2) (volume : Measure ℝ) :=
  (L2.integrable_inner (𝕜 := ℝ) (μ := volume) f f).congr
    (Eventually.of_forall fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial, sq])

private lemma integral_sq_lp (f : Lp ℝ 2 (volume : Measure ℝ)) : ∫ x, f x ^ 2 = ‖f‖ ^ 2 := by
  have h := L2.inner_def (𝕜 := ℝ) f f; rw [real_inner_self_eq_norm_sq] at h
  exact h ▸ integral_congr_ae
    (Eventually.of_forall fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial, sq])

private lemma integral_abs_mul_le_norm_mul_norm (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ x, |f x| * |g x| ≤ ‖f‖ * ‖g‖ := by
  have hnorm_lp : ∀ h : Lp ℝ 2 (volume : Measure ℝ),
      ‖(Lp.memLp h).norm.toLp (fun x ↦ ‖h x‖)‖ = ‖h‖ := fun h ↦ by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable h)]
  let f' : Lp ℝ 2 (volume : Measure ℝ) := (Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖)
  let g' : Lp ℝ 2 (volume : Measure ℝ) := (Lp.memLp g).norm.toLp (fun x ↦ ‖g x‖)
  have hinner : ∫ x, |f x| * |g x| = ⟪f', g'⟫_ℝ := by
    rw [L2.inner_def (𝕜 := ℝ)]; refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with x hx hy
    change |f x| * |g x| = inner ℝ (f' x) (g' x)
    rw [RCLike.inner_apply, conj_trivial, hx, hy, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  rw [hinner, ← hnorm_lp f, ← hnorm_lp g]; exact real_inner_le_norm f' g'

private lemma ae_abs_le_norm_lpTop (f : Lp ℝ ⊤ (volume : Measure ℝ)) :
    ∀ᵐ x ∂(volume : Measure ℝ), |f x| ≤ ‖f‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := (f : ℝ → ℝ)) (μ := volume)] with x hx
  have h1 := hx.trans eLpNormEssSup_le_eLpNorm_top; rw [← ofReal_norm] at h1
  simpa only [Real.norm_eq_abs, Lp.norm_def] using
    (ENNReal.ofReal_le_iff_le_toReal (Lp.eLpNorm_ne_top f)).mp h1

private lemma norm_lpTop_le_of_ae_bound {f : Lp ℝ ⊤ (volume : Measure ℝ)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂(volume : Measure ℝ), |f x| ≤ C) : ‖f‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  exact ENNReal.toReal_le_of_le_ofReal hC <| eLpNormEssSup_le_of_ae_bound <|
    h.mono fun x hx ↦ by simpa only [Real.norm_eq_abs] using hx

private lemma rpow_add_two_eq {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) : a ^ (q + 2) = a ^ q * a ^ 2 :=
  (eq_or_lt_of_le ha).elim (fun h ↦ by subst h; simp [Real.zero_rpow (by linarith : q + 2 ≠ 0)])
    fun hpos ↦ by rw [Real.rpow_add hpos, Real.rpow_two]

private lemma norm_sq_jet1_le_sigmaDensity (u : EnergySpace) (x : ℝ) :
    ‖jet1 u x‖ ^ 2 ≤ sigmaDensity u x := by
  rw [norm_sq_jet1, sigmaDensity_def]
  linarith [sq_nonneg (h2SecondDerivL u.fst x), sq_nonneg (h2SecondDerivL u.snd x)]

/-! ### Section 1: 1D Agmon & `L^∞` / `L^{q+2}` Jet Bounds -/

private lemma norm_h1ToLInftyL_sq_le_ofTestFunction (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ‖h1ToLInftyL (W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ)‖ ^ 2 ≤
      2 * ‖h1ValueL (W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ)‖ *
        ‖h1DerivL (W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ)‖ := by
  set u := W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ
  have hval : (h1ValueL u : ℝ → ℝ) =ᵐ[volume] (φ : ℝ → ℝ) :=
    (W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ).mono fun x hx ↦ by
      rw [coeFn_h1ValueL, hx]
  have hder : (h1DerivL u : ℝ → ℝ) =ᵐ[volume] deriv (φ : ℝ → ℝ) :=
    (W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ).mono fun x hx ↦ by
      rw [coeFn_h1DerivL, hx, gradient_eq_deriv']
  have hprod_int : Integrable (fun t ↦ |(φ : ℝ → ℝ) t * deriv (φ : ℝ → ℝ) t|) volume :=
    (L2.integrable_inner (𝕜 := ℝ) (μ := volume) (h1ValueL u) (h1DerivL u)).norm.congr
      (by filter_upwards [hval, hder] with t ht1 ht2
          simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, ht1, ht2, mul_comm])
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp φ.hasCompactSupport.isCompact.isBounded
  have hpt : ∀ x : ℝ, (φ : ℝ → ℝ) x ^ 2 ≤ 2 * ‖h1ValueL u‖ * ‖h1DerivL u‖ := fun x ↦ by
    set a : ℝ := min x (-|R| - 1); have hax : a ≤ x := min_le_left _ _
    have hfa : (φ : ℝ → ℝ) a = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have hball := hR hmem; rw [mem_closedBall_zero_iff, Real.norm_eq_abs,
        abs_of_nonpos (by linarith [min_le_right x (-|R| - 1), abs_nonneg R])] at hball
      linarith [min_le_right x (-|R| - 1), le_abs_self R]
    have hcont : Continuous (fun t ↦ 2 * ((φ : ℝ → ℝ) t * deriv (φ : ℝ → ℝ) t)) :=
      continuous_const.mul (φ.contDiff.continuous.mul (φ.contDiff.continuous_deriv (by simp)))
    have hder_sq : ∀ t ∈ uIcc a x, HasDerivAt (fun s ↦ (φ : ℝ → ℝ) s ^ 2)
        (2 * ((φ : ℝ → ℝ) t * deriv (φ : ℝ → ℝ) t)) t := fun t _ ↦ by
      convert ((φ.contDiff.differentiable (by simp) t).hasDerivAt).pow 2 using 1; ring
    have hftc : ∫ t in a..x, 2 * ((φ : ℝ → ℝ) t * deriv (φ : ℝ → ℝ) t) = (φ : ℝ → ℝ) x ^ 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder_sq (hcont.intervalIntegrable a x),
        hfa]; ring
    calc (φ : ℝ → ℝ) x ^ 2
        = |∫ t in a..x, 2 * ((φ : ℝ → ℝ) t * deriv (φ : ℝ → ℝ) t)| := by
          rw [hftc, abs_of_nonneg (sq_nonneg _)]
      _ ≤ ∫ t in a..x, |2 * ((φ : ℝ → ℝ) t * deriv (φ : ℝ → ℝ) t)| := by
          simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
            (f := fun t ↦ 2 * ((φ : ℝ → ℝ) t * deriv (φ : ℝ → ℝ) t)) hax
      _ = 2 * ∫ t in Ioc a x, |(φ : ℝ → ℝ) t * deriv (φ : ℝ → ℝ) t| := by
          rw [intervalIntegral.integral_of_le hax]
          simp_rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; rw [integral_const_mul]
      _ ≤ 2 * ∫ t, |(φ : ℝ → ℝ) t * deriv (φ : ℝ → ℝ) t| := mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hprod_int (Eventually.of_forall fun _ ↦ abs_nonneg _))
          zero_le_two
      _ = 2 * ∫ t, |h1ValueL u t| * |h1DerivL u t| := by
          congr 1; refine integral_congr_ae ?_
          filter_upwards [hval, hder] with t ht1 ht2; rw [ht1, ht2, abs_mul]
      _ ≤ 2 * ‖h1ValueL u‖ * ‖h1DerivL u‖ := by
          linarith [integral_abs_mul_le_norm_mul_norm (h1ValueL u) (h1DerivL u)]
  have hnorm_le : ‖h1ToLInftyL u‖ ≤ Real.sqrt (2 * ‖h1ValueL u‖ * ‖h1DerivL u‖) :=
    norm_lpTop_le_of_ae_bound (Real.sqrt_nonneg _) <| by
      filter_upwards [h1ToLInftyL_ae_eq u, hval] with x hx1 hx2
      rw [hx1, hx2, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hpt x)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans_eq (Real.sq_sqrt (by positivity))

/-- **One-dimensional Agmon inequality on `H¹(ℝ)`**: `‖u‖_{L^∞}² ≤ 2 ‖u‖_{L²} ‖u'‖_{L²}`. -/
theorem norm_h1ToLInftyL_sq_le (u : W1p (volume : Measure ℝ) ⊤ 2) :
    ‖h1ToLInftyL u‖ ^ 2 ≤ 2 * ‖h1ValueL u‖ * ‖h1DerivL u‖ := by
  let S : Set (W1p volume ⊤ 2) := {w | ‖h1ToLInftyL w‖ ^ 2 ≤ 2 * ‖h1ValueL w‖ * ‖h1DerivL w‖}
  have hclosed : IsClosed S := isClosed_le ((h1ToLInftyL.continuous.norm).pow 2)
    ((continuous_const.mul h1ValueL.continuous.norm).mul h1DerivL.continuous.norm)
  have huniv : S = Set.univ := Set.eq_univ_of_subset
    (closure_minimal (by rintro _ ⟨φ, rfl⟩; exact norm_h1ToLInftyL_sq_le_ofTestFunction φ) hclosed)
    (W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2) ENNReal.ofNat_ne_top).closure_eq
  exact Set.eq_univ_iff_forall.mp huniv u

/-- **Agmon inequality for values in `H²(ℝ)`**: `‖u‖_{L^∞}² ≤ 2 ‖u‖_{L²} ‖u'‖_{L²}`. -/
theorem norm_h2ToLInftyL_sq_le (u : H2R) :
    ‖h2ToLInftyL u‖ ^ 2 ≤ 2 * ‖h2ValueL u‖ * ‖h2DerivL u‖ := by
  rw [h2ToLInftyL_apply, h2ValueL_apply, h2DerivL_apply]; exact norm_h1ToLInftyL_sq_le (h2ToH1L u)

/-- **Agmon inequality for derivatives in `H²(ℝ)`**: `‖u'‖_{L^∞}² ≤ 2 ‖u'‖_{L²} ‖u''‖_{L²}`. -/
theorem norm_h2DerivToLInftyL_sq_le (u : H2R) :
    ‖h2DerivToLInftyL u‖ ^ 2 ≤ 2 * ‖h2DerivL u‖ * ‖h2SecondDerivL u‖ := by
  rw [h2DerivToLInftyL_apply, ← h1ValueL_h2DerivToH1L, ← h1DerivL_h2DerivToH1L]
  exact norm_h1ToLInftyL_sq_le (h2DerivToH1L u)

/-- `L^∞` value bound `‖h2ToLInftyL u‖ ≤ ‖u‖` on `H²(ℝ)`. -/
theorem norm_h2ToLInftyL_le (u : H2R) : ‖h2ToLInftyL u‖ ≤ ‖u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have h1 := norm_h2ToLInftyL_sq_le u; rw [norm_sq_h2_eq]
    nlinarith [sq_nonneg (‖h2ValueL u‖ - ‖h2DerivL u‖), sq_nonneg ‖h2SecondDerivL u‖]

/-- `L^∞` derivative bound `‖h2DerivToLInftyL u‖ ≤ ‖u‖` on `H²(ℝ)`. -/
theorem norm_h2DerivToLInftyL_le (u : H2R) : ‖h2DerivToLInftyL u‖ ≤ ‖u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have h1 := norm_h2DerivToLInftyL_sq_le u; rw [norm_sq_h2_eq]
    nlinarith [sq_nonneg (‖h2DerivL u‖ - ‖h2SecondDerivL u‖), sq_nonneg ‖h2ValueL u‖]

/-- Almost-everywhere bound `|h2ValueL u x| ≤ ‖h2ToLInftyL u‖` on `ℝ`. -/
theorem ae_norm_h2ValueL_le (u : H2R) :
    ∀ᵐ x ∂(volume : Measure ℝ), |h2ValueL u x| ≤ ‖h2ToLInftyL u‖ := by
  filter_upwards [h2ToLInftyL_ae_eq u, ae_abs_le_norm_lpTop (h2ToLInftyL u)] with _ h1 h2
  rwa [← h1]

/-- Almost-everywhere bound `|h2DerivL u x| ≤ ‖h2DerivToLInftyL u‖` on `ℝ`. -/
theorem ae_norm_h2DerivL_le (u : H2R) :
    ∀ᵐ x ∂(volume : Measure ℝ), |h2DerivL u x| ≤ ‖h2DerivToLInftyL u‖ := by
  filter_upwards [h2DerivToLInftyL_ae_eq u, ae_abs_le_norm_lpTop (h2DerivToLInftyL u)] with _ h1 h2
  rwa [← h1]

/-- Sharp almost-everywhere `L^∞` jet bound `‖jet1 u x‖ ≤ √2 ‖u‖` on `EnergySpace`. -/
theorem ae_norm_jet1_le_sqrt_two (u : EnergySpace) :
    ∀ᵐ x ∂(volume : Measure ℝ), ‖jet1 u x‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have hcomp : ∀ w : H2R, ∀ᵐ x ∂volume, h2ValueL w x ^ 2 + h2DerivL w x ^ 2 ≤ 2 * ‖w‖ ^ 2 :=
    fun w ↦ by
      filter_upwards [ae_norm_h2ValueL_le w, ae_norm_h2DerivL_le w] with x h1 h2
      have h1' := pow_le_pow_left₀ (abs_nonneg _) (h1.trans (norm_h2ToLInftyL_le w)) 2
      have h2' := pow_le_pow_left₀ (abs_nonneg _) (h2.trans (norm_h2DerivToLInftyL_le w)) 2
      rw [sq_abs] at h1' h2'; linarith
  filter_upwards [hcomp u.fst, hcomp u.snd] with x hf hs
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg u))).mp <| by
    rw [norm_sq_jet1, mul_pow, Real.sq_sqrt zero_le_two, norm_sq_energySpace]; linarith

/-- Almost-everywhere `L^∞` jet bound `‖jet1 u x‖ ≤ 2 √2 ‖u‖` on `EnergySpace`. -/
theorem ae_norm_jet1_le (u : EnergySpace) :
    ∀ᵐ x ∂(volume : Measure ℝ), ‖jet1 u x‖ ≤ 2 * Real.sqrt 2 * ‖u‖ :=
  (ae_norm_jet1_le_sqrt_two u).mono fun _ hx ↦ by nlinarith [Real.sqrt_nonneg 2, norm_nonneg u]

/-- For every `q ≥ 0` and `u ∈ EnergySpace`, `x ↦ ‖jet1 u x‖ ^ (q + 2)` is integrable on `ℝ`. -/
theorem integrable_norm_jet1_rpow {q : ℝ} (hq : 0 ≤ q) (u : EnergySpace) :
    Integrable (fun x ↦ ‖jet1 u x‖ ^ (q + 2)) (volume : Measure ℝ) := by
  refine ((integrable_sigmaDensity u).const_mul ((Real.sqrt 2 * ‖u‖) ^ q)).mono'
    ((aestronglyMeasurable_jet1 u).norm.aemeasurable.pow_const (q + 2)).aestronglyMeasurable ?_
  filter_upwards [ae_norm_jet1_le_sqrt_two u] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    rpow_add_two_eq (norm_nonneg _) hq]
  exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hx hq) (norm_sq_jet1_le_sigmaDensity u x)
    (sq_nonneg _) (Real.rpow_nonneg (by positivity) q)

/-- Explicit `L^{q+2}` jet bound `∫ ‖jet1 u x‖^{q+2} dx ≤ (√2)^q ‖u‖^{q+2}` for `q ≥ 0`. -/
theorem integral_norm_jet1_rpow_le {q : ℝ} (hq : 0 ≤ q) (u : EnergySpace) :
    ∫ x, ‖jet1 u x‖ ^ (q + 2) ≤ (Real.sqrt 2) ^ q * ‖u‖ ^ (q + 2) := by
  have hle : (fun x ↦ ‖jet1 u x‖ ^ (q + 2)) ≤ᵐ[volume]
      fun x ↦ (Real.sqrt 2 * ‖u‖) ^ q * sigmaDensity u x :=
    (ae_norm_jet1_le_sqrt_two u).mono fun x hx ↦ by
      dsimp only; rw [rpow_add_two_eq (norm_nonneg _) hq]
      exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hx hq) (norm_sq_jet1_le_sigmaDensity u x)
        (sq_nonneg _) (Real.rpow_nonneg (by positivity) q)
  calc ∫ x, ‖jet1 u x‖ ^ (q + 2)
      ≤ ∫ x, (Real.sqrt 2 * ‖u‖) ^ q * sigmaDensity u x :=
        integral_mono_ae (integrable_norm_jet1_rpow hq u)
          ((integrable_sigmaDensity u).const_mul _) hle
    _ = (Real.sqrt 2) ^ q * ‖u‖ ^ (q + 2) := by
        rw [integral_const_mul, integral_sigmaDensity_eq_norm_sq,
          Real.mul_rpow (Real.sqrt_nonneg 2) (norm_nonneg u), mul_assoc,
          rpow_add_two_eq (norm_nonneg u) hq]

/-! ### Section 2: 1D Lions Vanishing Inequality -/

private lemma bddAbove_setIntegral_closedBall_h1 (u : W1p (volume : Measure ℝ) ⊤ 2) :
    BddAbove (Set.range fun y : ℝ ↦ ∫ t in closedBall y 1, (h1ValueL u t ^ 2 + h1DerivL u t ^ 2)) :=
  ⟨∫ t, (h1ValueL u t ^ 2 + h1DerivL u t ^ 2), by
    rintro _ ⟨y, rfl⟩
    exact setIntegral_le_integral ((integrable_sq_lp (h1ValueL u)).add (integrable_sq_lp _))
      (Eventually.of_forall fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))⟩

private lemma bddAbove_setIntegral_closedBall_sigma (u : EnergySpace) :
    BddAbove (Set.range fun y : ℝ ↦ ∫ t in closedBall y 1, sigmaDensity u t) :=
  ⟨∫ t, sigmaDensity u t, by
    rintro _ ⟨y, rfl⟩; exact setIntegral_le_integral (integrable_sigmaDensity u)
      (Eventually.of_forall (sigmaDensity_nonneg u))⟩

private lemma ae_abs_h1ValueL_le_on_unit_Ioo (u : W1p (volume : Measure ℝ) ⊤ 2) (k : ℤ) :
    ∀ᵐ x ∂(volume.restrict (Ioo (k : ℝ) (k + 1))),
      |h1ValueL u x| ≤ Real.sqrt (2 *
        ⨆ y : ℝ, ∫ t in closedBall y 1, (h1ValueL u t ^ 2 + h1DerivL u t ^ 2)) := by
  let Ω : Opens ℝ := ⟨Ioo (k : ℝ) (k + 1), isOpen_Ioo⟩
  let uk : W1p volume Ω 2 := W1p.restrictL (le_top : Ω ≤ ⊤) u
  have hab : (k : ℝ) < (k : ℝ) + 1 := lt_add_one (k : ℝ)
  have hnorm_uk : ‖uk‖ ^ 2 = ∫ t in Ioo (k : ℝ) (k + 1), (h1ValueL u t ^ 2 + h1DerivL u t ^ 2) := by
    rw [W1p.norm_sq_eq_setIntegral_Ioo uk]; refine integral_congr_ae ?_
    filter_upwards [W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) u,
      W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) u] with t htv htg
    rw [htv, htg, coeFn_h1ValueL, coeFn_h1DerivL]
  have hsub : Ioo (k : ℝ) (k + 1) ⊆ closedBall ((k : ℝ) + 1 / 2) 1 := fun t ht ↦ by
    rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hnorm_le_sup : ‖uk‖ ^ 2 ≤
      ⨆ y : ℝ, ∫ t in closedBall y 1, (h1ValueL u t ^ 2 + h1DerivL u t ^ 2) :=
    hnorm_uk.le.trans <| (setIntegral_mono_set
      ((integrable_sq_lp (h1ValueL u)).add (integrable_sq_lp (h1DerivL u))).integrableOn
      (Eventually.of_forall fun t ↦ add_nonneg (sq_nonneg (h1ValueL u t))
        (sq_nonneg (h1DerivL u t))) (Eventually.of_forall hsub)).trans
      (le_ciSup (bddAbove_setIntegral_closedBall_h1 u) ((k : ℝ) + 1 / 2))
  have hnorm_sqrt : ‖uk‖ ≤
      Real.sqrt (⨆ y : ℝ, ∫ t in closedBall y 1, (h1ValueL u t ^ 2 + h1DerivL u t ^ 2)) :=
    (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hnorm_le_sup)).mpr hnorm_le_sup
  filter_upwards [W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) u,
    W1p.value_ae_eq_intervalRepresentativeL hab uk] with x hx1 hx2
  rw [coeFn_h1ValueL, ← hx1, hx2]
  have hbound := W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab uk
    (projIcc (k : ℝ) (k + 1) hab.le x)
  rw [show ((k : ℝ) + 1) - (k : ℝ) = 1 by ring, sobolevIntervalConst_one] at hbound
  exact hbound.trans <| (mul_le_mul_of_nonneg_left hnorm_sqrt (Real.sqrt_nonneg 2)).trans
    (Real.sqrt_mul zero_le_two _).symm.le

/-- **One-dimensional Lions `L^∞` local-energy bound on `H¹(ℝ)`**:
almost everywhere on `ℝ`, `|u(x)| ≤ √(2 sup_y ∫_{B(y, 1)} (u² + (u')²))`. -/
theorem ae_abs_h1ValueL_le_sqrt_iSup_closedBall (u : W1p (volume : Measure ℝ) ⊤ 2) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      |h1ValueL u x| ≤ Real.sqrt (2 *
        ⨆ y : ℝ, ∫ t in closedBall y 1, (h1ValueL u t ^ 2 + h1DerivL u t ^ 2)) := by
  set M := Real.sqrt (2 * ⨆ y : ℝ, ∫ t in closedBall y 1, (h1ValueL u t ^ 2 + h1DerivL u t ^ 2))
  have hnull_k : ∀ k : ℤ,
      volume ({x : ℝ | ¬ |h1ValueL u x| ≤ M} ∩ Ioo (k : ℝ) (k + 1)) = 0 := fun k ↦ by
    have hk := ae_abs_h1ValueL_le_on_unit_Ioo u k
    rwa [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hk
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_)
    (measure_union_null ((Set.countable_range (Int.cast : ℤ → ℝ)).measure_zero volume)
      (measure_iUnion_null hnull_k))
  exact (em (x ∈ Set.range (Int.cast : ℤ → ℝ))).elim Or.inl fun hInt ↦ Or.inr <| mem_iUnion.mpr
    ⟨⌊x⌋, hx, lt_of_le_of_ne (Int.floor_le x) fun heq ↦ hInt ⟨⌊x⌋, heq⟩, Int.lt_floor_add_one x⟩

/-- **One-dimensional Lions vanishing inequality on `H¹(ℝ)`**:
for `q > 0`, `∫ |u|^{q+2} ≤ 2^{q/2} (sup_y ∫_{B(y, 1)} (u² + (u')²))^{q/2} ‖u‖_{L²}²`. -/
theorem integral_rpow_h1ValueL_le_iSup_closedBall (u : W1p (volume : Measure ℝ) ⊤ 2) {q : ℝ}
    (hq : 0 < q) :
    ∫ x, |h1ValueL u x| ^ (q + 2) ≤ (2 : ℝ) ^ (q / 2) *
      (⨆ y : ℝ, ∫ x in closedBall y 1, (h1ValueL u x ^ 2 + h1DerivL u x ^ 2)) ^ (q / 2) *
      ‖h1ValueL u‖ ^ 2 := by
  set E := ⨆ y : ℝ, ∫ x in closedBall y 1, (h1ValueL u x ^ 2 + h1DerivL u x ^ 2)
  have hE_nn : 0 ≤ E := le_trans (setIntegral_nonneg measurableSet_closedBall fun _ _ ↦
    add_nonneg (sq_nonneg _) (sq_nonneg _)) (le_ciSup (bddAbove_setIntegral_closedBall_h1 u) 0)
  have hrpow_eq : Real.sqrt (2 * E) ^ q = (2 : ℝ) ^ (q / 2) * E ^ (q / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), one_div_mul_eq_div,
      Real.mul_rpow zero_le_two hE_nn]
  have hle : (fun x ↦ |h1ValueL u x| ^ (q + 2)) ≤ᵐ[volume]
      fun x ↦ ((2 : ℝ) ^ (q / 2) * E ^ (q / 2)) * h1ValueL u x ^ 2 :=
    (ae_abs_h1ValueL_le_sqrt_iSup_closedBall u).mono fun x hx ↦ by
      dsimp only; rw [rpow_add_two_eq (abs_nonneg _) hq.le, sq_abs, ← hrpow_eq]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hx hq.le) (sq_nonneg _)
  have hint : Integrable (fun x ↦ |h1ValueL u x| ^ (q + 2)) volume :=
    ((integrable_sq_lp (h1ValueL u)).const_mul ((2 : ℝ) ^ (q / 2) * E ^ (q / 2))).mono'
      ((Lp.aestronglyMeasurable (h1ValueL u)).norm.aemeasurable.pow_const
        (q + 2)).aestronglyMeasurable
      (hle.mono fun _ hx ↦ by
        rwa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)])
  exact (integral_mono_ae hint ((integrable_sq_lp (h1ValueL u)).const_mul _) hle).trans_eq
    (by rw [integral_const_mul, integral_sq_lp])

/-- **One-dimensional Lions `L^∞` local-energy jet bound on `EnergySpace`**:
almost everywhere on `ℝ`, `‖jet1 u x‖ ≤ √(8 sup_y ∫_{B(y, 1)} σ(u))`. -/
theorem ae_norm_jet1_le_sqrt_iSup_closedBall (u : EnergySpace) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      ‖jet1 u x‖ ≤ Real.sqrt (8 * ⨆ y : ℝ, ∫ t in closedBall y 1, sigmaDensity u t) := by
  set S := ⨆ y : ℝ, ∫ t in closedBall y 1, sigmaDensity u t
  have hS_nn : 0 ≤ S := le_trans (setIntegral_nonneg measurableSet_closedBall fun t _ ↦
    sigmaDensity_nonneg u t) (le_ciSup (bddAbove_setIntegral_closedBall_sigma u) 0)
  have hcomp : ∀ (w : W1p volume ⊤ 2),
      (∀ t, h1ValueL w t ^ 2 + h1DerivL w t ^ 2 ≤ sigmaDensity u t) →
      ∀ᵐ x ∂volume, h1ValueL w x ^ 2 ≤ 2 * S := fun w hw ↦ by
    have hsup : ⨆ y : ℝ, ∫ t in closedBall y 1, (h1ValueL w t ^ 2 + h1DerivL w t ^ 2) ≤ S :=
      ciSup_le fun y ↦ (setIntegral_mono_on
        ((integrable_sq_lp (h1ValueL w)).add (integrable_sq_lp _)).integrableOn
        (integrable_sigmaDensity u).integrableOn measurableSet_closedBall fun t _ ↦ hw t).trans
        (le_ciSup (bddAbove_setIntegral_closedBall_sigma u) y)
    refine (ae_abs_h1ValueL_le_sqrt_iSup_closedBall w).mono fun x hx ↦ ?_
    have hpow := pow_le_pow_left₀ (abs_nonneg _)
      (hx.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsup zero_le_two))) 2
    rwa [sq_abs, Real.sq_sqrt (by positivity)] at hpow
  have h1 := hcomp (h2ToH1L u.fst) fun t ↦ by
    rw [← h2ValueL_apply, ← h2DerivL_apply, sigmaDensity_def]
    nlinarith [sq_nonneg (h2ValueL u.snd t), sq_nonneg (h2DerivL u.snd t),
      sq_nonneg (h2SecondDerivL u.fst t), sq_nonneg (h2SecondDerivL u.snd t)]
  have h2 := hcomp (h2DerivToH1L u.fst) fun t ↦ by
    rw [h1ValueL_h2DerivToH1L, h1DerivL_h2DerivToH1L, sigmaDensity_def]
    nlinarith [sq_nonneg (h2ValueL u.fst t), sq_nonneg (h2ValueL u.snd t),
      sq_nonneg (h2DerivL u.snd t), sq_nonneg (h2SecondDerivL u.snd t)]
  have h3 := hcomp (h2ToH1L u.snd) fun t ↦ by
    rw [← h2ValueL_apply, ← h2DerivL_apply, sigmaDensity_def]
    nlinarith [sq_nonneg (h2ValueL u.fst t), sq_nonneg (h2DerivL u.fst t),
      sq_nonneg (h2SecondDerivL u.fst t), sq_nonneg (h2SecondDerivL u.snd t)]
  have h4 := hcomp (h2DerivToH1L u.snd) fun t ↦ by
    rw [h1ValueL_h2DerivToH1L, h1DerivL_h2DerivToH1L, sigmaDensity_def]
    nlinarith [sq_nonneg (h2ValueL u.fst t), sq_nonneg (h2DerivL u.fst t),
      sq_nonneg (h2ValueL u.snd t), sq_nonneg (h2SecondDerivL u.fst t)]
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  rw [← h2ValueL_apply] at hx1 hx3; rw [h1ValueL_h2DerivToH1L] at hx2 hx4
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr <| by rw [norm_sq_jet1]; linarith

/-- **One-dimensional Lions vanishing inequality for `jet1` on `EnergySpace`**:
for `q > 0`, `∫ ‖jet1 u x‖^{q+2} ≤ 8^{q/2 + 1} (sup_y ∫_{B(y, 1)} σ(u))^{q/2} ‖u‖²`. -/
theorem integral_norm_jet1_rpow_le_iSup_closedBall (u : EnergySpace) {q : ℝ} (hq : 0 < q) :
    ∫ x, ‖jet1 u x‖ ^ (q + 2) ≤ (8 : ℝ) ^ (q / 2 + 1) *
      (⨆ y : ℝ, ∫ x in closedBall y 1, sigmaDensity u x) ^ (q / 2) * ‖u‖ ^ 2 := by
  set S := ⨆ y : ℝ, ∫ x in closedBall y 1, sigmaDensity u x
  have hS_nn : 0 ≤ S := le_trans (setIntegral_nonneg measurableSet_closedBall fun t _ ↦
    sigmaDensity_nonneg u t) (le_ciSup (bddAbove_setIntegral_closedBall_sigma u) 0)
  have hrpow_eq : Real.sqrt (8 * S) ^ q = (8 : ℝ) ^ (q / 2) * S ^ (q / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), one_div_mul_eq_div,
      Real.mul_rpow (by norm_num) hS_nn]
  have hle : (fun x ↦ ‖jet1 u x‖ ^ (q + 2)) ≤ᵐ[volume]
      fun x ↦ ((8 : ℝ) ^ (q / 2) * S ^ (q / 2)) * sigmaDensity u x :=
    (ae_norm_jet1_le_sqrt_iSup_closedBall u).mono fun x hx ↦ by
      dsimp only; rw [rpow_add_two_eq (norm_nonneg _) hq.le, ← hrpow_eq]
      exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hx hq.le)
        (norm_sq_jet1_le_sigmaDensity u x) (sq_nonneg _) (Real.rpow_nonneg (Real.sqrt_nonneg _) q)
  have h8 : (8 : ℝ) ^ (q / 2) ≤ (8 : ℝ) ^ (q / 2 + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hint_le := (integral_mono_ae (integrable_norm_jet1_rpow hq.le u)
    ((integrable_sigmaDensity u).const_mul _) hle).trans_eq
    (by rw [integral_const_mul, integral_sigmaDensity_eq_norm_sq])
  exact hint_le.trans (by gcongr)

/-! ### Section 3: Weak Sequential Compactness & Local Rellich Compactness on `EnergySpace` -/

/-- Reflexivity of `EnergySpace = H²(ℝ) × H²(ℝ)`. -/
theorem surjective_inclusionInDoubleDual_energySpace :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ EnergySpace) := by
  have hH2 := Wkp.surjective_inclusionInDoubleDual (mu := (volume : Measure ℝ))
    (Omega := ⊤) (p := 2) (by norm_num) (by simp) 2
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ H2R H2R).surjective_inclusionInDoubleDual_iff.mpr
    (Prod.surjective_inclusionInDoubleDual hH2 hH2)

/-- **Weak sequential compactness on `EnergySpace`**: every norm-bounded sequence admits a weakly
convergent subsequence. -/
theorem exists_subseq_tendsto_weak_energySpace {u : ℕ → EnergySpace} {M : ℝ}
    (hbdd : ∀ n, ‖u n‖ ≤ M) :
    ∃ (u₀ : EnergySpace) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ EnergySpace (u (φ k))) atTop
        (𝓝 (toWeakSpace ℝ EnergySpace u₀)) :=
  TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure (𝕜 := ℝ) (E := EnergySpace)
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded surjective_inclusionInDoubleDual_energySpace
      (isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨n, rfl⟩; exact hbdd n⟩))
    (fun n ↦ mem_range_self n)

private def bωLinearForm (a b c a₂ b₂ c₂ ω : ℝ) (v : EnergySpace) : EnergySpace →L[ℝ] ℝ :=
  let φ₁ := (innerSL ℝ (h2ValueL v.fst)).comp (h2ValueL.comp energyFstL) -
    c • (innerSL ℝ (h2DerivL v.fst)).comp (h2DerivL.comp energyFstL) +
    c₂ • (innerSL ℝ (h2SecondDerivL v.fst)).comp (h2SecondDerivL.comp energyFstL)
  let φ₂ := (innerSL ℝ (h2ValueL v.snd)).comp (h2ValueL.comp energySndL) -
    a • (innerSL ℝ (h2DerivL v.snd)).comp (h2DerivL.comp energySndL) +
    a₂ • (innerSL ℝ (h2SecondDerivL v.snd)).comp (h2SecondDerivL.comp energySndL)
  let ψ₀ := (innerSL ℝ (h2ValueL v.snd)).comp (h2ValueL.comp energyFstL) +
    (innerSL ℝ (h2ValueL v.fst)).comp (h2ValueL.comp energySndL)
  let ψ₁ := (innerSL ℝ (h2DerivL v.snd)).comp (h2DerivL.comp energyFstL) +
    (innerSL ℝ (h2DerivL v.fst)).comp (h2DerivL.comp energySndL)
  let ψ₂ := (innerSL ℝ (h2SecondDerivL v.snd)).comp (h2SecondDerivL.comp energyFstL) +
    (innerSL ℝ (h2SecondDerivL v.fst)).comp (h2SecondDerivL.comp energySndL)
  φ₁ + φ₂ - ω • (ψ₀ + b • ψ₁ + b₂ • ψ₂)

private lemma bωLinearForm_apply (a b c a₂ b₂ c₂ ω : ℝ) (v w : EnergySpace) :
    bωLinearForm a b c a₂ b₂ c₂ ω v w = Bω a b c a₂ b₂ c₂ ω w v := by
  simp only [bωLinearForm, Bω_def, add_apply, sub_apply, smul_apply, comp_apply,
    innerSL_apply_apply, smul_eq_mul]
  rw [energyFstL_apply, energySndL_apply, real_inner_comm (h2ValueL v.fst),
    real_inner_comm (h2DerivL v.fst), real_inner_comm (h2SecondDerivL v.fst),
    real_inner_comm (h2ValueL v.snd), real_inner_comm (h2DerivL v.snd),
    real_inner_comm (h2SecondDerivL v.snd), real_inner_comm (h2ValueL v.snd) (h2ValueL w.fst),
    real_inner_comm (h2ValueL v.fst) (h2ValueL w.snd),
    real_inner_comm (h2DerivL v.snd) (h2DerivL w.fst),
    real_inner_comm (h2DerivL v.fst) (h2DerivL w.snd),
    real_inner_comm (h2SecondDerivL v.snd) (h2SecondDerivL w.fst),
    real_inner_comm (h2SecondDerivL v.fst) (h2SecondDerivL w.snd)]; ring

/-- Weak continuity of the bilinear form `Bω` in its first argument. -/
theorem tendsto_Bω_of_tendsto_weak (a b c a₂ b₂ c₂ ω : ℝ) {u : ℕ → EnergySpace} {u₀ : EnergySpace}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ EnergySpace (u n)) atTop
      (𝓝 (toWeakSpace ℝ EnergySpace u₀))) (v : EnergySpace) :
    Tendsto (fun n ↦ Bω a b c a₂ b₂ c₂ ω (u n) v) atTop (𝓝 (Bω a b c a₂ b₂ c₂ ω u₀ v)) := by
  have h := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw)
    (bωLinearForm a b c a₂ b₂ c₂ ω v)
  rw [bωLinearForm_apply] at h; exact h.congr fun n ↦ bωLinearForm_apply a b c a₂ b₂ c₂ ω v (u n)

/-- **Weak lower semicontinuity of `Iω`**: whenever `Iω` is nonnegative, `u n ⇀ u₀` and
`Iω (u n) → L` imply `Iω u₀ ≤ L`. -/
theorem Iω_le_liminf_of_tendsto_weak {a b c a₂ b₂ c₂ ω : ℝ}
    (hnonneg : ∀ w, 0 ≤ Iω a b c a₂ b₂ c₂ ω w) {u : ℕ → EnergySpace} {u₀ : EnergySpace}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ EnergySpace (u n)) atTop
      (𝓝 (toWeakSpace ℝ EnergySpace u₀))) {L : ℝ}
    (hL : Tendsto (fun n ↦ Iω a b c a₂ b₂ c₂ ω (u n)) atTop (𝓝 L)) :
    Iω a b c a₂ b₂ c₂ ω u₀ ≤ L := by
  have hcomb := (hL.sub ((tendsto_Bω_of_tendsto_weak a b c a₂ b₂ c₂ ω hw u₀).const_mul 2)).add
    (tendsto_const_nhds (x := Iω a b c a₂ b₂ c₂ ω u₀))
  rw [show L - 2 * Bω a b c a₂ b₂ c₂ ω u₀ u₀ + Iω a b c a₂ b₂ c₂ ω u₀ =
      L - Iω a b c a₂ b₂ c₂ ω u₀ by rw [Bω_self]; ring] at hcomb
  linarith [ge_of_tendsto' (hcomb.congr fun n ↦ (Iω_sub a b c a₂ b₂ c₂ ω (u n) u₀).symm)
    fun n ↦ hnonneg (u n - u₀)]

private lemma norm_sq_restrict_lowerOrder_eq_setIntegral (R : ℝ) (w : H2R) :
    ‖Wkp.lowerOrderL (mu := (volume : Measure ℝ)) (Omega := ⟨Ioo (-R) R, isOpen_Ioo⟩) (p := 2) 1
        (Wkp.restrictL (le_top : (⟨Ioo (-R) R, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) 2 w)‖ ^ 2 =
      ∫ x in Ioo (-R) R, (h2ValueL w x ^ 2 + h2DerivL w x ^ 2) := by
  let Ω : Opens ℝ := ⟨Ioo (-R) R, isOpen_Ioo⟩
  let u₁ : W1p volume Ω 2 := W1p.restrictL (le_top : Ω ≤ ⊤) (h2ToH1L w)
  have heq : (Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := 2) 1
      (Wkp.restrictL (le_top : Ω ≤ ⊤) 2 w) : W1p volume Ω 2) = u₁ := by
    rw [Wkp.lowerOrderL_apply, Wkp.lowerOrder_restrictL, Wkp.restrictL_one]
    exact congrArg (W1p.restrictL (le_top : Ω ≤ ⊤)) (h2ToH1L_eq_lowerOrder w).symm
  have hnorm : ‖Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := 2) 1
      (Wkp.restrictL (le_top : Ω ≤ ⊤) 2 w)‖ = ‖u₁‖ := congrArg norm heq
  rw [hnorm, W1p.norm_sq_eq_setIntegral_Ioo u₁]; refine integral_congr_ae ?_
  filter_upwards [W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (h2ToH1L w),
    W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) (h2ToH1L w)] with x hx1 hx2
  rw [hx1, hx2, h2ValueL_apply, h2DerivL_apply, coeFn_h1ValueL, coeFn_h1DerivL]

/-- **Local Rellich compactness of `jet1` on `EnergySpace`**: weak convergence `u n ⇀ u₀` implies
strong `L²` convergence of `jet1 (u n - u₀)` on every bounded closed ball `closedBall 0 R`. -/
theorem tendsto_setIntegral_jet1_sub_of_tendsto_weak {u : ℕ → EnergySpace} {u₀ : EnergySpace}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ EnergySpace (u n)) atTop
      (𝓝 (toWeakSpace ℝ EnergySpace u₀))) (R : ℝ) (hR : 0 < R) :
    Tendsto (fun n ↦ ∫ x in closedBall (0 : ℝ) R, ‖jet1 (u n - u₀) x‖ ^ 2) atTop (𝓝 0) := by
  let Ω : Opens ℝ := ⟨Ioo (-R) R, isOpen_Ioo⟩
  let T := (Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := 2) 1).comp
    (Wkp.restrictL (le_top : Ω ≤ ⊤) 2)
  have hdp_T : T.IsDunfordPettis := (Wkp.isCompactOperator_lowerOrderL_interval (a := -R) (b := R)
    (p := 2) (by simp) (by linarith) 1).isDunfordPettis.comp_clm (Wkp.restrictL (le_top : Ω ≤ ⊤) 2)
  have ht : ∀ L : EnergySpace →L[ℝ] H2R, Tendsto (fun n ↦ ‖(T.comp L) (u n - u₀)‖ ^ 2) atTop
      (𝓝 0) := fun L ↦ by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), ← map_sub] using
      (tendsto_iff_norm_sub_tendsto_zero.mp
        (ContinuousLinearMap.isDunfordPettis_def.mp (hdp_T.comp_clm L) hw)).pow 2
  have hsum : Tendsto (fun n ↦ ‖(T.comp energyFstL) (u n - u₀)‖ ^ 2 +
      ‖(T.comp energySndL) (u n - u₀)‖ ^ 2) atTop (𝓝 0) := by
    simpa only [add_zero] using (ht energyFstL).add (ht energySndL)
  refine hsum.congr fun n ↦ ?_
  set w := u n - u₀
  rw [show closedBall (0 : ℝ) R = Icc (-R) R by rw [Real.closedBall_eq_Icc, zero_sub, zero_add],
    integral_Icc_eq_integral_Ioo]
  have hK₁_eq : ‖(T.comp energyFstL) w‖ ^ 2 =
      ∫ x in Ioo (-R) R, (h2ValueL w.fst x ^ 2 + h2DerivL w.fst x ^ 2) := by
    change ‖Wkp.lowerOrderL 1 (Wkp.restrictL (le_top : Ω ≤ ⊤) 2 (energyFstL w))‖ ^ 2 = _
    rw [energyFstL_apply]; exact norm_sq_restrict_lowerOrder_eq_setIntegral R w.fst
  have hK₂_eq : ‖(T.comp energySndL) w‖ ^ 2 =
      ∫ x in Ioo (-R) R, (h2ValueL w.snd x ^ 2 + h2DerivL w.snd x ^ 2) := by
    change ‖Wkp.lowerOrderL 1 (Wkp.restrictL (le_top : Ω ≤ ⊤) 2 (energySndL w))‖ ^ 2 = _
    rw [energySndL_apply]; exact norm_sq_restrict_lowerOrder_eq_setIntegral R w.snd
  have hint₁ : IntegrableOn (fun x ↦ h2ValueL w.fst x ^ 2 + h2DerivL w.fst x ^ 2) (Ioo (-R) R)
      volume := ((integrable_sq_lp _).add (integrable_sq_lp _)).integrableOn
  have hint₂ : IntegrableOn (fun x ↦ h2ValueL w.snd x ^ 2 + h2DerivL w.snd x ^ 2) (Ioo (-R) R)
      volume := ((integrable_sq_lp _).add (integrable_sq_lp _)).integrableOn
  rw [hK₁_eq, hK₂_eq, ← integral_add hint₁ hint₂]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only; rw [norm_sq_jet1]; ring

/-! ### Section 4: Smooth Cutoff Multiplication on `H2R` and `EnergySpace` -/

section Cutoffs
variable {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcpt : HasCompactSupport φ)

/-- Multiplication of `u ∈ H²(ℝ)` by a smooth compactly supported cutoff `φ : ℝ → ℝ`. -/
def mulCutoffH2 (u : H2R) : H2R :=
  (Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hφ hcpt u).choose

/-- Almost-everywhere value formula for `mulCutoffH2`: `(φ u)(x) = φ(x) u(x)`. -/
theorem h2ValueL_mulCutoffH2_ae (u : H2R) :
    (h2ValueL (mulCutoffH2 hφ hcpt u) : ℝ → ℝ) =ᵐ[volume] fun x ↦ φ x * h2ValueL u x := by
  filter_upwards [((Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hφ hcpt u).choose_spec
    ).filter_mono (ae_mono restrict_top_volume_eq.ge)] with x hx
  rw [coeFn_h2ValueL, coeFn_h2ValueL]; exact hx

/-- Almost-everywhere first-derivative Leibniz formula `(φ u)' = φ u' + φ' u`. -/
theorem h2DerivL_mulCutoffH2_ae (u : H2R) :
    (h2DerivL (mulCutoffH2 hφ hcpt u) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ φ x * h2DerivL u x + deriv φ x * h2ValueL u x := by
  have hval : (Wkp.value 1 (Wkp.lowerOrder 1 (mulCutoffH2 hφ hcpt u)) : ℝ → ℝ) =ᵐ[
      (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun x ↦ φ x * Wkp.value 1 (Wkp.lowerOrder 1 u) x := by
    rw [← Wkp.value_succ 1, ← Wkp.value_succ 1]
    exact (Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hφ hcpt u).choose_spec
  filter_upwards [(Wkp.iteratedGradient_zero_ae_eq_of_value_ae_eq_mul hφ hval).filter_mono
    (ae_mono restrict_top_volume_eq.ge)] with x hx
  have h1 : ∀ w : H2R, h2DerivL w x = Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) x := fun w ↦ by
    rw [h2DerivL_apply, coeFn_h1DerivL, h2ToH1L_eq_lowerOrder, Wkp.iteratedGradient_zero]
  rw [h1, hx, ← h1 u, ← Wkp.value_succ 1, ← coeFn_h2ValueL, gradient_eq_deriv',
    smul_eq_mul, smul_eq_mul, mul_comm (h2ValueL u x)]

/-- Almost-everywhere second-derivative Leibniz formula `(φ u)'' = φ u'' + 2 φ' u' + φ'' u`. -/
theorem h2SecondDerivL_mulCutoffH2_ae (u : H2R) :
    (h2SecondDerivL (mulCutoffH2 hφ hcpt u) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ φ x * h2SecondDerivL u x + 2 * deriv φ x * h2DerivL u x +
        deriv (deriv φ) x * h2ValueL u x := by
  have hval : (Wkp.value 2 (mulCutoffH2 hφ hcpt u) : ℝ → ℝ) =ᵐ[
      (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)] fun x ↦ φ x * Wkp.value 2 u x :=
    (Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hφ hcpt u).choose_spec
  have hgrad_eq : (∇ φ) = deriv φ := funext fun _ ↦ gradient_eq_deriv'
  filter_upwards [h2SecondDerivL_ae (mulCutoffH2 hφ hcpt u), h2SecondDerivL_ae u,
    (Wkp.iteratedGradient_one_ae_eq_of_value_ae_eq_mul hφ hval).filter_mono
      (ae_mono restrict_top_volume_eq.ge)] with x hw2 hu2 hx
  have hder : h2DerivL u x = Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x := by
    rw [h2DerivL_apply, coeFn_h1DerivL, h2ToH1L_eq_lowerOrder, Wkp.iteratedGradient_zero]
  have heval := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hx
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    RCLike.inner_apply, conj_trivial, one_mul, smul_eq_mul, hgrad_eq, fderiv_apply_one_eq_deriv,
    ← coeFn_h2ValueL, ← hder] at heval
  rw [hw2, heval, ← hu2]; ring

/-- Componentwise multiplication of `u ∈ EnergySpace` by a smooth compactly supported cutoff `φ`. -/
def mulCutoffEnergy (u : EnergySpace) : EnergySpace :=
  energyMk (mulCutoffH2 hφ hcpt u.fst) (mulCutoffH2 hφ hcpt u.snd)

/-- Definitional unfolding of `mulCutoffEnergy`. -/
theorem mulCutoffEnergy_def (u : EnergySpace) :
    mulCutoffEnergy hφ hcpt u = energyMk (mulCutoffH2 hφ hcpt u.fst) (mulCutoffH2 hφ hcpt u.snd) :=
  (rfl)

/-- First component of `mulCutoffEnergy`. -/
theorem mulCutoffEnergy_fst (u : EnergySpace) :
    (mulCutoffEnergy hφ hcpt u).fst = mulCutoffH2 hφ hcpt u.fst := energyMk_fst _ _

/-- Second component of `mulCutoffEnergy`. -/
theorem mulCutoffEnergy_snd (u : EnergySpace) :
    (mulCutoffEnergy hφ hcpt u).snd = mulCutoffH2 hφ hcpt u.snd := energyMk_snd _ _

/-- Complementary cutoff `(1 - φ) u = u - φ u` on `EnergySpace`. -/
def mulOneSubCutoffEnergy (u : EnergySpace) : EnergySpace := u - mulCutoffEnergy hφ hcpt u

/-- Definitional unfolding of `mulOneSubCutoffEnergy`. -/
theorem mulOneSubCutoffEnergy_def (u : EnergySpace) :
    mulOneSubCutoffEnergy hφ hcpt u = u - mulCutoffEnergy hφ hcpt u := (rfl)

/-- First component of `mulOneSubCutoffEnergy`. -/
theorem mulOneSubCutoffEnergy_fst (u : EnergySpace) :
    (mulOneSubCutoffEnergy hφ hcpt u).fst = u.fst - mulCutoffH2 hφ hcpt u.fst :=
  congrArg (u.fst - ·) (mulCutoffEnergy_fst hφ hcpt u)

/-- Second component of `mulOneSubCutoffEnergy`. -/
theorem mulOneSubCutoffEnergy_snd (u : EnergySpace) :
    (mulOneSubCutoffEnergy hφ hcpt u).snd = u.snd - mulCutoffH2 hφ hcpt u.snd :=
  congrArg (u.snd - ·) (mulCutoffEnergy_snd hφ hcpt u)

/-- Exact partition of unity `φ u + (1 - φ) u = u` on `EnergySpace`. -/
theorem mulCutoffEnergy_add_mulOneSubCutoffEnergy (u : EnergySpace) :
    mulCutoffEnergy hφ hcpt u + mulOneSubCutoffEnergy hφ hcpt u = u := add_sub_cancel _ _

private lemma ae_oneSub_h2 (w : H2R) :
    ∀ᵐ x ∂volume, h2ValueL (w - mulCutoffH2 hφ hcpt w) x = (1 - φ x) * h2ValueL w x ∧
      h2DerivL (w - mulCutoffH2 hφ hcpt w) x =
        (1 - φ x) * h2DerivL w x + -deriv φ x * h2ValueL w x ∧
      h2SecondDerivL (w - mulCutoffH2 hφ hcpt w) x = (1 - φ x) * h2SecondDerivL w x +
        2 * -deriv φ x * h2DerivL w x + -deriv (deriv φ) x * h2ValueL w x := by
  rw [map_sub, map_sub, map_sub]
  filter_upwards [Lp.coeFn_sub (h2ValueL w) (h2ValueL (mulCutoffH2 hφ hcpt w)),
    h2ValueL_mulCutoffH2_ae hφ hcpt w,
    Lp.coeFn_sub (h2DerivL w) (h2DerivL (mulCutoffH2 hφ hcpt w)),
    h2DerivL_mulCutoffH2_ae hφ hcpt w,
    Lp.coeFn_sub (h2SecondDerivL w) (h2SecondDerivL (mulCutoffH2 hφ hcpt w)),
    h2SecondDerivL_mulCutoffH2_ae hφ hcpt w] with x hs0 hm0 hs1 hm1 hs2 hm2
  exact ⟨by rw [hs0, Pi.sub_apply, hm0]; ring, by rw [hs1, Pi.sub_apply, hm1]; ring,
    by rw [hs2, Pi.sub_apply, hm2]; ring⟩

private lemma sq_leibniz_one_le {c0 c1 M0 M1 a b : ℝ} (hc0 : |c0| ≤ M0) (hc1 : |c1| ≤ M1) :
    (c0 * a) ^ 2 + (c0 * b + c1 * a) ^ 2 ≤ (2 * M0 ^ 2 + 2 * M1 ^ 2) * (a ^ 2 + b ^ 2) := by
  have h0 : c0 ^ 2 ≤ M0 ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc0 2
  have h1 : c1 ^ 2 ≤ M1 ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc1 2
  nlinarith [mul_le_mul_of_nonneg_right h0 (sq_nonneg a),
    mul_le_mul_of_nonneg_right h0 (sq_nonneg b), mul_le_mul_of_nonneg_right h1 (sq_nonneg a),
    sq_nonneg (c0 * b - c1 * a), sq_nonneg b, sq_nonneg M1]

private lemma sq_leibniz_two_le {c0 c1 c2 M0 M1 M2 a b d : ℝ} (hc0 : |c0| ≤ M0) (hc1 : |c1| ≤ M1)
    (hc2 : |c2| ≤ M2) : (c0 * a) ^ 2 + (c0 * b + c1 * a) ^ 2 +
      (c0 * d + 2 * c1 * b + c2 * a) ^ 2 ≤
      (3 * M0 ^ 2 + 12 * M1 ^ 2 + 3 * M2 ^ 2) * (a ^ 2 + b ^ 2 + d ^ 2) := by
  have h0 : c0 ^ 2 ≤ M0 ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc0 2
  have h1 : c1 ^ 2 ≤ M1 ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc1 2
  have h2 : c2 ^ 2 ≤ M2 ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc2 2
  nlinarith [mul_le_mul_of_nonneg_right h0 (sq_nonneg a),
    mul_le_mul_of_nonneg_right h0 (sq_nonneg b), mul_le_mul_of_nonneg_right h0 (sq_nonneg d),
    mul_le_mul_of_nonneg_right h1 (sq_nonneg a), mul_le_mul_of_nonneg_right h1 (sq_nonneg b),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg a), sq_nonneg (c0 * b - c1 * a),
    sq_nonneg (c0 * d - 2 * c1 * b), sq_nonneg (2 * c1 * b - c2 * a), sq_nonneg (c2 * a - c0 * d),
    sq_nonneg a, sq_nonneg b, sq_nonneg d, sq_nonneg M0, sq_nonneg M1, sq_nonneg M2]

private lemma ae_cutoff_h2 (w : H2R) :
    ∀ᵐ x ∂volume, h2ValueL (mulCutoffH2 hφ hcpt w) x = φ x * h2ValueL w x ∧
      h2DerivL (mulCutoffH2 hφ hcpt w) x = φ x * h2DerivL w x + deriv φ x * h2ValueL w x ∧
      h2SecondDerivL (mulCutoffH2 hφ hcpt w) x = φ x * h2SecondDerivL w x +
        2 * deriv φ x * h2DerivL w x + deriv (deriv φ) x * h2ValueL w x := by
  filter_upwards [h2ValueL_mulCutoffH2_ae hφ hcpt w, h2DerivL_mulCutoffH2_ae hφ hcpt w,
    h2SecondDerivL_mulCutoffH2_ae hφ hcpt w] with _ h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Pointwise a.e. bound on `sigmaDensity (mulCutoffEnergy hφ hcpt u)`. -/
theorem sigmaDensity_mulCutoffEnergy_ae_le {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ x, |φ x| ≤ M₀)
    (hM₁ : ∀ x, |deriv φ x| ≤ M₁) (hM₂ : ∀ x, |deriv (deriv φ) x| ≤ M₂) (u : EnergySpace) :
    ∀ᵐ x ∂(volume : Measure ℝ), sigmaDensity (mulCutoffEnergy hφ hcpt u) x ≤
      (3 * M₀ ^ 2 + 12 * M₁ ^ 2 + 3 * M₂ ^ 2) * sigmaDensity u x := by
  filter_upwards [ae_cutoff_h2 hφ hcpt u.fst, ae_cutoff_h2 hφ hcpt u.snd]
    with x ⟨hv1, hd1, hs1⟩ ⟨hv2, hd2, hs2⟩
  rw [sigmaDensity_def, sigmaDensity_def, mulCutoffEnergy_fst, mulCutoffEnergy_snd,
    hv1, hd1, hs1, hv2, hd2, hs2]
  linarith [sq_leibniz_two_le (a := h2ValueL u.fst x) (b := h2DerivL u.fst x)
      (d := h2SecondDerivL u.fst x) (hM₀ x) (hM₁ x) (hM₂ x),
    sq_leibniz_two_le (a := h2ValueL u.snd x) (b := h2DerivL u.snd x)
      (d := h2SecondDerivL u.snd x) (hM₀ x) (hM₁ x) (hM₂ x)]

/-- Pointwise a.e. bound on `sigmaDensity (mulOneSubCutoffEnergy hφ hcpt u)`. -/
theorem sigmaDensity_mulOneSubCutoffEnergy_ae_le {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ x, |φ x| ≤ M₀)
    (hM₁ : ∀ x, |deriv φ x| ≤ M₁) (hM₂ : ∀ x, |deriv (deriv φ) x| ≤ M₂) (u : EnergySpace) :
    ∀ᵐ x ∂(volume : Measure ℝ), sigmaDensity (mulOneSubCutoffEnergy hφ hcpt u) x ≤
      (3 * (1 + M₀) ^ 2 + 12 * M₁ ^ 2 + 3 * M₂ ^ 2) * sigmaDensity u x := by
  filter_upwards [ae_oneSub_h2 hφ hcpt u.fst, ae_oneSub_h2 hφ hcpt u.snd]
    with x ⟨hv1, hd1, hs1⟩ ⟨hv2, hd2, hs2⟩
  have h1sub : |1 - φ x| ≤ 1 + M₀ := (abs_sub 1 (φ x)).trans (by rw [abs_one]; linarith [hM₀ x])
  have hm1 : |-deriv φ x| ≤ M₁ := by rw [abs_neg]; exact hM₁ x
  have hm2 : |-deriv (deriv φ) x| ≤ M₂ := by rw [abs_neg]; exact hM₂ x
  rw [sigmaDensity_def, sigmaDensity_def, mulOneSubCutoffEnergy_fst, mulOneSubCutoffEnergy_snd,
    hv1, hd1, hs1, hv2, hd2, hs2]
  linarith [sq_leibniz_two_le (a := h2ValueL u.fst x) (b := h2DerivL u.fst x)
      (d := h2SecondDerivL u.fst x) h1sub hm1 hm2,
    sq_leibniz_two_le (a := h2ValueL u.snd x) (b := h2DerivL u.snd x)
      (d := h2SecondDerivL u.snd x) h1sub hm1 hm2]

/-- Pointwise a.e. jet norm-squared bound for `mulCutoffEnergy`. -/
theorem norm_sq_jet1_mulCutoffEnergy_ae_le {M₀ M₁ : ℝ} (hM₀ : ∀ x, |φ x| ≤ M₀)
    (hM₁ : ∀ x, |deriv φ x| ≤ M₁) (u : EnergySpace) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      ‖jet1 (mulCutoffEnergy hφ hcpt u) x‖ ^ 2 ≤ (2 * M₀ ^ 2 + 2 * M₁ ^ 2) * ‖jet1 u x‖ ^ 2 := by
  filter_upwards [ae_cutoff_h2 hφ hcpt u.fst, ae_cutoff_h2 hφ hcpt u.snd]
    with x ⟨hv1, hd1, _⟩ ⟨hv2, hd2, _⟩
  rw [norm_sq_jet1, norm_sq_jet1, mulCutoffEnergy_fst, mulCutoffEnergy_snd, hv1, hd1, hv2, hd2]
  linarith [sq_leibniz_one_le (a := h2ValueL u.fst x) (b := h2DerivL u.fst x) (hM₀ x) (hM₁ x),
    sq_leibniz_one_le (a := h2ValueL u.snd x) (b := h2DerivL u.snd x) (hM₀ x) (hM₁ x)]

/-- Pointwise a.e. jet norm-squared bound for `mulOneSubCutoffEnergy`. -/
theorem norm_sq_jet1_mulOneSubCutoffEnergy_ae_le {M₀ M₁ : ℝ} (hM₀ : ∀ x, |φ x| ≤ M₀)
    (hM₁ : ∀ x, |deriv φ x| ≤ M₁) (u : EnergySpace) :
    ∀ᵐ x ∂(volume : Measure ℝ), ‖jet1 (mulOneSubCutoffEnergy hφ hcpt u) x‖ ^ 2 ≤
      (2 * (1 + M₀) ^ 2 + 2 * M₁ ^ 2) * ‖jet1 u x‖ ^ 2 := by
  filter_upwards [ae_oneSub_h2 hφ hcpt u.fst, ae_oneSub_h2 hφ hcpt u.snd]
    with x ⟨hv1, hd1, _⟩ ⟨hv2, hd2, _⟩
  have h1sub : |1 - φ x| ≤ 1 + M₀ := (abs_sub 1 (φ x)).trans (by rw [abs_one]; linarith [hM₀ x])
  have hm1 : |-deriv φ x| ≤ M₁ := by rw [abs_neg]; exact hM₁ x
  rw [norm_sq_jet1, norm_sq_jet1, mulOneSubCutoffEnergy_fst, mulOneSubCutoffEnergy_snd,
    hv1, hd1, hv2, hd2]
  linarith [sq_leibniz_one_le (a := h2ValueL u.fst x) (b := h2DerivL u.fst x) h1sub hm1,
    sq_leibniz_one_le (a := h2ValueL u.snd x) (b := h2DerivL u.snd x) h1sub hm1]

/-- On points where `φ = 1` and `φ' = 0`, `jet1 (φ u) = jet1 u` and `jet1 ((1 - φ) u) = 0` a.e. -/
theorem jet1_mulCutoffEnergy_ae_of_eq_one (u : EnergySpace) :
    ∀ᵐ x ∂(volume : Measure ℝ), φ x = 1 → deriv φ x = 0 →
      jet1 (mulCutoffEnergy hφ hcpt u) x = jet1 u x ∧
        jet1 (mulOneSubCutoffEnergy hφ hcpt u) x = 0 := by
  filter_upwards [ae_cutoff_h2 hφ hcpt u.fst, ae_cutoff_h2 hφ hcpt u.snd,
    ae_oneSub_h2 hφ hcpt u.fst, ae_oneSub_h2 hφ hcpt u.snd]
    with x ⟨hv1, hd1, _⟩ ⟨hv2, hd2, _⟩ ⟨ov1, od1, _⟩ ⟨ov2, od2, _⟩ h1 h0
  exact ⟨by rw [jet1_eq_sum, jet1_eq_sum, mulCutoffEnergy_fst, mulCutoffEnergy_snd,
              hv1, hd1, hv2, hd2, h1, h0]; simp,
    by rw [jet1_eq_sum, mulOneSubCutoffEnergy_fst, mulOneSubCutoffEnergy_snd,
         ov1, od1, ov2, od2, h1, h0]; simp⟩

/-- On points where `φ = 0` and `φ' = 0`, `jet1 (φ u) = 0` and `jet1 ((1 - φ) u) = jet1 u` a.e. -/
theorem jet1_mulCutoffEnergy_ae_of_eq_zero (u : EnergySpace) :
    ∀ᵐ x ∂(volume : Measure ℝ), φ x = 0 → deriv φ x = 0 →
      jet1 (mulCutoffEnergy hφ hcpt u) x = 0 ∧
        jet1 (mulOneSubCutoffEnergy hφ hcpt u) x = jet1 u x := by
  filter_upwards [ae_cutoff_h2 hφ hcpt u.fst, ae_cutoff_h2 hφ hcpt u.snd,
    ae_oneSub_h2 hφ hcpt u.fst, ae_oneSub_h2 hφ hcpt u.snd]
    with x ⟨hv1, hd1, _⟩ ⟨hv2, hd2, _⟩ ⟨ov1, od1, _⟩ ⟨ov2, od2, _⟩ h0 h0'
  exact ⟨by rw [jet1_eq_sum, mulCutoffEnergy_fst, mulCutoffEnergy_snd,
              hv1, hd1, hv2, hd2, h0, h0']; simp,
    by rw [jet1_eq_sum, jet1_eq_sum, mulOneSubCutoffEnergy_fst, mulOneSubCutoffEnergy_snd,
         ov1, od1, ov2, od2, h0, h0']; simp⟩

/-- Where `φ = 1` and `φ' = φ'' = 0`, `sigmaDensity`/`rhoDensity` of `φ u` equal those of `u` and
those of `(1 - φ) u` vanish a.e. -/
theorem densities_mulCutoffEnergy_ae_of_eq_one (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) :
    ∀ᵐ x ∂(volume : Measure ℝ), φ x = 1 → deriv φ x = 0 → deriv (deriv φ) x = 0 →
      sigmaDensity (mulCutoffEnergy hφ hcpt u) x = sigmaDensity u x ∧
        sigmaDensity (mulOneSubCutoffEnergy hφ hcpt u) x = 0 ∧
        rhoDensity a b c a₂ b₂ c₂ ω (mulCutoffEnergy hφ hcpt u) x =
          rhoDensity a b c a₂ b₂ c₂ ω u x ∧
        rhoDensity a b c a₂ b₂ c₂ ω (mulOneSubCutoffEnergy hφ hcpt u) x = 0 := by
  filter_upwards [ae_cutoff_h2 hφ hcpt u.fst, ae_cutoff_h2 hφ hcpt u.snd,
    ae_oneSub_h2 hφ hcpt u.fst, ae_oneSub_h2 hφ hcpt u.snd]
    with x ⟨hv1, hd1, hs1⟩ ⟨hv2, hd2, hs2⟩ ⟨ov1, od1, os1⟩ ⟨ov2, od2, os2⟩ h1 h0 h00
  exact ⟨by rw [sigmaDensity_def, sigmaDensity_def, mulCutoffEnergy_fst, mulCutoffEnergy_snd,
              hv1, hd1, hs1, hv2, hd2, hs2, h1, h0, h00]; ring,
    by rw [sigmaDensity_def, mulOneSubCutoffEnergy_fst, mulOneSubCutoffEnergy_snd,
         ov1, od1, os1, ov2, od2, os2, h1, h0, h00]; ring,
    by rw [rhoDensity_def, rhoDensity_def, mulCutoffEnergy_fst, mulCutoffEnergy_snd,
         hv1, hd1, hs1, hv2, hd2, hs2, h1, h0, h00]; ring,
    by rw [rhoDensity_def, mulOneSubCutoffEnergy_fst, mulOneSubCutoffEnergy_snd,
         ov1, od1, os1, ov2, od2, os2, h1, h0, h00]; ring⟩

/-- Where `φ = 0` and `φ' = φ'' = 0`, `sigmaDensity`/`rhoDensity` of `φ u` vanish and those of
`(1 - φ) u` equal those of `u` a.e. -/
theorem densities_mulCutoffEnergy_ae_of_eq_zero (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) :
    ∀ᵐ x ∂(volume : Measure ℝ), φ x = 0 → deriv φ x = 0 → deriv (deriv φ) x = 0 →
      sigmaDensity (mulCutoffEnergy hφ hcpt u) x = 0 ∧
        sigmaDensity (mulOneSubCutoffEnergy hφ hcpt u) x = sigmaDensity u x ∧
        rhoDensity a b c a₂ b₂ c₂ ω (mulCutoffEnergy hφ hcpt u) x = 0 ∧
        rhoDensity a b c a₂ b₂ c₂ ω (mulOneSubCutoffEnergy hφ hcpt u) x =
          rhoDensity a b c a₂ b₂ c₂ ω u x := by
  filter_upwards [ae_cutoff_h2 hφ hcpt u.fst, ae_cutoff_h2 hφ hcpt u.snd,
    ae_oneSub_h2 hφ hcpt u.fst, ae_oneSub_h2 hφ hcpt u.snd]
    with x ⟨hv1, hd1, hs1⟩ ⟨hv2, hd2, hs2⟩ ⟨ov1, od1, os1⟩ ⟨ov2, od2, os2⟩ h0 h0' h00
  exact ⟨by rw [sigmaDensity_def, mulCutoffEnergy_fst, mulCutoffEnergy_snd,
              hv1, hd1, hs1, hv2, hd2, hs2, h0, h0', h00]; ring,
    by rw [sigmaDensity_def, sigmaDensity_def, mulOneSubCutoffEnergy_fst, mulOneSubCutoffEnergy_snd,
         ov1, od1, os1, ov2, od2, os2, h0, h0', h00]; ring,
    by rw [rhoDensity_def, mulCutoffEnergy_fst, mulCutoffEnergy_snd,
         hv1, hd1, hs1, hv2, hd2, hs2, h0, h0', h00]; ring,
    by rw [rhoDensity_def, rhoDensity_def, mulOneSubCutoffEnergy_fst, mulOneSubCutoffEnergy_snd,
         ov1, od1, os1, ov2, od2, os2, h0, h0', h00]; ring⟩

end Cutoffs

/-! ### Section 5: Translation Invariance of `translateEnergy` -/

/-- Almost everywhere on `ℝ`, `h2ValueL (Wkp.translate y 2 u) x = h2ValueL u (x + y)`. -/
theorem h2ValueL_translate_ae (y : ℝ) (u : H2R) :
    (h2ValueL (Wkp.translate y 2 u) : ℝ → ℝ) =ᵐ[volume] fun x ↦ h2ValueL u (x + y) := by
  filter_upwards [(Measure.coeFn_translateLp
    (mu := (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) (p := 2) y
    (Wkp.value 2 u)).filter_mono (ae_mono restrict_top_volume_eq.ge)] with x hx
  rw [coeFn_h2ValueL, Wkp.value_translate, coeFn_h2ValueL]; exact hx

/-- Almost everywhere on `ℝ`, `h2DerivL (Wkp.translate y 2 u) x = h2DerivL u (x + y)`. -/
theorem h2DerivL_translate_ae (y : ℝ) (u : H2R) :
    (h2DerivL (Wkp.translate y 2 u) : ℝ → ℝ) =ᵐ[volume] fun x ↦ h2DerivL u (x + y) := by
  filter_upwards [(Measure.coeFn_translateLp
    (mu := (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) (p := 2) y
    (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))).filter_mono
      (ae_mono restrict_top_volume_eq.ge)] with x hx
  have hlhs : h2DerivL (Wkp.translate y 2 u) x =
      ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)).translateLp 2 y
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) x := by
    rw [h2DerivL_apply, coeFn_h1DerivL, h2ToH1L_eq_lowerOrder, Wkp.lowerOrder_translate,
      ← Wkp.iteratedGradient_zero, Wkp.iteratedGradient_translate]
  have hrhs : h2DerivL u (x + y) = Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (x + y) := by
    rw [h2DerivL_apply, coeFn_h1DerivL, h2ToH1L_eq_lowerOrder, Wkp.iteratedGradient_zero]
  rw [hlhs, hrhs]; exact hx

/-- Almost everywhere on `ℝ`, `h2SecondDerivL` commutes with `Wkp.translate y 2`. -/
theorem h2SecondDerivL_translate_ae (y : ℝ) (u : H2R) :
    (h2SecondDerivL (Wkp.translate y 2 u) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ h2SecondDerivL u (x + y) := by
  filter_upwards [h2SecondDerivL_ae (Wkp.translate y 2 u),
    (Measure.coeFn_translateLp (mu := (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ))
      (p := 2) y (Wkp.iteratedGradient 1 u)).filter_mono (ae_mono restrict_top_volume_eq.ge),
    (measurePreserving_add_right (volume : Measure ℝ) y).quasiMeasurePreserving.ae_eq_comp
      (h2SecondDerivL_ae u)] with x h1 h2 h3
  rw [h1, Wkp.iteratedGradient_translate, h2]; exact h3.symm

private lemma ae_translate_h2 (y : ℝ) (w : H2R) :
    ∀ᵐ x ∂volume, h2ValueL (Wkp.translate y 2 w) x = h2ValueL w (x + y) ∧
      h2DerivL (Wkp.translate y 2 w) x = h2DerivL w (x + y) ∧
      h2SecondDerivL (Wkp.translate y 2 w) x = h2SecondDerivL w (x + y) := by
  filter_upwards [h2ValueL_translate_ae y w, h2DerivL_translate_ae y w,
    h2SecondDerivL_translate_ae y w] with _ h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Almost everywhere on `ℝ`, `jet1 (translateEnergy y u) x = jet1 u (x + y)`. -/
theorem jet1_translateEnergy_ae (y : ℝ) (u : EnergySpace) :
    ∀ᵐ x ∂(volume : Measure ℝ), jet1 (translateEnergy y u) x = jet1 u (x + y) := by
  filter_upwards [ae_translate_h2 y u.fst, ae_translate_h2 y u.snd] with x ⟨h1, h2, _⟩ ⟨h4, h5, _⟩
  rw [jet1_eq_sum, jet1_eq_sum, translateEnergy_fst, translateEnergy_snd, h1, h2, h4, h5]

/-- Almost everywhere on `ℝ`, `sigmaDensity (translateEnergy y u) x = sigmaDensity u (x + y)`. -/
theorem sigmaDensity_translateEnergy_ae (y : ℝ) (u : EnergySpace) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      sigmaDensity (translateEnergy y u) x = sigmaDensity u (x + y) := by
  filter_upwards [ae_translate_h2 y u.fst, ae_translate_h2 y u.snd] with x ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
  rw [sigmaDensity_def, sigmaDensity_def, translateEnergy_fst, translateEnergy_snd,
    h1, h2, h3, h4, h5, h6]

/-- Almost everywhere on `ℝ`, `rhoDensity` commutes with spatial translation `translateEnergy`. -/
theorem rhoDensity_translateEnergy_ae (a b c a₂ b₂ c₂ ω y : ℝ) (u : EnergySpace) :
    ∀ᵐ x ∂(volume : Measure ℝ), rhoDensity a b c a₂ b₂ c₂ ω (translateEnergy y u) x =
      rhoDensity a b c a₂ b₂ c₂ ω u (x + y) := by
  filter_upwards [ae_translate_h2 y u.fst, ae_translate_h2 y u.snd] with x ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
  rw [rhoDensity_def, rhoDensity_def, translateEnergy_fst, translateEnergy_snd,
    h1, h2, h3, h4, h5, h6]

/-- Translation preserves the `EnergySpace` norm: `‖translateEnergy y u‖ = ‖u‖`. -/
theorem norm_translateEnergy (y : ℝ) (u : EnergySpace) : ‖translateEnergy y u‖ = ‖u‖ := by
  have hsq : ‖translateEnergy y u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_energySpace, norm_sq_energySpace, translateEnergy_fst, translateEnergy_snd,
      Wkp.norm_translate, Wkp.norm_translate]
  nlinarith [norm_nonneg (translateEnergy y u), norm_nonneg u]

/-- `translateEnergy y u = 0` iff `u = 0`. -/
theorem translateEnergy_eq_zero_iff (y : ℝ) (u : EnergySpace) :
    translateEnergy y u = 0 ↔ u = 0 := by rw [← norm_eq_zero, norm_translateEnergy, norm_eq_zero]

/-- Translation invariance of `I₁`. -/
theorem I₁_translateEnergy (a c a₂ c₂ y : ℝ) (u : EnergySpace) :
    I₁ a c a₂ c₂ (translateEnergy y u) = I₁ a c a₂ c₂ u := by
  let f : EnergySpace → ℝ → ℝ := fun w x ↦ h2ValueL w.fst x ^ 2 - c * h2DerivL w.fst x ^ 2 +
    c₂ * h2SecondDerivL w.fst x ^ 2 + h2ValueL w.snd x ^ 2 - a * h2DerivL w.snd x ^ 2 +
    a₂ * h2SecondDerivL w.snd x ^ 2
  have hae : f (translateEnergy y u) =ᵐ[volume] fun x ↦ f u (x + y) := by
    filter_upwards [ae_translate_h2 y u.fst, ae_translate_h2 y u.snd]
      with x ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    dsimp only [f]; rw [translateEnergy_fst, translateEnergy_snd, h1, h2, h3, h4, h5, h6]
  rw [I₁_eq_integral, I₁_eq_integral]
  exact (integral_congr_ae hae).trans (integral_add_right_eq_self (f u) y)

/-- Translation invariance of `I₂`. -/
theorem I₂_translateEnergy (b b₂ y : ℝ) (u : EnergySpace) :
    I₂ b b₂ (translateEnergy y u) = I₂ b b₂ u := by
  let f : EnergySpace → ℝ → ℝ := fun w x ↦ h2ValueL w.fst x * h2ValueL w.snd x +
    b * h2DerivL w.fst x * h2DerivL w.snd x + b₂ * h2SecondDerivL w.snd x * h2SecondDerivL w.fst x
  have hae : f (translateEnergy y u) =ᵐ[volume] fun x ↦ f u (x + y) := by
    filter_upwards [ae_translate_h2 y u.fst, ae_translate_h2 y u.snd]
      with x ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    dsimp only [f]; rw [translateEnergy_fst, translateEnergy_snd, h1, h2, h3, h4, h5, h6]
  rw [I₂_eq_integral, I₂_eq_integral]
  exact (integral_congr_ae hae).trans (integral_add_right_eq_self (f u) y)

/-- Translation invariance of `I₂ω`. -/
theorem I₂ω_translateEnergy (b b₂ ω y : ℝ) (u : EnergySpace) :
    I₂ω b b₂ ω (translateEnergy y u) = I₂ω b b₂ ω u := by rw [I₂ω_def, I₂ω_def, I₂_translateEnergy]

/-- Translation invariance of `Iω`. -/
theorem Iω_translateEnergy (a b c a₂ b₂ c₂ ω y : ℝ) (u : EnergySpace) :
    Iω a b c a₂ b₂ c₂ ω (translateEnergy y u) = Iω a b c a₂ b₂ c₂ ω u := by
  rw [Iω_def, Iω_def, I₁_translateEnergy, I₂ω_translateEnergy]

/-- Translation invariance of `K`. -/
theorem K_translateEnergy (F : R4 → ℝ) (y : ℝ) (u : EnergySpace) :
    K F (translateEnergy y u) = K F u := by
  rw [K_def, K_def]; exact (integral_congr_ae ((jet1_translateEnergy_ae y u).mono fun _ ↦
    congrArg F)).trans (integral_add_right_eq_self (fun x ↦ F (jet1 u x)) y)

/-- Translation invariance of `N`. -/
theorem N_translateEnergy (F : R4 → ℝ) (y : ℝ) (u : EnergySpace) :
    N F (translateEnergy y u) = N F u := by
  rw [N_def, N_def]
  exact (integral_congr_ae ((jet1_translateEnergy_ae y u).mono fun _ ↦
    congrArg (radialDeriv F))).trans (integral_add_right_eq_self (radialDeriv F ∘ jet1 u) y)

/-- Translation invariance of `Jω`. -/
theorem Jω_translateEnergy (a b c a₂ b₂ c₂ ω : ℝ) (F : R4 → ℝ) (y : ℝ) (u : EnergySpace) :
    Jω a b c a₂ b₂ c₂ ω F (translateEnergy y u) = Jω a b c a₂ b₂ c₂ ω F u := by
  rw [Jω_def, Jω_def, Iω_translateEnergy, K_translateEnergy]

/-- Translation invariance of `Pω`. -/
theorem Pω_translateEnergy (a b c a₂ b₂ c₂ ω : ℝ) (F : R4 → ℝ) (y : ℝ) (u : EnergySpace) :
    Pω a b c a₂ b₂ c₂ ω F (translateEnergy y u) = Pω a b c a₂ b₂ c₂ ω F u := by
  rw [Pω_def, Pω_def, Iω_translateEnergy, N_translateEnergy]

/-- Translation invariance of `Jωp`. -/
theorem Jωp_translateEnergy (a b c a₂ b₂ c₂ ω : ℝ) (F : R4 → ℝ) (p y : ℝ) (u : EnergySpace) :
    Jωp a b c a₂ b₂ c₂ ω F p (translateEnergy y u) = Jωp a b c a₂ b₂ c₂ ω F p u := by
  rw [Jωp_def, Jωp_def, Jω_translateEnergy, Pω_translateEnergy]

/-- Change-of-variables identity for set integrals of `rhoDensity (translateEnergy y u)`. -/
theorem setIntegral_rhoDensity_translateEnergy (a b c a₂ b₂ c₂ ω y : ℝ) (u : EnergySpace)
    (s : Set ℝ) : ∫ x in s, rhoDensity a b c a₂ b₂ c₂ ω (translateEnergy y u) x =
      ∫ x in (· + y) '' s, rhoDensity a b c a₂ b₂ c₂ ω u x := by
  have hmp := (measurePreserving_add_right (volume : Measure ℝ) y).setIntegral_preimage_emb
    (measurableEmbedding_addRight y) (rhoDensity a b c a₂ b₂ c₂ ω u) ((· + y) '' s)
  rw [Set.preimage_image_eq s (add_left_injective y)] at hmp
  exact (integral_congr_ae (ae_restrict_of_ae
    (rhoDensity_translateEnergy_ae a b c a₂ b₂ c₂ ω y u))).trans hmp

private lemma image_add_right_closedBall_zero (y R : ℝ) :
    (· + y) '' closedBall (0 : ℝ) R = closedBall y R := by
  ext x; simp only [mem_image, mem_closedBall, dist_zero_right, Real.norm_eq_abs, Real.dist_eq]
  exact ⟨fun ⟨z, hz, hzx⟩ ↦ by subst hzx; simpa using hz, fun hx ↦ ⟨x - y, hx, sub_add_cancel x y⟩⟩

/-- Set-integral translation identity for `rhoDensity` on `closedBall 0 R`. -/
theorem setIntegral_rhoDensity_translateEnergy_closedBall (a b c a₂ b₂ c₂ ω y R : ℝ)
    (u : EnergySpace) :
    ∫ x in closedBall (0 : ℝ) R, rhoDensity a b c a₂ b₂ c₂ ω (translateEnergy y u) x =
      ∫ x in closedBall y R, rhoDensity a b c a₂ b₂ c₂ ω u x := by
  rw [setIntegral_rhoDensity_translateEnergy, image_add_right_closedBall_zero]

/-- Set-integral translation identity for `rhoDensity` on `(closedBall 0 R)ᶜ`. -/
theorem setIntegral_rhoDensity_translateEnergy_compl_closedBall (a b c a₂ b₂ c₂ ω y R : ℝ)
    (u : EnergySpace) :
    ∫ x in (closedBall (0 : ℝ) R)ᶜ, rhoDensity a b c a₂ b₂ c₂ ω (translateEnergy y u) x =
      ∫ x in (closedBall y R)ᶜ, rhoDensity a b c a₂ b₂ c₂ ω u x := by
  rw [setIntegral_rhoDensity_translateEnergy, Set.image_compl_eq (f := fun x : ℝ ↦ x + y)
    ⟨add_left_injective y, fun x ↦ ⟨x - y, sub_add_cancel x y⟩⟩, image_add_right_closedBall_zero]

end Papers.arxiv_2502_15106
