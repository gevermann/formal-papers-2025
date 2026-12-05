module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuxia Chen, Sean Moushegian, Vahid Tarokh,
   Taposh Banerjee, "Score-Based Quickest Change Detection and Fault Identification for
   Multi-Stream Signals", arXiv:2511.03967 (v1), https://arxiv.org/abs/2511.03967. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.GaussianHyvarinen
public import PaperLib.InformationTheory.FisherInformation.HyvarinenScore
public import Papers.arxiv_2511_03967.Defs
public import Papers.arxiv_2511_03967.ErrataOvershootBump
public import Papers.arxiv_2511_03967.ProblemFormulation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2511_03967.FalseAlarm

/-!
# 1D Perturbed-Gaussian Change-Point Model for Erratum 6 (`arXiv:2511.03967v1`)

This module builds the normalized 1D change-point model `(bumpPreFamily, bumpPostFamily)` on
`EuclideanSpace ℝ (Fin 1)` with `f = isotropicGaussianDensity 0 1` and
`g(x) = bumpPostConst * Real.exp (-(x 0) ^ 2 - bumpAntideriv (x 0))`, proving:

1. `isChangePointFamily_bump`: `IsChangePointFamily` on canonical infinite-product space;
2. `hasHyvarinenRegularity_bump_{ff,fg,gf,gg}`: all four `HasHyvarinenRegularity` pairs;
3. `fisherDivergence_bump_{fg,gf}_pos`: strict Fisher divergences `D_F(f ‖ g) > 0` and
   `D_F(g ‖ f) > 0`;
4. `exists_bump_scusumMultiplier`: existence of a positive SCUSUM multiplier `lam () > 0` with
   `E_∞[exp(Y_0)] = 1`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_03967

section BumpModel

/-- Pre-change density family `f _ = 𝓝(0, 1)` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def bumpPreFamily : Unit → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ ↦ InformationTheory.isotropicGaussianDensity 0 1

/-- Definitional formula for `bumpPreFamily`. -/
theorem bumpPreFamily_def :
    bumpPreFamily = fun _ ↦ InformationTheory.isotropicGaussianDensity 0 1 := by rfl

/-- Pointwise evaluation of `bumpPreFamily`. -/
@[simp] theorem bumpPreFamily_apply (i : Unit) (x : EuclideanSpace ℝ (Fin 1)) :
    bumpPreFamily i x = InformationTheory.isotropicGaussianDensity 0 1 x := by rfl

/-- Unnormalized post-change density `exp(-x₀² - bumpAntideriv(x₀))`. -/
noncomputable def bumpPostRaw (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.exp (-(x 0) ^ 2 - bumpAntideriv (x 0))

/-- Definitional formula for `bumpPostRaw`. -/
theorem bumpPostRaw_def :
    bumpPostRaw = fun x : EuclideanSpace ℝ (Fin 1) ↦
      Real.exp (-(x 0) ^ 2 - bumpAntideriv (x 0)) := by rfl

/-- Pointwise evaluation of `bumpPostRaw`. -/
@[simp] theorem bumpPostRaw_apply (x : EuclideanSpace ℝ (Fin 1)) :
    bumpPostRaw x = Real.exp (-(x 0) ^ 2 - bumpAntideriv (x 0)) := by rfl

/-- Normalizing constant `C_g = (∫ x, bumpPostRaw x)⁻¹` of the post-change density. -/
noncomputable def bumpPostConst : ℝ :=
  (∫ x : EuclideanSpace ℝ (Fin 1), bumpPostRaw x)⁻¹

/-- Definitional formula for `bumpPostConst`. -/
theorem bumpPostConst_def :
    bumpPostConst = (∫ x : EuclideanSpace ℝ (Fin 1), bumpPostRaw x)⁻¹ := by rfl

/-- Normalized post-change density `g(x) = C_g * exp(-x₀² - bumpAntideriv(x₀))`. -/
noncomputable def bumpPostDensity (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  bumpPostConst * bumpPostRaw x

/-- Definitional formula for `bumpPostDensity`. -/
theorem bumpPostDensity_def :
    bumpPostDensity = fun x : EuclideanSpace ℝ (Fin 1) ↦ bumpPostConst * bumpPostRaw x := by rfl

/-- Pointwise evaluation of `bumpPostDensity`. -/
@[simp] theorem bumpPostDensity_apply (x : EuclideanSpace ℝ (Fin 1)) :
    bumpPostDensity x = bumpPostConst * bumpPostRaw x := by rfl

/-- Post-change density family `g _ = bumpPostDensity` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def bumpPostFamily : Unit → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ ↦ bumpPostDensity

/-- Definitional formula for `bumpPostFamily`. -/
theorem bumpPostFamily_def : bumpPostFamily = fun _ ↦ bumpPostDensity := by rfl

/-- Pointwise evaluation of `bumpPostFamily`. -/
@[simp] theorem bumpPostFamily_apply (i : Unit) (x : EuclideanSpace ℝ (Fin 1)) :
    bumpPostFamily i x = bumpPostDensity x := by rfl

private lemma continuous_coord0 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0

private lemma norm_sub_zero_sq_euclid1 (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x - 0‖ ^ 2 = (x 0) ^ 2 := by
  rw [sub_zero, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]; simp [sq]

private lemma isotropicGaussianDensity_euclid1 (σ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    InformationTheory.isotropicGaussianDensity 0 σ x =
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(x 0) ^ 2 / (2 * σ ^ 2)) := by
  rw [InformationTheory.isotropicGaussianDensity_def, norm_sub_zero_sq_euclid1, Nat.cast_one,
    zpow_neg_one]

private noncomputable def euclid1Equiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_euclid1Equiv :
    MeasurePreserving euclid1Equiv (volume : Measure (EuclideanSpace ℝ (Fin 1))) volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma integrable_abs_add_one_pow_mul_exp_neg_mul_sq (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (|x 0| + 1) ^ n * Real.exp (-a * (x 0) ^ 2)) := by
  have hreal : Integrable (fun t : ℝ ↦ (|t| + 1) ^ n * Real.exp (-a * t ^ 2)) := by
    let C : ℝ := 4 ^ n * (1 + (Nat.factorial n : ℝ) * (2 / a) ^ n)
    have hcont : Continuous (fun t : ℝ ↦ (|t| + 1) ^ n * Real.exp (-a * t ^ 2)) := by fun_prop
    refine ((integrable_exp_neg_mul_sq (half_pos ha)).const_mul C).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_nonneg _))]
    have h1 : |t| + 1 ≤ 2 * (t ^ 2 + 1) := by nlinarith [sq_abs t]
    have h2 : t ^ 2 + 1 ≤ 2 * max 1 (t ^ 2) := by
      have := le_max_left (1 : ℝ) (t ^ 2)
      have := le_max_right (1 : ℝ) (t ^ 2)
      linarith
    have h3 : (|t| + 1) ^ n ≤ 4 ^ n * (1 + t ^ (2 * n)) := by
      calc (|t| + 1) ^ n ≤ (4 * max 1 (t ^ 2)) ^ n :=
            pow_le_pow_left₀ (by positivity) (by linarith) n
        _ = 4 ^ n * (max 1 (t ^ 2)) ^ n := mul_pow 4 _ n
        _ ≤ 4 ^ n * (1 + t ^ (2 * n)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total 1 (t ^ 2) with hle | hge
            · rw [max_eq_right hle, pow_mul]; linarith
            · rw [max_eq_left hge, one_pow]; linarith [pow_nonneg (sq_nonneg t) n,
                show t ^ (2 * n) = (t ^ 2) ^ n from pow_mul t 2 n]
    let y : ℝ := (a / 2) * t ^ 2
    have hy : 0 ≤ y := by dsimp [y]; positivity
    have hsum := Real.sum_le_exp_of_nonneg hy (n + 1)
    have hterm_le : y ^ n / (Nat.factorial n : ℝ) ≤
        ∑ k ∈ Finset.range (n + 1), y ^ k / (Nat.factorial k : ℝ) :=
      Finset.single_le_sum (f := fun k ↦ y ^ k / (Nat.factorial k : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hpow_le : t ^ (2 * n) ≤ (Nat.factorial n : ℝ) * (2 / a) ^ n * Real.exp y := by
      have hy_pow : y ^ n = (a / 2) ^ n * t ^ (2 * n) := by
        dsimp [y]; rw [mul_pow, pow_mul]
      have hfac : 0 < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hmul : (a / 2) ^ n * t ^ (2 * n) ≤ (Nat.factorial n : ℝ) * Real.exp y := by
        rw [← hy_pow]
        exact ((div_le_iff₀ hfac).mp (hterm_le.trans hsum)).trans_eq (mul_comm _ _)
      calc t ^ (2 * n) = (2 / a) ^ n * ((a / 2) ^ n * t ^ (2 * n)) := by
            rw [← mul_assoc, ← mul_pow]; simp [ha.ne']
        _ ≤ (2 / a) ^ n * ((Nat.factorial n : ℝ) * Real.exp y) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = (Nat.factorial n : ℝ) * (2 / a) ^ n * Real.exp y := by ring
    have h1_le : 1 ≤ Real.exp y := Real.one_le_exp hy
    have hexp_eq : Real.exp y * Real.exp (-a * t ^ 2) = Real.exp (-(a / 2) * t ^ 2) := by
      rw [← Real.exp_add]; congr 1; dsimp [y]; ring
    calc (|t| + 1) ^ n * Real.exp (-a * t ^ 2)
        ≤ 4 ^ n * (1 + (Nat.factorial n : ℝ) * (2 / a) ^ n * Real.exp y) *
            Real.exp (-a * t ^ 2) :=
          mul_le_mul_of_nonneg_right
            (h3.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (Real.exp_nonneg _)
      _ ≤ 4 ^ n * (Real.exp y + (Nat.factorial n : ℝ) * (2 / a) ^ n * Real.exp y) *
            Real.exp (-a * t ^ 2) := by
          gcongr
      _ = C * Real.exp (-(a / 2) * t ^ 2) := by
          rw [← hexp_eq]; dsimp [C]; ring
  rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ (|x 0| + 1) ^ n * Real.exp (-a * (x 0) ^ 2)) =
      (fun t : ℝ ↦ (|t| + 1) ^ n * Real.exp (-a * t ^ 2)) ∘ euclid1Equiv from rfl]
  exact (measurePreserving_euclid1Equiv.integrable_comp_emb euclid1Equiv.measurableEmbedding).mpr
    hreal

private lemma bumpPostRaw_pos (x : EuclideanSpace ℝ (Fin 1)) : 0 < bumpPostRaw x :=
  Real.exp_pos _

private lemma bumpPostRaw_le (x : EuclideanSpace ℝ (Fin 1)) :
    bumpPostRaw x ≤ Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2) := by
  rw [bumpPostRaw_apply, Real.exp_le_exp]
  nlinarith [sq_nonneg (x 0), bumpAntideriv_nonneg (x 0)]

private lemma integrable_bumpPostRaw : Integrable bumpPostRaw := by
  have hcont : Continuous bumpPostRaw :=
    Real.continuous_exp.comp (((continuous_coord0.pow 2).neg).sub
      (contDiff_bumpAntideriv.continuous.comp continuous_coord0))
  refine (integrable_abs_add_one_pow_mul_exp_neg_mul_sq 0 (by norm_num : (0 : ℝ) < 1 / 2)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (bumpPostRaw_pos x).le]
  simpa using bumpPostRaw_le x

private lemma bumpPostConst_pos : 0 < bumpPostConst := by
  rw [bumpPostConst_def, inv_pos]
  let s : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}
  have hs_meas : MeasurableSet s := measurableSet_Icc.preimage continuous_coord0.measurable
  have hlow : ∀ x ∈ s, Real.exp (-2) ≤ bumpPostRaw x := fun x hx ↦ by
    rw [bumpPostRaw_apply, Real.exp_le_exp]
    have hsq : (x 0) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    linarith [bumpAntideriv_le_one (x 0)]
  have hs_int : Real.exp (-2) * 2 ≤ ∫ x in s, bumpPostRaw x := by
    have hvol : volume.real s = 2 := by
      rw [show s = euclid1Equiv ⁻¹' Set.Icc (-1 : ℝ) 1 from rfl, measureReal_def,
        measurePreserving_euclid1Equiv.measure_preimage measurableSet_Icc.nullMeasurableSet,
        Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    have hconst : ∫ _ in s, Real.exp (-2) = Real.exp (-2) * 2 := by
      rw [setIntegral_const, smul_eq_mul, hvol, mul_comm]
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (hs := by
      rw [show s = euclid1Equiv ⁻¹' Set.Icc (-1 : ℝ) 1 from rfl,
        measurePreserving_euclid1Equiv.measure_preimage measurableSet_Icc.nullMeasurableSet,
        Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) integrable_bumpPostRaw.integrableOn
      hs_meas hlow
  have hle : ∫ x in s, bumpPostRaw x ≤ ∫ x, bumpPostRaw x :=
    setIntegral_le_integral integrable_bumpPostRaw
      (Eventually.of_forall fun x ↦ (bumpPostRaw_pos x).le)
  linarith [Real.exp_pos (-2)]

private lemma bumpPostDensity_pos (x : EuclideanSpace ℝ (Fin 1)) : 0 < bumpPostDensity x :=
  mul_pos bumpPostConst_pos (bumpPostRaw_pos x)

private lemma bumpPostDensity_nonneg (x : EuclideanSpace ℝ (Fin 1)) : 0 ≤ bumpPostDensity x :=
  (bumpPostDensity_pos x).le

private lemma contDiff_bumpPostDensity : ContDiff ℝ 2 bumpPostDensity := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hproj : ContDiff ℝ 2 proj0 := proj0.contDiff
  have hanti : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ bumpAntideriv (x 0)) :=
    (contDiff_bumpAntideriv.of_le (by decide)).comp hproj
  have hexp : ContDiff ℝ 2 bumpPostRaw := by
    rw [bumpPostRaw_def]
    exact Real.contDiff_exp.comp (((hproj.pow 2).neg).sub hanti)
  rw [bumpPostDensity_def]
  exact contDiff_const.mul hexp

/-- Measurability of `bumpPreFamily ()`. -/
theorem measurable_bumpPre : Measurable (bumpPreFamily ()) :=
  (InformationTheory.contDiff_isotropicGaussianDensity zero_lt_one 0
    (n := 0)).continuous.measurable

private lemma measurable_bumpPost : Measurable (bumpPostFamily ()) :=
  (contDiff_bumpPostDensity.continuous).measurable

private lemma integral_bumpPostDensity : ∫ x, bumpPostDensity x = 1 := by
  rw [show bumpPostDensity = fun x ↦ bumpPostConst * bumpPostRaw x from bumpPostDensity_def,
    integral_const_mul, bumpPostConst_def]
  have hne : ∫ x, bumpPostRaw x ≠ 0 := by
    have := bumpPostConst_pos
    rw [bumpPostConst_def, inv_pos] at this
    exact this.ne'
  exact inv_mul_cancel₀ hne

/-- The 1D bump change-point model realizes `IsChangePointFamily`. -/
theorem isChangePointFamily_bump :
    IsChangePointFamily bumpPreFamily bumpPostFamily canonicalObs
      (canonicalPreChangeMeasure bumpPreFamily)
      (canonicalChangePointMeasure bumpPreFamily bumpPostFamily) :=
  isChangePointFamily_canonical (fun _ ↦ measurable_bumpPre)
    (fun _ x ↦ InformationTheory.isotropicGaussianDensity_nonneg zero_lt_one 0 x)
    (fun _ ↦ InformationTheory.integral_isotropicGaussianDensity zero_lt_one 0)
    (fun _ ↦ measurable_bumpPost) (fun _ x ↦ bumpPostDensity_nonneg x)
    (fun _ ↦ integral_bumpPostDensity)

private lemma eq_coord0_smul_coordVec0 (x : EuclideanSpace ℝ (Fin 1)) :
    x = (x 0) • InformationTheory.coordVec (0 : Fin 1) := by
  ext j
  obtain rfl : j = 0 := Fin.eq_zero j
  simp

private lemma gradLogDensity_bumpPre (x : EuclideanSpace ℝ (Fin 1)) :
    InformationTheory.gradLogDensity (bumpPreFamily ()) x =
      (-(x 0)) • InformationTheory.coordVec 0 := by
  rw [bumpPreFamily_def,
    InformationTheory.gradLogDensity_isotropicGaussianDensity zero_lt_one 0 x]
  simp only [one_pow, inv_one, neg_smul, one_smul, sub_zero]
  conv_lhs => rw [eq_coord0_smul_coordVec0 x]

private lemma laplacianLogDensity_bumpPre (x : EuclideanSpace ℝ (Fin 1)) :
    InformationTheory.laplacianLogDensity (bumpPreFamily ()) x = -1 := by
  rw [bumpPreFamily_def,
    InformationTheory.laplacianLogDensity_isotropicGaussianDensity zero_lt_one 0 x]
  norm_num

private lemma hasFDerivAt_log_bumpPostRaw (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.log (bumpPostRaw y))
      ((-2 * (x 0) - bumpSum (x 0)) • (EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.log (bumpPostRaw y)) =
      fun y ↦ -(y 0) ^ 2 - bumpAntideriv (y 0) := by
    ext y; rw [bumpPostRaw_apply, Real.log_exp]
  rw [heq]
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ -(y 0) ^ 2)
      ((-2 * (x 0)) • proj0) x := by
    have hsq := ((proj0.hasFDerivAt (x := x)).pow 2).neg
    refine hsq.congr_fderiv ?_
    ext v; simp [proj0]
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ bumpAntideriv (y 0))
      ((bumpSum (x 0)) • proj0) x := by
    have h2' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ bumpAntideriv (proj0 y))
        ((bumpSum (x 0)) • proj0) x := by
      simpa only [Function.comp_def] using
        (hasDerivAt_bumpAntideriv (x 0)).comp_hasFDerivAt x proj0.hasFDerivAt
    have hpt : ∀ y : EuclideanSpace ℝ (Fin 1), proj0 y = y 0 := fun y ↦ by simp [proj0]
    simpa only [hpt] using h2'
  refine (h1.sub h2).congr_fderiv ?_
  ext v; simp [proj0, sub_smul]

private lemma gradLogDensity_bumpPost (x : EuclideanSpace ℝ (Fin 1)) :
    InformationTheory.gradLogDensity (bumpPostFamily ()) x =
      (-2 * (x 0) - bumpSum (x 0)) • InformationTheory.coordVec 0 := by
  rw [bumpPostFamily_def, bumpPostDensity_def,
    InformationTheory.gradLogDensity_const_mul bumpPostConst_pos bumpPostRaw_pos x]
  ext k
  obtain rfl : k = 0 := Fin.eq_zero k
  rw [InformationTheory.gradLogDensity_apply, (hasFDerivAt_log_bumpPostRaw x).fderiv]
  simp

private lemma laplacianLogDensity_bumpPost (x : EuclideanSpace ℝ (Fin 1)) :
    InformationTheory.laplacianLogDensity (bumpPostFamily ()) x =
      -2 - bumpSumDeriv (x 0) := by
  rw [bumpPostFamily_def, bumpPostDensity_def,
    InformationTheory.laplacianLogDensity_const_mul bumpPostConst_pos bumpPostRaw_pos x,
    InformationTheory.laplacianLogDensity_def]
  simp only [Fin.sum_univ_one]
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hfn : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      fderiv ℝ (fun z ↦ Real.log (bumpPostRaw z)) y (InformationTheory.coordVec 0)) =
      fun y ↦ -2 * proj0 y - bumpSum (proj0 y) := by
    ext y
    rw [(hasFDerivAt_log_bumpPostRaw y).fderiv]
    simp [proj0]
  rw [hfn]
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ -2 * proj0 y)
      ((-2 : ℝ) • proj0) x :=
    proj0.hasFDerivAt.const_mul (-2)
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ bumpSum (proj0 y))
      ((bumpSumDeriv (x 0)) • proj0) x := by
    simpa only [Function.comp_def] using
      (hasDerivAt_bumpSum (x 0)).comp_hasFDerivAt x proj0.hasFDerivAt
  rw [show (fun y : EuclideanSpace ℝ (Fin 1) ↦ -2 * proj0 y - bumpSum (proj0 y)) =
      (fun y ↦ -2 * proj0 y) - (fun y ↦ bumpSum (proj0 y)) from rfl, (h1.sub h2).fderiv]
  simp [proj0]

private lemma continuous_gradLogDensity_of_contDiff {p : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hp_pos : ∀ x, 0 < p x) (hp_cd : ContDiff ℝ 2 p) :
    Continuous (InformationTheory.gradLogDensity p) := by
  have hp_diff : Differentiable ℝ p := hp_cd.differentiable (by decide)
  have hp1 : ContDiff ℝ 1 p := hp_cd.of_le (by decide)
  have hp' : Continuous (fderiv ℝ p) := hp1.continuous_fderiv (by decide)
  have hlog : Continuous (fderiv ℝ (fun y ↦ Real.log (p y))) := by
    have heq : fderiv ℝ (fun y ↦ Real.log (p y)) = fun y ↦ (p y)⁻¹ • fderiv ℝ p y := by
      ext y; rw [((hp_diff y).hasFDerivAt.log (hp_pos y).ne').fderiv]
    rw [heq]; exact (hp_diff.continuous.inv₀ fun y ↦ (hp_pos y).ne').smul hp'
  have heq_grad : InformationTheory.gradLogDensity p =
      fun y ↦ (fderiv ℝ (fun z ↦ Real.log (p z)) y (InformationTheory.coordVec 0)) •
        InformationTheory.coordVec 0 := by
    ext y k; obtain rfl : k = 0 := Fin.eq_zero k
    simp [InformationTheory.gradLogDensity_apply]
  rw [heq_grad]
  exact ((ContinuousLinearMap.apply ℝ ℝ (InformationTheory.coordVec 0)).continuous.comp
    hlog).smul continuous_const

private lemma hasHyvarinenRegularity_of_bounds {p q : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hp_pos : ∀ x, 0 < p x) (hq_pos : ∀ x, 0 < q x)
    (hp_cd : ContDiff ℝ 2 p) (hq_cd : ContDiff ℝ 2 q)
    (hq_grad_diff : Differentiable ℝ (InformationTheory.gradLogDensity q))
    {C_p : ℝ} (hC_pos : 0 < C_p)
    (hp_le : ∀ x, p x ≤ C_p * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2))
    (hp_grad_le : ∀ x, ‖InformationTheory.gradLogDensity p x‖ ≤ 2 * (|x 0| + 1))
    (hq_grad_le : ∀ x, ‖InformationTheory.gradLogDensity q x‖ ≤ 2 * (|x 0| + 1))
    (hq_lap_le : ∀ x, |InformationTheory.laplacianLogDensity q x| ≤ 4 * (|x 0| + 1) ^ 2) :
    InformationTheory.HasHyvarinenRegularity p q := by
  have hp_diff : Differentiable ℝ p := hp_cd.differentiable (by decide)
  have hq_diff : Differentiable ℝ q := hq_cd.differentiable (by decide)
  have hp_grad_cont : Continuous (InformationTheory.gradLogDensity p) :=
    continuous_gradLogDensity_of_contDiff hp_pos hp_cd
  have hbase2 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (|x 0| + 1) ^ 2 * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2)) :=
    integrable_abs_add_one_pow_mul_exp_neg_mul_sq 2 (by norm_num)
  have hsq_p : Integrable (fun x ↦ ‖InformationTheory.gradLogDensity p x‖ ^ 2 * p x) := by
    refine (hbase2.const_mul (4 * C_p)).mono'
      ((hp_grad_cont.norm.pow 2).mul hp_diff.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp_pos x).le)]
    have h1 : ‖InformationTheory.gradLogDensity p x‖ ^ 2 ≤ 4 * (|x 0| + 1) ^ 2 := by
      have := hp_grad_le x; have := norm_nonneg (InformationTheory.gradLogDensity p x); nlinarith
    calc ‖InformationTheory.gradLogDensity p x‖ ^ 2 * p x
        ≤ (4 * (|x 0| + 1) ^ 2) * (C_p * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2)) :=
          mul_le_mul h1 (hp_le x) (hp_pos x).le (by positivity)
      _ = (4 * C_p) * ((|x 0| + 1) ^ 2 * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2)) := by ring
  have hsq_q : Integrable (fun x ↦ ‖InformationTheory.gradLogDensity q x‖ ^ 2 * p x) := by
    refine (hbase2.const_mul (4 * C_p)).mono'
      ((hq_grad_diff.continuous.norm.pow 2).mul hp_diff.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp_pos x).le)]
    have h1 : ‖InformationTheory.gradLogDensity q x‖ ^ 2 ≤ 4 * (|x 0| + 1) ^ 2 := by
      have := hq_grad_le x; have := norm_nonneg (InformationTheory.gradLogDensity q x); nlinarith
    calc ‖InformationTheory.gradLogDensity q x‖ ^ 2 * p x
        ≤ (4 * (|x 0| + 1) ^ 2) * (C_p * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2)) :=
          mul_le_mul h1 (hp_le x) (hp_pos x).le (by positivity)
      _ = (4 * C_p) * ((|x 0| + 1) ^ 2 * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2)) := by ring
  have hlap_meas : Measurable (InformationTheory.laplacianLogDensity q) := by
    rw [funext (InformationTheory.laplacianLogDensity_def q)]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_fderiv_apply_const ℝ _ (InformationTheory.coordVec k)
  have hlap_int : Integrable (fun x ↦ InformationTheory.laplacianLogDensity q x * p x) := by
    refine (hbase2.const_mul (4 * C_p)).mono'
      (hlap_meas.mul hp_diff.continuous.measurable).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hp_pos x)]
    calc |InformationTheory.laplacianLogDensity q x| * p x
        ≤ (4 * (|x 0| + 1) ^ 2) * (C_p * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2)) :=
          mul_le_mul (hq_lap_le x) (hp_le x) (hp_pos x).le (by positivity)
      _ = (4 * C_p) * ((|x 0| + 1) ^ 2 * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2)) := by ring
  have hflux : ∀ k : Fin 1, Integrable (fun x ↦
      fderiv ℝ (fun y ↦ p y * fderiv ℝ (fun z ↦ Real.log (q z)) y
        (InformationTheory.coordVec k)) x (InformationTheory.coordVec k)) := by
    intro k
    obtain rfl : k = 0 := Fin.eq_zero k
    let d0 : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun y ↦ fderiv ℝ (fun z ↦ Real.log (q z)) y (InformationTheory.coordVec 0)
    have hd0_eq : d0 = (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ∘
        InformationTheory.gradLogDensity q := by
      ext y; exact (InformationTheory.gradLogDensity_apply q y 0).symm
    have hd0_diff : Differentiable ℝ d0 := by
      rw [hd0_eq]
      exact (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).differentiable.comp
        hq_grad_diff
    have hpt : ∀ x, fderiv ℝ (fun y ↦ p y * d0 y) x (InformationTheory.coordVec 0) =
        p x * (InformationTheory.gradLogDensity p x 0 * InformationTheory.gradLogDensity q x 0 +
          InformationTheory.laplacianLogDensity q x) := by
      intro x
      have hmul := ((hp_diff x).hasFDerivAt.mul (hd0_diff x).hasFDerivAt).fderiv
      change fderiv ℝ (p * d0) x (InformationTheory.coordVec 0) = _
      rw [hmul]
      simp only [add_apply, smul_apply, smul_eq_mul]
      have hfp : fderiv ℝ p x (InformationTheory.coordVec 0) =
          p x * InformationTheory.gradLogDensity p x 0 := by
        have hlogp := (hp_diff x).hasFDerivAt.log (hp_pos x).ne'
        rw [InformationTheory.gradLogDensity_apply, hlogp.fderiv, smul_apply,
          smul_eq_mul]
        field_simp [(hp_pos x).ne']
      have hfd0 : fderiv ℝ d0 x (InformationTheory.coordVec 0) =
          InformationTheory.laplacianLogDensity q x := by
        rw [InformationTheory.laplacianLogDensity_def, Fin.sum_univ_one]
      have hd0_val : d0 x = InformationTheory.gradLogDensity q x 0 :=
        (InformationTheory.gradLogDensity_apply q x 0).symm
      rw [hfp, hfd0, hd0_val]; ring
    have hmeas : Measurable (fun x ↦
        fderiv ℝ (fun y ↦ p y * d0 y) x (InformationTheory.coordVec 0)) :=
      measurable_fderiv_apply_const ℝ _ (InformationTheory.coordVec 0)
    refine (hbase2.const_mul (8 * C_p)).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [hpt x, Real.norm_eq_abs, abs_mul, abs_of_pos (hp_pos x)]
    have hgp : |InformationTheory.gradLogDensity p x 0| ≤ 2 * (|x 0| + 1) := by
      have h1 : |InformationTheory.gradLogDensity p x 0| ≤
          ‖InformationTheory.gradLogDensity p x‖ :=
        PiLp.norm_apply_le (InformationTheory.gradLogDensity p x) 0
      exact h1.trans (hp_grad_le x)
    have hgq : |InformationTheory.gradLogDensity q x 0| ≤ 2 * (|x 0| + 1) := by
      have h1 : |InformationTheory.gradLogDensity q x 0| ≤
          ‖InformationTheory.gradLogDensity q x‖ :=
        PiLp.norm_apply_le (InformationTheory.gradLogDensity q x) 0
      exact h1.trans (hq_grad_le x)
    have hprod : |InformationTheory.gradLogDensity p x 0 * InformationTheory.gradLogDensity q x 0| ≤
        4 * (|x 0| + 1) ^ 2 := by
      rw [abs_mul]
      have hmul := mul_le_mul hgp hgq (abs_nonneg _) (by positivity)
      linarith
    have hsum : |InformationTheory.gradLogDensity p x 0 * InformationTheory.gradLogDensity q x 0 +
        InformationTheory.laplacianLogDensity q x| ≤ 8 * (|x 0| + 1) ^ 2 :=
      (abs_add_le _ _).trans (by linarith [hq_lap_le x])
    calc p x * |InformationTheory.gradLogDensity p x 0 * InformationTheory.gradLogDensity q x 0 +
          InformationTheory.laplacianLogDensity q x|
        ≤ (C_p * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2)) * (8 * (|x 0| + 1) ^ 2) :=
          mul_le_mul (hp_le x) hsum (abs_nonneg _) (by positivity)
      _ = (8 * C_p) * ((|x 0| + 1) ^ 2 * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2)) := by ring
  have htend : Tendsto (fun x ↦ p x • InformationTheory.gradLogDensity q x)
      (cocompact (EuclideanSpace ℝ (Fin 1))) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_eq : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ = |x 0| := fun x ↦ by
      have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 := by simpa using norm_sub_zero_sq_euclid1 x
      rw [← sq_abs (x 0)] at hsq
      exact (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg _)).mp hsq
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    have hnorm_top : Tendsto (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|)
        (cocompact (EuclideanSpace ℝ (Fin 1))) atTop :=
      (tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin 1))).congr hnorm_eq
    have hu_top : Tendsto u (cocompact (EuclideanSpace ℝ (Fin 1))) atTop := by
      simpa [u, sq] using Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
        (hnorm_top.atTop_mul_atTop₀ hnorm_top)
    let B : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ 4 * C_p * (u x ^ 1 * Real.exp (-u x) + u x ^ 0 * Real.exp (-u x))
    have hB_zero : Tendsto B (cocompact (EuclideanSpace ℝ (Fin 1))) (𝓝 0) := by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hu_top
      have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hu_top
      simpa [B] using (h1.add h0).const_mul (4 * C_p)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hB_zero
    rw [norm_smul, Real.norm_of_nonneg (hp_pos x).le]
    have hx_le : |x 0| + 1 ≤ 2 * (u x + 1) := by
      have : |x 0| ≤ (x 0) ^ 2 + 1 := by nlinarith [sq_abs (x 0)]
      dsimp [u]; linarith
    calc p x * ‖InformationTheory.gradLogDensity q x‖
        ≤ (C_p * Real.exp (-u x)) * (2 * (|x 0| + 1)) :=
          mul_le_mul (by simpa [u, neg_mul] using hp_le x) (hq_grad_le x) (norm_nonneg _)
            (by positivity)
      _ ≤ (C_p * Real.exp (-u x)) * (4 * (u x + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = B x := by dsimp [B]; ring
  exact
    { pos_p := hp_pos
      pos_q := hq_pos
      contDiff_p := hp_cd
      differentiable_q := hq_diff
      differentiable_gradLog_q := hq_grad_diff
      integrable_sqNorm_gradLog_p := hsq_p
      integrable_sqNorm_gradLog_q := hsq_q
      integrable_laplacianLog_q := hlap_int
      integrable_fluxDeriv := hflux
      tendsto_boundaryFlux := htend }

private lemma bumpPre_cd2 : ContDiff ℝ 2 (bumpPreFamily ()) := by
  rw [bumpPreFamily_def]
  exact InformationTheory.contDiff_isotropicGaussianDensity zero_lt_one 0

private lemma differentiable_gradLog_bumpPre :
    Differentiable ℝ (InformationTheory.gradLogDensity (bumpPreFamily ())) := by
  rw [funext gradLogDensity_bumpPre]
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  exact proj0.differentiable.neg.smul_const (InformationTheory.coordVec 0)

private lemma differentiable_gradLog_bumpPost :
    Differentiable ℝ (InformationTheory.gradLogDensity (bumpPostFamily ())) := by
  rw [funext gradLogDensity_bumpPost]
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have h1 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ -2 * proj0 x) :=
    proj0.differentiable.const_mul (-2)
  have h2 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ bumpSum (proj0 x)) :=
    (contDiff_bumpSum.differentiable (by decide)).comp proj0.differentiable
  exact (h1.sub h2).smul_const (InformationTheory.coordVec 0)

private lemma bumpPre_le_exp (x : EuclideanSpace ℝ (Fin 1)) :
    bumpPreFamily () x ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2) := by
  rw [bumpPreFamily_apply, isotropicGaussianDensity_euclid1]
  simp only [mul_one, one_pow]
  have heq : -(x 0) ^ 2 / 2 = -(1 / 2 : ℝ) * (x 0) ^ 2 := by ring
  rw [heq]

private lemma bumpPost_le_exp (x : EuclideanSpace ℝ (Fin 1)) :
    bumpPostFamily () x ≤ bumpPostConst * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2) := by
  rw [bumpPostFamily_apply, bumpPostDensity_apply]
  exact mul_le_mul_of_nonneg_left (bumpPostRaw_le x) bumpPostConst_pos.le

private lemma norm_gradLog_bumpPre_le (x : EuclideanSpace ℝ (Fin 1)) :
    ‖InformationTheory.gradLogDensity (bumpPreFamily ()) x‖ ≤ 2 * (|x 0| + 1) := by
  rw [gradLogDensity_bumpPre, norm_smul, InformationTheory.norm_coordVec, mul_one,
    Real.norm_eq_abs, abs_neg]
  linarith [abs_nonneg (x 0)]

private lemma norm_gradLog_bumpPost_le (x : EuclideanSpace ℝ (Fin 1)) :
    ‖InformationTheory.gradLogDensity (bumpPostFamily ()) x‖ ≤ 2 * (|x 0| + 1) := by
  rw [gradLogDensity_bumpPost, norm_smul, InformationTheory.norm_coordVec, mul_one,
    Real.norm_eq_abs]
  have h1 : |-2 * x 0 - bumpSum (x 0)| ≤ |-2 * x 0| + |bumpSum (x 0)| := abs_sub _ _
  have h2 : |bumpSum (x 0)| ≤ 1 / 100 :=
    abs_le.mpr ⟨by linarith [bumpSum_nonneg (x 0)], bumpSum_le (x 0)⟩
  have h3 : |-2 * x 0| = 2 * |x 0| := by rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]
  linarith

private lemma abs_laplacian_bumpPre_le (x : EuclideanSpace ℝ (Fin 1)) :
    |InformationTheory.laplacianLogDensity (bumpPreFamily ()) x| ≤ 4 * (|x 0| + 1) ^ 2 := by
  rw [laplacianLogDensity_bumpPre, abs_neg, abs_one]
  nlinarith [abs_nonneg (x 0)]

private lemma abs_laplacian_bumpPost_le (x : EuclideanSpace ℝ (Fin 1)) :
    |InformationTheory.laplacianLogDensity (bumpPostFamily ()) x| ≤ 4 * (|x 0| + 1) ^ 2 := by
  rw [laplacianLogDensity_bumpPost]
  have h1 : |-2 - bumpSumDeriv (x 0)| ≤ |-2| + |bumpSumDeriv (x 0)| := abs_sub _ _
  have h2 : |bumpSumDeriv (x 0)| ≤ (7 / 4 : ℝ) * (|x 0| + 1) ^ 2 := abs_bumpSumDeriv_le (x 0)
  have h3 : (1 : ℝ) ≤ (|x 0| + 1) ^ 2 := by nlinarith [abs_nonneg (x 0)]
  have h0 : |(-2 : ℝ)| = 2 := by norm_num
  rw [h0] at h1
  linarith

private lemma sqrt_two_pi_inv_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by positivity [Real.pi_pos]))

/-- Hyvärinen regularity holds for `(bumpPreFamily (), bumpPreFamily ())`. -/
theorem hasHyvarinenRegularity_bump_ff :
    InformationTheory.HasHyvarinenRegularity (bumpPreFamily ()) (bumpPreFamily ()) :=
  InformationTheory.hasHyvarinenRegularity_isotropicGaussianDensity zero_lt_one zero_lt_one 0 0

/-- Hyvärinen regularity holds for `(bumpPreFamily (), bumpPostFamily ())`. -/
theorem hasHyvarinenRegularity_bump_fg :
    InformationTheory.HasHyvarinenRegularity (bumpPreFamily ()) (bumpPostFamily ()) :=
  hasHyvarinenRegularity_of_bounds
    (fun x ↦ InformationTheory.isotropicGaussianDensity_pos zero_lt_one 0 x)
    bumpPostDensity_pos bumpPre_cd2 contDiff_bumpPostDensity differentiable_gradLog_bumpPost
    sqrt_two_pi_inv_pos bumpPre_le_exp norm_gradLog_bumpPre_le norm_gradLog_bumpPost_le
    abs_laplacian_bumpPost_le

/-- Hyvärinen regularity holds for `(bumpPostFamily (), bumpPreFamily ())`. -/
theorem hasHyvarinenRegularity_bump_gf :
    InformationTheory.HasHyvarinenRegularity (bumpPostFamily ()) (bumpPreFamily ()) :=
  hasHyvarinenRegularity_of_bounds
    bumpPostDensity_pos (fun x ↦ InformationTheory.isotropicGaussianDensity_pos zero_lt_one 0 x)
    contDiff_bumpPostDensity bumpPre_cd2 differentiable_gradLog_bumpPre
    bumpPostConst_pos bumpPost_le_exp norm_gradLog_bumpPost_le norm_gradLog_bumpPre_le
    abs_laplacian_bumpPre_le

/-- Hyvärinen regularity holds for `(bumpPostFamily (), bumpPostFamily ())`. -/
theorem hasHyvarinenRegularity_bump_gg :
    InformationTheory.HasHyvarinenRegularity (bumpPostFamily ()) (bumpPostFamily ()) :=
  hasHyvarinenRegularity_of_bounds
    bumpPostDensity_pos bumpPostDensity_pos contDiff_bumpPostDensity contDiff_bumpPostDensity
    differentiable_gradLog_bumpPost bumpPostConst_pos bumpPost_le_exp norm_gradLog_bumpPost_le
    norm_gradLog_bumpPost_le abs_laplacian_bumpPost_le

private lemma fisherDivergence_pos_of_reg {p q : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hpp : InformationTheory.HasHyvarinenRegularity p p)
    (hpq : InformationTheory.HasHyvarinenRegularity p q)
    (hp_int : Integrable p)
    (hdiff_pos : ∃ U : Set (EuclideanSpace ℝ (Fin 1)), IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ U, (1 / 4 : ℝ) ≤ ‖InformationTheory.gradLogDensity p x -
        InformationTheory.gradLogDensity q x‖ ^ 2) :
    0 < InformationTheory.fisherDivergence p q := by
  obtain ⟨U, hU_open, hU_ne, hU_bd⟩ := hdiff_pos
  have hint_dom : Integrable (fun x ↦ (‖InformationTheory.gradLogDensity p x‖ ^ 2 +
      ‖InformationTheory.gradLogDensity q x‖ ^ 2) * p x) := by
    have heq : (fun x ↦ (‖InformationTheory.gradLogDensity p x‖ ^ 2 +
        ‖InformationTheory.gradLogDensity q x‖ ^ 2) * p x) =
        fun x ↦ ‖InformationTheory.gradLogDensity p x‖ ^ 2 * p x +
          ‖InformationTheory.gradLogDensity q x‖ ^ 2 * p x := by ext x; ring
    rw [heq]; exact hpp.integrable_sqNorm_gradLog_p.add hpq.integrable_sqNorm_gradLog_q
  have hp_cont := hpp.contDiff_p.continuous
  have hp_grad_cont : Continuous (InformationTheory.gradLogDensity p) :=
    continuous_gradLogDensity_of_contDiff hpp.pos_p hpp.contDiff_p
  have hint_df : Integrable (fun x ↦ (1 / 2 : ℝ) *
      ‖InformationTheory.gradLogDensity p x - InformationTheory.gradLogDensity q x‖ ^ 2 * p x) := by
    have hcont : Continuous (fun x ↦ (1 / 2 : ℝ) *
        ‖InformationTheory.gradLogDensity p x - InformationTheory.gradLogDensity q x‖ ^ 2 * p x) :=
      (continuous_const.mul ((hp_grad_cont.sub hpq.differentiable_gradLog_q.continuous).norm.pow
        2)).mul hp_cont
    refine hint_dom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (hpp.pos_p x).le)]
    have hpar : ‖InformationTheory.gradLogDensity p x - InformationTheory.gradLogDensity q x‖ ^ 2 ≤
        2 * (‖InformationTheory.gradLogDensity p x‖ ^ 2 +
          ‖InformationTheory.gradLogDensity q x‖ ^ 2) := by
      have htri : ‖InformationTheory.gradLogDensity p x - InformationTheory.gradLogDensity q x‖ ≤
          ‖InformationTheory.gradLogDensity p x‖ + ‖InformationTheory.gradLogDensity q x‖ :=
        norm_sub_le _ _
      have hsq : ‖InformationTheory.gradLogDensity p x - InformationTheory.gradLogDensity q x‖ ^ 2 ≤
          (‖InformationTheory.gradLogDensity p x‖ + ‖InformationTheory.gradLogDensity q x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖InformationTheory.gradLogDensity p x‖ -
        ‖InformationTheory.gradLogDensity q x‖)]
    calc (1 / 2 : ℝ) * ‖InformationTheory.gradLogDensity p x -
            InformationTheory.gradLogDensity q x‖ ^ 2 * p x
        ≤ (1 / 2 : ℝ) * (2 * (‖InformationTheory.gradLogDensity p x‖ ^ 2 +
            ‖InformationTheory.gradLogDensity q x‖ ^ 2)) * p x := by
          gcongr; exact (hpp.pos_p x).le
      _ = _ := by ring
  have hp_pos_U : 0 < ∫ x in U, p x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x ↦ (hpp.pos_p x).le)
      hp_int.integrableOn]
    have hsupp : Function.support p = Set.univ := by
      ext x; simp [(hpp.pos_p x).ne']
    rw [hsupp, Set.univ_inter]
    exact hU_open.measure_pos volume hU_ne
  have hset_ge : (1 / 8 : ℝ) * ∫ x in U, p x ≤
      ∫ x in U, (1 / 2 : ℝ) * ‖InformationTheory.gradLogDensity p x -
        InformationTheory.gradLogDensity q x‖ ^ 2 * p x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hp_int.integrableOn.const_mul _) hint_df.integrableOn
      hU_open.measurableSet fun x hx ↦ ?_
    have h1 := hU_bd x hx
    have h2 : 0 ≤ p x := (hpp.pos_p x).le
    calc (1 / 8 : ℝ) * p x = (1 / 2 : ℝ) * (1 / 4 : ℝ) * p x := by ring
      _ ≤ (1 / 2 : ℝ) * ‖InformationTheory.gradLogDensity p x -
            InformationTheory.gradLogDensity q x‖ ^ 2 * p x := by gcongr
  have hle_full : ∫ x in U, (1 / 2 : ℝ) * ‖InformationTheory.gradLogDensity p x -
        InformationTheory.gradLogDensity q x‖ ^ 2 * p x ≤
      InformationTheory.fisherDivergence p q := by
    rw [InformationTheory.fisherDivergence_def]
    exact setIntegral_le_integral hint_df (Eventually.of_forall fun x ↦
      mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (hpp.pos_p x).le)
  linarith

/-- Strict positivity of pre-to-post Fisher divergence `D_F(f ‖ g) > 0`. -/
theorem fisherDivergence_bump_fg_pos :
    0 < InformationTheory.fisherDivergence (bumpPreFamily ()) (bumpPostFamily ()) := by
  refine fisherDivergence_pos_of_reg hasHyvarinenRegularity_bump_ff hasHyvarinenRegularity_bump_fg
    (InformationTheory.integrable_isotropicGaussianDensity zero_lt_one 0)
    ⟨{x | 1 / 2 < x 0 ∧ x 0 < 1}, ?_, ?_, fun x hx ↦ ?_⟩
  · exact (isOpen_lt continuous_const continuous_coord0).inter
      (isOpen_lt continuous_coord0 continuous_const)
  · exact ⟨(MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) (fun _ ↦ (3 / 4 : ℝ)), by norm_num, by norm_num⟩
  · have hzero : bumpSum (x 0) = 0 := bumpSum_eq_zero_of_le_nine (by linarith [hx.2])
    rw [gradLogDensity_bumpPre, gradLogDensity_bumpPost, hzero, sub_zero, ← sub_smul, norm_smul,
      InformationTheory.norm_coordVec, mul_one, Real.norm_eq_abs]
    have hdiff : -(x 0) - (-2 * (x 0)) = x 0 := by ring
    rw [hdiff, sq_abs]
    nlinarith [hx.1]

/-- Strict positivity of post-to-pre Fisher divergence `D_F(g ‖ f) > 0`. -/
theorem fisherDivergence_bump_gf_pos :
    0 < InformationTheory.fisherDivergence (bumpPostFamily ()) (bumpPreFamily ()) := by
  refine fisherDivergence_pos_of_reg hasHyvarinenRegularity_bump_gg hasHyvarinenRegularity_bump_gf
    (by rw [bumpPostFamily_def, bumpPostDensity_def]; exact integrable_bumpPostRaw.const_mul _)
    ⟨{x | 1 / 2 < x 0 ∧ x 0 < 1}, ?_, ?_, fun x hx ↦ ?_⟩
  · exact (isOpen_lt continuous_const continuous_coord0).inter
      (isOpen_lt continuous_coord0 continuous_const)
  · exact ⟨(MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) (fun _ ↦ (3 / 4 : ℝ)), by norm_num, by norm_num⟩
  · have hzero : bumpSum (x 0) = 0 := bumpSum_eq_zero_of_le_nine (by linarith [hx.2])
    rw [gradLogDensity_bumpPre, gradLogDensity_bumpPost, hzero, sub_zero, ← sub_smul, norm_smul,
      InformationTheory.norm_coordVec, mul_one, Real.norm_eq_abs]
    have hdiff : -2 * (x 0) - (-(x 0)) = -(x 0) := by ring
    rw [hdiff, abs_neg, sq_abs]
    nlinarith [hx.1]

/-- Exact closed form for the score difference `S_H(x, f) - S_H(x, g)` in the 1D bump model. -/
theorem scoreDiff_bump (x : EuclideanSpace ℝ (Fin 1)) :
    scoreDiff bumpPreFamily bumpPostFamily () x =
      bumpSumDeriv (x 0) - (3 / 2 : ℝ) * (x 0) ^ 2 + 1 -
        2 * (x 0) * bumpSum (x 0) - (bumpSum (x 0)) ^ 2 / 2 := by
  rw [scoreDiff_apply, InformationTheory.hyvarinenScore_def, InformationTheory.hyvarinenScore_def,
    gradLogDensity_bumpPre, laplacianLogDensity_bumpPre, gradLogDensity_bumpPost,
    laplacianLogDensity_bumpPost, norm_smul, InformationTheory.norm_coordVec, mul_one,
    Real.norm_eq_abs, sq_abs, norm_smul, InformationTheory.norm_coordVec, mul_one,
    Real.norm_eq_abs, sq_abs]
  ring

private lemma scoreDiff_bump_sub_half_sq_le (x : EuclideanSpace ℝ (Fin 1)) :
    scoreDiff bumpPreFamily bumpPostFamily () x - (x 0) ^ 2 / 2 ≤
      -(1 / 5 : ℝ) * (x 0) ^ 2 + 1 := by
  rw [scoreDiff_bump]
  have hderiv := bumpSumDeriv_le_mul_sq (x 0)
  have hprod : 0 ≤ (x 0) * bumpSum (x 0) := by
    rcases le_or_gt (x 0) 9 with hx9 | hx9
    · rw [bumpSum_eq_zero_of_le_nine hx9, mul_zero]
    · exact mul_nonneg (by linarith) (bumpSum_nonneg (x 0))
  have hsq : 0 ≤ (bumpSum (x 0)) ^ 2 / 2 := by positivity
  linarith [sq_nonneg (x 0)]

/-- Existence of a positive SCUSUM multiplier `lam : Unit → ℝ` satisfying `E_∞[exp(Y_0)] = 1`. -/
theorem exists_bump_scusumMultiplier :
    ∃ lam : Unit → ℝ, 0 < lam () ∧
      Integrable (fun ω ↦ Real.exp (channelIncrement bumpPreFamily bumpPostFamily lam
        canonicalObs () 0 ω)) (canonicalPreChangeMeasure bumpPreFamily) ∧
      ∫ ω, Real.exp (channelIncrement bumpPreFamily bumpPostFamily lam
        canonicalObs () 0 ω) ∂(canonicalPreChangeMeasure bumpPreFamily) = 1 := by
  let hM := isChangePointFamily_bump
  let P_inf := canonicalPreChangeMeasure bumpPreFamily
  have hmeas_e : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      Real.exp (1 * scoreDiff bumpPreFamily bumpPostFamily () x)) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_scoreDiff bumpPreFamily bumpPostFamily ()))
  have hdom_int : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      Real.exp (1 * scoreDiff bumpPreFamily bumpPostFamily () x) * bumpPreFamily () x) := by
    have hbase := integrable_abs_add_one_pow_mul_exp_neg_mul_sq 0 (by norm_num : (0 : ℝ) < 1 / 5)
    refine (hbase.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 1)).mono'
      (hmeas_e.mul measurable_bumpPre).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [bumpPreFamily_apply, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (InformationTheory.isotropicGaussianDensity_nonneg zero_lt_one 0 x))]
    simp only [one_mul, isotropicGaussianDensity_euclid1, mul_one, one_pow,
      pow_zero]
    have hle := Real.exp_le_exp.mpr (scoreDiff_bump_sub_half_sq_le x)
    have hexp : Real.exp (scoreDiff bumpPreFamily bumpPostFamily () x) *
        Real.exp (-(x 0) ^ 2 / (2 : ℝ)) =
        Real.exp (scoreDiff bumpPreFamily bumpPostFamily () x - (x 0) ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp2 : Real.exp (-(1 / 5 : ℝ) * (x 0) ^ 2 + 1) =
        Real.exp 1 * Real.exp (-(1 / 5 : ℝ) * (x 0) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (scoreDiff bumpPreFamily bumpPostFamily () x) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x 0) ^ 2 / 2))
        = (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (scoreDiff bumpPreFamily bumpPostFamily () x - (x 0) ^ 2 / 2) := by
          rw [← hexp]; ring
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 5 : ℝ) * (x 0) ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left hle sqrt_two_pi_inv_pos.le
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 1 *
            Real.exp (-(1 / 5 : ℝ) * (x 0) ^ 2) := by
          rw [hexp2]; ring
  have hdens_int : Integrable (fun x ↦
      Real.exp (1 * scoreDiff bumpPreFamily bumpPostFamily () x))
      (densityMeasure (bumpPreFamily ())) :=
    (integrable_densityMeasure_iff measurable_bumpPre (fun x ↦
      InformationTheory.isotropicGaussianDensity_nonneg zero_lt_one 0 x)).mpr hdom_int
  have hmap_int : Integrable (fun x ↦
      Real.exp (1 * scoreDiff bumpPreFamily bumpPostFamily () x))
      (P_inf.map (canonicalObs () 0)) := (hM.map_inf () 0).symm ▸ hdens_int
  have ht0_int := (integrable_map_measure hmap_int.aestronglyMeasurable
    (hM.measurable_obs () 0).aemeasurable).mp hmap_int
  have ht0_eq : ∫ ω, Real.exp (1 * scoreDiff bumpPreFamily bumpPostFamily ()
      (canonicalObs () 0 ω)) ∂P_inf =
      ∫ x, Real.exp (scoreDiff bumpPreFamily bumpPostFamily () x) * bumpPreFamily () x := by
    rw [← integral_map (hM.measurable_obs () 0).aemeasurable hmeas_e.aestronglyMeasurable,
      hM.map_inf () 0, integral_densityMeasure measurable_bumpPre (fun x ↦
        InformationTheory.isotropicGaussianDensity_nonneg zero_lt_one 0 x)]
    simp only [one_mul]
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | |x 0| < 2}
  have hS_meas : MeasurableSet S := (continuous_abs.comp continuous_coord0).measurable
    measurableSet_Iio
  let ghalf : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x ↦ (Real.exp 1 / 2) * InformationTheory.isotropicGaussianDensity 0 (1 / 2) x
  have hghalf_int : Integrable ghalf :=
    (InformationTheory.integrable_isotropicGaussianDensity (by norm_num : (0 : ℝ) < 1 / 2)
      0).const_mul _
  have hghalf_val : ∫ x, ghalf x = Real.exp 1 / 2 := by
    rw [integral_const_mul, InformationTheory.integral_isotropicGaussianDensity
      (by norm_num : (0 : ℝ) < 1 / 2) 0, mul_one]
  have hS_eq : Set.EqOn (fun x ↦ Real.exp (scoreDiff bumpPreFamily bumpPostFamily () x) *
      bumpPreFamily () x) ghalf S := fun x hx ↦ by
    have hx' : |x 0| < 2 := hx
    have hx9 : x 0 ≤ 9 := by linarith [(abs_lt.mp hx').2]
    have hU : scoreDiff bumpPreFamily bumpPostFamily () x = -(3 / 2 : ℝ) * (x 0) ^ 2 + 1 := by
      rw [scoreDiff_bump, bumpSum_eq_zero_of_le_nine hx9, bumpSumDeriv_eq_zero_of_le_nine hx9]
      ring
    dsimp only
    rw [hU, bumpPreFamily_apply, isotropicGaussianDensity_euclid1]
    have hexp : Real.exp (-(3 / 2 : ℝ) * (x 0) ^ 2 + 1) * Real.exp (-(x 0) ^ 2 / (2 * 1 ^ 2)) =
        Real.exp 1 * Real.exp (-(x 0) ^ 2 / (2 * (1 / 2 : ℝ) ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp (-(3 / 2 : ℝ) * (x 0) ^ 2 + 1) *
          ((Real.sqrt (2 * Real.pi) * 1)⁻¹ * Real.exp (-(x 0) ^ 2 / (2 * 1 ^ 2)))
        = (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-(3 / 2 : ℝ) * (x 0) ^ 2 + 1) * Real.exp (-(x 0) ^ 2 / (2 * 1 ^ 2))) := by
          ring
      _ = ghalf x := by
          dsimp [ghalf]
          rw [isotropicGaussianDensity_euclid1, hexp]
          field_simp
  have hSc_le : ∀ x ∈ Sᶜ, ghalf x ≤ Real.exp (-5) * bumpPreFamily () x := fun x hx ↦ by
    have h2 : 2 ≤ |x 0| := by simpa [S] using hx
    have hsq : 4 ≤ (x 0) ^ 2 := by nlinarith [sq_abs (x 0)]
    dsimp [ghalf]
    rw [bumpPreFamily_apply, isotropicGaussianDensity_euclid1, isotropicGaussianDensity_euclid1]
    have h2sq : -(x 0) ^ 2 / (2 * (1 / 2 : ℝ) ^ 2) = -2 * (x 0) ^ 2 := by ring
    have h1sq : -(x 0) ^ 2 / (2 * (1 : ℝ) ^ 2) = -(1 / 2 : ℝ) * (x 0) ^ 2 := by ring
    have hexp : Real.exp 1 * Real.exp (-(x 0) ^ 2 / (2 * (1 / 2 : ℝ) ^ 2)) ≤
        Real.exp (-5) * Real.exp (-(x 0) ^ 2 / (2 * 1 ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, h2sq, h1sq]
      linarith
    calc (Real.exp 1 / 2) *
          ((Real.sqrt (2 * Real.pi) * (1 / 2 : ℝ))⁻¹ *
            Real.exp (-(x 0) ^ 2 / (2 * (1 / 2 : ℝ) ^ 2)))
        = (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp 1 * Real.exp (-(x 0) ^ 2 / (2 * (1 / 2 : ℝ) ^ 2))) := by
          field_simp
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-5) * Real.exp (-(x 0) ^ 2 / (2 * 1 ^ 2))) :=
          mul_le_mul_of_nonneg_left hexp sqrt_two_pi_inv_pos.le
      _ = Real.exp (-5) * ((Real.sqrt (2 * Real.pi) * 1)⁻¹ *
            Real.exp (-(x 0) ^ 2 / (2 * 1 ^ 2))) := by
          ring
  have hSc_int_le : ∫ x in Sᶜ, ghalf x ≤ Real.exp (-5) := by
    have h1 : ∫ x in Sᶜ, ghalf x ≤ ∫ x in Sᶜ, Real.exp (-5) * bumpPreFamily () x :=
      setIntegral_mono_on hghalf_int.integrableOn
        ((InformationTheory.integrable_isotropicGaussianDensity zero_lt_one 0).const_mul
          _).integrableOn
        hS_meas.compl hSc_le
    have h2 : ∫ x in Sᶜ, Real.exp (-5) * bumpPreFamily () x ≤
        ∫ x, Real.exp (-5) * bumpPreFamily () x :=
      setIntegral_le_integral
        ((InformationTheory.integrable_isotropicGaussianDensity zero_lt_one 0).const_mul _)
        (Eventually.of_forall fun x ↦ mul_nonneg (Real.exp_pos _).le
          (InformationTheory.isotropicGaussianDensity_nonneg zero_lt_one 0 x))
    have h3 : ∫ x, Real.exp (-5) * bumpPreFamily () x = Real.exp (-5) := by
      rw [integral_const_mul, bumpPreFamily_def,
        InformationTheory.integral_isotropicGaussianDensity zero_lt_one 0, mul_one]
    exact h1.trans (h2.trans_eq h3)
  have hS_val : Real.exp 1 / 2 - Real.exp (-5) ≤ ∫ x in S, ghalf x := by
    have hadd := integral_add_compl hS_meas hghalf_int
    linarith [hghalf_val]
  have ht0_ge : 1 ≤ ∫ ω, Real.exp (1 * scoreDiff bumpPreFamily bumpPostFamily ()
      (canonicalObs () 0 ω)) ∂P_inf := by
    have hle1 : ∫ x in S, ghalf x ≤
        ∫ x, Real.exp (scoreDiff bumpPreFamily bumpPostFamily () x) * bumpPreFamily () x := by
      rw [← setIntegral_congr_fun hS_meas hS_eq]
      exact setIntegral_le_integral (by simpa only [one_mul] using hdom_int)
        (Eventually.of_forall fun x ↦ mul_nonneg (Real.exp_pos _).le
          (InformationTheory.isotropicGaussianDensity_nonneg zero_lt_one 0 x))
    have hexp1 : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp5 : Real.exp (-5) < 1 / 32 := by
      rw [Real.exp_neg]
      have h5 : (32 : ℝ) < Real.exp 5 := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        have h2 : (2 : ℝ) < Real.exp 1 := by linarith
        calc (32 : ℝ) = 2 ^ 5 := by norm_num
          _ < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ h2 (by norm_num) (by decide)
      rw [one_div]
      exact (inv_lt_inv₀ (Real.exp_pos 5) (by norm_num)).mpr h5
    linarith [ht0_eq]
  obtain ⟨lam₀, hlam₀_pos, hlam₀_int, hlam₀_eq⟩ := exists_scusumMultiplier_of_mgf_ge_one hM
    hasHyvarinenRegularity_bump_ff hasHyvarinenRegularity_bump_fg
    fisherDivergence_bump_fg_pos zero_lt_one ht0_int ht0_ge
  exact ⟨fun _ ↦ lam₀, hlam₀_pos,
    by simpa only [channelIncrement_apply, scusumIncrement_apply] using hlam₀_int,
    by simpa only [channelIncrement_apply, scusumIncrement_apply] using hlam₀_eq⟩

end BumpModel

end Papers.arxiv_2511_03967
