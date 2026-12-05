module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carfagnini, "A note on small
   probabilities for spherical random fields at a critical regime", arXiv:2508.08562 (v1),
   https://arxiv.org/abs/2508.08562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2508_08562.Defs
public import Papers.arxiv_2508_08562.SphericalHarmonics

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Non-Vacuity Witness for Critical-Regime Isotropic Spherical Gaussian Fields

Constructs an explicit probability space `(CriticalFieldOmega, criticalFieldMeasure)` supporting
an infinite-dimensional centered isotropic spherical Gaussian random field `criticalWitnessField`
with critical $\ell^{-4}$ angular power spectrum `criticalWitnessSpectrum` satisfying
`IsotropicSphericalGaussianField` and `HasCriticalPowerSpectrum` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_08562.CriticalFieldOmega`,
  `Papers.arxiv_2508_08562.criticalFieldMeasure`,
  `Papers.arxiv_2508_08562.criticalFieldMeasure_def`,
  `Papers.arxiv_2508_08562.instIsProbabilityMeasureCriticalFieldMeasure`:
  infinite product probability space of i.i.d. standard Gaussian spherical harmonic modes.
* `Papers.arxiv_2508_08562.criticalWitnessSpectrum`,
  `Papers.arxiv_2508_08562.criticalWitnessSpectrum_def`,
  `Papers.arxiv_2508_08562.hasCriticalPowerSpectrum_criticalWitness`:
  critical power spectrum $C_0 = 0$, $C_\ell = \ell^{-4}$ ($\ell \ge 1$).
* `Papers.arxiv_2508_08562.criticalWitnessField`,
  `Papers.arxiv_2508_08562.continuous_criticalWitnessField`,
  `Papers.arxiv_2508_08562.measurable_criticalWitnessField`,
  `Papers.arxiv_2508_08562.isotropicSphericalGaussianField_criticalWitness`,
  `Papers.arxiv_2508_08562.exists_critical_isotropicSphericalGaussianField`:
  almost-surely convergent, everywhere sample-continuous Karhunen--Loève realization and
  joint non-vacuity witness for `IsotropicSphericalGaussianField` and
  `HasCriticalPowerSpectrum`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2508_08562

/-! ### 1. Product Gaussian Probability Space and Critical Power Spectrum -/

/-- Sample space of independent real spherical harmonic Gaussian coefficients
$\{\xi_{\ell m} : \ell \in \mathbb{N},\ 0 \le m \le 2\ell\}$. -/
abbrev CriticalFieldOmega : Type := (Σ ℓ : ℕ, Fin (2 * ℓ + 1)) → ℝ

/-- Infinite product probability measure of i.i.d. standard normal coefficients
$\mathcal{N}(0, 1)$ indexed by `(ℓ, m)`. -/
@[expose] def criticalFieldMeasure : Measure CriticalFieldOmega :=
  Measure.infinitePi (fun _ ↦ ProbabilityTheory.gaussianReal 0 1)

/-- Definitional unfolding of `criticalFieldMeasure`. -/
theorem criticalFieldMeasure_def :
    criticalFieldMeasure = Measure.infinitePi (fun _ ↦ ProbabilityTheory.gaussianReal 0 1) :=
  rfl

/-- `criticalFieldMeasure` is a probability measure. -/
scoped instance instIsProbabilityMeasureCriticalFieldMeasure :
    IsProbabilityMeasure criticalFieldMeasure := by
  rw [criticalFieldMeasure_def]
  infer_instance

/-- Critical angular power spectrum $C_0 = 0$ and $C_\ell = \ell^{-4}$ for $\ell \ge 1$. -/
@[expose] def criticalWitnessSpectrum (ℓ : ℕ) : ℝ :=
  if ℓ = 0 then 0 else (ℓ : ℝ) ^ (-4 : ℝ)

/-- Definitional unfolding of `criticalWitnessSpectrum`. -/
theorem criticalWitnessSpectrum_def (ℓ : ℕ) :
    criticalWitnessSpectrum ℓ = if ℓ = 0 then 0 else (ℓ : ℝ) ^ (-4 : ℝ) := rfl

/-- Value of `criticalWitnessSpectrum` at degree zero. -/
@[simp] theorem criticalWitnessSpectrum_zero : criticalWitnessSpectrum 0 = 0 := by
  simp [criticalWitnessSpectrum_def]

/-- Value of `criticalWitnessSpectrum` at positive degree $\ell \ge 1$. -/
theorem criticalWitnessSpectrum_of_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    criticalWitnessSpectrum ℓ = (ℓ : ℝ) ^ (-4 : ℝ) := by
  simp [criticalWitnessSpectrum_def, Nat.ne_of_gt hℓ]

/-- Nonnegativity of `criticalWitnessSpectrum`. -/
theorem criticalWitnessSpectrum_nonneg (ℓ : ℕ) : 0 ≤ criticalWitnessSpectrum ℓ := by
  rw [criticalWitnessSpectrum_def]
  split_ifs
  · exact le_rfl
  · positivity

/-- The spectrum `criticalWitnessSpectrum` satisfies `HasCriticalPowerSpectrum` with $c = 1$. -/
theorem hasCriticalPowerSpectrum_criticalWitness :
    HasCriticalPowerSpectrum criticalWitnessSpectrum := by
  refine ⟨1, le_rfl, fun ℓ hℓ ↦ ?_⟩
  simp [criticalWitnessSpectrum_of_pos hℓ]

/-- Weighted summability of `criticalWitnessSpectrum`. -/
theorem summable_criticalWitnessSpectrum :
    Summable (fun ℓ : ℕ ↦ criticalWitnessSpectrum ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi))) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hdom : Summable (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (-3 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  refine Summable.of_nonneg_of_le
    (fun ℓ ↦ mul_nonneg (criticalWitnessSpectrum_nonneg ℓ) (by positivity)) (fun ℓ ↦ ?_) hdom
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · simp
  · have hℓ1 : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ
    have hℓr : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
    rw [criticalWitnessSpectrum_of_pos hℓ1]
    have hfrac : (2 * (ℓ : ℝ) + 1) / (4 * Real.pi) ≤ (ℓ : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hpow : (ℓ : ℝ) ^ (-4 : ℝ) * (ℓ : ℝ) = (ℓ : ℝ) ^ (-3 : ℝ) := by
      have hpos : (0 : ℝ) < (ℓ : ℝ) := by positivity
      calc (ℓ : ℝ) ^ (-4 : ℝ) * (ℓ : ℝ)
          = (ℓ : ℝ) ^ (-4 : ℝ) * (ℓ : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (ℓ : ℝ) ^ ((-4 : ℝ) + 1) := (Real.rpow_add hpos _ _).symm
        _ = (ℓ : ℝ) ^ (-3 : ℝ) := by norm_num
    calc (ℓ : ℝ) ^ (-4 : ℝ) * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi))
        ≤ (ℓ : ℝ) ^ (-4 : ℝ) * (ℓ : ℝ) := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = (ℓ : ℝ) ^ (-3 : ℝ) := hpow

/-! ### 2. Explicit Finite Sphere Nets -/

private def witnessBasePt : Sphere2 := ⟨WithLp.toLp 2 ![1, 0, 0], by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three]⟩

private def gridVec (v : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i ↦ (v i : ℝ))

private def gridPoint (v : Fin 3 → ℤ) : Sphere2 :=
  if h : v = 0 then witnessBasePt
  else ⟨‖gridVec v‖⁻¹ • gridVec v, by
    have hne : gridVec v ≠ 0 := by
      intro hz
      apply h
      ext i
      have hi := congrFun (congrArg WithLp.ofLp hz) i
      simpa [gridVec] using hi
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos
      (inv_pos.mpr (norm_pos_iff.mpr hne)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩

private def gridBox (ℓ : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(4 * (ℓ : ℤ) ^ 3)) (4 * (ℓ : ℤ) ^ 3)

private def sphereNet (ℓ : ℕ) : Finset Sphere2 := by
  classical
  exact (gridBox ℓ).image gridPoint

private lemma card_gridBox (ℓ : ℕ) : (gridBox ℓ).card = (8 * ℓ ^ 3 + 1) ^ 3 := by
  rw [gridBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Int.card_Icc]
  have hcast : 4 * (ℓ : ℤ) ^ 3 + 1 - -(4 * (ℓ : ℤ) ^ 3) = ((8 * ℓ ^ 3 + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hcast, Int.toNat_natCast]

private lemma card_sphereNet_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (sphereNet ℓ).card ≤ 729 * ℓ ^ 9 := by
  classical
  have h1 : (sphereNet ℓ).card ≤ (gridBox ℓ).card := by
    dsimp [sphereNet]
    exact Finset.card_image_le
  rw [card_gridBox] at h1
  have hℓ3 : 1 ≤ ℓ ^ 3 := Nat.one_le_pow 3 ℓ hℓ
  have hbase : 8 * ℓ ^ 3 + 1 ≤ 9 * ℓ ^ 3 := by omega
  have hpow : (8 * ℓ ^ 3 + 1) ^ 3 ≤ (9 * ℓ ^ 3) ^ 3 := Nat.pow_le_pow_left hbase 3
  have h9 : (9 * ℓ ^ 3) ^ 3 = 729 * ℓ ^ 9 := by ring
  omega

private lemma exists_mem_sphereNet_norm_sub_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : Sphere2) :
    ∃ z ∈ sphereNet ℓ, ‖x.1 - z.1‖ ≤ (ℓ : ℝ) ^ (-3 : ℝ) := by
  classical
  let K : ℕ := 4 * ℓ ^ 3
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  let v : Fin 3 → ℤ := fun i ↦ round ((K : ℝ) * x.1 i)
  have hx1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hv_mem : v ∈ gridBox ℓ := by
    rw [gridBox, Fintype.mem_piFinset]
    intro i
    have hxi : |x.1 i| ≤ 1 := by
      simpa [hx1] using PiLp.norm_apply_le x.1 i
    have hKxi : |(K : ℝ) * x.1 i| ≤ (K : ℝ) := by
      rw [abs_mul, abs_of_pos hKpos]
      exact mul_le_of_le_one_right hKpos.le hxi
    have hsub : |(K : ℝ) * x.1 i - (v i : ℝ)| ≤ 1 / 2 := abs_sub_round ((K : ℝ) * x.1 i)
    have hvi : |(v i : ℝ)| ≤ (K : ℝ) + 1 / 2 := by
      have := abs_sub_abs_le_abs_sub (v i : ℝ) ((K : ℝ) * x.1 i)
      rw [abs_sub_comm] at this
      linarith
    have hle_int : -(K : ℤ) ≤ v i ∧ v i ≤ (K : ℤ) := by
      have h1 : -((K : ℝ) + 1 / 2) ≤ (v i : ℝ) ∧ (v i : ℝ) ≤ (K : ℝ) + 1 / 2 := abs_le.mp hvi
      have hKcast : ((K : ℤ) : ℝ) = (K : ℝ) := Int.cast_natCast K
      constructor
      · have hlt : -((K : ℤ) : ℝ) - 1 < (v i : ℝ) := by rw [hKcast]; linarith
        have hlt_z : -(K : ℤ) - 1 < v i := by exact_mod_cast hlt
        omega
      · have hlt : (v i : ℝ) < ((K : ℤ) : ℝ) + 1 := by rw [hKcast]; linarith
        have hlt_z : v i < (K : ℤ) + 1 := by exact_mod_cast hlt
        omega
    rw [Finset.mem_Icc]
    simpa [K] using hle_int
  let y : EuclideanSpace ℝ (Fin 3) := (K : ℝ)⁻¹ • gridVec v
  have hy_diff_coord (i : Fin 3) : |y i - x.1 i| ≤ (2 * (K : ℝ))⁻¹ := by
    have hsub : |(v i : ℝ) - (K : ℝ) * x.1 i| ≤ 1 / 2 := by
      rw [abs_sub_comm]
      exact abs_sub_round ((K : ℝ) * x.1 i)
    have heq : y i - x.1 i = ((v i : ℝ) - (K : ℝ) * x.1 i) / (K : ℝ) := by
      simp only [y, gridVec, PiLp.smul_apply, smul_eq_mul]
      field_simp [hKpos.ne']
    rw [heq, abs_div, abs_of_pos hKpos, div_le_iff₀ hKpos]
    calc |(v i : ℝ) - (K : ℝ) * x.1 i|
        ≤ 1 / 2 := hsub
      _ = (2 * (K : ℝ))⁻¹ * (K : ℝ) := by field_simp [hKpos.ne']
  have hy_norm_sq : ‖y - x.1‖ ^ 2 ≤ 3 / (4 * (K : ℝ) ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin 3, ‖(y - x.1) i‖ ^ 2
        = ∑ i : Fin 3, |y i - x.1 i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Real.norm_eq_abs]
      _ ≤ ∑ _ : Fin 3, ((2 * (K : ℝ))⁻¹) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact pow_le_pow_left₀ (abs_nonneg _) (hy_diff_coord i) 2
      _ = 3 / (4 * (K : ℝ) ^ 2) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
  have hK4 : (4 : ℝ) ≤ (K : ℝ) := by
    have : 4 ≤ K := by dsimp [K]; nlinarith [Nat.one_le_pow 3 ℓ hℓ]
    exact_mod_cast this
  have hy_norm_le : ‖y - x.1‖ ≤ (K : ℝ)⁻¹ := by
    have hsq : ‖y - x.1‖ ^ 2 ≤ ((K : ℝ)⁻¹) ^ 2 := by
      calc ‖y - x.1‖ ^ 2
          ≤ 3 / (4 * (K : ℝ) ^ 2) := hy_norm_sq
        _ ≤ 4 / (4 * (K : ℝ) ^ 2) := by gcongr; norm_num
        _ = ((K : ℝ)⁻¹) ^ 2 := by ring
    nlinarith [norm_nonneg (y - x.1), inv_nonneg.mpr hKpos.le]
  have hy_pos : 0 < ‖y‖ := by
    have hle : 1 - ‖y - x.1‖ ≤ ‖y‖ := by
      have htri : ‖x.1‖ ≤ ‖y‖ + ‖x.1 - y‖ := by
        simpa [sub_eq_add_neg] using norm_add_le y (x.1 - y)
      rw [hx1, norm_sub_rev] at htri
      linarith
    have hKinv : (K : ℝ)⁻¹ ≤ 1 / 4 := (inv_anti₀ (by norm_num) hK4).trans_eq (by norm_num)
    linarith
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hy0 : y = 0 := by
      ext i
      simp [y, gridVec, hv0]
    rw [hy0, norm_zero] at hy_pos
    exact lt_irrefl 0 hy_pos
  let z : Sphere2 := gridPoint v
  have hz_mem : z ∈ sphereNet ℓ := by
    dsimp [sphereNet]
    exact Finset.mem_image_of_mem gridPoint hv_mem
  have hz_eq : z.1 = ‖y‖⁻¹ • y := by
    have hz_def : z.1 = ‖gridVec v‖⁻¹ • gridVec v := by
      simp [z, gridPoint, hv_ne]
    rw [hz_def]
    have hgy : y = (K : ℝ)⁻¹ • gridVec v := rfl
    rw [hgy, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hKpos), smul_smul]
    congr 1
    rw [mul_inv, inv_inv]
    field_simp [hKpos.ne']
  have hz_proj : ‖z.1 - y‖ = |1 - ‖y‖| := by
    rw [hz_eq, show ‖y‖⁻¹ • y - y = (‖y‖⁻¹ - 1) • y by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, show |‖y‖⁻¹ - 1| * ‖y‖ = |(‖y‖⁻¹ - 1) * ‖y‖| by
        rw [abs_mul, abs_of_pos hy_pos],
      sub_mul, inv_mul_cancel₀ hy_pos.ne', one_mul, abs_sub_comm]
  have h1my : |1 - ‖y‖| ≤ ‖y - x.1‖ := by
    conv_lhs => rw [← hx1]
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le y x.1
  have hzx : ‖x.1 - z.1‖ ≤ 2 * (K : ℝ)⁻¹ := by
    calc ‖x.1 - z.1‖
        = ‖(x.1 - y) + (y - z.1)‖ := by abel_nf
      _ ≤ ‖x.1 - y‖ + ‖y - z.1‖ := norm_add_le _ _
      _ = ‖y - x.1‖ + ‖z.1 - y‖ := by rw [norm_sub_rev x.1 y, norm_sub_rev y z.1]
      _ ≤ ‖y - x.1‖ + ‖y - x.1‖ := by rw [hz_proj]; linarith
      _ ≤ 2 * (K : ℝ)⁻¹ := by linarith
  have h2K : 2 * (K : ℝ)⁻¹ ≤ (ℓ : ℝ) ^ (-3 : ℝ) := by
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    rw [show (ℓ : ℝ) ^ (-3 : ℝ) = ((ℓ : ℝ) ^ 3)⁻¹ by
      rw [Real.rpow_neg hℓpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    have hKeq : (K : ℝ) = 4 * (ℓ : ℝ) ^ 3 := by dsimp [K]; push_cast; ring
    rw [hKeq]
    have hl3 : (0 : ℝ) < (ℓ : ℝ) ^ 3 := by positivity
    field_simp [hl3.ne']
    linarith
  exact ⟨z, hz_mem, hzx.trans h2K⟩

/-! ### 3. Degree-$\ell$ Mode Sums and Sub-Gaussian Tail Bounds -/

private def modeSum (ℓ : ℕ) (x : Sphere2) (ω : CriticalFieldOmega) : ℝ :=
  Real.sqrt (criticalWitnessSpectrum ℓ) *
    ∑ m : Fin (2 * ℓ + 1), ω ⟨ℓ, m⟩ * realSphericalHarmonic ℓ m x

private lemma measurable_modeSum (ℓ : ℕ) (x : Sphere2) : Measurable (modeSum ℓ x) := by
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum Finset.univ fun m _ ↦ ?_
  exact (measurable_pi_apply (⟨ℓ, m⟩ : Σ k : ℕ, Fin (2 * k + 1))).mul_const _

private lemma continuous_modeSum (ℓ : ℕ) (ω : CriticalFieldOmega) :
    Continuous (fun x : Sphere2 ↦ modeSum ℓ x ω) := by
  refine continuous_const.mul ?_
  refine continuous_finsetSum Finset.univ fun m _ ↦ ?_
  exact continuous_const.mul (continuous_realSphericalHarmonic ℓ m)

private lemma hasLaw_coord (i : Σ ℓ : ℕ, Fin (2 * ℓ + 1)) :
    HasLaw (fun ω : CriticalFieldOmega ↦ ω i) (gaussianReal 0 1) criticalFieldMeasure where
  aemeasurable := (measurable_pi_apply i).aemeasurable
  map_eq := by rw [criticalFieldMeasure_def, Measure.infinitePi_map_eval]

private lemma hasSubgaussianMGF_coord (i : Σ ℓ : ℕ, Fin (2 * ℓ + 1)) :
    HasSubgaussianMGF (fun ω : CriticalFieldOmega ↦ ω i) 1 criticalFieldMeasure := by
  have hlaw := hasLaw_coord i
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (gaussianReal 0 1) :=
      integrable_exp_mul_gaussianReal t
    rw [← hlaw.map_eq, integrable_map_measure (by fun_prop) hlaw.aemeasurable] at hint
    exact hint
  · rw [mgf_gaussianReal hlaw t]
    simp

private lemma iIndepFun_coords :
    iIndepFun (fun (i : Σ ℓ : ℕ, Fin (2 * ℓ + 1)) (ω : CriticalFieldOmega) ↦ ω i)
      criticalFieldMeasure := by
  rw [criticalFieldMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)

private lemma hasSubgaussianMGF_modeSum {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (z : Sphere2) :
    HasSubgaussianMGF (modeSum ℓ z) ⟨(ℓ : ℝ) ^ (-3 : ℝ), by positivity⟩ criticalFieldMeasure := by
  let a : Fin (2 * ℓ + 1) → ℝ := fun m ↦
    Real.sqrt (criticalWitnessSpectrum ℓ) * realSphericalHarmonic ℓ m z
  let Y : Fin (2 * ℓ + 1) → CriticalFieldOmega → ℝ := fun m ω ↦ a m * ω ⟨ℓ, m⟩
  have hsum_eq : modeSum ℓ z = fun ω ↦ ∑ m : Fin (2 * ℓ + 1), Y m ω := by
    ext ω
    simp only [modeSum, Y, a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hindep : iIndepFun Y criticalFieldMeasure := by
    have hpre : iIndepFun (fun (m : Fin (2 * ℓ + 1)) (ω : CriticalFieldOmega) ↦ ω ⟨ℓ, m⟩)
        criticalFieldMeasure :=
      iIndepFun_coords.precomp fun m₁ m₂ h ↦ by simpa using h
    exact hpre.comp (fun m x ↦ a m * x) (fun m ↦ by fun_prop)
  have hsubg : ∀ m ∈ (Finset.univ : Finset (Fin (2 * ℓ + 1))),
      HasSubgaussianMGF (Y m) (NNReal.mk (a m ^ 2) (sq_nonneg _)) criticalFieldMeasure := by
    intro m _
    have hm := (hasSubgaussianMGF_coord ⟨ℓ, m⟩).const_mul (a m)
    convert hm
    exact (mul_one (⟨a m ^ 2, sq_nonneg (a m)⟩ : ℝ≥0)).symm
  have hsum_subg := HasSubgaussianMGF.sum_of_iIndepFun hindep hsubg
  rw [← hsum_eq] at hsum_subg
  have hvar_eq :
      ((∑ m : Fin (2 * ℓ + 1), NNReal.mk (a m ^ 2) (sq_nonneg (a m)) : ℝ≥0) : ℝ) =
        criticalWitnessSpectrum ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) := by
    simp only [NNReal.coe_sum, NNReal.coe_mk]
    calc ∑ m : Fin (2 * ℓ + 1), (Real.sqrt (criticalWitnessSpectrum ℓ) *
            realSphericalHarmonic ℓ m z) ^ 2
        = ∑ m : Fin (2 * ℓ + 1), criticalWitnessSpectrum ℓ *
            (realSphericalHarmonic ℓ m z * realSphericalHarmonic ℓ m z) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt (criticalWitnessSpectrum_nonneg ℓ)]
          ring
      _ = criticalWitnessSpectrum ℓ *
            ∑ m : Fin (2 * ℓ + 1), realSphericalHarmonic ℓ m z * realSphericalHarmonic ℓ m z := by
          rw [← Finset.mul_sum]
      _ = criticalWitnessSpectrum ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) := by
          rw [sphericalHarmonic_addition, inner_self_sphere2, Polynomial.legendre_eval_one, mul_one]
  have hvar_le :
      ((∑ m : Fin (2 * ℓ + 1), NNReal.mk (a m ^ 2) (sq_nonneg (a m)) : ℝ≥0) : ℝ) ≤
        (ℓ : ℝ) ^ (-3 : ℝ) := by
    rw [hvar_eq, criticalWitnessSpectrum_of_pos hℓ]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hℓr : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hfrac : (2 * (ℓ : ℝ) + 1) / (4 * Real.pi) ≤ (ℓ : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hpos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    calc (ℓ : ℝ) ^ (-4 : ℝ) * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi))
        ≤ (ℓ : ℝ) ^ (-4 : ℝ) * (ℓ : ℝ) := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = (ℓ : ℝ) ^ (-4 : ℝ) * (ℓ : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (ℓ : ℝ) ^ (-3 : ℝ) := by
          rw [← Real.rpow_add hpos]
          norm_num
  refine ⟨hsum_subg.integrable_exp_mul, fun t ↦ (hsum_subg.mgf_le t).trans ?_⟩
  apply Real.exp_le_exp.mpr
  change ((∑ m : Fin (2 * ℓ + 1), NNReal.mk (a m ^ 2) (sq_nonneg (a m)) : ℝ≥0) : ℝ) * t ^ 2 / 2 ≤
      (ℓ : ℝ) ^ (-3 : ℝ) * t ^ 2 / 2
  gcongr

private def threshMode (ℓ : ℕ) : ℝ :=
  Real.sqrt (40 * (ℓ : ℝ) ^ (-3 : ℝ) * Real.log ((ℓ : ℝ) + 2))

private def threshCoord (ℓ : ℕ) : ℝ :=
  Real.sqrt (10 * Real.log ((ℓ : ℝ) + 2))

private def badSet (ℓ : ℕ) : Set CriticalFieldOmega :=
  {ω | (∃ z ∈ sphereNet ℓ, threshMode ℓ < |modeSum ℓ z ω|) ∨
    (∃ m : Fin (2 * ℓ + 1), threshCoord ℓ < |ω ⟨ℓ, m⟩|)}

private lemma measurableSet_badSet (ℓ : ℕ) : MeasurableSet (badSet ℓ) := by
  have h1 : MeasurableSet {ω : CriticalFieldOmega | ∃ z ∈ sphereNet ℓ,
      threshMode ℓ < |modeSum ℓ z ω|} := by
    rw [show {ω : CriticalFieldOmega | ∃ z ∈ sphereNet ℓ, threshMode ℓ < |modeSum ℓ z ω|} =
        ⋃ z ∈ sphereNet ℓ, {ω | threshMode ℓ < |modeSum ℓ z ω|} by ext; simp]
    refine Finset.measurableSet_biUnion _ fun z _ ↦ ?_
    exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_modeSum ℓ z))
  have h2 : MeasurableSet {ω : CriticalFieldOmega | ∃ m : Fin (2 * ℓ + 1),
      threshCoord ℓ < |ω ⟨ℓ, m⟩|} := by
    rw [show {ω : CriticalFieldOmega | ∃ m : Fin (2 * ℓ + 1), threshCoord ℓ < |ω ⟨ℓ, m⟩|} =
        ⋃ m : Fin (2 * ℓ + 1), {ω | threshCoord ℓ < |ω ⟨ℓ, m⟩|} by ext; simp]
    refine MeasurableSet.iUnion fun m ↦ ?_
    exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_pi_apply (⟨ℓ, m⟩ : Σ k : ℕ, Fin (2 * k + 1))))
  exact h1.union h2

private lemma measure_abs_gt_le {X : CriticalFieldOmega → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c criticalFieldMeasure) {t : ℝ} (ht : 0 ≤ t) :
    criticalFieldMeasure.real {ω | t < |X ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by
  have hsub : {ω | t < |X ω|} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ -X ω} := by
    intro ω hω
    rcases le_total 0 (X ω) with h | h
    · left; rw [mem_ofPred_eq] at hω ⊢; linarith [abs_of_nonneg h]
    · right; rw [mem_ofPred_eq] at hω ⊢; linarith [abs_of_nonpos h]
  have h1 : criticalFieldMeasure.real {ω | t ≤ X ω} ≤ Real.exp (-t ^ 2 / (2 * (c : ℝ))) :=
    hX.measure_ge_le ht
  have h2 : criticalFieldMeasure.real {ω | t ≤ -X ω} ≤ Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by
    simpa using hX.neg.measure_ge_le ht
  calc criticalFieldMeasure.real {ω | t < |X ω|}
      ≤ criticalFieldMeasure.real ({ω | t ≤ X ω} ∪ {ω | t ≤ -X ω}) :=
        measureReal_mono hsub
    _ ≤ criticalFieldMeasure.real {ω | t ≤ X ω} + criticalFieldMeasure.real {ω | t ≤ -X ω} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by linarith

private lemma measure_badSet_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    criticalFieldMeasure.real (badSet ℓ) ≤ 1500 * (ℓ : ℝ) ^ (-4 : ℝ) := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hℓ2_gt1 : (1 : ℝ) < (ℓ : ℝ) + 2 := by linarith
  have hlog_pos : 0 < Real.log ((ℓ : ℝ) + 2) := Real.log_pos hℓ2_gt1
  have hℓ_le_ℓ2 : (ℓ : ℝ) ≤ (ℓ : ℝ) + 2 := by linarith
  have hA : criticalFieldMeasure.real {ω | ∃ z ∈ sphereNet ℓ, threshMode ℓ < |modeSum ℓ z ω|} ≤
      1458 * (ℓ : ℝ) ^ (-11 : ℝ) := by
    rw [show {ω : CriticalFieldOmega | ∃ z ∈ sphereNet ℓ, threshMode ℓ < |modeSum ℓ z ω|} =
        ⋃ z ∈ sphereNet ℓ, {ω | threshMode ℓ < |modeSum ℓ z ω|} by ext; simp]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hpt : ∀ z ∈ sphereNet ℓ,
        criticalFieldMeasure.real {ω | threshMode ℓ < |modeSum ℓ z ω|} ≤
          2 * ((ℓ : ℝ) + 2) ^ (-20 : ℝ) := by
      intro z _
      have ht := measure_abs_gt_le (hasSubgaussianMGF_modeSum hℓ z)
        (Real.sqrt_nonneg (40 * (ℓ : ℝ) ^ (-3 : ℝ) * Real.log ((ℓ : ℝ) + 2)))
      refine ht.trans_eq ?_
      have hsq : Real.sqrt (40 * (ℓ : ℝ) ^ (-3 : ℝ) * Real.log ((ℓ : ℝ) + 2)) ^ 2 =
          40 * (ℓ : ℝ) ^ (-3 : ℝ) * Real.log ((ℓ : ℝ) + 2) :=
        Real.sq_sqrt (by positivity)
      have hℓ3_ne : (ℓ : ℝ) ^ (-3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hℓpos _).ne'
      change 2 * Real.exp (-(Real.sqrt (40 * (ℓ : ℝ) ^ (-3 : ℝ) * Real.log ((ℓ : ℝ) + 2))) ^ 2 /
          (2 * (ℓ : ℝ) ^ (-3 : ℝ))) = 2 * ((ℓ : ℝ) + 2) ^ (-20 : ℝ)
      rw [hsq, show -(40 * (ℓ : ℝ) ^ (-3 : ℝ) * Real.log ((ℓ : ℝ) + 2)) /
          (2 * (ℓ : ℝ) ^ (-3 : ℝ)) = Real.log ((ℓ : ℝ) + 2) * (-20 : ℝ) by
          field_simp [hℓ3_ne]; ring]
      rw [Real.rpow_def_of_pos (by positivity)]
    have hsum : ∑ z ∈ sphereNet ℓ,
        criticalFieldMeasure.real {ω | threshMode ℓ < |modeSum ℓ z ω|} ≤
        ((sphereNet ℓ).card : ℝ) * (2 * ((ℓ : ℝ) + 2) ^ (-20 : ℝ)) := by
      calc ∑ z ∈ sphereNet ℓ, criticalFieldMeasure.real {ω | threshMode ℓ < |modeSum ℓ z ω|}
          ≤ ∑ _ ∈ sphereNet ℓ, (2 * ((ℓ : ℝ) + 2) ^ (-20 : ℝ)) :=
            Finset.sum_le_sum fun z hz ↦ hpt z hz
        _ = ((sphereNet ℓ).card : ℝ) * (2 * ((ℓ : ℝ) + 2) ^ (-20 : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    refine hsum.trans ?_
    have hcard : ((sphereNet ℓ).card : ℝ) ≤ 729 * (ℓ : ℝ) ^ 9 := by
      exact_mod_cast card_sphereNet_le hℓ
    have hpow20 : ((ℓ : ℝ) + 2) ^ (-20 : ℝ) ≤ (ℓ : ℝ) ^ (-20 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hℓpos hℓ_le_ℓ2 (by norm_num)
    calc ((sphereNet ℓ).card : ℝ) * (2 * ((ℓ : ℝ) + 2) ^ (-20 : ℝ))
        ≤ (729 * (ℓ : ℝ) ^ 9) * (2 * (ℓ : ℝ) ^ (-20 : ℝ)) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left hpow20 zero_le_two)
            (by positivity) (by positivity)
      _ = 1458 * (ℓ : ℝ) ^ (-11 : ℝ) := by
          rw [show (ℓ : ℝ) ^ 9 = (ℓ : ℝ) ^ (9 : ℝ) by norm_cast]
          calc (729 * (ℓ : ℝ) ^ (9 : ℝ)) * (2 * (ℓ : ℝ) ^ (-20 : ℝ))
              = 1458 * ((ℓ : ℝ) ^ (9 : ℝ) * (ℓ : ℝ) ^ (-20 : ℝ)) := by ring
            _ = 1458 * (ℓ : ℝ) ^ (-11 : ℝ) := by
                rw [← Real.rpow_add hℓpos]
                norm_num
  have hB : criticalFieldMeasure.real {ω | ∃ m : Fin (2 * ℓ + 1),
      threshCoord ℓ < |ω ⟨ℓ, m⟩|} ≤ 6 * (ℓ : ℝ) ^ (-4 : ℝ) := by
    rw [show {ω : CriticalFieldOmega | ∃ m : Fin (2 * ℓ + 1), threshCoord ℓ < |ω ⟨ℓ, m⟩|} =
        ⋃ m : Fin (2 * ℓ + 1), {ω | threshCoord ℓ < |ω ⟨ℓ, m⟩|} by ext; simp]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have hpt : ∀ m : Fin (2 * ℓ + 1),
        criticalFieldMeasure.real {ω | threshCoord ℓ < |ω ⟨ℓ, m⟩|} ≤
          2 * ((ℓ : ℝ) + 2) ^ (-5 : ℝ) := by
      intro m
      have ht := measure_abs_gt_le (hasSubgaussianMGF_coord ⟨ℓ, m⟩)
        (Real.sqrt_nonneg (10 * Real.log ((ℓ : ℝ) + 2)))
      refine ht.trans_eq ?_
      have hsq : Real.sqrt (10 * Real.log ((ℓ : ℝ) + 2)) ^ 2 = 10 * Real.log ((ℓ : ℝ) + 2) :=
        Real.sq_sqrt (by positivity)
      change 2 * Real.exp (-(Real.sqrt (10 * Real.log ((ℓ : ℝ) + 2))) ^ 2 / (2 * 1)) =
          2 * ((ℓ : ℝ) + 2) ^ (-5 : ℝ)
      rw [hsq, show -(10 * Real.log ((ℓ : ℝ) + 2)) / (2 * 1) =
          Real.log ((ℓ : ℝ) + 2) * (-5 : ℝ) by ring, Real.rpow_def_of_pos (by positivity)]
    have hsum : ∑ m : Fin (2 * ℓ + 1),
        criticalFieldMeasure.real {ω | threshCoord ℓ < |ω ⟨ℓ, m⟩|} ≤
        ((2 * ℓ + 1 : ℕ) : ℝ) * (2 * ((ℓ : ℝ) + 2) ^ (-5 : ℝ)) := by
      calc ∑ m : Fin (2 * ℓ + 1), criticalFieldMeasure.real {ω | threshCoord ℓ < |ω ⟨ℓ, m⟩|}
          ≤ ∑ _ : Fin (2 * ℓ + 1), (2 * ((ℓ : ℝ) + 2) ^ (-5 : ℝ)) :=
            Finset.sum_le_sum fun m _ ↦ hpt m
        _ = ((2 * ℓ + 1 : ℕ) : ℝ) * (2 * ((ℓ : ℝ) + 2) ^ (-5 : ℝ)) := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine hsum.trans ?_
    have h2l1 : ((2 * ℓ + 1 : ℕ) : ℝ) ≤ 3 * ((ℓ : ℝ) + 2) := by
      have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      push_cast
      linarith
    have hpow4 : ((ℓ : ℝ) + 2) ^ (-4 : ℝ) ≤ (ℓ : ℝ) ^ (-4 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hℓpos hℓ_le_ℓ2 (by norm_num)
    calc ((2 * ℓ + 1 : ℕ) : ℝ) * (2 * ((ℓ : ℝ) + 2) ^ (-5 : ℝ))
        ≤ (3 * ((ℓ : ℝ) + 2)) * (2 * ((ℓ : ℝ) + 2) ^ (-5 : ℝ)) :=
          mul_le_mul_of_nonneg_right h2l1 (by positivity)
      _ = 6 * (((ℓ : ℝ) + 2) ^ (1 : ℝ) * ((ℓ : ℝ) + 2) ^ (-5 : ℝ)) := by
          rw [Real.rpow_one]
          ring
      _ = 6 * ((ℓ : ℝ) + 2) ^ (-4 : ℝ) := by
          rw [← Real.rpow_add (by positivity)]
          norm_num
      _ ≤ 6 * (ℓ : ℝ) ^ (-4 : ℝ) := mul_le_mul_of_nonneg_left hpow4 (by positivity)
  have hℓ11_le : (ℓ : ℝ) ^ (-11 : ℝ) ≤ (ℓ : ℝ) ^ (-4 : ℝ) := by
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    exact Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)
  have hbad_eq : badSet ℓ =
      {ω | ∃ z ∈ sphereNet ℓ, threshMode ℓ < |modeSum ℓ z ω|} ∪
        {ω | ∃ m : Fin (2 * ℓ + 1), threshCoord ℓ < |ω ⟨ℓ, m⟩|} := rfl
  have hbad : criticalFieldMeasure.real (badSet ℓ) ≤
      criticalFieldMeasure.real {ω | ∃ z ∈ sphereNet ℓ, threshMode ℓ < |modeSum ℓ z ω|} +
        criticalFieldMeasure.real {ω | ∃ m : Fin (2 * ℓ + 1), threshCoord ℓ < |ω ⟨ℓ, m⟩|} := by
    rw [hbad_eq]
    exact measureReal_union_le _ _
  calc criticalFieldMeasure.real (badSet ℓ)
      ≤ criticalFieldMeasure.real {ω | ∃ z ∈ sphereNet ℓ, threshMode ℓ < |modeSum ℓ z ω|} +
          criticalFieldMeasure.real {ω | ∃ m : Fin (2 * ℓ + 1), threshCoord ℓ < |ω ⟨ℓ, m⟩|} :=
        hbad
    _ ≤ 1458 * (ℓ : ℝ) ^ (-11 : ℝ) + 6 * (ℓ : ℝ) ^ (-4 : ℝ) := add_le_add hA hB
    _ ≤ 1458 * (ℓ : ℝ) ^ (-4 : ℝ) + 6 * (ℓ : ℝ) ^ (-4 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hℓ11_le (by norm_num : (0 : ℝ) ≤ 1458)) le_rfl
    _ ≤ 1500 * (ℓ : ℝ) ^ (-4 : ℝ) := by
        have : 0 ≤ (ℓ : ℝ) ^ (-4 : ℝ) := by positivity
        linarith

private def goodSet : Set CriticalFieldOmega :=
  {ω | ∃ L : ℕ, ∀ ℓ : ℕ, L ≤ ℓ → ω ∉ badSet ℓ}

private lemma measurableSet_goodSet : MeasurableSet goodSet := by
  rw [show goodSet = ⋃ L : ℕ, ⋂ (ℓ : ℕ), ⋂ (_ : L ≤ ℓ), (badSet ℓ)ᶜ by
    ext ω
    simp [goodSet]]
  refine MeasurableSet.iUnion fun L ↦ MeasurableSet.iInter fun ℓ ↦ ?_
  refine MeasurableSet.iInter fun _ ↦ (measurableSet_badSet ℓ).compl

private lemma ae_mem_goodSet : ∀ᵐ ω ∂criticalFieldMeasure, ω ∈ goodSet := by
  let u : ℕ → ℝ := fun ℓ ↦ if ℓ = 0 then 1 else 1500 * (ℓ : ℝ) ^ (-4 : ℝ)
  have hu_summ : Summable u := by
    have hdom : Summable (fun ℓ : ℕ ↦ 1500 * (ℓ : ℝ) ^ (-4 : ℝ)) :=
      (Real.summable_nat_rpow.mpr (by norm_num)).mul_left 1500
    refine (summable_nat_add_iff 1).mp ?_
    exact ((summable_nat_add_iff 1).mpr hdom).congr fun n ↦ by simp [u]
  have hle : ∀ ℓ : ℕ, criticalFieldMeasure (badSet ℓ) ≤ ENNReal.ofReal (u ℓ) := by
    intro ℓ
    rw [← ENNReal.ofReal_toReal (measure_ne_top criticalFieldMeasure (badSet ℓ))]
    apply ENNReal.ofReal_le_ofReal
    rw [← measureReal_def]
    rcases eq_or_ne ℓ 0 with rfl | hℓ
    · simp only [u, ↓reduceIte]
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (prob_le_one.trans_eq ENNReal.ofReal_one.symm)
    · simp only [u, hℓ, ↓reduceIte]
      exact measure_badSet_le (Nat.pos_of_ne_zero hℓ)
  have htsum_ne_top : ∑' ℓ : ℕ, criticalFieldMeasure (badSet ℓ) ≠ ∞ := by
    have hbd : ∑' ℓ : ℕ, criticalFieldMeasure (badSet ℓ) ≤ ∑' ℓ : ℕ, ENNReal.ofReal (u ℓ) :=
      tsum_le_tsum hle
    exact ne_top_of_le_ne_top hu_summ.tsum_ofReal_ne_top hbd
  filter_upwards [ae_eventually_notMem htsum_ne_top] with ω hω
  rw [eventually_atTop] at hω
  exact hω

/-! ### 4. Uniform Tail Estimate, Continuity, and Measurability of the Witness Field -/

private lemma one_sub_legendrePoly_le_sphere {ℓ : ℕ} {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    1 - (Polynomial.legendre ℓ).eval t ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 * (1 - t) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [Polynomial.legendre_eval_one]
    simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s)
      (deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s)) hlt
      (Polynomial.legendre ℓ).differentiable.continuous.continuousOn
      (fun x _ ↦ by
        rw [Polynomial.deriv_legendre_eval_eq]
        exact (Polynomial.legendre ℓ).hasDerivAt x)
    have hξ_mem : ξ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1, hξ.1], hξ.2.le⟩
    have hd : deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s) ξ ≤
        (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 :=
      le_trans (le_abs_self _) (Polynomial.abs_deriv_legendre_eval_le hξ_mem)
    have h1mt : 0 ≤ 1 - t := by linarith
    have hdiff : 1 - (Polynomial.legendre ℓ).eval t =
        deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s) ξ * (1 - t) := by
      have hne : (1 - t) ≠ 0 := by linarith
      rw [Polynomial.legendre_eval_one] at hslope
      exact (div_eq_iff hne).mp hslope.symm
    rw [hdiff]
    exact mul_le_mul_of_nonneg_right hd h1mt

private lemma sum_sq_sub_realSphericalHarmonic_le (ℓ : ℕ) (x z : Sphere2) :
    ∑ m : Fin (2 * ℓ + 1), (realSphericalHarmonic ℓ m x - realSphericalHarmonic ℓ m z) ^ 2 ≤
      ((2 * (ℓ : ℝ) + 1) / (2 * Real.pi)) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 4) *
        ‖x.1 - z.1‖ ^ 2 := by
  have hexp : ∑ m : Fin (2 * ℓ + 1),
      (realSphericalHarmonic ℓ m x - realSphericalHarmonic ℓ m z) ^ 2 =
      ((2 * (ℓ : ℝ) + 1) / (2 * Real.pi)) *
        (1 - (Polynomial.legendre ℓ).eval (@inner ℝ _ _ x.1 z.1)) := by
    have hsq : ∀ m : Fin (2 * ℓ + 1),
        (realSphericalHarmonic ℓ m x - realSphericalHarmonic ℓ m z) ^ 2 =
          realSphericalHarmonic ℓ m x * realSphericalHarmonic ℓ m x +
          realSphericalHarmonic ℓ m z * realSphericalHarmonic ℓ m z -
          2 * (realSphericalHarmonic ℓ m x * realSphericalHarmonic ℓ m z) := fun m ↦ by ring
    simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sphericalHarmonic_addition, inner_self_sphere2, Polynomial.legendre_eval_one, mul_one]
    ring
  rw [hexp]
  have h1m : 1 - @inner ℝ _ _ x.1 z.1 = ‖x.1 - z.1‖ ^ 2 / 2 := by
    rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp z.2]
    ring
  have hleg := one_sub_legendrePoly_le_sphere (ℓ := ℓ) (inner_mem_Icc_sphere2 x z)
  rw [h1m] at hleg
  have hc : 0 ≤ (2 * (ℓ : ℝ) + 1) / (2 * Real.pi) := by positivity
  calc ((2 * (ℓ : ℝ) + 1) / (2 * Real.pi)) *
        (1 - (Polynomial.legendre ℓ).eval (@inner ℝ _ _ x.1 z.1))
      ≤ ((2 * (ℓ : ℝ) + 1) / (2 * Real.pi)) *
          ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 * (‖x.1 - z.1‖ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hleg hc
    _ = ((2 * (ℓ : ℝ) + 1) / (2 * Real.pi)) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 4) *
          ‖x.1 - z.1‖ ^ 2 := by ring

private lemma abs_modeSum_le_of_notMem_badSet {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {ω : CriticalFieldOmega} (hω : ω ∉ badSet ℓ) (x : Sphere2) :
    |modeSum ℓ x ω| ≤ Real.sqrt 360 * (ℓ : ℝ) ^ (-5 / 4 : ℝ) := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hω' : (∀ z ∈ sphereNet ℓ, |modeSum ℓ z ω| ≤ threshMode ℓ) ∧
      (∀ m : Fin (2 * ℓ + 1), |ω ⟨ℓ, m⟩| ≤ threshCoord ℓ) := by
    simpa [badSet] using hω
  obtain ⟨z, hz_mem, hxz⟩ := exists_mem_sphereNet_norm_sub_le hℓ x
  have h1 : |modeSum ℓ z ω| ≤ threshMode ℓ := hω'.1 z hz_mem
  have hdiff_sq : (modeSum ℓ x ω - modeSum ℓ z ω) ^ 2 ≤
      10 * (ℓ : ℝ) ^ (-3 : ℝ) * Real.log ((ℓ : ℝ) + 2) := by
    have heq : modeSum ℓ x ω - modeSum ℓ z ω = Real.sqrt (criticalWitnessSpectrum ℓ) *
        ∑ m : Fin (2 * ℓ + 1), ω ⟨ℓ, m⟩ *
          (realSphericalHarmonic ℓ m x - realSphericalHarmonic ℓ m z) := by
      simp only [modeSum, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [heq, mul_pow, Real.sq_sqrt (criticalWitnessSpectrum_nonneg ℓ),
      criticalWitnessSpectrum_of_pos hℓ]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (2 * ℓ + 1)))
      (fun m ↦ ω ⟨ℓ, m⟩) (fun m ↦ realSphericalHarmonic ℓ m x - realSphericalHarmonic ℓ m z)
    have hlog_nn : 0 ≤ Real.log ((ℓ : ℝ) + 2) :=
      (Real.log_pos (by linarith : (1 : ℝ) < (ℓ : ℝ) + 2)).le
    have hω_sum : ∑ m : Fin (2 * ℓ + 1), ω ⟨ℓ, m⟩ ^ 2 ≤
        (2 * (ℓ : ℝ) + 1) * (10 * Real.log ((ℓ : ℝ) + 2)) := by
      calc ∑ m : Fin (2 * ℓ + 1), ω ⟨ℓ, m⟩ ^ 2
          ≤ ∑ _ : Fin (2 * ℓ + 1), (threshCoord ℓ) ^ 2 := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [← sq_abs (ω ⟨ℓ, m⟩)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hω'.2 m) 2
        _ = ((2 * ℓ + 1 : ℕ) : ℝ) * (10 * Real.log ((ℓ : ℝ) + 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, threshCoord,
              Real.sq_sqrt (by positivity)]
        _ = (2 * (ℓ : ℝ) + 1) * (10 * Real.log ((ℓ : ℝ) + 2)) := by push_cast; ring
    have hy_sum : ∑ m : Fin (2 * ℓ + 1),
          (realSphericalHarmonic ℓ m x - realSphericalHarmonic ℓ m z) ^ 2 ≤
        ((2 * (ℓ : ℝ) + 1) / (2 * Real.pi)) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 4) *
          (ℓ : ℝ) ^ (-6 : ℝ) := by
      refine (sum_sq_sub_realSphericalHarmonic_le ℓ x z).trans ?_
      have hxz2 : ‖x.1 - z.1‖ ^ 2 ≤ (ℓ : ℝ) ^ (-6 : ℝ) := by
        calc ‖x.1 - z.1‖ ^ 2
            ≤ ((ℓ : ℝ) ^ (-3 : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxz 2
          _ = (ℓ : ℝ) ^ ((-3 : ℝ) * 2) := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_mul hℓpos.le,
                Real.rpow_natCast]
          _ = (ℓ : ℝ) ^ (-6 : ℝ) := by norm_num
      exact mul_le_mul_of_nonneg_left hxz2 (by positivity)
    have hprod := mul_le_mul hω_sum hy_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by positivity)
    have hcoeff : (ℓ : ℝ) ^ (-4 : ℝ) * ((2 * (ℓ : ℝ) + 1) * (10 * Real.log ((ℓ : ℝ) + 2)) *
        (((2 * (ℓ : ℝ) + 1) / (2 * Real.pi)) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 4) *
          (ℓ : ℝ) ^ (-6 : ℝ))) ≤
        10 * (ℓ : ℝ) ^ (-3 : ℝ) * Real.log ((ℓ : ℝ) + 2) := by
      have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h21 : 2 * (ℓ : ℝ) + 1 ≤ 3 * (ℓ : ℝ) := by linarith
      have hl1 : (ℓ : ℝ) + 1 ≤ 2 * (ℓ : ℝ) := by linarith
      have hnum : (2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) + 1) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ≤
          18 * (ℓ : ℝ) ^ 4 := by
        have hsq21 : (2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) + 1) ≤ (3 * (ℓ : ℝ)) * (3 * (ℓ : ℝ)) :=
          mul_self_le_mul_self (by positivity) h21
        have hll1 : (ℓ : ℝ) * ((ℓ : ℝ) + 1) ≤ (ℓ : ℝ) * (2 * (ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_left hl1 hℓpos.le
        calc (2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) + 1) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1))
            ≤ (3 * (ℓ : ℝ)) * (3 * (ℓ : ℝ)) * ((ℓ : ℝ) * (2 * (ℓ : ℝ))) :=
              mul_le_mul hsq21 hll1 (by positivity) (by positivity)
          _ = 18 * (ℓ : ℝ) ^ 4 := by ring
      have hnum_div : (2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) + 1) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) /
          (8 * Real.pi) ≤ (ℓ : ℝ) ^ 4 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [pow_pos hℓpos 4]
      have hfac_le : (ℓ : ℝ) ^ (-4 : ℝ) * ((2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) + 1) *
          ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) / (8 * Real.pi)) * (ℓ : ℝ) ^ (-6 : ℝ) ≤
          (ℓ : ℝ) ^ (-3 : ℝ) := by
        have h4 : (ℓ : ℝ) ^ 4 = (ℓ : ℝ) ^ (4 : ℝ) := by norm_cast
        calc (ℓ : ℝ) ^ (-4 : ℝ) * ((2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) + 1) *
              ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) / (8 * Real.pi)) * (ℓ : ℝ) ^ (-6 : ℝ)
            ≤ (ℓ : ℝ) ^ (-4 : ℝ) * (ℓ : ℝ) ^ 4 * (ℓ : ℝ) ^ (-6 : ℝ) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hnum_div (by positivity)) (by positivity)
          _ = (ℓ : ℝ) ^ (-6 : ℝ) := by
              rw [h4, ← Real.rpow_add hℓpos]
              simp
          _ ≤ (ℓ : ℝ) ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)
      calc (ℓ : ℝ) ^ (-4 : ℝ) * ((2 * (ℓ : ℝ) + 1) * (10 * Real.log ((ℓ : ℝ) + 2)) *
              (((2 * (ℓ : ℝ) + 1) / (2 * Real.pi)) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 4) *
                (ℓ : ℝ) ^ (-6 : ℝ)))
          = 10 * Real.log ((ℓ : ℝ) + 2) * ((ℓ : ℝ) ^ (-4 : ℝ) * ((2 * (ℓ : ℝ) + 1) *
              (2 * (ℓ : ℝ) + 1) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) / (8 * Real.pi)) *
              (ℓ : ℝ) ^ (-6 : ℝ)) := by ring
        _ ≤ 10 * Real.log ((ℓ : ℝ) + 2) * (ℓ : ℝ) ^ (-3 : ℝ) :=
            mul_le_mul_of_nonneg_left hfac_le (by positivity)
        _ = 10 * (ℓ : ℝ) ^ (-3 : ℝ) * Real.log ((ℓ : ℝ) + 2) := by ring
    exact (mul_le_mul_of_nonneg_left (hcs.trans hprod) (by positivity)).trans hcoeff
  have h2 : |modeSum ℓ x ω - modeSum ℓ z ω| ≤
      Real.sqrt (10 * (ℓ : ℝ) ^ (-3 : ℝ) * Real.log ((ℓ : ℝ) + 2)) :=
    Real.abs_le_sqrt hdiff_sq
  have hsum_abs : |modeSum ℓ x ω| ≤ 3 * Real.sqrt (10 * (ℓ : ℝ) ^ (-3 : ℝ) *
      Real.log ((ℓ : ℝ) + 2)) := by
    have htri : |modeSum ℓ x ω| ≤ |modeSum ℓ z ω| + |modeSum ℓ x ω - modeSum ℓ z ω| := by
      calc |modeSum ℓ x ω|
          = |(modeSum ℓ x ω - modeSum ℓ z ω) + modeSum ℓ z ω| := by ring_nf
        _ ≤ |modeSum ℓ x ω - modeSum ℓ z ω| + |modeSum ℓ z ω| := abs_add_le _ _
        _ = |modeSum ℓ z ω| + |modeSum ℓ x ω - modeSum ℓ z ω| := add_comm _ _
    have ht_eq : threshMode ℓ = 2 * Real.sqrt (10 * (ℓ : ℝ) ^ (-3 : ℝ) *
        Real.log ((ℓ : ℝ) + 2)) := by
      dsimp [threshMode]
      rw [show 40 * (ℓ : ℝ) ^ (-3 : ℝ) * Real.log ((ℓ : ℝ) + 2) =
          2 ^ 2 * (10 * (ℓ : ℝ) ^ (-3 : ℝ) * Real.log ((ℓ : ℝ) + 2)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    linarith
  have hlog_bd : Real.log ((ℓ : ℝ) + 2) ≤ 4 * (ℓ : ℝ) ^ (1 / 2 : ℝ) := by
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have h3l : (ℓ : ℝ) + 2 ≤ 3 * (ℓ : ℝ) := by linarith
    have hs_pos : 0 < Real.sqrt ((ℓ : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
    have hlog_sq : Real.log ((ℓ : ℝ) + 2) = 2 * Real.log (Real.sqrt ((ℓ : ℝ) + 2)) := by
      conv_lhs => rw [← Real.sq_sqrt (by positivity : 0 ≤ (ℓ : ℝ) + 2), Real.log_pow]
      norm_num
    have hlog_le : Real.log (Real.sqrt ((ℓ : ℝ) + 2)) ≤ Real.sqrt ((ℓ : ℝ) + 2) := by
      linarith [Real.log_le_sub_one_of_pos hs_pos]
    have hsqrt_le : Real.sqrt ((ℓ : ℝ) + 2) ≤ 2 * (ℓ : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc Real.sqrt ((ℓ : ℝ) + 2)
          ≤ Real.sqrt (4 * (ℓ : ℝ)) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt (ℓ : ℝ) := by
            rw [show 4 * (ℓ : ℝ) = 2 ^ 2 * (ℓ : ℝ) by ring, Real.sqrt_mul (by positivity),
              Real.sqrt_sq zero_le_two]
    linarith
  have hfinal_sq : 90 * (ℓ : ℝ) ^ (-3 : ℝ) * Real.log ((ℓ : ℝ) + 2) ≤
      360 * (ℓ : ℝ) ^ (-5 / 2 : ℝ) := by
    calc 90 * (ℓ : ℝ) ^ (-3 : ℝ) * Real.log ((ℓ : ℝ) + 2)
        ≤ 90 * (ℓ : ℝ) ^ (-3 : ℝ) * (4 * (ℓ : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_bd (by positivity)
      _ = 360 * ((ℓ : ℝ) ^ (-3 : ℝ) * (ℓ : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = 360 * (ℓ : ℝ) ^ (-5 / 2 : ℝ) := by
          rw [← Real.rpow_add hℓpos]
          norm_num
  have hsqrt_3_eq : 3 * Real.sqrt (10 * (ℓ : ℝ) ^ (-3 : ℝ) * Real.log ((ℓ : ℝ) + 2)) =
      Real.sqrt (90 * (ℓ : ℝ) ^ (-3 : ℝ) * Real.log ((ℓ : ℝ) + 2)) := by
    calc 3 * Real.sqrt (10 * (ℓ : ℝ) ^ (-3 : ℝ) * Real.log ((ℓ : ℝ) + 2))
        = Real.sqrt (3 ^ 2) *
            Real.sqrt (10 * (ℓ : ℝ) ^ (-3 : ℝ) * Real.log ((ℓ : ℝ) + 2)) := by
          rw [Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt (3 ^ 2 * (10 * (ℓ : ℝ) ^ (-3 : ℝ) * Real.log ((ℓ : ℝ) + 2))) :=
          (Real.sqrt_mul (by norm_num) _).symm
      _ = Real.sqrt (90 * (ℓ : ℝ) ^ (-3 : ℝ) * Real.log ((ℓ : ℝ) + 2)) := by
          congr 1; ring
  calc |modeSum ℓ x ω|
      ≤ 3 * Real.sqrt (10 * (ℓ : ℝ) ^ (-3 : ℝ) * Real.log ((ℓ : ℝ) + 2)) := hsum_abs
    _ = Real.sqrt (90 * (ℓ : ℝ) ^ (-3 : ℝ) * Real.log ((ℓ : ℝ) + 2)) := hsqrt_3_eq
    _ ≤ Real.sqrt (360 * (ℓ : ℝ) ^ (-5 / 2 : ℝ)) := Real.sqrt_le_sqrt hfinal_sq
    _ = Real.sqrt 360 * (ℓ : ℝ) ^ (-5 / 4 : ℝ) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((ℓ : ℝ) ^ (-5 / 2 : ℝ)),
          ← Real.rpow_mul hℓpos.le]
        norm_num

/-- Realization of the critical isotropic spherical Gaussian random field on
`(CriticalFieldOmega, criticalFieldMeasure)` as a pointwise convergent Karhunen--Loève
expansion on `goodSet` and `0` on its null complement. -/
def criticalWitnessField (x : Sphere2) (ω : CriticalFieldOmega) : ℝ := by
  classical
  exact if ω ∈ goodSet then ∑' ℓ : ℕ, modeSum ℓ x ω else 0

private lemma criticalWitnessField_of_mem {x : Sphere2} {ω : CriticalFieldOmega}
    (hω : ω ∈ goodSet) : criticalWitnessField x ω = ∑' ℓ : ℕ, modeSum ℓ x ω := by
  dsimp only [criticalWitnessField]
  split_ifs
  rfl

private lemma criticalWitnessField_of_notMem {x : Sphere2} {ω : CriticalFieldOmega}
    (hω : ω ∉ goodSet) : criticalWitnessField x ω = 0 := by
  dsimp only [criticalWitnessField]
  split_ifs
  rfl

private lemma summable_modeSum_of_mem_goodSet {ω : CriticalFieldOmega} (hω : ω ∈ goodSet)
    (x : Sphere2) : Summable (fun ℓ : ℕ ↦ modeSum ℓ x ω) := by
  obtain ⟨L, hL⟩ := hω
  let u : ℕ → ℝ := fun ℓ ↦ Real.sqrt 360 * (ℓ : ℝ) ^ (-5 / 4 : ℝ)
  have hu : Summable u := (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _
  rw [← summable_nat_add_iff (max L 1)]
  refine Summable.of_norm_bounded ((summable_nat_add_iff (max L 1)).mpr hu) fun k ↦ ?_
  have hk : max L 1 ≤ k + max L 1 := Nat.le_add_left _ _
  rw [Real.norm_eq_abs]
  exact abs_modeSum_le_of_notMem_badSet (le_trans (le_max_right L 1) hk)
    (hL _ (le_trans (le_max_left L 1) hk)) x

/-- Every sample path $x \mapsto T(x, \omega)$ of `criticalWitnessField` is continuous
everywhere on $\mathbb{S}^2$. -/
@[fun_prop]
theorem continuous_criticalWitnessField (ω : CriticalFieldOmega) :
    Continuous (fun x : Sphere2 ↦ criticalWitnessField x ω) := by
  by_cases hω : ω ∈ goodSet
  · rw [show (fun x : Sphere2 ↦ criticalWitnessField x ω) =
        fun x ↦ ∑' ℓ : ℕ, modeSum ℓ x ω from funext fun x ↦ criticalWitnessField_of_mem hω]
    obtain ⟨L, hL⟩ := hω
    let u : ℕ → ℝ := fun ℓ ↦ Real.sqrt 360 * (ℓ : ℝ) ^ (-5 / 4 : ℝ)
    have hu : Summable u := (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _
    have hfu : ∀ᶠ ℓ : ℕ in cofinite, ∀ x : Sphere2, ‖modeSum ℓ x ω‖ ≤ u ℓ := by
      rw [Nat.cofinite_eq_atTop, eventually_atTop]
      exact ⟨max L 1, fun ℓ hℓ x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_modeSum_le_of_notMem_badSet (le_trans (le_max_right L 1) hℓ)
          (hL _ (le_trans (le_max_left L 1) hℓ)) x⟩
    refine (tendstoUniformly_tsum_of_cofinite_eventually hu hfu).continuous ?_
    exact Frequently.of_forall fun t ↦ continuous_finsetSum t fun ℓ _ ↦ continuous_modeSum ℓ ω
  · rw [show (fun x : Sphere2 ↦ criticalWitnessField x ω) = fun _ ↦ 0 from
      funext fun x ↦ criticalWitnessField_of_notMem hω]
    exact continuous_const

/-- Every marginal $\omega \mapsto T(x, \omega)$ of `criticalWitnessField` is measurable. -/
theorem measurable_criticalWitnessField (x : Sphere2) :
    Measurable (criticalWitnessField x) := by
  classical
  let approx : ℕ → CriticalFieldOmega → ℝ :=
    fun N ω ↦ if ω ∈ goodSet then ∑ ℓ ∈ Finset.range N, modeSum ℓ x ω else 0
  have hmeas_approx : ∀ N : ℕ, Measurable (approx N) := fun N ↦
    Measurable.ite measurableSet_goodSet
      (Finset.measurable_sum (Finset.range N) fun ℓ _ ↦ measurable_modeSum ℓ x) measurable_const
  have htend : ∀ ω : CriticalFieldOmega,
      Tendsto (fun N ↦ approx N ω) atTop (𝓝 (criticalWitnessField x ω)) := by
    intro ω
    by_cases hω : ω ∈ goodSet
    · simp only [approx, hω, ↓reduceIte, criticalWitnessField_of_mem hω]
      exact (summable_modeSum_of_mem_goodSet hω x).hasSum.tendsto_sum_nat
    · simp only [approx, hω, ↓reduceIte, criticalWitnessField_of_notMem hω]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable hmeas_approx (tendsto_pi_nhds.mpr htend)

/-! ### 5. Finite-Dimensional Gaussian Laws and Isotropic Covariance -/

private def approxField (N : ℕ) (x : Sphere2) (ω : CriticalFieldOmega) : ℝ :=
  ∑ ℓ ∈ Finset.range N, modeSum ℓ x ω

private def approxVec (F : Finset Sphere2) (N : ℕ) (ω : CriticalFieldOmega) :
    EuclideanSpace ℝ F :=
  WithLp.toLp 2 (fun i : F ↦ approxField N i.1 ω)

private def witnessVec (F : Finset Sphere2) (ω : CriticalFieldOmega) : EuclideanSpace ℝ F :=
  WithLp.toLp 2 (fun i : F ↦ criticalWitnessField i.1 ω)

private def approxCov (F : Finset Sphere2) (N : ℕ) : Matrix F F ℝ :=
  Matrix.of fun i j : F ↦
    ∑ ℓ ∈ Finset.range N,
      criticalWitnessSpectrum ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ).eval (@inner ℝ _ _ i.1.1 j.1.1)

private def witnessCov (F : Finset Sphere2) : Matrix F F ℝ :=
  Matrix.of fun i j : F ↦
    ∑' ℓ : ℕ,
      criticalWitnessSpectrum ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ).eval (@inner ℝ _ _ i.1.1 j.1.1)

private def approxIndex (N : ℕ) : Finset (Σ ℓ : ℕ, Fin (2 * ℓ + 1)) :=
  (Finset.range N).sigma (fun _ ↦ Finset.univ)

private def approxMatrix (F : Finset Sphere2) (N : ℕ) : Matrix (approxIndex N) F ℝ :=
  Matrix.of fun (p : approxIndex N) (i : F) ↦
    Real.sqrt (criticalWitnessSpectrum p.1.1) * realSphericalHarmonic p.1.1 p.1.2 i.1

private lemma approxCov_eq_conjTranspose_mul_self (F : Finset Sphere2) (N : ℕ) :
    approxCov F N = Matrix.conjTranspose (approxMatrix F N) * approxMatrix F N := by
  ext i j
  simp only [approxCov, approxMatrix, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_trivial]
  have hsum_I : ∑ p : approxIndex N,
      (Real.sqrt (criticalWitnessSpectrum p.1.1) * realSphericalHarmonic p.1.1 p.1.2 i.1) *
      (Real.sqrt (criticalWitnessSpectrum p.1.1) * realSphericalHarmonic p.1.1 p.1.2 j.1) =
      ∑ p ∈ approxIndex N,
        (Real.sqrt (criticalWitnessSpectrum p.1) * realSphericalHarmonic p.1 p.2 i.1) *
        (Real.sqrt (criticalWitnessSpectrum p.1) * realSphericalHarmonic p.1 p.2 j.1) :=
    Finset.sum_coe_sort (approxIndex N) (fun p ↦
      (Real.sqrt (criticalWitnessSpectrum p.1) * realSphericalHarmonic p.1 p.2 i.1) *
      (Real.sqrt (criticalWitnessSpectrum p.1) * realSphericalHarmonic p.1 p.2 j.1))
  rw [hsum_I, approxIndex, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hterm : ∑ m ∈ (Finset.univ : Finset (Fin (2 * ℓ + 1))),
      (Real.sqrt (criticalWitnessSpectrum ℓ) * realSphericalHarmonic ℓ m i.1) *
      (Real.sqrt (criticalWitnessSpectrum ℓ) * realSphericalHarmonic ℓ m j.1) =
      criticalWitnessSpectrum ℓ * ∑ m : Fin (2 * ℓ + 1),
        realSphericalHarmonic ℓ m i.1 * realSphericalHarmonic ℓ m j.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    calc (Real.sqrt (criticalWitnessSpectrum ℓ) * realSphericalHarmonic ℓ m i.1) *
          (Real.sqrt (criticalWitnessSpectrum ℓ) * realSphericalHarmonic ℓ m j.1)
        = (Real.sqrt (criticalWitnessSpectrum ℓ) * Real.sqrt (criticalWitnessSpectrum ℓ)) *
            (realSphericalHarmonic ℓ m i.1 * realSphericalHarmonic ℓ m j.1) := by ring
      _ = criticalWitnessSpectrum ℓ *
            (realSphericalHarmonic ℓ m i.1 * realSphericalHarmonic ℓ m j.1) := by
          rw [Real.mul_self_sqrt (criticalWitnessSpectrum_nonneg ℓ)]
  rw [hterm, sphericalHarmonic_addition]
  ring

private lemma summable_witnessCov_entry (x y : Sphere2) :
    Summable fun ℓ : ℕ ↦
      criticalWitnessSpectrum ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ).eval (@inner ℝ _ _ x.1 y.1) := by
  refine Summable.of_norm_bounded summable_criticalWitnessSpectrum fun ℓ ↦ ?_
  have hw0 : 0 ≤ criticalWitnessSpectrum ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) :=
    mul_nonneg (criticalWitnessSpectrum_nonneg ℓ) (by positivity)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
  exact mul_le_of_le_one_right hw0
    (Polynomial.abs_legendre_eval_le_one ℓ (inner_mem_Icc_sphere2 x y))

private lemma charFun_approxVec (F : Finset Sphere2) (N : ℕ) (t : EuclideanSpace ℝ F) :
    charFun (criticalFieldMeasure.map (approxVec F N)) t =
      Complex.exp (-((t.ofLp ⬝ᵥ Matrix.mulVec (approxCov F N) t.ofLp : ℝ) : ℂ) / 2) ∧
      (approxCov F N).PosSemidef := by
  have hcov_eq := approxCov_eq_conjTranspose_mul_self F N
  have hpsd : (approxCov F N).PosSemidef := by
    rw [hcov_eq]
    exact Matrix.posSemidef_conjTranspose_mul_self (approxMatrix F N)
  let B := approxMatrix F N
  let L : EuclideanSpace ℝ (approxIndex N) →L[ℝ] EuclideanSpace ℝ F :=
    { toFun := fun u ↦ WithLp.toLp 2 (fun i : F ↦ ∑ p : approxIndex N, B p i * u p)
      map_add' := fun u v ↦ by
        ext i
        dsimp only [PiLp.add_apply]
        simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        ext i
        dsimp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      cont := (EuclideanSpace.equiv F ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun p _ ↦
          continuous_const.mul ((EuclideanSpace.proj p).continuous)) }
  let proj : CriticalFieldOmega → EuclideanSpace ℝ (approxIndex N) :=
    fun ω ↦ WithLp.toLp 2 (fun p : approxIndex N ↦ ω p.1)
  have hproj_law :
      criticalFieldMeasure.map proj = stdGaussian (EuclideanSpace ℝ (approxIndex N)) := by
    have hcomp : proj = (WithLp.toLp 2) ∘ (approxIndex N).restrict := rfl
    have hmeas_toLp : Measurable (WithLp.toLp 2 :
        (approxIndex N → ℝ) → EuclideanSpace ℝ (approxIndex N)) :=
      (EuclideanSpace.equiv (approxIndex N) ℝ).symm.continuous.measurable
    rw [hcomp, ← Measure.map_map hmeas_toLp (Finset.measurable_restrict (approxIndex N)),
      criticalFieldMeasure_def, Measure.infinitePi_map_restrict, map_pi_eq_stdGaussian]
  have hL_comp : L ∘ proj = approxVec F N := by
    ext ω i
    change (∑ p : approxIndex N, B p i * ω p.1) = approxField N i.1 ω
    dsimp only [B, approxMatrix, Matrix.of_apply, approxField, modeSum]
    rw [Finset.sum_coe_sort (approxIndex N) fun p ↦
      (Real.sqrt (criticalWitnessSpectrum p.1) * realSphericalHarmonic p.1 p.2 i.1) * ω p]
    rw [approxIndex, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hmeas_proj : Measurable proj :=
    (EuclideanSpace.equiv (approxIndex N) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply p.1)
  let vt : EuclideanSpace ℝ (approxIndex N) :=
    WithLp.toLp 2 (fun p : approxIndex N ↦ ∑ i : F, B p i * t i)
  have hinner_eq : ∀ u : EuclideanSpace ℝ (approxIndex N),
      @inner ℝ _ _ (L u) t = @inner ℝ _ _ u vt := by
    intro u
    dsimp only [L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, vt]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    calc ∑ i : F, t i * ∑ p : approxIndex N, B p i * u p
        = ∑ i : F, ∑ p : approxIndex N, t i * (B p i * u p) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      _ = ∑ p : approxIndex N, ∑ i : F, t i * (B p i * u p) := Finset.sum_comm
      _ = ∑ p : approxIndex N, (∑ i : F, B p i * t i) * u p := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm_sq : ‖vt‖ ^ 2 = t.ofLp ⬝ᵥ Matrix.mulVec (approxCov F N) t.ofLp := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ p : approxIndex N, ‖vt p‖ ^ 2
        = ∑ p : approxIndex N, (∑ i : F, B p i * t i) ^ 2 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          dsimp only [vt]
          simp only [Real.norm_eq_abs, sq_abs]
      _ = ∑ p : approxIndex N, (∑ i : F, B p i * t i) * (∑ j : F, B p j * t j) :=
          Finset.sum_congr rfl fun p _ ↦ sq _
      _ = ∑ p : approxIndex N, ∑ i : F, ∑ j : F, (B p i * t i) * (B p j * t j) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ i : F, ∑ j : F, t i * ((Matrix.conjTranspose B * B) i j * t j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Finset.mul_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ = t.ofLp ⬝ᵥ Matrix.mulVec (approxCov F N) t.ofLp := by
          rw [← hcov_eq]
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine ⟨?_, hpsd⟩
  calc charFun (criticalFieldMeasure.map (approxVec F N)) t
      = charFun ((criticalFieldMeasure.map proj).map L) t := by
        rw [Measure.map_map L.continuous.measurable hmeas_proj, hL_comp]
    _ = charFun ((stdGaussian (EuclideanSpace ℝ (approxIndex N))).map L) t := by rw [hproj_law]
    _ = ∫ u : EuclideanSpace ℝ (approxIndex N), Complex.exp (@inner ℝ _ _ (L u) t * Complex.I)
          ∂stdGaussian (EuclideanSpace ℝ (approxIndex N)) := by
        rw [charFun_apply, integral_map L.continuous.aemeasurable
          (Continuous.aestronglyMeasurable (by fun_prop))]
    _ = ∫ u : EuclideanSpace ℝ (approxIndex N), Complex.exp (@inner ℝ _ _ u vt * Complex.I)
          ∂stdGaussian (EuclideanSpace ℝ (approxIndex N)) := by
        congr 1 with u
        rw [hinner_eq u]
    _ = charFun (stdGaussian (EuclideanSpace ℝ (approxIndex N))) vt := (charFun_apply vt).symm
    _ = Complex.exp (-((‖vt‖ : ℂ) ^ 2) / 2) := charFun_stdGaussian vt
    _ = Complex.exp (-((t.ofLp ⬝ᵥ Matrix.mulVec (approxCov F N) t.ofLp : ℝ) : ℂ) / 2) := by
        rw [← Complex.ofReal_pow, hnorm_sq]

private lemma witnessCov_posSemidef (F : Finset Sphere2) : (witnessCov F).PosSemidef := by
  have htend (i j : F) :
      Tendsto (fun N ↦ approxCov F N i j) atTop (𝓝 (witnessCov F i j)) :=
    (summable_witnessCov_entry i.1 j.1).hasSum.tendsto_sum_nat
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [witnessCov, real_inner_comm]
  · have hnonneg : ∀ N : ℕ, 0 ≤ x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * approxCov F N i j * xj :=
      fun N ↦ (charFun_approxVec F N 0).2.2 x
    have hlim : Tendsto (fun N : ℕ ↦ x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * approxCov F N i j * xj) atTop
        (𝓝 (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * witnessCov F i j * xj)) := by
      refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
      exact (tendsto_const_nhds.mul (htend i j)).mul tendsto_const_nhds
    exact ge_of_tendsto' hlim hnonneg

private lemma map_witnessVec_eq_multivariateGaussian (F : Finset Sphere2) :
    criticalFieldMeasure.map (witnessVec F) =
      @ProbabilityTheory.multivariateGaussian F _ (Classical.decEq F) 0 (witnessCov F) := by
  classical
  have hmeas_witness : Measurable (witnessVec F) :=
    (EuclideanSpace.equiv F ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦ measurable_criticalWitnessField i.1)
  have hmeas_approx (N : ℕ) : Measurable (approxVec F N) :=
    (EuclideanSpace.equiv F ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦
        Finset.measurable_sum (Finset.range N) fun ℓ _ ↦ measurable_modeSum ℓ i.1)
  have hpsd := witnessCov_posSemidef F
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hrewrite_approx (N : ℕ) : charFun (criticalFieldMeasure.map (approxVec F N)) t =
      ∫ ω, Complex.exp (@inner ℝ _ _ (approxVec F N ω) t * Complex.I)
        ∂criticalFieldMeasure := by
    rw [charFun_apply, integral_map (hmeas_approx N).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  have hrewrite_witness : charFun (criticalFieldMeasure.map (witnessVec F)) t =
      ∫ ω, Complex.exp (@inner ℝ _ _ (witnessVec F ω) t * Complex.I)
        ∂criticalFieldMeasure := by
    rw [charFun_apply, integral_map hmeas_witness.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  have hcont_exp : Continuous (fun u : EuclideanSpace ℝ F ↦
      Complex.exp (@inner ℝ _ _ u t * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)).mul continuous_const)
  have hlhs_lim : Tendsto (fun N ↦ charFun (criticalFieldMeasure.map (approxVec F N)) t)
      atTop (𝓝 (charFun (criticalFieldMeasure.map (witnessVec F)) t)) := by
    simp_rw [hrewrite_approx, hrewrite_witness]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (hcont_exp.measurable.comp (hmeas_approx N)).aestronglyMeasurable)
      (integrable_const (1 : ℝ)) (fun N ↦ Filter.Eventually.of_forall fun ω ↦ by
        rw [Complex.norm_exp_ofReal_mul_I]) ?_
    filter_upwards [ae_mem_goodSet] with ω hω
    have hvec : Tendsto (fun N ↦ approxVec F N ω) atTop (𝓝 (witnessVec F ω)) := by
      have hcoord : ∀ i : F,
          Tendsto (fun N ↦ approxField N i.1 ω) atTop (𝓝 (criticalWitnessField i.1 ω)) := by
        intro i
        rw [criticalWitnessField_of_mem hω]
        exact (summable_modeSum_of_mem_goodSet hω i.1).hasSum.tendsto_sum_nat
      exact (EuclideanSpace.equiv F ℝ).symm.continuous.continuousAt.tendsto.comp
        (tendsto_pi_nhds.mpr hcoord)
    exact (hcont_exp.continuousAt.tendsto).comp hvec
  have hrhs_lim : Tendsto (fun N ↦ charFun (criticalFieldMeasure.map (approxVec F N)) t)
      atTop (𝓝 (charFun (ProbabilityTheory.multivariateGaussian 0 (witnessCov F)) t)) := by
    have hfun : (fun N ↦ charFun (criticalFieldMeasure.map (approxVec F N)) t) =
        fun N ↦ Complex.exp (-((t.ofLp ⬝ᵥ Matrix.mulVec (approxCov F N) t.ofLp : ℝ) : ℂ) / 2) :=
      funext fun N ↦ (charFun_approxVec F N t).1
    rw [hfun, charFun_multivariateGaussian hpsd t]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    have htend_quad : Tendsto (fun N ↦ t.ofLp ⬝ᵥ Matrix.mulVec (approxCov F N) t.ofLp)
        atTop (𝓝 (t.ofLp ⬝ᵥ Matrix.mulVec (witnessCov F) t.ofLp)) := by
      simp only [dotProduct, Matrix.mulVec]
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      refine tendsto_const_nhds.mul ?_
      refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      exact ((summable_witnessCov_entry i.1 j.1).hasSum.tendsto_sum_nat).mul tendsto_const_nhds
    have hcont_c : Continuous (fun r : ℝ ↦ Complex.exp (-((r : ℂ) / 2))) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.div_const 2).neg)
    have hlim := (hcont_c.continuousAt.tendsto).comp htend_quad
    simpa only [Function.comp_def, neg_div] using hlim
  exact tendsto_nhds_unique hlhs_lim hrhs_lim

/-- `criticalWitnessField` under `criticalFieldMeasure` is a centered isotropic spherical Gaussian
random field with angular power spectrum `criticalWitnessSpectrum`. -/
theorem isotropicSphericalGaussianField_criticalWitness :
    IsotropicSphericalGaussianField criticalFieldMeasure criticalWitnessField
      criticalWitnessSpectrum where
  measurable := measurable_criticalWitnessField
  continuous_paths := continuous_criticalWitnessField
  centered_gaussian := fun F ↦ by
    classical
    exact ⟨witnessCov F, map_witnessVec_eq_multivariateGaussian F⟩
  spectrum_nonneg := criticalWitnessSpectrum_nonneg
  spectrum_summable := summable_criticalWitnessSpectrum
  covariance_eq := fun x y ↦ by
    classical
    let F : Finset Sphere2 := {x, y}
    let ix : F := ⟨x, Finset.mem_insert_self x {y}⟩
    let iy : F := ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩
    let Φ := witnessVec F
    have hmap : criticalFieldMeasure.map Φ =
        ProbabilityTheory.multivariateGaussian 0 (witnessCov F) :=
      map_witnessVec_eq_multivariateGaussian F
    have hpsd : (witnessCov F).PosSemidef := witnessCov_posSemidef F
    have hmeasΦ : Measurable Φ :=
      (EuclideanSpace.equiv F ℝ).symm.continuous.measurable.comp
        (measurable_pi_iff.mpr fun i ↦ measurable_criticalWitnessField i.1)
    have hmem (k : F) : MemLp (criticalWitnessField k.1) 2 criticalFieldMeasure := by
      let L : StrongDual ℝ (EuclideanSpace ℝ F) :=
        (ContinuousLinearMap.proj k).comp (EuclideanSpace.equiv F ℝ).toContinuousLinearMap
      have h1 : MemLp L 2 (criticalFieldMeasure.map Φ) := by
        rw [hmap]
        exact L.comp_memLp' IsGaussian.memLp_two_id
      have h2 : MemLp (fun ω ↦ L (Φ ω)) 2 criticalFieldMeasure :=
        (memLp_map_measure_iff L.continuous.aestronglyMeasurable hmeasΦ.aemeasurable).mp h1
      simpa [L, Φ, witnessVec] using h2
    have hint0 (k : F) : ∫ ω, criticalWitnessField k.1 ω ∂criticalFieldMeasure = 0 := by
      let L : StrongDual ℝ (EuclideanSpace ℝ F) :=
        (ContinuousLinearMap.proj k).comp (EuclideanSpace.equiv F ℝ).toContinuousLinearMap
      change ∫ ω, L (Φ ω) ∂criticalFieldMeasure = 0
      rw [← integral_map hmeasΦ.aemeasurable L.continuous.aestronglyMeasurable]
      change ∫ u, L u ∂(criticalFieldMeasure.map Φ) = 0
      rw [hmap, L.integral_comp_comm IsGaussian.integrable_fun_id,
        integral_id_multivariateGaussian, map_zero]
    have hcov_eq :
        ∫ ω, criticalWitnessField x ω * criticalWitnessField y ω ∂criticalFieldMeasure =
          cov[criticalWitnessField x, criticalWitnessField y; criticalFieldMeasure] := by
      rw [covariance_eq_sub (hmem ix) (hmem iy), hint0 ix, zero_mul, sub_zero]
      rfl
    have hcov_map : cov[criticalWitnessField x, criticalWitnessField y; criticalFieldMeasure] =
        cov[fun u : EuclideanSpace ℝ F ↦ u ix, fun u : EuclideanSpace ℝ F ↦ u iy;
          criticalFieldMeasure.map Φ] := by
      have haesm (k : F) : AEStronglyMeasurable (fun u : EuclideanSpace ℝ F ↦ u k)
          (criticalFieldMeasure.map Φ) :=
        (EuclideanSpace.proj k).continuous.aestronglyMeasurable
      rw [covariance_map (haesm ix) (haesm iy) hmeasΦ.aemeasurable]
      rfl
    rw [hcov_eq, hcov_map, hmap, covariance_eval_multivariateGaussian hpsd ix iy]
    rfl

/-- Joint non-vacuity witness: there exists a probability space supporting a centered isotropic
spherical Gaussian random field with critical $\ell^{-4}$ power spectrum. -/
theorem exists_critical_isotropicSphericalGaussianField :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T : Sphere2 → Ω → ℝ) (C : ℕ → ℝ),
      IsotropicSphericalGaussianField P T C ∧ HasCriticalPowerSpectrum C :=
  ⟨CriticalFieldOmega, inferInstance, criticalFieldMeasure,
    instIsProbabilityMeasureCriticalFieldMeasure, criticalWitnessField, criticalWitnessSpectrum,
    isotropicSphericalGaussianField_criticalWitness, hasCriticalPowerSpectrum_criticalWitness⟩

end Papers.arxiv_2508_08562
