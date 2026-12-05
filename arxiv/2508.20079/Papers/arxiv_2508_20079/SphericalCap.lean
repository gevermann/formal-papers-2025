module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Nadimpalli, Caleb Pascale, "On the
   Maximal Gaussian Perimeter of Convex Sets, Revisited", arXiv:2508.20079,
   https://arxiv.org/abs/2508.20079v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.CapVolume
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Spherical Cap Measure, Normalization Asymptotics, and Tail Estimates

This module formalizes the spherical cap formulas and estimates from Section 2.1 of Nadimpalli and
Pascale (`arXiv:2508.20079`), together with the dilation derivative used in Section 3.2:

1. **Normalization constant (`sphereCapNormConst`)**:
   `τ_n = Γ(n / 2) / (√π · Γ((n - 1) / 2))`, with positivity for `n ≥ 2`.
2. **Exact spherical cap measure**:
   For `x ∈ ℝⁿ` (`n ≥ 2`) and `r ≥ 0`,
   `(uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real {v | ⟪x, v⟫ ≤ r}` equals `1` when
   `x = 0`, and `τ_n * ∫ z in (-1)..min (r / ‖x‖) 1, (1 - z ^ 2) ^ ((n - 3) / 2)` when `x ≠ 0`.
3. **Dilation derivative**:
   For `x ≠ 0`, `r > 0`, and `r ≠ ‖x‖`, the derivative at `t = 0` of
   `t ↦ (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real {v | ⟪x, v⟫ ≤ (1 + t) * r}` is
   `τ_n * (r / ‖x‖) * max (1 - r ^ 2 / ‖x‖ ^ 2) 0 ^ ((n - 3) / 2)` (`n ≥ 4`, and for `n ≥ 3`
   when `r < ‖x‖`).
4. **Gautschi bounds on `τ_n`**:
   `√((n - 2) / (2π)) ≤ τ_n` for `n ≥ 3`, and `τ_n ≤ √(n / (2π))` for `n ≥ 2`.
5. **Gaussian-type tail bound for spherical caps**:
   For `n ≥ 4` and `0 < r ≤ ‖x‖`,
   `(uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real {v | ⟪x, v⟫ ≤ r} ≥
     1 - τ_n * (‖x‖ / (r * (n - 3))) * exp (-(r ^ 2 * (n - 3)) / (2 * ‖x‖ ^ 2))`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2508_20079

/-! ### Spherical Cap Normalization Constant -/

/-- The spherical cap normalization constant `τ_n = Γ(n / 2) / (√π · Γ((n - 1) / 2))`. -/
def sphereCapNormConst (n : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) - 1) / 2))

/-- Definitional unfolding lemma for `sphereCapNormConst`. -/
theorem sphereCapNormConst_def (n : ℕ) :
    sphereCapNormConst n =
      Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) - 1) / 2)) := by
  rw [sphereCapNormConst]

/-- For every dimension `n ≥ 2`, the spherical cap normalization constant `τ_n` is positive. -/
theorem sphereCapNormConst_pos {n : ℕ} (hn : 2 ≤ n) : 0 < sphereCapNormConst n := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnum : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hden1 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hden2 : 0 < Real.Gamma (((n : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  rw [sphereCapNormConst_def]
  exact div_pos hnum (mul_pos hden1 hden2)

/-- For every dimension `n ≥ 2`, the spherical cap normalization constant `τ_n` is nonzero. -/
theorem sphereCapNormConst_ne_zero {n : ℕ} (hn : 2 ≤ n) : sphereCapNormConst n ≠ 0 :=
  (sphereCapNormConst_pos hn).ne'

/-! ### Exact Spherical Cap Measure -/

/-- Auxiliary identity connecting the Beta duplication prefactor
`(2 ^ (n - 2) * Β((n - 1)/2, (n - 1)/2))⁻¹` with `sphereCapNormConst n`. -/
private lemma inv_two_rpow_mul_beta_eq_sphereCapNormConst {n : ℕ} (hn : 2 ≤ n) :
    ((2 : ℝ) ^ (((n : ℝ) - 1) - 1) *
      ProbabilityTheory.beta (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2))⁻¹ =
      sphereCapNormConst n := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set a : ℝ := ((n : ℝ) - 1) / 2
  have ha : 0 < a := by simp only [a]; linarith
  have h2a : 2 * a - 1 = ((n : ℝ) - 1) - 1 := by simp only [a]; ring
  have hdup := ProbabilityTheory.beta_one_half_left_eq_two_rpow_mul_beta_self a
  rw [h2a] at hdup
  rw [← hdup, ProbabilityTheory.beta, Real.Gamma_one_half_eq]
  have hhalf : 1 / 2 + a = (n : ℝ) / 2 := by simp only [a]; ring
  rw [hhalf, inv_div, sphereCapNormConst_def]

/-- Change of variables `u = (z + 1) / 2` transforming the Beta integral on `[0, (m + 1) / 2]`
into the symmetric spherical cap integral on `[-1, m]`. -/
private lemma integral_beta_symm_eq_integral_one_sub_sq {n : ℕ} {m : ℝ}
    (hm0 : -1 ≤ m) (hm1 : m ≤ 1) :
    ∫ u in (0 : ℝ)..((m + 1) / 2),
      u ^ ((((n : ℝ) - 1) / 2) - 1) * (1 - u) ^ ((((n : ℝ) - 1) / 2) - 1) =
    (2 : ℝ) ^ (-(((n : ℝ) - 1) - 1)) *
      ∫ z in (-1 : ℝ)..m, (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  set p : ℝ := ((n : ℝ) - 3) / 2
  have hp_eq : (((n : ℝ) - 1) / 2) - 1 = p := by simp only [p]; ring
  rw [hp_eq]
  have hsub := intervalIntegral.integral_comp_mul_add
    (f := fun u : ℝ ↦ u ^ p * (1 - u) ^ p) (a := (-1 : ℝ)) (b := m)
    (c := (1 / 2 : ℝ)) (by norm_num) (1 / 2 : ℝ)
  have hleft : (1 / 2 : ℝ) * (-1 : ℝ) + 1 / 2 = 0 := by norm_num
  have hright : (1 / 2 : ℝ) * m + 1 / 2 = (m + 1) / 2 := by ring
  rw [hleft, hright, smul_eq_mul] at hsub
  have hcongr :
      ∫ z in (-1 : ℝ)..m,
        ((1 / 2 : ℝ) * z + 1 / 2) ^ p * (1 - ((1 / 2 : ℝ) * z + 1 / 2)) ^ p =
      ∫ z in (-1 : ℝ)..m, (1 / 4 : ℝ) ^ p * (1 - z ^ 2) ^ p := by
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le (by linarith : (-1 : ℝ) ≤ m)] at hz
    have hz1 : 0 ≤ (1 / 2 : ℝ) * z + 1 / 2 := by linarith [hz.1]
    have hz2 : 0 ≤ 1 - ((1 / 2 : ℝ) * z + 1 / 2) := by linarith [hz.2]
    rw [← Real.mul_rpow hz1 hz2]
    have hprod : ((1 / 2 : ℝ) * z + 1 / 2) * (1 - ((1 / 2 : ℝ) * z + 1 / 2)) =
        (1 / 4 : ℝ) * (1 - z ^ 2) := by ring
    rw [hprod, Real.mul_rpow (by norm_num) (by nlinarith [hz.1, hz.2])]
  have huint :
      ∫ u in (0 : ℝ)..((m + 1) / 2), u ^ p * (1 - u) ^ p =
        (1 / 2 : ℝ) * ∫ z in (-1 : ℝ)..m, (1 / 4 : ℝ) ^ p * (1 - z ^ 2) ^ p := by
    rw [← hcongr, hsub]
    ring
  rw [huint, intervalIntegral.integral_const_mul]
  have hpow : (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ p = (2 : ℝ) ^ (-(((n : ℝ) - 1) - 1)) := by
    have h12 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
    have h14 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
    rw [h12, h14, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    simp only [p]
    ring
  calc (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ p * ∫ z in (-1 : ℝ)..m, (1 - z ^ 2) ^ p)
      = ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ p) * ∫ z in (-1 : ℝ)..m, (1 - z ^ 2) ^ p := by ring
    _ = (2 : ℝ) ^ (-(((n : ℝ) - 1) - 1)) * ∫ z in (-1 : ℝ)..m, (1 - z ^ 2) ^ p := by rw [hpow]

/-- For `x = 0` and any `r ≥ 0`, the spherical cap `{v ∈ S^{n-1} | ⟪0, v⟫ ≤ r}` has full uniform
sphere measure `1`. -/
theorem uniformSphereMeasure_inner_le_zero {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
      {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        inner ℝ (0 : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) ≤ r} = 1 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have huniv :
      {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        inner ℝ (0 : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) ≤ r} =
        Set.univ := by
    ext v
    simp [hr]
  rw [huniv, probReal_univ]

/-- Exact spherical cap probability formula: for `n ≥ 2`, `x ≠ 0`, and `r ≥ 0`,
`Pr_{v ~ S^{n-1}}[⟪x, v⟫ ≤ r] = τ_n ∫_{-1}^{min(r / ‖x‖, 1)} (1 - z^2)^{(n - 3)/2} dz`. -/
theorem uniformSphereMeasure_inner_le_eq {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
      {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r} =
      sphereCapNormConst n *
        ∫ z in (-1 : ℝ)..min (r / ‖x‖) 1, (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hdim2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by omega
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set a : ℝ := ((n : ℝ) - 1) / 2
  have ha : 0 < a := by simp only [a]; linarith
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hmeas_proj : Measurable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        inner ℝ x (u : EuclideanSpace ℝ (Fin n))) :=
    (continuous_const.inner continuous_subtype_val).measurable
  have hcdf :
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
        {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r} =
      cdf ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          inner ℝ x (u : EuclideanSpace ℝ (Fin n)))) r := by
    rw [cdf_eq_real, map_measureReal_apply hmeas_proj measurableSet_Iic]
    rfl
  rw [hcdf, TauCeti.Probability.cdf_map_inner_uniformSphereMeasure hdim2 hx r, hdim]
  set m : ℝ := min (r / ‖x‖) 1
  have hm0 : 0 ≤ m := le_min (div_nonneg hr hx_pos.le) zero_le_one
  have hm1 : m ≤ 1 := min_le_right _ _
  have hclamp : min 1 (max ((r + ‖x‖) / (2 * ‖x‖)) 0) = (m + 1) / 2 := by
    have hnonneg : 0 ≤ (r + ‖x‖) / (2 * ‖x‖) := by positivity
    rw [max_eq_left hnonneg]
    rcases le_or_gt (r / ‖x‖) 1 with hle | hgt
    · have hm_eq : m = r / ‖x‖ := min_eq_left hle
      have hle1 : (r + ‖x‖) / (2 * ‖x‖) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : r ≤ ‖x‖ := (div_le_one hx_pos).mp hle
        linarith
      rw [min_eq_right hle1, hm_eq]
      field_simp [hx_pos.ne']
    · have hm_eq : m = 1 := min_eq_right hgt.le
      have hgt1 : 1 ≤ (r + ‖x‖) / (2 * ‖x‖) := by
        rw [le_div_iff₀ (by positivity)]
        have : ‖x‖ < r := (one_lt_div hx_pos).mp hgt
        linarith
      rw [min_eq_left hgt1, hm_eq]
      norm_num
  rw [TauCeti.regularizedIncompleteBeta_def_of_pos ha ha, hclamp,
    integral_beta_symm_eq_integral_one_sub_sq (by linarith) hm1]
  have hpow_inv :
      (2 : ℝ) ^ (-(((n : ℝ) - 1) - 1)) = ((2 : ℝ) ^ (((n : ℝ) - 1) - 1))⁻¹ :=
    Real.rpow_neg zero_le_two _
  rw [hpow_inv, div_eq_mul_inv,
    show (((2 : ℝ) ^ (((n : ℝ) - 1) - 1))⁻¹ *
        ∫ z in (-1 : ℝ)..m, (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2)) *
      (ProbabilityTheory.beta a a)⁻¹ =
      (((2 : ℝ) ^ (((n : ℝ) - 1) - 1) * ProbabilityTheory.beta a a)⁻¹) *
        ∫ z in (-1 : ℝ)..m, (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2) by
      rw [mul_inv]; ring,
    inv_two_rpow_mul_beta_eq_sphereCapNormConst hn]

/-- Exact upper spherical cap probability formula: for `n ≥ 2`, `x ≠ 0`, and `r ≥ 0`,
`Pr_{v ~ S^{n-1}}[r < ⟪x, v⟫] = τ_n ∫_{min(r / ‖x‖, 1)}^1 (1 - z^2)^{(n - 3)/2} dz`. -/
theorem uniformSphereMeasure_inner_gt_eq {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
      {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        r < inner ℝ x (v : EuclideanSpace ℝ (Fin n))} =
      sphereCapNormConst n *
        ∫ z in min (r / ‖x‖) 1..(1 : ℝ), (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hmeas_le : MeasurableSet
      {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r} :=
    isClosed_le (continuous_const.inner continuous_subtype_val) continuous_const |>.measurableSet
  have hcompl :
      {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        r < inner ℝ x (v : EuclideanSpace ℝ (Fin n))} =
      {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r}ᶜ := by
    ext v
    simp
  have hfull :
      1 = sphereCapNormConst n *
        ∫ z in (-1 : ℝ)..(1 : ℝ), (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2) := by
    have h1 := uniformSphereMeasure_inner_le_eq hn hx hx_pos.le
    rw [div_self hx_pos.ne', min_self] at h1
    have huniv :
        {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ ‖x‖} = Set.univ := by
      ext v
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      calc inner ℝ x (v : EuclideanSpace ℝ (Fin n))
          ≤ ‖x‖ * ‖(v : EuclideanSpace ℝ (Fin n))‖ := real_inner_le_norm x _
        _ = ‖x‖ * 1 := by simp
        _ = ‖x‖ := mul_one _
    rw [huniv, probReal_univ] at h1
    exact h1
  set a : ℝ := ((n : ℝ) - 1) / 2
  have ha : 0 < a := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simp only [a]; linarith
  have hm0 : 0 ≤ min (r / ‖x‖) 1 := le_min (div_nonneg hr hx_pos.le) zero_le_one
  have hm1 : min (r / ‖x‖) 1 ≤ 1 := min_le_right _ _
  have ha_sub : a - 1 = ((n : ℝ) - 3) / 2 := by simp only [a]; ring
  have hIall : IntervalIntegrable
      (fun z : ℝ ↦ (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2)) volume (-1) 1 := by
    rw [← ha_sub]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
      (TauCeti.integrableOn_Ioo_one_sub_sq_rpow ha)
  have hm_mem : min (r / ‖x‖) 1 ∈ uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le (by norm_num)]
    exact ⟨by linarith, hm1⟩
  have hint1 : IntervalIntegrable
      (fun z : ℝ ↦ (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2)) volume (-1) (min (r / ‖x‖) 1) :=
    hIall.mono_set (uIcc_subset_uIcc left_mem_uIcc hm_mem)
  have hint2 : IntervalIntegrable
      (fun z : ℝ ↦ (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2)) volume (min (r / ‖x‖) 1) 1 :=
    hIall.mono_set (uIcc_subset_uIcc hm_mem right_mem_uIcc)
  have hcompl_add :
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
          {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r} +
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
          {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r}ᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hmeas_le.compl, union_compl_self, probReal_univ]
  have hle := uniformSphereMeasure_inner_le_eq hn hx hr
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hmul_add :
      sphereCapNormConst n *
          (∫ z in (-1 : ℝ)..min (r / ‖x‖) 1, (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2)) +
        sphereCapNormConst n *
          (∫ z in min (r / ‖x‖) 1..(1 : ℝ), (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2)) = 1 := by
    rw [← mul_add, hadd, ← hfull]
  rw [hcompl]
  linarith

/-! ### Derivative with Respect to Dilation -/

/-- Derivative of the spherical cap probability with respect to dilation `t` at `t = 0` in the
non-saturated regime `r < ‖x‖`, valid for every dimension `n ≥ 3`. -/
theorem hasDerivAt_uniformSphereMeasure_inner_le_mul_of_lt {n : ℕ} (hn : 3 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) (hxr : r < ‖x‖) :
    HasDerivAt
      (fun t : ℝ ↦
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
          {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ (1 + t) * r})
      (sphereCapNormConst n * (r / ‖x‖) * (1 - r ^ 2 / ‖x‖ ^ 2) ^ (((n : ℝ) - 3) / 2)) 0 := by
  have hn2 : 2 ≤ n := by omega
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hp_nonneg : 0 ≤ ((n : ℝ) - 3) / 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let f : ℝ → ℝ := fun z ↦ (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2)
  have hf_cont : Continuous f := by
    have hbase : Continuous fun z : ℝ ↦ 1 - z ^ 2 := by fun_prop
    exact hbase.rpow_const fun _ ↦ Or.inr hp_nonneg
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    fun a b ↦ hf_cont.intervalIntegrable a b
  have hprim : HasDerivAt (fun u : ℝ ↦ ∫ z in (-1 : ℝ)..u, f z) (f (r / ‖x‖)) (r / ‖x‖) :=
    intervalIntegral.integral_hasDerivAt_right (hf_int (-1) (r / ‖x‖))
      hf_cont.stronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt
  have hlin : HasDerivAt (fun t : ℝ ↦ (1 + t) * r / ‖x‖) (r / ‖x‖) 0 := by
    simpa [one_mul, zero_add] using
      (((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).mul_const r).div_const ‖x‖
  have hcomp : HasDerivAt
      (fun t : ℝ ↦ sphereCapNormConst n * ∫ z in (-1 : ℝ)..((1 + t) * r / ‖x‖), f z)
      (sphereCapNormConst n * (r / ‖x‖) * (1 - r ^ 2 / ‖x‖ ^ 2) ^ (((n : ℝ) - 3) / 2)) 0 := by
    have h0 : (1 + (0 : ℝ)) * r / ‖x‖ = r / ‖x‖ := by ring
    rw [← h0] at hprim
    convert (hprim.comp 0 hlin).const_mul (sphereCapNormConst n) using 1
    · ext t
      simp only [Function.comp_apply]
    · simp only [f, add_zero, one_mul, div_pow]
      ring
  refine hcomp.congr_of_eventuallyEq ?_
  have hnhds : Ioo (-1 : ℝ) ((‖x‖ - r) / r) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (div_pos (sub_pos.mpr hxr) hr)
  filter_upwards [hnhds] with t ht
  have ht1 : 0 < 1 + t := by linarith [ht.1]
  have htr_pos : 0 < (1 + t) * r := mul_pos ht1 hr
  have htr_lt : (1 + t) * r < ‖x‖ := by
    have ht2 : t * r < ‖x‖ - r := (lt_div_iff₀ hr).mp ht.2
    linarith
  have hdiv_lt : (1 + t) * r / ‖x‖ < 1 := (div_lt_one hx_pos).mpr htr_lt
  rw [uniformSphereMeasure_inner_le_eq hn2 hx htr_pos.le, min_eq_left hdiv_lt.le]

/-- Derivative of the spherical cap probability with respect to dilation `t` at `t = 0` for
`n ≥ 4`, `x ≠ 0`, `r > 0`, and `r ≠ ‖x‖`. -/
theorem hasDerivAt_uniformSphereMeasure_inner_le_mul {n : ℕ} (hn : 4 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) (hxr : r ≠ ‖x‖) :
    HasDerivAt
      (fun t : ℝ ↦
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
          {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ (1 + t) * r})
      (sphereCapNormConst n * (r / ‖x‖) *
        max (1 - r ^ 2 / ‖x‖ ^ 2) 0 ^ (((n : ℝ) - 3) / 2)) 0 := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rcases hxr.lt_or_gt with hlt | hgt
  · have hpos : 0 < 1 - r ^ 2 / ‖x‖ ^ 2 := by
      rw [sub_pos, div_lt_one (sq_pos_of_pos hx_pos)]
      exact sq_lt_sq.mpr (by rwa [abs_of_pos hr, abs_of_pos hx_pos])
    rw [max_eq_left hpos.le]
    exact hasDerivAt_uniformSphereMeasure_inner_le_mul_of_lt (by omega) hx hr hlt
  · have hneg : 1 - r ^ 2 / ‖x‖ ^ 2 < 0 := by
      rw [sub_neg, one_lt_div (sq_pos_of_pos hx_pos)]
      exact sq_lt_sq.mpr (by rwa [abs_of_pos hx_pos, abs_of_pos hr])
    have hp_pos : 0 < ((n : ℝ) - 3) / 2 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [max_eq_right hneg.le, Real.zero_rpow hp_pos.ne', mul_zero]
    refine (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq ?_
    have hnhds : Ioo ((‖x‖ - r) / r) 1 ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (div_neg_of_neg_of_pos (sub_neg.mpr hgt) hr) zero_lt_one
    filter_upwards [hnhds] with t ht
    have htr_gt : ‖x‖ < (1 + t) * r := by
      have ht1 : ‖x‖ - r < t * r := (div_lt_iff₀ hr).mp ht.1
      linarith
    have htr_nonneg : 0 ≤ (1 + t) * r := hx_pos.le.trans htr_gt.le
    have hdiv_gt : 1 < (1 + t) * r / ‖x‖ := (one_lt_div hx_pos).mpr htr_gt
    rw [uniformSphereMeasure_inner_le_eq (by omega) hx htr_nonneg, min_eq_right hdiv_gt.le]
    have h1 := uniformSphereMeasure_inner_le_eq (by omega) hx hx_pos.le
    rw [div_self hx_pos.ne', min_self] at h1
    have huniv :
        {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ ‖x‖} = Set.univ := by
      ext v
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      calc inner ℝ x (v : EuclideanSpace ℝ (Fin n))
          ≤ ‖x‖ * ‖(v : EuclideanSpace ℝ (Fin n))‖ := real_inner_le_norm x _
        _ = ‖x‖ * 1 := by simp
        _ = ‖x‖ := mul_one _
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    rw [huniv, probReal_univ] at h1
    exact h1.symm

/-! ### Gautschi Bounds on `τ_n` -/

/-- Upper Gautschi bound: `τ_n ≤ √(n / (2π))` for all `n ≥ 2`. -/
theorem sphereCapNormConst_le {n : ℕ} (hn : 2 ≤ n) :
    sphereCapNormConst n ≤ Real.sqrt ((n : ℝ) / (2 * Real.pi)) := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set x : ℝ := ((n : ℝ) - 1) / 2
  have hx : 0 < x := by simp only [x]; linarith
  have hxhalf : x + 1 / 2 = (n : ℝ) / 2 := by simp only [x]; ring
  have hg := Metric.Gamma_add_half_div_Gamma_le_sqrt hx
  rw [hxhalf] at hg
  have hsqrt_le : Real.sqrt x ≤ Real.sqrt ((n : ℝ) / 2) :=
    Real.sqrt_le_sqrt (by simp only [x]; linarith)
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [sphereCapNormConst_def, div_mul_eq_div_div_swap]
  calc Real.Gamma ((n : ℝ) / 2) / Real.Gamma (((n : ℝ) - 1) / 2) / Real.sqrt Real.pi
      ≤ Real.sqrt ((n : ℝ) / 2) / Real.sqrt Real.pi :=
        div_le_div_of_nonneg_right (hg.trans hsqrt_le) hpi_pos.le
    _ = Real.sqrt (((n : ℝ) / 2) / Real.pi) :=
        (Real.sqrt_div (by positivity) Real.pi).symm
    _ = Real.sqrt ((n : ℝ) / (2 * Real.pi)) := by
        congr 1; ring

/-- Lower Gautschi bound: `√((n - 2) / (2π)) ≤ τ_n` for all `n ≥ 3`. -/
theorem sqrt_sub_two_div_two_pi_le_sphereCapNormConst {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt (((n : ℝ) - 2) / (2 * Real.pi)) ≤ sphereCapNormConst n := by
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set x : ℝ := ((n : ℝ) - 1) / 2
  have hx : 1 / 2 < x := by simp only [x]; linarith
  have hxhalf : x + 1 / 2 = (n : ℝ) / 2 := by simp only [x]; ring
  have hxsub : x - 1 / 2 = ((n : ℝ) - 2) / 2 := by simp only [x]; ring
  have hg := Metric.sqrt_sub_half_le_Gamma_add_half_div_Gamma hx
  rw [hxhalf, hxsub] at hg
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [sphereCapNormConst_def,
    show ((n : ℝ) - 2) / (2 * Real.pi) = (((n : ℝ) - 2) / 2) / Real.pi by ring,
    Real.sqrt_div (by linarith), div_mul_eq_div_div_swap]
  exact div_le_div_of_nonneg_right hg hpi_pos.le

/-! ### Gaussian-Type Spherical Cap Tail Bound -/

/-- Standard univariate Mills-ratio upper bound: for `u > 0`,
`∫ y in Ioi u, exp (-y^2 / 2) ≤ (1 / u) * exp (-u^2 / 2)`. -/
private lemma integral_Ioi_exp_neg_sq_div_two_le {u : ℝ} (hu : 0 < u) :
    ∫ y in Ioi u, Real.exp (-y ^ 2 / 2) ≤ (1 / u) * Real.exp (-u ^ 2 / 2) := by
  have hint_exp : IntegrableOn (fun y : ℝ ↦ Real.exp (-y ^ 2 / 2)) (Ioi u) := by
    have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    refine h.integrableOn.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    ring_nf
  have hint_mul : IntegrableOn (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / 2)) (Ioi u) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (-1 : ℝ) < 1)
    have hsub : IntegrableOn (fun y : ℝ ↦ y ^ (1 : ℝ) * Real.exp (-(1 / 2) * y ^ 2)) (Ioi u) :=
      h.mono_set (Ioi_subset_Ioi hu.le)
    refine hsub.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_one]
    ring_nf
  have hftc : ∫ y in Ioi u, y * Real.exp (-y ^ 2 / 2) = Real.exp (-u ^ 2 / 2) := by
    have hderiv : ∀ y ∈ Ici u,
        HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) (y * Real.exp (-y ^ 2 / 2)) y := by
      intro y _
      have hinner : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-y) y := by
        convert ((hasDerivAt_pow 2 y).neg.div_const (2 : ℝ)) using 1
        ring
      convert (hinner.exp.neg) using 1
      ring
    have htend : Tendsto (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
      have hquad : Tendsto (fun t : ℝ ↦ -t ^ 2 / 2) atTop atBot := by
        have h1 : Tendsto (fun t : ℝ ↦ t ^ (2 : ℝ)) atTop atTop :=
          tendsto_rpow_atTop (by norm_num)
        have h2 : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop := by
          simp
        exact Tendsto.atBot_div_const (by norm_num : (0 : ℝ) < 2) (tendsto_neg_atTop_atBot.comp h2)
      simpa using (Real.tendsto_exp_atBot.comp hquad).neg
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_mul htend
    linarith
  have hmono : ∫ y in Ioi u, Real.exp (-y ^ 2 / 2) ≤
      ∫ y in Ioi u, (1 / u) * (y * Real.exp (-y ^ 2 / 2)) := by
    refine setIntegral_mono_on hint_exp (hint_mul.const_mul (1 / u)) measurableSet_Ioi ?_
    intro y hy
    have hy0 : 0 < y := hu.trans hy
    have h1 : 1 ≤ (1 / u) * y := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hu]
      linarith [mem_Ioi.mp hy]
    calc Real.exp (-y ^ 2 / 2)
        = 1 * Real.exp (-y ^ 2 / 2) := (one_mul _).symm
      _ ≤ ((1 / u) * y) * Real.exp (-y ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (1 / u) * (y * Real.exp (-y ^ 2 / 2)) := by ring
  rw [integral_const_mul, hftc] at hmono
  exact hmono

/-- Change of variables `y = z * √c` for the Gaussian tail integral over `Ioi u`. -/
private lemma integral_Ioi_exp_neg_mul_sq_div_two_eq {c : ℝ} (hc : 0 < c) (u : ℝ) :
    ∫ z in Ioi u, Real.exp (-z ^ 2 * c / 2) =
      (1 / Real.sqrt c) * ∫ y in Ioi (u * Real.sqrt c), Real.exp (-y ^ 2 / 2) := by
  set s : ℝ := Real.sqrt c
  have hs : 0 < s := Real.sqrt_pos.mpr hc
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun y : ℝ ↦ Real.exp (-y ^ 2 / 2)) u hs
  rw [smul_eq_mul, ← one_div, mul_comm s u] at hsub
  rw [← hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  congr 1
  have hsq : s ^ 2 = c := Real.sq_sqrt hc.le
  calc -z ^ 2 * c / 2
      = -z ^ 2 * s ^ 2 / 2 := by rw [hsq]
    _ = -(s * z) ^ 2 / 2 := by ring

/-- Upper tail bound for spherical caps: for `n ≥ 4` and `0 < r ≤ ‖x‖`,
`Pr_{v ~ S^{n-1}}[r < ⟪x, v⟫] ≤ τ_n · (‖x‖ / (r (n - 3))) · exp(-r^2 (n - 3) / (2 ‖x‖^2))`. -/
theorem uniformSphereMeasure_inner_gt_le {n : ℕ} (hn : 4 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hxr : r ≤ ‖x‖) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
      {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        r < inner ℝ x (v : EuclideanSpace ℝ (Fin n))} ≤
      sphereCapNormConst n * (‖x‖ / (r * ((n : ℝ) - 3))) *
        Real.exp (-(r ^ 2 * ((n : ℝ) - 3)) / (2 * ‖x‖ ^ 2)) := by
  have hx_pos : 0 < ‖x‖ := hr.trans_le hxr
  have hx : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set c : ℝ := (n : ℝ) - 3
  have hc : 0 < c := by simp only [c]; linarith
  set u : ℝ := r / ‖x‖
  have hu : 0 < u := div_pos hr hx_pos
  have hu1 : u ≤ 1 := (div_le_one hx_pos).mpr hxr
  have htau : 0 ≤ sphereCapNormConst n := (sphereCapNormConst_pos (by omega)).le
  rw [uniformSphereMeasure_inner_gt_eq (by omega) hx hr.le, min_eq_left hu1,
    intervalIntegral.integral_of_le hu1]
  have hint_exp : IntegrableOn (fun z : ℝ ↦ Real.exp (-z ^ 2 * c / 2)) (Ioi u) := by
    have h := integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < c / 2)
    refine h.integrableOn.congr_fun (fun z _ ↦ ?_) measurableSet_Ioi
    ring_nf
  have hint_cap : IntegrableOn (fun z : ℝ ↦ (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2)) (Ioc u 1) := by
    refine hint_exp.mono_set Ioc_subset_Ioi_self |>.mono' ?_ ?_
    · have hm : Measurable fun z : ℝ ↦ (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2) := by fun_prop
      exact hm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      have hz0 : 0 ≤ 1 - z ^ 2 := by nlinarith [hu.le, hz.1, hz.2]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hz0 _)]
      have h1z : 1 - z ^ 2 ≤ Real.exp (-z ^ 2) := by
        linarith [Real.add_one_le_exp (-z ^ 2)]
      calc (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2)
          ≤ (Real.exp (-z ^ 2)) ^ (((n : ℝ) - 3) / 2) :=
            Real.rpow_le_rpow hz0 h1z (by linarith)
        _ = Real.exp (-z ^ 2 * (((n : ℝ) - 3) / 2)) := (Real.exp_mul _ _).symm
        _ = Real.exp (-z ^ 2 * c / 2) := by congr 1; simp only [c]; ring
  have hstep1 :
      ∫ z in Ioc u 1, (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2) ≤
        ∫ z in Ioc u 1, Real.exp (-z ^ 2 * c / 2) := by
    refine setIntegral_mono_on hint_cap (hint_exp.mono_set Ioc_subset_Ioi_self)
      measurableSet_Ioc fun z hz ↦ ?_
    have hz0 : 0 ≤ 1 - z ^ 2 := by nlinarith [hu.le, hz.1, hz.2]
    have h1z : 1 - z ^ 2 ≤ Real.exp (-z ^ 2) := by linarith [Real.add_one_le_exp (-z ^ 2)]
    calc (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2)
        ≤ (Real.exp (-z ^ 2)) ^ (((n : ℝ) - 3) / 2) :=
          Real.rpow_le_rpow hz0 h1z (by linarith)
      _ = Real.exp (-z ^ 2 * (((n : ℝ) - 3) / 2)) := (Real.exp_mul _ _).symm
      _ = Real.exp (-z ^ 2 * c / 2) := by congr 1; simp only [c]; ring
  have hstep2 :
      ∫ z in Ioc u 1, Real.exp (-z ^ 2 * c / 2) ≤
        ∫ z in Ioi u, Real.exp (-z ^ 2 * c / 2) :=
    setIntegral_mono_set hint_exp (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (ae_of_all _ fun _ hx ↦ Ioc_subset_Ioi_self hx)
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hstep3 := integral_Ioi_exp_neg_sq_div_two_le (mul_pos hu hs)
  have hfinal :
      (1 / Real.sqrt c) * ((1 / (u * Real.sqrt c)) * Real.exp (-(u * Real.sqrt c) ^ 2 / 2)) =
        (‖x‖ / (r * ((n : ℝ) - 3))) *
          Real.exp (-(r ^ 2 * ((n : ℝ) - 3)) / (2 * ‖x‖ ^ 2)) := by
    have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    have hpref : (1 / Real.sqrt c) * (1 / (u * Real.sqrt c)) = ‖x‖ / (r * ((n : ℝ) - 3)) := by
      have : (1 / Real.sqrt c) * (1 / (u * Real.sqrt c)) = 1 / (u * Real.sqrt c ^ 2) := by ring
      rw [this, hsq]
      simp only [u, c]
      field_simp [hx_pos.ne', hr.ne']
    have hexp_eq : -(u * Real.sqrt c) ^ 2 / 2 = -(r ^ 2 * ((n : ℝ) - 3)) / (2 * ‖x‖ ^ 2) := by
      calc -(u * Real.sqrt c) ^ 2 / 2
          = -(u ^ 2 * Real.sqrt c ^ 2) / 2 := by ring
        _ = -(u ^ 2 * c) / 2 := by rw [hsq]
        _ = -(r ^ 2 * ((n : ℝ) - 3)) / (2 * ‖x‖ ^ 2) := by
            simp only [u, c]
            field_simp [hx_pos.ne']
    rw [← mul_assoc, hpref, hexp_eq]
  calc sphereCapNormConst n * ∫ z in Ioc u 1, (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2)
      ≤ sphereCapNormConst n * ∫ z in Ioi u, Real.exp (-z ^ 2 * c / 2) :=
        mul_le_mul_of_nonneg_left (hstep1.trans hstep2) htau
    _ = sphereCapNormConst n * ((1 / Real.sqrt c) *
          ∫ y in Ioi (u * Real.sqrt c), Real.exp (-y ^ 2 / 2)) := by
        rw [integral_Ioi_exp_neg_mul_sq_div_two_eq hc u]
    _ ≤ sphereCapNormConst n * ((1 / Real.sqrt c) *
          ((1 / (u * Real.sqrt c)) * Real.exp (-(u * Real.sqrt c) ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep3 (by positivity)) htau
    _ = sphereCapNormConst n * (‖x‖ / (r * ((n : ℝ) - 3))) *
          Real.exp (-(r ^ 2 * ((n : ℝ) - 3)) / (2 * ‖x‖ ^ 2)) := by
        rw [hfinal, mul_assoc]

/-- Lower bound for spherical caps: for `n ≥ 4` and `0 < r ≤ ‖x‖`,
`Pr_{v ~ S^{n-1}}[⟪x, v⟫ ≤ r] ≥ 1 - τ_n · (‖x‖ / (r (n - 3))) · exp(-r^2 (n - 3) / (2 ‖x‖^2))`. -/
theorem uniformSphereMeasure_inner_le_ge {n : ℕ} (hn : 4 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hxr : r ≤ ‖x‖) :
    1 - sphereCapNormConst n * (‖x‖ / (r * ((n : ℝ) - 3))) *
      Real.exp (-(r ^ 2 * ((n : ℝ) - 3)) / (2 * ‖x‖ ^ 2)) ≤
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
        {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r} := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hmeas_le : MeasurableSet
      {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r} :=
    isClosed_le (continuous_const.inner continuous_subtype_val) continuous_const |>.measurableSet
  have hcompl :
      {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        r < inner ℝ x (v : EuclideanSpace ℝ (Fin n))} =
      {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r}ᶜ := by
    ext v
    simp
  have hgt := uniformSphereMeasure_inner_gt_le hn hr hxr
  have hcompl_add :
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
          {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r} +
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
          {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r}ᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hmeas_le.compl, union_compl_self, probReal_univ]
  rw [hcompl] at hgt
  linarith

end Papers.arxiv_2508_20079
