/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Melbourne, Michael Roysdon, Colin
   Tang, Tomasz Tkocz, "From simplex slicing to sharp reverse Hölder inequalities",
   arXiv:2505.00944v2, https://arxiv.org/abs/2505.00944v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00944.ReverseHolderMain
public import Papers.arxiv_2505_00944.SimplexVolume
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# Webb's Simplex Slicing Inequality, Extremizers, and Source Erratum Counterexample

This module completes Section 1.1 of Melbourne–Roysdon–Tang–Tkocz (`arXiv:2505.00944`,
`simplex-slicing.tex`, lines 148–171 & 206–215):

- **Negative moments & Webb's limit form (`\eqref{eq:Webb-lim}`)**:
  for every unit vector `a ∈ ℝ^{n+1}` with `∑ a_j = 0`,
  - `∫ |x|^p d(expLinearCombMeasure a) ≤ 2 ^ (-p / 2) * Real.Gamma (p + 1)` for all `-1 < p < 0`
    (`expLinearCombMeasure_negative_moment_le`);
  - `expLinearCombPDF a 0 ≤ 1 / Real.sqrt 2` (`webb_expLinearCombPDF_zero_le`, `\eqref{eq:Webb}`);
  - `Tendsto (fun p ↦ ((1 + p) / 2) * ∫ |x|^p d(expLinearCombMeasure a)) (𝓝[>] (-1))`
    `(𝓝 (expLinearCombPDF a 0))` (`webb_negative_moment_limit`), together with the limit bound
    `\eqref{eq:Webb-lim}` bounded above by `1 / √2` (`webb_negative_moment_limit_le`).
- **Extremizer `(e_j - e_k) / √2` (`j ≠ k`)**:
  for `a = (Real.sqrt 2)⁻¹ • (EuclideanSpace.single j 1 - EuclideanSpace.single k 1)` (`j ≠ k`),
  `expLinearCombMeasure a = laplaceMeasure 0 (1 / √2)` (proven via characteristic functions
  `charFun`), whence `expLinearCombPDF a 0 = 1 / √2`, the limit at `p → -1⁺` equals `1 / √2`, and
  the maximal central slice volume `Real.sqrt (n + 1) / (Real.sqrt 2 * (n - 1).factorial)` is
  attained (`expLinearCombMeasure_single_sub_single`, `expLinearCombPDF_single_sub_single_zero`,
  `webb_negative_moment_limit_extremizer`).
- **Webb's maximal central simplex slice volume (`simplex-slicing.tex`, lines 148–151)**:
  for `1 ≤ n`, every unit vector `a` with `∑ a_j = 0` has
  `(μHE[n - 1] (regularSimplex n ∩ centralHyperplane n a)).toReal ≤`
  `Real.sqrt (n + 1) / (Real.sqrt 2 * (n - 1).factorial)` (`max_simplex_central_slice_volume`),
  with equality attained at `(√2)⁻¹ • (e_j - e_k)` for `j ≠ k`
  (`max_simplex_central_slice_volume_eq`).
- **Counterexample for the `+`-sign typo in `simplex-slicing.tex:160`**:
  Line 160 writes `"with equality attained if and only if a = (e_j ± e_k) / √2, for some j ≠ k"`.
  While `a = (e_j - e_k) / √2` is a unit vector with `∑ a_i = 0`, the `+`-choice
  `a = (e_j + e_k) / √2` satisfies `‖a‖ = 1` yet `∑ a_i = √2 ≠ 0` (so `a⊥` does not pass through
  the barycentre of `Δ_n` and `E[∑ a_i E_i] = √2 ≠ 0`) and has `expLinearCombPDF a 0 = 0 < 1 / √2`
  (`webb_plus_sign_counterexample`).

## Main declarations

- **Webb's bounds and limit form (`\eqref{eq:Webb}`, `\eqref{eq:Webb-lim}`)**:
  `expLinearCombMeasure_negative_moment_le`, `webb_expLinearCombPDF_zero_le`,
  `webb_negative_moment_limit`, `webb_negative_moment_limit_le`.
- **Extremal vectors `(e_j - e_k) / √2` (`j ≠ k`)**:
  `expLinearCombMeasure_single_sub_single`, `expLinearCombPDF_single_sub_single_zero`,
  `webb_negative_moment_limit_extremizer`.
- **Maximal central slice volume**: `max_simplex_central_slice_volume`,
  `max_simplex_central_slice_volume_eq`.
- **Erratum counterexample (`simplex-slicing.tex`, line 160)**: `webb_plus_sign_counterexample`.

## Source correspondence

- `simplex-slicing.tex`: Section 1.1 (`\eqref{eq:Webb}` and
  `\eqref{eq:Webb-lim}`, lines 148–171) and Section 1.2 (lines 206–215).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2505_00944

/-! ### Section 1: Negative-Moment Bound, Origin Bound `\eqref{eq:Webb}`, and Limit -/

/-- Unit-variance identity on the canonical continuous density `expLinearCombPDF a`:
`∫ x^2 * expLinearCombPDF a x = 1` when `‖a‖ = 1` and `∑ a_j = 0`. -/
private lemma second_moment_expLinearCombPDF_eq_one {n : ℕ}
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha_norm : ‖a‖ = 1) (hsum : ∑ j, a j = 0) :
    ∫ x, x ^ 2 * expLinearCombPDF a x = 1 := by
  have ha_ne : a ≠ 0 := by intro h; simp [h] at ha_norm
  have hlc := isLogConcaveDensity_expLinearCombPDF ha_ne hsum
  have hcent := isCenteredDensity_expLinearCombPDF ha_ne hsum
  have hp_eq := expLinearCombPDF_eq_withDensity ha_ne hsum
  have hvar := variance_expLinearCombMeasure a
  rw [ha_norm, one_pow] at hvar
  have hmean0 : ∫ x, x ∂expLinearCombMeasure a = 0 := by
    rw [hp_eq, integral_withDensity_ofReal
      (continuous_expLinearCombPDF a).measurable.aemeasurable
      (.of_forall (expLinearCombPDF_nonneg a))]
    have h0 := hcent.densityFirstMoment_eq_zero
    rw [InformationTheory.densityFirstMoment_def] at h0
    simpa [smul_eq_mul] using h0
  have hint_id2 : MemLp (id : ℝ → ℝ) 2 (expLinearCombMeasure a) := by
    have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (expLinearCombMeasure a) := by
      have hm2 : Integrable (fun x : ℝ ↦ |x| ^ (2 : ℝ)) (expLinearCombMeasure a) :=
        integrable_abs_rpow_of_isLogConcave aemeasurable_id
          (by simpa using (exists_continuous_pdf_expLinearCombMeasure ha_ne hsum).2)
          (by simpa using hmean0) (by norm_num : (-1 : ℝ) < 2)
      refine hm2.congr (.of_forall fun x ↦ ?_)
      simp only [Real.rpow_two, sq_abs]
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    exact h2
  rw [variance_eq_sub hint_id2] at hvar
  have hid_eq : ∫ x, (id x) ∂expLinearCombMeasure a = 0 := hmean0
  have hid2_eq : ∫ x, (id ^ 2) x ∂expLinearCombMeasure a =
      ∫ x, x ^ 2 * expLinearCombPDF a x := by
    rw [hp_eq, integral_withDensity_ofReal
      (continuous_expLinearCombPDF a).measurable.aemeasurable
      (.of_forall (expLinearCombPDF_nonneg a))]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  rw [hid_eq, hid2_eq, zero_pow two_ne_zero, sub_zero] at hvar
  exact hvar

/-- Negative-moment bound (`simplex-slicing.tex`, lines 206–210) specialized to weighted sums
`∑ a_j E_j` with `‖a‖ = 1` and `∑ a_j = 0`: for every `-1 < p < 0`,
`∫ |x|^p d(expLinearCombMeasure a) ≤ 2 ^ (-p / 2) * Real.Gamma (p + 1)`. -/
theorem expLinearCombMeasure_negative_moment_le {n : ℕ}
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha_norm : ‖a‖ = 1) (hsum : ∑ j, a j = 0)
    {p : ℝ} (hp : p ∈ Ioo (-1 : ℝ) 0) :
    ∫ x, |x| ^ p ∂expLinearCombMeasure a ≤ (2 : ℝ) ^ (-p / 2) * Real.Gamma (p + 1) := by
  have ha_ne : a ≠ 0 := by intro h; simp [h] at ha_norm
  have hcent := isCenteredDensity_expLinearCombPDF ha_ne hsum
  have hlc := isLogConcaveDensity_expLinearCombPDF ha_ne hsum
  have hvar := second_moment_expLinearCombPDF_eq_one ha_norm hsum
  have hbound := negative_moment_le_of_centered_logConcave_unit_var hcent hlc hvar hp
  have heq : ∫ x, |x| ^ p ∂expLinearCombMeasure a = ∫ x, |x| ^ p * expLinearCombPDF a x := by
    rw [expLinearCombPDF_eq_withDensity ha_ne hsum,
      integral_withDensity_ofReal (continuous_expLinearCombPDF a).measurable.aemeasurable
        (.of_forall (expLinearCombPDF_nonneg a))]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  rwa [heq]

/-- Webb's inequality in density form `\eqref{eq:Webb}` (`simplex-slicing.tex`, line 158):
for every unit vector `a ∈ ℝ^{n+1}` satisfying `∑ a_j = 0`, `expLinearCombPDF a 0 ≤ 1 / √2`. -/
theorem webb_expLinearCombPDF_zero_le {n : ℕ}
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha_norm : ‖a‖ = 1) (hsum : ∑ j, a j = 0) :
    expLinearCombPDF a 0 ≤ 1 / Real.sqrt 2 := by
  have ha_ne : a ≠ 0 := by intro h; simp [h] at ha_norm
  have hcent := isCenteredDensity_expLinearCombPDF ha_ne hsum
  have hlc := isLogConcaveDensity_expLinearCombPDF ha_ne hsum
  have hvar := second_moment_expLinearCombPDF_eq_one ha_norm hsum
  have h0 : openSupportDensity (expLinearCombPDF a) 0 = expLinearCombPDF a 0 :=
    openSupportDensity_zero_eq hcent hlc
  rw [← h0]
  exact origin_density_le_inv_sqrt_two hcent hlc hvar

/-- Webb's negative-moment limit identity (`simplex-slicing.tex`, lines 162–170):
`lim_{p → -1⁺} ((1 + p) / 2) * ∫ |x|^p d(expLinearCombMeasure a) = expLinearCombPDF a 0`. -/
theorem webb_negative_moment_limit {n : ℕ}
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha_ne : a ≠ 0) (hsum : ∑ j, a j = 0) :
    Tendsto (fun p : ℝ ↦ (1 + p) / 2 * ∫ x, |x| ^ p ∂expLinearCombMeasure a)
      (𝓝[>] (-1)) (𝓝 (expLinearCombPDF a 0)) := by
  have hlc := isLogConcaveDensity_expLinearCombPDF ha_ne hsum
  have hcont : ContinuousAt (expLinearCombPDF a) 0 := (continuous_expLinearCombPDF a).continuousAt
  have ht := tendsto_negative_moment_at_zero_of_continuous_density
    hlc.isProbabilityDensity.integrable hcont
  refine ht.congr fun p ↦ ?_
  have heq : ∫ x, |x| ^ p ∂expLinearCombMeasure a = ∫ x, |x| ^ p * expLinearCombPDF a x := by
    rw [expLinearCombPDF_eq_withDensity ha_ne hsum,
      integral_withDensity_ofReal (continuous_expLinearCombPDF a).measurable.aemeasurable
        (.of_forall (expLinearCombPDF_nonneg a))]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  rw [heq]

/-- Webb's inequality in limit form `\eqref{eq:Webb-lim}` (`simplex-slicing.tex`, line 169):
for every unit vector `a ∈ ℝ^{n+1}` with `∑ a_j = 0`, the negative-moment limit
`lim_{p → -1⁺} ((1 + p) / 2) * ∫ |x|^p d(expLinearCombMeasure a)` exists and is `≤ 1 / √2`. -/
theorem webb_negative_moment_limit_le {n : ℕ}
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha_norm : ‖a‖ = 1) (hsum : ∑ j, a j = 0) :
    ∃ L : ℝ,
      Tendsto (fun p : ℝ ↦ (1 + p) / 2 * ∫ x, |x| ^ p ∂expLinearCombMeasure a)
        (𝓝[>] (-1)) (𝓝 L) ∧ L ≤ 1 / Real.sqrt 2 := by
  have ha_ne : a ≠ 0 := by intro h; simp [h] at ha_norm
  exact ⟨expLinearCombPDF a 0, webb_negative_moment_limit ha_ne hsum,
    webb_expLinearCombPDF_zero_le ha_norm hsum⟩

/-! ### Section 2: Extremal Vectors `(e_j - e_k) / √2` (`j ≠ k`) -/

private lemma norm_single_sub_single_smul_inv_sqrt_two {n : ℕ} {j k : Fin (n + 1)} (hjk : j ≠ k) :
    ‖(Real.sqrt 2)⁻¹ • (EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k (1 : ℝ))‖ =
      1 := by
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq : ‖EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin (n + 1),
        ‖(EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k (1 : ℝ)) i‖ ^ 2 =
          (if i = j then (1 : ℝ) else 0) + (if i = k then (1 : ℝ) else 0) := fun i ↦ by
      simp only [PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply, Real.norm_eq_abs, sq_abs]
      by_cases hij : i = j <;> by_cases hik : i = k
      · exact absurd (hij.symm.trans hik) hjk
      · simp [hij, hjk]
      · simp [hik, hjk.symm]
      · simp [hij, hik]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  have hnorm2 : ‖EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k (1 : ℝ)‖ =
      Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [norm_smul, hnorm2, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos),
    inv_mul_cancel₀ hs_pos.ne']

private lemma sum_single_sub_single_smul_inv_sqrt_two {n : ℕ} (j k : Fin (n + 1)) :
    ∑ i : Fin (n + 1),
      ((Real.sqrt 2)⁻¹ •
        (EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k (1 : ℝ))) i = 0 := by
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, EuclideanSpace.single,
    PiLp.single_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, sub_self, mul_zero]

/-- For `j ≠ k`, the weighted exponential sum `∑ a_i E_i` at
`a = (Real.sqrt 2)⁻¹ • (e_j - e_k)` has exact law `laplaceMeasure 0 (1 / √2)`,
matching `(E₁ - E₂) / √2`. -/
theorem expLinearCombMeasure_single_sub_single {n : ℕ} {j k : Fin (n + 1)} (hjk : j ≠ k) :
    expLinearCombMeasure
        ((Real.sqrt 2)⁻¹ • (EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k (1 : ℝ))) =
      laplaceMeasure 0 (1 / Real.sqrt 2) := by
  let a : EuclideanSpace ℝ (Fin (n + 1)) :=
    (Real.sqrt 2)⁻¹ • (EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k (1 : ℝ))
  have ha_eq : ∀ i : Fin (n + 1),
      a i = (if i = j then (1 / Real.sqrt 2 : ℝ) else if i = k then -(1 / Real.sqrt 2) else 0) :=
    fun i ↦ by
      dsimp only [a]
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, EuclideanSpace.single,
        PiLp.single_apply]
      by_cases hij : i = j <;> by_cases hik : i = k
      · exact absurd (hij.symm.trans hik) hjk
      · simp [hij, hjk, one_div]
      · simp [hik, hjk.symm, one_div]
      · simp [hij, hik]
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure (laplaceMeasure 0 (1 / Real.sqrt 2)) :=
    isProbabilityMeasure_laplaceMeasure (div_pos one_pos (Real.sqrt_pos.mpr zero_lt_two)) 0
  refine Measure.ext_of_charFun (funext fun t : ℝ ↦ ?_)
  have hpi : expLinearCombMeasure a =
      ((Measure.pi fun _ : Fin (n + 1) ↦ expMeasure (1 : ℝ)).map (WithLp.toLp 2)).map
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ⟪x, a⟫) := by
    have hm1 : Measurable (WithLp.toLp 2 : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin (n + 1))) :=
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurable
    have hm2 : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ⟪x, a⟫) :=
      (continuous_id.inner continuous_const).measurable
    rw [expLinearCombMeasure_def, Measure.map_map hm2 hm1]
    simp [Function.comp_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hcf_map : charFun (expLinearCombMeasure a) t =
      charFun ((Measure.pi fun _ : Fin (n + 1) ↦ expMeasure (1 : ℝ)).map (WithLp.toLp 2))
        (t • a) := by
    rw [hpi, charFun_apply_real]
    have hmap : ∫ y : ℝ, Complex.exp ((t : ℂ) * y * Complex.I) ∂
        (((Measure.pi fun _ : Fin (n + 1) ↦ expMeasure (1 : ℝ)).map (WithLp.toLp 2)).map
          fun x ↦ ⟪x, a⟫) =
        ∫ x : EuclideanSpace ℝ (Fin (n + 1)),
          Complex.exp ((t : ℂ) * ⟪x, a⟫ * Complex.I) ∂
            ((Measure.pi fun _ : Fin (n + 1) ↦ expMeasure (1 : ℝ)).map (WithLp.toLp 2)) :=
      integral_map ((continuous_id.inner continuous_const).measurable.aemeasurable)
        (by fun_prop)
    rw [hmap, charFun_apply]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [inner_smul_right, mul_comm]
  have hcf_pi := charFun_pi (μ := fun _ : Fin (n + 1) ↦ expMeasure (1 : ℝ)) (t • a)
  rw [hcf_map, hcf_pi]
  have hterm : ∀ i : Fin (n + 1),
      charFun (expMeasure (1 : ℝ)) ((t • a) i) =
        if i = j then (1 : ℂ) / (1 - Complex.I * ((t / Real.sqrt 2 : ℝ) : ℂ))
        else if i = k then (1 : ℂ) / (1 + Complex.I * ((t / Real.sqrt 2 : ℝ) : ℂ))
        else 1 := fun i ↦ by
    rw [charFun_expMeasure one_pos, PiLp.smul_apply, smul_eq_mul, ha_eq i]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, Complex.ofReal_one]
      congr 2
      push_cast
      ring
    · by_cases hik : i = k
      · simp only [hik, hjk.symm, ↓reduceIte, Complex.ofReal_one]
        congr 2
        push_cast
        ring
      · simp [hij, hik]
  simp_rw [hterm]
  have hprod : (∏ i : Fin (n + 1),
      (if i = j then (1 : ℂ) / (1 - Complex.I * ((t / Real.sqrt 2 : ℝ) : ℂ))
        else if i = k then (1 : ℂ) / (1 + Complex.I * ((t / Real.sqrt 2 : ℝ) : ℂ))
        else 1)) =
      ((1 : ℂ) / (1 - Complex.I * ((t / Real.sqrt 2 : ℝ) : ℂ))) *
        ((1 : ℂ) / (1 + Complex.I * ((t / Real.sqrt 2 : ℝ) : ℂ))) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase j) _ hk_mem]
    simp only [hjk.symm, ↓reduceIte]
    have hrest : (∏ i ∈ (Finset.univ.erase j).erase k,
        (if i = j then (1 : ℂ) / (1 - Complex.I * ((t / Real.sqrt 2 : ℝ) : ℂ))
          else if i = k then (1 : ℂ) / (1 + Complex.I * ((t / Real.sqrt 2 : ℝ) : ℂ))
          else 1)) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hi1 : i ≠ k := (Finset.mem_erase.mp hi).1
      have hi2 : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [hi1, hi2]
    rw [hrest, mul_one]
  rw [hprod, charFun_laplaceMeasure (div_pos one_pos (Real.sqrt_pos.mpr zero_lt_two)) 0 t]
  have hdenom : (1 - Complex.I * ((t / Real.sqrt 2 : ℝ) : ℂ)) *
      (1 + Complex.I * ((t / Real.sqrt 2 : ℝ) : ℂ)) =
      ((1 : ℂ) + ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 * (t : ℂ) ^ 2) := by
    push_cast
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
    calc (1 - Complex.I * ((t : ℂ) / Real.sqrt 2)) * (1 + Complex.I * ((t : ℂ) / Real.sqrt 2))
        = 1 - Complex.I ^ 2 * ((t : ℂ) ^ 2 / (Real.sqrt 2 : ℂ) ^ 2) := by ring
      _ = 1 + (t : ℂ) ^ 2 / 2 := by rw [Complex.I_sq, hsq2]; ring
      _ = 1 + ((1 / (Real.sqrt 2 : ℂ)) ^ 2 * (t : ℂ) ^ 2) := by
          rw [div_pow, one_pow, hsq2]; ring
  rw [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_div, one_div, ← mul_inv,
    hdenom, ← one_div]

/-- At any extremizer `a = (Real.sqrt 2)⁻¹ • (e_j - e_k)` (`j ≠ k`),
`expLinearCombPDF a 0 = 1 / √2`. -/
theorem expLinearCombPDF_single_sub_single_zero {n : ℕ} {j k : Fin (n + 1)} (hjk : j ≠ k) :
    expLinearCombPDF
        ((Real.sqrt 2)⁻¹ • (EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k (1 : ℝ))) 0 =
      1 / Real.sqrt 2 := by
  let a : EuclideanSpace ℝ (Fin (n + 1)) :=
    (Real.sqrt 2)⁻¹ • (EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k (1 : ℝ))
  have ha_norm := norm_single_sub_single_smul_inv_sqrt_two hjk
  have ha_ne : a ≠ 0 := by
    intro h
    have h0 : ‖a‖ = 0 := by rw [h, norm_zero]
    exact zero_ne_one (h0.symm.trans ha_norm)
  have hsum := sum_single_sub_single_smul_inv_sqrt_two (n := n) j k
  have hlap : expLinearCombMeasure a = laplaceMeasure 0 (1 / Real.sqrt 2) :=
    expLinearCombMeasure_single_sub_single hjk
  have hb_pos : 0 < (1 / Real.sqrt 2 : ℝ) := div_pos one_pos (Real.sqrt_pos.mpr zero_lt_two)
  have hcont_lap : Continuous (laplacePDFReal 0 (1 / Real.sqrt 2)) := by
    have hfn : laplacePDFReal 0 (1 / Real.sqrt 2) =
        fun x : ℝ ↦ (2 * (1 / Real.sqrt 2))⁻¹ * Real.exp (-|x - 0| / (1 / Real.sqrt 2)) := by
      ext x; exact laplacePDFReal_of_pos hb_pos 0 x
    rw [hfn]
    fun_prop
  have hnn_lap : ∀ x : ℝ, 0 ≤ laplacePDFReal 0 (1 / Real.sqrt 2) x :=
    fun x ↦ laplacePDFReal_nonneg 0 (1 / Real.sqrt 2) x
  have hdens_lap : expLinearCombMeasure a =
      volume.withDensity fun x ↦ ENNReal.ofReal (laplacePDFReal 0 (1 / Real.sqrt 2) x) := by
    rw [hlap, laplaceMeasure_eq_withDensity]
    congr 1
    ext x
    exact laplacePDF_eq_ofReal 0 (1 / Real.sqrt 2) x
  have hpdf_eq := expLinearCombPDF_unique_of_continuous ha_ne hsum hcont_lap hnn_lap hdens_lap
  rw [hpdf_eq, laplacePDFReal_of_pos hb_pos]
  have hs_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  simp only [sub_zero, abs_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
  field_simp [hs_ne]
  rw [Real.sq_sqrt zero_le_two]

/-- Equality in `\eqref{eq:Webb-lim}`: at `a = (Real.sqrt 2)⁻¹ • (e_j - e_k)` (`j ≠ k`),
`lim_{p → -1⁺} ((1 + p) / 2) * ∫ |x|^p d(expLinearCombMeasure a) = 1 / √2`. -/
theorem webb_negative_moment_limit_extremizer {n : ℕ} {j k : Fin (n + 1)} (hjk : j ≠ k) :
    Tendsto
      (fun p : ℝ ↦ (1 + p) / 2 * ∫ x, |x| ^ p ∂expLinearCombMeasure
        ((Real.sqrt 2)⁻¹ • (EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k (1 : ℝ))))
      (𝓝[>] (-1)) (𝓝 (1 / Real.sqrt 2)) := by
  have ha_norm := norm_single_sub_single_smul_inv_sqrt_two hjk
  have ha_ne :
      ((Real.sqrt 2)⁻¹ • (EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k (1 : ℝ))) ≠
        0 := by
    intro h
    have h0 : ‖(Real.sqrt 2)⁻¹ •
        (EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k (1 : ℝ))‖ = 0 := by
      rw [h, norm_zero]
    exact zero_ne_one (h0.symm.trans ha_norm)
  have hsum := sum_single_sub_single_smul_inv_sqrt_two (n := n) j k
  rw [← expLinearCombPDF_single_sub_single_zero hjk]
  exact webb_negative_moment_limit ha_ne hsum

/-! ### Section 3: Maximal Central Simplex Slice Volume (`simplex-slicing.tex`, lines 148–151) -/

/-- Webb's maximal central section theorem for the regular `n`-simplex (`1 ≤ n`):
`(μHE[n - 1] (regularSimplex n ∩ centralHyperplane n a)).toReal ≤`
`Real.sqrt (n + 1) / (Real.sqrt 2 * (n - 1).factorial)` for every unit vector `a`
with `∑ a_j = 0`. -/
theorem max_simplex_central_slice_volume {n : ℕ} (hn : 1 ≤ n)
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha_norm : ‖a‖ = 1) (hsum : ∑ j, a j = 0) :
    (μHE[n - 1] (regularSimplex n ∩ centralHyperplane n a)).toReal ≤
      Real.sqrt (n + 1) / (Real.sqrt 2 * (n - 1).factorial) := by
  rw [simplex_central_slice_volume hn ha_norm hsum]
  have hfac_pos : (0 : ℝ) < (n - 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcoeff_nn : 0 ≤ Real.sqrt (n + 1) / (n - 1).factorial :=
    div_nonneg (Real.sqrt_nonneg _) hfac_pos.le
  calc Real.sqrt (n + 1) / (n - 1).factorial * expLinearCombPDF a 0
      ≤ Real.sqrt (n + 1) / (n - 1).factorial * (1 / Real.sqrt 2) :=
        mul_le_mul_of_nonneg_left (webb_expLinearCombPDF_zero_le ha_norm hsum) hcoeff_nn
    _ = Real.sqrt (n + 1) / (Real.sqrt 2 * (n - 1).factorial) := by ring

/-- Exact attainment of the maximal central slice volume at
`a = (Real.sqrt 2)⁻¹ • (e_j - e_k)` (`j ≠ k`):
`(μHE[n - 1] (regularSimplex n ∩ centralHyperplane n a)).toReal =`
`Real.sqrt (n + 1) / (Real.sqrt 2 * (n - 1).factorial)`. -/
theorem max_simplex_central_slice_volume_eq {n : ℕ} (hn : 1 ≤ n)
    {j k : Fin (n + 1)} (hjk : j ≠ k) :
    (μHE[n - 1] (regularSimplex n ∩ centralHyperplane n
        ((Real.sqrt 2)⁻¹ •
          (EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k (1 : ℝ))))).toReal =
      Real.sqrt (n + 1) / (Real.sqrt 2 * (n - 1).factorial) := by
  rw [simplex_central_slice_volume hn (norm_single_sub_single_smul_inv_sqrt_two hjk)
    (sum_single_sub_single_smul_inv_sqrt_two j k), expLinearCombPDF_single_sub_single_zero hjk]
  ring

/-! ### Section 4: Source Erratum Counterexample (`simplex-slicing.tex`, line 160) -/

/-- Counterexample for `simplex-slicing.tex`, line 160 (`arXiv:2505.00944`), which states
`"with equality attained if and only if a = (e_j ± e_k) / √2, for some j ≠ k"`:
for any `n ≥ 1` and distinct indices `j ≠ k`, choosing the `+`-sign vector
`a = (Real.sqrt 2)⁻¹ • (e_j + e_k)` yields a unit vector (`‖a‖ = 1`) that fails the centering
constraint `∑ a_i = 0` (`∑ a_i = √2 ≠ 0`), satisfies
`expLinearCombMeasure a = volume.withDensity (fun x ↦ ENNReal.ofReal (expLinearCombPDF a x))`
with genuine continuous probability density `expLinearCombPDF a`, is supported on `(0, ∞)`
(`expLinearCombMeasure a (Iic 0) = 0`), and therefore has true continuous density value
`expLinearCombPDF a 0 = 0 < 1 / √2` (and mean `∫ x d(expLinearCombMeasure a) = √2 ≠ 0`). -/
theorem webb_plus_sign_counterexample {n : ℕ} {j k : Fin (n + 1)} (hjk : j ≠ k) :
    let a : EuclideanSpace ℝ (Fin (n + 1)) :=
      (Real.sqrt 2)⁻¹ • (EuclideanSpace.single j (1 : ℝ) + EuclideanSpace.single k (1 : ℝ))
    ‖a‖ = 1 ∧ ∑ i, a i = Real.sqrt 2 ∧ ∑ i, a i ≠ 0 ∧
      ∫ x, x ∂expLinearCombMeasure a = Real.sqrt 2 ∧
      expLinearCombMeasure a =
        volume.withDensity (fun x ↦ ENNReal.ofReal (expLinearCombPDF a x)) ∧
      expLinearCombMeasure a (Iic 0) = 0 ∧
      expLinearCombPDF a 0 = 0 ∧
      expLinearCombPDF a 0 < 1 / Real.sqrt 2 := by
  intro a
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have ha_norm : ‖a‖ = 1 := by
    have hsq : ‖EuclideanSpace.single j (1 : ℝ) + EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin (n + 1),
          ‖(EuclideanSpace.single j (1 : ℝ) + EuclideanSpace.single k (1 : ℝ)) i‖ ^ 2 =
            (if i = j then (1 : ℝ) else 0) + (if i = k then (1 : ℝ) else 0) := fun i ↦ by
        simp only [PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply, Real.norm_eq_abs,
          sq_abs]
        by_cases hij : i = j <;> by_cases hik : i = k
        · exact absurd (hij.symm.trans hik) hjk
        · simp [hij, hjk]
        · simp [hik, hjk.symm]
        · simp [hij, hik]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num
    have hnorm2 : ‖EuclideanSpace.single j (1 : ℝ) + EuclideanSpace.single k (1 : ℝ)‖ =
        Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    dsimp only [a]
    rw [norm_smul, hnorm2, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos),
      inv_mul_cancel₀ hs_pos.ne']
  have ha_j : a j = (Real.sqrt 2)⁻¹ := by
    dsimp only [a]
    simp [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, EuclideanSpace.single, hjk]
  have ha_k : a k = (Real.sqrt 2)⁻¹ := by
    dsimp only [a]
    simp [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, EuclideanSpace.single, hjk.symm]
  have ha_nonneg : ∀ i : Fin (n + 1), 0 ≤ a i := fun i ↦ by
    dsimp only [a]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply]
    refine mul_nonneg (inv_nonneg.mpr hs_pos.le) (add_nonneg ?_ ?_) <;> split_ifs <;> norm_num
  have htwo : ∃ i₁ i₂ : Fin (n + 1), i₁ ≠ i₂ ∧ a i₁ ≠ 0 ∧ a i₂ ≠ 0 :=
    ⟨j, k, hjk, by rw [ha_j]; exact inv_ne_zero hs_pos.ne',
      by rw [ha_k]; exact inv_ne_zero hs_pos.ne'⟩
  have hdens : expLinearCombMeasure a =
      volume.withDensity (fun x ↦ ENNReal.ofReal (expLinearCombPDF a x)) :=
    expLinearCombPDF_eq_withDensity_of_two_nonzero htwo
  have hsum : ∑ i, a i = Real.sqrt 2 := by
    dsimp only [a]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    have hinv : (Real.sqrt 2)⁻¹ * (1 + 1) = Real.sqrt 2 := by
      field_simp [hs_pos.ne']
      rw [Real.sq_sqrt zero_le_two]
      norm_num
    exact hinv
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let P := Measure.pi fun _ : Fin (n + 1) ↦ expMeasure (1 : ℝ)
  have hlin_meas : Measurable (fun ω : Fin (n + 1) → ℝ ↦ ∑ i : Fin (n + 1), a i * ω i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  have hmean : ∫ x, x ∂expLinearCombMeasure a = Real.sqrt 2 := by
    have hid1 : Integrable (fun x : ℝ ↦ x) (expMeasure (1 : ℝ)) := by
      simpa only [pow_one] using integrable_pow_expMeasure one_pos 1
    have hcoord_int : ∀ i : Fin (n + 1), Integrable (fun ω : Fin (n + 1) → ℝ ↦ a i * ω i) P := by
      intro i
      have hpres := MeasureTheory.measurePreserving_eval
        (fun _ : Fin (n + 1) ↦ expMeasure (1 : ℝ)) i
      exact (hpres.integrable_comp_of_integrable hid1).const_mul (a i)
    have hmap_int : ∫ y, y ∂(P.map fun ω : Fin (n + 1) → ℝ ↦ ∑ i, a i * ω i) =
        ∫ ω, ∑ i, a i * ω i ∂P :=
      integral_map hlin_meas.aemeasurable aestronglyMeasurable_id
    rw [expLinearCombMeasure_def, hmap_int,
      integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i]
    have hterm : ∀ i : Fin (n + 1), ∫ ω, a i * ω i ∂P = a i := fun i ↦ by
      have hpres := MeasureTheory.measurePreserving_eval
        (fun _ : Fin (n + 1) ↦ expMeasure (1 : ℝ)) i
      rw [integral_const_mul]
      have heval : ∫ ω, ω i ∂P = ∫ x, x ∂expMeasure (1 : ℝ) := by
        have hm := integral_map (μ := P) (φ := Function.eval i)
          (measurable_pi_apply i).aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
        rw [hpres.map_eq] at hm
        exact hm.symm
      rw [heval, integral_id_expMeasure one_pos, inv_one, mul_one]
    simp_rw [hterm]
    exact hsum
  have hIic0 : expLinearCombMeasure a (Iic 0) = 0 := by
    have hae_pos_exp : ∀ᵐ x : ℝ ∂expMeasure (1 : ℝ), 0 < x := by
      have hset : {x : ℝ | ¬ 0 < x} = Iic 0 := by ext x; simp
      rw [expMeasure_eq_withDensity, ae_iff, hset,
        withDensity_apply _ (measurableSet_Iic (a := (0 : ℝ))),
        lintegral_exponentialPDF_eq_antiDeriv one_pos 0]
      simp
    have hall_pos : ∀ᵐ ω : Fin (n + 1) → ℝ ∂P, ∀ i : Fin (n + 1), 0 < ω i := by
      rw [ae_all_iff]
      intro i
      exact (MeasureTheory.measurePreserving_eval
        (fun _ : Fin (n + 1) ↦ expMeasure (1 : ℝ)) i).quasiMeasurePreserving.ae hae_pos_exp
    have hsum_pos : ∀ᵐ ω : Fin (n + 1) → ℝ ∂P, 0 < ∑ i : Fin (n + 1), a i * ω i := by
      filter_upwards [hall_pos] with ω hω
      have hj_pos : 0 < a j * ω j := by
        rw [ha_j]; exact mul_pos (inv_pos.mpr hs_pos) (hω j)
      exact lt_of_lt_of_le hj_pos (Finset.single_le_sum
        (fun i _ ↦ mul_nonneg (ha_nonneg i) (hω i).le) (Finset.mem_univ j))
    rw [expLinearCombMeasure_def, Measure.map_apply hlin_meas measurableSet_Iic]
    have hpre : ((fun ω : Fin (n + 1) → ℝ ↦ ∑ i, a i * ω i) ⁻¹' Iic 0) =
        {ω : Fin (n + 1) → ℝ | ¬ 0 < ∑ i, a i * ω i} := by ext ω; simp
    rw [hpre]
    exact ae_iff.mp hsum_pos
  have hpdf0 : expLinearCombPDF a 0 = 0 := by
    have hIio0 : expLinearCombMeasure a (Iio 0) = 0 :=
      measure_mono_null Iio_subset_Iic_self hIic0
    have hl0 : ∫⁻ x in Iio (0 : ℝ), ENNReal.ofReal (expLinearCombPDF a x) = 0 := by
      rw [← withDensity_apply _ measurableSet_Iio, ← hdens]
      exact hIio0
    have hae_enn := (lintegral_eq_zero_iff
      (continuous_expLinearCombPDF a).measurable.ennreal_ofReal).mp hl0
    have hae_real : expLinearCombPDF a =ᵐ[volume.restrict (Iio 0)] (fun _ : ℝ ↦ (0 : ℝ)) :=
      hae_enn.mono fun x hx ↦
        (ENNReal.ofReal_eq_zero.mp hx).antisymm (expLinearCombPDF_nonneg a x)
    have hzero_Iio : EqOn (expLinearCombPDF a) (fun _ : ℝ ↦ (0 : ℝ)) (Iio 0) :=
      Measure.eqOn_open_of_ae_eq hae_real isOpen_Iio
        (continuous_expLinearCombPDF a).continuousOn continuousOn_const
    have hseq : Tendsto (fun m : ℕ ↦ -(((m : ℝ) + 1)⁻¹)) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)).neg
    have hlim := ((continuous_expLinearCombPDF a).tendsto 0).comp hseq
    have hcomp0 : (expLinearCombPDF a ∘ fun m : ℕ ↦ -(((m : ℝ) + 1)⁻¹)) = fun _ ↦ 0 := by
      ext m
      exact hzero_Iio (neg_neg_of_pos (inv_pos.mpr (by positivity)))
    rw [hcomp0] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  exact ⟨ha_norm, hsum, by rw [hsum]; exact hs_pos.ne', hmean, hdens, hIic0, hpdf0,
    by rw [hpdf0]; exact div_pos one_pos hs_pos⟩

end Papers.arxiv_2505_00944
