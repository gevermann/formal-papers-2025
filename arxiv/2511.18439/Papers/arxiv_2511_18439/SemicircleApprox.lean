module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debapratim Banerjee and Debabrata Jana, "Overlap distribution of spherical spin glass models with
general eigenvalue distribution of the interaction matrix", arXiv:2511.18439 (source dated
2025-11-23; September 2025 manuscript), https://arxiv.org/abs/2511.18439. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_18439.Model
public import TauCeti.Probability.Distributions.Semicircle.InverseMoment

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Semicircle Stieltjes Transform, Quantile Quadrature, and Simplex Variational Limit

This module proves the semicircular Stieltjes transform, logarithmic potential, $K$-quantile
Riemann–Stieltjes sandwich bounds, and high-temperature simplex variational limit used in Section 4
(`(iii) Optimization`, lines 288–301) and Appendix A (`\label{lem:open}`, lines 443–477) of
Banerjee and Jana (`arXiv:2511.18439`).

## Main declarations

- `Papers.arxiv_2511_18439.integral_inv_sub_semicircleLaw`,
  `Papers.arxiv_2511_18439.integral_inv_spike_sub_semicircleLaw`:
  exact real Stieltjes transform $\int_{-2}^2 (z - x)^{-1}\,d\mu_{\mathrm{sc}}(x) =
  (z - \sqrt{z^2 - 4}) / 2$ for $z > 2$ and $-S_{\mu_{\mathrm{sc}}}(J + J^{-1}) = J^{-1}$ for
  $J > 1$.
- `Papers.arxiv_2511_18439.integral_log_semicircleLaw`:
  exact logarithmic potential $\int_{-2}^2 \log(1 + u^2 - u x)\,d\mu_{\mathrm{sc}}(x) = u^2 / 2$
  for $0 \le u < 1$.
- `Papers.arxiv_2511_18439.semicircleQuantileGrid_sandwich_of_monotone`:
  telescoping $O(1 / K)$ quadrature sandwich for any monotone function on $[-2, 2]$ over an
  `IsSemicircleQuantileGrid K lamTilde`.
- `Papers.arxiv_2511_18439.simplexSliceObj`,
  `Papers.arxiv_2511_18439.simplexSliceObj_eq_gibbs`,
  `Papers.arxiv_2511_18439.simplexSliceObj_le_highTemp_bound`,
  `Papers.arxiv_2511_18439.exists_simplexSliceObj_ge_highTemp_bound`:
  discrete high-temperature simplex optimization $\frac{u}{2}\sum_i \tilde{\lambda}_i v_i +
  \frac{1}{2}\log K + \frac{1}{2K}\sum_i \log v_i = \frac{u^2}{4} + O(1/K)$ for $0 \le u < 1$.

## Source correspondence

`maintex.tex` (`arXiv:2511.18439`):
- Section 4 (`(iii) Optimization`, lines 288–301):
  `integral_inv_spike_sub_semicircleLaw`, `integral_log_semicircleLaw`,
  `semicircleQuantileGrid_sandwich_of_monotone`, `simplexSliceObj_le_highTemp_bound`,
  `exists_simplexSliceObj_ge_highTemp_bound`.
- Appendix A (`\label{eq:tildef}`, lines 443–477):
  `simplexSliceObj`, `simplexSliceObj_eq_gibbs`, `simplexSliceObj_le_highTemp_bound`,
  `exists_simplexSliceObj_ge_highTemp_bound`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2511_18439

/-! ### 1. Exact Semicircular Stieltjes Transform and Logarithmic Potential -/

section SemicircleIntegrals

/-- Real Stieltjes transform of `semicircleLaw` at `z > 2`:
`∫ x, (z - x)⁻¹ ∂semicircleLaw = (z - √(z ^ 2 - 4)) / 2`. -/
theorem integral_inv_sub_semicircleLaw {z : ℝ} (hz : 2 < z) :
    ∫ x, (z - x)⁻¹ ∂semicircleLaw = (z - Real.sqrt (z ^ 2 - 4)) / 2 := by
  have hmap : semicircleLaw.map (fun x ↦ z - x) = semicircleReal z 1 := by
    rw [semicircleLaw_def, show (fun x : ℝ ↦ z - x) = fun x ↦ z + (-1) * x by ext; ring,
      map_affine_semicircleReal]
    simp
  have hmeas : Measurable (fun x : ℝ ↦ (x : ℝ)⁻¹) := measurable_inv
  have haff : Measurable (fun x : ℝ ↦ z - x) := measurable_const.sub measurable_id
  have hlaw : semicircleLaw = (semicircleReal z 1).map (fun x ↦ z - x) := by
    rw [← hmap, Measure.map_map haff haff]
    have hid : (fun x : ℝ ↦ z - x) ∘ (fun x : ℝ ↦ z - x) = id := by ext; simp
    rw [hid, Measure.map_id]
  rw [hlaw, integral_map haff.aemeasurable (by fun_prop)]
  simp only [sub_sub_cancel]
  rw [integral_inv_semicircleReal zero_lt_one (by simpa using hz.le)]
  norm_num

/-- At `z = J + J⁻¹` (`1 < J`), the real Stieltjes transform of `semicircleLaw` equals `J⁻¹`
(`-S_{μ_{sc}}(J + 1/J) = 1/J`). -/
theorem integral_inv_spike_sub_semicircleLaw {J : ℝ} (hJ : 1 < J) :
    ∫ x, ((J + J⁻¹) - x)⁻¹ ∂semicircleLaw = J⁻¹ := by
  have hJ0 : 0 < J := zero_lt_one.trans hJ
  have hz : 2 < J + J⁻¹ := by
    have hsq : 0 < (J - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hJ)
    have hdiv : 0 < (J - 1) ^ 2 / J := div_pos hsq hJ0
    have hid : J + J⁻¹ - 2 = (J - 1) ^ 2 / J := by field_simp [hJ0.ne']; ring
    linarith
  rw [integral_inv_sub_semicircleLaw hz]
  have hsub : (J + J⁻¹) ^ 2 - 4 = (J - J⁻¹) ^ 2 := by
    field_simp [hJ0.ne']
    ring
  have hdiff_pos : 0 < J - J⁻¹ := by
    have : J⁻¹ < 1 := inv_lt_one_of_one_lt₀ hJ
    linarith
  rw [hsub, Real.sqrt_sq hdiff_pos.le]
  ring

private theorem one_add_sq_sub_mul_pos {u x : ℝ} (hu_lo : -1 < u) (hu_hi : u < 1)
    (hx : x ∈ Set.Icc (-2 : ℝ) 2) : 0 < 1 + u ^ 2 - u * x := by
  by_cases hu0 : 0 ≤ u
  · have h1 : 0 < (1 - u) ^ 2 := sq_pos_of_pos (sub_pos.mpr hu_hi)
    have hux : u * x ≤ u * 2 := mul_le_mul_of_nonneg_left hx.2 hu0
    nlinarith
  · push Not at hu0
    have h1 : 0 < (1 + u) ^ 2 := sq_pos_of_pos (by linarith)
    have hux : u * x ≤ u * (-2) := mul_le_mul_of_nonpos_left hx.1 hu0.le
    have hsq : (1 + u) ^ 2 = 1 + u ^ 2 + 2 * u := by ring
    linarith

private theorem integral_sub_div_semicircleLaw {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ∫ x, (2 * u - x) / (1 + u ^ 2 - u * x) ∂semicircleLaw = u := by
  have hae : ∀ᵐ x ∂semicircleLaw, x ∈ Set.Icc (-2 : ℝ) 2 := by
    rw [semicircleLaw_def]
    simpa using ae_mem_Icc_semicircleReal 0 1
  by_cases hz : u = 0
  · subst hz
    simp only [mul_zero, zero_sub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, zero_mul, sub_zero, div_one]
    rw [integral_neg, semicircleLaw_def, integral_id_semicircleReal 0 1, neg_zero]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hz)
    have hu_lo : -1 < u := by linarith
    have h1_lt : 1 < u⁻¹ := (one_lt_inv₀ hu_pos).mpr hu1
    have hst := integral_inv_spike_sub_semicircleLaw h1_lt
    rw [inv_inv] at hst
    have hint1 : Integrable (fun _ : ℝ ↦ u⁻¹) semicircleLaw := integrable_const _
    have hint2 : Integrable (fun x : ℝ ↦ ((u⁻¹ + u) - x)⁻¹) semicircleLaw := by
      refine Integrable.mono' (integrable_const ((1 - u) ^ 2)⁻¹)
        (measurable_const.sub measurable_id).inv.aestronglyMeasurable ?_
      filter_upwards [hae] with x hx
      have hpos : 0 < (u⁻¹ + u) - x := by
        have h1 := one_add_sq_sub_mul_pos hu_lo hu1 hx
        have hid : (u⁻¹ + u) - x = (1 + u ^ 2 - u * x) / u := by field_simp [hu_pos.ne']
        rw [hid]
        exact div_pos h1 hu_pos
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
      refine inv_anti₀ (sq_pos_of_pos (sub_pos.mpr hu1)) ?_
      have hux : u * x ≤ 2 * u := by nlinarith [hx.2]
      have hsub1 : (1 - u) ^ 2 ≤ 1 + u ^ 2 - u * x := by nlinarith
      have hle1 : 1 + u ^ 2 - u * x ≤ (1 + u ^ 2 - u * x) / u := by
        rw [le_div_iff₀ hu_pos]
        nlinarith [one_add_sq_sub_mul_pos hu_lo hu1 hx]
      have hid : (u⁻¹ + u) - x = (1 + u ^ 2 - u * x) / u := by field_simp [hu_pos.ne']
      linarith
    have hfun : (fun x : ℝ ↦ (2 * u - x) / (1 + u ^ 2 - u * x)) =ᵐ[semicircleLaw]
        fun x ↦ u⁻¹ + (1 - u⁻¹ ^ 2) * ((u⁻¹ + u) - x)⁻¹ := by
      filter_upwards [hae] with x hx
      have hpos := one_add_sq_sub_mul_pos hu_lo hu1 hx
      have h1 : (u⁻¹ + u) - x = (1 + u ^ 2 - u * x) / u := by field_simp [hu_pos.ne']
      rw [h1, inv_div]
      field_simp [hu_pos.ne', hpos.ne']
      ring
    rw [integral_congr_ae hfun, integral_add hint1 (hint2.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul, hst]
    field_simp [hu_pos.ne']
    ring

/-- Logarithmic potential of `semicircleLaw`: for `0 ≤ u < 1`,
`∫ x, Real.log (1 + u ^ 2 - u * x) ∂semicircleLaw = u ^ 2 / 2`. -/
theorem integral_log_semicircleLaw {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ∫ x, Real.log (1 + u ^ 2 - u * x) ∂semicircleLaw = u ^ 2 / 2 := by
  let r : ℝ := (u + 1) / 2
  have hur : u < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hr_pos : 0 < r := lt_of_le_of_lt hu0 hur
  let F : ℝ → ℝ := fun t ↦ ∫ x, Real.log (1 + t ^ 2 - t * x) ∂semicircleLaw
  let F' : ℝ → ℝ := fun t ↦ ∫ x, (2 * t - x) / (1 + t ^ 2 - t * x) ∂semicircleLaw
  have hae : ∀ᵐ x ∂semicircleLaw, x ∈ Set.Icc (-2 : ℝ) 2 := by
    rw [semicircleLaw_def]
    simpa using ae_mem_Icc_semicircleReal 0 1
  have hderiv : ∀ t ∈ Set.Ioo (-1 : ℝ) r, HasDerivAt F (F' t) t := by
    intro t ht
    have ht1 : t < 1 := lt_trans ht.2 hr1
    have habs_lt : |t| < 1 := abs_lt.mpr ⟨ht.1, ht1⟩
    let ρ : ℝ := (1 + max |t| r) / 2
    have ht_lt_ρ : |t| < ρ := by
      have : |t| ≤ max |t| r := le_max_left _ _
      dsimp [ρ]; linarith
    have hρ1 : ρ < 1 := by
      have : max |t| r < 1 := max_lt habs_lt hr1
      dsimp [ρ]; linarith
    let ε : ℝ := min (ρ - |t|) (r - t)
    have hε : 0 < ε := lt_min (by linarith) (by linarith [ht.2])
    have hF_meas : ∀ s ∈ Metric.ball t ε,
        AEStronglyMeasurable (fun x ↦ Real.log (1 + s ^ 2 - s * x)) semicircleLaw :=
      fun s _ ↦ (Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable
    have hF_int : Integrable (fun x ↦ Real.log (1 + t ^ 2 - t * x)) semicircleLaw := by
      have hlo : 0 < (1 - |t|) ^ 2 := sq_pos_of_pos (sub_pos.mpr habs_lt)
      have hhi : (1 - |t|) ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
      let B : ℝ := max |Real.log ((1 - |t|) ^ 2)| |Real.log ((1 + |t|) ^ 2)|
      refine Integrable.mono' (integrable_const B) (hF_meas t (Metric.mem_ball_self hε)) ?_
      filter_upwards [hae] with x hx
      have htx_abs : |t * x| ≤ 2 * |t| := by
        calc |t * x| = |t| * |x| := abs_mul t x
          _ ≤ |t| * 2 := mul_le_mul_of_nonneg_left (abs_le.mpr hx) (abs_nonneg t)
          _ = 2 * |t| := by ring
      have h1 : (1 - |t|) ^ 2 ≤ 1 + t ^ 2 - t * x := by
        nlinarith [sq_abs t, (abs_le.mp htx_abs).2]
      have h2 : 1 + t ^ 2 - t * x ≤ (1 + |t|) ^ 2 := by
        nlinarith [sq_abs t, (abs_le.mp htx_abs).1]
      rw [Real.norm_eq_abs, abs_le]
      refine ⟨?_, ?_⟩
      · have hlog := Real.log_le_log hlo h1
        have habs := neg_abs_le (Real.log ((1 - |t|) ^ 2))
        have hmax : |Real.log ((1 - |t|) ^ 2)| ≤ B := le_max_left _ _
        linarith
      · have hlog := Real.log_le_log (lt_of_lt_of_le hlo h1) h2
        have habs := le_abs_self (Real.log ((1 + |t|) ^ 2))
        have hmax : |Real.log ((1 + |t|) ^ 2)| ≤ B := le_max_right _ _
        linarith
    have hF'_meas : AEStronglyMeasurable
        (fun x ↦ (2 * t - x) / (1 + t ^ 2 - t * x)) semicircleLaw :=
      (Measurable.div (by fun_prop) (by fun_prop)).aestronglyMeasurable
    let C : ℝ := 4 / (1 - ρ) ^ 2
    have hbound : ∀ᵐ x ∂semicircleLaw, ∀ s ∈ Metric.ball t ε,
        ‖(2 * s - x) / (1 + s ^ 2 - s * x)‖ ≤ C := by
      filter_upwards [hae] with x hx s hs
      have hs_dist : |s - t| < ε := by simpa [Real.dist_eq] using hs
      have hs_abs_lt : |s| < ρ := by
        have htri : |s| ≤ |t| + |s - t| := by
          calc |s| = |t + (s - t)| := by ring_nf
            _ ≤ |t| + |s - t| := abs_add_le _ _
        linarith [min_le_left (ρ - |t|) (r - t)]
      have hs1 : |s| < 1 := lt_trans hs_abs_lt hρ1
      have hden_pos : 0 < 1 + s ^ 2 - s * x :=
        one_add_sq_sub_mul_pos (abs_lt.mp hs1).1 (abs_lt.mp hs1).2 hx
      have hden_lo : (1 - ρ) ^ 2 ≤ 1 + s ^ 2 - s * x := by
        have h1 : (1 - ρ) ^ 2 ≤ (1 - |s|) ^ 2 := by nlinarith [abs_nonneg s]
        have hsx_abs : |s * x| ≤ 2 * |s| := by
          calc |s * x| = |s| * |x| := abs_mul s x
            _ ≤ |s| * 2 := mul_le_mul_of_nonneg_left (abs_le.mpr hx) (abs_nonneg s)
            _ = 2 * |s| := by ring
        have h2 : (1 - |s|) ^ 2 ≤ 1 + s ^ 2 - s * x := by
          nlinarith [sq_abs s, (abs_le.mp hsx_abs).2]
        linarith
      have hnum_hi : |2 * s - x| ≤ 4 := by
        have hx_abs : |x| ≤ 2 := abs_le.mpr hx
        calc |2 * s - x| ≤ |2 * s| + |x| := abs_sub _ _
          _ = 2 * |s| + |x| := by rw [abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * 1 + 2 := by linarith [hs1.le]
          _ = 4 := by norm_num
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
      exact div_le_div₀ (by norm_num) hnum_hi (sq_pos_of_pos (sub_pos.mpr hρ1)) hden_lo
    have hpt : ∀ᵐ x ∂semicircleLaw, ∀ s ∈ Metric.ball t ε,
        HasDerivAt (fun y ↦ Real.log (1 + y ^ 2 - y * x))
          ((2 * s - x) / (1 + s ^ 2 - s * x)) s := by
      filter_upwards [hae] with x hx s hs
      have hs_dist : |s - t| < ε := by simpa [Real.dist_eq] using hs
      have hs_abs_lt : |s| < ρ := by
        have htri : |s| ≤ |t| + |s - t| := by
          calc |s| = |t + (s - t)| := by ring_nf
            _ ≤ |t| + |s - t| := abs_add_le _ _
        linarith [min_le_left (ρ - |t|) (r - t)]
      have hs1 : |s| < 1 := lt_trans hs_abs_lt hρ1
      have hden_pos := one_add_sq_sub_mul_pos (abs_lt.mp hs1).1 (abs_lt.mp hs1).2 hx
      have hpoly : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2 - y * x) (2 * s - x) s := by
        refine ((((hasDerivAt_id s).pow 2).const_add (1 : ℝ)).sub
          ((hasDerivAt_id s).mul_const x)).congr_deriv ?_
        simp
      refine ((Real.hasDerivAt_log hden_pos.ne').comp s hpoly).congr_deriv ?_
      simp [div_eq_inv_mul]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hε)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds t hε) hF_meas) hF_int hF'_meas
      hbound (integrable_const C) hpt).2
  have hF0 : F 0 = 0 := by
    simp only [F, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_mul,
      sub_zero, Real.log_one, integral_zero]
  have hFTC : ∫ t in (0 : ℝ)..u, t = F u - F 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_)
      ((continuous_id : Continuous fun t : ℝ ↦ t).intervalIntegrable 0 u)
    rw [Set.uIcc_of_le hu0] at ht
    have ht_mem : t ∈ Set.Ioo (-1 : ℝ) r := ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hur⟩
    have hd := hderiv t ht_mem
    have hFeq : F' t = t :=
      integral_sub_div_semicircleLaw ht.1 (lt_of_le_of_lt ht.2 (lt_trans hur hr1))
    rwa [hFeq] at hd
  rw [hF0, sub_zero, integral_id] at hFTC
  linarith

end SemicircleIntegrals

/-! ### 2. Telescoping `O(1/K)` Quadrature Sandwich on Quantile Grids -/

section QuantileQuadrature

private theorem sum_fin_sub_succ {K : ℕ} (g : Fin (K + 1) → ℝ) :
    ∑ i : Fin K, (g i.castSucc - g i.succ) = g 0 - g (Fin.last K) := by
  induction K with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun j : Fin (m + 1) ↦ g j.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at hih
    have hsucc_last : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hih, hsucc_last]
    ring

/-- On any `K`-quantile grid `lamTilde` of `semicircleLaw`, any monotone function `φ : ℝ → ℝ`
satisfies the telescoping quadrature sandwich
`∫ x, φ x ∂semicircleLaw ≤ (1 / K) * ∑ i, φ (lamTilde i.castSucc) ≤
  ∫ x, φ x ∂semicircleLaw + (φ (lamTilde 0) - φ (lamTilde (Fin.last K))) / K`. -/
theorem semicircleQuantileGrid_sandwich_of_monotone {K : ℕ} {lamTilde : Fin (K + 1) → ℝ}
    (hgrid : IsSemicircleQuantileGrid K lamTilde) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    ∫ x, φ x ∂semicircleLaw ≤
        (1 / (K : ℝ)) * ∑ i : Fin K, φ (lamTilde i.castSucc) ∧
      (1 / (K : ℝ)) * ∑ i : Fin K, φ (lamTilde i.castSucc) ≤
        ∫ x, φ x ∂semicircleLaw +
          (φ (lamTilde 0) - φ (lamTilde (Fin.last K))) / (K : ℝ) := by
  obtain ⟨hK, hanti, htop, hbot, hmass⟩ := hgrid
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hint_φ : Integrable φ semicircleLaw := by
    have hae : ∀ᵐ x ∂semicircleLaw, x ∈ Set.Icc (-2 : ℝ) 2 := by
      rw [semicircleLaw_def]
      simpa using ae_mem_Icc_semicircleReal 0 1
    let M : ℝ := max |φ (-2)| |φ 2|
    refine Integrable.mono' (integrable_const M)
      (hφ.measurable.aestronglyMeasurable) ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · have := hφ hx.1
      have := neg_abs_le (φ (-2))
      have : |φ (-2)| ≤ M := le_max_left _ _
      linarith
    · have := hφ hx.2
      have := le_abs_self (φ 2)
      have : |φ 2| ≤ M := le_max_right _ _
      linarith
  have hunion : (⋃ i : Fin K, Set.Ioc (lamTilde i.succ) (lamTilde i.castSucc)) =
      Set.Ioc (-2 : ℝ) (lamTilde 0) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ioc]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hlo, hhi⟩
      have h1 : lamTilde (Fin.last K) ≤ lamTilde i.succ := hanti (Fin.le_last _)
      have h2 : lamTilde i.castSucc ≤ lamTilde 0 := hanti (Fin.zero_le _)
      refine ⟨?_, hhi.trans h2⟩
      calc (-2 : ℝ) = lamTilde (Fin.last K) := hbot.symm
        _ ≤ lamTilde i.succ := h1
        _ < x := hlo
    · rintro ⟨hlo, hhi⟩
      rw [← hbot] at hlo
      have hex : ∃ j : ℕ, ∃ hj : j < K, lamTilde ⟨j + 1, Nat.succ_lt_succ hj⟩ < x := by
        by_contra hall
        push Not at hall
        have hstep : ∀ j : ℕ, ∀ hj : j ≤ K, x ≤ lamTilde ⟨j, Nat.lt_succ_of_le hj⟩ := by
          intro j hj
          induction j with
          | zero => exact hhi
          | succ m ih =>
            have hm : m < K := Nat.lt_of_succ_le hj
            exact hall m hm
        have := hstep K le_rfl
        have hlast_eq : (⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)) = Fin.last K := rfl
        rw [hlast_eq] at this
        linarith
      let S : Finset (Fin K) := Finset.univ.filter (fun i : Fin K ↦ lamTilde i.succ < x)
      have hS : S.Nonempty := by
        obtain ⟨j, hj, hlt⟩ := hex
        exact ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      let i₀ : Fin K := S.min' hS
      have hi₀_mem : lamTilde i₀.succ < x := (Finset.mem_filter.mp (S.min'_mem hS)).2
      refine ⟨i₀, hi₀_mem, ?_⟩
      by_cases hi₀0 : i₀.val = 0
      · have : i₀.castSucc = 0 := Fin.ext hi₀0
        rwa [this]
      · have hp_lt : i₀.val - 1 < K := by omega
        let p : Fin K := ⟨i₀.val - 1, hp_lt⟩
        have hp_succ : p.succ = i₀.castSucc := Fin.ext (by simp [p]; omega)
        rw [← hp_succ]
        by_contra hnot
        push Not at hnot
        have hp_in : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        have hle := S.min'_le p hp_in
        have : p.val < i₀.val := by simp [p]; omega
        exact Nat.not_le_of_gt this hle
  have hdisj : Pairwise fun i j : Fin K ↦
      Disjoint (Set.Ioc (lamTilde i.succ) (lamTilde i.castSucc))
        (Set.Ioc (lamTilde j.succ) (lamTilde j.castSucc)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : i.succ ≤ j.castSucc := Nat.succ_le_of_lt hlt
      linarith [hxi.1, hxj.2, hanti this]
    · have : j.succ ≤ i.castSucc := Nat.succ_le_of_lt hgt
      linarith [hxj.1, hxi.2, hanti this]
  have hmeas_one : semicircleLaw (Set.Ioc (-2 : ℝ) (lamTilde 0)) = 1 := by
    have hmass' : ∀ i : Fin K,
        (semicircleLaw (Set.Ioc (lamTilde i.succ) (lamTilde i.castSucc))).toReal = 1 / (K : ℝ) :=
      fun i ↦ hmass i
    have h1 : semicircleLaw.real (Set.Ioc (-2 : ℝ) (lamTilde 0)) = 1 := by
      rw [← hunion, Measure.real,
        measure_iUnion (fun i j hij ↦ hdisj hij) (fun _ ↦ measurableSet_Ioc),
        ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top semicircleLaw _), tsum_fintype,
        Finset.sum_congr rfl fun i _ ↦ hmass' i,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hK_ne]
    rw [Measure.real, ENNReal.toReal_eq_one_iff] at h1
    exact h1
  have hsupp_ae : ∀ᵐ x ∂semicircleLaw, x ∈ Set.Ioc (-2 : ℝ) (lamTilde 0) := by
    rw [ae_iff]
    change semicircleLaw (Set.Ioc (-2 : ℝ) (lamTilde 0))ᶜ = 0
    rw [measure_compl measurableSet_Ioc (measure_ne_top semicircleLaw _),
      hmeas_one, measure_univ, tsub_self]
  have hint_union : ∫ x, φ x ∂semicircleLaw =
      ∑ i : Fin K, ∫ x in Set.Ioc (lamTilde i.succ) (lamTilde i.castSucc), φ x ∂semicircleLaw := by
    have hind : (Set.Ioc (-2 : ℝ) (lamTilde 0)).indicator φ =ᵐ[semicircleLaw] φ := by
      filter_upwards [hsupp_ae] with x hx
      exact Set.indicator_of_mem hx φ
    rw [← integral_congr_ae hind, integral_indicator measurableSet_Ioc, ← hunion,
      integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj hint_φ.integrableOn, tsum_fintype]
  have hblock_bounds : ∀ i : Fin K,
      (1 / (K : ℝ)) * φ (lamTilde i.succ) ≤
        ∫ x in Set.Ioc (lamTilde i.succ) (lamTilde i.castSucc), φ x ∂semicircleLaw ∧
      ∫ x in Set.Ioc (lamTilde i.succ) (lamTilde i.castSucc), φ x ∂semicircleLaw ≤
        (1 / (K : ℝ)) * φ (lamTilde i.castSucc) := by
    intro i
    have hlo :
        ∫ _x in Set.Ioc (lamTilde i.succ) (lamTilde i.castSucc), φ (lamTilde i.succ)
          ∂semicircleLaw ≤
        ∫ x in Set.Ioc (lamTilde i.succ) (lamTilde i.castSucc), φ x ∂semicircleLaw :=
      setIntegral_mono_on
        (integrableOn_const (hC := by simp) (hs := measure_ne_top _ _))
        hint_φ.integrableOn measurableSet_Ioc (fun x hx ↦ hφ hx.1.le)
    have hhi :
        ∫ x in Set.Ioc (lamTilde i.succ) (lamTilde i.castSucc), φ x ∂semicircleLaw ≤
        ∫ _x in Set.Ioc (lamTilde i.succ) (lamTilde i.castSucc), φ (lamTilde i.castSucc)
          ∂semicircleLaw :=
      setIntegral_mono_on hint_φ.integrableOn
        (integrableOn_const (hC := by simp) (hs := measure_ne_top _ _))
        measurableSet_Ioc (fun x hx ↦ hφ hx.2)
    rw [setIntegral_const, smul_eq_mul, hmass i] at hlo hhi
    exact ⟨hlo, hhi⟩
  have hsum_hi : ∫ x, φ x ∂semicircleLaw ≤
      (1 / (K : ℝ)) * ∑ i : Fin K, φ (lamTilde i.castSucc) := by
    rw [hint_union, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ (hblock_bounds i).2
  have hsum_lo : (1 / (K : ℝ)) * ∑ i : Fin K, φ (lamTilde i.succ) ≤
      ∫ x, φ x ∂semicircleLaw := by
    rw [hint_union, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ (hblock_bounds i).1
  have htel : ∑ i : Fin K, (φ (lamTilde i.castSucc) - φ (lamTilde i.succ)) =
      φ (lamTilde 0) - φ (lamTilde (Fin.last K)) :=
    sum_fin_sub_succ (fun j : Fin (K + 1) ↦ φ (lamTilde j))
  refine ⟨hsum_hi, ?_⟩
  have hdiff : (1 / (K : ℝ)) * ∑ i : Fin K, φ (lamTilde i.castSucc) -
      (1 / (K : ℝ)) * ∑ i : Fin K, φ (lamTilde i.succ) =
      (φ (lamTilde 0) - φ (lamTilde (Fin.last K))) / (K : ℝ) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, htel]
    ring
  linarith

end QuantileQuadrature

/-! ### 3. Discrete High-Temperature Simplex Variational Optimization -/

section DiscreteSimplexVariational

/-- Normalized discrete simplex objective (`\label{eq:optmv}`, lines 294–297):
`Φ_K(u; v) = (u / 2) ∑_i lamTilde_i v_i + (1 / 2) log K + (1 / (2K)) ∑_i log v_i`. -/
def simplexSliceObj (u : ℝ) (K : ℕ) (lamTilde : Fin (K + 1) → ℝ) (v : Fin K → ℝ) : ℝ :=
  (u / 2) * ∑ i : Fin K, lamTilde i.castSucc * v i +
    (1 / 2) * Real.log K +
    (1 / (2 * (K : ℝ))) * ∑ i : Fin K, Real.log (v i)

/-- Unfolding identity for `simplexSliceObj`. -/
theorem simplexSliceObj_def (u : ℝ) (K : ℕ) (lamTilde : Fin (K + 1) → ℝ) (v : Fin K → ℝ) :
    simplexSliceObj u K lamTilde v =
      (u / 2) * ∑ i : Fin K, lamTilde i.castSucc * v i +
        (1 / 2) * Real.log K +
        (1 / (2 * (K : ℝ))) * ∑ i : Fin K, Real.log (v i) := rfl

/-- Exact Gibbs divergence identity on the `K`-simplex: for any `γ > u * lamTilde i.castSucc`
(`0 < K`), setting `w i = (K * (γ - u * lamTilde i.castSucc))⁻¹`, every positive simplex vector
`v` (`∑ i, v i = 1`) satisfies
`simplexSliceObj u K lamTilde v =
  (γ - 1) / 2 - (1 / (2 * K)) * ∑ i, log (γ - u * lamTilde i.castSucc) +
  (1 / (2 * K)) * ∑ i, (log (v i / w i) - (v i / w i - 1))`. -/
theorem simplexSliceObj_eq_gibbs {u γ : ℝ} {K : ℕ} (hK : 0 < K)
    {lamTilde : Fin (K + 1) → ℝ} (hγ : ∀ i : Fin K, 0 < γ - u * lamTilde i.castSucc)
    {v : Fin K → ℝ} (hv : ∀ i : Fin K, 0 < v i) (hv_sum : ∑ i : Fin K, v i = 1) :
    let w : Fin K → ℝ := fun i ↦ ((K : ℝ) * (γ - u * lamTilde i.castSucc))⁻¹
    simplexSliceObj u K lamTilde v =
      (γ - 1) / 2 - (1 / (2 * (K : ℝ))) * ∑ i : Fin K, Real.log (γ - u * lamTilde i.castSucc) +
        (1 / (2 * (K : ℝ))) * ∑ i : Fin K, (Real.log (v i / w i) - (v i / w i - 1)) := by
  intro w
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hw_pos : ∀ i : Fin K, 0 < w i := fun i ↦ inv_pos.mpr (mul_pos hK_pos (hγ i))
  have hlin : (u / 2) * ∑ i : Fin K, lamTilde i.castSucc * v i =
      (γ - 1) / 2 - (1 / (2 * (K : ℝ))) * ∑ i : Fin K, (v i / w i - 1) := by
    have hterm : ∀ i : Fin K,
        (u / 2) * (lamTilde i.castSucc * v i) =
          (γ / 2) * v i - (1 / (2 * (K : ℝ))) * (v i / w i - 1) - (1 / (2 * (K : ℝ))) := by
      intro i
      have hwi : v i / w i = v i * ((K : ℝ) * (γ - u * lamTilde i.castSucc)) := by
        dsimp [w]
        rw [div_inv_eq_mul]
      rw [hwi]
      field_simp [hK_ne]
      ring
    rw [Finset.mul_sum]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hv_sum, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hK_ne]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hlog : (1 / 2) * Real.log K + (1 / (2 * (K : ℝ))) * ∑ i : Fin K, Real.log (v i) =
      -(1 / (2 * (K : ℝ))) * ∑ i : Fin K, Real.log (γ - u * lamTilde i.castSucc) +
        (1 / (2 * (K : ℝ))) * ∑ i : Fin K, Real.log (v i / w i) := by
    have hlogK : (1 / 2) * Real.log K =
        (1 / (2 * (K : ℝ))) * ∑ _i : Fin K, Real.log K := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hK_ne]
    have h1 : (1 / 2) * Real.log K + (1 / (2 * (K : ℝ))) * ∑ i : Fin K, Real.log (v i) =
        (1 / (2 * (K : ℝ))) * ∑ i : Fin K, (Real.log K + Real.log (v i)) := by
      rw [hlogK, ← mul_add, ← Finset.sum_add_distrib]
    have h2 : -(1 / (2 * (K : ℝ))) * ∑ i : Fin K, Real.log (γ - u * lamTilde i.castSucc) +
        (1 / (2 * (K : ℝ))) * ∑ i : Fin K, Real.log (v i / w i) =
        (1 / (2 * (K : ℝ))) * ∑ i : Fin K,
          (-Real.log (γ - u * lamTilde i.castSucc) + Real.log (v i / w i)) := by
      have hneg : -(1 / (2 * (K : ℝ))) * ∑ i : Fin K, Real.log (γ - u * lamTilde i.castSucc) =
          (1 / (2 * (K : ℝ))) * ∑ i : Fin K, (-Real.log (γ - u * lamTilde i.castSucc)) := by
        rw [Finset.sum_neg_distrib]; ring
      rw [hneg, ← mul_add, ← Finset.sum_add_distrib]
    rw [h1, h2]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1' : Real.log K + Real.log (v i) = Real.log ((K : ℝ) * v i) :=
      (Real.log_mul hK_ne (hv i).ne').symm
    have h2' : -Real.log (γ - u * lamTilde i.castSucc) + Real.log (v i / w i) =
        Real.log ((γ - u * lamTilde i.castSucc)⁻¹ * (v i / w i)) := by
      rw [← Real.log_inv, ← Real.log_mul (inv_ne_zero (hγ i).ne')
        (div_pos (hv i) (hw_pos i)).ne']
    rw [h1', h2']
    congr 1
    dsimp [w]
    rw [div_inv_eq_mul]
    field_simp [hK_ne, (hγ i).ne']
  rw [simplexSliceObj, hlin]
  simp only [Finset.sum_sub_distrib, mul_sub]
  linarith

/-- High-temperature upper bound (`0 ≤ u < 1`): for every `K`-quantile grid `lamTilde` of
`semicircleLaw` and every positive simplex vector `v`,
`simplexSliceObj u K lamTilde v ≤ u ^ 2 / 4 + Real.log ((1 + u) / (1 - u)) / (K : ℝ)`. -/
theorem simplexSliceObj_le_highTemp_bound {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {K : ℕ} {lamTilde : Fin (K + 1) → ℝ} (hgrid : IsSemicircleQuantileGrid K lamTilde)
    {v : Fin K → ℝ} (hv : ∀ i : Fin K, 0 < v i) (hv_sum : ∑ i : Fin K, v i = 1) :
    simplexSliceObj u K lamTilde v ≤
      u ^ 2 / 4 + Real.log ((1 + u) / (1 - u)) / (K : ℝ) := by
  obtain ⟨hK, hanti, htop, hbot, hmass⟩ := hgrid
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hu_lo : -1 < u := by linarith
  have h_all : ∀ j : Fin (K + 1), lamTilde j ∈ Set.Icc (-2 : ℝ) 2 := fun j ↦
    ⟨hbot ▸ hanti (Fin.le_last j), (hanti (Fin.zero_le j)).trans htop⟩
  have hγ : ∀ i : Fin K, 0 < (1 + u ^ 2) - u * lamTilde i.castSucc := fun i ↦
    one_add_sq_sub_mul_pos hu_lo hu1 (h_all i.castSucc)
  rw [simplexSliceObj_eq_gibbs hK hγ hv hv_sum]
  let w : Fin K → ℝ := fun i ↦ ((K : ℝ) * ((1 + u ^ 2) - u * lamTilde i.castSucc))⁻¹
  have hw_pos : ∀ i : Fin K, 0 < w i := fun i ↦ inv_pos.mpr (mul_pos hK_pos (hγ i))
  have hkl_nonpos :
      (1 / (2 * (K : ℝ))) * ∑ i : Fin K, (Real.log (v i / w i) - (v i / w i - 1)) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun i _ ↦ ?_)
    linarith [Real.log_le_sub_one_of_pos (div_pos (hv i) (hw_pos i))]
  have hae : ∀ᵐ x ∂semicircleLaw, x ∈ Set.Icc (-2 : ℝ) 2 := by
    rw [semicircleLaw_def]
    simpa using ae_mem_Icc_semicircleReal 0 1
  have hneg_mono : Monotone
      (fun x : ℝ ↦ if x ≤ 2 then -Real.log (1 + u ^ 2 - u * x) else -Real.log ((1 - u) ^ 2)) := by
    intro x y hxy
    dsimp only
    by_cases hy : y ≤ 2
    · have hx : x ≤ 2 := hxy.trans hy
      rw [ite_eq_left hx, ite_eq_left hy, neg_le_neg_iff]
      have hpos : 0 < 1 + u ^ 2 - u * y := by
        have h1 : 0 < (1 - u) ^ 2 := sq_pos_of_pos (sub_pos.mpr hu1)
        have h2 : u * y ≤ u * 2 := mul_le_mul_of_nonneg_left hy hu0
        linarith [show (1 - u) ^ 2 = 1 + u ^ 2 - 2 * u by ring]
      exact Real.log_le_log hpos (by linarith [mul_le_mul_of_nonneg_left hxy hu0])
    · rw [ite_eq_right hy]
      split_ifs with hx
      · rw [neg_le_neg_iff]
        refine Real.log_le_log (sq_pos_of_pos (sub_pos.mpr hu1)) ?_
        have h2 : u * x ≤ u * 2 := mul_le_mul_of_nonneg_left hx hu0
        linarith [show (1 - u) ^ 2 = 1 + u ^ 2 - 2 * u by ring]
      · exact le_rfl
  have hquad := (semicircleQuantileGrid_sandwich_of_monotone ⟨hK, hanti, htop, hbot, hmass⟩
    hneg_mono).2
  have hint_log :
      ∫ x, (if x ≤ 2 then -Real.log (1 + u ^ 2 - u * x) else -Real.log ((1 - u) ^ 2))
        ∂semicircleLaw = -(u ^ 2 / 2) := by
    have hfun :
        (fun x ↦ if x ≤ 2 then -Real.log (1 + u ^ 2 - u * x) else -Real.log ((1 - u) ^ 2))
          =ᵐ[semicircleLaw] fun x ↦ -Real.log (1 + u ^ 2 - u * x) := by
      filter_upwards [hae] with x hx
      rw [ite_eq_left hx.2]
    rw [integral_congr_ae hfun, integral_neg, integral_log_semicircleLaw hu0 hu1]
  rw [hint_log] at hquad
  have h0_pos : 0 < 1 + u ^ 2 - u * lamTilde 0 := one_add_sq_sub_mul_pos hu_lo hu1 (h_all 0)
  have hK_pos' : 0 < 1 + u ^ 2 - u * lamTilde (Fin.last K) :=
    one_add_sq_sub_mul_pos hu_lo hu1 (h_all (Fin.last K))
  have h0_ge : (1 - u) ^ 2 ≤ 1 + u ^ 2 - u * lamTilde 0 := by nlinarith [(h_all 0).2]
  have hK_le : 1 + u ^ 2 - u * lamTilde (Fin.last K) ≤ (1 + u) ^ 2 := by
    nlinarith [(h_all (Fin.last K)).1]
  have hdiff_log : -Real.log (1 + u ^ 2 - u * lamTilde 0) -
      (-Real.log (1 + u ^ 2 - u * lamTilde (Fin.last K))) ≤
      2 * Real.log ((1 + u) / (1 - u)) := by
    have hl1 : Real.log ((1 - u) ^ 2) ≤ Real.log (1 + u ^ 2 - u * lamTilde 0) :=
      Real.log_le_log (sq_pos_of_pos (sub_pos.mpr hu1)) h0_ge
    have hl2 : Real.log (1 + u ^ 2 - u * lamTilde (Fin.last K)) ≤ Real.log ((1 + u) ^ 2) :=
      Real.log_le_log hK_pos' hK_le
    simp only [Real.log_pow, Nat.cast_ofNat] at hl1 hl2
    rw [Real.log_div (by linarith : (1 + u : ℝ) ≠ 0) (sub_pos.mpr hu1).ne']
    linarith
  rw [ite_eq_left (h_all 0).2, ite_eq_left (h_all (Fin.last K)).2] at hquad
  have hsum_rew : (1 / (K : ℝ)) *
      ∑ i : Fin K, (if lamTilde i.castSucc ≤ 2 then
        -Real.log (1 + u ^ 2 - u * lamTilde i.castSucc) else -Real.log ((1 - u) ^ 2)) =
      -(1 / (K : ℝ)) * ∑ i : Fin K, Real.log (1 + u ^ 2 - u * lamTilde i.castSucc) := by
    have h1 : ∑ i : Fin K, (if lamTilde i.castSucc ≤ 2 then
        -Real.log (1 + u ^ 2 - u * lamTilde i.castSucc) else -Real.log ((1 - u) ^ 2)) =
        -∑ i : Fin K, Real.log (1 + u ^ 2 - u * lamTilde i.castSucc) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ite_eq_left (h_all i.castSucc).2
    rw [h1]
    ring
  rw [hsum_rew] at hquad
  have hneg_mul :
      -(1 / (2 * (K : ℝ))) * ∑ i : Fin K, Real.log (1 + u ^ 2 - u * lamTilde i.castSucc) =
      -((1 / (2 * (K : ℝ))) * ∑ i : Fin K, Real.log (1 + u ^ 2 - u * lamTilde i.castSucc)) :=
    neg_mul _ _
  have hsum_bound :
      -((1 / (2 * (K : ℝ))) * ∑ i : Fin K, Real.log (1 + u ^ 2 - u * lamTilde i.castSucc)) ≤
      -(u ^ 2 / 4) + Real.log ((1 + u) / (1 - u)) / (K : ℝ) := by
    have hdiv : (-Real.log (1 + u ^ 2 - u * lamTilde 0) -
        (-Real.log (1 + u ^ 2 - u * lamTilde (Fin.last K)))) / (K : ℝ) ≤
        2 * Real.log ((1 + u) / (1 - u)) / (K : ℝ) :=
      div_le_div_of_nonneg_right hdiff_log hK_pos.le
    have hdiv2 : (2 * Real.log ((1 + u) / (1 - u)) / (K : ℝ)) / 2 =
        Real.log ((1 + u) / (1 - u)) / (K : ℝ) := by ring
    have hmul_eq :
        -((1 / (2 * (K : ℝ))) * ∑ i : Fin K, Real.log (1 + u ^ 2 - u * lamTilde i.castSucc)) =
        (1 / 2) *
          (-(1 / (K : ℝ)) * ∑ i : Fin K, Real.log (1 + u ^ 2 - u * lamTilde i.castSucc)) := by
      ring
    linarith
  have h1u : (1 + u ^ 2 - 1) / 2 = u ^ 2 / 2 := by ring
  linarith

/-- High-temperature lower bound (`0 ≤ u < 1`): at the normalized resolvent weights
`v* i = w i / ∑ j, w j` with `w i = (K * (1 + u ^ 2 - u * lamTilde i.castSucc))⁻¹`,
`simplexSliceObj u K lamTilde v* ≥ u ^ 2 / 4 - C / K`. -/
theorem exists_simplexSliceObj_ge_highTemp_bound {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {K : ℕ} {lamTilde : Fin (K + 1) → ℝ} (hgrid : IsSemicircleQuantileGrid K lamTilde) :
    ∃ v : Fin K → ℝ, (∀ i : Fin K, 0 < v i) ∧ (∑ i : Fin K, v i = 1) ∧
      u ^ 2 / 4 - (Real.log ((1 + u) / (1 - u)) + 2 * u / (1 - u) ^ 4) / (K : ℝ) ≤
        simplexSliceObj u K lamTilde v := by
  obtain ⟨hK, hanti, htop, hbot, hmass⟩ := hgrid
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hu_lo : -1 < u := by linarith
  have h_all : ∀ j : Fin (K + 1), lamTilde j ∈ Set.Icc (-2 : ℝ) 2 := fun j ↦
    ⟨hbot ▸ hanti (Fin.le_last j), (hanti (Fin.zero_le j)).trans htop⟩
  have hγ : ∀ i : Fin K, 0 < (1 + u ^ 2) - u * lamTilde i.castSucc := fun i ↦
    one_add_sq_sub_mul_pos hu_lo hu1 (h_all i.castSucc)
  let w : Fin K → ℝ := fun i ↦ ((K : ℝ) * ((1 + u ^ 2) - u * lamTilde i.castSucc))⁻¹
  have hw_pos : ∀ i : Fin K, 0 < w i := fun i ↦ inv_pos.mpr (mul_pos hK_pos (hγ i))
  let S : ℝ := ∑ i : Fin K, w i
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ ↦ hw_pos i) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  let v : Fin K → ℝ := fun i ↦ w i / S
  have hv_pos : ∀ i : Fin K, 0 < v i := fun i ↦ div_pos (hw_pos i) hS_pos
  have hv_sum : ∑ i : Fin K, v i = 1 := by
    simp only [v, ← Finset.sum_div]
    exact div_self hS_pos.ne'
  refine ⟨v, hv_pos, hv_sum, ?_⟩
  rw [simplexSliceObj_eq_gibbs hK hγ hv_pos hv_sum]
  have hmono_inv : Monotone
      (fun x : ℝ ↦ if x ≤ 2 then ((1 + u ^ 2) - u * x)⁻¹ else ((1 - u) ^ 2)⁻¹) := by
    intro x y hxy
    dsimp only
    by_cases hy : y ≤ 2
    · have hx : x ≤ 2 := hxy.trans hy
      rw [ite_eq_left hx, ite_eq_left hy]
      have hpos : 0 < 1 + u ^ 2 - u * y := by
        have h1 : 0 < (1 - u) ^ 2 := sq_pos_of_pos (sub_pos.mpr hu1)
        have h2 : u * y ≤ u * 2 := mul_le_mul_of_nonneg_left hy hu0
        linarith [show (1 - u) ^ 2 = 1 + u ^ 2 - 2 * u by ring]
      exact inv_anti₀ hpos (by linarith [mul_le_mul_of_nonneg_left hxy hu0])
    · rw [ite_eq_right hy]
      split_ifs with hx
      · have hpos : 0 < 1 + u ^ 2 - u * x := by
          have h1 : 0 < (1 - u) ^ 2 := sq_pos_of_pos (sub_pos.mpr hu1)
          have h2 : u * x ≤ u * 2 := mul_le_mul_of_nonneg_left hx hu0
          linarith [show (1 - u) ^ 2 = 1 + u ^ 2 - 2 * u by ring]
        exact inv_anti₀ (sq_pos_of_pos (sub_pos.mpr hu1)) (by nlinarith)
      · exact le_rfl
  have hquad_inv := semicircleQuantileGrid_sandwich_of_monotone ⟨hK, hanti, htop, hbot, hmass⟩
    hmono_inv
  have hae : ∀ᵐ x ∂semicircleLaw, x ∈ Set.Icc (-2 : ℝ) 2 := by
    rw [semicircleLaw_def]
    simpa using ae_mem_Icc_semicircleReal 0 1
  have hint_eq :
      ∫ x, (if x ≤ 2 then ((1 + u ^ 2) - u * x)⁻¹ else ((1 - u) ^ 2)⁻¹) ∂semicircleLaw = 1 := by
    have hfun :
        (fun x ↦ if x ≤ 2 then ((1 + u ^ 2) - u * x)⁻¹ else ((1 - u) ^ 2)⁻¹) =ᵐ[semicircleLaw]
        fun x ↦ ((1 + u ^ 2) - u * x)⁻¹ := by
      filter_upwards [hae] with x hx
      rw [ite_eq_left hx.2]
    rw [integral_congr_ae hfun]
    by_cases hu_zero : u = 0
    · subst hu_zero
      simp
    · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_zero)
      have hst := integral_inv_spike_sub_semicircleLaw ((one_lt_inv₀ hu_pos).mpr hu1)
      rw [inv_inv] at hst
      have hrew : (fun x : ℝ ↦ ((1 + u ^ 2) - u * x)⁻¹) =
          fun x ↦ u⁻¹ * ((u⁻¹ + u) - x)⁻¹ := by
        funext x
        have hid : (1 + u ^ 2) - u * x = u * ((u⁻¹ + u) - x) := by field_simp [hu_pos.ne']
        rw [hid, mul_inv]
      rw [hrew, integral_const_mul, hst, inv_mul_cancel₀ hu_pos.ne']
  have hsum_S : (1 / (K : ℝ)) *
      ∑ i : Fin K, (if lamTilde i.castSucc ≤ 2 then
        ((1 + u ^ 2) - u * lamTilde i.castSucc)⁻¹ else ((1 - u) ^ 2)⁻¹) = S := by
    dsimp [S, w]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ite_eq_left (h_all i.castSucc).2]
    field_simp [hK_ne, (hγ i).ne']
  rw [hint_eq, hsum_S] at hquad_inv
  have hS_ge_one : 1 ≤ S := hquad_inv.1
  have hS_le : S ≤ 1 + (4 * u / (1 - u) ^ 4) / (K : ℝ) := by
    have h0_pos : 0 < 1 + u ^ 2 - u * lamTilde 0 := one_add_sq_sub_mul_pos hu_lo hu1 (h_all 0)
    have hK_pos' : 0 < 1 + u ^ 2 - u * lamTilde (Fin.last K) :=
      one_add_sq_sub_mul_pos hu_lo hu1 (h_all (Fin.last K))
    have h1 : ((1 + u ^ 2) - u * lamTilde 0)⁻¹ ≤ ((1 - u) ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos (sub_pos.mpr hu1)) (by nlinarith [(h_all 0).2])
    have h2 : ((1 + u) ^ 2)⁻¹ ≤ ((1 + u ^ 2) - u * lamTilde (Fin.last K))⁻¹ :=
      inv_anti₀ hK_pos' (by nlinarith [(h_all (Fin.last K)).1])
    have hdiff_inv : ((1 + u ^ 2) - u * lamTilde 0)⁻¹ -
        ((1 + u ^ 2) - u * lamTilde (Fin.last K))⁻¹ ≤ 4 * u / (1 - u) ^ 4 := by
      have hid : ((1 - u) ^ 2)⁻¹ - ((1 + u) ^ 2)⁻¹ = 4 * u / ((1 - u) ^ 2 * (1 + u) ^ 2) := by
        field_simp [(sub_pos.mpr hu1).ne', (by linarith : (0 : ℝ) < 1 + u).ne']
        ring
      have hden : (1 - u) ^ 4 ≤ (1 - u) ^ 2 * (1 + u) ^ 2 := by
        have h1u : (1 - u) ^ 2 ≤ (1 + u) ^ 2 := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left h1u (sq_nonneg (1 - u))
        have hpow : (1 - u) ^ 2 * (1 - u) ^ 2 = (1 - u) ^ 4 := by ring
        linarith
      have hdiv : 4 * u / ((1 - u) ^ 2 * (1 + u) ^ 2) ≤ 4 * u / (1 - u) ^ 4 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos (sub_pos.mpr hu1) 4) hden
      linarith
    rw [ite_eq_left (h_all 0).2, ite_eq_left (h_all (Fin.last K)).2] at hquad_inv
    linarith [div_le_div_of_nonneg_right hdiff_inv hK_pos.le]
  have hkl_ge : -(2 * u / (1 - u) ^ 4) / (K : ℝ) ≤
      (1 / (2 * (K : ℝ))) * ∑ i : Fin K,
        (Real.log (v i / ((K : ℝ) * ((1 + u ^ 2) - u * lamTilde i.castSucc))⁻¹) -
          (v i / ((K : ℝ) * ((1 + u ^ 2) - u * lamTilde i.castSucc))⁻¹ - 1)) := by
    change -(2 * u / (1 - u) ^ 4) / (K : ℝ) ≤
      (1 / (2 * (K : ℝ))) * ∑ i : Fin K, (Real.log (v i / w i) - (v i / w i - 1))
    have hterm : ∀ i : Fin K, Real.log (v i / w i) - (v i / w i - 1) = -Real.log S - S⁻¹ + 1 := by
      intro i
      have hdiv : v i / w i = S⁻¹ := by
        dsimp [v]
        rw [div_div_cancel_left₀ (hw_pos i).ne']
      rw [hdiv, Real.log_inv]
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlogS : Real.log S ≤ S - 1 := Real.log_le_sub_one_of_pos hS_pos
    have hinvS : 0 ≤ -S⁻¹ + 1 := by
      have hinv_le : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS_ge_one
      linarith
    have hsum_val : (1 / (2 * (K : ℝ))) * ((K : ℝ) * (-Real.log S - S⁻¹ + 1)) =
        (-Real.log S - S⁻¹ + 1) / 2 := by
      field_simp [hK_ne]
    rw [hsum_val]
    have hneg_div : -((4 * u / (1 - u) ^ 4) / (K : ℝ)) = -(4 * u / (1 - u) ^ 4) / (K : ℝ) :=
      (neg_div _ _).symm
    have hbound1 : -(4 * u / (1 - u) ^ 4) / (K : ℝ) ≤ -Real.log S := by linarith
    have hsum2 : -(4 * u / (1 - u) ^ 4) / (K : ℝ) ≤ -Real.log S - S⁻¹ + 1 := by linarith
    have hdiv2 : (-(4 * u / (1 - u) ^ 4) / (K : ℝ)) / 2 ≤ (-Real.log S - S⁻¹ + 1) / 2 :=
      div_le_div_of_nonneg_right hsum2 (by norm_num : (0 : ℝ) ≤ 2)
    have hhalf : -(2 * u / (1 - u) ^ 4) / (K : ℝ) =
        (-(4 * u / (1 - u) ^ 4) / (K : ℝ)) / 2 := by
      field_simp [hK_ne, (sub_pos.mpr hu1).ne']
      ring
    linarith
  have hneg_mono : Monotone
      (fun x : ℝ ↦ if x ≤ 2 then -Real.log (1 + u ^ 2 - u * x) else -Real.log ((1 - u) ^ 2)) := by
    intro x y hxy
    dsimp only
    by_cases hy : y ≤ 2
    · have hx : x ≤ 2 := hxy.trans hy
      rw [ite_eq_left hx, ite_eq_left hy, neg_le_neg_iff]
      have hpos : 0 < 1 + u ^ 2 - u * y := by
        have h1 : 0 < (1 - u) ^ 2 := sq_pos_of_pos (sub_pos.mpr hu1)
        have h2 : u * y ≤ u * 2 := mul_le_mul_of_nonneg_left hy hu0
        linarith [show (1 - u) ^ 2 = 1 + u ^ 2 - 2 * u by ring]
      exact Real.log_le_log hpos (by linarith [mul_le_mul_of_nonneg_left hxy hu0])
    · rw [ite_eq_right hy]
      split_ifs with hx
      · rw [neg_le_neg_iff]
        refine Real.log_le_log (sq_pos_of_pos (sub_pos.mpr hu1)) ?_
        have h2 : u * x ≤ u * 2 := mul_le_mul_of_nonneg_left hx hu0
        linarith [show (1 - u) ^ 2 = 1 + u ^ 2 - 2 * u by ring]
      · exact le_rfl
  have hquad_log := (semicircleQuantileGrid_sandwich_of_monotone ⟨hK, hanti, htop, hbot, hmass⟩
    hneg_mono).1
  have hint_log_eq :
      ∫ x, (if x ≤ 2 then -Real.log (1 + u ^ 2 - u * x) else -Real.log ((1 - u) ^ 2))
        ∂semicircleLaw = -(u ^ 2 / 2) := by
    have hfun :
        (fun x ↦ if x ≤ 2 then -Real.log (1 + u ^ 2 - u * x) else -Real.log ((1 - u) ^ 2))
          =ᵐ[semicircleLaw] fun x ↦ -Real.log (1 + u ^ 2 - u * x) := by
      filter_upwards [hae] with x hx
      rw [ite_eq_left hx.2]
    rw [integral_congr_ae hfun, integral_neg, integral_log_semicircleLaw hu0 hu1]
  rw [hint_log_eq] at hquad_log
  have hsum_rew : (1 / (K : ℝ)) *
      ∑ i : Fin K, (if lamTilde i.castSucc ≤ 2 then
        -Real.log (1 + u ^ 2 - u * lamTilde i.castSucc) else -Real.log ((1 - u) ^ 2)) =
      -(1 / (K : ℝ)) * ∑ i : Fin K, Real.log (1 + u ^ 2 - u * lamTilde i.castSucc) := by
    have h1 : ∑ i : Fin K, (if lamTilde i.castSucc ≤ 2 then
        -Real.log (1 + u ^ 2 - u * lamTilde i.castSucc) else -Real.log ((1 - u) ^ 2)) =
        -∑ i : Fin K, Real.log (1 + u ^ 2 - u * lamTilde i.castSucc) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ite_eq_left (h_all i.castSucc).2
    rw [h1]
    ring
  rw [hsum_rew] at hquad_log
  have hlog_half : -(u ^ 2 / 4) ≤
      -(1 / (2 * (K : ℝ))) * ∑ i : Fin K, Real.log (1 + u ^ 2 - u * lamTilde i.castSucc) := by
    have hmul_eq :
        -(1 / (2 * (K : ℝ))) * ∑ i : Fin K, Real.log (1 + u ^ 2 - u * lamTilde i.castSucc) =
        (1 / 2) *
          (-(1 / (K : ℝ)) * ∑ i : Fin K, Real.log (1 + u ^ 2 - u * lamTilde i.castSucc)) := by
      ring
    linarith
  have hlog_pos : 0 ≤ Real.log ((1 + u) / (1 - u)) / (K : ℝ) := by
    refine div_nonneg (Real.log_nonneg ?_) hK_pos.le
    rw [one_le_div (sub_pos.mpr hu1)]
    linarith
  have hobj_simp : (1 + u ^ 2 - 1) / 2 = u ^ 2 / 4 + u ^ 2 / 4 := by ring
  have hsub_log :
      (1 + u ^ 2 - 1) / 2 -
        1 / (2 * (K : ℝ)) * ∑ i : Fin K, Real.log (1 + u ^ 2 - u * lamTilde i.castSucc) =
      (1 + u ^ 2 - 1) / 2 +
        (-(1 / (2 * (K : ℝ))) * ∑ i : Fin K, Real.log (1 + u ^ 2 - u * lamTilde i.castSucc)) := by
    ring
  rw [add_div (Real.log ((1 + u) / (1 - u))) (2 * u / (1 - u) ^ 4) (K : ℝ), hsub_log]
  have hneg_mul_eq :
      -(1 / (2 * (K : ℝ))) * ∑ i : Fin K, Real.log (1 + u ^ 2 - u * lamTilde i.castSucc) =
      -((1 / (2 * (K : ℝ))) * ∑ i : Fin K, Real.log (1 + u ^ 2 - u * lamTilde i.castSucc)) :=
    neg_mul _ _
  have hneg_div2 : -(2 * u / (1 - u) ^ 4) / (K : ℝ) =
      -(2 * u / (1 - u) ^ 4 / (K : ℝ)) := neg_div _ _
  rw [hneg_mul_eq] at hlog_half ⊢
  simp only []
  linarith

end DiscreteSimplexVariational

end Papers.arxiv_2511_18439
