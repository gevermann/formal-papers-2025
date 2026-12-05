module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, Ian Välimaa, "Sub-Poisson
   distributions: Concentration inequalities, optimal variance proxies, and closure properties",
   arXiv:2508.12103 (Revision 1), https://arxiv.org/abs/2508.12103, DOI:
   https://doi.org/10.1007/s13171-026-00444-x. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12103.Defs
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Probability.Moments.OrliczPsiNorm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Sub-Exponential Orlicz Norm Bounds for Sub-Poisson Distributions

This module formalizes Section 6.3 of the source paper, establishing scaling inequalities for the
principal branch of the Lambert $W$ function and upper bounds on the sub-exponential Orlicz norm
$\|X\|_{\psi_1}$ of sub-Poisson random variables in terms of $W(1/\sigma)$ and $W(1/\sigma^2)$.

## Main declarations

- `Papers.arxiv_2508_12103.mul_lambertW_le_lambertW_mul`,
  `Papers.arxiv_2508_12103.mul_lambertW_le`,
  `Papers.arxiv_2508_12103.lambertW_mul_le`: scaling inequalities
  `c * W(x) ≤ W(c * x) ≤ W(x)` for `0 ≤ x` and `c ∈ [0, 1]`.
- `Papers.arxiv_2508_12103.psiOrliczNorm_one_le_of_bennettPhi_le`: sufficient Bennett-remainder
  criterion for `MemOrliczPsi 1 X P` and `psiOrliczNorm 1 X P ≤ K`.
- `Papers.arxiv_2508_12103.psiOrliczNorm_one_le_exp_div_lambertW`: large-variance bound
  `‖X‖_{ψ₁} ≤ (e / log 2) / W(1 / v)`.
- `Papers.arxiv_2508_12103.psiOrliczNorm_one_le_three_div_two_sqrt_lambertW`: small-variance bound
  `‖X‖_{ψ₁} ≤ (3 / (2 * √(log 2))) / W(1 / √v)`.
- `Papers.arxiv_2508_12103.memOrliczPsi_one_of_hasSubPoissonMGF`,
  `Papers.arxiv_2508_12103.psiOrliczNorm_one_le_four_mul_min_inv_lambertW`,
  `Papers.arxiv_2508_12103.IsSubPoisson.memOrliczPsi_one`: finite $\psi_1$ Orlicz membership for
  sub-Poisson variables and the combined bound
  `‖X‖_{ψ₁} ≤ 4 * min (1 / W(1 / √v)) (1 / W(1 / v))`.

## Source correspondence

- `Manuscript-Revision1-arxiv-journal-reference.tex`:
  - Section 6.3: `mul_lambertW_le_lambertW_mul`, `mul_lambertW_le`,
    `lambertW_mul_le`.
  - Section 6.3: `psiOrliczNorm_one_le_of_bennettPhi_le`,
    `psiOrliczNorm_one_le_exp_div_lambertW`, `psiOrliczNorm_one_le_three_div_two_sqrt_lambertW`,
    `memOrliczPsi_one_of_hasSubPoissonMGF`, `psiOrliczNorm_one_le_four_mul_min_inv_lambertW`,
    `IsSubPoisson.memOrliczPsi_one`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_12103

/-! ### Lambert $W$ scaling inequalities -/

section LambertWScaling

private lemma neg_exp_neg_one_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : -Real.exp (-1) ≤ x :=
  (neg_nonpos.mpr (Real.exp_nonneg (-1))).trans hx

/-- For all `x ≥ 0` and `c ∈ [0, 1]`, the principal Lambert $W$ branch satisfies
`c * W(x) ≤ W(c * x) ≤ W(x)`. -/
theorem mul_lambertW_le_lambertW_mul {x c : ℝ} (hx : 0 ≤ x) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    c * Real.lambertW x ≤ Real.lambertW (c * x) ∧ Real.lambertW (c * x) ≤ Real.lambertW x := by
  have hcx0 : 0 ≤ c * x := mul_nonneg hc.1 hx
  have hcx_le : c * x ≤ x := mul_le_of_le_one_left hx hc.2
  have hx_dom : -Real.exp (-1) ≤ x := neg_exp_neg_one_le_of_nonneg hx
  have hcx_dom : -Real.exp (-1) ≤ c * x := neg_exp_neg_one_le_of_nonneg hcx0
  have hle : Real.lambertW (c * x) ≤ Real.lambertW x :=
    Real.lambertW_monoOn hcx_dom hx_dom hcx_le
  have hy1 : Real.lambertW (c * x) * Real.exp (Real.lambertW (c * x)) = c * x :=
    Real.lambertW_mul_exp hcx_dom
  have hy2 : Real.lambertW x * Real.exp (Real.lambertW x) = x :=
    Real.lambertW_mul_exp hx_dom
  have hmul : c * Real.lambertW x * Real.exp (Real.lambertW (c * x)) ≤
      Real.lambertW (c * x) * Real.exp (Real.lambertW (c * x)) := by
    calc
      c * Real.lambertW x * Real.exp (Real.lambertW (c * x))
          ≤ c * Real.lambertW x * Real.exp (Real.lambertW x) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle)
              (mul_nonneg hc.1 (Real.lambertW_nonneg hx))
      _ = c * (Real.lambertW x * Real.exp (Real.lambertW x)) := by ring
      _ = Real.lambertW (c * x) * Real.exp (Real.lambertW (c * x)) := by rw [hy2, hy1]
  exact ⟨le_of_mul_le_mul_right hmul (Real.exp_pos _), hle⟩

/-- Lower scaling bound `c * W(x) ≤ W(c * x)` for `x ≥ 0` and `c ∈ [0, 1]`. -/
theorem mul_lambertW_le {x c : ℝ} (hx : 0 ≤ x) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    c * Real.lambertW x ≤ Real.lambertW (c * x) :=
  (mul_lambertW_le_lambertW_mul hx hc).1

/-- Monotone scaling bound `W(c * x) ≤ W(x)` for `x ≥ 0` and `c ∈ [0, 1]`. -/
theorem lambertW_mul_le {x c : ℝ} (hx : 0 ≤ x) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    Real.lambertW (c * x) ≤ Real.lambertW x :=
  (mul_lambertW_le_lambertW_mul hx hc).2

end LambertWScaling

/-! ### Sub-exponential Orlicz $\psi_1$ bounds for sub-Poisson random variables -/

section OrliczPsiOneBounds

/-- Sufficient Bennett-remainder criterion for a centered sub-Poisson random variable with
positive variance proxy `v` to have finite $\psi_1$ Orlicz norm at most `K`. -/
theorem psiOrliczNorm_one_le_of_bennettPhi_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0} (hv : 0 < v) (hX : HasSubPoissonMGF X v P)
    (hmean : P[X] = 0) {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hphi : ProbabilityTheory.bennettPhi ((1 + r) / K) ≤ (Real.log 2 / (v : ℝ)) * r) :
    ProbabilityTheory.MemOrliczPsi 1 X P ∧ ProbabilityTheory.psiOrliczNorm 1 X P ≤ K := by
  let p : ℝ := 1 + r
  have hp1 : 1 < p := by dsimp [p]; linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hint_exp_abs : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * |X ω|)) P := by
    intro t
    have ht_pos : Integrable (fun ω ↦ Real.exp (t * X ω)) P := by
      simpa only [hmean, sub_zero] using hX.integrable_exp_mul t
    have ht_neg : Integrable (fun ω ↦ Real.exp (-t * X ω)) P := by
      simpa only [hmean, sub_zero] using hX.integrable_exp_mul (-t)
    refine (ht_pos.add ht_neg).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact Real.continuous_exp.comp_aestronglyMeasurable
        ((continuous_id.const_mul t).comp_aestronglyMeasurable
          hX.integrable.aestronglyMeasurable.norm)
    · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      rcases abs_choice (X ω) with h | h
      · rw [h]
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · rw [h, mul_neg, ← neg_mul]
        exact le_add_of_nonneg_left (Real.exp_nonneg _)
  let Z : Ω → ℝ := fun ω ↦ Real.exp (|X ω| / K)
  have hintZ : Integrable Z P := by
    simpa only [Z, one_div, inv_mul_eq_div] using hint_exp_abs (1 / K)
  have hZp_eq : (fun ω ↦ Z ω ^ p) = fun ω ↦ Real.exp ((p / K) * |X ω|) := by
    ext ω
    dsimp only [Z]
    rw [← Real.exp_mul]
    congr 1
    ring
  have hintZp : Integrable (fun ω ↦ Z ω ^ p) P := by
    rw [hZp_eq]
    exact hint_exp_abs (p / K)
  have hj : (∫ ω, Z ω ∂P) ^ p ≤ ∫ ω, Z ω ^ p ∂P :=
    (convexOn_rpow hp1.le).map_integral_le
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le) isClosed_Ici
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _) hintZ hintZp
  have hmgf_pos : Integrable (fun ω ↦ Real.exp ((p / K) * X ω)) P := by
    simpa only [hmean, sub_zero] using hX.integrable_exp_mul (p / K)
  have hmgf_neg : Integrable (fun ω ↦ Real.exp (-(p / K) * X ω)) P := by
    simpa only [hmean, sub_zero] using hX.integrable_exp_mul (-(p / K))
  have hmono_int : ∫ ω, Z ω ^ p ∂P ≤
      ProbabilityTheory.mgf X P (p / K) + ProbabilityTheory.mgf X P (-(p / K)) := by
    rw [hZp_eq, ProbabilityTheory.mgf, ProbabilityTheory.mgf, ← integral_add hmgf_pos hmgf_neg]
    refine integral_mono (hint_exp_abs (p / K)) (hmgf_pos.add hmgf_neg) fun ω ↦ ?_
    rcases abs_choice (X ω) with h | h
    · rw [h]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [h, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hpk_pos : 0 < p / K := div_pos hp0 hK
  have hle_pos : ProbabilityTheory.mgf X P (p / K) ≤
      Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi (p / K)) := by
    simpa only [hmean, sub_zero, abs_of_pos hpk_pos] using hX.mgf_le (p / K)
  have hle_neg : ProbabilityTheory.mgf X P (-(p / K)) ≤
      Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi (p / K)) := by
    simpa only [hmean, sub_zero, abs_neg, abs_of_pos hpk_pos] using hX.mgf_le (-(p / K))
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr hv
  have hv_phi : (v : ℝ) * ProbabilityTheory.bennettPhi (p / K) ≤ r * Real.log 2 := by
    have hmul := mul_le_mul_of_nonneg_left hphi hv_pos.le
    have halg : (v : ℝ) * ((Real.log 2 / (v : ℝ)) * r) = r * Real.log 2 := by
      field_simp [hv_pos.ne']
    exact halg ▸ hmul
  have hexp_r : 2 * Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi (p / K)) ≤ (2 : ℝ) ^ p := by
    have h2r : Real.exp (r * Real.log 2) = (2 : ℝ) ^ r := by
      rw [mul_comm, ← Real.rpow_def_of_pos zero_lt_two]
    have h2p : (2 : ℝ) * (2 : ℝ) ^ r = (2 : ℝ) ^ p := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ r = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ r by rw [Real.rpow_one],
        ← Real.rpow_add zero_lt_two]
    calc
      2 * Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi (p / K))
          ≤ 2 * Real.exp (r * Real.log 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv_phi) zero_le_two
      _ = (2 : ℝ) ^ p := by rw [h2r, h2p]
  have hintZ_nonneg : 0 ≤ ∫ ω, Z ω ∂P := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have hrpow_le : (∫ ω, Z ω ∂P) ^ p ≤ (2 : ℝ) ^ p :=
    hj.trans (hmono_int.trans ((add_le_add hle_pos hle_neg).trans (by linarith)))
  have hintZ_le_two : ∫ ω, Z ω ∂P ≤ 2 := by
    have hinv := Real.rpow_le_rpow (Real.rpow_nonneg hintZ_nonneg p) hrpow_le
      (one_div_nonneg.mpr hp0.le)
    rw [← Real.rpow_mul hintZ_nonneg, ← Real.rpow_mul zero_le_two,
      mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at hinv
    exact hinv
  have hlint_exp : ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P ≤ 2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hintZ (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    exact (ENNReal.ofReal_le_ofReal hintZ_le_two).trans_eq (ENNReal.ofReal_ofNat (n := 2))
  have hlint_add :
      (∫⁻ ω, ENNReal.ofReal (ProbabilityTheory.psiOrlicz 1 (|X ω| / K)) ∂P) + 1 ≤ 1 + 1 := by
    have hpt : ∀ ω, ENNReal.ofReal (Z ω) =
        ENNReal.ofReal (ProbabilityTheory.psiOrlicz 1 (|X ω| / K)) + 1 := fun ω ↦ by
      rw [← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (ProbabilityTheory.psiOrlicz_nonneg 1 (by positivity)) zero_le_one,
        ProbabilityTheory.psiOrlicz_def, Real.rpow_one, sub_add_cancel]
    have hsum :
        (∫⁻ ω, ENNReal.ofReal (ProbabilityTheory.psiOrlicz 1 (|X ω| / K)) ∂P) + 1 =
          ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P := by
      simp_rw [hpt]
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    exact hsum.symm ▸ hlint_exp.trans_eq one_add_one_eq_two.symm
  have hlint_le_one :
      ∫⁻ ω, ENNReal.ofReal (ProbabilityTheory.psiOrlicz 1 (|X ω| / K)) ∂P ≤ 1 :=
    (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hlint_add
  let KNN : ℝ≥0 := ⟨K, hK.le⟩
  have hKNN : 0 < KNN := NNReal.coe_pos.mp hK
  have he_le : ProbabilityTheory.eOrliczPsiNorm 1 X P ≤ (KNN : ℝ≥0∞) :=
    (ProbabilityTheory.eOrliczPsiNorm_le_coe_iff zero_lt_one
      hX.integrable.aestronglyMeasurable hKNN).mpr hlint_le_one
  refine ⟨ProbabilityTheory.memOrliczPsi_iff_lt_top.mpr (he_le.trans_lt ENNReal.coe_lt_top), ?_⟩
  rw [ProbabilityTheory.psiOrliczNorm_def]
  exact ENNReal.toReal_mono ENNReal.coe_ne_top he_le

private lemma exp_div_lambertW_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0} (hv : 0 < v) (hX : HasSubPoissonMGF X v P)
    (hmean : P[X] = 0) :
    ProbabilityTheory.MemOrliczPsi 1 X P ∧
      ProbabilityTheory.psiOrliczNorm 1 X P ≤
        (Real.exp 1 / Real.log 2) / Real.lambertW (1 / (v : ℝ)) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr hv
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let tau2 : ℝ := Real.log 2 / (v : ℝ)
  have htau2 : 0 < tau2 := div_pos hlog2 hv_pos
  let arg : ℝ := (tau2 - 1) / Real.exp 1
  have harg_gt : -Real.exp (-1) < arg := by
    have hdiv : 0 < tau2 / Real.exp 1 := div_pos htau2 (Real.exp_pos 1)
    have hid : arg = tau2 / Real.exp 1 - Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      dsimp only [arg]
      ring
    linarith
  let u : ℝ := Real.lambertW arg
  have hu : -1 < u := Real.lambertW_neg_one_lt harg_gt
  let w : ℝ := 1 + u
  have hw : 0 < w := by dsimp only [w]; linarith
  have hw_exp : (w - 1) * Real.exp w = tau2 - 1 := by
    have hu_exp : u * Real.exp u = arg := Real.lambertW_mul_exp harg_gt.le
    have hwu : w - 1 = u := by dsimp only [w]; ring
    calc
      (w - 1) * Real.exp w = u * Real.exp (1 + u) := by rw [hwu]
      _ = Real.exp 1 * (u * Real.exp u) := by rw [Real.exp_add]; ring
      _ = Real.exp 1 * arg := by rw [hu_exp]
      _ = tau2 - 1 := by dsimp only [arg]; field_simp [(Real.exp_pos 1).ne']
  let r : ℝ := (Real.exp w - 1) / tau2
  have hr : 0 < r := div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hw)) htau2
  let K : ℝ := Real.exp w / tau2
  have hK : 0 < K := div_pos (Real.exp_pos w) htau2
  have h1r_K : (1 + r) / K = w := by
    have hmul : 1 + r = w * K := by
      dsimp only [r, K]
      field_simp [htau2.ne']
      linarith [hw_exp]
    rw [hmul, mul_div_cancel_right₀ w hK.ne']
  have hphi : ProbabilityTheory.bennettPhi ((1 + r) / K) ≤ (Real.log 2 / (v : ℝ)) * r := by
    rw [h1r_K, ProbabilityTheory.bennettPhi_def]
    have htr : tau2 * r = Real.exp w - 1 := by
      dsimp only [r]
      exact mul_div_cancel₀ _ htau2.ne'
    change Real.exp w - 1 - w ≤ tau2 * r
    linarith [htr, hw]
  obtain ⟨hmem, hleK⟩ := psiOrliczNorm_one_le_of_bennettPhi_le hv hX hmean hK hr hphi
  have harg_le : arg ≤ tau2 := by
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    calc
      arg = (tau2 - 1) / Real.exp 1 := rfl
      _ ≤ tau2 / Real.exp 1 := div_le_div_of_nonneg_right (by linarith) (Real.exp_pos 1).le
      _ ≤ tau2 / 1 := div_le_div_of_nonneg_left htau2.le zero_lt_one he1
      _ = tau2 := div_one tau2
  have hu_le : u ≤ Real.lambertW tau2 :=
    Real.lambertW_monoOn harg_gt.le (neg_exp_neg_one_le_of_nonneg htau2.le) harg_le
  have hWtau2 : 0 < Real.lambertW tau2 := Real.lambertW_pos htau2
  have hK_le : K ≤ Real.exp 1 / Real.lambertW tau2 := by
    have hexp_w : Real.exp w ≤ Real.exp (1 + Real.lambertW tau2) :=
      Real.exp_le_exp.mpr (by dsimp only [w]; linarith)
    have hdiv_le : K ≤ Real.exp (1 + Real.lambertW tau2) / tau2 :=
      div_le_div_of_nonneg_right hexp_w htau2.le
    have hexp_W : Real.exp (Real.lambertW tau2) = tau2 / Real.lambertW tau2 :=
      Real.exp_lambertW (neg_exp_neg_one_le_of_nonneg htau2.le) hWtau2.ne'
    have hsimp : Real.exp (1 + Real.lambertW tau2) / tau2 = Real.exp 1 / Real.lambertW tau2 := by
      rw [Real.exp_add, hexp_W]
      field_simp [htau2.ne', hWtau2.ne']
    exact hsimp ▸ hdiv_le
  have hlog2_Icc : Real.log 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hlog2.le, by linarith [Real.log_le_sub_one_of_pos zero_lt_two]⟩
  have hscale : Real.log 2 * Real.lambertW (1 / (v : ℝ)) ≤ Real.lambertW tau2 := by
    have hmul := mul_lambertW_le (x := 1 / (v : ℝ)) (by positivity) hlog2_Icc
    simpa only [tau2, mul_one_div] using hmul
  have hW_inv_pos : 0 < Real.lambertW (1 / (v : ℝ)) :=
    Real.lambertW_pos (div_pos zero_lt_one hv_pos)
  have hfinal : Real.exp 1 / Real.lambertW tau2 ≤
      (Real.exp 1 / Real.log 2) / Real.lambertW (1 / (v : ℝ)) := by
    calc
      Real.exp 1 / Real.lambertW tau2
          ≤ Real.exp 1 / (Real.log 2 * Real.lambertW (1 / (v : ℝ))) :=
            div_le_div_of_nonneg_left (Real.exp_pos 1).le (mul_pos hlog2 hW_inv_pos) hscale
      _ = (Real.exp 1 / Real.log 2) / Real.lambertW (1 / (v : ℝ)) := by
            rw [div_div]
  exact ⟨hmem, hleK.trans (hK_le.trans hfinal)⟩

/-- Upper bound `‖X‖_{ψ₁} ≤ (e / log 2) / W(1 / v)` for a centered sub-Poisson variable
with variance proxy `v > 0`. -/
theorem psiOrliczNorm_one_le_exp_div_lambertW {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0} (hv : 0 < v) (hX : HasSubPoissonMGF X v P)
    (hmean : P[X] = 0) :
    ProbabilityTheory.psiOrliczNorm 1 X P ≤
      (Real.exp 1 / Real.log 2) / Real.lambertW (1 / (v : ℝ)) :=
  (exp_div_lambertW_bound hv hX hmean).2

private lemma bennettPhi_le_sq_div_two_mul_exp {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.bennettPhi t ≤ (t ^ 2 / 2) * Real.exp t := by
  rw [ProbabilityTheory.bennettPhi_eq_sq_mul_intervalIntegral]
  have hmono : ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * t) ≤
      ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp t := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1) fun s hs ↦ ?_
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have hexp : Real.exp (s * t) ≤ Real.exp t :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_left ht hs.2)
    exact mul_le_mul_of_nonneg_left hexp hs1
  have hint1 : ∫ s in (0 : ℝ)..1, (1 - s) = (1 / 2 : ℝ) := by
    have hftc : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - s) s := by
      intro s _
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := by
        convert (hasDerivAt_pow 2 s).div_const 2 using 1
        ring
      exact (hasDerivAt_id s).sub hsq
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num
  have hint : ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp t = (1 / 2 : ℝ) * Real.exp t := by
    rw [intervalIntegral.integral_mul_const, hint1]
  rw [hint] at hmono
  calc
    t ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * t)
        ≤ t ^ 2 * ((1 / 2 : ℝ) * Real.exp t) := mul_le_mul_of_nonneg_left hmono (sq_nonneg t)
    _ = (t ^ 2 / 2) * Real.exp t := by ring

private lemma three_div_two_sqrt_lambertW_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0} (hv : 0 < v) (hX : HasSubPoissonMGF X v P)
    (hmean : P[X] = 0) :
    ProbabilityTheory.MemOrliczPsi 1 X P ∧
      ProbabilityTheory.psiOrliczNorm 1 X P ≤
        (3 / (2 * Real.sqrt (Real.log 2))) / Real.lambertW (1 / Real.sqrt (v : ℝ)) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr hv
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let tau : ℝ := Real.sqrt (Real.log 2 / (v : ℝ))
  have htau : 0 < tau := Real.sqrt_pos.mpr (div_pos hlog2 hv_pos)
  have hWtau : 0 < Real.lambertW tau := Real.lambertW_pos htau
  let K : ℝ := (3 / 2 : ℝ) / Real.lambertW tau
  have hK : 0 < K := div_pos (by norm_num) hWtau
  have hr : (0 : ℝ) < 2 := zero_lt_two
  have h1r_K : (1 + (2 : ℝ)) / K = 2 * Real.lambertW tau := by
    dsimp only [K]
    field_simp [hWtau.ne']
    ring
  have hphi : ProbabilityTheory.bennettPhi ((1 + (2 : ℝ)) / K) ≤ (Real.log 2 / (v : ℝ)) * 2 := by
    rw [h1r_K]
    have hle := bennettPhi_le_sq_div_two_mul_exp (mul_nonneg zero_le_two hWtau.le)
    have hW_eq : Real.lambertW tau * Real.exp (Real.lambertW tau) = tau :=
      Real.lambertW_mul_exp (neg_exp_neg_one_le_of_nonneg htau.le)
    have hid : ((2 * Real.lambertW tau) ^ 2 / 2) * Real.exp (2 * Real.lambertW tau) =
        2 * (Real.lambertW tau * Real.exp (Real.lambertW tau)) ^ 2 := by
      rw [show 2 * Real.lambertW tau = Real.lambertW tau + Real.lambertW tau by ring, Real.exp_add]
      ring
    have htau_sq : tau ^ 2 = Real.log 2 / (v : ℝ) := Real.sq_sqrt (div_pos hlog2 hv_pos).le
    calc
      ProbabilityTheory.bennettPhi (2 * Real.lambertW tau)
          ≤ ((2 * Real.lambertW tau) ^ 2 / 2) * Real.exp (2 * Real.lambertW tau) := hle
      _ = 2 * tau ^ 2 := by rw [hid, hW_eq]
      _ = (Real.log 2 / (v : ℝ)) * 2 := by rw [htau_sq, mul_comm]
  obtain ⟨hmem, hleK⟩ := psiOrliczNorm_one_le_of_bennettPhi_le hv hX hmean hK hr hphi
  have hsqrt_log2_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2
  have hsqrt_Icc : Real.sqrt (Real.log 2) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hsqrt_log2_pos.le, Real.sqrt_le_one.mpr (by linarith [Real.log_le_sub_one_of_pos zero_lt_two])⟩
  have htau_eq : Real.sqrt (Real.log 2) * (1 / Real.sqrt (v : ℝ)) = tau := by
    dsimp only [tau]
    rw [Real.sqrt_div hlog2.le, mul_one_div]
  have hscale : Real.sqrt (Real.log 2) * Real.lambertW (1 / Real.sqrt (v : ℝ)) ≤
      Real.lambertW tau := by
    simpa only [htau_eq] using
      mul_lambertW_le (x := 1 / Real.sqrt (v : ℝ)) (by positivity) hsqrt_Icc
  have hW_sqrt_pos : 0 < Real.lambertW (1 / Real.sqrt (v : ℝ)) :=
    Real.lambertW_pos (div_pos zero_lt_one (Real.sqrt_pos.mpr hv_pos))
  have hfinal : K ≤ (3 / (2 * Real.sqrt (Real.log 2))) / Real.lambertW (1 / Real.sqrt (v : ℝ)) := by
    calc
      K = (3 / 2 : ℝ) / Real.lambertW tau := rfl
      _ ≤ (3 / 2 : ℝ) / (Real.sqrt (Real.log 2) * Real.lambertW (1 / Real.sqrt (v : ℝ))) :=
            div_le_div_of_nonneg_left (by norm_num) (mul_pos hsqrt_log2_pos hW_sqrt_pos) hscale
      _ = (3 / (2 * Real.sqrt (Real.log 2))) / Real.lambertW (1 / Real.sqrt (v : ℝ)) := by
            rw [div_div, div_div, mul_assoc]
  exact ⟨hmem, hleK.trans hfinal⟩

/-- Upper bound `‖X‖_{ψ₁} ≤ (3 / (2 * √(log 2))) / W(1 / √v)` for a centered sub-Poisson
variable with variance proxy `v > 0`. -/
theorem psiOrliczNorm_one_le_three_div_two_sqrt_lambertW {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hX : HasSubPoissonMGF X v P) (hmean : P[X] = 0) :
    ProbabilityTheory.psiOrliczNorm 1 X P ≤
      (3 / (2 * Real.sqrt (Real.log 2))) / Real.lambertW (1 / Real.sqrt (v : ℝ)) :=
  (three_div_two_sqrt_lambertW_bound hv hX hmean).2

private lemma exp_one_div_log_two_le_four : Real.exp 1 / Real.log 2 ≤ 4 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_le_iff₀ hlog2]
  linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]

private lemma three_div_two_sqrt_log_two_le_four : 3 / (2 * Real.sqrt (Real.log 2)) ≤ 4 := by
  have hsqrt_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos one_lt_two)
  rw [div_le_iff₀ (mul_pos two_pos hsqrt_pos)]
  have hsq : (3 / 8 : ℝ) ^ 2 ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hsqrt : (3 / 8 : ℝ) ≤ Real.sqrt (Real.log 2) := by
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 8)] using Real.sqrt_le_sqrt hsq
  linarith

/-- Any sub-Poisson random variable `X` on a probability space belongs to the exponential Orlicz
space `L^{ψ₁}(P)`. -/
theorem memOrliczPsi_one_of_hasSubPoissonMGF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0} (hX : HasSubPoissonMGF X v P) :
    ProbabilityTheory.MemOrliczPsi 1 X P := by
  let w : ℝ≥0 := max v 1
  have hw : 0 < w := lt_of_lt_of_le zero_lt_one (le_max_right v 1)
  let Y : Ω → ℝ := fun ω ↦ X ω - P[X]
  have hY_sp : HasSubPoissonMGF Y w P := by
    have hXw : HasSubPoissonMGF X w P := hX.mono (le_max_left v 1)
    simpa only [Y, sub_eq_add_neg] using (hasSubPoissonMGF_add_const_iff (-P[X])).mpr hXw
  have hY_mean : P[Y] = 0 := by
    dsimp only [Y]
    rw [integral_sub hX.integrable (integrable_const _), integral_const, probReal_univ,
      one_smul, sub_self]
  have hY_mem : ProbabilityTheory.MemOrliczPsi 1 Y P :=
    (three_div_two_sqrt_lambertW_bound hw hY_sp hY_mean).1
  let C : Ω → ℝ := fun _ ↦ P[X]
  have hC_mem : ProbabilityTheory.MemOrliczPsi 1 C P := by
    rw [ProbabilityTheory.memOrliczPsi_iff, ProbabilityTheory.eOrliczPsiNorm_const zero_lt_one]
    exact ENNReal.ofReal_ne_top
  have hX_eq : X = Y + C := by
    ext ω
    dsimp only [Y, C, Pi.add_apply]
    ring
  have hadd := ProbabilityTheory.eOrliczPsiNorm_add_le zero_lt_one le_rfl (X := Y) (Y := C)
    hY_sp.integrable.aestronglyMeasurable aestronglyMeasurable_const
  rw [← hX_eq] at hadd
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hY_mem, hC_mem⟩)) hadd

/-- For any centered sub-Poisson random variable `X` with variance proxy `v > 0`,
`‖X‖_{ψ₁} ≤ 4 * min (1 / W(1 / √v)) (1 / W(1 / v))`. -/
theorem psiOrliczNorm_one_le_four_mul_min_inv_lambertW {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hX : HasSubPoissonMGF X v P) (hmean : P[X] = 0) :
    ProbabilityTheory.psiOrliczNorm 1 X P ≤
      4 * min (1 / Real.lambertW (1 / Real.sqrt (v : ℝ))) (1 / Real.lambertW (1 / (v : ℝ))) := by
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  refine le_min ?_ ?_
  · have h2 := psiOrliczNorm_one_le_three_div_two_sqrt_lambertW hv hX hmean
    have hW_nonneg : 0 ≤ Real.lambertW (1 / Real.sqrt (v : ℝ)) :=
      Real.lambertW_nonneg (by positivity)
    have h4 : (3 / (2 * Real.sqrt (Real.log 2))) / Real.lambertW (1 / Real.sqrt (v : ℝ)) ≤
        4 * (1 / Real.lambertW (1 / Real.sqrt (v : ℝ))) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right three_div_two_sqrt_log_two_le_four hW_nonneg
    exact h2.trans h4
  · have h1 := psiOrliczNorm_one_le_exp_div_lambertW hv hX hmean
    have hW_nonneg : 0 ≤ Real.lambertW (1 / (v : ℝ)) :=
      Real.lambertW_nonneg (by positivity)
    have h4 : (Real.exp 1 / Real.log 2) / Real.lambertW (1 / (v : ℝ)) ≤
        4 * (1 / Real.lambertW (1 / (v : ℝ))) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right exp_one_div_log_two_le_four hW_nonneg
    exact h1.trans h4

/-- Any (possibly uncentered) sub-Poisson random variable on a probability space belongs to
`L^{ψ₁}(P)`. -/
theorem IsSubPoisson.memOrliczPsi_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : IsSubPoisson X P) :
    ProbabilityTheory.MemOrliczPsi 1 X P :=
  let ⟨_, hv⟩ := hX
  memOrliczPsi_one_of_hasSubPoissonMGF hv

end OrliczPsiOneBounds

end Papers.arxiv_2508_12103
