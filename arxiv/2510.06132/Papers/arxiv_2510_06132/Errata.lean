module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soufiane Atouani, Olivier Marchal, Julyan
   Arbel, "Optimal sub-Gaussian variance proxy for 3-mass distributions", arXiv:2510.06132,
   https://arxiv.org/abs/2510.06132. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06132.SymmetricThreeMass
public import Papers.arxiv_2510_06132.AsymmetricThreeMassRegime2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Source Counterexamples and Errata Witnesses

Genuine-carrier Lean 4 counterexamples (all realized on probability measures satisfying every
standing and local assumption) witnessing discrepancies in `arXiv:2510.06132`:

* `erratum_asymptInf_secondDeriv`: unbounded discrete law `sparseExpMeasure` on `ℕ` with
  `M_Y(λ) = o(λ^2)` yet `M_Y''(λ_k) ≥ 1/6` along `λ_k = (k+1)^3 - k^3 → +∞`.
* `erratum_prop01Zeros_eq_variance`: `threeMassMeasure 1 (1/12) (1/12)` at `s = 1/6 = Var` has
  a unique positive zero of `g_Y''` yet `g_Y(λ₀; s) < 0`.
* `erratum_lemmaNumber_zeroLoc`, `erratum_lemmaMerged_lt_variance`: `threeMassMeasure 1 (1/12)
  (1/12)` has zero positive zeros of `g_Y''` for `s = σ₁²(1/12) + 1` and `λ_2 < λ_c` at
  `(λ_c, s_c)`, while `threeMassMeasure 1 (1/100) (1/2)` has at most two positive zeros of `g_Y''`
  for every `s > 0` and no positive critical solution `(λ_0, σ_c^2)`, yet `g_Y(1/10; 1/10) < 0`
  for `0 < 1/10 < Var`.
* `erratum_theoSymmetric3mass_scale`, `erratum_symm_remarks`: missing `a^2` scale factor on
  `threeMassMeasure 2 (1/4) (1/4)`, `symmNp (1/12) 0 < 1`, and `g'(λ₀; 1/6) < 0`.
* `erratum_lambda_ordering`: negative roots of `asymN` at `(1/12, 1/12)` and `(1/100, 3/5)`.
* `erratum_theoRegime2_noPosZero_fails`, `erratum_theoRegime2_remark_moments`: Regime 2
  no-positive-zero failures at `(1/100, 1/2)` and `(1/100, 11/20)`, plus `(1/5, 1/5)` and
  Regime 2 witness `(1/16, 5/16)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal

namespace Papers.arxiv_2510_06132

section AsymptInfErratum

private lemma summable_exp_neg_mul_cube {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ ↦ Real.exp (-c * (k : ℝ) ^ 3)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_)
    (summable_geometric_of_lt_one (Real.exp_pos (-c)).le
      (Real.exp_lt_one_iff.mpr (by linarith)))
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  rcases k with _ | k
  · simp
  · have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    have hpow : (k + 1 : ℝ) ≤ (k + 1 : ℝ) ^ 3 := by nlinarith [sq_nonneg ((k + 1 : ℝ) - 1)]
    push_cast; nlinarith

private lemma summable_exp_neg_cube : Summable (fun k : ℕ ↦ Real.exp (-((k : ℝ) ^ 3))) := by
  simpa using summable_exp_neg_mul_cube one_pos

private lemma summable_exp_neg_half_cube :
    Summable (fun k : ℕ ↦ Real.exp (-((k : ℝ) ^ 3) / 2)) := by
  simpa [neg_div, div_eq_inv_mul] using
    summable_exp_neg_mul_cube (by norm_num : (0 : ℝ) < 1 / 2)

/-- Normalization constant `c = (∑' k : ℕ, exp (-k^3))⁻¹` for `sparseExpMeasure`. -/
@[expose] def sparseExpNormConst : ℝ := (∑' k : ℕ, Real.exp (-((k : ℝ) ^ 3)))⁻¹

/-- Unfolding lemma for `sparseExpNormConst`. -/
lemma sparseExpNormConst_def :
    sparseExpNormConst = (∑' k : ℕ, Real.exp (-((k : ℝ) ^ 3)))⁻¹ := rfl

private lemma sparseExpNormConst_denom_ge_one :
    (1 : ℝ) ≤ ∑' k : ℕ, Real.exp (-((k : ℝ) ^ 3)) := by
  simpa using summable_exp_neg_cube.le_tsum 0 (fun _ _ ↦ (Real.exp_pos _).le)

private lemma sparseExpNormConst_pos : 0 < sparseExpNormConst := by
  rw [sparseExpNormConst_def, inv_pos]; linarith [sparseExpNormConst_denom_ge_one]

/-- Unbounded discrete probability measure supported on `ℕ ⊂ ℝ` with weights proportional to
`exp (-k^3)`. -/
@[expose] def sparseExpMeasure : Measure ℝ := Measure.sum (fun k : ℕ ↦
  ENNReal.ofReal (sparseExpNormConst * Real.exp (-((k : ℝ) ^ 3))) • Measure.dirac (k : ℝ))

/-- Unfolding lemma for `sparseExpMeasure`. -/
lemma sparseExpMeasure_def : sparseExpMeasure = Measure.sum (fun k : ℕ ↦
    ENNReal.ofReal (sparseExpNormConst * Real.exp (-((k : ℝ) ^ 3))) • Measure.dirac (k : ℝ)) :=
  rfl

private lemma sparseExpMeasure_isProbabilityMeasure : IsProbabilityMeasure sparseExpMeasure := by
  refine ⟨?_⟩
  rw [sparseExpMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg sparseExpNormConst_pos.le
    (Real.exp_pos _).le) (summable_exp_neg_cube.mul_left sparseExpNormConst), tsum_mul_left,
    sparseExpNormConst_def, inv_mul_cancel₀ (by linarith [sparseExpNormConst_denom_ge_one]),
    ENNReal.ofReal_one]

private lemma sparseExpMeasure_real_singleton (j : ℕ) :
    sparseExpMeasure.real {(j : ℝ)} = sparseExpNormConst * Real.exp (-((j : ℝ) ^ 3)) := by
  rw [measureReal_def, sparseExpMeasure_def, Measure.sum_apply _ (measurableSet_singleton _)]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, Nat.cast_inj, mul_ite, mul_one,
    mul_zero]
  rw [tsum_eq_single j (fun _ hb ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hb)),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ENNReal.toReal_ofReal (mul_nonneg sparseExpNormConst_pos.le (Real.exp_pos _).le)]

private lemma sparseExp_exponent_bound (lam : ℝ) (k : ℕ) :
    lam * (k : ℝ) - (k : ℝ) ^ 3 ≤ max 0 lam * Real.sqrt (2 * max 0 lam) - (k : ℝ) ^ 3 / 2 := by
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases le_or_gt (k : ℝ) (Real.sqrt (2 * max 0 lam)) with hk | hk
  · linarith [(mul_le_mul_of_nonneg_right (le_max_right 0 lam) hk_nn).trans
      (mul_le_mul_of_nonneg_left hk (le_max_left 0 lam)),
      show (0 : ℝ) ≤ (k : ℝ) ^ 3 / 2 by positivity]
  · have hsqrt := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_max_left 0 lam))
    have hsq : 2 * max 0 lam < (k : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * max 0 lam)]
    have hprod : lam * (k : ℝ) ≤ (k : ℝ) ^ 3 / 2 := by nlinarith [le_max_right 0 lam]
    linarith [mul_nonneg (le_max_left 0 lam) (Real.sqrt_nonneg (2 * max 0 lam))]

private lemma sparseExp_summable_tilted (lam : ℝ) :
    Summable (fun k : ℕ ↦ Real.exp (lam * (k : ℝ) - (k : ℝ) ^ 3)) :=
  Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ by
    rw [← Real.exp_add, Real.exp_le_exp]; linarith [sparseExp_exponent_bound lam k])
    (summable_exp_neg_half_cube.mul_left (Real.exp (max 0 lam * Real.sqrt (2 * max 0 lam))))

private lemma sparseExp_summable_exp_mul (lam : ℝ) : Summable (fun k : ℕ ↦
    (sparseExpNormConst * Real.exp (-((k : ℝ) ^ 3))) * ‖Real.exp (lam * (k : ℝ))‖) :=
  ((sparseExp_summable_tilted lam).mul_left sparseExpNormConst).congr fun k ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_assoc, ← Real.exp_add]
    congr 1; congr 1; ring

private lemma sparseExp_integrableExpSet_id :
    integrableExpSet id sparseExpMeasure = Set.univ := by
  ext t; simp only [integrableExpSet, mem_ofPred_eq, mem_univ, iff_true]
  rw [sparseExpMeasure_def, integrable_sum_dirac_iff (fun _ ↦ ENNReal.ofReal_ne_top)]
  simpa [ENNReal.toReal_ofReal (mul_nonneg sparseExpNormConst_pos.le (Real.exp_pos _).le)] using
    sparseExp_summable_exp_mul t

private lemma sparseExp_integrable_id : Integrable id sparseExpMeasure := by
  rw [sparseExpMeasure_def, integrable_sum_dirac_iff (fun _ ↦ ENNReal.ofReal_ne_top)]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (sparseExp_summable_exp_mul 1)
  have hnn := mul_nonneg sparseExpNormConst_pos.le (Real.exp_pos (-((k : ℝ) ^ 3))).le
  simp only [id_eq, Real.norm_eq_abs, Nat.abs_cast, abs_of_pos (Real.exp_pos _), one_mul,
    ENNReal.toReal_ofReal hnn]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (k : ℝ)]) hnn

private lemma sparseExp_mgf_eq (lam : ℝ) : mgf id sparseExpMeasure lam =
    sparseExpNormConst * ∑' k : ℕ, Real.exp (lam * (k : ℝ) - (k : ℝ) ^ 3) := by
  have hnn (k : ℕ) := mul_nonneg sparseExpNormConst_pos.le (Real.exp_pos (-((k : ℝ) ^ 3))).le
  rw [mgf, sparseExpMeasure_def]; simp only [id_eq]
  rw [integral_sum_dirac_eq_tsum (f := fun x : ℝ ↦ Real.exp (lam * x))
    (fun _ ↦ ENNReal.ofReal_ne_top)
    (by simpa [ENNReal.toReal_ofReal (hnn _)] using sparseExp_summable_exp_mul lam)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hnn _)]; rw [← tsum_mul_left]
  exact tsum_congr fun k ↦ by rw [mul_assoc, ← Real.exp_add, add_comm, sub_eq_add_neg]

private lemma sparseExp_centeredCGF_nonneg (lam : ℝ) :
    0 ≤ centeredCGF id sparseExpMeasure lam := by
  have := sparseExpMeasure_isProbabilityMeasure
  have hexp := integrableExpSet_sub_mean_eq_univ sparseExp_integrableExpSet_id
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (lam * (x - sparseExpMeasure[id])))
      sparseExpMeasure :=
    show lam ∈ integrableExpSet (fun ω ↦ id ω - sparseExpMeasure[id]) sparseExpMeasure by
      rw [hexp]; trivial
  have hint_id' : Integrable (fun x : ℝ ↦ x) sparseExpMeasure := sparseExp_integrable_id
  have hint_sub := hint_id'.sub (integrable_const sparseExpMeasure[id])
  have h1 : (1 : ℝ) = ∫ x : ℝ, (1 + lam * (x - sparseExpMeasure[id])) ∂sparseExpMeasure := by
    rw [integral_add (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x ↦ lam * (x - sparseExpMeasure[id]))
        (integrable_const 1) (hint_sub.const_mul lam), integral_const, probReal_univ, smul_eq_mul,
      one_mul, integral_const_mul, integral_sub hint_id' (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul,
      show (∫ a : ℝ, a ∂sparseExpMeasure) = sparseExpMeasure[id] from rfl]
    ring
  rw [centeredCGF_def, cgf, ← Real.log_one]; refine Real.log_le_log one_pos ?_; rw [h1, mgf]
  exact integral_mono_ae ((integrable_const 1).add (hint_sub.const_mul lam)) hint_exp
    (ae_of_all _ fun x ↦ by
      change 1 + lam * (x - sparseExpMeasure[id]) ≤ Real.exp (lam * (x - sparseExpMeasure[id]))
      linarith [Real.add_one_le_exp (lam * (x - sparseExpMeasure[id]))])

private lemma sparseExp_centeredCGF_tendsto_zero :
    Tendsto (fun lam ↦ centeredCGF id sparseExpMeasure lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0) := by
  have := sparseExpMeasure_isProbabilityMeasure
  set C : ℝ := sparseExpNormConst * ∑' k : ℕ, Real.exp (-((k : ℝ) ^ 3) / 2)
  have hC_pos : 0 < C := mul_pos sparseExpNormConst_pos (by
    linarith [show (1 : ℝ) ≤ ∑' k : ℕ, Real.exp (-((k : ℝ) ^ 3) / 2) by
      simpa using summable_exp_neg_half_cube.le_tsum 0 (fun _ _ ↦ (Real.exp_pos _).le)])
  set M : ℝ := |sparseExpMeasure[id]|
  have hcgf_le (lam : ℝ) : centeredCGF id sparseExpMeasure lam ≤
      |Real.log C| + |lam| * Real.sqrt (2 * |lam|) + |lam| * M := by
    have hmem : lam ∈ integrableExpSet id sparseExpMeasure := by
      rw [sparseExp_integrableExpSet_id]; trivial
    have htsum : ∑' k : ℕ, Real.exp (lam * (k : ℝ) - (k : ℝ) ^ 3) ≤
        Real.exp (max 0 lam * Real.sqrt (2 * max 0 lam)) *
          ∑' k : ℕ, Real.exp (-((k : ℝ) ^ 3) / 2) := by
      rw [← tsum_mul_left]
      exact (sparseExp_summable_tilted lam).tsum_le_tsum (fun k ↦ by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [sparseExp_exponent_bound lam k]))
        (summable_exp_neg_half_cube.mul_left _)
    have hlog := Real.log_le_log (mgf_pos hmem) (show mgf id sparseExpMeasure lam ≤
        C * Real.exp (max 0 lam * Real.sqrt (2 * max 0 lam)) by
      rw [sparseExp_mgf_eq lam]
      exact (mul_le_mul_of_nonneg_left htsum sparseExpNormConst_pos.le).trans_eq
        (by dsimp [C]; ring))
    rw [Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmax : max 0 lam * Real.sqrt (2 * max 0 lam) ≤ |lam| * Real.sqrt (2 * |lam|) :=
      mul_le_mul (max_le (abs_nonneg lam) (le_abs_self lam)) (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (max_le (abs_nonneg lam) (le_abs_self lam)) (by norm_num)))
        (Real.sqrt_nonneg _) (abs_nonneg _)
    rw [centeredCGF_eq_cgf_sub hmem, cgf]
    linarith [le_abs_self (Real.log C), (neg_le_abs (lam * sparseExpMeasure[id])).trans_eq
      (abs_mul lam sparseExpMeasure[id])]
  have habs : Tendsto (abs : ℝ → ℝ) (atBot ⊔ atTop) atTop :=
    tendsto_sup.mpr ⟨tendsto_abs_atBot_atTop, tendsto_abs_atTop_atTop⟩
  have hlim : Tendsto (fun lam : ℝ ↦
      (|Real.log C| + |lam| * Real.sqrt (2 * |lam|) + |lam| * M) / lam ^ 2)
      (atBot ⊔ atTop) (𝓝 0) := by
    simpa only [add_zero] using (((((tendsto_const_nhds (x := |Real.log C|).div_atTop
      (tendsto_pow_atTop (by decide : 2 ≠ 0))).comp habs).add
      ((tendsto_const_nhds (x := Real.sqrt 2).div_atTop Real.tendsto_sqrt_atTop).comp habs)).add
      ((tendsto_const_nhds (x := M).div_atTop tendsto_id).comp habs))).congr' (by
      filter_upwards [habs.eventually_gt_atTop 0] with lam hlam
      have h2' : Real.sqrt 2 / Real.sqrt |lam| = (|lam| * Real.sqrt (2 * |lam|)) / lam ^ 2 := by
        rw [← mul_div_mul_right _ _ (Real.sqrt_pos.mpr hlam).ne', Real.mul_self_sqrt hlam.le,
          ← mul_div_mul_left _ _ hlam.ne', ← Real.sqrt_mul (by norm_num), ← pow_two, sq_abs]
      simp only [Function.comp_apply, id_eq]
      rw [sq_abs, h2', ← mul_div_mul_left M _ hlam.ne', ← pow_two, sq_abs, ← add_div, ← add_div])
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun lam ↦ div_nonneg (sparseExp_centeredCGF_nonneg lam) (sq_nonneg lam))
    (Eventually.of_forall fun lam ↦ div_le_div_of_nonneg_right (hcgf_le lam) (sq_nonneg lam))

private lemma sparseExp_tilted_lo {k j : ℕ} (hlt : j < k) :
    (((k + 1 : ℝ) ^ 3 - (k : ℝ) ^ 3) * (j : ℝ) - (j : ℝ) ^ 3) -
      (((k + 1 : ℝ) ^ 3 - (k : ℝ) ^ 3) * (k : ℝ) - (k : ℝ) ^ 3) ≤ -6 * ((k - j : ℕ) : ℝ) := by
  have hj_le : (j : ℝ) + 1 ≤ k := by exact_mod_cast (hlt : j + 1 ≤ k)
  have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hpos : 6 ≤ ((k + 1 : ℝ) ^ 3 - (k : ℝ) ^ 3) - ((k : ℝ) ^ 2 + k * j + j ^ 2) := by
    nlinarith
  rw [Nat.cast_sub hlt.le]; nlinarith [show (0 : ℝ) ≤ (k : ℝ) - j by linarith]

private lemma sparseExp_tilted_hi {k j : ℕ} (hgt : k + 1 < j) :
    (((k + 1 : ℝ) ^ 3 - (k : ℝ) ^ 3) * (j : ℝ) - (j : ℝ) ^ 3) -
      (((k + 1 : ℝ) ^ 3 - (k : ℝ) ^ 3) * (k : ℝ) - (k : ℝ) ^ 3) ≤
        -6 * ((j - (k + 1) : ℕ) : ℝ) := by
  have hj_ge : (k : ℝ) + 2 ≤ j := by exact_mod_cast hgt
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hneg : ((k + 1 : ℝ) ^ 3 - (k : ℝ) ^ 3) - (j ^ 2 + j * (k + 1) + (k + 1) ^ 2) ≤ -6 := by
    nlinarith
  rw [Nat.cast_sub hgt.le, Nat.cast_add, Nat.cast_one]
  nlinarith [show (0 : ℝ) ≤ (j : ℝ) - (k + 1) by linarith]

private lemma sparseExp_secondDeriv_ge (k : ℕ) :
    1 / 6 ≤
      iteratedDeriv 2 (centeredCGF id sparseExpMeasure) ((k + 1 : ℝ) ^ 3 - (k : ℝ) ^ 3) := by
  have := sparseExpMeasure_isProbabilityMeasure
  set lamk : ℝ := (k + 1 : ℝ) ^ 3 - (k : ℝ) ^ 3
  set Ek : ℝ := lamk * (k : ℝ) - (k : ℝ) ^ 3
  have hexp : integrableExpSet id sparseExpMeasure = Set.univ := sparseExp_integrableExpSet_id
  have hc_cgf : ContDiff ℝ ⊤ (cgf id sparseExpMeasure) := by
    rw [← contDiffOn_univ]
    exact (analyticOnNhd_cgf.mono (by rw [hexp, interior_univ])).contDiffOn uniqueDiffOn_univ
  have hc_lin : ContDiff ℝ ⊤ (fun t : ℝ ↦ t * sparseExpMeasure[id]) :=
    contDiff_id.mul contDiff_const
  have hv := variance_tilted_mul (X := id) (μ := sparseExpMeasure) (t := lamk)
    (by rw [hexp, interior_univ]; trivial)
  simp only [id_eq] at hv
  rw [show centeredCGF id sparseExpMeasure =
        cgf id sparseExpMeasure - fun t ↦ t * sparseExpMeasure[id] from
      funext fun t ↦ centeredCGF_eq_cgf_sub (by rw [hexp]; trivial),
    iteratedDeriv_sub (hc_cgf.contDiffAt.of_le (by simp)) (hc_lin.contDiffAt.of_le (by simp)),
    show iteratedDeriv 2 (fun t : ℝ ↦ t * sparseExpMeasure[id]) lamk = 0 by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun t : ℝ ↦ t * sparseExpMeasure[id]) = fun _ ↦ sparseExpMeasure[id] from
          funext fun _ ↦ by simp, deriv_const'], sub_zero, ← hv]
  set ν : Measure ℝ := sparseExpMeasure.tilted (fun x ↦ lamk * x)
  have hmem2 : MemLp id 2 ν := memLp_tilted_mul (by rw [hexp, interior_univ]; trivial) 2
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_tilted
    (show lamk ∈ integrableExpSet id sparseExpMeasure by rw [hexp]; trivial)
  have hvar : Var[id; ν] = ∫ x, (x - ν[id]) ^ 2 ∂ν :=
    variance_eq_integral hmem2.aestronglyMeasurable.aemeasurable
  have hint_sq : Integrable (fun x : ℝ ↦ (x - ν[id]) ^ 2) ν :=
    (((hmem2.sub (memLp_const ν[id])).norm_rpow_div 2).integrable
      (by rw [ENNReal.div_self (by norm_num) (by norm_num)])).congr
      (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs])
  set f : ℕ → ℝ := fun n ↦ Real.exp ((lamk * (n : ℝ) - (n : ℝ) ^ 3) - Ek)
  have hsum_f : Summable f := ((sparseExp_summable_tilted lamk).mul_left (Real.exp (-Ek))).congr
    fun n ↦ by dsimp [f]; rw [← Real.exp_add]; congr 1; ring
  have hmgf_eq : mgf id sparseExpMeasure lamk =
      sparseExpNormConst * (Real.exp Ek * ∑' n : ℕ, f n) := by
    rw [sparseExp_mgf_eq lamk]; congr 1; rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by dsimp [f]; rw [← Real.exp_add]; congr 1; ring
  have hexp_pow (m : ℕ) : Real.exp (-6 * (m : ℝ)) ≤ (1 / 4 : ℝ) ^ m := by
    have he6 : (64 : ℝ) < Real.exp 6 := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, show (6 : ℝ) = ((6 : ℕ) : ℝ) * 1 by norm_num,
        Real.exp_nat_mul]
      exact pow_lt_pow_left₀ (by linarith [Real.add_one_lt_exp (one_ne_zero)]) (by positivity)
        (by decide)
    rw [mul_comm (-6 : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le
      (by rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith) m
  have hgeom : HasSum (fun d : ℕ ↦ (1 / 4 : ℝ) ^ (d + 1)) (1 / 3) := by
    rw [show (1 / 3 : ℝ) = (1 / 4 : ℝ) * (1 - 1 / 4)⁻¹ by norm_num]
    simpa [pow_succ'] using
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
        (1 / 4 : ℝ)
  have hsum_le_three : ∑' n : ℕ, f n ≤ 3 := by
    have hsplit : ∑' n : ℕ, f n =
        (∑ n ∈ Finset.range k, f n) + f k + f (k + 1) + ∑' d : ℕ, f (d + (k + 2)) := by
      rw [← Finset.sum_range_succ, ← Finset.sum_range_succ]
      exact (hsum_f.sum_add_tsum_nat_add (k + 2)).symm
    have hfk : f k = 1 := by dsimp [f, Ek]; simp
    have hfk1 : f (k + 1) = 1 := by
      dsimp [f, Ek, lamk]; convert Real.exp_zero; push_cast; ring
    have hlo : ∑ n ∈ Finset.range k, f n ≤ 1 / 3 := calc
      ∑ n ∈ Finset.range k, f n
        ≤ ∑ n ∈ Finset.range k, (1 / 4 : ℝ) ^ (k - n) := Finset.sum_le_sum fun n hn ↦
          (Real.exp_le_exp.mpr (sparseExp_tilted_lo (Finset.mem_range.mp hn))).trans
            (hexp_pow (k - n))
      _ = ∑ d ∈ Finset.range k, (1 / 4 : ℝ) ^ (d + 1) := by
          refine Finset.sum_bij (fun n _ ↦ k - n - 1) (fun n hn ↦ ?_)
            (fun n₁ hn₁ n₂ hn₂ _ ↦ ?_) (fun d hd ↦ ?_) (fun n hn ↦ ?_) <;>
            rw [Finset.mem_range] at * <;> [omega; omega;
              exact ⟨k - d - 1, Finset.mem_range.mpr (by omega), by omega⟩; (congr 1; omega)]
      _ ≤ 1 / 3 := hgeom.tsum_eq ▸ hgeom.summable.sum_le_tsum (Finset.range k)
          (fun _ _ ↦ by positivity)
    have hhi : ∑' d : ℕ, f (d + (k + 2)) ≤ 1 / 3 := hgeom.tsum_eq ▸
      ((summable_nat_add_iff (k + 2)).mpr hsum_f).tsum_le_tsum (fun d ↦ by
        have hb := sparseExp_tilted_hi (k := k) (j := d + (k + 2)) (by omega)
        rw [show d + (k + 2) - (k + 1) = d + 1 by omega] at hb
        exact (Real.exp_le_exp.mpr hb).trans (hexp_pow (d + 1))) hgeom.summable
    linarith
  have hsum_f_pos : 0 < ∑' n : ℕ, f n :=
    lt_of_lt_of_le (Real.exp_pos _) (hsum_f.le_tsum k (fun _ _ ↦ (Real.exp_pos _).le))
  have hreal_eq (j : ℕ) (hj : lamk * (j : ℝ) - (j : ℝ) ^ 3 = Ek) :
      ν.real {(j : ℝ)} = 1 / ∑' n : ℕ, f n := by
    rw [measureReal_def]
    change (sparseExpMeasure.tilted (fun x ↦ lamk * id x) {(j : ℝ)}).toReal = _
    have hmgf_pos : 0 ≤ mgf id sparseExpMeasure lamk := by
      rw [hmgf_eq]; exact mul_nonneg sparseExpNormConst_pos.le
        (mul_nonneg (Real.exp_pos _).le hsum_f_pos.le)
    rw [tilted_mul_apply_eq_ofReal_integral_mgf, ENNReal.toReal_ofReal (setIntegral_nonneg
      (measurableSet_singleton _) fun _ _ ↦ div_nonneg (Real.exp_pos _).le hmgf_pos),
      integral_singleton, smul_eq_mul, sparseExpMeasure_real_singleton, hmgf_eq]
    simp only [id_eq]
    rw [mul_div_assoc', mul_assoc sparseExpNormConst,
      show Real.exp (-((j : ℝ) ^ 3)) * Real.exp (lamk * (j : ℝ)) = Real.exp Ek by
        rw [← Real.exp_add, add_comm, ← hj, sub_eq_add_neg]]
    field_simp [sparseExpNormConst_pos.ne', (Real.exp_pos Ek).ne', hsum_f_pos.ne']
  have hk_prob : 1 / 3 ≤ ν.real {(k : ℝ)} := by
    rw [hreal_eq k rfl]; exact one_div_le_one_div_of_le hsum_f_pos hsum_le_three
  have hk1_prob : 1 / 3 ≤ ν.real {(k + 1 : ℝ)} := by
    rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl,
      hreal_eq (k + 1) (by dsimp [lamk, Ek]; push_cast; ring)]
    exact one_div_le_one_div_of_le hsum_f_pos hsum_le_three
  let S : Finset ℝ := {(k : ℝ), (k + 1 : ℝ)}
  have hS_val : ∫ x in S, (x - ν[id]) ^ 2 ∂ν = ν.real {(k : ℝ)} * ((k : ℝ) - ν[id]) ^ 2 +
      ν.real {(k + 1 : ℝ)} * ((k + 1 : ℝ) - ν[id]) ^ 2 := by
    rw [setIntegral_finset S hint_sq.integrableOn]; dsimp [S]; rw [Finset.sum_pair (by linarith)]
  linarith [hvar, setIntegral_le_integral (s := (S : Set ℝ)) hint_sq
    (ae_of_all _ fun _ ↦ sq_nonneg _), hS_val,
    show 1 / 2 ≤ ((k : ℝ) - ν[id]) ^ 2 + ((k + 1 : ℝ) - ν[id]) ^ 2 by
      nlinarith [sq_nonneg ((k : ℝ) + 1 / 2 - ν[id])],
    mul_le_mul_of_nonneg_right hk_prob (sq_nonneg ((k : ℝ) - ν[id])),
    mul_le_mul_of_nonneg_right hk1_prob (sq_nonneg ((k + 1 : ℝ) - ν[id]))]

/-- Counterexample to the universal second-derivative limit in the asymptotics proposition:
`sparseExpMeasure` is a probability measure with `integrableExpSet = Set.univ`, smooth centered
CGF satisfying `M_Y(λ) = o(λ^2)` as `|λ| → ∞`, yet `M_Y''(λ_k) ≥ 1/6` along `λ_k = (k+1)^3 - k^3`,
so `g_Y''(λ; s)` fails to converge to `s` for every `s : ℝ`. -/
theorem erratum_asymptInf_secondDeriv :
    IsProbabilityMeasure sparseExpMeasure ∧
      integrableExpSet (fun x : ℝ ↦ x - sparseExpMeasure[id]) sparseExpMeasure = Set.univ ∧
      ContDiff ℝ ⊤ (centeredCGF id sparseExpMeasure) ∧
      Tendsto (fun lam ↦ centeredCGF id sparseExpMeasure lam / lam ^ 2)
        (atBot ⊔ atTop) (𝓝 0) ∧
      (∀ k : ℕ, 1 ≤ k →
        1 / 6 ≤ iteratedDeriv 2 (centeredCGF id sparseExpMeasure)
          ((k + 1 : ℝ) ^ 3 - (k : ℝ) ^ 3)) ∧
      (∀ s : ℝ, ¬ Tendsto (iteratedDeriv 2 (gFun id sparseExpMeasure s))
        (atBot ⊔ atTop) (𝓝 s)) := by
  have := sparseExpMeasure_isProbabilityMeasure
  have hexp := integrableExpSet_sub_mean_eq_univ sparseExp_integrableExpSet_id
  refine ⟨this, hexp, contDiff_centeredCGF hexp, sparseExp_centeredCGF_tendsto_zero,
    fun k _ ↦ sparseExp_secondDeriv_ge k, fun s htend ↦ ?_⟩
  have hcgf_lim : Tendsto (iteratedDeriv 2 (centeredCGF id sparseExpMeasure)) atTop (𝓝 0) := by
    rw [show iteratedDeriv 2 (centeredCGF id sparseExpMeasure) =
        fun lam ↦ s - iteratedDeriv 2 (gFun id sparseExpMeasure s) lam from
      funext fun lam ↦ by rw [iteratedDeriv_two_gFun hexp s lam]; ring]
    simpa only [sub_self] using (tendsto_const_nhds (x := s)).sub (htend.mono_left le_sup_right)
  have hlamk : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ) ^ 3 - (k : ℝ) ^ 3) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith [sq_nonneg ((k : ℝ) - 1)])
      tendsto_natCast_atTop_atTop
  have hge := ge_of_tendsto (hcgf_lim.comp hlamk) (Eventually.of_forall sparseExp_secondDeriv_ge)
  norm_num at hge

end AsymptInfErratum

section SymmetricErrata

/-- Counterexample to the zero-or-one-zeros proposition at equality `σ^2 = Var[Y]`: for
`threeMassMeasure 1 (1/12) (1/12)` with `s = 1/6 = Var[id]`, `g_Y''(·; s)` has a unique positive
zero, yet `g_Y(λ₀(1/12); 1/6) < 0`. -/
theorem erratum_prop01Zeros_eq_variance :
    IsProbabilityMeasure (threeMassMeasure 1 (1 / 12) (1 / 12)) ∧
      integrableExpSet (fun x : ℝ ↦ x - (threeMassMeasure 1 (1 / 12) (1 / 12))[id])
        (threeMassMeasure 1 (1 / 12) (1 / 12)) = Set.univ ∧
      Tendsto (fun lam ↦ centeredCGF id (threeMassMeasure 1 (1 / 12) (1 / 12)) lam / lam ^ 2)
        (atBot ⊔ atTop) (𝓝 0) ∧
      Var[id; threeMassMeasure 1 (1 / 12) (1 / 12)] = 1 / 6 ∧
      (∃! lam : ℝ, 0 < lam ∧
        iteratedDeriv 2 (gFun id (threeMassMeasure 1 (1 / 12) (1 / 12)) (1 / 6)) lam = 0) ∧
      gFun id (threeMassMeasure 1 (1 / 12) (1 / 12)) (1 / 6) (symmLambdaZero (1 / 12)) < 0 := by
  set μ := threeMassMeasure 1 (1 / 12) (1 / 12)
  have ⟨hp0, hp16, hp12⟩ :
      (0 : ℝ) < 1 / 12 ∧ (1 / 12 : ℝ) < 1 / 6 ∧ (1 / 12 : ℝ) ≤ 1 / 2 := by norm_num
  have hprob := isProbabilityMeasure_threeMassMeasure (a := 1) hp0.le hp0.le (by norm_num)
  have hasy := asymptInf_threeMass_symm hp0.le hp12 (1 / 6)
  have hvar : Var[id; μ] = 1 / 6 := by
    rw [variance_id_threeMassMeasure_symm 1 hp0.le hp12]; norm_num
  have hs_hi : (1 / 6 : ℝ) < symmSigmaOneSq (1 / 12) := by
    linarith [(symmSigmaOneSq_bounds hp0 hp16).1]
  obtain ⟨_, hz2, _, _, _, hiff⟩ := iteratedDeriv_two_gFun_zeros_and_sign hp0 hp16
    (by norm_num : 2 * (1 / 12 : ℝ) ≤ 1 / 6) hs_hi
  obtain ⟨hc1, _, hl1_nn, _, _, hl0_lt, _⟩ := symmLambda1_symmLambda2_props hp0 hp16
    (by norm_num : 2 * (1 / 12 : ℝ) ≤ 1 / 6) hs_hi.le
  have hl1_eq0 : symmLambda1 (1 / 12) (1 / 6) = 0 := by
    have hsqrt : Real.sqrt ((1 - 2 * (1 / 12 : ℝ)) ^ 2 - 4 * (1 - 4 * (1 / 12)) * (1 / 6)) =
        1 / 2 := by
      rw [show (1 - 2 * (1 / 12 : ℝ)) ^ 2 - 4 * (1 - 4 * (1 / 12)) * (1 / 6) = (1 / 2) ^ 2 by
        norm_num, Real.sqrt_sq (by norm_num)]
    rw [← Real.arcosh_cosh hl1_nn, show Real.cosh (symmLambda1 (1 / 12) (1 / 6)) = 1 by
      rw [hc1, hsqrt]; norm_num, Real.arcosh_zero]
  have huniq : ∃! lam : ℝ, 0 < lam ∧ iteratedDeriv 2 (gFun id μ (1 / 6)) lam = 0 :=
    ⟨symmLambda2 (1 / 12) (1 / 6), ⟨(symmLambdaZero_pos hp0 hp16).trans_le hl0_lt, hz2⟩,
      fun lam ⟨hlam, heq⟩ ↦ (hiff lam hlam).mp heq |>.resolve_left (by linarith [hl1_eq0])⟩
  have hns := not_isStrictlySubgaussian_of_lt_one_sixth one_pos hp0 hp16 (HasLaw.id (μ := μ))
  have hneg := (hns.1 (symmLambdaZero (1 / 12)) ⟨symmLambdaZero_pos hp0 hp16, le_rfl⟩).2
  norm_num at hneg; exact ⟨hprob, hasy.1, hasy.2.1, hvar, huniq, hneg⟩

/-- Counterexample to the two-zeros half-line lemma: on `threeMassMeasure 1 (1/12) (1/12)`,
`g_Y''(·; s)` has no positive zeros when `s = σ₁²(1/12) + 1 > Var`, and at the critical solution
`(λ_c, s_c)`, `g_Y''(·; s_c)` has exact positive zeros `0 < λ_1 < λ_2` yet `λ_2 < λ_c`,
refuting `λ_c ∈ (λ_1, λ_2)`. -/
theorem erratum_lemmaNumber_zeroLoc :
    IsProbabilityMeasure (threeMassMeasure 1 (1 / 12) (1 / 12)) ∧
      Var[id; threeMassMeasure 1 (1 / 12) (1 / 12)] < symmSigmaOneSq (1 / 12) + 1 ∧
      (∀ lam > 0, iteratedDeriv 2
        (gFun id (threeMassMeasure 1 (1 / 12) (1 / 12)) (symmSigmaOneSq (1 / 12) + 1)) lam ≠ 0) ∧
      ∃ lc sc : ℝ, 0 < lc ∧ Var[id; threeMassMeasure 1 (1 / 12) (1 / 12)] < sc ∧
        sc < symmSigmaOneSq (1 / 12) ∧ 0 < symmLambda1 (1 / 12) sc ∧
        symmLambda1 (1 / 12) sc < symmLambda2 (1 / 12) sc ∧
        (∀ lam > 0, iteratedDeriv 2 (gFun id (threeMassMeasure 1 (1 / 12) (1 / 12)) sc) lam = 0 ↔
          lam = symmLambda1 (1 / 12) sc ∨ lam = symmLambda2 (1 / 12) sc) ∧
        gFun id (threeMassMeasure 1 (1 / 12) (1 / 12)) sc lc = 0 ∧
        deriv (gFun id (threeMassMeasure 1 (1 / 12) (1 / 12)) sc) lc = 0 ∧
        IsLocalMin (gFun id (threeMassMeasure 1 (1 / 12) (1 / 12)) sc) lc ∧
        symmLambda2 (1 / 12) sc < lc ∧
        ¬ (symmLambda1 (1 / 12) sc < lc ∧ lc < symmLambda2 (1 / 12) sc) := by
  set μ := threeMassMeasure 1 (1 / 12) (1 / 12)
  have ⟨hp0, hp16, hp12⟩ :
      (0 : ℝ) < 1 / 12 ∧ (1 / 12 : ℝ) < 1 / 6 ∧ (1 / 12 : ℝ) ≤ 1 / 2 := by norm_num
  have hprob := isProbabilityMeasure_threeMassMeasure (a := 1) hp0.le hp0.le (by norm_num)
  have hvar : Var[id; μ] = 2 * (1 / 12 : ℝ) := by
    dsimp [μ]; rw [variance_id_threeMassMeasure_symm 1 hp0.le hp12]; norm_num
  have hs_hi_gt : Var[id; μ] < symmSigmaOneSq (1 / 12) + 1 := by
    linarith [(symmSigmaOneSq_bounds hp0 hp16).1, hvar]
  have hno_hi : ∀ lam > 0, iteratedDeriv 2 (gFun id μ (symmSigmaOneSq (1 / 12) + 1)) lam ≠ 0 := by
    have ⟨hanti, hmono⟩ :=
      iteratedDeriv_two_gFun_mono_lt_one_sixth hp0 hp16 (symmSigmaOneSq (1 / 12) + 1)
    have hm : iteratedDeriv 2 (gFun id μ (symmSigmaOneSq (1 / 12) + 1))
        (symmLambdaZero (1 / 12)) = 1 := by
      rw [iteratedDeriv_two_gFun_symmLambdaZero hp0 hp16]; ring
    have hl0 := symmLambdaZero_pos hp0 hp16
    intro lam hlam
    rcases le_total lam (symmLambdaZero (1 / 12)) with h | h
    · linarith [hanti.antitoneOn ⟨hlam.le, h⟩ ⟨hl0.le, le_rfl⟩ h]
    · linarith [hmono.monotoneOn le_rfl h h]
  obtain ⟨⟨lc, sc⟩, ⟨hlc_pos, _, hgc, hdc, _, hsc_gt, hsc_lt, _⟩, _⟩ :=
    existsUnique_symmCrit_pos hp0 hp16
  obtain ⟨hz1, hz2, _, _, _, hiff⟩ :=
    iteratedDeriv_two_gFun_zeros_and_sign hp0 hp16 hsc_gt.le hsc_lt
  obtain ⟨_, _, _, hl1_pos, _, _, hstrict⟩ :=
    symmLambda1_symmLambda2_props hp0 hp16 hsc_gt.le hsc_lt.le
  have hl12 : symmLambda1 (1 / 12) sc < symmLambda2 (1 / 12) sc :=
    (hstrict hsc_lt).1.trans (hstrict hsc_lt).2
  have hasy := asymptInf_threeMass_symm hp0.le hp12 sc
  have hpt := lemmaNumber_pointwise_pos hasy.1 hasy.2.1 (hvar ▸ hsc_gt)
    ⟨symmLambda1 (1 / 12) sc, symmLambda2 (1 / 12) sc, fun lam hlam heq ↦ (hiff lam hlam).mp heq⟩
    lc hlc_pos ⟨hgc, hdc⟩
  have hl2_lt_lc : symmLambda2 (1 / 12) sc < lc :=
    hpt.2.2.2 (symmLambda1 (1 / 12) sc) (symmLambda2 (1 / 12) sc) (hl1_pos hsc_gt) hl12 hz1 hz2
  refine ⟨hprob, hs_hi_gt, hno_hi, lc, sc, hlc_pos, hvar ▸ hsc_gt, hsc_lt, hl1_pos hsc_gt, hl12,
    hiff, hgc, hdc, hpt.1, hl2_lt_lc, fun h ↦ by linarith [h.2]⟩

/-- Counterexample to the omitted `a^2` scale factor in the symmetric 3-mass theorem: for
`threeMassMeasure 2 (1/4) (1/4)` (`a = 2`, `p = 1/4`), both `Var` and `optimalVarianceProxy` equal
`2`, not `2 * p = 1/2`. -/
theorem erratum_theoSymmetric3mass_scale :
    IsProbabilityMeasure (threeMassMeasure 2 (1 / 4) (1 / 4)) ∧
      Var[id; threeMassMeasure 2 (1 / 4) (1 / 4)] = 2 ∧
      optimalVarianceProxy id (threeMassMeasure 2 (1 / 4) (1 / 4)) = 2 ∧
      (2 : ℝ) ≠ 2 * (1 / 4) := by
  have hprob := isProbabilityMeasure_threeMassMeasure (a := 2) (p₁ := 1 / 4) (p₂ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have ⟨_, hvar, hopt⟩ := symmThreeMass_strict_of_ge_one_sixth (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (1 / 6 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (HasLaw.id (μ := threeMassMeasure 2 (1 / 4) (1 / 4)))
  norm_num at hvar hopt; exact ⟨hprob, hvar, hopt, by norm_num⟩

/-- Counterexamples to two sign remarks in the symmetric 3-mass derivation: `symmNp (1/12) 0 < 1`,
and `g'(λ₀; s) < 0` at `s = 1/6 = 2p` as well as for some `s ∈ (2p, σ₁²(1/12))`. -/
theorem erratum_symm_remarks :
    symmNp (1 / 12) 0 < 1 ∧
      deriv (gFun id (threeMassMeasure 1 (1 / 12) (1 / 12)) (1 / 6))
        (symmLambdaZero (1 / 12)) < 0 ∧
      ∃ s : ℝ, 2 * (1 / 12 : ℝ) < s ∧ s < symmSigmaOneSq (1 / 12) ∧
        deriv (gFun id (threeMassMeasure 1 (1 / 12) (1 / 12)) s)
          (symmLambdaZero (1 / 12)) < 0 := by
  set μ := threeMassMeasure 1 (1 / 12) (1 / 12)
  have ⟨hp0, hp16, hp12⟩ :
      (0 : ℝ) < 1 / 12 ∧ (1 / 12 : ℝ) < 1 / 6 ∧ (1 / 12 : ℝ) ≤ 1 / 2 := by norm_num
  have := isProbabilityMeasure_threeMassMeasure (a := 1) hp0.le hp0.le (by norm_num)
  have hns := not_isStrictlySubgaussian_of_lt_one_sixth one_pos hp0 hp16 (HasLaw.id (μ := μ))
  have hd_at_16 : deriv (gFun id μ (1 / 6)) (symmLambdaZero (1 / 12)) < 0 := by
    have h := (hns.1 (symmLambdaZero (1 / 12)) ⟨symmLambdaZero_pos hp0 hp16, le_rfl⟩).1
    norm_num at h; exact h
  set l0 := symmLambdaZero (1 / 12)
  have hl0_pos : 0 < l0 := symmLambdaZero_pos hp0 hp16
  set δ : ℝ :=
    min ((symmSigmaOneSq (1 / 12) - 1 / 6) / 2) ((-deriv (gFun id μ (1 / 6)) l0) / (2 * l0))
  have hδ_pos : 0 < δ := lt_min (by linarith [(symmSigmaOneSq_bounds hp0 hp16).1])
    (div_pos (neg_pos.mpr hd_at_16) (by positivity))
  have hd1 : δ ≤ (symmSigmaOneSq (1 / 12) - 1 / 6) / 2 := min_le_left _ _
  refine ⟨by rw [symmNp_zero]; norm_num, hd_at_16, 1 / 6 + δ, by linarith, by linarith, ?_⟩
  rw [deriv_gFun_symm hp0.le hp12 (1 / 6 + δ) l0]
  have h16 := deriv_gFun_symm hp0.le hp12 (1 / 6) l0
  have hmul : l0 * δ ≤ -deriv (gFun id μ (1 / 6)) l0 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hl0_pos.le).trans_eq
      (by field_simp [hl0_pos.ne'])
  linarith

end SymmetricErrata

section AsymmetricErrata

private lemma continuous_asymN (p₁ p₂ : ℝ) : Continuous (asymN p₁ p₂) := by
  rw [show asymN p₁ p₂ = fun lam ↦ (1 - p₁ - p₂) *
      (p₁ * Real.exp (-lam) + p₂ * Real.exp lam + (1 - p₁ - p₂)) +
      8 * p₁ * p₂ - 2 * (1 - p₁ - p₂) ^ 2 from funext fun lam ↦ by rw [asymN_def, asymU0_def]]
  fun_prop

private lemma asymN_pos_of_quad_poly {p₁ p₂ : ℝ}
    (hge : ∀ x ≥ 1, 0 < asymP p₁ p₂ x) (lam : ℝ) (hlam : 0 ≤ lam) : 0 < asymN p₁ p₂ lam := by
  have hP := hge (Real.exp lam) (Real.one_le_exp hlam)
  rw [← exp_mul_asymN] at hP; exact pos_of_mul_pos_right hP (Real.exp_pos lam).le

/-- Counterexamples to the asymmetric root-ordering lemma: `(1/12, 1/12)` satisfies all hypotheses
yet has a strictly negative root of `asymN`, and `(1/100, 3/5)` satisfies all hypotheses yet has
`asymN > 0` everywhere on `[0, ∞)` and exactly two distinct strictly negative roots. -/
theorem erratum_lambda_ordering :
    (IsProbabilityMeasure (threeMassMeasure 1 (1 / 12) (1 / 12)) ∧
      (1 / 12 : ℝ) ∈ Ioo 0 1 ∧ (1 / 12 : ℝ) ≤ 1 / 12 ∧
      16 * (1 / 12 : ℝ) * (1 / 12) < (1 - 1 / 12 - 1 / 12) ^ 2 ∧
      ∃ lam < 0, asymN (1 / 12) (1 / 12) lam = 0) ∧
    (IsProbabilityMeasure (threeMassMeasure 1 (1 / 100) (3 / 5)) ∧
      (1 / 100 : ℝ) ∈ Ioo 0 1 ∧ (3 / 5 : ℝ) ∈ Ioo 0 1 ∧ (1 / 100 : ℝ) ≤ 3 / 5 ∧
      16 * (1 / 100 : ℝ) * (3 / 5) < (1 - 1 / 100 - 3 / 5) ^ 2 ∧
      (∀ lam ≥ 0, 0 < asymN (1 / 100) (3 / 5) lam) ∧
      ∃ lam₁ lam₂ : ℝ, lam₁ < lam₂ ∧ lam₂ < 0 ∧
        asymN (1 / 100) (3 / 5) lam₁ = 0 ∧ asymN (1 / 100) (3 / 5) lam₂ = 0 ∧
        ∀ lam : ℝ, asymN (1 / 100) (3 / 5) lam = 0 → lam = lam₁ ∨ lam = lam₂) := by
  refine ⟨⟨isProbabilityMeasure_threeMassMeasure (by norm_num) (by norm_num) (by norm_num),
      ⟨by norm_num, by norm_num⟩, le_rfl, by norm_num, ?_⟩,
    ⟨isProbabilityMeasure_threeMassMeasure (by norm_num) (by norm_num) (by norm_num),
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, ?_, ?_⟩⟩
  · have hN0 : asymN (1 / 12) (1 / 12) 0 < 0 := by rw [asymN_def, asymU0_zero]; norm_num
    have he5 : (32 : ℝ) < Real.exp 5 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num,
        Real.exp_nat_mul]
      exact pow_lt_pow_left₀ (by linarith [Real.add_one_lt_exp (one_ne_zero)]) (by positivity)
        (by decide)
    have hN5 : 0 < asymN (1 / 12) (1 / 12) (-5) := by
      rw [asymN_def, asymU0_def]; nlinarith [Real.exp_pos (-5 : ℝ)]
    obtain ⟨lam, hmem, heq⟩ := intermediate_value_Icc' (by norm_num : (-5 : ℝ) ≤ 0)
      (continuous_asymN _ _).continuousOn ⟨hN0.le, hN5.le⟩
    exact ⟨lam, lt_of_le_of_ne hmem.2 fun h0 ↦ hN0.ne (h0 ▸ heq), heq⟩
  · exact asymN_pos_of_quad_poly fun x hx ↦ by rw [asymP_def]; nlinarith [sq_nonneg (x - 1)]
  · set a := Real.log (1 / 100 : ℝ); set b := Real.log (1 / 10 : ℝ)
    have hNa : 0 < asymN (1 / 100) (3 / 5) a := pos_of_mul_pos_right (by
      rw [exp_mul_asymN, asymP_def, Real.exp_log (by norm_num)]; norm_num) (Real.exp_pos a).le
    have hNb : asymN (1 / 100) (3 / 5) b < 0 := neg_of_mul_neg_right (by
      rw [exp_mul_asymN, asymP_def, Real.exp_log (by norm_num)]; norm_num) (Real.exp_pos b).le
    have hN0 : 0 < asymN (1 / 100) (3 / 5) 0 := by rw [asymN_def, asymU0_zero]; norm_num
    obtain ⟨lam₁, h1_mem, h1_eq⟩ := intermediate_value_Icc'
      (Real.log_lt_log (by norm_num) (by norm_num)).le
      (continuous_asymN _ _).continuousOn ⟨hNb.le, hNa.le⟩
    obtain ⟨lam₂, h2_mem, h2_eq⟩ := intermediate_value_Icc
      (Real.log_neg (by norm_num) (by norm_num)).le
      (continuous_asymN _ _).continuousOn ⟨hNb.le, hN0.le⟩
    have hlam1_lt_b : lam₁ < b := lt_of_le_of_ne h1_mem.2 fun h ↦ hNb.ne (h ▸ h1_eq)
    have hb_lt_lam2 : b < lam₂ := lt_of_le_of_ne h2_mem.1 fun h ↦ hNb.ne (h.symm ▸ h2_eq)
    refine ⟨lam₁, lam₂, hlam1_lt_b.trans hb_lt_lam2,
      lt_of_le_of_ne h2_mem.2 fun h ↦ hN0.ne' (h ▸ h2_eq), h1_eq, h2_eq, fun lam hlam ↦ ?_⟩
    set r₁ := Real.exp lam₁; set r₂ := Real.exp lam₂; set x := Real.exp lam
    have hP1 : asymP (1 / 100) (3 / 5) r₁ = 0 := by rw [← exp_mul_asymN, h1_eq, mul_zero]
    have hP2 : asymP (1 / 100) (3 / 5) r₂ = 0 := by rw [← exp_mul_asymN, h2_eq, mul_zero]
    have hPx : asymP (1 / 100) (3 / 5) x = 0 := by rw [← exp_mul_asymN, hlam, mul_zero]
    rw [asymP_def] at hP1 hP2 hPx
    have hsum : (3 / 5 : ℝ) * (1 - 1 / 100 - 3 / 5) * (r₁ + r₂) +
        (8 * (1 / 100) * (3 / 5) - (1 - 1 / 100 - 3 / 5) ^ 2) = 0 :=
      (mul_eq_zero.mp (by linear_combination hP1 - hP2 : (r₁ - r₂) * _ = 0)).resolve_left
        (sub_ne_zero.mpr (Real.exp_lt_exp.mpr (hlam1_lt_b.trans hb_lt_lam2)).ne)
    have hfac : ((3 / 5 : ℝ) * (1 - 1 / 100 - 3 / 5)) * ((x - r₁) * (x - r₂)) = 0 := by
      linear_combination hPx - hP1 - (x - r₁) * hsum
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (by norm_num)) with h | h <;>
      [left; right] <;> exact Real.exp_injective (sub_eq_zero.mp h)

private lemma asymCritProxy_pos_of_nonneg {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hp₁₂ : p₁ + p₂ < 1) {lam : ℝ} (hlam : 0 < lam) :
    0 < (asymU1 p₁ p₂ lam / asymU0 p₁ p₂ lam - (p₂ - p₁)) / lam := by
  have := isProbabilityMeasure_threeMassMeasure (a := 1) hp₁.le hp₂.le hp₁₂.le
  have hexp := integrableExpSet_sub_mean_threeMassMeasure 1 hp₁.le hp₂.le hp₁₂.le
  have hd_mono : StrictMono (deriv (centeredCGF id (threeMassMeasure 1 p₁ p₂))) :=
    strictMono_of_deriv_pos fun t ↦ by
      rw [← iteratedDeriv_one, ← iteratedDeriv_succ']
      have h0 := iteratedDeriv_two_gFun (X := id) hexp 0 t
      have h1 := iteratedDeriv_two_gFun_asym hp₁.le hp₂.le hp₁₂.le 0 t
      have hu0_pos : 0 < asymU0 p₁ p₂ t := asymU0_pos hp₁.le hp₂.le hp₁₂.le t
      have hu0_ge : 1 - p₁ - p₂ + 2 * Real.sqrt (p₁ * p₂) ≤ asymU0 p₁ p₂ t := by
        have h := asymU0_add_lambdaZero hp₁ hp₂ (t - asymLambdaZero p₁ p₂)
        rw [add_sub_cancel] at h; rw [h]
        nlinarith [Real.one_le_cosh (t - asymLambdaZero p₁ p₂), Real.sqrt_nonneg (p₁ * p₂)]
      have hnum : 0 < asymU0 p₁ p₂ t * (1 - p₁ - p₂) - (1 - p₁ - p₂) ^ 2 + 4 * p₁ * p₂ := by
        nlinarith [mul_pos (by linarith : 0 < 1 - p₁ - p₂) (Real.sqrt_pos.mpr (mul_pos hp₁ hp₂)),
          Real.sq_sqrt (mul_pos hp₁ hp₂).le]
      linarith [div_pos hnum (sq_pos_of_pos hu0_pos)]
  have hlt : 0 < deriv (centeredCGF id (threeMassMeasure 1 p₁ p₂)) lam :=
    (deriv_centeredCGF_zero (by rw [hexp, interior_univ]; trivial)) ▸ hd_mono hlam
  rw [show deriv (centeredCGF id (threeMassMeasure 1 p₁ p₂)) lam =
      asymU1 p₁ p₂ lam / asymU0 p₁ p₂ lam - (p₂ - p₁) by
    linarith [deriv_gFun (X := id) hexp 0 lam, deriv_gFun_asym hp₁.le hp₂.le hp₁₂.le 0 lam]]
    at hlt
  exact div_pos hlt hlam

private lemma no_pos_zero_asymF_of_asymN_pos {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hp₁₂ : p₁ + p₂ < 1) (hp_le : p₁ ≤ p₂) (hN : ∀ lam > 0, 0 < asymN p₁ p₂ lam) :
    ∀ lam > 0, asymF p₁ p₂ lam ≠ 0 := by
  set μ := threeMassMeasure 1 p₁ p₂
  have := isProbabilityMeasure_threeMassMeasure (a := 1) hp₁.le hp₂.le hp₁₂.le
  have hexp := integrableExpSet_sub_mean_threeMassMeasure 1 hp₁.le hp₂.le hp₁₂.le
  have ho := tendsto_centeredCGF_div_sq_threeMassMeasure 1 hp₁.le hp₂.le hp₁₂.le
  have hlam0_le : asymLambdaZero p₁ p₂ ≤ 0 := by
    rw [asymLambdaZero_def]; linarith [Real.log_nonneg ((one_le_div hp₁).mpr hp_le)]
  have h2_mono (s : ℝ) : StrictMonoOn (iteratedDeriv 2 (gFun id μ s)) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      ((contDiff_gFun (X := id) hexp s).continuous_iteratedDeriv 2 (by simp)).continuousOn
      fun t ht ↦ by
        rw [← iteratedDeriv_succ (n := 2)]
        exact iteratedDeriv_three_gFun_pos_of_asymN_pos hp₁ hp₂ hp₁₂
          (hlam0_le.trans_lt (interior_Ici.subset ht)) (hN t (interior_Ici.subset ht)) s
  intro lam hlam hF
  set s : ℝ := (asymU1 p₁ p₂ lam / asymU0 p₁ p₂ lam - (p₂ - p₁)) / lam
  have hs_pos : 0 < s := asymCritProxy_pos_of_nonneg hp₁ hp₂ hp₁₂ hlam
  have hu0 : 0 < asymU0 p₁ p₂ lam := asymU0_pos hp₁.le hp₂.le hp₁₂.le lam
  have hg_eq : gFun id μ s lam = 0 := by
    rw [gFun_threeMassMeasure hp₁.le hp₂.le hp₁₂.le,
      show 1 / 2 * lam ^ 2 * s - Real.log (asymU0 p₁ p₂ lam) + lam * (p₂ - p₁) =
        asymF p₁ p₂ lam / (2 * asymU0 p₁ p₂ lam) by
        rw [asymF_def]; dsimp [s]; field_simp [hu0.ne', hlam.ne']; ring, hF, zero_div]
  have hd_eq : deriv (gFun id μ s) lam = 0 := by
    rw [deriv_gFun_asym hp₁.le hp₂.le hp₁₂.le]; dsimp [s]; field_simp [hlam.ne']; ring
  rcases lt_or_ge s Var[id; μ] with hlt | hge
  · have h2 : ∃ z₁ z₂ : ℝ, ∀ t > 0, iteratedDeriv 2 (gFun id μ s) t = 0 → t = z₁ ∨ t = z₂ := by
      by_cases hex : ∃ z > 0, iteratedDeriv 2 (gFun id μ s) z = 0
      · obtain ⟨z, hz_pos, hz⟩ := hex
        exact ⟨z, z, fun t ht he ↦ Or.inl ((h2_mono s).injOn ht.le hz_pos.le (he.trans hz.symm))⟩
      · exact ⟨0, 0, fun t ht he ↦ absurd ⟨t, ht, he⟩ hex⟩
    exact lemmaNumber2_repaired_pos hexp ho hs_pos hlt h2 ⟨lam, hlam, hg_eq, hd_eq⟩
  · linarith [prop01Zeros_no_zero_pos hexp ho hge (fun t ht ↦ by
      have h0 : 0 ≤ iteratedDeriv 2 (gFun id μ s) 0 := by
        rw [iteratedDeriv_two_gFun_zero (X := id) hexp]; linarith
      exact (lt_of_le_of_lt h0 (h2_mono _ le_rfl ht.le ht)).ne') lam hlam]

/-- Counterexample to the unrestricted `0 < σ^2 < Var[Y]` threshold claim in Proposition 2.6
(`LemmaMerged`, second bullet, `arxive.tex:220`): on `threeMassMeasure 1 (1/100) (1/2)`, `M_Y` is
smooth with `M_Y(λ) = o(λ^2)`, `g_Y''(·; s)` has at most two positive zeros for every `s > 0`, and
`g_Y(λ; s) = 0 = g_Y'(λ; s)` has no solution on `ℝ_+^* × ℝ_+^*`, yet for `t = 1/10 ∈ (0, Var[Y])`
there exists `x > 0` with `g_Y(x; t) < 0`. -/
theorem erratum_lemmaMerged_lt_variance :
    let μ := threeMassMeasure 1 (1 / 100) (1 / 2)
    IsProbabilityMeasure μ ∧
      integrableExpSet (fun x : ℝ ↦ x - μ[id]) μ = Set.univ ∧
      Tendsto (fun lam ↦ centeredCGF id μ lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0) ∧
      (∀ s > 0, ∃ z₁ z₂ : ℝ, ∀ lam > 0,
        iteratedDeriv 2 (gFun id μ s) lam = 0 → lam = z₁ ∨ lam = z₂) ∧
      (¬ ∃ lam s, 0 < lam ∧ 0 < s ∧ gFun id μ s lam = 0 ∧ deriv (gFun id μ s) lam = 0) ∧
      (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) < Var[id; μ] ∧
      ∃ x > 0, gFun id μ (1 / 10) x < 0 := by
  intro μ
  have hp₁ : (1 / 100 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hp₂ : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hp₁₂ : (1 / 100 : ℝ) + 1 / 2 < 1 := by norm_num
  have hp_le : (1 / 100 : ℝ) ≤ 1 / 2 := by norm_num
  have hreg : 4 * Real.sqrt ((1 / 100 : ℝ) * (1 / 2)) < 1 - 1 / 100 - 1 / 2 := by
    have hs : Real.sqrt (1 / 200 : ℝ) < 1 / 10 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    norm_num at hs ⊢; linarith
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_threeMassMeasure (a := 1) hp₁.1.le hp₂.1.le hp₁₂.le
  have hexp := integrableExpSet_sub_mean_threeMassMeasure 1 hp₁.1.le hp₂.1.le hp₁₂.le
  have ho := tendsto_centeredCGF_div_sq_threeMassMeasure 1 hp₁.1.le hp₂.1.le hp₁₂.le
  have h2 : ∀ s > 0, ∃ z₁ z₂ : ℝ, ∀ lam > 0,
      iteratedDeriv 2 (gFun id μ s) lam = 0 → lam = z₁ ∨ lam = z₂ :=
    fun s _ ↦ iteratedDeriv_two_gFun_atMostTwo_pos hp₁ hp₂ hp₁₂ hp_le hreg s
  have hN : ∀ lam > 0, 0 < asymN (1 / 100) (1 / 2) lam := fun lam hlam ↦
    asymN_pos_of_quad_poly (fun x hx ↦ by rw [asymP_def]; nlinarith [sq_nonneg (x - 1)])
      lam hlam.le
  have hnoF := no_pos_zero_asymF_of_asymN_pos hp₁.1 hp₂.1 hp₁₂ hp_le hN
  have hnocrit : ¬ ∃ lam s, 0 < lam ∧ 0 < s ∧ gFun id μ s lam = 0 ∧ deriv (gFun id μ s) lam = 0 :=
    fun ⟨lam, s, hlam, _, hg, hd⟩ ↦ hnoF lam hlam
      ((gFun_eq_zero_and_deriv_eq_zero_iff_asymF hp₁.1.le hp₂.1.le hp₁₂.le hlam.ne').mp ⟨hg, hd⟩).2
  have hvar : Var[id; μ] = 2699 / 10000 := by
    dsimp [μ]
    rw [variance_threeMassMeasure_eq hp₁.1.le hp₂.1.le hp₁₂.le HasLaw.id]; norm_num
  have ht_lt : (1 / 10 : ℝ) < Var[id; μ] := by rw [hvar]; norm_num
  have hc := contDiff_gFun (X := id) hexp (1 / 10)
  have hc1 : ContDiff ℝ 1 (deriv (gFun id μ (1 / 10))) := (hc.of_le (by simp)).deriv'
  have hc2 : Continuous (iteratedDeriv 2 (gFun id μ (1 / 10))) :=
    hc.continuous_iteratedDeriv 2 (by simp)
  have h20 : iteratedDeriv 2 (gFun id μ (1 / 10)) 0 < 0 := by
    rw [iteratedDeriv_two_gFun_zero (X := id) hexp]; linarith
  obtain ⟨δ, hδ_pos, hδ_neg⟩ := Metric.continuous_iff.mp hc2 0
    (-iteratedDeriv 2 (gFun id μ (1 / 10)) 0) (neg_pos.mpr h20)
  have h2_neg : ∀ u ∈ Ioo 0 (δ / 2), iteratedDeriv 2 (gFun id μ (1 / 10)) u < 0 := fun u hu ↦ by
    have hd := hδ_neg u (by rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]; linarith [hu.2])
    rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
  have hd_anti : StrictAntiOn (deriv (gFun id μ (1 / 10))) (Icc 0 (δ / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hc1.continuous.continuousOn fun u hu ↦ by
      rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one] at h2_neg
      exact h2_neg u (interior_Icc.subset hu)
  have hg_anti : StrictAntiOn (gFun id μ (1 / 10)) (Icc 0 (δ / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuous.continuousOn fun u hu ↦ by
      have hu' := interior_Icc.subset hu
      exact deriv_gFun_zero (X := id) hexp (1 / 10) ▸
        hd_anti ⟨le_rfl, (half_pos hδ_pos).le⟩ ⟨hu'.1.le, hu'.2.le⟩ hu'.1
  have hg_neg : gFun id μ (1 / 10) (δ / 2) < 0 :=
    (gFun_zero (X := id) (P := μ) (1 / 10)) ▸
      hg_anti ⟨le_rfl, (half_pos hδ_pos).le⟩ ⟨(half_pos hδ_pos).le, le_rfl⟩ (half_pos hδ_pos)
  exact ⟨hprob, hexp, ho, h2, hnocrit, by norm_num, ht_lt, δ / 2, half_pos hδ_pos, hg_neg⟩

/-- Counterexamples showing the Regime 2 "no positive zero" branch fails in two ways:
at `(1/100, 1/2)`, `asymF` has no positive zero yet
`2(p₂-p₁)/(log p₂ - log p₁) < Var ≤ σ_opt²`, and at `(1/100, 11/20)`, `asymF` has no positive
zero and `Var < 2(p₂-p₁)/(log p₂ - log p₁)`, yet `g_Y(-2; 2(p₂-p₁)/(log p₂ - log p₁)) < 0`, so
`2(p₂-p₁)/(log p₂ - log p₁) < σ_opt²`. -/
theorem erratum_theoRegime2_noPosZero_fails :
    (IsProbabilityMeasure (threeMassMeasure 1 (1 / 100) (1 / 2)) ∧
      (1 / 100 : ℝ) ∈ Ioo 0 1 ∧ (1 / 2 : ℝ) ∈ Ioo 0 1 ∧
      (1 / 100 : ℝ) ≤ 1 / 2 ∧ (1 / 100 : ℝ) + 1 / 2 < 1 ∧
      16 * (1 / 100 : ℝ) * (1 / 2) < (1 - 1 / 100 - 1 / 2) ^ 2 ∧
      (∀ lam ≥ 0, 0 < asymN (1 / 100) (1 / 2) lam) ∧
      (∀ lam > 0, asymF (1 / 100) (1 / 2) lam ≠ 0) ∧
      2 * (1 / 2 - 1 / 100 : ℝ) / (Real.log (1 / 2) - Real.log (1 / 100)) <
        Var[id; threeMassMeasure 1 (1 / 100) (1 / 2)] ∧
      Var[id; threeMassMeasure 1 (1 / 100) (1 / 2)] ≤
        optimalVarianceProxy id (threeMassMeasure 1 (1 / 100) (1 / 2))) ∧
    (IsProbabilityMeasure (threeMassMeasure 1 (1 / 100) (11 / 20)) ∧
      (1 / 100 : ℝ) ∈ Ioo 0 1 ∧ (11 / 20 : ℝ) ∈ Ioo 0 1 ∧
      (1 / 100 : ℝ) ≤ 11 / 20 ∧ (1 / 100 : ℝ) + 11 / 20 < 1 ∧
      16 * (1 / 100 : ℝ) * (11 / 20) < (1 - 1 / 100 - 11 / 20) ^ 2 ∧
      (∀ lam ≥ 0, 0 < asymN (1 / 100) (11 / 20) lam) ∧
      (∀ lam > 0, asymF (1 / 100) (11 / 20) lam ≠ 0) ∧
      Var[id; threeMassMeasure 1 (1 / 100) (11 / 20)] <
        2 * (11 / 20 - 1 / 100 : ℝ) / (Real.log (11 / 20) - Real.log (1 / 100)) ∧
      gFun id (threeMassMeasure 1 (1 / 100) (11 / 20))
        (2 * (11 / 20 - 1 / 100) / (Real.log (11 / 20) - Real.log (1 / 100))) (-2) < 0 ∧
      ¬ IsVarianceProxy id (threeMassMeasure 1 (1 / 100) (11 / 20))
        (2 * (11 / 20 - 1 / 100) / (Real.log (11 / 20) - Real.log (1 / 100))) ∧
      2 * (11 / 20 - 1 / 100 : ℝ) / (Real.log (11 / 20) - Real.log (1 / 100)) <
        optimalVarianceProxy id (threeMassMeasure 1 (1 / 100) (11 / 20))) := by
  refine ⟨?_, ?_⟩
  · set μ₁ := threeMassMeasure 1 (1 / 100) (1 / 2)
    have hprob := isProbabilityMeasure_threeMassMeasure (a := 1) (p₁ := 1 / 100) (p₂ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    have hN : ∀ lam ≥ 0, 0 < asymN (1 / 100) (1 / 2) lam :=
      asymN_pos_of_quad_poly fun x hx ↦ by rw [asymP_def]; nlinarith [sq_nonneg (x - 1)]
    have hvar : Var[id; μ₁] = 2699 / 10000 := by
      rw [variance_threeMassMeasure_eq (by norm_num) (by norm_num) (by norm_num) HasLaw.id]
      norm_num
    have hlog50 : 3.9 < Real.log (1 / 2) - Real.log (1 / 100) := by
      rw [← Real.log_div (by norm_num) (by norm_num), show (1 / 2 : ℝ) / (1 / 100) = 2 * 5 ^ 2 by
        norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast; linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
    have hlt : 2 * (1 / 2 - 1 / 100 : ℝ) / (Real.log (1 / 2) - Real.log (1 / 100)) <
        Var[id; μ₁] := by
      rw [hvar, div_lt_iff₀ (by linarith)]; linarith
    have hsub := isSubgaussian_threeMassMeasure (by norm_num : (0 : ℝ) ≤ 1 / 100)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (HasLaw.id (μ := μ₁))
    exact ⟨hprob, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num,
      by norm_num, by norm_num, hN, no_pos_zero_asymF_of_asymN_pos (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (fun t ht ↦ hN t ht.le), hlt,
      variance_le_optimalVarianceProxy hsub⟩
  · set μ₂ := threeMassMeasure 1 (1 / 100) (11 / 20)
    have hprob := isProbabilityMeasure_threeMassMeasure (a := 1) (p₁ := 1 / 100) (p₂ := 11 / 20)
      (by norm_num) (by norm_num) (by norm_num)
    have hN : ∀ lam ≥ 0, 0 < asymN (1 / 100) (11 / 20) lam :=
      asymN_pos_of_quad_poly fun x hx ↦ by rw [asymP_def]; nlinarith [sq_nonneg (x - 1)]
    have hvar : Var[id; μ₂] = 671 / 2500 := by
      rw [variance_threeMassMeasure_eq (by norm_num) (by norm_num) (by norm_num) HasLaw.id]
      norm_num
    have hlog_eq : Real.log (11 / 20 : ℝ) - Real.log (1 / 100) = Real.log 55 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have hlog_gt4 : 4 < Real.log 55 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr <| by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by decide)).trans
        (by norm_num)
    have hlog_lt : Real.log 55 < 4.02 := by
      have h55 : Real.log (55 : ℝ) = Real.log 2 + 2 * Real.log 5 + Real.log (11 / 10) := by
        rw [show (55 : ℝ) = 2 * 5 ^ 2 * (11 / 10) by norm_num, Real.log_mul (by norm_num)
          (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        push_cast; ring
      linarith [Real.log_two_lt_d9, Real.log_five_lt_d9, h55,
        Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 10)]
    set s_sym : ℝ := 2 * (11 / 20 - 1 / 100 : ℝ) / (Real.log (11 / 20) - Real.log (1 / 100))
    have hs_pos : 0 < s_sym := asymProxySym_pos (by norm_num) (by norm_num) (by norm_num)
    have hvar_lt : Var[id; μ₂] < s_sym := by
      rw [hvar]; dsimp [s_sym]; rw [hlog_eq, lt_div_iff₀ (by linarith)]; linarith
    have hs_lt : s_sym < 27 / 100 := by
      dsimp [s_sym]; rw [hlog_eq, div_lt_iff₀ (by linarith)]; linarith
    have hexp_neg54_hi : Real.exp (-(54 / 100 : ℝ)) ≤ 250000 / 428011 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 50) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at h; rw [Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num)
        (by simpa [show (54 / 100 : ℝ) = 27 / 50 by norm_num] using h)
    have hu0_gt : 0.58832 < asymU0 (1 / 100) (11 / 20) (-2) := by
      have he2 : (2.7182818283 : ℝ) ^ 2 < Real.exp (-(-2 : ℝ)) := by
        rw [neg_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide)
      have he_neg2 : (0.36787944116 : ℝ) ^ 2 < Real.exp (-2 : ℝ) := by
        rw [show (-2 : ℝ) = ((2 : ℕ) : ℝ) * (-1) by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ Real.exp_neg_one_gt_d9 (by norm_num) (by decide)
      rw [asymU0_def]; nlinarith
    have hlog_u0 : -(54 / 100 : ℝ) < Real.log (asymU0 (1 / 100) (11 / 20) (-2)) :=
      (Real.lt_log_iff_exp_lt (asymU0_pos (by norm_num) (by norm_num) (by norm_num) (-2))).mpr
        (by linarith)
    have hg_neg : gFun id μ₂ s_sym (-2) < 0 := by
      rw [gFun_threeMassMeasure (by norm_num) (by norm_num) (by norm_num)]; linarith
    have hnvp : ¬ IsVarianceProxy id μ₂ s_sym := fun hvp ↦ by
      have hexp' := integrableExpSet_sub_mean_threeMassMeasure 1
        (by norm_num : (0 : ℝ) ≤ 1 / 100) (by norm_num : (0 : ℝ) ≤ 11 / 20) (by norm_num)
      linarith [(isVarianceProxy_iff_gFun_nonneg (X := id) hexp' hs_pos).mp hvp (-2)]
    have hsub := isSubgaussian_threeMassMeasure (by norm_num : (0 : ℝ) ≤ 1 / 100)
      (by norm_num : (0 : ℝ) ≤ 11 / 20) (by norm_num) (HasLaw.id (μ := μ₂))
    exact ⟨hprob, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num,
      by norm_num, by norm_num, hN, no_pos_zero_asymF_of_asymN_pos (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (fun t ht ↦ hN t ht.le), hvar_lt, hg_neg, hnvp,
      not_le.mp (mt (optimalVarianceProxy_le_iff_of_pos hsub hs_pos).mp hnvp)⟩

/-- Counterexamples to the moment-condition and symmetric-threshold remarks in the asymmetric
Regime 2 discussion (`arxive.tex:463-464`):
1. For symmetric `p₁ = p₂ = 1/5 > 1/6`, `p = 1/5` violates `1 - p₁ - p₂ > 4 √(p₁ p₂)` and has no
   positive zero of `asymF`.
2. Inside Regime 2 (`4 √(p₁ p₂) < 1 - p₁ - p₂`), the asymmetric witness `(p₁, p₂) = (1/16, 5/16)`
   satisfies `M₃ = 0` and `(1/3) M₄ Var^2 > 0`, yet `(1/3) M₄ - Var^2 < 0` and `asymF (1/16) (5/16)`
   has no positive zero. -/
theorem erratum_theoRegime2_remark_moments :
    (let μ := threeMassMeasure 1 (1 / 5) (1 / 5)
      let m₃ := ∫ x, (x - μ[id]) ^ 3 ∂μ
      let m₄ := ∫ x, (x - μ[id]) ^ 4 ∂μ
      IsProbabilityMeasure μ ∧
        m₃ = 0 ∧
        0 < 1 / 3 * m₄ * Var[id; μ] ^ 2 ∧
        1 / 3 * m₄ - Var[id; μ] ^ 2 < 0 ∧
        (∀ lam > 0, asymF (1 / 5) (1 / 5) lam ≠ 0) ∧
        1 - (1 / 5 : ℝ) - 1 / 5 ≤ 4 * Real.sqrt ((1 / 5 : ℝ) * (1 / 5))) ∧
    (let μ := threeMassMeasure 1 (1 / 16) (5 / 16)
      let m₃ := ∫ x, (x - μ[id]) ^ 3 ∂μ
      let m₄ := ∫ x, (x - μ[id]) ^ 4 ∂μ
      IsProbabilityMeasure μ ∧
        (1 / 16 : ℝ) ∈ Ioo 0 1 ∧ (5 / 16 : ℝ) ∈ Ioo 0 1 ∧
        (1 / 16 : ℝ) ≤ 5 / 16 ∧ (1 / 16 : ℝ) + 5 / 16 < 1 ∧
        4 * Real.sqrt ((1 / 16 : ℝ) * (5 / 16)) < 1 - 1 / 16 - 5 / 16 ∧
        m₃ = 0 ∧
        0 < 1 / 3 * m₄ * Var[id; μ] ^ 2 ∧
        1 / 3 * m₄ - Var[id; μ] ^ 2 < 0 ∧
        ∀ lam > 0, asymF (1 / 16) (5 / 16) lam ≠ 0) := by
  refine ⟨?_, ?_⟩
  · intro μ m₃ m₄
    have hprob := isProbabilityMeasure_threeMassMeasure (a := 1) (p₁ := 1 / 5) (p₂ := 1 / 5)
      (by norm_num) (by norm_num) (by norm_num)
    have hm_id : ∫ x : ℝ, x ∂μ = 0 := by
      simpa only [id_eq] using integral_id_threeMassMeasure_symm 1 (by norm_num) (by norm_num)
    have hm3 : m₃ = 0 := by
      dsimp [m₃]
      rw [hm_id, integral_threeMassMeasure (by norm_num) (by norm_num) (by norm_num)]; norm_num
    have hm4 : m₄ = 2 / 5 := by
      dsimp [m₄]
      rw [hm_id, integral_threeMassMeasure (by norm_num) (by norm_num) (by norm_num)]; norm_num
    have hvar : Var[id; μ] = 2 / 5 := by
      rw [variance_id_threeMassMeasure_symm 1 (by norm_num) (by norm_num)]; norm_num
    have hno_F : ∀ lam > 0, asymF (1 / 5) (1 / 5) lam ≠ 0 :=
      no_pos_zero_asymF_of_asymN_pos (by norm_num) (by norm_num) (by norm_num) le_rfl fun t ht ↦
        asymN_pos_of_quad_poly (fun x hx ↦ by rw [asymP_def]; nlinarith [sq_nonneg (x - 1)])
          t ht.le
    have hsqrt : 4 * Real.sqrt ((1 / 5 : ℝ) * (1 / 5)) = 4 / 5 := by
      rw [Real.sqrt_mul_self (by norm_num)]; norm_num
    refine ⟨hprob, hm3, ?_, ?_, hno_F, ?_⟩ <;> [rw [hm4, hvar]; rw [hm4, hvar]; rw [hsqrt]] <;>
      norm_num
  · intro μ m₃ m₄
    have hprob := isProbabilityMeasure_threeMassMeasure (a := 1) (p₁ := 1 / 16) (p₂ := 5 / 16)
      (by norm_num) (by norm_num) (by norm_num)
    have hm_id : ∫ x : ℝ, x ∂μ = 1 / 4 := by
      simpa only [id_eq] using
        (integral_threeMassMeasure_eq (a := 1) (p₁ := 1 / 16) (p₂ := 5 / 16)
          (by norm_num) (by norm_num) (by norm_num) HasLaw.id).trans (by norm_num)
    have hm3 : m₃ = 0 := by
      dsimp [m₃]
      rw [hm_id, integral_threeMassMeasure (by norm_num) (by norm_num) (by norm_num)]; norm_num
    have hm4 : m₄ = 65 / 256 := by
      dsimp [m₄]
      rw [hm_id, integral_threeMassMeasure (by norm_num) (by norm_num) (by norm_num)]; norm_num
    have hvar : Var[id; μ] = 5 / 16 := by
      rw [variance_threeMassMeasure_eq (by norm_num) (by norm_num) (by norm_num) HasLaw.id]
      norm_num
    have hreg : 4 * Real.sqrt ((1 / 16 : ℝ) * (5 / 16)) < 1 - 1 / 16 - 5 / 16 := by
      have hs : Real.sqrt (5 / 256 : ℝ) < 5 / 32 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      norm_num at hs ⊢; linarith
    have hN : ∀ lam > 0, 0 < asymN (1 / 16) (5 / 16) lam := fun lam hlam ↦ by
      have hx : 1 < Real.exp lam := Real.one_lt_exp_iff.mpr hlam
      have hP : 0 < asymP (1 / 16) (5 / 16) (Real.exp lam) := by
        rw [asymP_def]
        have hfac : (5 / 16 : ℝ) * (1 - 1 / 16 - 5 / 16) * (Real.exp lam) ^ 2 +
            (8 * (1 / 16) * (5 / 16) - (1 - 1 / 16 - 5 / 16) ^ 2) * Real.exp lam +
            1 / 16 * (1 - 1 / 16 - 5 / 16) =
            5 / 128 * (Real.exp lam - 1) * (5 * Real.exp lam - 1) := by ring
        rw [hfac]
        exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
      rw [← exp_mul_asymN] at hP
      exact pos_of_mul_pos_right hP (Real.exp_pos lam).le
    have hno_F := no_pos_zero_asymF_of_asymN_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hN
    refine ⟨hprob, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num,
      by norm_num, hreg, hm3, ?_, ?_, hno_F⟩ <;> rw [hm4, hvar] <;> norm_num

end AsymmetricErrata

end Papers.arxiv_2510_06132
