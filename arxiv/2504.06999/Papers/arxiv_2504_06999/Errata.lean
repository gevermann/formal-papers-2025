module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Extremal Planar
   Matchings of Inhomogenous Random Bipartite Graphs", arXiv:2504.06999v1,
   https://arxiv.org/abs/2504.06999v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06999.Combinatorics
public import PaperLib.Probability.Distributions.UniformSphere
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic

import Papers.arxiv_2504_06999.MinimumWeight
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source Discrepancies, Counterexamples, and Standing Non-Vacuity Witnesses

This module verifies concrete counterexamples and sharp repairs for the minor statement
discrepancies in `arXiv:2504.06999v1`, together with non-vacuity checks showing that the standing
Section 2 and Section 3 probability and quantile assumptions are jointly inhabited on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2504_06999.uniformUnitCDF`,
  `Papers.arxiv_2504_06999.cdf_uniformMeasure_zero_one`: canonical CDF of
  `TauCeti.Probability.uniformMeasure 0 1`.
* `Papers.arxiv_2504_06999.nonvacuity_section2_bernoulli`,
  `Papers.arxiv_2504_06999.nonvacuity_section3_uniformMeasure`,
  `Papers.arxiv_2504_06999.nonvacuity_section3_concrete`: Section 2/3 non-vacuity witnesses
  using `ProbabilityTheory.bernoulliMeasure` and `TauCeti.Probability.uniformMeasure 0 1`.
* `Papers.arxiv_2504_06999.counterexample_mn_inhom_L_gt_n`,
  `Papers.arxiv_2504_06999.counterexample_mn_inhom_L_lt_one`: counterexamples to Eq. (2.4)
  outside `1 ≤ L ≤ n`.
* `Papers.arxiv_2504_06999.counterexample_adjacent_constrainedEdges_gt_two_mul`,
  `Papers.arxiv_2504_06999.card_constrainedEdges_fst_le`: adjacent-edge count counterexample
  (Proof of Theorem 1) and sharp `2 * ⌊L⌋ + 1` repair.
* `Papers.arxiv_2504_06999.counterexample_minWeightUpperQuantile_uniform_eq_top`: unboundedness
  `t_n = ∞` when `τ ≥ n / 8` in Eq. (3.2) (instantiating
  `minWeightUpperQuantile_eq_top_of_ge_div_eight`).
* `Papers.arxiv_2504_06999.counterexample_minWeightLowerQuantile_eq_zero`,
  `Papers.arxiv_2504_06999.minWeightLowerQuantile_pos_of_tendsto_zero`: vanishing `s_n = 0` in
  Eq. (3.2) without right-continuity at `0` and sharp positivity repair.
* `Papers.arxiv_2504_06999.counterexample_line_748_not_single_edge`,
  `Papers.arxiv_2504_06999.minWeightPlanarMatching_one_lt_of_pos`: counterexample to the
  single-edge claim before Eq. (3.30) when `1 < ρ * r < 2`.
* `Papers.arxiv_2504_06999.counterexample_line_790_arithmetic`: Appendix arithmetic counterexample
  at `4 * e * n * √p = 1 / 2`.

## Source correspondence

* Section 2, Eq. (2.4) and Proof of Theorem 1; Section 3, Eqs. (3.1)–(3.2) and Eq. (3.30); and
  Appendix proof of Eq. (3.10) in `arXiv:2504.06999v1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2504_06999

/-! ### 1. Standing Non-Vacuity Witnesses for Sections 2 and 3 -/

section NonVacuity

/-- Canonical cumulative distribution function `x ↦ min (max x 0) 1` of `uniformMeasure 0 1`. -/
def uniformUnitCDF (x : ℝ) : ℝ := min (max x 0) 1

/-- Definitional expansion of `uniformUnitCDF`. -/
theorem uniformUnitCDF_def (x : ℝ) : uniformUnitCDF x = min (max x 0) 1 := by rfl

/-- Piecewise characterization of `uniformUnitCDF`. -/
theorem uniformUnitCDF_eq_ite (x : ℝ) :
    uniformUnitCDF x = if x ≤ 0 then 0 else if 1 ≤ x then 1 else x := by
  rw [uniformUnitCDF_def]
  split_ifs with h0 h1
  · rw [max_eq_right h0, min_eq_left zero_le_one]
  · rw [max_eq_left (zero_le_one.trans h1), min_eq_right h1]
  · push Not at h0 h1; rw [max_eq_left h0.le, min_eq_left h1.le]

/-- Monotonicity of `uniformUnitCDF`. -/
theorem monotone_uniformUnitCDF : Monotone uniformUnitCDF := fun _ _ hxy ↦
  min_le_min_right 1 (max_le_max_right 0 hxy)

/-- Bounds `0 ≤ uniformUnitCDF x ≤ 1`. -/
theorem uniformUnitCDF_mem_Icc (x : ℝ) : 0 ≤ uniformUnitCDF x ∧ uniformUnitCDF x ≤ 1 :=
  ⟨le_min (le_max_right x 0) zero_le_one, min_le_right _ _⟩

/-- `uniformUnitCDF` vanishes at `0`. -/
@[simp]
theorem uniformUnitCDF_zero : uniformUnitCDF 0 = 0 := by simp [uniformUnitCDF_def]

/-- Strict positivity and upper bound of `uniformUnitCDF` on `(0, 1]`. -/
theorem uniformUnitCDF_pos_of_mem_Ioc {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 < uniformUnitCDF x ∧ uniformUnitCDF x ≤ 1 := by
  rw [uniformUnitCDF_def, max_eq_left hx0.le, min_eq_left hx1]; exact ⟨hx0, hx1⟩

/-- Agreement of `cdf (TauCeti.Probability.uniformMeasure 0 1)` with `uniformUnitCDF`. -/
theorem cdf_uniformMeasure_zero_one (x : ℝ) :
    cdf (TauCeti.Probability.uniformMeasure 0 1) x = uniformUnitCDF x := by
  rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one, uniformUnitCDF_eq_ite]
  simp only [sub_zero, div_one]

private lemma pi_bool_fair_props (n : ℕ) (hn : 1 ≤ n) (L : ℝ) (hL : 0 ≤ L)
    (μ₀ : Measure Bool) (hμ₀ : IsProbabilityMeasure μ₀)
    (ht : μ₀.real {true} = 1 / 2) (hf : μ₀.real {false} = 1 / 2) :
    let P : Measure (Fin n × Fin n → Bool) := Measure.pi (fun _ ↦ μ₀)
    let Y : (Fin n × Fin n) → (Fin n × Fin n → Bool) → Bool := fun e ω ↦ ω e
    let p : Fin n × Fin n → ℝ := fun _ ↦ 1 / 2
    IsProbabilityMeasure P ∧ ProbabilityTheory.iIndepFun Y P ∧
      (∀ e, P.real {ω | Y e ω = true} = p e ∧ P.real {ω | Y e ω = false} = 1 - p e) ∧
      avgEdgeProb n L p = 1 / 2 := by
  have : IsProbabilityMeasure μ₀ := hμ₀
  intro P Y p
  have hind : ProbabilityTheory.iIndepFun Y P :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id.aemeasurable)
  have hprob : ∀ e : Fin n × Fin n,
      P.real {ω | Y e ω = true} = p e ∧ P.real {ω | Y e ω = false} = 1 - p e := fun e ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n × Fin n ↦ μ₀) e
    have h1 : P {ω | Y e ω = true} = μ₀ {true} :=
      hmp.measure_preimage (measurableSet_singleton true).nullMeasurableSet
    have h2 : P {ω | Y e ω = false} = μ₀ {false} :=
      hmp.measure_preimage (measurableSet_singleton false).nullMeasurableSet
    refine ⟨?_, ?_⟩
    · rw [Measure.real, h1, ← Measure.real_def, ht]
    · rw [Measure.real, h2, ← Measure.real_def, hf]; norm_num [p]
  have hpav : avgEdgeProb n L p = 1 / 2 := by
    have hpos : (constrainedEdgeCount n L : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (constrainedEdgeCount_pos hn hL)).ne'
    rw [avgEdgeProb_def, Finset.sum_const, nsmul_eq_mul, ← constrainedEdgeCount_def,
      mul_div_cancel_left₀ _ hpos]
  exact ⟨inferInstance, hind, hprob, hpav⟩

private lemma fair_bernoulli_real_true_false :
    let μ₀ : Measure Bool :=
      ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num⟩
    μ₀.real {true} = 1 / 2 ∧ μ₀.real {false} = 1 / 2 := by
  intro μ₀
  refine ⟨?_, ?_⟩
  · dsimp only [μ₀]
    rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem (x := true) (y := false)
      ⟨(1 / 2 : ℝ), by norm_num⟩ (measurableSet_singleton true) rfl (by decide)]
  · dsimp only [μ₀]
    rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem (x := true) (y := false)
      ⟨(1 / 2 : ℝ), by norm_num⟩ (measurableSet_singleton false) (by decide) rfl]
    norm_num

/-- Joint non-vacuity witness for the length-constrained model: the independent fair Bernoulli
model on `K_{2,2}` with `L = 1` and `p ≡ 1 / 2` satisfies `1 ≤ n`, `1 ≤ L ≤ n`, `iIndepFun`,
and `avgEdgeProb 2 1 p = 1 / 2`. -/
theorem nonvacuity_section2_bernoulli :
    let n := 2
    let L : ℝ := 1
    let μ₀ : Measure Bool :=
      ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num⟩
    let P : Measure (Fin n × Fin n → Bool) := Measure.pi (fun _ ↦ μ₀)
    let Y : (Fin n × Fin n) → (Fin n × Fin n → Bool) → Bool := fun e ω ↦ ω e
    let p : Fin n × Fin n → ℝ := fun _ ↦ 1 / 2
    1 ≤ n ∧ 1 ≤ L ∧ L ≤ (n : ℝ) ∧ IsProbabilityMeasure P ∧ ProbabilityTheory.iIndepFun Y P ∧
      (∀ e, 0 ≤ p e ∧ p e ≤ 1) ∧
      (∀ e, P.real {ω | Y e ω = true} = p e ∧ P.real {ω | Y e ω = false} = 1 - p e) ∧
      avgEdgeProb n L p = 1 / 2 := by
  have htf := fair_bernoulli_real_true_false
  have hbase := pi_bool_fair_props 2 (by omega) 1 zero_le_one _ inferInstance htf.1 htf.2
  exact ⟨by omega, le_rfl, by norm_num, hbase.1, hbase.2.1, fun _ ↦ ⟨by norm_num, by norm_num⟩,
    hbase.2.2.1, hbase.2.2.2⟩

/-- Joint non-vacuity witness for the minimum-weight quantile framework on
`TauCeti.Probability.uniformMeasure 0 1`: the i.i.d. `U[0, 1]` edge-weight model satisfies
`HasContinuousCDF`, nonnegativity a.s., `L^4` moments, all `uniformUnitCDF` envelope
conditions, and `0 < s_n`, `t_n < ∞` for `0 < τ < n / 8`. -/
theorem nonvacuity_section3_uniformMeasure (n : ℕ) (hn : 1 ≤ n) (τ : ℝ)
    (hτ0 : 0 < τ) (hτ8 : τ < (n : ℝ) / 8) :
    let μ := TauCeti.Probability.uniformMeasure 0 1
    let P : Measure (Fin n × Fin n → ℝ) := Measure.pi (fun _ ↦ μ)
    let w : (Fin n × Fin n) → (Fin n × Fin n → ℝ) → ℝ := fun e ω ↦ ω e
    HasContinuousCDF (id : ℝ → ℝ) μ ∧ IsProbabilityMeasure P ∧
      ProbabilityTheory.iIndepFun w P ∧ (∀ e, HasContinuousCDF (w e) P) ∧
      (∀ e, ∀ᵐ ω ∂P, 0 ≤ w e ω) ∧ (∀ e, MemLp (w e) 4 P) ∧
      Monotone uniformUnitCDF ∧ (∀ x, 0 ≤ uniformUnitCDF x ∧ uniformUnitCDF x ≤ 1) ∧
      uniformUnitCDF 0 = 0 ∧ (∀ x, 0 < x → x ≤ 1 → 0 < uniformUnitCDF x) ∧
      (∀ e x, cdf (P.map (w e)) x = uniformUnitCDF x) ∧
      0 < minWeightLowerQuantile n τ uniformUnitCDF ∧
      minWeightUpperQuantile n τ uniformUnitCDF ≠ ∞ := by
  intro μ P w
  have hcdf_id := ProbabilityTheory.hasContinuousCDF_id_uniformMeasure_zero_one
  have hind := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n × Fin n ↦ μ)
    (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id.aemeasurable)
  have hmap : ∀ e : Fin n × Fin n, P.map (w e) = μ := fun e ↦
    (measurePreserving_eval (fun _ ↦ μ) e).map_eq
  have hcdf_w : ∀ e : Fin n × Fin n, HasContinuousCDF (w e) P := fun e ↦
    ⟨(measurable_pi_apply e).aemeasurable, by rw [hmap e]; simpa using hcdf_id.continuous_cdf⟩
  have hnn_w : ∀ e : Fin n × Fin n, ∀ᵐ ω ∂P, 0 ≤ w e ω := fun e ↦
    (measurePreserving_eval (fun _ ↦ μ) e).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ hx.1.le)
  have hmem4_w : ∀ e : Fin n × Fin n, MemLp (w e) 4 P := fun e ↦
    (((ProbabilityTheory.isUniform_Icc_iff_hasLaw_uniformMeasure 0 1).mpr
      (HasLaw.id (μ := μ))).memLp_of_Icc zero_lt_one 4).comp_measurePreserving
      (measurePreserving_eval (fun _ ↦ μ) e)
  have hcdf_eq : ∀ e x, cdf (P.map (w e)) x = uniformUnitCDF x := fun e x ↦ by
    rw [hmap e, cdf_uniformMeasure_zero_one]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_pos : 0 < minWeightLowerQuantile n τ uniformUnitCDF := by
    let c : ℝ := (τ / (64 * (n : ℝ))) ^ 2
    have hc_pos : 0 < c := by positivity
    have hc_le : ENNReal.ofReal c ≤ minWeightLowerQuantile n τ uniformUnitCDF := by
      rw [minWeightLowerQuantile_def]
      refine le_sInf fun x ⟨_, hx_top, hcx⟩ ↦ ?_
      have hF_le : uniformUnitCDF x.toReal ≤ x.toReal :=
        (min_le_left _ _).trans (max_le le_rfl ENNReal.toReal_nonneg)
      exact (ENNReal.ofReal_le_ofReal (hcx.trans hF_le)).trans_eq (ENNReal.ofReal_toReal hx_top)
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hc_pos) hc_le
  have ht_fin : minWeightUpperQuantile n τ uniformUnitCDF ≠ ∞ := by
    have hd_lt : (8 * τ / (n : ℝ)) ^ 2 < 1 := by
      have hratio : 8 * τ / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by linarith)
      have hratio_nn : 0 ≤ 8 * τ / (n : ℝ) := by positivity
      nlinarith
    have ht_le : minWeightUpperQuantile n τ uniformUnitCDF ≤ 1 := by
      rw [minWeightUpperQuantile_def]
      refine sSup_le fun x ⟨_, hx_top, hxF⟩ ↦ ?_
      have hx_lt : x.toReal < 1 := by
        by_contra hge; push Not at hge
        have hF1 : uniformUnitCDF x.toReal = 1 := by
          rw [uniformUnitCDF_def, max_eq_left (zero_le_one.trans hge), min_eq_right hge]
        linarith
      exact (ENNReal.ofReal_toReal hx_top).symm.trans_le
        ((ENNReal.ofReal_le_ofReal hx_lt.le).trans_eq ENNReal.ofReal_one)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top ht_le
  exact ⟨hcdf_id, inferInstance, hind, hcdf_w, hnn_w, hmem4_w, monotone_uniformUnitCDF,
    uniformUnitCDF_mem_Icc, uniformUnitCDF_zero,
    fun _ hx0 hx1 ↦ (uniformUnitCDF_pos_of_mem_Ioc hx0 hx1).1, hcdf_eq, hs_pos, ht_fin⟩

/-- Concrete minimum-weight non-vacuity witness at `n = 16`, `τ = 1` on
`TauCeti.Probability.uniformMeasure 0 1`, giving `0 < s_{16}` and `t_{16} < ∞`. -/
theorem nonvacuity_section3_concrete :
    HasContinuousCDF (id : ℝ → ℝ) (TauCeti.Probability.uniformMeasure 0 1) ∧
      0 < minWeightLowerQuantile 16 1 uniformUnitCDF ∧
      minWeightUpperQuantile 16 1 uniformUnitCDF ≠ ∞ := by
  have h := nonvacuity_section3_uniformMeasure 16 (by omega) 1 zero_lt_one (by norm_num)
  exact ⟨h.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2⟩

end NonVacuity

/-! ### 2. Counterexamples to Eq. (2.4) (`mn_inhom`) Outside `1 ≤ L ≤ n` -/

section Eq24Counterexamples

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

/-- Counterexample to the length-constrained concentration inequality when `L > n`: for `n = 1`,
`L = 1000`, and uniform edge probability `p ≡ 1 / 2` on `K_{1,1}`, we have `p_av = 1 / 2`, while
`P(n p_av / (28 L) ≤ U_1 ≤ 9 n p_av L / 2) = 1 / 2 < 1 - 2 exp(-n p_av L / 16)`. -/
theorem counterexample_mn_inhom_L_gt_n :
    let n := 1
    let L : ℝ := 1000
    let μ₀ : Measure Bool :=
      ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num⟩
    let P : Measure (Fin n × Fin n → Bool) := Measure.pi (fun _ ↦ μ₀)
    let Y : (Fin n × Fin n) → (Fin n × Fin n → Bool) → Bool := fun e ω ↦ ω e
    let p : Fin n × Fin n → ℝ := fun _ ↦ 1 / 2
    IsProbabilityMeasure P ∧ ProbabilityTheory.iIndepFun Y P ∧
      (∀ e, P.real {ω | Y e ω = true} = p e ∧ P.real {ω | Y e ω = false} = 1 - p e) ∧
      avgEdgeProb n L p = 1 / 2 ∧
      P.real {ω | (n : ℝ) * (1 / 2) / (28 * L) ≤
          (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) ∧
          (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) ≤
            9 * (n : ℝ) * (1 / 2) * L / 2} = 1 / 2 ∧
      (1 / 2 : ℝ) < 1 - 2 * Real.exp (-((n : ℝ) * (1 / 2) * L / 16)) := by
  intro n L μ₀ P Y p
  have htf := fair_bernoulli_real_true_false
  have hbase := pi_bool_fair_props n (by omega) L (by norm_num : (0 : ℝ) ≤ L) μ₀
    inferInstance htf.1 htf.2
  have hevent : {ω : Fin 1 × Fin 1 → Bool | (1 : ℝ) * (1 / 2) / (28 * 1000) ≤
      (maxConstrainedPlanarMatchingSize 1 1000 (fun e ↦ ω e) : ℝ) ∧
      (maxConstrainedPlanarMatchingSize 1 1000 (fun e ↦ ω e) : ℝ) ≤
        9 * (1 : ℝ) * (1 / 2) * 1000 / 2} =
      {ω : Fin 1 × Fin 1 → Bool | ω (0, 0) = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    by_cases h0 : ω (0, 0) = true
    · have hU : maxConstrainedPlanarMatchingSize 1 1000 (fun e ↦ ω e) = 1 := by
        apply le_antisymm
        · rw [maxConstrainedPlanarMatchingSize_def]; exact (maxPlanarMatchingSize_le _).2
        · rw [maxConstrainedPlanarMatchingSize_def]
          refine card_le_maxPlanarMatchingSize ?_ (isPlanarMatching_singleton (0, 0))
          intro e he; rw [Finset.mem_singleton] at he; subst he
          refine Finset.mem_filter.mpr ⟨mem_constrainedEdges.mpr ?_, h0⟩
          rw [edgeLength_cast_le_iff]; norm_num
      simp only [h0, hU, Nat.cast_one, iff_true]; constructor <;> norm_num
    · have hempty : (constrainedEdges 1 1000).filter (fun e ↦ ω e = true) = ∅ := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _
        have hi : i = 0 := Fin.ext (by omega)
        have hj : j = 0 := Fin.ext (by omega)
        subst hi; subst hj; exact h0
      have hU : maxConstrainedPlanarMatchingSize 1 1000 (fun e ↦ ω e) = 0 := by
        rw [maxConstrainedPlanarMatchingSize_def, hempty]
        exact Nat.eq_zero_of_le_zero (maxPlanarMatchingSize_le ∅).1
      simp only [eq_false h0, hU, Nat.cast_zero, iff_false]
      rintro ⟨hlo, _⟩; linarith
  have hprob_eq : P.real {ω | (n : ℝ) * (1 / 2) / (28 * L) ≤
      (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) ∧
      (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) ≤
        9 * (n : ℝ) * (1 / 2) * L / 2} = 1 / 2 := by
    dsimp only [n, L, Y]; rw [Nat.cast_one, hevent]; exact (hbase.2.2.1 (0, 0)).1
  have hexp_lt : (1 / 2 : ℝ) < 1 - 2 * Real.exp (-((n : ℝ) * (1 / 2) * L / 16)) := by
    have hexp_ge3 : (8 : ℝ) ≤ Real.exp 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      have hpow : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := by gcongr; exact two_le_exp_one
      linarith
    have hle : (8 : ℝ) ≤ Real.exp ((n : ℝ) * (1 / 2) * L / 16) :=
      hexp_ge3.trans (Real.exp_le_exp.mpr (by dsimp only [n, L]; norm_num))
    have hneg : Real.exp (-((n : ℝ) * (1 / 2) * L / 16)) ≤ 1 / 8 := by
      rw [Real.exp_neg]; exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
    linarith
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2, hprob_eq, hexp_lt⟩

/-- Counterexample to the length-constrained concentration inequality when `0 < L < 1`: for
`n = 10^7`, `L = 10^(-5)`, and uniform edge probability `p ≡ 1 / 2` on `K_{n,n}`, we have
`p_av = 1 / 2`, while `U_n ≤ n < n p_av / (28 L)` everywhere, so the event is empty
(`P.real = 0 < 1 - 2 exp(-n p_av L / 16)`). -/
theorem counterexample_mn_inhom_L_lt_one :
    let n := 10 ^ 7
    let L : ℝ := (10 : ℝ) ^ (-5 : ℤ)
    let μ₀ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let P : Measure (Fin n × Fin n → Bool) := Measure.pi (fun _ ↦ μ₀)
    let Y : (Fin n × Fin n) → (Fin n × Fin n → Bool) → Bool := fun e ω ↦ ω e
    let p : Fin n × Fin n → ℝ := fun _ ↦ 1 / 2
    IsProbabilityMeasure P ∧ ProbabilityTheory.iIndepFun Y P ∧
      (∀ e, P.real {ω | Y e ω = true} = p e ∧ P.real {ω | Y e ω = false} = 1 - p e) ∧
      avgEdgeProb n L p = 1 / 2 ∧
      (∀ ω, (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) <
        (n : ℝ) * (1 / 2) / (28 * L)) ∧
      P.real {ω | (n : ℝ) * (1 / 2) / (28 * L) ≤
          (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) ∧
          (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) ≤
            9 * (n : ℝ) * (1 / 2) * L / 2} = 0 ∧
      (0 : ℝ) < 1 - 2 * Real.exp (-((n : ℝ) * (1 / 2) * L / 16)) := by
  intro n L μ₀ P Y p
  have hμ₀_univ : μ₀ Set.univ = 1 := by
    simp only [μ₀, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  have hprob_μ₀ : IsProbabilityMeasure μ₀ := ⟨hμ₀_univ⟩
  have ht_μ₀ : μ₀.real {true} = 1 / 2 := by
    simp [μ₀, Measure.real, Measure.dirac_apply']
  have hf_μ₀ : μ₀.real {false} = 1 / 2 := by
    simp [μ₀, Measure.real, Measure.dirac_apply']
  have hbase := pi_bool_fair_props n (by norm_num [n]) L (by norm_num [L]) μ₀
    hprob_μ₀ ht_μ₀ hf_μ₀
  have hU_lt : ∀ ω, (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) <
      (n : ℝ) * (1 / 2) / (28 * L) := by
    intro ω
    have hle_n : (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) ≤ (n : ℝ) := by
      rw [maxConstrainedPlanarMatchingSize_def]
      exact_mod_cast (maxPlanarMatchingSize_le _).2
    exact lt_of_le_of_lt hle_n (by dsimp only [n, L]; norm_num)
  have hevent_empty : {ω | (n : ℝ) * (1 / 2) / (28 * L) ≤
      (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) ∧
      (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) ≤
        9 * (n : ℝ) * (1 / 2) * L / 2} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hle; exfalso; exact not_le_of_gt (hU_lt ω) hle
  have hprob_zero : P.real {ω | (n : ℝ) * (1 / 2) / (28 * L) ≤
      (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) ∧
      (maxConstrainedPlanarMatchingSize n L (fun e ↦ Y e ω) : ℝ) ≤
        9 * (n : ℝ) * (1 / 2) * L / 2} = 0 := by
    rw [hevent_empty, measureReal_empty]
  have hexp_pos : (0 : ℝ) < 1 - 2 * Real.exp (-((n : ℝ) * (1 / 2) * L / 16)) := by
    have hexp_gt2 : (2 : ℝ) < Real.exp ((n : ℝ) * (1 / 2) * L / 16) :=
      lt_of_le_of_lt two_le_exp_one (Real.exp_lt_exp.mpr (by dsimp only [n, L]; norm_num))
    have hneg : Real.exp (-((n : ℝ) * (1 / 2) * L / 16)) < 1 / 2 := by
      rw [Real.exp_neg]; exact (inv_lt_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
    linarith
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2, hU_lt, hprob_zero, hexp_pos⟩

end Eq24Counterexamples

/-! ### 3. Line 449 Adjacent-Edge Count (`≤ 2 L` vs. `2 ⌊L⌋ + 1`) -/

section Line449AdjacentEdges

/-- Counterexample showing that a vertex in `K_{n,n}` can be incident to more than `2 * L` edges
of length at most `L`: in `K_{3,3}` (`n = 3`) with `L = 1`, vertex `u₁` (`i = 1`) is incident to
`3` edges `(1, 0), (1, 1), (1, 2)` of length `≤ 1`. -/
theorem counterexample_adjacent_constrainedEdges_gt_two_mul :
    let incident := (constrainedEdges 3 1).filter (fun e : Fin 3 × Fin 3 ↦ e.1 = 1)
    incident = {(1, 0), (1, 1), (1, 2)} ∧ incident.card = 3 ∧
      (2 : ℝ) * 1 < (incident.card : ℝ) := by
  intro incident
  have hset : incident = {(1, 0), (1, 1), (1, 2)} := by
    ext ⟨i, j⟩
    simp only [incident, Finset.mem_filter, mem_constrainedEdges, edgeLength_cast_le_iff,
      Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    constructor
    · rintro ⟨_, rfl⟩; fin_cases j <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨by norm_num, rfl⟩
  have hcard : incident.card = 3 := by
    rw [hset, Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  exact ⟨hset, hcard, by rw [hcard]; norm_num⟩

/-- Sharp vertex-incidence bound for constrained edges: for any `0 ≤ L` and `i : Fin n`, the
number of edges in `K_{n,n}` incident to `i` of length at most `L` is at most
`2 * Nat.floor L + 1`. -/
theorem card_constrainedEdges_fst_le {n : ℕ} {L : ℝ} (hL : 0 ≤ L) (i : Fin n) :
    ((constrainedEdges n L).filter (fun e ↦ e.1 = i)).card ≤ 2 * Nat.floor L + 1 := by
  rw [← card_Icc_neg_floor_self L]
  refine Finset.card_le_card_of_injOn (fun e : Fin n × Fin n ↦ (e.1 : ℤ) - (e.2 : ℤ)) ?_ ?_
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter, mem_constrainedEdges] at he
    have hfl : edgeLength e ≤ Nat.floor L := (Nat.le_floor_iff hL).mpr he.1
    rw [edgeLength_def] at hfl
    have hle : ((Int.natAbs ((e.1 : ℤ) - (e.2 : ℤ)) : ℕ) : ℤ) ≤ (Nat.floor L : ℤ) :=
      Int.ofNat_le.mpr hfl
    rw [Int.natCast_natAbs, abs_le] at hle
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr hle)
  · intro e₁ h₁ e₂ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    have he₁ : e₁.1 = i := h₁.2
    have he₂ : e₂.1 = i := h₂.2
    have hval1 : (e₁.1 : ℤ) = (e₂.1 : ℤ) := by rw [he₁, he₂]
    have hval2 : (e₁.2 : ℕ) = (e₂.2 : ℕ) := by dsimp only at heq; omega
    exact Prod.ext (he₁.trans he₂.symm) (Fin.ext hval2)

end Line449AdjacentEdges

/-! ### 4. Line 494 Quantile Edge Cases (`t_n = ∞` and `s_n = 0`) -/

section QuantileCounterexamples

/-- Concrete instantiation of `minWeightUpperQuantile_eq_top_of_ge_div_eight` on the
`TauCeti.Probability.uniformMeasure 0 1` CDF `uniformUnitCDF` at `n = 8`, `τ = 1`. -/
theorem counterexample_minWeightUpperQuantile_uniform_eq_top :
    minWeightUpperQuantile 8 1 uniformUnitCDF = ∞ :=
  minWeightUpperQuantile_eq_top_of_ge_div_eight (by omega) (by norm_num)
    (fun x ↦ (uniformUnitCDF_mem_Icc x).2)

/-- Counterexample showing `minWeightLowerQuantile` `s_n` can vanish without right-continuity at
`0`: `F_up(0) = 0`, `F_up(x) = 1` (`x > 0`) satisfies the CDF envelope conditions alongside
`F_low = uniformUnitCDF` and `TauCeti.Probability.uniformMeasure 0 1`, yet `s_n = 0`. -/
theorem counterexample_minWeightLowerQuantile_eq_zero (n : ℕ) {τ : ℝ}
    (hτ : |τ| ≤ 64 * (n : ℝ)) :
    let F_up : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else 1
    Monotone F_up ∧ Monotone uniformUnitCDF ∧
      (∀ x, 0 ≤ uniformUnitCDF x ∧ uniformUnitCDF x ≤ F_up x ∧ F_up x ≤ 1) ∧
      F_up 0 = 0 ∧ (∀ x, 0 < x → x ≤ 1 → 0 < uniformUnitCDF x ∧ uniformUnitCDF x ≤ 1) ∧
      (∀ x, uniformUnitCDF x ≤ cdf (TauCeti.Probability.uniformMeasure 0 1) x ∧
        cdf (TauCeti.Probability.uniformMeasure 0 1) x ≤ F_up x) ∧
      minWeightLowerQuantile n τ F_up = 0 := by
  intro F_up
  have hmono_up : Monotone F_up := fun x y hxy ↦ by
    dsimp only [F_up]; split_ifs with hx hy hy <;> linarith
  have hbounds : ∀ x, 0 ≤ uniformUnitCDF x ∧ uniformUnitCDF x ≤ F_up x ∧ F_up x ≤ 1 := fun x ↦ by
    have hmem := uniformUnitCDF_mem_Icc x
    refine ⟨hmem.1, ?_, by dsimp only [F_up]; split_ifs <;> norm_num⟩
    dsimp only [F_up]
    split_ifs with hx
    · rw [uniformUnitCDF_eq_ite, ite_eq_left hx]
    · exact hmem.2
  have hcdf_sand : ∀ x, uniformUnitCDF x ≤ cdf (TauCeti.Probability.uniformMeasure 0 1) x ∧
      cdf (TauCeti.Probability.uniformMeasure 0 1) x ≤ F_up x := fun x ↦ by
    rw [cdf_uniformMeasure_zero_one]; exact ⟨le_rfl, (hbounds x).2.1⟩
  have hs_zero : minWeightLowerQuantile n τ F_up = 0 := by
    have hsq_le : (τ / (64 * (n : ℝ))) ^ 2 ≤ 1 := by
      rcases eq_or_ne (n : ℝ) 0 with hn0 | hn0
      · simp [hn0]
      · have hn_pos : 0 < 64 * (n : ℝ) := by positivity
        have h1 : |τ / (64 * (n : ℝ))| ≤ 1 := by
          rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos]; exact hτ
        rw [← sq_abs (τ / (64 * (n : ℝ)))]; nlinarith [abs_nonneg (τ / (64 * (n : ℝ)))]
    rw [minWeightLowerQuantile_def, ← le_zero_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let δ : ℝ≥0∞ := min ε 1
    have hδ_pos : 0 < δ := lt_min hε zero_lt_one
    have hδ_fin : δ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hF_val : F_up δ.toReal = 1 := by
      dsimp only [F_up]; rw [ite_eq_right (not_le.mpr (ENNReal.toReal_pos hδ_pos.ne' hδ_fin))]
    have hmem : δ ∈ {x : ℝ≥0∞ | 0 < x ∧ x ≠ ∞ ∧ (τ / (64 * (n : ℝ))) ^ 2 ≤ F_up x.toReal} :=
      ⟨hδ_pos, hδ_fin, hF_val ▸ hsq_le⟩
    exact (sInf_le hmem).trans (min_le_left _ _)
  exact ⟨hmono_up, monotone_uniformUnitCDF, hbounds, by simp [F_up],
    fun _ hx0 hx1 ↦ uniformUnitCDF_pos_of_mem_Ioc hx0 hx1, hcdf_sand, hs_zero⟩

/-- Sharp repair for `minWeightLowerQuantile`: if `n ≥ 1`, `τ > 0`, and `F_up x → 0` as
`x → 0⁺`, then `0 < minWeightLowerQuantile n τ F_up`. -/
theorem minWeightLowerQuantile_pos_of_tendsto_zero {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    {F_up : ℝ → ℝ} (hF : Tendsto F_up (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    0 < minWeightLowerQuantile n τ F_up := by
  let c : ℝ := (τ / (64 * (n : ℝ))) ^ 2
  have hc_pos : 0 < c := by positivity
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hF (Iio_mem_nhds hc_pos))
  have hle : ENNReal.ofReal δ ≤ minWeightLowerQuantile n τ F_up := by
    rw [minWeightLowerQuantile_def]
    refine le_sInf fun x ⟨hx0, hx_top, hcx⟩ ↦ ?_
    have hδ_le : δ ≤ x.toReal := by
      by_contra hlt_δ; push Not at hlt_δ
      exact not_le_of_gt (hδ_sub ⟨ENNReal.toReal_pos hx0.ne' hx_top, hlt_δ.le⟩) hcx
    exact (ENNReal.ofReal_le_ofReal hδ_le).trans_eq (ENNReal.ofReal_toReal hx_top)
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ_pos) hle

end QuantileCounterexamples

/-! ### 5. Line 748 Single-Edge Claim and Line 790 Arithmetic Step -/

section Line748AndLine790

/-- Counterexample showing that `M_r(ρ r)` need not equal the minimum single-edge weight when
`1 < ρ * r < 2`: taking `ρ = 3 / 4`, `r = 2` (`1 / r ≤ ρ < 1 / (r - 1)`), and unit edge weights
`w ≡ 1` on `K_{2,2}`, `min_f w(f) = 1`, whereas `M_2(ρ * 2) = 2 ≠ 1`. -/
theorem counterexample_line_748_not_single_edge :
    let ρ : ℝ := 3 / 4
    let r : ℕ := 2
    let w : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    (1 : ℝ) / (r : ℝ) ≤ ρ ∧ ρ < 1 / ((r : ℝ) - 1) ∧
      1 ≤ ρ * (r : ℝ) ∧ ρ * (r : ℝ) < 2 ∧
      (Finset.univ : Finset (Fin 2 × Fin 2)).inf' Finset.univ_nonempty w = 1 ∧
      minWeightPlanarMatching r (ρ * (r : ℝ)) w = 2 ∧
      minWeightPlanarMatching r (ρ * (r : ℝ)) w ≠
        (Finset.univ : Finset (Fin 2 × Fin 2)).inf' Finset.univ_nonempty w := by
  intro ρ r w
  have hinf : (Finset.univ : Finset (Fin 2 × Fin 2)).inf' Finset.univ_nonempty w = 1 :=
    Finset.inf'_const Finset.univ_nonempty 1
  have hM_ge : 2 ≤ minWeightPlanarMatching r (ρ * (r : ℝ)) w := by
    have hspec := optPlanarMatching_spec (n := r) (τ := ρ * (r : ℝ)) (by norm_num [ρ, r]) w
    rw [← hspec.2.2.1, matchingWeight_def]
    have hcard_ge : 2 ≤ (optPlanarMatching r (ρ * (r : ℝ)) w).card := by
      have h1 : (3 / 2 : ℝ) ≤ ((optPlanarMatching r (ρ * (r : ℝ)) w).card : ℝ) := by
        dsimp only [ρ, r] at hspec; linarith [hspec.2.1]
      by_contra hlt
      have hle1 : (optPlanarMatching r (ρ * (r : ℝ)) w).card ≤ 1 := by omega
      have hleR : ((optPlanarMatching r (ρ * (r : ℝ)) w).card : ℝ) ≤ 1 := by exact_mod_cast hle1
      have hbad : (3 / 2 : ℝ) ≤ 1 := h1.trans hleR
      norm_num at hbad
    have hsum : ∑ _e ∈ optPlanarMatching r (ρ * (r : ℝ)) w, (1 : ℝ) =
        ((optPlanarMatching r (ρ * (r : ℝ)) w).card : ℝ) := by simp
    change (2 : ℝ) ≤ ∑ _e ∈ optPlanarMatching r (ρ * (r : ℝ)) w, (1 : ℝ)
    rw [hsum]; exact_mod_cast hcard_ge
  have hM_le : minWeightPlanarMatching r (ρ * (r : ℝ)) w ≤ 2 := by
    have hdiag := diagPlanarMatching_spec r
    have hle := minWeightPlanarMatching_le (n := r) (τ := ρ * (r : ℝ)) w hdiag.1
      (by rw [hdiag.2]; norm_num [ρ, r])
    have hwt : matchingWeight w (diagPlanarMatching r) = 2 := by
      rw [matchingWeight_def, Finset.sum_const, hdiag.2, nsmul_eq_mul]; norm_num [r]
    exact hle.trans_eq hwt
  have hM_eq : minWeightPlanarMatching r (ρ * (r : ℝ)) w = 2 := le_antisymm hM_le hM_ge
  refine ⟨by norm_num [ρ, r], by norm_num [ρ, r], by norm_num [ρ, r], by norm_num [ρ, r], hinf,
    hM_eq, by rw [hM_eq, hinf]; norm_num⟩

/-- Even for strictly positive edge weights (e.g. a.s. under `uniformMeasure 0 1`), `1 < τ ≤ n`
forces at least two edges so `minWeightPlanarMatching n 1 w < minWeightPlanarMatching n τ w`. -/
theorem minWeightPlanarMatching_one_lt_of_pos {n : ℕ} {τ : ℝ} (hτ1 : 1 < τ) (hτn : τ ≤ (n : ℝ))
    {w : Fin n × Fin n → ℝ} (hw : ∀ e, 0 < w e) :
    minWeightPlanarMatching n 1 w < minWeightPlanarMatching n τ w := by
  have hspec := optPlanarMatching_spec hτn w
  let M := optPlanarMatching n τ w
  have hcard2 : 2 ≤ M.card := by
    exact_mod_cast (lt_of_lt_of_le hτ1 hspec.2.1 : (1 : ℝ) < (M.card : ℝ))
  obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
  obtain ⟨e₂, he₂⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem he₁]; omega :
    0 < (M.erase e₁).card)
  have h1_le : minWeightPlanarMatching n 1 w ≤ w e₁ := by
    have hle := minWeightPlanarMatching_le (n := n) (τ := 1) w (isPlanarMatching_singleton e₁)
      (by simp)
    simpa [matchingWeight_def] using hle
  have hsum_le : w e₁ + w e₂ ≤ matchingWeight w M := by
    rw [matchingWeight_def, ← Finset.add_sum_erase M w he₁]
    linarith [Finset.single_le_sum (fun e _ ↦ (hw e).le) he₂]
  calc minWeightPlanarMatching n 1 w ≤ w e₁ := h1_le
    _ < w e₁ + w e₂ := lt_add_of_pos_right _ (hw e₂)
    _ ≤ matchingWeight w M := hsum_le
    _ = minWeightPlanarMatching n τ w := hspec.2.2.1

/-- Counterexample showing `4 e n √p + 2 ≤ 16 e n √p` fails at `4 e n √p = 1 / 2`, where
`1 / 2 + 2 > 4 * (1 / 2)`, realized concretely at `n = 1` and
`p = (8 * Real.exp 1)⁻¹ ^ 2 ∈ (0, 1]`. -/
theorem counterexample_line_790_arithmetic :
    (4 : ℝ) * (1 / 2 : ℝ) < (1 / 2 : ℝ) + 2 ∧
      let n : ℕ := 1
      let p : ℝ := (8 * Real.exp 1)⁻¹ ^ 2
      0 ≤ p ∧ p ≤ 1 ∧ 1 / 2 ≤ 4 * Real.exp 1 * (n : ℝ) * Real.sqrt p ∧
        16 * Real.exp 1 * (n : ℝ) * Real.sqrt p < 4 * Real.exp 1 * (n : ℝ) * Real.sqrt p + 2 := by
  refine ⟨by norm_num, ?_⟩
  intro n p
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hden_gt : (1 : ℝ) < 8 * Real.exp 1 := by linarith [two_le_exp_one]
  have hp_le : p ≤ 1 := pow_le_one₀ (by positivity) ((inv_le_one₀ (by positivity)).mpr hden_gt.le)
  have hval : 4 * Real.exp 1 * (n : ℝ) * Real.sqrt p = 1 / 2 := by
    rw [Real.sqrt_sq (by positivity)]
    have hne : Real.exp 1 ≠ 0 := hexp_pos.ne'
    dsimp only [n]; field_simp [hne]; norm_num
  have hval16 : 16 * Real.exp 1 * (n : ℝ) * Real.sqrt p = 2 := by
    rw [show (16 : ℝ) * Real.exp 1 * (n : ℝ) * Real.sqrt p =
      4 * (4 * Real.exp 1 * (n : ℝ) * Real.sqrt p) by ring, hval]
    norm_num
  refine ⟨sq_nonneg _, hp_le, hval.ge, by rw [hval, hval16]; norm_num⟩

end Line748AndLine790

end Papers.arxiv_2504_06999
