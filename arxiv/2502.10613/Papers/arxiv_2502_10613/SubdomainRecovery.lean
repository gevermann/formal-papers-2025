module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, "Function recovery and optimal
   sampling in the presence of nonuniform evaluation costs", arXiv:2502.10613,
   https://arxiv.org/abs/2502.10613. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2502_10613.SubdomainStability

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Subdomain Weighted Least-Squares Recovery and Sample Complexity

Formalizes Section 2.1 (Theorem 1) and Section 3.1 (Lemma 1) of Ben Adcock, *Function recovery
and optimal sampling in the
presence of nonuniform evaluation costs* (`arXiv:2502.10613`), including the three-event
decomposition `E₁ ∩ E₂ ∩ E₃`, failure probability bounds via Matrix Chernoff and Markov's
inequality, and quasi-best subdomain and full-domain recovery bounds.

## Main declarations

* `Papers.arxiv_2502_10613.stabilityEvent`, `Papers.arxiv_2502_10613.approxErrorEvent`,
  `Papers.arxiv_2502_10613.weightAvgEvent`, `Papers.arxiv_2502_10613.recoveryGoodEvent`,
  `Papers.arxiv_2502_10613.prob_recoveryGoodEvent`.
* `Papers.arxiv_2502_10613.subdomainL2Norm_bestApprox_sub_le_of_goodEvent`,
  `Papers.arxiv_2502_10613.accuracy_subdomain`,
  `Papers.arxiv_2502_10613.accuracy_fullDomain_of_pos`.

## Source correspondence

* `CostFunctionsMCQMC2024-rev-v4-clean.tex` (`arXiv:2502.10613`):
  - Section 2.1 (`\label{t:err-bd-prob}`, `\eqref{samp-comp-standard}`):
    `accuracy_fullDomain_of_pos`.
  - Section 3.1 (`\label{lem:accuracy-subdomain}`, `\eqref{m-cond-subdomain}`, `\eqref{32C-today}`,
    `\eqref{L2-bound-sub-E123-partial}`, `\eqref{L2-bound-sub-E123}`,
    `\eqref{Linf-bound-sub-E123}`): `recoveryGoodEvent`, `prob_recoveryGoodEvent`,
    `accuracy_subdomain`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ComplexConjugate InnerProductSpace
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2502_10613

/-! ### 1. Three-Event Decomposition (`E₁`, `E₂`, `E₃`) and Concentration Bound -/

section ThreeEventConcentration

variable {D : Type*} [MeasurableSpace D]

/-- Event `E₁`: the subdomain discrete stability constant satisfies `α ≥ 7 / 16`. -/
def stabilityEvent {ϱ : Measure D} (P : ApproxSpace D ϱ) (Ω : Set D) (v : D → ℝ) (m : ℕ) :
    Set (Fin m → D) :=
  {x : Fin m → D | (7 / 16 : ℝ) ≤ subdomainDiscreteStabilityConst P Ω (weightFn v) x}

/-- Event `E₂`: the weighted empirical approximation error satisfies
`√((1/m) ∑_i w(x_i) |f(x_i) - f_n(x_i)|²) ≤ √(3/ε) * ‖f - f_n‖_{L²_ϱ(D)}`. -/
def approxErrorEvent {ϱ : Measure D} (P : ApproxSpace D ϱ) (v : D → ℝ)
    {f : D → ℂ} (hf : MemLp f 2 ϱ) (ε : ℝ) (m : ℕ) : Set (Fin m → D) :=
  {x : Fin m → D |
    Real.sqrt ((1 / (m : ℝ)) * ∑ i : Fin m,
      weightFn v (x i) * Complex.normSq (f (x i) - (P.bestApprox hf).1 (x i))) ≤
    Real.sqrt (3 / ε) * subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ ϱ}

/-- Event `E₃`: the empirical weight average satisfies `(1/m) ∑_i w(x_i) ≤ 3 / ε`. -/
def weightAvgEvent (v : D → ℝ) (ε : ℝ) (m : ℕ) : Set (Fin m → D) :=
  {x : Fin m → D | (1 / (m : ℝ)) * ∑ i : Fin m, weightFn v (x i) ≤ 3 / ε}

/-- Combined high-probability event `E₁ ∩ E₂ ∩ E₃`. -/
def recoveryGoodEvent {ϱ : Measure D} (P : ApproxSpace D ϱ) (Ω : Set D) (v : D → ℝ)
    {f : D → ℂ} (hf : MemLp f 2 ϱ) (ε : ℝ) (m : ℕ) : Set (Fin m → D) :=
  stabilityEvent P Ω v m ∩ approxErrorEvent P v hf ε m ∩ weightAvgEvent v ε m

omit [MeasurableSpace D] in
/-- On `weightAvgEvent v ε m`, every noise vector `e : Fin m → ℂ` satisfies
`√((1/m) ∑_i w(x_i) |e_i|²) ≤ √(3/ε) * ‖e‖₂`. -/
lemma sqrt_weighted_noise_le_of_mem_weightAvgEvent {v : D → ℝ} (hv_nonneg : ∀ y, 0 ≤ v y)
    {ε : ℝ} (hε0 : 0 < ε) {m : ℕ} {x : Fin m → D} (hx : x ∈ weightAvgEvent v ε m)
    (e : Fin m → ℂ) :
    Real.sqrt ((1 / (m : ℝ)) * ∑ i : Fin m, weightFn v (x i) * Complex.normSq (e i)) ≤
      Real.sqrt (3 / ε) * Real.sqrt (∑ i : Fin m, Complex.normSq (e i)) := by
  rw [← Real.sqrt_mul (by positivity)]; refine Real.sqrt_le_sqrt ?_
  calc (1 / (m : ℝ)) * ∑ i : Fin m, weightFn v (x i) * Complex.normSq (e i)
      ≤ (1 / (m : ℝ)) * ∑ i : Fin m,
          weightFn v (x i) * ∑ j : Fin m, Complex.normSq (e j) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (single_le_sum (fun j _ ↦ Complex.normSq_nonneg _) (mem_univ i))
          (weightFn_nonneg hv_nonneg _)) (by positivity)
    _ = ((1 / (m : ℝ)) * ∑ i : Fin m, weightFn v (x i)) * ∑ j : Fin m, Complex.normSq (e j) := by
        rw [← sum_mul]; ring
    _ ≤ (3 / ε) * ∑ j : Fin m, Complex.normSq (e j) :=
        mul_le_mul_of_nonneg_right hx (sum_nonneg fun j _ ↦ Complex.normSq_nonneg _)

private lemma three_eighths_le_chernoffLowerRate_207_256 :
    (3 / 8 : ℝ) ≤ Matrix.chernoffLowerRate (207 / 256) := by
  rw [Matrix.chernoffLowerRate_def,
    show (1 - (207 / 256 : ℝ)) = (256 / 49 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hlog : Real.log (256 / 49 : ℝ) < 111 / 49 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (729 / 100 : ℝ) < Real.exp 2 := by
      have hsq : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
      rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; exact hsq
    linarith [Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 111 / 49)]
  linarith

private lemma integrable_weightFn_mul_samplingMeasure {ϱ : Measure D}
    {v g : D → ℝ} (hv_meas : Measurable v) (hv_nonneg : ∀ y, 0 ≤ v y)
    (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y) (hg_int : Integrable g ϱ) :
    Integrable (fun y ↦ weightFn v y * g y) (samplingMeasure ϱ v) := by
  let vnn : D → ℝ≥0 := fun y ↦ ⟨v y, hv_nonneg y⟩
  have hvnn_meas : Measurable vnn := hv_meas.subtype_mk
  rw [samplingMeasure_def, show (fun y ↦ ENNReal.ofReal (v y)) = fun y ↦ ENNReal.ofNNReal (vnn y)
      from funext fun y ↦ ENNReal.ofReal_eq_coe_nnreal (hv_nonneg y),
    integrable_withDensity_iff_integrable_smul hvnn_meas]
  refine hg_int.mono' (hvnn_meas.coe_nnreal_real.mul (hv_meas.inv.mul hg_meas)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  change ‖(v y : ℝ) * (weightFn v y * g y)‖ ≤ g y
  rw [Real.norm_of_nonneg (mul_nonneg (hv_nonneg y)
    (mul_nonneg (weightFn_nonneg hv_nonneg y) (hg_nn y)))]
  by_cases hvy : v y = 0
  · simp [hvy, hg_nn y]
  · rw [← mul_assoc, mul_weightFn_of_ne_zero hvy, one_mul]

private lemma integrable_and_integral_sum_pi {μ : Measure D} [IsProbabilityMeasure μ]
    {Z₁ : D → ℝ} (hZ₁_meas : Measurable Z₁) (hZ₁_int : Integrable Z₁ μ) (m : ℕ) :
    Integrable (fun x : Fin m → D ↦ ∑ i ∈ (univ : Finset (Fin m)), Z₁ (x i))
      (Measure.pi (fun _ : Fin m ↦ μ)) ∧
    ∫ x, ∑ i ∈ (univ : Finset (Fin m)), Z₁ (x i) ∂(Measure.pi (fun _ : Fin m ↦ μ)) =
      (m : ℝ) * ∫ y, Z₁ y ∂μ := by
  let μProd := Measure.pi (fun _ : Fin m ↦ μ)
  have hterm : ∀ i : Fin m, Integrable (fun x : Fin m → D ↦ Z₁ (x i)) μProd := fun i ↦
    ((measurePreserving_eval (fun _ : Fin m ↦ μ) i).integrable_comp
      hZ₁_meas.aestronglyMeasurable).mpr hZ₁_int
  have hmp : ∀ i : Fin m, ∫ x, Z₁ (x i) ∂μProd = ∫ y, Z₁ y ∂μ := fun i ↦ by
    rw [← (measurePreserving_eval (fun _ : Fin m ↦ μ) i).map_eq,
      integral_map (measurable_pi_apply i).aemeasurable hZ₁_meas.aestronglyMeasurable]
  suffices h : ∀ s : Finset (Fin m), Integrable (fun x : Fin m → D ↦ ∑ i ∈ s, Z₁ (x i)) μProd ∧
      ∫ x, ∑ i ∈ s, Z₁ (x i) ∂μProd = (s.card : ℝ) * ∫ y, Z₁ y ∂μ by
    simpa [Fintype.card_fin] using h univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; refine ⟨(hterm a).add ih.1, ?_⟩
    rw [integral_add (hterm a) ih.1, hmp a, ih.2, Finset.card_insert_of_notMem ha, Nat.cast_add,
      Nat.cast_one]; ring

private lemma prob_compl_avg_le_of_expectation_le {μ : Measure D} [IsProbabilityMeasure μ]
    {Z₁ : D → ℝ} (hZ₁_meas : Measurable Z₁) (hZ₁_nn : ∀ y, 0 ≤ Z₁ y) (hZ₁_int : Integrable Z₁ μ)
    {M : ℝ} (hM : 0 < M) (hExp : ∫ y, Z₁ y ∂μ ≤ M) {ε : ℝ} (hε0 : 0 < ε) {m : ℕ} (hm : 0 < m) :
    (Measure.pi (fun _ : Fin m ↦ μ)).real
      {x : Fin m → D | (1 / (m : ℝ)) * ∑ i : Fin m, Z₁ (x i) ≤ (3 / ε) * M}ᶜ ≤ ε / 3 := by
  let μProd : Measure (Fin m → D) := Measure.pi (fun _ : Fin m ↦ μ)
  let Z : (Fin m → D) → ℝ := fun x ↦ (1 / (m : ℝ)) * ∑ i : Fin m, Z₁ (x i)
  obtain ⟨hsum_int, hsum_exp⟩ := integrable_and_integral_sum_pi hZ₁_meas hZ₁_int m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hint_le : ∫ x, Z x ∂μProd ≤ M := by
    rw [integral_const_mul, hsum_exp,
      show (1 / (m : ℝ)) * ((m : ℝ) * ∫ y, Z₁ y ∂μ) = ∫ y, Z₁ y ∂μ by field_simp [hm_pos.ne']]
    exact hExp
  have hcoeff_pos : 0 < (3 / ε) * M := by positivity
  have hmul : ((3 / ε) * M) * μProd.real {x : Fin m → D | Z x ≤ (3 / ε) * M}ᶜ ≤ M :=
    (mul_le_mul_of_nonneg_left (measureReal_mono fun x hx ↦ by
      change ¬ ((1 / (m : ℝ)) * ∑ i : Fin m, Z₁ (x i) ≤ (3 / ε) * M) at hx
      exact le_of_lt (not_le.mp hx)) hcoeff_pos.le).trans
      ((mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun x ↦
        mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ hZ₁_nn (x i)))
      (hsum_int.const_mul _) ((3 / ε) * M)).trans hint_le)
  refine ((le_div_iff₀' hcoeff_pos).mpr hmul).trans_eq ?_; field_simp [hε0.ne', hM.ne']

/-- Failure probability bound for `E₁` (`stabilityEvent`). -/
theorem prob_compl_stabilityEvent_le {ϱ : Measure D} [IsProbabilityMeasure ϱ]
    (P : ApproxSpace D ϱ) (hP_meas : ∀ p ∈ P.carrier, Measurable p)
    {Ω : Set D} (hΩ_meas : MeasurableSet Ω) [hΩ_ne : NeZero (ϱ.restrict Ω)]
    {v : D → ℝ} (hv_meas : Measurable v) (hv_nonneg : ∀ y, 0 ≤ v y) (hv_int : ∫ y, v y ∂ϱ = 1)
    (hv_pos : ∀ᵐ y ∂(ϱ.restrict Ω), 0 < v y)
    (hκw_fin : essSup (fun y ↦ ENNReal.ofReal (weightFn v y * subdomainChristoffelFun P Ω y))
      (ϱ.restrict Ω) ≠ ⊤)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {m : ℕ}
    (hm : 8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
      Real.log (3 * (P.dim : ℝ) / ε) ≤ (m : ℝ)) :
    (Measure.pi (fun _ : Fin m ↦ samplingMeasure ϱ v)).real (stabilityEvent P Ω v m)ᶜ ≤ ε / 3 := by
  classical
  have : IsProbabilityMeasure (samplingMeasure ϱ v) :=
    isProbabilityMeasure_samplingMeasure hv_nonneg hv_int
  let μ : Measure D := samplingMeasure ϱ v
  let μProd : Measure (Fin m → D) := Measure.pi (fun _ : Fin m ↦ μ)
  let κw : ℝ := subdomainWeightedChristoffelConst P Ω (weightFn v)
  have hκw_pos : 0 < κw := subdomainWeightedChristoffelConst_pos P hv_pos hκw_fin
  have hn_ge1 : (1 : ℝ) ≤ (P.dim : ℝ) := Nat.one_le_cast.mpr P.one_le_dim
  have hlog_pos : 0 < Real.log (3 * (P.dim : ℝ) / ε) := by
    refine Real.log_pos ?_; rw [one_lt_div hε0]; linarith
  have hm_pos_real : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm
  have hm_pos : 0 < m := Nat.cast_pos.mp hm_pos_real
  let V := P.subdomainLpSubmodule Ω
  let n' : ℕ := Module.finrank ℂ V
  have : Nonempty (Fin n') := Fin.pos_iff_nonempty.mp P.one_le_finrank_subdomainLpSubmodule
  have hn'_le : (n' : ℝ) ≤ (P.dim : ℝ) := Nat.cast_le.mpr (P.finrank_subdomainLpSubmodule_le Ω)
  let b : OrthonormalBasis (Fin n') ℂ V := stdOrthonormalBasis ℂ V
  let φ : Fin n' → P.carrier := fun j ↦ Classical.choose (b j).2
  have hφ : ∀ j : Fin n', P.toSubdomainLp Ω (φ j) = (b j : Lp ℂ 2 (ϱ.restrict Ω)) :=
    fun j ↦ Classical.choose_spec (b j).2
  let X₁ : D → Matrix (Fin n') (Fin n') ℂ := fun y ↦
    ((1 / (m : ℝ)) * weightFn v y * Ω.indicator 1 y) • rankOneOuter fun j : Fin n' ↦ (φ j).1 y
  have hX₁_meas : Measurable X₁ := Measurable.smul
    ((measurable_const.mul hv_meas.inv).mul ((measurable_const (a := (1 : ℝ))).indicator hΩ_meas))
    (Measurable.of_eval fun j ↦ Measurable.of_eval fun k ↦
      (continuous_star.measurable.comp (hP_meas _ (φ j).2)).mul (hP_meas _ (φ k).2))
  have hX₁_herm : ∀ y : D, (X₁ y).IsHermitian := fun y ↦ by
    ext j k; change star (((1 / (m : ℝ)) * weightFn v y * Ω.indicator 1 y) •
      (star ((φ k).1 y) * (φ j).1 y)) =
      ((1 / (m : ℝ)) * weightFn v y * Ω.indicator 1 y) • (star ((φ j).1 y) * (φ k).1 y)
    rw [Complex.real_smul, Complex.real_smul, star_mul, star_mul, Complex.star_def,
      Complex.conj_ofReal, starRingEnd_self_apply]; ring
  have hX₁_psd : ∀ y : D, ∀ c : Fin n' → ℂ, 0 ≤ (star c ⬝ᵥ X₁ y *ᵥ c).re := fun y c ↦ by
    have hcoeff : 0 ≤ (1 / (m : ℝ)) * weightFn v y * Ω.indicator (1 : D → ℝ) y :=
      mul_nonneg (mul_nonneg (by positivity) (weightFn_nonneg hv_nonneg y))
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
    simp only [X₁, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg hcoeff (rankOneOuter_re_dotProduct_nonneg _ c)
  let R : ℝ := κw / (m : ℝ)
  have hR_pos : 0 < R := div_pos hκw_pos hm_pos_real
  have hμ_ac : μ ≪ ϱ := withDensity_absolutelyContinuous _ _
  have hX₁_bdd : ∀ᵐ y ∂μ, ‖X₁ y‖ ≤ R := by
    refine hμ_ac.ae_le ?_
    have hae_Ω : ∀ᵐ y ∂(ϱ.restrict Ω),
        subdomainChristoffelFun P Ω y = ∑ j : Fin n', Complex.normSq ((φ j).1 y) ∧
        weightFn v y * subdomainChristoffelFun P Ω y ≤ κw := by
      filter_upwards [ae_subdomainChristoffelFun_onb_and_eval_bound P Ω b φ hφ,
        ae_mul_subdomainChristoffelFun_le P Ω (weightFn_nonneg hv_nonneg) hκw_fin]
        with y ⟨h1, _⟩ h2; exact ⟨h1, h2⟩
    rw [ae_restrict_iff' hΩ_meas] at hae_Ω
    filter_upwards [hae_Ω] with y hy
    by_cases hyΩ : y ∈ Ω
    · obtain ⟨hKy, hbound⟩ := hy hyΩ
      have hcoeff_nn : 0 ≤ (1 / (m : ℝ)) * weightFn v y * Ω.indicator 1 y :=
        mul_nonneg (mul_nonneg (by positivity) (weightFn_nonneg hv_nonneg y))
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
      change ‖((1 / (m : ℝ)) * weightFn v y * Ω.indicator 1 y) • rankOneOuter _‖ ≤ R
      rw [norm_smul, Real.norm_of_nonneg hcoeff_nn, Set.indicator_of_mem hyΩ, Pi.one_apply, mul_one]
      calc ((1 / (m : ℝ)) * weightFn v y) * ‖rankOneOuter fun j : Fin n' ↦ (φ j).1 y‖
          ≤ ((1 / (m : ℝ)) * weightFn v y) * ∑ j : Fin n', Complex.normSq ((φ j).1 y) :=
            mul_le_mul_of_nonneg_left (rankOneOuter_norm_le _)
              (mul_nonneg (by positivity) (weightFn_nonneg hv_nonneg y))
        _ = (1 / (m : ℝ)) * (weightFn v y * subdomainChristoffelFun P Ω y) := by rw [hKy]; ring
        _ ≤ (1 / (m : ℝ)) * κw := mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = R := by simp [R, div_eq_mul_inv, mul_comm]
    · simp [X₁, hyΩ, hR_pos.le]
  have hX₁_exp : ∫ y, X₁ y ∂μ = ((1 / (m : ℝ)) : ℂ) • (1 : Matrix (Fin n') (Fin n') ℂ) := by
    ext j k
    let L : Matrix (Fin n') (Fin n') ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M j k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    change L (∫ y, X₁ y ∂μ) = ((1 / (m : ℝ)) : ℂ) * (1 : Matrix (Fin n') (Fin n') ℂ) j k
    rw [← L.integral_comp_comm (Integrable.of_bound hX₁_meas.aestronglyMeasurable R hX₁_bdd)]
    have hentry_eq : ∀ y : D, L (X₁ y) = ((1 / (m : ℝ)) : ℂ) *
        (((weightFn v y * Ω.indicator 1 y : ℝ) : ℂ) * (star ((φ j).1 y) * (φ k).1 y)) := fun y ↦ by
      change ((1 / (m : ℝ)) * weightFn v y * Ω.indicator 1 y) •
        (star ((φ j).1 y) * (φ k).1 y) = _
      rw [Complex.real_smul]; push_cast; ring
    simp_rw [hentry_eq, integral_const_mul]; congr 1
    let gjk : D → ℂ := fun y ↦ Ω.indicator (fun z ↦ star ((φ j).1 z) * (φ k).1 z) y
    have hgjk_eq : ∀ y : D, ((weightFn v y * Ω.indicator 1 y : ℝ) : ℂ) *
        (star ((φ j).1 y) * (φ k).1 y) = weightFn v y • gjk y := fun y ↦ by
      by_cases hyΩ : y ∈ Ω <;> simp [gjk, hyΩ, Complex.real_smul]
    simp_rw [hgjk_eq]
    let vnn : D → ℝ≥0 := fun y ↦ ⟨v y, hv_nonneg y⟩
    have hvnn_meas : Measurable vnn := hv_meas.subtype_mk
    rw [show μ = ϱ.withDensity (fun y ↦ ENNReal.ofReal (v y)) from rfl,
      show (fun y ↦ ENNReal.ofReal (v y)) = fun y ↦ ENNReal.ofNNReal (vnn y) from
        funext fun y ↦ ENNReal.ofReal_eq_coe_nnreal (hv_nonneg y),
      integral_withDensity_eq_integral_smul hvnn_meas]
    have hsimp_ae : (fun y ↦ vnn y • (weightFn v y • gjk y)) =ᵐ[ϱ] gjk := by
      have hae_v : ∀ᵐ y ∂ϱ, y ∈ Ω → 0 < v y := by rwa [← ae_restrict_iff' hΩ_meas]
      filter_upwards [hae_v] with y hy; by_cases hyΩ : y ∈ Ω
      · change (v y : ℝ) • (weightFn v y • gjk y) = gjk y
        rw [smul_smul, mul_weightFn_of_ne_zero (hy hyΩ).ne', one_smul]
      · simp [gjk, hyΩ]
    rw [integral_congr_ae hsimp_ae, integral_indicator hΩ_meas]
    have hinner_eq : ∫ y in Ω, star ((φ j).1 y) * (φ k).1 y ∂ϱ =
        ⟪P.toSubdomainLp Ω (φ j), P.toSubdomainLp Ω (φ k)⟫_ℂ := by
      rw [MeasureTheory.L2.inner_def]; refine setIntegral_congr_ae hΩ_meas ?_
      have h1 := ((P.memLp_two (φ j).1 (φ j).2).restrict Ω).coeFn_toLp
      have h2 := ((P.memLp_two (φ k).1 (φ k).2).restrict Ω).coeFn_toLp
      rw [Filter.EventuallyEq, ae_restrict_iff' hΩ_meas] at h1 h2
      filter_upwards [h1, h2] with y hy1 hy2 hyΩ
      change star ((φ j).1 y) * (φ k).1 y =
        ⟪((P.memLp_two (φ j).1 (φ j).2).restrict Ω).toLp (φ j).1 y,
          ((P.memLp_two (φ k).1 (φ k).2).restrict Ω).toLp (φ k).1 y⟫_ℂ
      rw [hy1 hyΩ, hy2 hyΩ, RCLike.inner_apply, Complex.star_def, mul_comm]
    rw [hinner_eq, hφ j, hφ k]
    by_cases hjk : j = k
    · subst hjk
      have horth1 : ⟪(b j : Lp ℂ 2 (ϱ.restrict Ω)), (b j : Lp ℂ 2 (ϱ.restrict Ω))⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K]; change ((‖b j‖ : ℂ) ^ 2) = 1
        rw [b.orthonormal.1 j]; norm_num
      simpa using horth1
    · have horth0 : ⟪(b j : Lp ℂ 2 (ϱ.restrict Ω)), (b k : Lp ℂ 2 (ϱ.restrict Ω))⟫_ℂ = 0 :=
        b.orthonormal.2 hjk
      rw [horth0]; simp [hjk]
  let X : Fin m → (Fin m → D) → Matrix (Fin n') (Fin n') ℂ := fun i x ↦ X₁ (x i)
  have hX_sum : ∑ i : Fin m, ∫ x, X i x ∂μProd = 1 := by
    have hmp : ∀ i : Fin m, ∫ x, X i x ∂μProd = ∫ y, X₁ y ∂μ := fun i ↦ by
      rw [← (measurePreserving_eval (fun _ : Fin m ↦ μ) i).map_eq,
        integral_map (measurable_pi_apply i).aemeasurable hX₁_meas.aestronglyMeasurable]
    simp_rw [hmp, hX₁_exp, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ext j k; simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, nsmul_eq_mul]
    split_ifs with hjk
    · subst hjk; simp [hm_pos.ne']
    · simp
  have hchernoff := complex_hermitian_matrix_chernoff_lambdaMin_le
    (iIndepFun_pi (fun _ ↦ hX₁_meas.aemeasurable))
    (fun i ↦ (hX₁_meas.comp (measurable_pi_apply i)).aemeasurable)
    (fun _ ↦ Filter.Eventually.of_forall fun x ↦ hX₁_herm (x _))
    (fun _ ↦ Filter.Eventually.of_forall fun x ↦ hX₁_psd (x _)) hR_pos
    (fun i ↦ (measurePreserving_eval (fun _ : Fin m ↦ μ) i).quasiMeasurePreserving.ae hX₁_bdd)
    hX_sum (by norm_num : (0 : ℝ) ≤ 207 / 256) (by norm_num : (207 / 256 : ℝ) < 1)
  let E_ker : Set (Fin m → D) := {x : Fin m → D | ∀ i : Fin m, x i ∈ Ω →
    ∀ p : P.carrier, P.toSubdomainLp Ω p = 0 → p.1 (x i) = 0}
  have hE_ker_null : μProd.real E_kerᶜ = 0 := by
    have hae_Ω := ae_ker_toSubdomainLp_eq_zero P Ω
    rw [ae_restrict_iff' hΩ_meas] at hae_Ω
    have hae_prod : ∀ᵐ x ∂μProd, x ∈ E_ker := ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin m ↦ μ) i).quasiMeasurePreserving.ae (hμ_ac.ae_le hae_Ω)
    have h0 : μProd E_kerᶜ = 0 := ae_iff.mp hae_prod; simp [Measure.real, h0]
  let E_chernoff : Set (Fin m → D) := {x : Fin m → D | ∃ c : EuclideanSpace ℂ (Fin n'), ‖c‖ = 1 ∧
    (star c.ofLp ⬝ᵥ (∑ i : Fin m, X i x) *ᵥ c.ofLp).re ≤ 1 - (207 / 256 : ℝ)}
  have hsub_event : (stabilityEvent P Ω v m)ᶜ ⊆ E_chernoff ∪ E_kerᶜ := by
    intro x hx; by_cases hx_ker : x ∈ E_ker
    · left; rw [mem_compl_iff, stabilityEvent, mem_ofPred_eq, not_le] at hx
      have hS_ne : {r : ℝ | ∃ p : P.carrier, ‖P.toSubdomainLp Ω p‖ = 1 ∧
          r = Real.sqrt ((1 / (m : ℝ)) * ∑ i : Fin m,
            weightFn v (x i) * Complex.normSq (p.1 (x i)) * Ω.indicator 1 (x i))}.Nonempty := by
        let p₁ : P.carrier := ⟨fun _ : D ↦ (1 : ℂ), P.one_mem⟩
        have hc₀ : 0 < ‖P.toSubdomainLp Ω p₁‖ := norm_pos_iff.mpr P.toSubdomainLp_one_ne_zero
        refine ⟨_, ((‖P.toSubdomainLp Ω p₁‖⁻¹ : ℝ) : ℂ) • p₁, ?_, rfl⟩
        rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc₀.le)]
        exact inv_mul_cancel₀ hc₀.ne'
      obtain ⟨r, ⟨p, hp1, rfl⟩, hr_lt⟩ := (csInf_lt_iff
        ⟨0, by rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _⟩ hS_ne).mp hx
      let c : EuclideanSpace ℂ (Fin n') := WithLp.toLp 2 fun j : Fin n' ↦
        ⟪(b j : Lp ℂ 2 (ϱ.restrict Ω)), P.toSubdomainLp Ω p⟫_ℂ
      have hc_norm : ‖c‖ = 1 := by
        have hc_eq : c = b.repr ⟨P.toSubdomainLp Ω p, p, rfl⟩ := by
          ext j; simp [c, b.repr_apply_apply]
        rw [hc_eq, b.repr.norm_map]; exact hp1
      have hp_expand : ∀ i : Fin m, x i ∈ Ω →
          p.1 (x i) = ∑ j : Fin n', c.ofLp j * (φ j).1 (x i) := by
        intro i hiΩ; let p_proj : P.carrier := ∑ j : Fin n', c.ofLp j • φ j
        have hker_mem : P.toSubdomainLp Ω (p - p_proj) = 0 := by
          rw [map_sub, sub_eq_zero]; simp only [p_proj, map_sum, map_smul, hφ]
          simpa [c, Submodule.coe_sum, Submodule.coe_smul, b.repr_apply_apply] using
            congr_arg Subtype.val (b.sum_repr ⟨P.toSubdomainLp Ω p, ⟨p, rfl⟩⟩).symm
        rw [sub_eq_zero.mp (hx_ker i hiΩ (p - p_proj) hker_mem)]; simp [p_proj, Finset.sum_apply]
      have hquad_eq : (star c.ofLp ⬝ᵥ (∑ i : Fin m, X i x) *ᵥ c.ofLp).re = (1 / (m : ℝ)) *
          ∑ i : Fin m,
            weightFn v (x i) * Complex.normSq (p.1 (x i)) * Ω.indicator 1 (x i) := by
        rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, Finset.mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_; by_cases hiΩ : x i ∈ Ω
        · have hraw : star c.ofLp ⬝ᵥ X i x *ᵥ c.ofLp =
              (((1 / (m : ℝ)) * weightFn v (x i) * Ω.indicator 1 (x i) : ℝ) : ℂ) *
                ((star (∑ j : Fin n', c.ofLp j * (φ j).1 (x i))) *
                  (∑ k : Fin n', c.ofLp k * (φ k).1 (x i))) := by
            simp only [X, X₁, rankOneOuter_apply, dotProduct, Matrix.mulVec, Matrix.smul_apply,
              Complex.real_smul, Pi.star_apply, star_sum, star_mul,
              Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact sum_congr rfl fun k _ ↦ sum_congr rfl fun j _ ↦ by ring
          rw [hraw, ← hp_expand i hiΩ, Set.indicator_of_mem hiΩ, Pi.one_apply, mul_one,
            mul_comm (star (p.1 (x i))), Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul,
            Complex.ofReal_re, mul_one]; ring
        · simp [X, X₁, hiΩ]
      refine ⟨c, hc_norm, ?_⟩; rw [hquad_eq]
      set S_emp : ℝ := (1 / (m : ℝ)) *
        ∑ i : Fin m, weightFn v (x i) * Complex.normSq (p.1 (x i)) * Ω.indicator 1 (x i)
      have hS_nn : 0 ≤ S_emp := mul_nonneg (by positivity) (sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (weightFn_nonneg hv_nonneg _) (Complex.normSq_nonneg _))
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      have hsq : (Real.sqrt S_emp) ^ 2 = S_emp := Real.sq_sqrt hS_nn
      nlinarith [Real.sqrt_nonneg S_emp]
    · exact Or.inr hx_ker
  have hprob_step1 : μProd.real (stabilityEvent P Ω v m)ᶜ ≤
      2 * (n' : ℝ) * Real.exp (-Matrix.chernoffLowerRate (207 / 256) / R) :=
    (measureReal_mono hsub_event).trans ((measureReal_union_le _ _).trans (by
      rw [hE_ker_null, add_zero]; simpa [Fintype.card_fin] using hchernoff))
  have hexp_bound : Real.exp (-1 / (8 * R)) ≤ ε / (3 * (P.dim : ℝ)) := by
    have hlog_le : Real.log (3 * (P.dim : ℝ) / ε) ≤ 1 / (8 * R) := by
      rw [le_div_iff₀ (by positivity), show Real.log (3 * (P.dim : ℝ) / ε) * (8 * R) =
        (8 * κw * Real.log (3 * (P.dim : ℝ) / ε)) / (m : ℝ) by simp [R]; ring,
        div_le_one hm_pos_real]; exact hm
    calc Real.exp (-1 / (8 * R)) ≤ Real.exp (-Real.log (3 * (P.dim : ℝ) / ε)) :=
          Real.exp_le_exp.mpr (by rw [show (-1 : ℝ) / (8 * R) = -(1 / (8 * R)) by ring]; linarith)
      _ = (3 * (P.dim : ℝ) / ε)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hε0)]
      _ = ε / (3 * (P.dim : ℝ)) := inv_div _ _
  have hrate3 : Real.exp (-Matrix.chernoffLowerRate (207 / 256) / R) ≤
      (Real.exp (-1 / (8 * R))) ^ 3 := by
    rw [← Real.exp_nat_mul, show (3 : ℕ) * (-1 / (8 * R)) = -(3 / 8) / R by push_cast; ring]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg three_eighths_le_chernoffLowerRate_207_256) hR_pos.le)
  have hn_pos : (0 : ℝ) < (P.dim : ℝ) := by linarith
  have hfrac : ε ^ 2 / (P.dim : ℝ) ^ 2 ≤ 1 / 1 :=
    div_le_div₀ zero_le_one (by nlinarith) zero_lt_one (by nlinarith)
  calc μProd.real (stabilityEvent P Ω v m)ᶜ
      ≤ 2 * (n' : ℝ) * Real.exp (-Matrix.chernoffLowerRate (207 / 256) / R) := hprob_step1
    _ ≤ 2 * (P.dim : ℝ) * (Real.exp (-1 / (8 * R))) ^ 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hn'_le (by norm_num)) hrate3
          (Real.exp_pos _).le (by positivity)
    _ ≤ 2 * (P.dim : ℝ) * (ε / (3 * (P.dim : ℝ))) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hexp_bound 3)
          (by positivity)
    _ = (2 / 27 : ℝ) * (ε ^ 2 / (P.dim : ℝ) ^ 2) * ε := by field_simp [hn_pos.ne']; norm_num
    _ ≤ (2 / 27 : ℝ) * (1 / 1) * ε := by nlinarith
    _ ≤ ε / 3 := by linarith

/-- Failure probability bound for `E₂` (`approxErrorEvent`) via Markov's inequality. -/
theorem prob_compl_approxErrorEvent_le {ϱ : Measure D}
    (P : ApproxSpace D ϱ) (hP_meas : ∀ p ∈ P.carrier, Measurable p)
    {v : D → ℝ} (hv_meas : Measurable v) (hv_nonneg : ∀ y, 0 ≤ v y) (hv_int : ∫ y, v y ∂ϱ = 1)
    {f : D → ℂ} (hf_meas : Measurable f) (hf : MemLp f 2 ϱ)
    {ε : ℝ} (hε0 : 0 < ε) {m : ℕ} (hm : 0 < m) :
    (Measure.pi (fun _ : Fin m ↦ samplingMeasure ϱ v)).real
      (approxErrorEvent P v hf ε m)ᶜ ≤ ε / 3 := by
  have : IsProbabilityMeasure (samplingMeasure ϱ v) :=
    isProbabilityMeasure_samplingMeasure hv_nonneg hv_int
  let μ : Measure D := samplingMeasure ϱ v
  let fn := P.bestApprox hf
  let g : D → ℝ := fun y ↦ Complex.normSq (f y - fn.1 y)
  have hg_meas : Measurable g :=
    Complex.continuous_normSq.measurable.comp (hf_meas.sub (hP_meas fn.1 fn.2))
  have hdiff_mem : MemLp (f - fn.1) 2 ϱ := hf.sub (P.memLp_two fn.1 fn.2)
  have hg_int : Integrable g ϱ := by
    simpa [g, Complex.normSq_eq_norm_sq] using
      hdiff_mem.integrable_norm_rpow (by norm_num) (by norm_num)
  let σ : ℝ := subdomainL2Norm (f - fn.1) Set.univ ϱ
  have hσ_sq : ∫ y, g y ∂ϱ = σ ^ 2 := by
    have hsq := subdomainL2Norm_sq_eq_integral (hf := hdiff_mem.restrict Set.univ)
    rw [Measure.restrict_univ] at hsq; exact hsq.symm
  let Z₁ : D → ℝ := fun y ↦ weightFn v y * g y
  have hZ₁_meas : Measurable Z₁ := hv_meas.inv.mul hg_meas
  have hZ₁_nn : ∀ y, 0 ≤ Z₁ y := fun y ↦
    mul_nonneg (weightFn_nonneg hv_nonneg y) (Complex.normSq_nonneg _)
  have hZ₁_int : Integrable Z₁ μ := integrable_weightFn_mul_samplingMeasure
    hv_meas hv_nonneg hg_meas (fun _ ↦ Complex.normSq_nonneg _) hg_int
  have hZ₁_exp : ∫ y, Z₁ y ∂μ ≤ σ ^ 2 := by
    rw [← hσ_sq]; exact integral_weightFn_mul_samplingMeasure_le hv_meas hv_nonneg hg_meas
      (fun _ ↦ Complex.normSq_nonneg _) hg_int
  rcases eq_or_lt_of_le (subdomainL2Norm_nonneg (f - fn.1) Set.univ ϱ) with hσ0 | hσ_pos
  · let μProd := Measure.pi (fun _ : Fin m ↦ μ)
    obtain ⟨hsum_int, hsum_exp⟩ := integrable_and_integral_sum_pi hZ₁_meas hZ₁_int m
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hZ_nn : ∀ x : Fin m → D, 0 ≤ (1 / (m : ℝ)) * ∑ i : Fin m, Z₁ (x i) := fun x ↦
      mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ hZ₁_nn (x i))
    have hint_le : ∫ x, (1 / (m : ℝ)) * ∑ i : Fin m, Z₁ (x i) ∂μProd ≤ σ ^ 2 := by
      rw [integral_const_mul, hsum_exp, show (1 / (m : ℝ)) * ((m : ℝ) * ∫ y, Z₁ y ∂μ) =
        ∫ y, Z₁ y ∂μ by field_simp [hm_pos.ne']]; exact hZ₁_exp
    have hae0 := (integral_eq_zero_iff_of_nonneg hZ_nn (hsum_int.const_mul _)).mp
      (le_antisymm (hint_le.trans (by simp [σ, ← hσ0])) (integral_nonneg hZ_nn))
    have hae_mem : ∀ᵐ x ∂μProd, x ∈ approxErrorEvent P v hf ε m := by
      filter_upwards [hae0] with x hx
      change Real.sqrt ((1 / (m : ℝ)) * ∑ i : Fin m, Z₁ (x i)) ≤ Real.sqrt (3 / ε) * σ
      simp only [hx, Pi.zero_apply, Real.sqrt_zero]; positivity
    have h0 : μProd (approxErrorEvent P v hf ε m)ᶜ = 0 := ae_iff.mp hae_mem
    change μProd.real (approxErrorEvent P v hf ε m)ᶜ ≤ ε / 3
    rw [Measure.real, h0, ENNReal.toReal_zero]; positivity
  · have hsub : (approxErrorEvent P v hf ε m)ᶜ ⊆
        {x : Fin m → D | (1 / (m : ℝ)) * ∑ i : Fin m, Z₁ (x i) ≤ (3 / ε) * σ ^ 2}ᶜ := by
      intro x hx; rw [mem_compl_iff, approxErrorEvent, mem_ofPred_eq, not_le] at hx
      rw [mem_compl_iff, mem_ofPred_eq, not_le]
      change Real.sqrt (3 / ε) * σ < Real.sqrt ((1 / (m : ℝ)) * ∑ i : Fin m, Z₁ (x i)) at hx
      have hsq := pow_lt_pow_left₀ hx (mul_nonneg (Real.sqrt_nonneg _) hσ_pos.le)
        (by norm_num : 2 ≠ 0)
      rw [mul_pow, Real.sq_sqrt (div_nonneg (by norm_num) hε0.le),
        Real.sq_sqrt (mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ hZ₁_nn (x i)))] at hsq
      exact hsq
    exact (measureReal_mono hsub).trans (prob_compl_avg_le_of_expectation_le
      hZ₁_meas hZ₁_nn hZ₁_int (sq_pos_of_pos hσ_pos) hZ₁_exp hε0 hm)

/-- Failure probability bound for `E₃` (`weightAvgEvent`) via Markov's inequality. -/
theorem prob_compl_weightAvgEvent_le {ϱ : Measure D} [IsProbabilityMeasure ϱ]
    {v : D → ℝ} (hv_meas : Measurable v) (hv_nonneg : ∀ y, 0 ≤ v y) (hv_int : ∫ y, v y ∂ϱ = 1)
    {ε : ℝ} (hε0 : 0 < ε) {m : ℕ} (hm : 0 < m) :
    (Measure.pi (fun _ : Fin m ↦ samplingMeasure ϱ v)).real (weightAvgEvent v ε m)ᶜ ≤ ε / 3 := by
  have : IsProbabilityMeasure (samplingMeasure ϱ v) :=
    isProbabilityMeasure_samplingMeasure hv_nonneg hv_int
  let μ : Measure D := samplingMeasure ϱ v
  have hw_int : Integrable (weightFn v) μ := by
    simpa using integrable_weightFn_mul_samplingMeasure (ϱ := ϱ) hv_meas hv_nonneg
      (measurable_const : Measurable fun _ : D ↦ (1 : ℝ))
      (fun _ ↦ zero_le_one) (integrable_const (1 : ℝ))
  have hw_exp : ∫ y, weightFn v y ∂μ ≤ 1 := by
    rw [show ∫ y, weightFn v y ∂μ = ∫ y, weightFn v y * 1 ∂μ by simp]
    exact (integral_weightFn_mul_samplingMeasure_le hv_meas hv_nonneg measurable_const
      (fun _ ↦ zero_le_one) (integrable_const 1)).trans_eq (by simp)
  rw [show (weightAvgEvent v ε m)ᶜ =
    {x : Fin m → D | (1 / (m : ℝ)) * ∑ i : Fin m, weightFn v (x i) ≤ (3 / ε) * 1}ᶜ by
      ext x; simp [weightAvgEvent]]
  exact prob_compl_avg_le_of_expectation_le hv_meas.inv
    (weightFn_nonneg hv_nonneg) hw_int zero_lt_one hw_exp hε0 hm

/-- Union bound for `recoveryGoodEvent = E₁ ∩ E₂ ∩ E₃`. -/
theorem prob_recoveryGoodEvent {ϱ : Measure D} [IsProbabilityMeasure ϱ]
    (P : ApproxSpace D ϱ) (hP_meas : ∀ p ∈ P.carrier, Measurable p)
    {Ω : Set D} (hΩ_meas : MeasurableSet Ω) [hΩ_ne : NeZero (ϱ.restrict Ω)]
    {v : D → ℝ} (hv_meas : Measurable v) (hv_nonneg : ∀ y, 0 ≤ v y) (hv_int : ∫ y, v y ∂ϱ = 1)
    (hv_pos : ∀ᵐ y ∂(ϱ.restrict Ω), 0 < v y)
    (hκw_fin : essSup (fun y ↦ ENNReal.ofReal (weightFn v y * subdomainChristoffelFun P Ω y))
      (ϱ.restrict Ω) ≠ ⊤)
    {f : D → ℂ} (hf_meas : Measurable f) (hf : MemLp f 2 ϱ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {m : ℕ}
    (hm : 8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
      Real.log (3 * (P.dim : ℝ) / ε) ≤ (m : ℝ)) :
    1 - ε ≤
      (Measure.pi (fun _ : Fin m ↦ samplingMeasure ϱ v)).real
        (recoveryGoodEvent P Ω v hf ε m) := by
  have : IsProbabilityMeasure (samplingMeasure ϱ v) :=
    isProbabilityMeasure_samplingMeasure hv_nonneg hv_int
  let μProd : Measure (Fin m → D) := Measure.pi (fun _ : Fin m ↦ samplingMeasure ϱ v)
  have hκw_pos : 0 < subdomainWeightedChristoffelConst P Ω (weightFn v) :=
    subdomainWeightedChristoffelConst_pos P hv_pos hκw_fin
  have hlog_pos : 0 < Real.log (3 * (P.dim : ℝ) / ε) := by
    have hn_ge1 : (1 : ℝ) ≤ (P.dim : ℝ) := Nat.one_le_cast.mpr P.one_le_dim
    refine Real.log_pos ?_; rw [one_lt_div hε0]; linarith
  have hm_pos : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm)
  have h1 := prob_compl_stabilityEvent_le P hP_meas hΩ_meas hv_meas hv_nonneg hv_int hv_pos
    hκw_fin hε0 hε1 hm
  have h2 := prob_compl_approxErrorEvent_le P hP_meas hv_meas hv_nonneg hv_int hf_meas hf hε0 hm_pos
  have h3 := prob_compl_weightAvgEvent_le hv_meas hv_nonneg hv_int hε0 hm_pos
  have huniv : (Set.univ : Set (Fin m → D)) ⊆ recoveryGoodEvent P Ω v hf ε m ∪
      ((stabilityEvent P Ω v m)ᶜ ∪ (approxErrorEvent P v hf ε m)ᶜ ∪ (weightAvgEvent v ε m)ᶜ) := by
    intro x _; by_cases hx1 : x ∈ stabilityEvent P Ω v m
    · by_cases hx2 : x ∈ approxErrorEvent P v hf ε m
      · by_cases hx3 : x ∈ weightAvgEvent v ε m
        · exact Or.inl ⟨⟨hx1, hx2⟩, hx3⟩
        · exact Or.inr (Or.inr hx3)
      · exact Or.inr (Or.inl (Or.inr hx2))
    · exact Or.inr (Or.inl (Or.inl hx1))
  have hsum_le : (1 : ℝ) ≤ μProd.real (recoveryGoodEvent P Ω v hf ε m) +
      (μProd.real (stabilityEvent P Ω v m)ᶜ + μProd.real (approxErrorEvent P v hf ε m)ᶜ +
        μProd.real (weightAvgEvent v ε m)ᶜ) := by
    have hu1 := measureReal_union_le (μ := μProd) (recoveryGoodEvent P Ω v hf ε m)
      ((stabilityEvent P Ω v m)ᶜ ∪ (approxErrorEvent P v hf ε m)ᶜ ∪ (weightAvgEvent v ε m)ᶜ)
    have hu2 := measureReal_union_le (μ := μProd)
      ((stabilityEvent P Ω v m)ᶜ ∪ (approxErrorEvent P v hf ε m)ᶜ) (weightAvgEvent v ε m)ᶜ
    have hu3 := measureReal_union_le (μ := μProd) (stabilityEvent P Ω v m)ᶜ
      (approxErrorEvent P v hf ε m)ᶜ
    have hu0 := probReal_univ.symm.trans_le (measureReal_mono (μ := μProd) huniv); linarith
  change (1 : ℝ) - ε ≤ μProd.real (recoveryGoodEvent P Ω v hf ε m)
  change μProd.real (stabilityEvent P Ω v m)ᶜ ≤ ε / 3 at h1
  change μProd.real (approxErrorEvent P v hf ε m)ᶜ ≤ ε / 3 at h2
  change μProd.real (weightAvgEvent v ε m)ᶜ ≤ ε / 3 at h3; linarith

end ThreeEventConcentration

/-! ### 2. Subdomain Recovery (Lemma 1) and Full-Domain Recovery (Theorem 1) -/

section RecoveryTheorems

variable {D : Type*} [MeasurableSpace D]

private theorem subdomainL2Norm_sub_le_of_stability_and_bounds {ϱ : Measure D}
    (P : ApproxSpace D ϱ) (Ω : Set D) {v : D → ℝ} (hv_nonneg : ∀ y, 0 ≤ v y)
    (f : D → ℂ) {ε : ℝ} (hε0 : 0 < ε) {m : ℕ} {x : Fin m → D}
    (hα : (7 / 16 : ℝ) ≤ subdomainDiscreteStabilityConst P Ω (weightFn v) x)
    (hx3 : x ∈ weightAvgEvent v ε m) (fn pHat : P.carrier)
    (happrox : Real.sqrt ((1 / (m : ℝ)) *
      ∑ i : Fin m, weightFn v (x i) * Complex.normSq (f (x i) - fn.1 (x i))) ≤
      Real.sqrt (3 / ε) * subdomainL2Norm (f - fn.1) Set.univ ϱ)
    (e : Fin m → ℂ) (hmin : IsWlsMinimizer P (weightFn v) x (fun i ↦ f (x i) + e i) pHat) :
    subdomainL2Norm (fn.1 - pHat.1) Ω ϱ ≤
      (8 / Real.sqrt ε) * (subdomainL2Norm (f - fn.1) Set.univ ϱ +
        Real.sqrt (∑ i : Fin m, Complex.normSq (e i))) := by
  let pDiff : P.carrier := fn - pHat
  have hpDiff_coe : pDiff.1 = fun y ↦ fn.1 y - pHat.1 y := rfl
  have hcoerc : subdomainL2Norm (fn.1 - pHat.1) Ω ϱ ≤
      (16 / 7 : ℝ) * Real.sqrt ((1 / (m : ℝ)) *
        ∑ i : Fin m, weightFn v (x i) * Complex.normSq (fn.1 (x i) - pHat.1 (x i))) :=
    subdomainL2Norm_le_of_stability_ge P Ω (weightFn_nonneg hv_nonneg) hα pDiff
  have htri :=
    sqrt_weighted_diff_le_of_isWlsMinimizer (f := f) (e := e) (weightFn_nonneg hv_nonneg) hmin fn
  have hnoise := sqrt_weighted_noise_le_of_mem_weightAvgEvent hv_nonneg hε0 hx3 e
  have hstep : Real.sqrt ((1 / (m : ℝ)) *
      ∑ i : Fin m, weightFn v (x i) * Complex.normSq (fn.1 (x i) - pHat.1 (x i))) ≤
      2 * (Real.sqrt (3 / ε) * subdomainL2Norm (f - fn.1) Set.univ ϱ) +
        2 * (Real.sqrt (3 / ε) * Real.sqrt (∑ i : Fin m, Complex.normSq (e i))) :=
    htri.trans (add_le_add (mul_le_mul_of_nonneg_left happrox (by norm_num))
      (mul_le_mul_of_nonneg_left hnoise (by norm_num)))
  have hcomb : subdomainL2Norm (fn.1 - pHat.1) Ω ϱ ≤
      (32 / 7 : ℝ) * Real.sqrt (3 / ε) * (subdomainL2Norm (f - fn.1) Set.univ ϱ +
        Real.sqrt (∑ i : Fin m, Complex.normSq (e i))) :=
    hcoerc.trans ((mul_le_mul_of_nonneg_left hstep (by norm_num)).trans_eq (by ring))
  have hconst : (32 / 7 : ℝ) * Real.sqrt (3 / ε) ≤ 8 / Real.sqrt ε := by
    rw [Real.sqrt_div (by norm_num), ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hsq : ((32 / 7 : ℝ) * Real.sqrt 3) ^ 2 ≤ 8 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  exact hcomb.trans (mul_le_mul_of_nonneg_right hconst
    (add_nonneg (subdomainL2Norm_nonneg _ _ _) (Real.sqrt_nonneg _)))

/-- Core bound `\eqref{L2-bound-sub-E123-partial}` on `recoveryGoodEvent`. -/
theorem subdomainL2Norm_bestApprox_sub_le_of_goodEvent {ϱ : Measure D}
    (P : ApproxSpace D ϱ) (Ω : Set D) {v : D → ℝ} (hv_nonneg : ∀ y, 0 ≤ v y)
    {f : D → ℂ} (hf : MemLp f 2 ϱ) {ε : ℝ} (hε0 : 0 < ε) {m : ℕ} {x : Fin m → D}
    (hx : x ∈ recoveryGoodEvent P Ω v hf ε m) (e : Fin m → ℂ) {pHat : P.carrier}
    (hmin : IsWlsMinimizer P (weightFn v) x (fun i ↦ f (x i) + e i) pHat) :
    subdomainL2Norm ((P.bestApprox hf).1 - pHat.1) Ω ϱ ≤
      (8 / Real.sqrt ε) * (subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ ϱ +
        Real.sqrt (∑ i : Fin m, Complex.normSq (e i))) :=
  subdomainL2Norm_sub_le_of_stability_and_bounds P Ω hv_nonneg f hε0 hx.1.1 hx.2
    (P.bestApprox hf) pHat hx.1.2 e hmin

/-- Deterministic subdomain `L²` and `L^∞` error bounds on `recoveryGoodEvent`. -/
theorem accuracy_subdomain_of_mem_goodEvent {ϱ : Measure D}
    (P : ApproxSpace D ϱ) (Ω : Set D) {v : D → ℝ} (hv_nonneg : ∀ y, 0 ≤ v y)
    (hκ_fin : essSup (fun y ↦ ENNReal.ofReal (subdomainChristoffelFun P Ω y)) (ϱ.restrict Ω) ≠ ⊤)
    {f : D → ℂ} (hf : MemLp f 2 ϱ)
    (hf_ess : eLpNorm (f - (P.bestApprox hf).1) ⊤ (ϱ.restrict Ω) ≠ ⊤)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {m : ℕ} {x : Fin m → D}
    (hx : x ∈ recoveryGoodEvent P Ω v hf ε m) (e : Fin m → ℂ) {pHat : P.carrier}
    (hmin : IsWlsMinimizer P (weightFn v) x (fun i ↦ f (x i) + e i) pHat) :
    subdomainL2Norm (f - pHat.1) Ω ϱ ≤
      (9 / Real.sqrt ε) * subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ ϱ +
        (8 / Real.sqrt ε) * Real.sqrt (∑ i : Fin m, Complex.normSq (e i)) ∧
    subdomainEssSupNorm (f - pHat.1) Ω ϱ ≤
      subdomainEssSupNorm (f - (P.bestApprox hf).1) Ω ϱ +
        8 * Real.sqrt (subdomainWeightedChristoffelConst P Ω (fun _ ↦ 1) / ε) *
          subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ ϱ +
        8 * Real.sqrt (subdomainWeightedChristoffelConst P Ω (fun _ ↦ 1) / ε) *
          Real.sqrt (∑ i : Fin m, Complex.normSq (e i)) := by
  let fn := P.bestApprox hf
  let κ := subdomainWeightedChristoffelConst P Ω (fun _ ↦ 1)
  have hsub_l2 := subdomainL2Norm_bestApprox_sub_le_of_goodEvent P Ω hv_nonneg hf hε0 hx e hmin
  have hl2_tri := subdomainL2Norm_sub_le Ω ((hf.sub (P.memLp_two fn.1 fn.2)).restrict Ω)
    (((P.memLp_two fn.1 fn.2).sub (P.memLp_two pHat.1 pHat.2)).restrict Ω)
  have hone_le_inv_sqrt : 1 ≤ 1 / Real.sqrt ε := by
    refine (le_div_iff₀ (Real.sqrt_pos.mpr hε0)).mpr ?_
    have hsq : (Real.sqrt ε) ^ 2 ≤ 1 ^ 2 := by rw [Real.sq_sqrt hε0.le]; linarith
    nlinarith [Real.sqrt_nonneg ε]
  have h1 : subdomainL2Norm (f - fn.1) Ω ϱ ≤
      (1 / Real.sqrt ε) * subdomainL2Norm (f - fn.1) Set.univ ϱ :=
    (subdomainL2Norm_le_univ (hf.sub (P.memLp_two fn.1 fn.2)) Ω).trans (by
      simpa using mul_le_mul_of_nonneg_right hone_le_inv_sqrt
        (subdomainL2Norm_nonneg (f - fn.1) Set.univ ϱ))
  obtain ⟨hpDiff_top, hpDiff_linf⟩ :=
    subdomainEssSupNorm_le_sqrt_mul_subdomainL2Norm P Ω hκ_fin (fn - pHat)
  rw [Submodule.coe_sub] at hpDiff_top hpDiff_linf
  have hlinf_tri := subdomainEssSupNorm_sub_le Ω hf_ess hpDiff_top
  have hmul : Real.sqrt κ * subdomainL2Norm (fn.1 - pHat.1) Ω ϱ ≤
      8 * Real.sqrt (κ / ε) * subdomainL2Norm (f - fn.1) Set.univ ϱ +
        8 * Real.sqrt (κ / ε) * Real.sqrt (∑ i : Fin m, Complex.normSq (e i)) :=
    (mul_le_mul_of_nonneg_left hsub_l2 (Real.sqrt_nonneg _)).trans_eq (by
      rw [show κ = subdomainWeightedChristoffelConst P Ω (fun _ ↦ 1) from rfl,
        Real.sqrt_div (subdomainWeightedChristoffelConst_nonneg P Ω (fun _ ↦ 1))]; ring)
  exact ⟨by linarith only [hl2_tri, h1, hsub_l2,
      show (1 / Real.sqrt ε) * subdomainL2Norm (f - fn.1) Set.univ ϱ +
        (8 / Real.sqrt ε) * subdomainL2Norm (f - fn.1) Set.univ ϱ =
        (9 / Real.sqrt ε) * subdomainL2Norm (f - fn.1) Set.univ ϱ by ring],
    by linarith only [hlinf_tri, hpDiff_linf, hmul]⟩

/-- **Lemma 1**: Let `Ω ⊆ D` be `ϱ`-measurable and suppose
`v = dμ/dϱ` is strictly positive almost everywhere on `Ω`. Let `f ∈ L²_ϱ(D)`, `0 < ε < 1`,
`κ = κ_1(𝒫, L²_ϱ(Ω))`, and `m ≥ 8 * κ_w(𝒫, L²_ϱ(Ω)) * log(3 n / ε)`. Then with probability at
least `1 - ε` under `x_1, ..., x_m ~_{i.i.d.} μ`, for every `e ∈ ℂ^m` and every weighted
least-squares minimizer `pHat ∈ 𝒫`,
1. `‖f - pHat‖_{L²_ϱ(Ω)} ≤ (9 / √ε) ‖f - f_n‖_{L²_ϱ(D)} + (8 / √ε) ‖e‖₂`, and
2. `‖f - pHat‖_{L^∞_ϱ(Ω)} ≤ ‖f - f_n‖_{L^∞_ϱ(Ω)} +`
   `8 √(κ / ε) ‖f - f_n‖_{L²_ϱ(D)} + 8 √(κ / ε) ‖e‖₂`. -/
theorem accuracy_subdomain {ϱ : Measure D} [IsProbabilityMeasure ϱ]
    (P : ApproxSpace D ϱ) (hP_meas : ∀ p ∈ P.carrier, Measurable p)
    {Ω : Set D} (hΩ_meas : MeasurableSet Ω)
    {v : D → ℝ} (hv_meas : Measurable v) (hv_nonneg : ∀ y, 0 ≤ v y) (hv_int : ∫ y, v y ∂ϱ = 1)
    (hv_pos : ∀ᵐ y ∂(ϱ.restrict Ω), 0 < v y)
    (hκ_fin : essSup (fun y ↦ ENNReal.ofReal (subdomainChristoffelFun P Ω y)) (ϱ.restrict Ω) ≠ ⊤)
    (hκw_fin : essSup (fun y ↦ ENNReal.ofReal (weightFn v y * subdomainChristoffelFun P Ω y))
      (ϱ.restrict Ω) ≠ ⊤)
    {f : D → ℂ} (hf_meas : Measurable f) (hf : MemLp f 2 ϱ)
    (hf_ess : eLpNorm (f - (P.bestApprox hf).1) ⊤ (ϱ.restrict Ω) ≠ ⊤)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {m : ℕ}
    (hm : 8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
      Real.log (3 * (P.dim : ℝ) / ε) ≤ (m : ℝ)) :
    1 - ε ≤
      (Measure.pi (fun _ : Fin m ↦ samplingMeasure ϱ v)).real
        {x : Fin m → D | ∀ (e : Fin m → ℂ) (pHat : P.carrier),
          IsWlsMinimizer P (weightFn v) x (fun i ↦ f (x i) + e i) pHat →
          subdomainL2Norm (f - pHat.1) Ω ϱ ≤
            (9 / Real.sqrt ε) * subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ ϱ +
              (8 / Real.sqrt ε) * Real.sqrt (∑ i : Fin m, Complex.normSq (e i)) ∧
          subdomainEssSupNorm (f - pHat.1) Ω ϱ ≤
            subdomainEssSupNorm (f - (P.bestApprox hf).1) Ω ϱ +
              8 * Real.sqrt (subdomainWeightedChristoffelConst P Ω (fun _ ↦ 1) / ε) *
                subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ ϱ +
              8 * Real.sqrt (subdomainWeightedChristoffelConst P Ω (fun _ ↦ 1) / ε) *
                Real.sqrt (∑ i : Fin m, Complex.normSq (e i))} := by
  have : IsProbabilityMeasure (samplingMeasure ϱ v) :=
    isProbabilityMeasure_samplingMeasure hv_nonneg hv_int
  let fn := P.bestApprox hf
  let κ := subdomainWeightedChristoffelConst P Ω (fun _ ↦ 1)
  by_cases hΩ0 : ϱ.restrict Ω = 0
  · have huniv : {x : Fin m → D | ∀ (e : Fin m → ℂ) (pHat : P.carrier),
        IsWlsMinimizer P (weightFn v) x (fun i ↦ f (x i) + e i) pHat →
        subdomainL2Norm (f - pHat.1) Ω ϱ ≤
          (9 / Real.sqrt ε) * subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ ϱ +
            (8 / Real.sqrt ε) * Real.sqrt (∑ i : Fin m, Complex.normSq (e i)) ∧
        subdomainEssSupNorm (f - pHat.1) Ω ϱ ≤
          subdomainEssSupNorm (f - (P.bestApprox hf).1) Ω ϱ +
            8 * Real.sqrt (subdomainWeightedChristoffelConst P Ω (fun _ ↦ 1) / ε) *
              subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ ϱ +
            8 * Real.sqrt (subdomainWeightedChristoffelConst P Ω (fun _ ↦ 1) / ε) *
              Real.sqrt (∑ i : Fin m, Complex.normSq (e i))} = Set.univ := by
      ext x; simp only [mem_ofPred_eq, Set.mem_univ, iff_true]; intro e pHat _
      rw [show subdomainL2Norm (f - pHat.1) Ω ϱ = 0 by simp [subdomainL2Norm_def, hΩ0],
        show subdomainEssSupNorm (f - pHat.1) Ω ϱ = 0 by simp [subdomainEssSupNorm_def, hΩ0]]
      have h1 := subdomainEssSupNorm_nonneg (f - fn.1) Ω ϱ
      have h2 := subdomainL2Norm_nonneg (f - fn.1) Set.univ ϱ
      exact ⟨by positivity, by positivity⟩
    rw [huniv, probReal_univ]; linarith
  · have : NeZero (ϱ.restrict Ω) := ⟨hΩ0⟩
    exact (prob_recoveryGoodEvent P hP_meas hΩ_meas hv_meas hv_nonneg hv_int hv_pos
      hκw_fin hf_meas hf hε0 hε1 hm).trans (measureReal_mono fun x hx e pHat hmin ↦
        accuracy_subdomain_of_mem_goodEvent P Ω hv_nonneg hκ_fin hf hf_ess hε0 hε1 hx e hmin)

/-- **Theorem 1**: Specialization of Lemma 1 to `Ω = Set.univ` (`D`).
Suppose `v = dμ/dϱ` is strictly positive almost everywhere on `D`, `f ∈ L²_ϱ(D)`, `0 < ε < 1`,
`κ = weightedChristoffelConst P 1`, and
`m ≥ 8 * weightedChristoffelConst P (weightFn v) * log(3n/ε)`.
Then with probability at least `1 - ε`, for every `e ∈ ℂ^m`, the weighted least-squares minimizer
`pHat ∈ 𝒫` is unique and satisfies both full-domain error bounds. -/
theorem accuracy_fullDomain_of_pos {ϱ : Measure D} [IsProbabilityMeasure ϱ]
    (P : ApproxSpace D ϱ) (hP_meas : ∀ p ∈ P.carrier, Measurable p)
    {v : D → ℝ} (hv_meas : Measurable v) (hv_nonneg : ∀ y, 0 ≤ v y) (hv_int : ∫ y, v y ∂ϱ = 1)
    (hv_pos : ∀ᵐ y ∂ϱ, 0 < v y)
    (hκ_fin : essSup (fun y ↦ ENNReal.ofReal (christoffelFun P y)) ϱ ≠ ⊤)
    (hκw_fin : essSup (fun y ↦ ENNReal.ofReal (weightFn v y * christoffelFun P y)) ϱ ≠ ⊤)
    {f : D → ℂ} (hf_meas : Measurable f) (hf : MemLp f 2 ϱ)
    (hf_ess : eLpNorm (f - (P.bestApprox hf).1) ⊤ ϱ ≠ ⊤)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {m : ℕ}
    (hm : 8 * weightedChristoffelConst P (weightFn v) *
      Real.log (3 * (P.dim : ℝ) / ε) ≤ (m : ℝ)) :
    1 - ε ≤
      (Measure.pi (fun _ : Fin m ↦ samplingMeasure ϱ v)).real
        {x : Fin m → D | ∀ (e : Fin m → ℂ),
          (∃! pHat : P.carrier,
            IsWlsMinimizer P (weightFn v) x (fun i ↦ f (x i) + e i) pHat) ∧
          ∀ (pHat : P.carrier),
            IsWlsMinimizer P (weightFn v) x (fun i ↦ f (x i) + e i) pHat →
            subdomainL2Norm (f - pHat.1) Set.univ ϱ ≤
              (9 / Real.sqrt ε) * subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ ϱ +
                (8 / Real.sqrt ε) * Real.sqrt (∑ i : Fin m, Complex.normSq (e i)) ∧
            subdomainEssSupNorm (f - pHat.1) Set.univ ϱ ≤
              subdomainEssSupNorm (f - (P.bestApprox hf).1) Set.univ ϱ +
                8 * Real.sqrt (weightedChristoffelConst P (fun _ ↦ 1) / ε) *
                  subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ ϱ +
                8 * Real.sqrt (weightedChristoffelConst P (fun _ ↦ 1) / ε) *
                  Real.sqrt (∑ i : Fin m, Complex.normSq (e i))} := by
  have : IsProbabilityMeasure (samplingMeasure ϱ v) :=
    isProbabilityMeasure_samplingMeasure hv_nonneg hv_int
  have : NeZero (ϱ.restrict Set.univ) := by rw [Measure.restrict_univ]; infer_instance
  have hκ_fin' : essSup (fun y ↦ ENNReal.ofReal (subdomainChristoffelFun P Set.univ y))
      (ϱ.restrict Set.univ) ≠ ⊤ := by
    simpa only [Measure.restrict_univ, subdomainChristoffelFun_univ] using hκ_fin
  exact (prob_recoveryGoodEvent P hP_meas MeasurableSet.univ hv_meas hv_nonneg hv_int
    (by rwa [Measure.restrict_univ])
    (by simpa only [Measure.restrict_univ, subdomainChristoffelFun_univ] using hκw_fin)
    hf_meas hf hε0 hε1 (by simpa only [subdomainWeightedChristoffelConst_univ] using hm)).trans
    (measureReal_mono fun x hx e ↦ ⟨by
      obtain ⟨p₀, hp₀⟩ :=
        exists_wlsMinimizer P (weightFn_nonneg hv_nonneg) x (fun i ↦ f (x i) + e i)
      exact ⟨p₀, hp₀, fun p₁ hp₁ ↦ wlsMinimizer_unique_of_stability_pos (weightFn_nonneg hv_nonneg)
        (empirical_normSq_pos_of_univ_stability_pos P (lt_of_lt_of_le (by norm_num) hx.1.1))
        hp₁ hp₀⟩,
    fun pHat hmin ↦ by
      simpa only [subdomainWeightedChristoffelConst_univ] using
        accuracy_subdomain_of_mem_goodEvent P Set.univ hv_nonneg hκ_fin'
          hf (by rwa [Measure.restrict_univ]) hε0 hε1 hx e hmin⟩)

end RecoveryTheorems

end Papers.arxiv_2502_10613
