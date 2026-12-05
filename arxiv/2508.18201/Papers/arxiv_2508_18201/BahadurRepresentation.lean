module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braghadeesh Lakshminarayanan, Cristian R.
   Rojas, "On Asymptotic Analysis of the Two-Stage Approach: Towards Data-Driven Parameter
   Estimation", arXiv:2508.18201 (v1), https://arxiv.org/abs/2508.18201. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18201.EmpiricalQuantileClt

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Ghosh–Bahadur Weak Linear Representation and Sample Quantile Central Limit Theorem

This module formalizes the unconditional univariate sample quantile central limit theorem
(`\label{eq: Ascov of quantiles}`, Section 3.3, lines 1182–1186) of Braghadeesh Lakshminarayanan
and Cristian R. Rojas, *"On Asymptotic Analysis of the Two-Stage Approach: Towards Data-Driven
Parameter Estimation"* (`arXiv:2508.18201v1`), under standard Lean axioms, via Ghosh's weak
Bahadur linear representation:

1. **Ghosh–Bahadur Weak Linear Representation (`tendsto_measureReal_bahadur_remainder`)**: proves
   that the $\sqrt{N}$-scaled quantile linearization remainder
   $\sqrt{N}(y_{(\lfloor \gamma N \rfloor)} - q) - \sqrt{N}(\gamma - F_N(q)) / f_q$ converges to
   $0$ in probability under positive CDF differentiability at $q$.
2. **Univariate Sample Quantile Central Limit Theorem (`tendstoInDistribution_sampleQuantile` and
   `tendstoInDistribution_sampleQuantile_populationQuantile`)**: combines the empirical CDF CLT,
   linear Delta method, and Slutsky's theorem to establish
   $\sqrt{N}(y_{(\lfloor \gamma N \rfloor)} - F_\theta^{-1}(\gamma)) \xrightarrow{d}
   \mathcal{N}(0, \gamma(1 - \gamma) / f_\theta(F_\theta^{-1}(\gamma))^2)$.

## Main declarations

- `Papers.«arxiv-2508.18201».tendsto_measureReal_bahadur_remainder`
- `Papers.«arxiv-2508.18201».tendstoInDistribution_sampleQuantile`
- `Papers.«arxiv-2508.18201».tendstoInDistribution_sampleQuantile_populationQuantile`

## Source correspondence

- Section 3.3 (`\label{eq: Ascov of quantiles}`, `main_rough.tex` lines 1182–1186):
  `tendsto_measureReal_bahadur_remainder`, `tendstoInDistribution_sampleQuantile`,
  `tendstoInDistribution_sampleQuantile_populationQuantile`.

## Formalization notes

See `README.md#formalization-notes`: on line 1182, additive Slutsky transfer from Eq. (25) to
Eq. (26) requires $\sqrt{N}$-scaled remainder convergence in probability rather than unscaled
almost-sure convergence alone; `tendsto_measureReal_bahadur_remainder` proves Ghosh's
unconditional weak Bahadur representation under the paper's differentiability assumptions, yielding
`tendstoInDistribution_sampleQuantile` with zero extra hypotheses.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2508_18201

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Section 3.3: Ghosh–Bahadur Linear Representation and Sample Quantile CLT -/

private theorem tendsto_sqrt_natCast_atTop :
    Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop := by
  simp_rw [Real.sqrt_eq_rpow]
  exact (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop

private theorem inv_sqrt_mul_sub_eq_sqrt_mul {N : ℕ} (S c : ℝ) :
    (√(N : ℝ))⁻¹ * (S - (N : ℝ) * c) = √(N : ℝ) * ((N : ℝ)⁻¹ * S - c) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hsqrt_ne : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    field_simp [hsqrt_ne, hN_pos.ne']; ring_nf; rw [Real.sq_sqrt hN_pos.le]; ring

private theorem integrable_indicator_Iic_comp (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (x : ℝ) :
    Integrable (fun ω ↦ (Set.Iic x).indicator (1 : ℝ → ℝ) (Y ω)) P :=
  Integrable.of_mem_Icc 0 1 ((measurable_const.indicator measurableSet_Iic).comp_aemeasurable hY)
    (ae_of_all _ fun ω ↦ ⟨Set.indicator_apply_nonneg fun _ ↦ zero_le_one,
      Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) (Y ω)⟩)

private theorem integral_indicator_Iic_eq_cdf_map (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (x : ℝ) :
    (∫ ω, (Set.Iic x).indicator (1 : ℝ → ℝ) (Y ω) ∂P) = cdf (P.map Y) x := by
  have h_meas : Measurable ((Set.Iic x).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Iic
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by simp [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ]⟩
  rw [← integral_map hY h_meas.aestronglyMeasurable]
  change (∫ u, (Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) u ∂(P.map Y)) = cdf (P.map Y) x
  rw [integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one, cdf_eq_real]

private theorem memLp_finset_sum_real {ι : Type*} (P : Measure Ω) (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    rw [← Pi.add_def]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem integral_finset_sum_of_memLp {ι : Type*} (P : Measure Ω) [IsFiniteMeasure P]
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha_int : Integrable (f a) P := (hf a (Finset.mem_cons_self a s)).integrable one_le_two
    have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      (memLp_finset_sum_real P s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)).integrable one_le_two
    simp_rw [Finset.sum_cons]
    rw [integral_add ha_int hs_int, ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private theorem tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ i ∈ s, f i N) atTop (𝓝 0) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    simpa only [add_zero] using
      (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem tendsto_quantile_threshold_shift {F : ℝ → ℝ} {γ q f_q : ℝ}
    (hγ0 : 0 ≤ γ) (hq : F q = γ) (hderiv : HasDerivAt F f_q q) (t : ℝ) :
    Tendsto (fun N : ℕ ↦
        ((N : ℝ) * F (q + t / Real.sqrt (N : ℝ)) - (⌊γ * (N : ℝ)⌋₊ : ℝ)) / Real.sqrt (N : ℝ))
      atTop (𝓝 (f_q * t)) := by
  have h_inv_sqrt : Tendsto (fun N : ℕ ↦ (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_sqrt_natCast_atTop
  have h_floor_err : Tendsto
      (fun N : ℕ ↦ (γ * (N : ℝ) - (⌊γ * (N : ℝ)⌋₊ : ℝ)) / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun N ↦ div_nonneg
        (sub_nonneg.mpr (Nat.floor_le (mul_nonneg hγ0 (Nat.cast_nonneg N)))) (Real.sqrt_nonneg _))
      (fun N ↦ ?_) h_inv_sqrt
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right (by linarith [Nat.lt_floor_add_one (γ * (N : ℝ))])
      (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (one_mul _)
  have h_main : Tendsto
      (fun N : ℕ ↦ Real.sqrt (N : ℝ) * (F (q + t / Real.sqrt (N : ℝ)) - γ))
      atTop (𝓝 (f_q * t)) := by
    by_cases ht : t = 0
    · subst ht; simp [hq]
    · have h_shift : Tendsto (fun N : ℕ ↦ q + t / Real.sqrt (N : ℝ)) atTop (𝓝[≠] q) := by
        rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
        · have h_mul : Tendsto (fun N : ℕ ↦ t * (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) := by
            simpa only [mul_zero] using h_inv_sqrt.const_mul t
          simpa only [add_zero, div_eq_mul_inv] using (tendsto_const_nhds (x := q)).add h_mul
        · filter_upwards [eventually_gt_atTop 0] with N hN
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left]
          exact div_ne_zero ht (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
      rw [mul_comm f_q t]
      refine ((hderiv.tendsto_slope.comp h_shift).const_mul t).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
      dsimp only [Function.comp]
      rw [slope_def_field, hq, add_sub_cancel_left]; field_simp [hsqrt_ne, ht]
  simpa only [add_zero] using (h_main.add h_floor_err).congr' (by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    field_simp [hsqrt_ne]; rw [Real.sq_sqrt hN_pos.le]; ring)

private theorem measureReal_sqrt_mul_avg_sub_ge_le (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (h_indep : iIndepFun Y P) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    {g : ℝ → ℝ} (hg : Measurable g) (hbdd : ∀ u, |g u| ≤ 1) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | δ ≤ |Real.sqrt (N : ℝ) *
      ((N : ℝ)⁻¹ * (∑ j : Fin N, g (Y j ω)) - ∫ ω', g (Y 0 ω') ∂P)|} ≤
      (∫ ω, (g (Y 0 ω)) ^ 2 ∂P) / δ ^ 2 := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let c : ℝ := ∫ ω', g (Y 0 ω') ∂P
  let D_nat : ℕ → Ω → ℝ := fun j ω ↦ g (Y j ω) - c
  have hD_indep : iIndepFun D_nat P :=
    h_indep.comp (fun _ u ↦ g u - c) (fun _ ↦ hg.sub measurable_const)
  let D : Fin N → Ω → ℝ := fun j ↦ D_nat j
  have hg_Lp (j : ℕ) : MemLp (fun ω ↦ g (Y j ω)) 2 P :=
    MemLp.of_bound (hg.comp_aemeasurable (h_ident j).aemeasurable_fst).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hbdd (Y j ω)))
  have hD_Lp (j : Fin N) : MemLp (D j) 2 P := (hg_Lp j).sub (memLp_const c)
  have hD_mean (j : Fin N) : ∫ ω, D j ω ∂P = 0 := by
    have h_id_int : (∫ ω, g (Y j ω) ∂P) = c := ((h_ident j).comp hg).integral_eq
    rw [integral_sub ((hg_Lp j).integrable one_le_two) (integrable_const c),
      h_id_int, integral_const, probReal_univ, one_smul, sub_self]
  let S : Ω → ℝ := fun ω ↦ (Real.sqrt (N : ℝ))⁻¹ * ∑ j : Fin N, D j ω
  have hS_Lp : MemLp S 2 P := (memLp_finset_sum_real P Finset.univ fun j _ ↦ hD_Lp j).const_mul _
  have hS_mean : ∫ ω, S ω ∂P = 0 := by
    simp only [S]
    rw [integral_const_mul, integral_finset_sum_of_memLp P Finset.univ fun j _ ↦ hD_Lp j,
      Finset.sum_eq_zero fun j _ ↦ hD_mean j, mul_zero]
  have hS_var : Var[S; P] ≤ ∫ ω, (g (Y 0 ω)) ^ 2 ∂P := by
    simp only [S]
    rw [variance_const_mul, inv_pow, Real.sq_sqrt hN_pos.le, variance_fun_sum hD_Lp]
    have hsum_eq : (∑ i : Fin N, ∑ j : Fin N, cov[D i, D j; P]) = ∑ i : Fin N, Var[D i; P] :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_eq_single i (fun j _ hij ↦
          (hD_indep.indepFun (Fin.val_ne_of_ne hij.symm)).covariance_eq_zero (hD_Lp i) (hD_Lp j))
          (fun hnot ↦ absurd (Finset.mem_univ i) hnot)]
        exact covariance_self (hD_Lp i).aemeasurable
    have hDi_le (i : Fin N) : Var[D i; P] ≤ ∫ ω, (g (Y 0 ω)) ^ 2 ∂P := by
      have h_id_sq : (∫ x, ((fun u ↦ g u ^ 2) ∘ Y i) x ∂P) =
          ∫ x, ((fun u ↦ g u ^ 2) ∘ Y 0) x ∂P :=
        ((h_ident i).comp (hg.pow_const 2)).integral_eq
      have h_sq_eq : (∫ x, ((fun ω ↦ g (Y i ω)) ^ 2) x ∂P) = ∫ ω, (g (Y 0 ω)) ^ 2 ∂P := by
        simpa only [Pi.pow_apply, Function.comp_apply] using h_id_sq
      exact (variance_sub_const (hg_Lp i).aestronglyMeasurable c).trans_le
        ((variance_le_expectation_sq (hg_Lp i).aestronglyMeasurable).trans_eq h_sq_eq)
    rw [hsum_eq]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ ↦ hDi_le i)
      (inv_nonneg.mpr hN_pos.le)).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hN_pos.ne']
  have hcheb := meas_ge_le_variance_div_sq hS_Lp hδ
  simp only [hS_mean, sub_zero] at hcheb
  have hS_eq (ω : Ω) : S ω = Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ * (∑ j : Fin N, g (Y j ω)) - c) := by
    dsimp only [S, D, D_nat]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, inv_sqrt_mul_sub_eq_sqrt_mul]
  have hset_eq : {ω | δ ≤ |Real.sqrt (N : ℝ) *
      ((N : ℝ)⁻¹ * (∑ j : Fin N, g (Y j ω)) - ∫ ω', g (Y 0 ω') ∂P)|} = {ω | δ ≤ |S ω|} := by
    ext ω; simp only [Set.mem_ofPred_eq, hS_eq]; rfl
  rw [hset_eq]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg S P) (sq_nonneg δ))]
  exact div_le_div_of_nonneg_right hS_var (sq_nonneg δ)

private theorem integral_indicator_Iic_sub_sq (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (a b : ℝ) :
    (∫ ω, ((Set.Iic a).indicator (1 : ℝ → ℝ) (Y ω) -
      (Set.Iic b).indicator (1 : ℝ → ℝ) (Y ω)) ^ 2 ∂P) =
      |cdf (P.map Y) a - cdf (P.map Y) b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, ← this b a (le_of_not_ge hab)]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; ring)
  have hpt (ω : Ω) : ((Set.Iic a).indicator (1 : ℝ → ℝ) (Y ω) -
      (Set.Iic b).indicator (1 : ℝ → ℝ) (Y ω)) ^ 2 =
      (Set.Iic b).indicator (1 : ℝ → ℝ) (Y ω) - (Set.Iic a).indicator (1 : ℝ → ℝ) (Y ω) := by
    by_cases h1 : Y ω ≤ a
    · have h2 : Y ω ≤ b := h1.trans hab; simp [h1, h2]
    · by_cases h2 : Y ω ≤ b <;> simp [h1, h2]
  simp_rw [hpt]
  rw [integral_sub (integrable_indicator_Iic_comp P hY b) (integrable_indicator_Iic_comp P hY a),
    integral_indicator_Iic_eq_cdf_map P hY b, integral_indicator_Iic_eq_cdf_map P hY a,
    abs_of_nonpos (sub_nonpos.mpr (monotone_cdf (P.map Y) hab)), neg_sub]

private theorem measureReal_subset_union_biUnion_le {α : Type*} (P : Measure Ω)
    [IsProbabilityMeasure P] {E A : Set Ω} {s : Finset α} {B : α → Set Ω}
    (hsub : E ⊆ A ∪ ⋃ m ∈ s, B m) : P.real E ≤ P.real A + ∑ m ∈ s, P.real (B m) := by
  have hle : P E ≤ P A + ∑ m ∈ s, P (B m) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (measure_biUnion_finset_le s B)))
  have hsum_ne_top : (∑ m ∈ s, P (B m)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun m _ ↦ measure_ne_top P (B m)
  have htop : P A + ∑ m ∈ s, P (B m) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top P A, hsum_ne_top⟩
  refine (ENNReal.toReal_mono htop hle).trans_eq ?_
  rw [ENNReal.toReal_add (measure_ne_top P A) hsum_ne_top,
    ENNReal.toReal_sum fun m _ ↦ measure_ne_top P (B m)]; rfl

/-- **Ghosh–Bahadur Weak Linear Representation of Sample Quantiles**: for i.i.d. observations
`Y : ℕ → Ω → ℝ` under a probability measure `P`, interior level $\gamma \in (0, 1)$, and
`HasDerivAt (cdf (P.map (Y 0))) f_q q` with `0 < f_q` and `cdf (P.map (Y 0)) q = γ`, the
$\sqrt{N}$-scaled linear approximation remainder
$\sqrt{N}(y_{(\lfloor \gamma N \rfloor)} - q) - \sqrt{N}(\gamma - F_N(q)) / f_q$ converges to $0$
in probability as $N \to \infty$. -/
theorem tendsto_measureReal_bahadur_remainder (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (h_indep : iIndepFun Y P) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    {γ q f_q : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (hf_q : 0 < f_q)
    (hq : cdf (P.map (Y 0)) q = γ) (hderiv : HasDerivAt (cdf (P.map (Y 0))) f_q q)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ P.real {ω | ε ≤
      |Real.sqrt (N : ℝ) * (sampleQuantile (fun j : Fin N ↦ Y j ω) γ - q) -
        Real.sqrt (N : ℝ) * (γ - tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) q) / f_q|})
      atTop (𝓝 0) := by
  let μ := P.map (Y 0)
  let V : ℕ → Ω → ℝ := fun N ω ↦
    Real.sqrt (N : ℝ) * (sampleQuantile (fun j : Fin N ↦ Y j ω) γ - q)
  let W : ℕ → Ω → ℝ := fun N ω ↦
    Real.sqrt (N : ℝ) * (γ - tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) q) / f_q
  let Z : ℝ → ℕ → Ω → ℝ := fun t N ω ↦
    Real.sqrt (N : ℝ) * ((⌊γ * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) -
      tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) (q + t / Real.sqrt (N : ℝ))) / f_q + t
  have hVZ_iff (t : ℝ) {N : ℕ} (hfl : 0 < ⌊γ * (N : ℝ)⌋₊ ∧ ⌊γ * (N : ℝ)⌋₊ ≤ N) (ω : Ω) :
      V N ω ≤ t ↔ Z t N ω ≤ t := by
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le hfl.1 hfl.2))
    dsimp only [V, Z]
    rw [← le_div_iff₀' hsqrt_pos, sub_le_iff_le_add',
      sampleQuantile_le_iff_tsEmpiricalCdf _ hfl, add_le_iff_nonpos_left, div_nonpos_iff]
    exact ⟨fun hle ↦ Or.inr ⟨mul_nonpos_of_nonneg_of_nonpos hsqrt_pos.le (sub_nonpos.mpr hle),
      hf_q.le⟩, fun h ↦ h.elim (fun ⟨_, hfq⟩ ↦ by linarith) (fun ⟨hm, _⟩ ↦ by nlinarith)⟩
  have hZW_prob (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
      Tendsto (fun N : ℕ ↦ P.real {ω | δ ≤ |Z t N ω - W N ω|}) atTop (𝓝 0) := by
    let b : ℕ → ℝ := fun N ↦ t - (((N : ℝ) * cdf μ (q + t / Real.sqrt (N : ℝ)) -
      (⌊γ * (N : ℝ)⌋₊ : ℝ)) / Real.sqrt (N : ℝ)) / f_q
    have hb_zero : Tendsto b atTop (𝓝 0) := by
      have hsh := (tendsto_quantile_threshold_shift hγ.1.le hq hderiv t).div_const f_q
      rw [mul_div_cancel_left₀ t hf_q.ne'] at hsh
      simpa only [sub_self] using (tendsto_const_nhds (x := t)).sub hsh
    have hcdf_zero : Tendsto
        (fun N : ℕ ↦ |cdf μ q - cdf μ (q + t / Real.sqrt (N : ℝ))| / (f_q * (δ / 2)) ^ 2)
        atTop (𝓝 0) := by
      have h_inv_sqrt : Tendsto (fun N : ℕ ↦ (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_sqrt_natCast_atTop
      have h_mul : Tendsto (fun N : ℕ ↦ t * (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa only [mul_zero] using h_inv_sqrt.const_mul t
      have h_arg : Tendsto (fun N : ℕ ↦ q + t / Real.sqrt (N : ℝ)) atTop (𝓝 q) := by
        simpa only [div_eq_mul_inv, add_zero] using (tendsto_const_nhds (x := q)).add h_mul
      have h_cdf_arg : Tendsto (fun N : ℕ ↦ cdf μ (q + t / Real.sqrt (N : ℝ)))
          atTop (𝓝 (cdf μ q)) := hderiv.continuousAt.tendsto.comp h_arg
      have h_sub := ((tendsto_const_nhds (x := cdf μ q)).sub h_cdf_arg).abs
      rw [sub_self, abs_zero] at h_sub
      simpa using h_sub.div_const ((f_q * (δ / 2)) ^ 2)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hcdf_zero
    filter_upwards [eventually_gt_atTop 0,
      hb_zero.eventually (Metric.ball_mem_nhds 0 (half_pos hδ))] with N hN hbN
    rw [Real.dist_eq, sub_zero] at hbN
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    let qN : ℝ := q + t / Real.sqrt (N : ℝ)
    let gN : ℝ → ℝ := fun u ↦
      (Set.Iic q).indicator (1 : ℝ → ℝ) u - (Set.Iic qN).indicator (1 : ℝ → ℝ) u
    have hgN_meas : Measurable gN :=
      (measurable_const.indicator measurableSet_Iic).sub
        (measurable_const.indicator measurableSet_Iic)
    have hgN_bdd (u : ℝ) : |gN u| ≤ 1 := by
      by_cases h1 : u ≤ q <;> by_cases h2 : u ≤ qN <;> simp [gN, h1, h2]
    have hgN_mean : ∫ ω', gN (Y 0 ω') ∂P = cdf μ q - cdf μ qN := by
      rw [integral_sub (integrable_indicator_Iic_comp P (h_ident 0).aemeasurable_fst q)
        (integrable_indicator_Iic_comp P (h_ident 0).aemeasurable_fst qN),
        integral_indicator_Iic_eq_cdf_map P (h_ident 0).aemeasurable_fst q,
        integral_indicator_Iic_eq_cdf_map P (h_ident 0).aemeasurable_fst qN]
    have hsub_set : {ω | δ ≤ |Z t N ω - W N ω|} ⊆ {ω | f_q * (δ / 2) ≤
        |Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ * (∑ j : Fin N, gN (Y j ω)) -
          ∫ ω', gN (Y 0 ω') ∂P)|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have havg : (N : ℝ)⁻¹ * (∑ j : Fin N, gN (Y j ω)) =
          tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) q -
            tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) qN := by
        simp only [gN, Finset.sum_sub_distrib, tsEmpiricalCdf_apply, mul_sub]
      have hZW_eq : Z t N ω - W N ω = b N + f_q⁻¹ * (Real.sqrt (N : ℝ) *
          ((N : ℝ)⁻¹ * (∑ j : Fin N, gN (Y j ω)) - ∫ ω', gN (Y 0 ω') ∂P)) := by
        rw [havg, hgN_mean]; dsimp only [Z, W, b, μ]; rw [hq]
        change √(N : ℝ) * ((⌊γ * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) -
            tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) qN) / f_q + t -
          √(N : ℝ) * (γ - tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) q) / f_q =
          t - ((N : ℝ) * cdf (P.map (Y 0)) qN - (⌊γ * (N : ℝ)⌋₊ : ℝ)) / √(N : ℝ) / f_q +
          f_q⁻¹ * (√(N : ℝ) * (tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) q -
            tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) qN - (γ - cdf (P.map (Y 0)) qN)))
        field_simp [hf_q.ne', hsqrt_pos.ne', hN_pos.ne']; ring_nf; rw [Real.sq_sqrt hN_pos.le]; ring
      rw [hZW_eq] at hω
      have htri := hω.trans (abs_add_le _ _)
      rw [abs_mul, abs_of_pos (inv_pos.mpr hf_q)] at htri
      have hmul := mul_le_mul_of_nonneg_left (by linarith : δ / 2 ≤ f_q⁻¹ * |Real.sqrt (N : ℝ) *
        ((N : ℝ)⁻¹ * (∑ j : Fin N, gN (Y j ω)) - ∫ ω', gN (Y 0 ω') ∂P)|) hf_q.le
      rwa [mul_inv_cancel_left₀ hf_q.ne'] at hmul
    refine (measureReal_mono hsub_set).trans ((measureReal_sqrt_mul_avg_sub_ge_le P h_indep
      h_ident hgN_meas hgN_bdd hN (by positivity)).trans_eq ?_)
    rw [integral_indicator_Iic_sub_sq P (h_ident 0).aemeasurable_fst q qN]
  rw [Metric.tendsto_nhds]; intro η hη
  let M : ℝ := max 1 (2 / (f_q ^ 2 * η) + 1)
  have hM_ge : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  have hM_tail : 1 / (f_q * M) ^ 2 < η / 2 := by
    have hgt : 2 / (f_q ^ 2 * η) < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hmul : 2 / η < f_q ^ 2 * M := by
      have hm := mul_lt_mul_of_pos_left hgt (sq_pos_of_pos hf_q)
      rwa [show f_q ^ 2 * (2 / (f_q ^ 2 * η)) = 2 / η by field_simp [hf_q.ne']] at hm
    rw [div_lt_iff₀ (sq_pos_of_pos (mul_pos hf_q hM_pos))]
    have hη_mul := mul_lt_mul_of_pos_left
      (hmul.trans_le (by nlinarith [sq_pos_of_pos hf_q] : f_q ^ 2 * M ≤ (f_q * M) ^ 2))
      (half_pos hη)
    rwa [show η / 2 * (2 / η) = 1 by field_simp [hη.ne']] at hη_mul
  let δ : ℝ := ε / 3
  have hδ_pos : 0 < δ := by positivity
  let K : ℕ := ⌊2 * M / δ⌋₊ + 1
  let t_grid : ℕ → ℝ := fun m ↦ (-M - δ) + (m : ℝ) * δ
  have h_sum_zero : Tendsto (fun N ↦ ∑ m ∈ Finset.range (K + 4),
      P.real {ω | δ ≤ |Z (t_grid m) N ω - W N ω|}) atTop (𝓝 0) :=
    tendsto_finset_sum_zero (Finset.range (K + 4)) fun m _ ↦ hZW_prob (t_grid m) hδ_pos
  filter_upwards [eventually_gt_atTop 0, eventually_floor_mem_of_mem_Ioo hγ,
    h_sum_zero.eventually (gt_mem_nhds (half_pos hη))] with N hN hfl hsum_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hW_tail : P.real {ω | M ≤ |W N ω|} ≤ 1 / (f_q * M) ^ 2 := by
    let g0 : ℝ → ℝ := (Set.Iic q).indicator (1 : ℝ → ℝ)
    have hg0_meas : Measurable g0 := measurable_const.indicator measurableSet_Iic
    have hg0_bdd (u : ℝ) : |g0 u| ≤ 1 := by by_cases h : u ≤ q <;> simp [g0, h]
    have hg0_mean : ∫ ω', g0 (Y 0 ω') ∂P = γ :=
      (integral_indicator_Iic_eq_cdf_map P (h_ident 0).aemeasurable_fst q).trans hq
    have hset : {ω | M ≤ |W N ω|} = {ω | f_q * M ≤ |Real.sqrt (N : ℝ) *
        ((N : ℝ)⁻¹ * (∑ j : Fin N, g0 (Y j ω)) - ∫ ω', g0 (Y 0 ω') ∂P)|} := by
      ext ω; simp only [Set.mem_ofPred_eq, hg0_mean, W, tsEmpiricalCdf_apply, g0]
      rw [abs_div, abs_of_pos hf_q, le_div_iff₀ hf_q, mul_comm M f_q, ← abs_neg,
        neg_mul_eq_mul_neg, neg_sub]
    rw [hset]
    refine (measureReal_sqrt_mul_avg_sub_ge_le P h_indep h_ident hg0_meas hg0_bdd hN
      (mul_pos hf_q hM_pos)).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const 1)
      (ae_of_all _ fun ω ↦ ?_)).trans (by simp)
    dsimp only; rw [← sq_abs]; nlinarith [hg0_bdd (Y 0 ω), abs_nonneg (g0 (Y 0 ω))]
  have hcover : {ω | ε ≤ |V N ω - W N ω|} ⊆ {ω | M ≤ |W N ω|} ∪
      ⋃ m ∈ Finset.range (K + 4), {ω | δ ≤ |Z (t_grid m) N ω - W N ω|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range, not_or,
      not_exists, not_le] at hnot
    obtain ⟨hW_lt, hgrid⟩ := hnot
    rw [abs_lt] at hW_lt
    let u : ℝ := (W N ω + M) / δ
    have hu_pos : 0 < u := div_pos (by linarith [hW_lt.1]) hδ_pos
    let j : ℕ := ⌊u⌋₊
    have hj_lt_K : j < K := Nat.lt_succ_of_le (Nat.floor_mono
      ((div_lt_div_iff_of_pos_right hδ_pos).mpr (by linarith [hW_lt.2])).le)
    have hj_lo : t_grid (j + 1) ≤ W N ω := by
      have hfl_le := (le_div_iff₀ hδ_pos).mp (Nat.floor_le hu_pos.le)
      dsimp only [t_grid]; push_cast; linarith
    have hj_hi : W N ω < t_grid (j + 2) := by
      have hfl_gt := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one u)
      dsimp only [t_grid]; push_cast; linarith
    have hV_le : V N ω ≤ t_grid (j + 3) := (hVZ_iff (t_grid (j + 3)) hfl ω).mpr (by
      have hstep : t_grid (j + 2) + δ = t_grid (j + 3) := by dsimp only [t_grid]; push_cast; ring
      linarith [(abs_lt.mp (hgrid (j + 3) (by omega))).2])
    have hV_gt : t_grid j < V N ω := lt_of_not_ge ((hVZ_iff (t_grid j) hfl ω).not.mpr
      (not_le_of_gt (by
        have hstep : t_grid (j + 1) - δ = t_grid j := by dsimp only [t_grid]; push_cast; ring
        linarith [(abs_lt.mp (hgrid j (by omega))).1])))
    have hspan_hi : t_grid (j + 3) = t_grid (j + 1) + 2 * δ := by
      dsimp only [t_grid]; push_cast; ring
    have hspan_lo : t_grid (j + 2) = t_grid j + 2 * δ := by dsimp only [t_grid]; push_cast; ring
    exact not_lt_of_ge hω (abs_lt.mpr ⟨by linarith [show 3 * δ = ε by dsimp only [δ]; ring],
      by linarith [show 3 * δ = ε by dsimp only [δ]; ring]⟩)
  linarith [measureReal_subset_union_biUnion_le P hcover]

/-- **Sample Quantile Central Limit Theorem**: for i.i.d. observations `Y : ℕ → Ω → ℝ` under `P`,
$\gamma \in (0, 1)$, and `HasDerivAt (cdf (P.map (Y 0))) f_q q` with `0 < f_q` and
`cdf (P.map (Y 0)) q = γ`,
$\sqrt{N}(y_{(\lfloor \gamma N \rfloor)} - q) \xrightarrow{d}
\mathcal{N}(0, \gamma(1 - \gamma) / f_q^2)$. -/
theorem tendstoInDistribution_sampleQuantile (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (h_indep : iIndepFun Y P) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    {γ q f_q : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (hf_q : 0 < f_q)
    (hq : cdf (P.map (Y 0)) q = γ) (hderiv : HasDerivAt (cdf (P.map (Y 0))) f_q q) :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) * (sampleQuantile (fun j : Fin N ↦ Y j ω) γ - q))
      atTop id (fun _ ↦ P) (gaussianReal 0 (quantileAsymptoticNNVar γ f_q)) := by
  have h_ecdf : TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) * (tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) q - γ))
      atTop id (fun _ ↦ P) (gaussianReal 0 (empiricalCdfAsymptoticNNVar (P.map (Y 0)) q)) := by
    simpa only [hq] using tendstoInDistribution_tsEmpiricalCdf P h_indep h_ident q
  have hg_deriv : HasDerivAt (fun z : ℝ ↦ (γ - z) / f_q) (-f_q⁻¹) γ := by
    simpa [neg_div, one_div] using ((hasDerivAt_const γ γ).sub (hasDerivAt_id γ)).div_const f_q
  have hg_aem (N : ℕ) : AEMeasurable
      (fun ω ↦ (γ - tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) q) / f_q) P :=
    ((measurable_const.sub (measurable_tsEmpiricalCdf q)).div_const f_q).comp_aemeasurable
      (AEMeasurable.of_eval fun j ↦ (h_ident j).aemeasurable_fst)
  have hW_clt := tendstoInDistribution_sqrt_mul_sub_gaussianReal_of_hasDerivAt P h_ecdf
    hg_aem hg_deriv
  simp only [sub_self, zero_div, sub_zero] at hW_clt
  simp_rw [← mul_div_assoc] at hW_clt
  have hv_eq : NNReal.mk ((-f_q⁻¹) ^ 2) (sq_nonneg (-f_q⁻¹)) *
      empiricalCdfAsymptoticNNVar (P.map (Y 0)) q = quantileAsymptoticNNVar γ f_q := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_mk, coe_empiricalCdfAsymptoticNNVar, hq,
      coe_quantileAsymptoticNNVar_of_mem_Icc ⟨hγ.1.le, hγ.2.le⟩, quantileAsymptoticVar_apply,
      neg_sq, inv_pow, div_eq_inv_mul]
  rw [hv_eq] at hW_clt
  have hQ_aem (N : ℕ) : AEMeasurable
      (fun ω ↦ Real.sqrt (N : ℝ) * (sampleQuantile (fun j : Fin N ↦ Y j ω) γ - q)) P :=
    (measurable_const.mul ((measurable_sampleQuantile γ).sub measurable_const)).comp_aemeasurable
      (AEMeasurable.of_eval fun j ↦ (h_ident j).aemeasurable_fst)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hW_clt hQ_aem fun ε hε ↦ ?_
  simpa only [Real.dist_eq] using
    tendsto_measureReal_bahadur_remainder P h_indep h_ident hγ hf_q hq hderiv hε

/-- Specialization of `tendstoInDistribution_sampleQuantile` centered at
`populationQuantile (P.map (Y 0)) γ`. -/
theorem tendstoInDistribution_sampleQuantile_populationQuantile
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (h_indep : iIndepFun Y P) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    {γ f_q : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (hf_q : 0 < f_q)
    (hq : cdf (P.map (Y 0)) (populationQuantile (P.map (Y 0)) γ) = γ)
    (hderiv : HasDerivAt (cdf (P.map (Y 0))) f_q (populationQuantile (P.map (Y 0)) γ)) :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) *
        (sampleQuantile (fun j : Fin N ↦ Y j ω) γ - populationQuantile (P.map (Y 0)) γ))
      atTop id (fun _ ↦ P) (gaussianReal 0 (quantileAsymptoticNNVar γ f_q)) :=
  tendstoInDistribution_sampleQuantile P h_indep h_ident hγ hf_q hq hderiv

end Papers.arxiv_2508_18201

end
