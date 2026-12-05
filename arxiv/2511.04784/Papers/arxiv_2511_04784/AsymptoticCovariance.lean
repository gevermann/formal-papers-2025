module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Maleki Almani, "Insights into
   Tail-Based and Order Statistics", arXiv:2511.04784, https://arxiv.org/abs/2511.04784.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04784.Defs

import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2511_04784.AsymptoticNumerator
import Papers.arxiv_2511_04784.StrongConvergence
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Asymptotic Covariance and Correlation of Upper Tail and Sample Means

Asymptotic rescaled covariance and correlation between the upper tail mean $U_n(p)$ and sample mean
$Z_n$, together with an explicit uniform counterexample to the uncentered covariance formula of
Lemma 6.1, for Hamidreza Maleki Almani, *Insights into Tail-Based and Order Statistics*
(`arXiv:2511.04784`), proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.04784».tendsto_nat_mul_covariance_orderStatTailMean_sampleMean`,
  `Papers.«arxiv-2511.04784».tendsto_nat_mul_covariance_empiricalTailMean_sampleMean`,
  `Papers.«arxiv-2511.04784».tendsto_correlation_orderStatTailMean_sampleMean`: rescaled covariance
  $n \cdot \mathrm{Cov}(U_n(p), Z_n) \to \mathrm{centeredTailCov}\, \mu\, q_p$ and correlation
  convergence under square integrability.
* `Papers.«arxiv-2511.04784».exists_uniform_covariance_limit_ne_uncentered`: explicit counterexample
  on $\mathrm{Uniform}(0, 1)$ at $p = 1/2$ showing that the true limit $1/24$ differs from the
  uncentered formula $a^{(2)}_{q_p} - \mu a_{q_p} = 5/48$.

## Source correspondence

From `Ptail.tex` (`arXiv:2511.04784`, Section 6
`\label{sect: Asymp.Dist.Lamb}`, lines 849–859):
* Lemma 6.1 (`\label{lmm: COV[u,z]}`, lines 849–859): repaired in
  `tendsto_nat_mul_covariance_orderStatTailMean_sampleMean`,
  `tendsto_nat_mul_covariance_empiricalTailMean_sampleMean`, and
  `tendsto_correlation_orderStatTailMean_sampleMean`, with counterexample
  `exists_uniform_covariance_limit_ne_uncentered`.

## Formalization notes

In `arXiv:2511.04784`, Lemma 6.1 (`\label{lmm: COV[u,z]}`, display `(6.3)`, line 856) states
$c_n(p) \approx a^{(2)}_{q_p} - \mu a_{q_p} = b^2_{q_p} - \tilde{a}_{q_p} a_{q_p}$, omitting the
quantile-fluctuation correction $-q_p(a_{q_p} - (1 - p)\mu)$ present in `centeredTailCov μ q_p`. On
$\mathrm{Uniform}(0, 1)$ at $p = 1/2$, `exists_uniform_covariance_limit_ne_uncentered` proves that
$n \cdot \mathrm{Cov}(U_n(1/2), Z_n) \to 1/24 \ne 5/48 = a^{(2)}_{1/2} - \mu a_{1/2}$.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2511_04784

/-! ### 1. Rescaled Covariance, Correlation Convergence, and Lemma 6.1 Erratum -/

private lemma memLp_indicator_sub_of_memLp {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : MemLp id 2 μ) (q : ℝ) :
    MemLp ((Set.Ici q).indicator (fun t ↦ t - q)) 2 μ := by
  have heq : (Set.Ici q).indicator (fun t ↦ t - q) =
      (Set.Ici q).indicator id - (Set.Ici q).indicator (fun _ ↦ q) := by
    ext x; by_cases hx : q ≤ x <;> simp [hx]
  rw [heq]
  exact (MemLp.indicator measurableSet_Ici.nullMeasurableSet h2).sub
    (MemLp.indicator measurableSet_Ici.nullMeasurableSet (memLp_const q))

private lemma memLp_comp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 μ) {Y : Ω → ℝ} (hY : HasLaw Y μ P) :
    MemLp (fun ω ↦ f (Y ω)) 2 P := by
  have hm : MemLp f 2 (P.map Y) := by rw [hY.map_eq]; exact hf
  have hae : AEStronglyMeasurable f (P.map Y) := by rw [hY.map_eq]; exact hf.aestronglyMeasurable
  exact (memLp_map_measure_iff hae hY.aemeasurable).mp hm

private lemma abs_covariance_le_sqrt_integral_sq_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ}
    (hU : MemLp U 2 P) (hV : MemLp V 2 P) (hV_mean : ∫ ω, V ω ∂P = 0) :
    |ProbabilityTheory.covariance U V P| ≤
      √(∫ ω, U ω ^ 2 ∂P) * √(∫ ω, V ω ^ 2 ∂P) := by
  rw [ProbabilityTheory.covariance_eq_sub hU hV, hV_mean, mul_zero, sub_zero]
  have hinner_uv : inner ℝ (hU.toLp U) (hV.toLp V) = ∫ ω, (U * V) ω ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hU.coeFn_toLp, hV.coeFn_toLp] with ω hUω hVω
    simp [hUω, hVω, mul_comm]
  have hnorm_sq {W : Ω → ℝ} (hW : MemLp W 2 P) : ‖hW.toLp W‖ = √(∫ ω, W ω ^ 2 ∂P) := by
    have hinner_ww : inner ℝ (hW.toLp W) (hW.toLp W) = ∫ ω, W ω ^ 2 ∂P := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hW.coeFn_toLp] with ω hWω
      simp [hWω, sq]
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, hinner_ww]
  rw [← hinner_uv, ← hnorm_sq hU, ← hnorm_sq hV]
  exact abs_real_inner_le_norm (hU.toLp U) (hV.toLp V)

private lemma memLp_orderStatTailMean_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} (h2 : MemLp id 2 μ) {X : ℕ → Ω → ℝ} (hlaw : ∀ i, HasLaw (X i) μ P)
    (p : ℝ) (n : ℕ) :
    MemLp (fun ω ↦ orderStatTailMean p (fun i : Fin n ↦ X i ω)) 2 P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ orderStatTailMean p (fun i : Fin n ↦ X i ω)) P :=
    ((measurable_orderStatTailMean p).comp_aemeasurable
      (AEMeasurable.of_eval fun i : Fin n ↦ (hlaw i).aemeasurable)).aestronglyMeasurable
  have hX2 (i : Fin n) : MemLp (X i) 2 P := memLp_comp_of_hasLaw h2 (hlaw i)
  refine ((memLp_finsetSum' (Finset.univ : Finset (Fin n)) fun i _ ↦ (hX2 i).norm).const_mul
    (n : ℝ)⁻¹).mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, orderStatTailMean_apply, div_eq_inv_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [orderStatTailSum_apply]
  calc |∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ⌈(n : ℝ) * p⌉₊ ≤ (k : ℕ) + 1),
          TauCeti.orderStatistic k (fun i : Fin n ↦ X i ω)|
      ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ⌈(n : ℝ) * p⌉₊ ≤ (k : ℕ) + 1),
          |TauCeti.orderStatistic k (fun i : Fin n ↦ X i ω)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin n, |TauCeti.orderStatistic k (fun i : Fin n ↦ X i ω)| :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
    _ = ∑ i : Fin n, |X i ω| := by
        simp_rw [TauCeti.orderStatistic_def]
        exact Equiv.sum_comp (Tuple.sort fun i : Fin n ↦ X i ω) (fun i ↦ |X i ω|)
    _ = (∑ i : Fin n, fun x ↦ ‖X i x‖) ω := by
        rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ (Real.norm_eq_abs _).symm

private lemma memLp_sampleMean_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} (h2 : MemLp id 2 μ) {X : ℕ → Ω → ℝ} (hlaw : ∀ i, HasLaw (X i) μ P)
    (n : ℕ) :
    MemLp (fun ω ↦ ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω)) 2 P := by
  have hX2 (i : Fin n) : MemLp (X i) 2 P := memLp_comp_of_hasLaw h2 (hlaw i)
  have heq : (fun ω ↦ ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω)) =
      fun ω ↦ (n : ℝ)⁻¹ * (∑ i : Fin n, X i) ω := by
    ext ω
    rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, div_eq_inv_mul, Finset.sum_apply]
  rw [heq]
  exact (memLp_finsetSum' (Finset.univ : Finset (Fin n)) fun i _ ↦ hX2 i).const_mul _

/-- Rescaled asymptotic covariance between `orderStatTailMean p` and `ProbabilityTheory.sampleMean`
(Lemma 6.1, repaired): for any square-integrable Borel probability measure $\mu$ on $\mathbb{R}$,
$p \in (0, 1)$, `ContinuousAt (cdf μ) (μ.quantile p)`, and right-uniqueness
`∀ ε > 0, p < cdf μ (μ.quantile p + ε)`, $n \cdot \mathrm{Cov}_P(U_n(p), \bar{X}_n)$ converges to
`centeredTailCov μ (μ.quantile p)` as $n \to \infty$. -/
theorem tendsto_nat_mul_covariance_orderStatTailMean_sampleMean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h2 : MemLp id 2 μ)
    (hcont : ContinuousAt (ProbabilityTheory.cdf μ) (μ.quantile p))
    (huniq : ∀ ε > 0, p < ProbabilityTheory.cdf μ (μ.quantile p + ε))
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) *
        ProbabilityTheory.covariance
          (fun ω ↦ orderStatTailMean p (fun i : Fin n ↦ X i ω))
          (fun ω ↦ ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω)) P)
      Filter.atTop (nhds (centeredTailCov μ (μ.quantile p))) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let q_p : ℝ := μ.quantile p
  let c : ℝ := centeredTailCov μ q_p
  let m : ℝ := ∫ x, x ∂μ
  let w : ℝ → ℝ := (Set.Ici q_p).indicator (fun t ↦ t - q_p)
  have hw_meas : Measurable w := (measurable_id.sub_const q_p).indicator measurableSet_Ici
  have hw_lp : MemLp w 2 μ := memLp_indicator_sub_of_memLp h2 q_p
  let W : ℕ → Ω → ℝ := fun i ω ↦ w (X i ω)
  have hX_lp (i : ℕ) : MemLp (X i) 2 P := memLp_comp_of_hasLaw h2 (hlaw i)
  have hW_lp (i : ℕ) : MemLp (W i) 2 P := memLp_comp_of_hasLaw hw_lp (hlaw i)
  have hX_mean (i : ℕ) : ∫ ω, X i ω ∂P = m :=
    (hlaw i).integral_comp (h2.integrable one_le_two).aestronglyMeasurable
  have hW_mean (i : ℕ) : ∫ ω, W i ω ∂P = ∫ ω', W 0 ω' ∂P :=
    (((hlaw i).identDistrib (hlaw 0)).comp hw_meas).integral_eq
  have hWX_cov (i : ℕ) : ProbabilityTheory.covariance (W i) (X i) P = c := by
    have hc_def : c = ProbabilityTheory.covariance w id μ := by
      dsimp [c]; rw [centeredTailCov_apply]
    rw [hc_def, ← (hlaw i).map_eq,
      covariance_map_fun hw_meas.aestronglyMeasurable aestronglyMeasurable_id
        (hlaw i).aemeasurable]
    rfl
  let Y : ℕ → Ω → ℝ := fun n ω ↦
    √(n : ℝ) * (orderStatTailMean p (fun i : Fin n ↦ X i ω) - tailMoment μ q_p)
  let S : ℕ → Ω → ℝ := fun n ω ↦
    (√(n : ℝ))⁻¹ * ∑ i : Fin n, (W i ω - ∫ ω', W 0 ω' ∂P)
  let Z : ℕ → Ω → ℝ := fun n ω ↦
    √(n : ℝ) * (ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω) - m)
  let Δ : ℕ → Ω → ℝ := fun n ω ↦ Y n ω - S n ω
  have hY_lp (n : ℕ) : MemLp (Y n) 2 P :=
    ((memLp_orderStatTailMean_of_memLp h2 hlaw p n).sub (memLp_const _)).const_mul _
  have hS_lp (n : ℕ) : MemLp (S n) 2 P := by
    have heq : S n = fun ω ↦
        (√(n : ℝ))⁻¹ * (∑ i : Fin n, fun ω' ↦ W i ω' - ∫ ω'', W 0 ω'' ∂P) ω := by
      ext ω; dsimp only [S]; rw [Finset.sum_apply]
    rw [heq]
    exact (memLp_finsetSum' (Finset.univ : Finset (Fin n))
      fun i _ ↦ (hW_lp (i : ℕ)).sub (memLp_const _)).const_mul _
  have hZ_lp (n : ℕ) : MemLp (Z n) 2 P :=
    ((memLp_sampleMean_of_memLp h2 hlaw n).sub (memLp_const _)).const_mul _
  have hΔ_lp (n : ℕ) : MemLp (Δ n) 2 P := (hY_lp n).sub (hS_lp n)
  have hΔ_lim : Tendsto (fun n ↦ ∫ ω, Δ n ω ^ 2 ∂P) atTop (nhds 0) :=
    tendsto_integral_sq_sqrt_mul_orderStatTailMean_sub_centeredSum hp h2 hcont huniq hindep hlaw
  have hZ_mean (n : ℕ) : ∫ ω, Z n ω ∂P = 0 := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Z]
    · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      dsimp only [Z]
      rw [integral_const_mul,
        integral_sub ((memLp_sampleMean_of_memLp h2 hlaw n).integrable one_le_two)
          (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hsm : ∫ ω, ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω) ∂P = m := by
        simp_rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
        rw [integral_div, integral_finsetSum Finset.univ
          fun (i : Fin n) _ ↦ (hX_lp (i : ℕ)).integrable one_le_two]
        simp only [hX_mean, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hn_ne]
      rw [hsm, sub_self, mul_zero]
  have hZ_repr {n : ℕ} (hn1 : 1 ≤ n) (ω : Ω) :
      Z n ω = (√(n : ℝ))⁻¹ * ∑ i : Fin n, (X i ω - m) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    dsimp only [Z]; rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
    have hsum : (∑ i : Fin n, X i ω) / (n : ℝ) - m =
        (∑ i : Fin n, (X i ω - m)) / (n : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ m hn_pos.ne']
    rw [hsum]; field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
    rw [Real.sq_sqrt hn_pos.le]; ring
  have hZ_sq {n : ℕ} (hn1 : 1 ≤ n) : ∫ ω, Z n ω ^ 2 ∂P = Var[id; μ] := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hZ_var_eq : Var[Z n; P] = ∫ ω, Z n ω ^ 2 ∂P := by
      rw [variance_eq_integral (hZ_lp n).aemeasurable, hZ_mean n]; simp
    rw [← hZ_var_eq, funext (hZ_repr hn1)]
    let Xc : Fin n → Ω → ℝ := fun i ω ↦ X i ω - m
    have hXc_lp (i : Fin n) : MemLp (Xc i) 2 P := (hX_lp i).sub (memLp_const m)
    have hXc_indep : iIndepFun Xc P :=
      (hindep.precomp Fin.val_injective).comp (fun _ x ↦ x - m) (fun _ ↦ measurable_id.sub_const m)
    have hXc_var (i : Fin n) : Var[Xc i; P] = Var[id; μ] := by
      have hsh : Var[Xc i; P] = Var[X i; P] := by
        rw [variance_eq_integral (hXc_lp i).aemeasurable,
          variance_eq_integral (hX_lp i).aemeasurable,
          integral_sub ((hX_lp i).integrable one_le_two) (integrable_const m), hX_mean i,
          integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
        exact integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp [Xc]; ring)
      rw [hsh, ← (hlaw i).map_eq, variance_map aemeasurable_id (hlaw i).aemeasurable]; rfl
    rw [variance_const_mul, inv_pow, Real.sq_sqrt hn_pos.le,
      show (fun ω ↦ ∑ i : Fin n, Xc i ω) = ∑ i : Fin n, Xc i by ext ω; simp,
      IndepFun.variance_sum (fun i _ ↦ hXc_lp i) (fun i _ j _ hij ↦ hXc_indep.indepFun hij),
      Finset.sum_congr rfl fun i _ ↦ hXc_var i, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
  have hSZ_cov {n : ℕ} (hn1 : 1 ≤ n) : ProbabilityTheory.covariance (S n) (Z n) P = c := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let Wc : Fin n → Ω → ℝ := fun i ω ↦ W i ω - ∫ ω', W 0 ω' ∂P
    let Xc : Fin n → Ω → ℝ := fun j ω ↦ X j ω - m
    have hWc_lp (i : Fin n) : MemLp (Wc i) 2 P := (hW_lp i).sub (memLp_const _)
    have hXc_lp (j : Fin n) : MemLp (Xc j) 2 P := (hX_lp j).sub (memLp_const m)
    have hWc_mean (i : Fin n) : ∫ ω, Wc i ω ∂P = 0 := by
      rw [integral_sub ((hW_lp i).integrable one_le_two) (integrable_const _), hW_mean i,
        integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
    have hS_mean : ∫ ω, S n ω ∂P = 0 := by
      dsimp only [S]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
        (hWc_lp i).integrable one_le_two]
      simp [hWc_mean]
    have hcov_eq : ProbabilityTheory.covariance (S n) (Z n) P =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ∫ ω, Wc i ω * Xc j ω ∂P := by
      change ∫ ω, (S n ω - ∫ ω', S n ω' ∂P) * (Z n ω - ∫ ω', Z n ω' ∂P) ∂P = _
      have hpt (ω : Ω) : (S n ω - ∫ ω', S n ω' ∂P) * (Z n ω - ∫ ω', Z n ω' ∂P) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, Wc i ω * Xc j ω := by
        rw [hS_mean, hZ_mean n, sub_zero, sub_zero, hZ_repr hn1]
        dsimp only [S, Wc, Xc]
        have hsq : ((√(n : ℝ))⁻¹) * ((√(n : ℝ))⁻¹) = (n : ℝ)⁻¹ := by
          rw [← sq, inv_pow, Real.sq_sqrt hn_pos.le]
        calc ((√(n : ℝ))⁻¹ * ∑ i : Fin n, (W i ω - ∫ ω', W 0 ω' ∂P)) *
                ((√(n : ℝ))⁻¹ * ∑ j : Fin n, (X j ω - m))
            = (((√(n : ℝ))⁻¹) * ((√(n : ℝ))⁻¹)) *
                ((∑ i : Fin n, (W i ω - ∫ ω', W 0 ω' ∂P)) *
                  (∑ j : Fin n, (X j ω - m))) := by ring
          _ = (((√(n : ℝ))⁻¹) * ((√(n : ℝ))⁻¹)) *
                ∑ i : Fin n, ∑ j : Fin n, (W i ω - ∫ ω', W 0 ω' ∂P) * (X j ω - m) := by
              rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
          _ = (n : ℝ)⁻¹ *
                ∑ i : Fin n, ∑ j : Fin n, (W i ω - ∫ ω', W 0 ω' ∂P) * (X j ω - m) := by
              rw [hsq]
      simp_rw [hpt]
      have hint_ij (i j : Fin n) : Integrable (fun ω ↦ Wc i ω * Xc j ω) P :=
        (hWc_lp i).integrable_mul (hXc_lp j)
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    rw [hcov_eq]
    have hdiag (i : Fin n) : (∑ j : Fin n, ∫ ω, Wc i ω * Xc j ω ∂P) = c := by
      rw [Finset.sum_eq_single i]
      · have hci : ProbabilityTheory.covariance (W i) (X i) P = ∫ ω, Wc i ω * Xc i ω ∂P := by
          change ∫ ω, (W i ω - ∫ ω', W i ω' ∂P) * (X i ω - ∫ ω', X i ω' ∂P) ∂P = _
          rw [hW_mean i, hX_mean i]
        rw [← hci, hWX_cov i]
      · intro j _ hji
        have hind_ij : IndepFun (Wc i) (Xc j) P :=
          (hindep.indepFun (Fin.val_injective.ne hji.symm)).comp
            (hw_meas.sub_const _) (measurable_id.sub_const m)
        have hmul := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind_ij
          (hWc_lp i).aestronglyMeasurable (hXc_lp j).aestronglyMeasurable
        simpa [Pi.mul_apply, hWc_mean i] using hmul
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [hdiag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hn_pos.ne']
  have hYZ_cov {n : ℕ} (hn1 : 1 ≤ n) :
      ProbabilityTheory.covariance (Y n) (Z n) P =
        (n : ℝ) * ProbabilityTheory.covariance
          (fun ω ↦ orderStatTailMean p (fun i : Fin n ↦ X i ω))
          (fun ω ↦ ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω)) P := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let U : Ω → ℝ := fun ω ↦ orderStatTailMean p (fun i : Fin n ↦ X i ω)
    let V : Ω → ℝ := fun ω ↦ ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω)
    have hU_lp : MemLp U 2 P := memLp_orderStatTailMean_of_memLp h2 hlaw p n
    have hV_lp : MemLp V 2 P := memLp_sampleMean_of_memLp h2 hlaw n
    change ∫ ω, (Y n ω - ∫ ω', Y n ω' ∂P) * (Z n ω - ∫ ω', Z n ω' ∂P) ∂P =
      (n : ℝ) * ∫ ω, (U ω - ∫ ω', U ω' ∂P) * (V ω - ∫ ω', V ω' ∂P) ∂P
    have hY_mean : ∫ ω', Y n ω' ∂P = √(n : ℝ) * ((∫ ω', U ω' ∂P) - tailMoment μ q_p) := by
      dsimp only [Y]; rw [integral_const_mul,
        integral_sub (hU_lp.integrable one_le_two) (integrable_const _), integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    have hZ_mean' : ∫ ω', Z n ω' ∂P = √(n : ℝ) * ((∫ ω', V ω' ∂P) - m) := by
      dsimp only [Z]; rw [integral_const_mul,
        integral_sub (hV_lp.integrable one_le_two) (integrable_const _), integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    have hpt (ω : Ω) : (Y n ω - ∫ ω', Y n ω' ∂P) * (Z n ω - ∫ ω', Z n ω' ∂P) =
        (n : ℝ) * ((U ω - ∫ ω', U ω' ∂P) * (V ω - ∫ ω', V ω' ∂P)) := by
      rw [hY_mean, hZ_mean']; dsimp only [Y, Z]
      have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      calc (√(n : ℝ) * (U ω - tailMoment μ q_p) -
              √(n : ℝ) * ((∫ ω', U ω' ∂P) - tailMoment μ q_p)) *
              (√(n : ℝ) * (V ω - m) - √(n : ℝ) * ((∫ ω', V ω' ∂P) - m))
          = (√(n : ℝ) * √(n : ℝ)) * ((U ω - ∫ ω', U ω' ∂P) * (V ω - ∫ ω', V ω' ∂P)) := by ring
        _ = (n : ℝ) * ((U ω - ∫ ω', U ω' ∂P) * (V ω - ∫ ω', V ω' ∂P)) := by rw [hsq]
    simp_rw [hpt]; rw [integral_const_mul]
  have hbound_lim : Tendsto
      (fun n : ℕ ↦ √(∫ ω, Δ n ω ^ 2 ∂P) * √(Var[id; μ])) atTop (nhds 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp hΔ_lim).mul_const (√(Var[id; μ]))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_lim
  filter_upwards [eventually_ge_atTop 1] with n hn1
  rw [Real.norm_eq_abs, ← hYZ_cov hn1]
  change |ProbabilityTheory.covariance (Y n) (Z n) P - c| ≤ _
  rw [← hSZ_cov hn1]
  have hcov_diff : ProbabilityTheory.covariance (Y n) (Z n) P -
      ProbabilityTheory.covariance (S n) (Z n) P =
      ProbabilityTheory.covariance (Δ n) (Z n) P := by
    rw [← ProbabilityTheory.covariance_sub_left (hY_lp n) (hS_lp n) (hZ_lp n)]; rfl
  rw [hcov_diff, ← hZ_sq hn1]
  exact abs_covariance_le_sqrt_integral_sq_mul (hΔ_lp n) (hZ_lp n) (hZ_mean n)

/-- Rescaled asymptotic covariance between `empiricalTailMean p` and `ProbabilityTheory.sampleMean`
for atomless square-integrable Borel probability laws satisfying right-uniqueness at
$\mu.\mathrm{quantile}(p)$. -/
theorem tendsto_nat_mul_covariance_empiricalTailMean_sampleMean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h2 : MemLp id 2 μ)
    (huniq : ∀ ε > 0, p < ProbabilityTheory.cdf μ (μ.quantile p + ε))
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) *
        ProbabilityTheory.covariance
          (fun ω ↦ empiricalTailMean p (fun i : Fin n ↦ X i ω))
          (fun ω ↦ ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω)) P)
      Filter.atTop (nhds (centeredTailCov μ (μ.quantile p))) := by
  have hcont : ContinuousAt (ProbabilityTheory.cdf μ) (μ.quantile p) :=
    (Measure.continuous_cdf_of_noAtoms μ).continuousAt
  refine (tendsto_nat_mul_covariance_orderStatTailMean_sampleMean hp h2 hcont huniq hindep
    hlaw).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  let _ : NeZero n := ⟨by omega⟩
  have hae := orderStatTailMean_ae_eq_empiricalTailMean hp.1 hp.2.le
    (hindep.precomp Fin.val_injective) (fun i : Fin n ↦ hlaw i)
  congr 1
  change ∫ ω, (orderStatTailMean p (fun i : Fin n ↦ X i ω) -
      ∫ ω', orderStatTailMean p (fun i : Fin n ↦ X i ω') ∂P) *
      (ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω) -
      ∫ ω', ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω') ∂P) ∂P =
    ∫ ω, (empiricalTailMean p (fun i : Fin n ↦ X i ω) -
      ∫ ω', empiricalTailMean p (fun i : Fin n ↦ X i ω') ∂P) *
      (ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω) -
      ∫ ω', ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω') ∂P) ∂P
  rw [integral_congr_ae hae]
  exact integral_congr_ae (hae.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])

/-- Asymptotic correlation convergence between `orderStatTailMean p` and
`ProbabilityTheory.sampleMean` (Lemma 6.1, repaired): when `0 < centeredTailVariance μ q_p` and
`0 < Var[id; μ]`, $\mathrm{Cor}_P(U_n(p), \bar{X}_n)$ converges to
$\mathrm{centeredTailCov}\, \mu\, q_p / (\sqrt{\mathrm{centeredTailVariance}\, \mu\, q_p}
\sqrt{\mathrm{Var}(X_1)})$ as $n \to \infty$. -/
theorem tendsto_correlation_orderStatTailMean_sampleMean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h2 : MemLp id 2 μ)
    (hcont : ContinuousAt (ProbabilityTheory.cdf μ) (μ.quantile p))
    (huniq : ∀ ε > 0, p < ProbabilityTheory.cdf μ (μ.quantile p + ε))
    (hvU : 0 < centeredTailVariance μ (μ.quantile p))
    (hvZ : 0 < ProbabilityTheory.variance id μ)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ProbabilityTheory.covariance
          (fun ω ↦ orderStatTailMean p (fun i : Fin n ↦ X i ω))
          (fun ω ↦ ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω)) P /
        (√(ProbabilityTheory.variance
            (fun ω ↦ orderStatTailMean p (fun i : Fin n ↦ X i ω)) P) *
          √(ProbabilityTheory.variance
            (fun ω ↦ ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω)) P)))
      Filter.atTop
      (nhds (centeredTailCov μ (μ.quantile p) /
        (√(centeredTailVariance μ (μ.quantile p)) *
          √(ProbabilityTheory.variance id μ)))) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hcov_lim := tendsto_nat_mul_covariance_orderStatTailMean_sampleMean
    hp h2 hcont huniq hindep hlaw
  have hvarU_lim := tendsto_nat_mul_variance_orderStatTailMean hp h2 hcont huniq hindep hlaw
  have hvarZ_eq {n : ℕ} (hn1 : 1 ≤ n) :
      (n : ℝ) * ProbabilityTheory.variance
        (fun ω ↦ ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω)) P =
        ProbabilityTheory.variance id μ := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hX_lp (i : Fin n) : MemLp (X i) 2 P := memLp_comp_of_hasLaw h2 (hlaw i)
    have hX_var (i : Fin n) : Var[X i; P] = Var[id; μ] := by
      rw [← (hlaw i).map_eq, variance_map aemeasurable_id (hlaw i).aemeasurable]; rfl
    have hsm : (fun ω ↦ ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω)) =
        fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω := by
      ext ω; rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, div_eq_inv_mul]
    rw [hsm, variance_const_mul, inv_pow,
      show (fun ω ↦ ∑ i : Fin n, X i ω) = ∑ i : Fin n, X i by ext ω; simp,
      IndepFun.variance_sum (fun i _ ↦ hX_lp i)
        (fun i _ j _ hij ↦ (hindep.precomp Fin.val_injective).indepFun hij),
      Finset.sum_congr rfl fun i _ ↦ hX_var i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hvarZ_lim : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.variance
        (fun ω ↦ ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω)) P)
      atTop (nhds (ProbabilityTheory.variance id μ)) :=
    tendsto_const_nhds.congr' <| (eventually_ge_atTop 1).mono fun n hn1 ↦ (hvarZ_eq hn1).symm
  have hden_lim : Tendsto
      (fun n : ℕ ↦
        √((n : ℝ) * ProbabilityTheory.variance
            (fun ω ↦ orderStatTailMean p (fun i : Fin n ↦ X i ω)) P) *
          √((n : ℝ) * ProbabilityTheory.variance
            (fun ω ↦ ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω)) P))
      atTop (nhds (√(centeredTailVariance μ (μ.quantile p)) *
        √(ProbabilityTheory.variance id μ))) :=
    ((Real.continuous_sqrt.tendsto _).comp hvarU_lim).mul
      ((Real.continuous_sqrt.tendsto _).comp hvarZ_lim)
  have hden_ne : √(centeredTailVariance μ (μ.quantile p)) *
      √(ProbabilityTheory.variance id μ) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr hvU).ne' (Real.sqrt_pos.mpr hvZ).ne'
  refine (hcov_lim.div hden_lim hden_ne).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  simp only [Pi.div_apply]
  rw [Real.sqrt_mul hn_pos.le, Real.sqrt_mul hn_pos.le]
  have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  set c_n := ProbabilityTheory.covariance
    (fun ω ↦ orderStatTailMean p (fun i : Fin n ↦ X i ω))
    (fun ω ↦ ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω)) P
  set v_u := ProbabilityTheory.variance
    (fun ω ↦ orderStatTailMean p (fun i : Fin n ↦ X i ω)) P
  set v_z := ProbabilityTheory.variance
    (fun ω ↦ ProbabilityTheory.sampleMean (fun i : Fin n ↦ X i ω)) P
  calc ((n : ℝ) * c_n) / ((√(n : ℝ) * √v_u) * (√(n : ℝ) * √v_z))
      = ((n : ℝ) * c_n) / ((√(n : ℝ) * √(n : ℝ)) * (√v_u * √v_z)) := by ring
    _ = ((n : ℝ) * c_n) / ((n : ℝ) * (√v_u * √v_z)) := by rw [hsq]
    _ = c_n / (√v_u * √v_z) := mul_div_mul_left c_n (√v_u * √v_z) hn_pos.ne'

private lemma integral_uniform_zero_one_Ici_half (g : ℝ → ℝ) :
    (∫ x, (Set.Ici (1 / 2 : ℝ)).indicator g x ∂TauCeti.Probability.uniformMeasure 0 1) =
      ∫ x in (1 / 2 : ℝ)..1, g x := by
  rw [TauCeti.Probability.integral_uniformMeasure zero_le_one]
  simp only [sub_zero, inv_one, one_smul]
  rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  have hset : Set.Ioc (0 : ℝ) 1 ∩ Set.Ici (1 / 2 : ℝ) = Set.Icc (1 / 2 : ℝ) 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
    exact ⟨fun ⟨⟨_, hx1⟩, hx2⟩ ↦ ⟨hx2, hx1⟩, fun ⟨hx2, hx1⟩ ↦ ⟨⟨by linarith, hx1⟩, hx2⟩⟩
  rw [setIntegral_indicator measurableSet_Ici, hset, integral_Icc_eq_integral_Ioc]

/-- Source Erratum Counterexample for Lemma 6.1 (`\label{lmm: COV[u,z]}`, display `(6.3)`): on
$\mu = \mathrm{Uniform}(0, 1)$ at $p = 1/2$ ($q_{1/2} = 1/2$, $\mathbb{E}[X] = 1/2$,
$a_{1/2} = 3/8$, $a^{(2)}_{1/2} = 7/24$), the true rescaled covariance limit is
`centeredTailCov μ (1/2) = 1/24`, whereas the uncentered formula $a^{(2)}_{1/2} - \mu a_{1/2}$
evaluates to $5/48 \ne 1/24$. -/
theorem exists_uniform_covariance_limit_ne_uncentered :
    let μ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
    μ.quantile (1 / 2) = 1 / 2 ∧
      (∫ x, x ∂μ) = 1 / 2 ∧
      tailMoment μ (1 / 2) = 3 / 8 ∧
      tailSecondMoment μ (1 / 2) = 7 / 24 ∧
      centeredTailCov μ (1 / 2) = 1 / 24 ∧
      tailSecondMoment μ (1 / 2) - (∫ x, x ∂μ) * tailMoment μ (1 / 2) = 5 / 48 ∧
      centeredTailCov μ (1 / 2) ≠
        tailSecondMoment μ (1 / 2) - (∫ x, x ∂μ) * tailMoment μ (1 / 2) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ) *
          ProbabilityTheory.covariance
            (fun ω : ℕ → ℝ ↦ orderStatTailMean (1 / 2) (fun i : Fin n ↦ ω i))
            (fun ω : ℕ → ℝ ↦ ProbabilityTheory.sampleMean (fun i : Fin n ↦ ω i)) P)
        Filter.atTop (nhds (1 / 24)) := by
  dsimp only
  let μ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hnoAtoms : NullSingletonClass μ := ⟨fun x ↦ by
    rw [TauCeti.Probability.uniformMeasure_apply,
      measure_mono_null Set.inter_subset_left (measure_singleton x), mul_zero]⟩
  have hq : μ.quantile (1 / 2) = 1 / 2 := by
    have hmono : StrictMonoOn (ProbabilityTheory.cdf μ) (Set.Ioc (0 : ℝ) 1) := by
      intro a ha b hb hab
      rw [TauCeti.Probability.cdf_uniformMeasure h01 a,
        TauCeti.Probability.cdf_uniformMeasure h01 b,
        ite_eq_right (not_le.mpr ha.1), ite_eq_right (not_le.mpr hb.1)]
      by_cases ha1 : 1 ≤ a
      · linarith [ha.2, hb.2, hab]
      · by_cases hb1 : 1 ≤ b
        · rw [ite_eq_right ha1, ite_eq_left hb1]; linarith [not_le.mp ha1]
        · rw [ite_eq_right ha1, ite_eq_right hb1]; linarith
    rw [Measure.quantile_eq_iff_of_ae_mem_of_strictMonoOn μ ordConnected_Ioc
      (TauCeti.Probability.ae_mem_Ioc_uniformMeasure)
      (Measure.continuous_cdf_of_noAtoms μ) hmono hp]
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    rw [TauCeti.Probability.cdf_uniformMeasure h01 (1 / 2)]; norm_num
  have hmean : ∫ x, x ∂μ = 1 / 2 := by
    rw [TauCeti.Probability.integral_id_uniformMeasure h01]; norm_num
  have ha : tailMoment μ (1 / 2) = 3 / 8 := by
    rw [tailMoment_apply, integral_uniform_zero_one_Ici_half id]
    change ∫ x in (1 / 2 : ℝ)..1, x = 3 / 8
    rw [integral_id]; norm_num
  have ha2 : tailSecondMoment μ (1 / 2) = 7 / 24 := by
    rw [tailSecondMoment_apply, integral_uniform_zero_one_Ici_half (fun t : ℝ ↦ t ^ 2),
      integral_pow]; norm_num
  have h2_memLp : MemLp id 2 μ :=
    memLp_two_iff_integrable_sq aestronglyMeasurable_id |>.mpr
      (TauCeti.Probability.integrable_uniformMeasure ((continuous_pow 2).intervalIntegrable 0 1).1)
  have hcov : centeredTailCov μ (1 / 2) = 1 / 24 := by
    have h := centeredTailCov_quantile_of_noAtoms h2_memLp hp
    rw [hq, hmean, ha, ha2] at h; linarith
  have hunc : tailSecondMoment μ (1 / 2) - (∫ x, x ∂μ) * tailMoment μ (1 / 2) = 5 / 48 := by
    rw [ha2, hmean, ha]; norm_num
  have hne : centeredTailCov μ (1 / 2) ≠
      tailSecondMoment μ (1 / 2) - (∫ x, x ∂μ) * tailMoment μ (1 / 2) := by
    rw [hcov, hunc]; norm_num
  have hindep : ProbabilityTheory.iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)
  have hlaw : ∀ i : ℕ, ProbabilityTheory.HasLaw (fun ω : ℕ → ℝ ↦ ω i) μ P :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have huniq : ∀ ε > 0, (1 / 2 : ℝ) < ProbabilityTheory.cdf μ (μ.quantile (1 / 2) + ε) := by
    intro ε hε; rw [hq, TauCeti.Probability.cdf_uniformMeasure h01]; split_ifs <;> linarith
  have hlim := tendsto_nat_mul_covariance_orderStatTailMean_sampleMean hp h2_memLp
    (Measure.continuous_cdf_of_noAtoms μ).continuousAt huniq hindep hlaw
  rw [hq, hcov] at hlim
  exact ⟨hq, hmean, ha, ha2, hcov, hunc, hne, hlim⟩


end Papers.arxiv_2511_04784
