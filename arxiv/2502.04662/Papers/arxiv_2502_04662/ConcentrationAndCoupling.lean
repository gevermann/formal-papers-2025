module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra,
   "Adversarially-Robust TD Learning with Markovian Data: Finite-Time Rates and Fundamental
   Limits", arXiv:2502.04662 (v1), https://arxiv.org/abs/2502.04662v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.Concentration.BoundedDifferences
public import Papers.arxiv_2502_04662.AlgorithmDefs
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.MeasureTheory.OptimalTransport.Finite.TransportMatrix
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Concentration Inequalities, Geometric Mixing Decay, and Markov–i.i.d. Subsample Coupling

This module establishes Hoeffding's and Bernstein's sample-mean concentration inequalities (with a
finite product-space counterexample refuting the uncentered $2c\varepsilon/3$ scale term),
geometric total-variation mixing decay, the `RUMEM` subsampling mixing error bound, and the
subsampled Markov-to-i.i.d. coupling inequality of Sreejeet Maity and Aritra Mitra,
*Adversarially-Robust TD Learning with Markovian Data: Finite-Time Rates and Fundamental Limits*
(`Main.tex`, `arXiv:2502.04662v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_04662.measureReal_sampleMean_sub_ge_le_hoeffding`,
  `Papers.arxiv_2502_04662.measureReal_sampleMean_sub_commonMean_ge_le_hoeffding`,
  `Papers.arxiv_2502_04662.measureReal_abs_sampleMean_sub_ge_le_hoeffding`,
  `Papers.arxiv_2502_04662.measureReal_abs_sampleMean_sub_gt_le_hoeffding`:
  one-sided and two-sided Hoeffding sample-mean concentration bounds.
- `Papers.arxiv_2502_04662.measureReal_sampleMean_sub_avgMean_ge_le_bernstein_centered`,
  `Papers.arxiv_2502_04662.measureReal_sampleMean_sub_ge_le_bernstein_centered`,
  `Papers.arxiv_2502_04662.measureReal_abs_sampleMean_sub_ge_le_bernstein_centered`,
  `Papers.arxiv_2502_04662.measureReal_abs_sampleMean_sub_gt_le_bernstein_centered`,
  `Papers.arxiv_2502_04662.measureReal_abs_sampleMean_sub_gt_le_bernstein_uncentered`,
  `Papers.arxiv_2502_04662.exists_counterexample_uncentered_bernstein`:
  centered and uncentered repairs of Bernstein's inequality and a genuine-carrier counterexample to
  the uncentered $2c\varepsilon/3$ scale term.
- `Papers.arxiv_2502_04662.mixingDist_antitone`,
  `Papers.arxiv_2502_04662.exists_mixingDist_le_of_isErgodicMarkovChain`,
  `Papers.arxiv_2502_04662.markovMixingTime_spec_of_isErgodicMarkovChain`,
  `Papers.arxiv_2502_04662.mixingDist_mul_markovMixingTime_le`,
  `Papers.arxiv_2502_04662.two_le_rumemGap`, `Papers.arxiv_2502_04662.one_le_rumemGap`,
  `Papers.arxiv_2502_04662.rumemSubsample_mixing_error_le`:
  mixing-time attainment, geometric decay, and the `RUMEM` $\delta/6$ subsampling error bound.
- `Papers.arxiv_2502_04662.markovChainLaw_map_subsample_eq`,
  `Papers.arxiv_2502_04662.exists_coupling_subsampled_markov_iid`:
  path-law identity for $\tau$-subsampled Markov chains and the maximal-coupling disagreement
  bound $\Gamma\{(x, y) : x \ne y\} \le (n - 1) d_{\mathrm{mix}}(\tau)$.

## Source correspondence

- `\label{eqn:mix1}` (`Main.tex:294–297`, `692–694`):
  `mixingDist_antitone`, `exists_mixingDist_le_of_isErgodicMarkovChain`,
  `markovMixingTime_spec_of_isErgodicMarkovChain`, `mixingDist_mul_markovMixingTime_le`,
  `two_le_rumemGap`, `one_le_rumemGap`, `rumemSubsample_mixing_error_le`.
- `\label{lemma:hoeffding}` (`Main.tex:526–534`):
  `measureReal_sampleMean_sub_ge_le_hoeffding`,
  `measureReal_sampleMean_sub_commonMean_ge_le_hoeffding`,
  `measureReal_abs_sampleMean_sub_ge_le_hoeffding`,
  `measureReal_abs_sampleMean_sub_gt_le_hoeffding`.
- `\label{lemma:bernstein}` (`Main.tex:536–542`):
  `measureReal_sampleMean_sub_avgMean_ge_le_bernstein_centered`,
  `measureReal_sampleMean_sub_ge_le_bernstein_centered`,
  `measureReal_abs_sampleMean_sub_ge_le_bernstein_centered`,
  `measureReal_abs_sampleMean_sub_gt_le_bernstein_centered`,
  `measureReal_abs_sampleMean_sub_gt_le_bernstein_uncentered`,
  `exists_counterexample_uncentered_bernstein`.
- `\label{lemm:coupled}` (`Main.tex:565–572`):
  `markovChainLaw_map_subsample_eq`, `exists_coupling_subsampled_markov_iid`.

## Formalization Notes

- `\label{lemma:bernstein}` (`Main.tex:536–542`, `arXiv:2502.04662v1`): assumes
  $\mathbb{P}(|X_i| \le c) = 1$ with common mean $\mu$ and denominator
  $2\sigma^2 + 2c\varepsilon/3$. When $\mu \ne 0$, $|X_i - \mu|$ can exceed $c$, and
  `exists_counterexample_uncentered_bernstein` refutes the literal bound on `Fin 200 → Bool`.
  Both sharp repairs are proved: centered $|X_i - \mu| \le c$ with $2c\varepsilon/3$
  (`measureReal_abs_sampleMean_sub_gt_le_bernstein_centered`, used for `\label{eqn:bern_mom}`
  since $|W_i - \epsilon| \le 1$) and uncentered $|X_i| \le c$ with $4c\varepsilon/3$
  (`measureReal_abs_sampleMean_sub_gt_le_bernstein_uncentered`).
-/

public section

namespace Papers.arxiv_2502_04662

open scoped BigOperators Matrix Topology NNReal ENNReal
open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. Hoeffding's Inequality for Sample Means -/

section Hoeffding

private def clampIcc (a b x : ℝ) : ℝ := max a (min b x)

private lemma abs_clampIcc_sub_le {a b x y : ℝ} (hab : a ≤ b) :
    |clampIcc a b x - clampIcc a b y| ≤ b - a := by
  simp only [clampIcc]
  exact abs_sub_le_iff.mpr ⟨by linarith [le_max_left a (min b y), max_le hab (min_le_left b x)],
    by linarith [le_max_left a (min b x), max_le hab (min_le_left b y)]⟩

private lemma abs_clampIcc_le (a b x : ℝ) : |clampIcc a b x| ≤ max |a| |b| := by
  simp only [clampIcc]
  rcases le_total b x with hbx | hxb
  · rw [min_eq_left hbx]; rcases le_total a b with hab | hba <;>
      [rw [max_eq_right hab]; rw [max_eq_left hba]] <;> simp
  · rw [min_eq_right hxb]; rcases le_total a x with hax | hxa
    · rw [max_eq_right hax]
      exact abs_le.mpr ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans hax),
        hxb.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
    · rw [max_eq_left hxa]; exact le_max_left |a| |b|

/-- One-sided upper Hoeffding concentration inequality for the empirical mean of `N` independent
almost surely `[a, b]`-valued random variables around their average expectation. -/
theorem measureReal_sampleMean_sub_ge_le_hoeffding {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
    {X : Fin N → Ω → ℝ} (hIndep : iIndepFun X P) (hMeas : ∀ i, AEMeasurable (X i) P)
    {a b : ℝ} (hab : a < b) (hBound : ∀ i, ∀ᵐ ω ∂P, a ≤ X i ω ∧ X i ω ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ (1 / (N : ℝ)) * (∑ i : Fin N, X i ω) -
        (1 / (N : ℝ)) * ∑ i : Fin N, ∫ ω', X i ω' ∂P} ≤
      Real.exp (-2 * (N : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let μCoord : Fin N → Measure ℝ := fun i ↦ P.map (X i)
  have hProb : ∀ i, IsProbabilityMeasure (μCoord i) := fun i ↦
    ⟨by simp [μCoord, Measure.map_apply_of_aemeasurable (hMeas i) MeasurableSet.univ]⟩
  let f : (Fin N → ℝ) → ℝ := fun y ↦ (1 / (N : ℝ)) * ∑ i : Fin N, clampIcc a b (y i)
  have hmc : Measurable (clampIcc a b) := measurable_const.max (measurable_const.min measurable_id)
  have hf_meas : Measurable f :=
    measurable_const.mul (Finset.measurable_sum univ fun i _ ↦ hmc.comp (measurable_pi_apply i))
  have hbd : HasBoundedDifferences f (fun _ : Fin N ↦ |(1 / (N : ℝ))| * (b - a)) :=
    (hasBoundedDifferences_sum_coord (α := fun _ : Fin N ↦ ℝ)
      (g := fun _ ↦ clampIcc a b) fun _ _ _ ↦ abs_clampIcc_sub_le hab.le).const_mul (1 / (N : ℝ))
  have hmap_pi : P.map (fun ω i ↦ X i ω) = Measure.pi μCoord := hIndep.map_fun_eq_pi_map hMeas
  have hX_ae : ∀ i : Fin N, (fun ω ↦ clampIcc a b (X i ω)) =ᵐ[P] X i := fun i ↦ by
    filter_upwards [hBound i] with ω hω; simp [clampIcc, min_eq_right hω.2, max_eq_right hω.1]
  have hInt : ∀ i : Fin N, Integrable (X i) P := fun i ↦
    (Integrable.of_bound (hmc.comp_aemeasurable (hMeas i)).aestronglyMeasurable (max |a| |b|)
      (Filter.Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_clampIcc_le a b (X i ω))).congr (hX_ae i)
  have hf_ae : (fun ω ↦ f (fun i ↦ X i ω)) =ᵐ[P] fun ω ↦ (1 / (N : ℝ)) * ∑ i, X i ω := by
    filter_upwards [Filter.eventually_all.mpr hX_ae] with ω hω; simp [f, hω]
  have hf_int : ∫ y, f y ∂Measure.pi μCoord = (1 / (N : ℝ)) * ∑ i, ∫ ω', X i ω' ∂P := by
    rw [← hmap_pi, integral_map (AEMeasurable.of_eval hMeas) hf_meas.aestronglyMeasurable,
      integral_congr_ae hf_ae, integral_const_mul, integral_finsetSum _ fun i _ ↦ hInt i]
  have htail := hbd.measureReal_sub_integral_ge_le μCoord hf_meas hε
  rw [hf_int] at htail
  have hmeas_lhs : P.real {ω | ε ≤ (1 / (N : ℝ)) * (∑ i, X i ω) -
        (1 / (N : ℝ)) * ∑ i, ∫ ω', X i ω' ∂P} =
      (Measure.pi μCoord).real {y | ε ≤ f y - (1 / (N : ℝ)) * ∑ i, ∫ ω', X i ω' ∂P} := by
    have hms : MeasurableSet {y : Fin N → ℝ | ε ≤ f y - (1 / (N : ℝ)) * ∑ i, ∫ ω', X i ω' ∂P} :=
      measurableSet_le measurable_const (hf_meas.sub measurable_const)
    rw [← hmap_pi, map_measureReal_apply_of_aemeasurable (AEMeasurable.of_eval hMeas) hms]
    refine measureReal_congr ?_
    filter_upwards [hf_ae] with ω hω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hω]
  have hexp_eq : -2 * ε ^ 2 / (∑ _i : Fin N, (|(1 / (N : ℝ))| * (b - a)) ^ 2) =
      -2 * (N : ℝ) * ε ^ 2 / (b - a) ^ 2 := by
    rw [abs_of_pos (one_div_pos.mpr hN_pos), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_pos.ne', hba_pos.ne']
  exact hmeas_lhs.trans_le (htail.trans_eq (by rw [hexp_eq]))

/-- One-sided upper Hoeffding concentration inequality for `N` independent random variables on
`[a, b]` sharing a common expectation `μ`. -/
theorem measureReal_sampleMean_sub_commonMean_ge_le_hoeffding {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
    {X : Fin N → Ω → ℝ} (hIndep : iIndepFun X P) (hMeas : ∀ i, AEMeasurable (X i) P)
    {a b : ℝ} (hab : a < b) (hBound : ∀ i, ∀ᵐ ω ∂P, a ≤ X i ω ∧ X i ω ≤ b)
    {μ : ℝ} (hMean : ∀ i, ∫ ω, X i ω ∂P = μ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ (1 / (N : ℝ)) * (∑ i : Fin N, X i ω) - μ} ≤
      Real.exp (-2 * (N : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [← show (1 / (N : ℝ)) * (∑ i : Fin N, ∫ ω, X i ω ∂P) = μ by simp [hMean, hN_ne]]
  exact measureReal_sampleMean_sub_ge_le_hoeffding hN hIndep hMeas hab hBound hε

/-- Two-sided non-strict Hoeffding concentration inequality for `N` independent random variables on
`[a, b]` with common expectation `μ`. -/
theorem measureReal_abs_sampleMean_sub_ge_le_hoeffding {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
    {X : Fin N → Ω → ℝ} (hIndep : iIndepFun X P) (hMeas : ∀ i, AEMeasurable (X i) P)
    {a b : ℝ} (hab : a < b) (hBound : ∀ i, ∀ᵐ ω ∂P, a ≤ X i ω ∧ X i ω ≤ b)
    {μ : ℝ} (hMean : ∀ i, ∫ ω, X i ω ∂P = μ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |(1 / (N : ℝ)) * (∑ i : Fin N, X i ω) - μ|} ≤
      2 * Real.exp (-2 * (N : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  have hupper := measureReal_sampleMean_sub_commonMean_ge_le_hoeffding hN hIndep hMeas hab
    hBound hMean hε
  have hlower := measureReal_sampleMean_sub_commonMean_ge_le_hoeffding hN
    (X := fun i ω ↦ -X i ω) (hIndep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg)
    (fun i ↦ (hMeas i).neg) (neg_lt_neg hab)
    (fun i ↦ by filter_upwards [hBound i] with _ h using ⟨neg_le_neg h.2, neg_le_neg h.1⟩)
    (fun i ↦ by rw [integral_neg, hMean i]) hε
  have hset_neg : {ω | ε ≤ (1 / (N : ℝ)) * (∑ i : Fin N, -X i ω) - -μ} =
      {ω | ε ≤ -((1 / (N : ℝ)) * (∑ i : Fin N, X i ω) - μ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, sum_neg_distrib]; constructor <;> intro h <;> linarith
  rw [hset_neg, show (-a - -b) ^ 2 = (b - a) ^ 2 by ring] at hlower
  exact TauCeti.measureReal_le_abs_le_add.trans ((add_le_add hupper hlower).trans_eq (by ring))

/-- Two-sided strict Hoeffding concentration inequality for `N` independent random variables on
`[a, b]` with common expectation `μ` and `0 < ε`. -/
theorem measureReal_abs_sampleMean_sub_gt_le_hoeffding {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
    {X : Fin N → Ω → ℝ} (hIndep : iIndepFun X P) (hMeas : ∀ i, AEMeasurable (X i) P)
    {a b : ℝ} (hab : a < b) (hBound : ∀ i, ∀ᵐ ω ∂P, a ≤ X i ω ∧ X i ω ≤ b)
    {μ : ℝ} (hMean : ∀ i, ∫ ω, X i ω ∂P = μ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε < |(1 / (N : ℝ)) * (∑ i : Fin N, X i ω) - μ|} ≤
      2 * Real.exp (-2 * (N : ℝ) * ε ^ 2 / (b - a) ^ 2) :=
  (measureReal_mono fun _ hω ↦ by rw [Set.mem_ofPred_eq] at hω ⊢; exact le_of_lt hω).trans
    (measureReal_abs_sampleMean_sub_ge_le_hoeffding hN hIndep hMeas hab hBound hMean hε.le)

end Hoeffding

/-! ### 2. Bernstein's Inequality and Genuine-Carrier Counterexample -/

section Bernstein

/-- One-sided upper centered Bernstein inequality for `N` independent `L²(P)` random variables
whose centered deviations `X i - E[X i]` are almost surely bounded above by `c > 0`. -/
theorem measureReal_sampleMean_sub_avgMean_ge_le_bernstein_centered {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
    {X : Fin N → Ω → ℝ} (hIndep : iIndepFun X P) (hL2 : ∀ i, MemLp (X i) 2 P)
    {c : ℝ} (hc : 0 < c) (hBound : ∀ i, ∀ᵐ ω ∂P, X i ω - ∫ ω', X i ω' ∂P ≤ c)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ (1 / (N : ℝ)) * (∑ i : Fin N, X i ω) -
        (1 / (N : ℝ)) * ∑ i : Fin N, ∫ ω', X i ω' ∂P} ≤
      Real.exp (-(N : ℝ) * ε ^ 2 /
        (2 * ((1 / (N : ℝ)) * ∑ i : Fin N, variance (X i) P) + 2 * c * ε / 3)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let Z : Fin N → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂P
  have hZ_indep : iIndepFun Z P :=
    hIndep.comp (fun i x ↦ x - ∫ ω', X i ω' ∂P) fun _ ↦ measurable_id.sub measurable_const
  have hZ_L2 : ∀ i ∈ (univ : Finset (Fin N)), MemLp (Z i) 2 P :=
    fun i _ ↦ (hL2 i).sub (memLp_const _)
  have hZ_mean : ∀ i ∈ (univ : Finset (Fin N)), ∫ ω, Z i ω ∂P = 0 := fun i _ ↦ by
    simp [Z, integral_sub ((hL2 i).integrable one_le_two) (integrable_const _)]
  have hset : {ω | ε ≤ (1 / (N : ℝ)) * (∑ i, X i ω) - (1 / (N : ℝ)) * ∑ i, ∫ ω', X i ω' ∂P} =
      {ω | (N : ℝ) * ε ≤ ∑ i ∈ (univ : Finset (Fin N)), Z i ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Z, sum_sub_distrib]
    rw [← mul_sub, one_div, inv_mul_eq_div, le_div_iff₀ hN_pos, mul_comm]
  rw [hset]
  let V : ℝ := ∑ i ∈ (univ : Finset (Fin N)), ∫ ω, Z i ω ^ 2 ∂P
  have hV_eq : V = ∑ i : Fin N, variance (X i) P :=
    sum_congr rfl fun i _ ↦ (variance_eq_integral (hL2 i).aestronglyMeasurable.aemeasurable).symm
  have hV_nonneg : 0 ≤ V := sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hV_nonneg with hV0 | hV_pos
  · rw [hZ_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hZ_L2 hV0.symm
      (mul_pos hN_pos hε)]
    exact (Real.exp_pos _).le
  · refine (hZ_indep.measureReal_sum_ge_le_exp_bennettRate hZ_L2 hZ_mean (fun i _ ↦ hBound i)
      hc hV_pos (mul_pos hN_pos hε).le).trans
      ((exp_neg_bennettRate_le_exp_neg_bernstein hc hV_pos (mul_pos hN_pos hε).le).trans_eq ?_)
    congr 1; rw [hV_eq]; set S := ∑ i : Fin N, variance (X i) P
    have hS_nonneg : 0 ≤ S := hV_eq ▸ hV_nonneg
    have hden1 : 2 * (S + c * ((N : ℝ) * ε) / 3) ≠ 0 := by positivity
    have hden2 : 2 * ((1 / (N : ℝ)) * S + 2 * c * ε / 3) ≠ 0 := by positivity
    field_simp [hN_pos.ne', hden1, hden2]

/-- One-sided upper centered Bernstein inequality for `N` independent random variables sharing
common expectation `μ` and satisfying `|X i - μ| ≤ c` almost surely. -/
theorem measureReal_sampleMean_sub_ge_le_bernstein_centered {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
    {X : Fin N → Ω → ℝ} (hIndep : iIndepFun X P) (hMeas : ∀ i, AEMeasurable (X i) P)
    {c : ℝ} (hc : 0 < c) {μ : ℝ} (hMean : ∀ i, ∫ ω, X i ω ∂P = μ)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |X i ω - μ| ≤ c) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ (1 / (N : ℝ)) * (∑ i : Fin N, X i ω) - μ} ≤
      Real.exp (-(N : ℝ) * ε ^ 2 /
        (2 * ((1 / (N : ℝ)) * ∑ i : Fin N, variance (X i) P) + 2 * c * ε / 3)) := by
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hL2 : ∀ i, MemLp (X i) 2 P := fun i ↦
    MemLp.of_bound (hMeas i).aestronglyMeasurable (c + |μ|) (by
      filter_upwards [hBound i] with ω hω
      rw [Real.norm_eq_abs]
      have htri : |X i ω| ≤ |X i ω - μ| + |μ| := by
        simpa [sub_add_cancel] using abs_add_le (X i ω - μ) μ
      exact htri.trans (add_le_add_left hω _))
  have hup : ∀ i, ∀ᵐ ω ∂P, X i ω - ∫ ω', X i ω' ∂P ≤ c := fun i ↦ by
    rw [hMean i]; filter_upwards [hBound i] with _ hω using (le_abs_self _).trans hω
  rw [← show (1 / (N : ℝ)) * (∑ i : Fin N, ∫ ω', X i ω' ∂P) = μ by simp [hMean, hN_ne]]
  exact measureReal_sampleMean_sub_avgMean_ge_le_bernstein_centered hN hIndep hL2 hc hup hε

/-- Two-sided non-strict centered Bernstein inequality for `N` independent random variables with
common expectation `μ` and `|X i - μ| ≤ c` almost surely. -/
theorem measureReal_abs_sampleMean_sub_ge_le_bernstein_centered {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
    {X : Fin N → Ω → ℝ} (hIndep : iIndepFun X P) (hMeas : ∀ i, AEMeasurable (X i) P)
    {c : ℝ} (hc : 0 < c) {μ : ℝ} (hMean : ∀ i, ∫ ω, X i ω ∂P = μ)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |X i ω - μ| ≤ c) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |(1 / (N : ℝ)) * (∑ i : Fin N, X i ω) - μ|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 /
        (2 * ((1 / (N : ℝ)) * ∑ i : Fin N, variance (X i) P) + 2 * c * ε / 3)) := by
  have hupper := measureReal_sampleMean_sub_ge_le_bernstein_centered hN hIndep hMeas hc
    hMean hBound hε
  have hlower := measureReal_sampleMean_sub_ge_le_bernstein_centered hN
    (X := fun i ω ↦ -X i ω) (hIndep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg)
    (fun i ↦ (hMeas i).neg) hc (fun i ↦ by rw [integral_neg, hMean i])
    (fun i ↦ by filter_upwards [hBound i] with ω hω
                rwa [show -X i ω - -μ = -(X i ω - μ) by ring, abs_neg]) hε
  have hvar_neg : ∀ i : Fin N, variance (fun ω ↦ -X i ω) P = variance (X i) P := fun i ↦ by
    rw [show (fun ω ↦ -X i ω) = fun ω ↦ (-1 : ℝ) * X i ω by ext; ring,
      variance_const_mul, neg_one_sq, one_mul]
  have hset_neg : {ω | ε ≤ (1 / (N : ℝ)) * (∑ i : Fin N, -X i ω) - -μ} =
      {ω | ε ≤ -((1 / (N : ℝ)) * (∑ i : Fin N, X i ω) - μ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, sum_neg_distrib]; constructor <;> intro h <;> linarith
  simp_rw [hvar_neg] at hlower; rw [hset_neg] at hlower
  exact TauCeti.measureReal_le_abs_le_add.trans ((add_le_add hupper hlower).trans_eq (by ring))

/-- Two-sided strict centered Bernstein inequality for `N` independent random variables with common
expectation `μ` and `|X i - μ| ≤ c` almost surely. -/
theorem measureReal_abs_sampleMean_sub_gt_le_bernstein_centered {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
    {X : Fin N → Ω → ℝ} (hIndep : iIndepFun X P) (hMeas : ∀ i, AEMeasurable (X i) P)
    {c : ℝ} (hc : 0 < c) {μ : ℝ} (hMean : ∀ i, ∫ ω, X i ω ∂P = μ)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |X i ω - μ| ≤ c) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε < |(1 / (N : ℝ)) * (∑ i : Fin N, X i ω) - μ|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 /
        (2 * ((1 / (N : ℝ)) * ∑ i : Fin N, variance (X i) P) + 2 * c * ε / 3)) :=
  (measureReal_mono fun _ hω ↦ by rw [Set.mem_ofPred_eq] at hω ⊢; exact le_of_lt hω).trans
    (measureReal_abs_sampleMean_sub_ge_le_bernstein_centered hN hIndep hMeas hc hMean hBound hε)

/-- Uncentered Bernstein inequality for `N` independent random variables satisfying `|X i| ≤ c`
almost surely and sharing common expectation `μ`, with sharp uncentered scale term
`4 * c * ε / 3`. -/
theorem measureReal_abs_sampleMean_sub_gt_le_bernstein_uncentered {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
    {X : Fin N → Ω → ℝ} (hIndep : iIndepFun X P) (hMeas : ∀ i, AEMeasurable (X i) P)
    {c : ℝ} (hc : 0 < c) {μ : ℝ} (hMean : ∀ i, ∫ ω, X i ω ∂P = μ)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ c) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε < |(1 / (N : ℝ)) * (∑ i : Fin N, X i ω) - μ|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 /
        (2 * ((1 / (N : ℝ)) * ∑ i : Fin N, variance (X i) P) + 4 * c * ε / 3)) := by
  let i₀ : Fin N := ⟨0, by omega⟩
  have hμ_le : |μ| ≤ c := by
    rw [← hMean i₀, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
      (Integrable.of_bound (hMeas i₀).aestronglyMeasurable c
        (by simpa [Real.norm_eq_abs] using hBound i₀)).norm (integrable_const c) ?_).trans
      (by simp))
    filter_upwards [hBound i₀] with _ hω; simpa [Real.norm_eq_abs] using hω
  have hCentered : ∀ i, ∀ᵐ ω ∂P, |X i ω - μ| ≤ 2 * c := fun i ↦ by
    filter_upwards [hBound i] with ω hω
    exact (abs_sub _ _).trans ((add_le_add hω hμ_le).trans_eq (by ring))
  exact (measureReal_abs_sampleMean_sub_gt_le_bernstein_centered hN hIndep hMeas
    (by positivity : 0 < 2 * c) hMean hCentered hε).trans_eq (by ring_nf)

/-- Genuine-carrier counterexample showing that under the uncentered hypothesis `|X i| ≤ c` with
nonzero common mean `μ`, the literal denominator `2 * σ² + 2 * c * ε / 3` can strictly
underestimate the two-sided tail probability. -/
theorem exists_counterexample_uncentered_bernstein :
    ∃ (N : ℕ) (P : Measure (Fin N → Bool)) (_ : IsProbabilityMeasure P)
      (X : Fin N → (Fin N → Bool) → ℝ) (c μ ε : ℝ),
      1 ≤ N ∧ iIndepFun X P ∧ (∀ i, Measurable (X i)) ∧ 0 < c ∧ 0 < ε ∧
      (∀ i, P {ω | |X i ω| ≤ c} = 1) ∧ (∀ i, ∫ ω, X i ω ∂P = μ) ∧
      2 * Real.exp (-(N : ℝ) * ε ^ 2 /
        (2 * ((1 / (N : ℝ)) * ∑ i : Fin N, variance (X i) P) + 2 * c * ε / 3)) <
        P.real {ω | ε < |(1 / (N : ℝ)) * (∑ i : Fin N, X i ω) - μ|} := by
  let pBool : Bool → ℝ := fun b ↦ if b then 1 / 50 else 49 / 50
  have hpBool : IsProbDist pBool :=
    ⟨fun b ↦ by cases b <;> norm_num [pBool], by simp [pBool]; norm_num⟩
  let ν : Measure Bool := hpBool.toPMF.toMeasure
  have hν_real (b : Bool) : ν.real {b} = pBool b := by
    rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      hpBool.toReal_toPMF_apply]
  let P : Measure (Fin 200 → Bool) := Measure.pi fun _ : Fin 200 ↦ ν
  let g : Bool → ℝ := fun b ↦ if b then -1 else 1
  let X : Fin 200 → (Fin 200 → Bool) → ℝ := fun i ω ↦ g (ω i)
  have hEval (i : Fin 200) (h : Bool → ℝ) : ∫ ω, h (ω i) ∂P = ∫ b, h b ∂ν := by
    rw [← (measurePreserving_eval (fun _ : Fin 200 ↦ ν) i).map_eq]
    exact (integral_map (measurable_pi_apply i).aemeasurable
      (Measurable.of_discrete (f := h)).aestronglyMeasurable).symm
  have hMean_i (i : Fin 200) : ∫ ω, X i ω ∂P = 24 / 25 := by
    rw [hEval i g, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp [hν_real, pBool, g]; norm_num
  refine ⟨200, P, inferInstance, X, 1, 24 / 25, 31 / 125, by omega,
    iIndepFun_pi fun _ ↦ (Measurable.of_discrete (f := g)).aemeasurable,
    fun i ↦ (Measurable.of_discrete (f := g)).comp (measurable_pi_apply i),
    by norm_num, by norm_num, ?_, hMean_i, ?_⟩
  · intro i
    have huniv : {ω : Fin 200 → Bool | |X i ω| ≤ 1} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, X, g]; cases ω i <;> norm_num
    rw [huniv, measure_univ]
  · have hVar_i (i : Fin 200) : variance (X i) P = 49 / 625 := by
      have hXm : Measurable (X i) := (Measurable.of_discrete (f := g)).comp (measurable_pi_apply i)
      rw [variance_eq_integral hXm.aemeasurable, hMean_i i]
      dsimp only [X]
      rw [hEval i fun b ↦ (g b - 24 / 25) ^ 2, integral_fintype Integrable.of_finite,
        Fintype.sum_bool]
      simp [hν_real, pBool, g]; norm_num
    let φ : Finset (Fin 200) → (Fin 200 → Bool) := fun S i ↦ decide (i ∈ S)
    have hφ_inj : Function.Injective φ := fun S₁ S₂ h ↦ by ext i; simpa [φ] using congrFun h i
    let 𝒜 : Finset (Finset (Fin 200)) := (univ : Finset (Fin 200)).powersetCard 29
    let E : Finset (Fin 200 → Bool) := 𝒜.image φ
    have hE_sub : (E : Set (Fin 200 → Bool)) ⊆
        {ω | (31 / 125 : ℝ) < |(1 / (200 : ℝ)) * (∑ i : Fin 200, X i ω) - 24 / 25|} := by
      intro ω hω; rcases mem_image.mp (mem_coe.mp hω) with ⟨S, hS, rfl⟩
      have hScard : S.card = 29 := (mem_powersetCard.mp hS).2
      have hsum : (∑ i : Fin 200, X i (φ S)) = 142 := by
        have hpt (i : Fin 200) : X i (φ S) = 1 - if i ∈ S then (2 : ℝ) else 0 := by
          by_cases hi : i ∈ S
          · simp [X, g, φ, hi]; norm_num
          · simp [X, g, φ, hi]
        simp_rw [hpt, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, hScard]
        norm_num
      simp only [Set.mem_ofPred_eq, hsum]; norm_num
    have hsing : ∀ S ∈ 𝒜, P.real {φ S} = (1 / 50 : ℝ) ^ 29 * (49 / 50 : ℝ) ^ 171 := by
      intro S hS; have hScard : S.card = 29 := (mem_powersetCard.mp hS).2
      rw [Measure.real_def, Measure.pi_singleton, ENNReal.toReal_prod]
      have hpt (i : Fin 200) : (ν {φ S i}).toReal = if i ∈ S then (1 / 50 : ℝ) else 49 / 50 := by
        rw [← Measure.real_def, hν_real]; by_cases hi : i ∈ S <;> simp [pBool, φ, hi]
      simp_rw [hpt]
      rw [prod_ite, filter_mem_eq_inter, univ_inter, prod_const, prod_const, hScard]
      have hsdiff : (univ.filter fun x : Fin 200 ↦ x ∉ S) = univ \ S := by ext x; simp
      rw [hsdiff, card_sdiff, inter_univ, card_univ, Fintype.card_fin, hScard]
    have hPE : P.real (E : Set (Fin 200 → Bool)) =
        (Nat.choose 200 29 : ℝ) * (1 / 50 : ℝ) ^ 29 * (49 / 50 : ℝ) ^ 171 := by
      rw [Measure.real_def, show (E : Set (Fin 200 → Bool)) = ⋃ ω ∈ E, {ω} by ext; simp,
        measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
          (fun _ _ ↦ measurableSet_singleton _),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _), sum_image hφ_inj.injOn]
      exact (sum_congr rfl hsing).trans (by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc])
    have hchoose : (7 * 10 ^ 34 : ℝ) ≤ (Nat.choose 200 29 : ℝ) := by
      have hmul : Nat.factorial 29 * (7 * 10 ^ 34) ≤ Nat.factorial 29 * Nat.choose 200 29 := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]; decide
      exact_mod_cast Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos 29)
    have hexp_lt :
        2 * Real.exp (-(200 : ℝ) * (31 / 125) ^ 2 /
          (2 * ((1 / (200 : ℝ)) * ∑ i : Fin 200, variance (X i) P) +
            2 * 1 * (31 / 125) / 3)) < 2 * (1000 / 2718 : ℝ) ^ 38 := by
      simp_rw [hVar_i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have harg : -(200 : ℝ) * (31 / 125) ^ 2 /
          (2 * ((1 / (200 : ℝ)) * (200 * (49 / 625))) + 2 * 1 * (31 / 125) / 3) < -38 := by
        norm_num
      have hinv : (Real.exp 1)⁻¹ < 1000 / 2718 :=
        (inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith [Real.exp_one_gt_d9])
      have hexp38 : Real.exp (-38 : ℝ) < (1000 / 2718 : ℝ) ^ 38 := by
        rw [show Real.exp (-38 : ℝ) = ((Real.exp 1)⁻¹) ^ (38 : ℕ) by
          rw [inv_pow, ← Real.exp_nat_mul, Real.exp_neg]; norm_num]
        exact pow_lt_pow_left₀ hinv (inv_nonneg.mpr (Real.exp_pos 1).le) (by omega)
      linarith [Real.exp_lt_exp.mpr harg]
    have hnum : 2 * (1000 / 2718 : ℝ) ^ 38 <
        (7 * 10 ^ 34 : ℝ) * (1 / 50 : ℝ) ^ 29 * (49 / 50 : ℝ) ^ 171 := by norm_num
    exact (hexp_lt.trans (hnum.trans_le (by rw [hPE]; gcongr))).trans_le (measureReal_mono hE_sub)

end Bernstein

/-! ### 3. Geometric Mixing Decay and RUMEM Mixing Error Bound -/

section GeometricMixing

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Under a row-stochastic matrix `P` and stationary measure `π`, `mixingDist P π` is antitone in
the step horizon `t`. -/
theorem mixingDist_antitone {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_stat : IsStationaryMeasure P π) :
    Antitone (mixingDist P π) := by
  intro s t hst; rw [mixingDist_le_iff (mixingDist_nonneg P π s)]; intro x
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  have hrow : (fun y ↦ (P ^ (s + k)) x y) = (fun u ↦ (P ^ s) x u) ᵥ* P ^ k := by
    ext y; simp [pow_add, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have hle := (hP.pow k).tvDistVec_vecMul_le (fun u ↦ (P ^ s) x u) π
  rw [← hrow, hπ_stat.pow k] at hle
  exact hle.trans (tvDistVec_pow_le_mixingDist P π s x)

/-- For an irreducible and aperiodic (ergodic) finite-state Markov chain with stationary
distribution `π`, every positive total-variation tolerance `η > 0` is achieved at some positive
horizon `t ≥ 1`. -/
theorem exists_mixingDist_le_of_isErgodicMarkovChain {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hMC : IsErgodicMarkovChain P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π)
    {η : ℝ} (hη : 0 < η) :
    ∃ t : ℕ, 1 ≤ t ∧ mixingDist P π t ≤ η := by
  obtain ⟨t₀, ht₀⟩ := Matrix.IsPrimitive.exists_forall_tvDistVec_vecMul_pow_le
    hP ((isErgodicMarkovChain_iff_isPrimitive P).mp hMC) hπ_stat hπ_prob hη
  have ht₀_mix : mixingDist P π t₀ ≤ η := (mixingDist_le_iff hη.le).mpr fun x ↦ by
    have hrow : (Pi.single x (1 : ℝ)) ᵥ* P ^ t₀ = fun y ↦ (P ^ t₀) x y := by
      ext y; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    exact hrow ▸ ht₀ (Pi.single x 1) (isProbDist_pi_single x)
  exact ⟨max t₀ 1, le_max_right t₀ 1,
    (mixingDist_antitone hP hπ_stat (le_max_left t₀ 1)).trans ht₀_mix⟩

/-- Under `IsErgodicMarkovChain P`, the canonical quarter-TV mixing time `markovMixingTime P π` is
at least `1` and satisfies `mixingDist P π (markovMixingTime P π) ≤ 1 / 4`. -/
theorem markovMixingTime_spec_of_isErgodicMarkovChain {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hMC : IsErgodicMarkovChain P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π) :
    1 ≤ markovMixingTime P π ∧ mixingDist P π (markovMixingTime P π) ≤ 1 / 4 := by
  rw [markovMixingTime_def]
  exact markovMixingTimeEta_spec
    (exists_mixingDist_le_of_isErgodicMarkovChain hP hMC hπ_prob hπ_stat
      (by norm_num : (0 : ℝ) < 1 / 4))

/-- Geometric decay of `mixingDist P π` at integer multiples of `markovMixingTime P π`:
`mixingDist P π (ℓ * markovMixingTime P π) ≤ (1 / 2) ^ ℓ` for every `ℓ : ℕ`. -/
theorem mixingDist_mul_markovMixingTime_le {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π)
    (hmix : ∃ t : ℕ, 1 ≤ t ∧ mixingDist P π t ≤ 1 / 4) (ℓ : ℕ) :
    mixingDist P π (ℓ * markovMixingTime P π) ≤ (1 / 2 : ℝ) ^ ℓ := by
  have hspec := (markovMixingTimeEta_spec hmix).2; rw [← markovMixingTime_def] at hspec
  have hpair : pairwiseMixingDist P (markovMixingTime P π) ≤ 1 / 2 :=
    (pairwiseMixingDist_le_two_mul_mixingDist P π _).trans (by linarith)
  exact (mixingDist_le_pairwiseMixingDist hπ_prob.nonneg hπ_prob.sum_eq_one
    (fun v ↦ congrFun hπ_stat v) _).trans
      ((pairwiseMixingDist_mul_le_pow hP.nonneg hP.row_sum ℓ _).trans
        (pow_le_pow_left₀ (pairwiseMixingDist_nonneg P _) hpair ℓ))

/-- Lower bound `2 ≤ rumemGap τMix N δ` whenever `1 ≤ τMix`, `1 ≤ N`, and `δ ∈ (0, 1]`. -/
theorem two_le_rumemGap {τMix N : ℕ} (hτMix : 1 ≤ τMix) (hN : 1 ≤ N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : 2 ≤ rumemGap τMix N δ := by
  rw [rumemGap_def]
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hτ_real : (1 : ℝ) ≤ (τMix : ℝ) := by exact_mod_cast hτMix
  have hquot : 4 < 6 * (N : ℝ) / δ := (lt_div_iff₀ hδ0).mpr (by linarith)
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow zero_lt_two (by norm_num)]
  have hlog2 : 2 < Real.logb 2 (6 * (N : ℝ) / δ) := by
    nth_rw 1 [← h4]; exact Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) hquot
  exact Nat.lt_ceil.mpr (by exact_mod_cast (by nlinarith :
    (1 : ℝ) < Real.logb 2 (6 * (N : ℝ) / δ) * (τMix : ℝ)))

/-- Positivity `1 ≤ rumemGap τMix N δ` whenever `1 ≤ τMix`, `1 ≤ N`, and `δ ∈ (0, 1]`. -/
theorem one_le_rumemGap {τMix N : ℕ} (hτMix : 1 ≤ τMix) (hN : 1 ≤ N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : 1 ≤ rumemGap τMix N δ :=
  (by omega : 1 ≤ 2).trans (two_le_rumemGap hτMix hN hδ0 hδ1)

/-- `RUMEM` subsampling mixing error bound: for `N ≥ 2` and `δ ∈ (0, 1)`, the subsampling gap
`τ = rumemGap (markovMixingTime P π) N δ` satisfies `1 ≤ τ` and
`(rumemSubsampleCount N τ - 1) * mixingDist P π τ ≤ δ / 6`. -/
theorem rumemSubsample_mixing_error_le {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π)
    (hmix : ∃ t : ℕ, 1 ≤ t ∧ mixingDist P π t ≤ 1 / 4)
    {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let τMix := markovMixingTime P π
    let τ := rumemGap τMix N δ
    let n := rumemSubsampleCount N τ
    1 ≤ τ ∧ ((n - 1 : ℕ) : ℝ) * mixingDist P π τ ≤ δ / 6 := by
  intro τMix τ n
  have hτMix : 1 ≤ τMix := by
    dsimp only [τMix]; rw [markovMixingTime_def]; exact (markovMixingTimeEta_spec hmix).1
  have hτ2 : 2 ≤ τ := two_le_rumemGap hτMix (by omega) hδ0 hδ1.le
  refine ⟨by omega, ?_⟩
  let ℓ : ℕ := τ / τMix; let L₂ : ℝ := Real.logb 2 (6 * (N : ℝ) / δ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hτMix_pos : (0 : ℝ) < (τMix : ℝ) := by exact_mod_cast (show 0 < τMix by omega)
  have hlt_mul : τ < (ℓ + 1) * τMix :=
    calc τ = τMix * ℓ + τ % τMix := (Nat.div_add_mod τ τMix).symm
      _ < τMix * ℓ + τMix := Nat.add_lt_add_left (Nat.mod_lt τ (by omega)) _
      _ = (ℓ + 1) * τMix := by ring
  have hL₂_le : L₂ - 1 ≤ (ℓ : ℝ) := by
    have hceil : L₂ * (τMix : ℝ) ≤ (τ : ℝ) := by
      dsimp only [τ, L₂]; rw [rumemGap_def]; exact Nat.le_ceil _
    have hcast : (τ : ℝ) < ((ℓ : ℝ) + 1) * (τMix : ℝ) := by exact_mod_cast hlt_mul
    linarith [lt_of_mul_lt_mul_right (hceil.trans_lt hcast) hτMix_pos.le]
  have hpow_ge : 3 * (N : ℝ) / δ ≤ (2 : ℝ) ^ ℓ := by
    have hrpow_le := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hL₂_le
    have hrpow_sub : (2 : ℝ) ^ (L₂ - 1) = 3 * (N : ℝ) / δ := by
      rw [Real.rpow_sub zero_lt_two, Real.rpow_logb zero_lt_two (by norm_num) (by positivity),
        Real.rpow_one]; ring
    rwa [hrpow_sub, Real.rpow_natCast] at hrpow_le
  have hmix_τ : mixingDist P π τ ≤ δ / (3 * (N : ℝ)) := by
    calc mixingDist P π τ
        ≤ mixingDist P π (ℓ * τMix) :=
          mixingDist_antitone hP hπ_stat (mul_comm ℓ τMix ▸ Nat.mul_div_le τ τMix)
      _ ≤ (1 / 2 : ℝ) ^ ℓ := mixingDist_mul_markovMixingTime_le hP hπ_prob hπ_stat hmix ℓ
      _ = ((2 : ℝ) ^ ℓ)⁻¹ := by rw [one_div, inv_pow]
      _ ≤ (3 * (N : ℝ) / δ)⁻¹ := inv_anti₀ (by positivity) hpow_ge
      _ = δ / (3 * (N : ℝ)) := inv_div _ _
  have hn_le : ((n - 1 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
    have hnat : 2 * (n - 1) ≤ N := by
      rw [show n - 1 = (N - 1) / τ by simp [n, rumemSubsampleCount_def]]
      exact (Nat.mul_le_mul_right _ hτ2).trans ((Nat.mul_div_le _ _).trans (Nat.sub_le N 1))
    linarith [show (2 : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ (N : ℝ) from by exact_mod_cast hnat]
  exact (mul_le_mul hn_le hmix_τ (mixingDist_nonneg P π τ) (by positivity)).trans_eq
    (by field_simp [hN_pos.ne']; ring)

end GeometricMixing

/-! ### 4. Subsampled Markov–i.i.d. Coupling -/

section SubsampleCoupling

/-- Subsampling a time-homogeneous Markov chain `(markovChainLaw ν κ)` at step multiples `k * τ`
yields the path law `markovChainLaw ν (κ ^ τ)` of the `τ`-step transition kernel. -/
theorem markovChainLaw_map_subsample_eq {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] (κ : Kernel α α) [IsMarkovKernel κ] (τ : ℕ) :
    (markovChainLaw ν κ).map (fun ω k ↦ ω (k * τ)) = markovChainLaw ν (κ ^ τ) := by
  let Φ : (ℕ → α) → (ℕ → α) := fun ω k ↦ ω (k * τ)
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k * τ)
  refine Measure.eq_markovChainLaw ν (κ ^ τ) ?_ fun m ↦ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hΦ,
      show ((fun y : ℕ → α ↦ y 0) ∘ Φ) = fun ω ↦ ω 0 from funext fun ω ↦ by simp [Φ]]
    exact markovChainLaw_map_eval_zero ν κ
  · let idx : Fin (m + 1) → Fin (m * τ + 1) := fun i ↦
      ⟨i.val * τ, Nat.lt_succ_of_le (Nat.mul_le_mul_right τ (Nat.lt_succ_iff.mp i.isLt))⟩
    let ρ : (Fin (m * τ + 1) → α) → (Fin (m + 1) → α) := fun u i ↦ u (idx i)
    have hρ : Measurable ρ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (idx i)
    have hevalτ : Measurable (fun z : ℕ → α ↦ z τ) := measurable_pi_apply τ
    have hpre_m : Measurable (fun x : ℕ → α ↦ fun i : Fin (m + 1) ↦ x i.val) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
    have hpair : Measurable
        (fun x : ℕ → α ↦ ((fun i : Fin (m * τ + 1) ↦ x i.val), (shift α)^[m * τ] x)) :=
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val).prodMk
        (measurable_shift_iterate (m * τ))
    have hκ_eq : κ.markovChainKernel.comap (fun u : Fin (m * τ + 1) → α ↦ u (Fin.last (m * τ)))
          (measurable_pi_apply _) =
        (κ.markovChainKernel.comap (fun w : Fin (m + 1) → α ↦ w (Fin.last m))
          (measurable_pi_apply _)).comap ρ hρ := by
      ext1 u; simp [Kernel.comap_apply, ρ, idx, Fin.last]
    have hLHS : ((markovChainLaw ν κ).map Φ).map
          (fun y ↦ ((fun i : Fin (m + 1) ↦ y i.val), y (m + 1))) =
        (((markovChainLaw ν κ).map
          fun x ↦ ((fun i : Fin (m * τ + 1) ↦ x i.val), (shift α)^[m * τ] x)).map
            (Prod.map ρ id)).map (Prod.map id (fun z : ℕ → α ↦ z τ)) := by
      rw [Measure.map_map (hpre_m.prodMk (measurable_pi_apply (m + 1))) hΦ,
        Measure.map_map (hρ.prodMap measurable_id) hpair,
        Measure.map_map (measurable_id.prodMap hevalτ) ((hρ.prodMap measurable_id).comp hpair)]
      congr 1; ext x : 1; simp only [Function.comp_apply, Prod.map, id_eq, Φ, ρ, idx,
        shift_iterate_apply]
      exact Prod.ext rfl (congrArg x (by ring))
    have hcomap : (κ.markovChainKernel.comap (fun w : Fin (m + 1) → α ↦ w (Fin.last m))
          (measurable_pi_apply (Fin.last m))).map (fun z : ℕ → α ↦ z τ) =
        (κ ^ τ).comap (fun w : Fin (m + 1) → α ↦ w (Fin.last m))
          (measurable_pi_apply (Fin.last m)) := by
      rw [← Kernel.comap_map_comm κ.markovChainKernel (measurable_pi_apply (Fin.last m)) hevalτ,
        Kernel.markovChainKernel_map_eval]
    rw [hLHS, Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd ν κ (m * τ), hκ_eq,
      Measure.map_prodMap_compProd_comap _ _ hρ, ← Measure.compProd_map hevalτ, hcomap]
    congr 1; rw [Measure.map_map hρ (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val),
      Measure.map_map hpre_m hΦ]; rfl

section FiniteCoupling

variable {S : Type*} [Fintype S] [DecidableEq S]

private noncomputable def maximalCouplingVec (μ ν : S → ℝ) (p : S × S) : ℝ :=
  if tvDistVec μ ν = 0 then if p.1 = p.2 then μ p.1 else 0
  else (if p.1 = p.2 then min (μ p.1) (ν p.1) else 0) +
    max (μ p.1 - ν p.1) 0 * max (ν p.2 - μ p.2) 0 / tvDistVec μ ν

private lemma maximalCouplingVec_nonneg {μ ν : S → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν)
    (p : S × S) : 0 ≤ maximalCouplingVec μ ν p := by
  dsimp only [maximalCouplingVec]; split_ifs
  · exact hμ.nonneg p.1
  · exact le_rfl
  · exact add_nonneg (le_min (hμ.nonneg p.1) (hν.nonneg p.1))
      (div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (tvDistVec_nonneg μ ν))
  · exact add_nonneg le_rfl
      (div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (tvDistVec_nonneg μ ν))

private lemma sum_maximalCouplingVec_snd {μ ν : S → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν)
    (x : S) : ∑ y : S, maximalCouplingVec μ ν (x, y) = μ x := by
  by_cases hd : tvDistVec μ ν = 0
  · simp [maximalCouplingVec, hd]
  · have hdp : 0 < tvDistVec μ ν := lt_of_le_of_ne (tvDistVec_nonneg μ ν) (Ne.symm hd)
    have hd_neg : ∑ y : S, max (ν y - μ y) 0 = tvDistVec μ ν := by
      rw [← tvDistVec_eq_sum_max_sub_zero (hν.sum_eq_one.trans hμ.sum_eq_one.symm), tvDistVec_comm]
    simp only [maximalCouplingVec, hd, ↓reduceIte, sum_add_distrib, sum_ite_eq, mem_univ,
      mul_div_assoc, ← mul_sum, ← sum_div, hd_neg, div_self hdp.ne', mul_one]
    rcases le_total (μ x) (ν x) with h | h <;>
      [rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero];
       (rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring)]

private lemma sum_maximalCouplingVec_fst {μ ν : S → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν)
    (y : S) : ∑ x : S, maximalCouplingVec μ ν (x, y) = ν y := by
  by_cases hd : tvDistVec μ ν = 0
  · simp [maximalCouplingVec, tvDistVec_eq_zero_iff.mp hd]
  · have hdp : 0 < tvDistVec μ ν := lt_of_le_of_ne (tvDistVec_nonneg μ ν) (Ne.symm hd)
    have hd_pos : ∑ x : S, max (μ x - ν x) 0 = tvDistVec μ ν :=
      (tvDistVec_eq_sum_max_sub_zero (hμ.sum_eq_one.trans hν.sum_eq_one.symm)).symm
    simp only [maximalCouplingVec, hd, ↓reduceIte, sum_add_distrib, sum_ite_eq', mem_univ]
    simp_rw [mul_comm (max (μ _ - ν _) 0), mul_div_assoc, ← mul_sum, ← sum_div, hd_pos,
      div_self hdp.ne', mul_one]
    rcases le_total (μ y) (ν y) with h | h <;>
      [(rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring);
       rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]]

private lemma sum_maximalCouplingVec_ne {μ ν : S → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    ∑ x : S, ∑ y : S, (if x ≠ y then maximalCouplingVec μ ν (x, y) else 0) = tvDistVec μ ν := by
  by_cases hd : tvDistVec μ ν = 0
  · simp [show ∀ x y : S, (if x ≠ y then maximalCouplingVec μ ν (x, y) else 0) = 0 from
      fun x y ↦ by by_cases hxy : x = y <;> simp [maximalCouplingVec, hd, hxy], hd]
  · have hdp : 0 < tvDistVec μ ν := lt_of_le_of_ne (tvDistVec_nonneg μ ν) (Ne.symm hd)
    have hd_pos : ∑ x : S, max (μ x - ν x) 0 = tvDistVec μ ν :=
      (tvDistVec_eq_sum_max_sub_zero (hμ.sum_eq_one.trans hν.sum_eq_one.symm)).symm
    have hd_neg : ∑ y : S, max (ν y - μ y) 0 = tvDistVec μ ν := by
      rw [← tvDistVec_eq_sum_max_sub_zero (hν.sum_eq_one.trans hμ.sum_eq_one.symm), tvDistVec_comm]
    have hdisj (u : S) : max (μ u - ν u) 0 * max (ν u - μ u) 0 = 0 := by
      rcases le_total (μ u) (ν u) with h | h <;>
        [rw [max_eq_right (sub_nonpos.mpr h), zero_mul];
         rw [max_eq_right (sub_nonpos.mpr h), mul_zero]]
    have hterm (x y : S) : (if x ≠ y then maximalCouplingVec μ ν (x, y) else 0) =
        max (μ x - ν x) 0 * max (ν y - μ y) 0 / tvDistVec μ ν := by
      by_cases hxy : x = y <;> simp [maximalCouplingVec, hd, hxy, hdisj]
    simp_rw [hterm, mul_div_assoc, ← mul_sum, ← sum_div, hd_neg, div_self hdp.ne', mul_one, hd_pos]

private def snocS {k : ℕ} (x : Fin k → S) (s : S) : Fin (k + 1) → S :=
  Fin.snoc (α := fun _ ↦ S) x s

private def snocEquiv (k : ℕ) : ((Fin k → S) × S) ≃ (Fin (k + 1) → S) where
  toFun q := snocS q.1 q.2
  invFun x := (Fin.init x, x (Fin.last k))
  left_inv q := by ext i <;> simp [snocS]
  right_inv x := Fin.snoc_init_self x

omit [Fintype S] [DecidableEq S] in
private lemma init_snocEquiv {k : ℕ} (q : (Fin k → S) × S) :
    Fin.init (snocEquiv k q) = q.1 := by ext i; simp [snocEquiv, snocS, Fin.init]

omit [Fintype S] [DecidableEq S] in
private lemma snocEquiv_last {k : ℕ} (q : (Fin k → S) × S) :
    snocEquiv k q (Fin.last k) = q.2 := by simp [snocEquiv, snocS]

private noncomputable def coupledSubsampleVec (P : Matrix S S ℝ) (π : S → ℝ) (τ : ℕ) :
    ∀ n : ℕ, ((Fin n → S) × (Fin n → S)) → ℝ
  | 0 => fun _ ↦ 1
  | 1 => fun p ↦ if p.1 0 = p.2 0 then π (p.1 0) else 0
  | m + 2 => fun p ↦
      coupledSubsampleVec P π τ (m + 1) (Fin.init p.1, Fin.init p.2) *
        maximalCouplingVec ((P ^ τ) (Fin.init p.1 (Fin.last m))) π
          (p.1 (Fin.last (m + 1)), p.2 (Fin.last (m + 1)))

private lemma isProbDist_pow_row {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (τ : ℕ) (u : S) :
    IsProbDist ((P ^ τ) u) := ⟨fun v ↦ (hP.pow τ).nonneg u v, (hP.pow τ).row_sum u⟩

private lemma coupledSubsampleVec_nonneg {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (τ : ℕ) :
    ∀ (n : ℕ) (p : (Fin n → S) × (Fin n → S)), 0 ≤ coupledSubsampleVec P π τ n p
  | 0, _ => zero_le_one
  | 1, _ => by
      dsimp only [coupledSubsampleVec]; split_ifs <;> [exact hπ_prob.nonneg _; exact le_rfl]
  | m + 2, _ =>
      mul_nonneg (coupledSubsampleVec_nonneg hP hπ_prob τ (m + 1) _)
        (maximalCouplingVec_nonneg (isProbDist_pow_row hP τ _) hπ_prob _)

private lemma sum_coupledSubsampleVec_snd_succ {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (τ : ℕ) :
    ∀ (m : ℕ) (x : Fin (m + 1) → S),
      (∑ y : Fin (m + 1) → S, coupledSubsampleVec P π τ (m + 1) (x, y)) =
        π (x 0) * ∏ i : Fin m, (P ^ τ) (x i.castSucc) (x i.succ)
  | 0, x => by
      rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]; simp [coupledSubsampleVec, Equiv.funUnique]
  | m + 1, x => by
      rw [← (snocEquiv (S := S) (m + 1)).sum_comp, Fintype.sum_prod_type]
      have hstep (yI : Fin (m + 1) → S) (yL : S) :
          coupledSubsampleVec P π τ (m + 2) (x, snocEquiv (m + 1) (yI, yL)) =
            coupledSubsampleVec P π τ (m + 1) (Fin.init x, yI) *
              maximalCouplingVec ((P ^ τ) (Fin.init x (Fin.last m))) π
                (x (Fin.last (m + 1)), yL) := by
        dsimp only [coupledSubsampleVec]; rw [init_snocEquiv, snocEquiv_last]
      simp_rw [hstep, ← mul_sum, sum_maximalCouplingVec_snd (isProbDist_pow_row hP τ _) hπ_prob,
        ← sum_mul, sum_coupledSubsampleVec_snd_succ hP hπ_prob τ m (Fin.init x),
        Fin.prod_univ_castSucc, mul_assoc]; rfl

private lemma sum_coupledSubsampleVec_fst {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (τ : ℕ) :
    ∀ (n : ℕ) (y : Fin n → S),
      (∑ x : Fin n → S, coupledSubsampleVec P π τ n (x, y)) = ∏ j : Fin n, π (y j)
  | 0, _ => by simp [coupledSubsampleVec]
  | 1, y => by
      rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]; simp [coupledSubsampleVec, Equiv.funUnique]
  | m + 2, y => by
      rw [← (snocEquiv (S := S) (m + 1)).sum_comp, Fintype.sum_prod_type]
      have hstep (xI : Fin (m + 1) → S) (xL : S) :
          coupledSubsampleVec P π τ (m + 2) (snocEquiv (m + 1) (xI, xL), y) =
            coupledSubsampleVec P π τ (m + 1) (xI, Fin.init y) *
              maximalCouplingVec ((P ^ τ) (xI (Fin.last m))) π
                (xL, y (Fin.last (m + 1))) := by
        dsimp only [coupledSubsampleVec]; rw [init_snocEquiv, snocEquiv_last]
      simp_rw [hstep, ← mul_sum, sum_maximalCouplingVec_fst (isProbDist_pow_row hP τ _) hπ_prob,
        ← sum_mul, sum_coupledSubsampleVec_fst hP hπ_prob τ (m + 1) (Fin.init y),
        Fin.prod_univ_castSucc]; rfl

private lemma sum_coupledSubsampleVec_univ {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (τ n : ℕ) :
    (∑ x : Fin n → S, ∑ y : Fin n → S, coupledSubsampleVec P π τ n (x, y)) = 1 := by
  rw [sum_comm]; simp_rw [sum_coupledSubsampleVec_fst hP hπ_prob τ n]
  simpa only [Fintype.piFinset_univ] using
    (Fintype.prod_sum (fun (_ : Fin n) (s : S) ↦ π s)).symm.trans (by simp [hπ_prob.sum_eq_one])

private lemma sum_coupledSubsampleVec_ne_le {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (τ : ℕ) :
    ∀ n : ℕ,
      (∑ x : Fin n → S, ∑ y : Fin n → S,
        if x ≠ y then coupledSubsampleVec P π τ n (x, y) else 0) ≤
          ((n - 1 : ℕ) : ℝ) * mixingDist P π τ
  | 0 => by simp
  | 1 => by
      have h0 (x y : Fin 1 → S) :
          (if x ≠ y then coupledSubsampleVec P π τ 1 (x, y) else 0) = 0 := by
        by_cases hxy : x = y
        · simp [hxy]
        · simp [coupledSubsampleVec, hxy,
            show x 0 ≠ y 0 from fun h0 ↦ hxy (funext fun i ↦ Fin.fin_one_eq_zero i ▸ h0)]
      simp [h0]
  | m + 2 => by
      rw [← (snocEquiv (S := S) (m + 1)).sum_comp]
      simp_rw [← (snocEquiv (S := S) (m + 1)).sum_comp]
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      let W := coupledSubsampleVec P π τ (m + 1)
      have hpt (xI yI : Fin (m + 1) → S) (xL yL : S) :
          (if snocEquiv (m + 1) (xI, xL) ≠ snocEquiv (m + 1) (yI, yL) then
              coupledSubsampleVec P π τ (m + 2)
                (snocEquiv (m + 1) (xI, xL), snocEquiv (m + 1) (yI, yL)) else 0) ≤
            (if xI ≠ yI then W (xI, yI) *
              maximalCouplingVec ((P ^ τ) (xI (Fin.last m))) π (xL, yL) else 0) +
            W (xI, yI) * (if xL ≠ yL then
              maximalCouplingVec ((P ^ τ) (xI (Fin.last m))) π (xL, yL) else 0) := by
        have hw : 0 ≤ W (xI, yI) := coupledSubsampleVec_nonneg hP hπ_prob τ (m + 1) (xI, yI)
        have hm : 0 ≤ maximalCouplingVec ((P ^ τ) (xI (Fin.last m))) π (xL, yL) :=
          maximalCouplingVec_nonneg (isProbDist_pow_row hP τ _) hπ_prob (xL, yL)
        have hval : coupledSubsampleVec P π τ (m + 2)
            (snocEquiv (m + 1) (xI, xL), snocEquiv (m + 1) (yI, yL)) =
              W (xI, yI) * maximalCouplingVec ((P ^ τ) (xI (Fin.last m))) π (xL, yL) := by
          dsimp only [coupledSubsampleVec, W]
          rw [init_snocEquiv, init_snocEquiv, snocEquiv_last, snocEquiv_last]
        rw [hval]
        by_cases heq : snocEquiv (m + 1) (xI, xL) = snocEquiv (m + 1) (yI, yL)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((snocEquiv (m + 1)).injective heq); simp
        · simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte]
          by_cases hI : xI = yI <;> by_cases hL : xL = yL
          · subst hI; subst hL; exact absurd rfl heq
          · simp [hI, hL]
          · simp [hI, hL]
          · simp [hI, hL]; nlinarith
      calc
        (∑ xI, ∑ xL, ∑ yI, ∑ yL,
            if snocEquiv (m + 1) (xI, xL) ≠ snocEquiv (m + 1) (yI, yL) then
              coupledSubsampleVec P π τ (m + 2)
                (snocEquiv (m + 1) (xI, xL), snocEquiv (m + 1) (yI, yL)) else 0)
          ≤ ∑ xI, ∑ xL, ∑ yI, ∑ yL,
              ((if xI ≠ yI then W (xI, yI) *
                maximalCouplingVec ((P ^ τ) (xI (Fin.last m))) π (xL, yL) else 0) +
              W (xI, yI) * (if xL ≠ yL then
                maximalCouplingVec ((P ^ τ) (xI (Fin.last m))) π (xL, yL) else 0)) :=
            sum_le_sum fun xI _ ↦ sum_le_sum fun xL _ ↦
              sum_le_sum fun yI _ ↦ sum_le_sum fun yL _ ↦ hpt xI yI xL yL
        _ = (∑ xI, ∑ yI, if xI ≠ yI then W (xI, yI) else 0) +
              ∑ xI, ∑ yI, W (xI, yI) * tvDistVec ((P ^ τ) (xI (Fin.last m))) π := by
            simp_rw [sum_add_distrib]; congr 1
            · refine sum_congr rfl fun xI _ ↦ (sum_comm.trans (sum_congr rfl fun yI _ ↦ ?_))
              by_cases hI : xI = yI
              · simp [hI]
              · simp only [ne_eq, hI, not_false_eq_true, ↓reduceIte]
                simp_rw [← mul_sum, sum_maximalCouplingVec_snd (isProbDist_pow_row hP τ _)
                  hπ_prob, (isProbDist_pow_row hP τ _).sum_eq_one, mul_one]
            · refine sum_congr rfl fun xI _ ↦ (sum_comm.trans (sum_congr rfl fun yI _ ↦ ?_))
              simp_rw [← mul_sum, sum_maximalCouplingVec_ne (isProbDist_pow_row hP τ _) hπ_prob]
        _ ≤ (((m + 1) - 1 : ℕ) : ℝ) * mixingDist P π τ +
              (∑ xI, ∑ yI, W (xI, yI)) * mixingDist P π τ := by
            refine add_le_add (sum_coupledSubsampleVec_ne_le hP hπ_prob τ (m + 1)) ?_
            rw [sum_mul]; refine sum_le_sum fun xI _ ↦ ?_
            rw [sum_mul]; exact sum_le_sum fun yI _ ↦ mul_le_mul_of_nonneg_left
              (tvDistVec_pow_le_mixingDist P π τ _)
              (coupledSubsampleVec_nonneg hP hπ_prob τ (m + 1) (xI, yI))
        _ = ((m + 2 - 1 : ℕ) : ℝ) * mixingDist P π τ := by
            rw [sum_coupledSubsampleVec_univ hP hπ_prob τ (m + 1), one_mul]
            simp only [Nat.add_sub_cancel]; push_cast; ring

private lemma markovKernel_pow_apply_singleton [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    ∀ (τ : ℕ) (u v : S), (markovKernel hP ^ τ) u {v} = ENNReal.ofReal ((P ^ τ) u v)
  | 0, u, v => by
      rw [pow_zero, show (1 : Kernel S S) u = Measure.dirac u from Kernel.id_apply u, pow_zero,
        Matrix.one_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
      by_cases h : u = v <;> simp [h]
  | k + 1, u, v => by
      rw [add_comm k 1, Kernel.pow_add, pow_one, Kernel.comp_apply,
        Measure.bind_apply (measurableSet_singleton v) (Kernel.aemeasurable _), lintegral_fintype]
      simp_rw [markovKernel_apply_singleton, markovKernel_pow_apply_singleton hP k]
      rw [add_comm 1 k, pow_succ, Matrix.mul_apply,
        ENNReal.ofReal_sum_of_nonneg fun z _ ↦ mul_nonneg ((hP.pow k).nonneg u z) (hP.nonneg z v)]
      exact sum_congr rfl fun z _ ↦ by rw [ENNReal.ofReal_mul ((hP.pow k).nonneg u z), mul_comm]

/-- Subsampled Markov–i.i.d. coupling inequality: for any finite-state Markov chain with
row-stochastic transition matrix `P` started from a probability distribution `π` and any sample
count `n` and gap `τ`, there exists a probability coupling `Γ` between the `τ`-subsampled path
`(X_0, X_τ, …, X_{(n-1)τ})` and the product law `π^⊗n` whose disagreement probability satisfies
`Γ {(x, y) | x ≠ y} ≤ (n - 1) * mixingDist P π τ`. -/
theorem exists_coupling_subsampled_markov_iid [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (n τ : ℕ) :
    ∃ Γ : Measure ((Fin n → S) × (Fin n → S)),
      IsProbabilityMeasure Γ ∧
      TauCeti.IsCoupling Γ
        ((markovChainLaw hπ_prob.toPMF.toMeasure (markovKernel hP)).map
          (fun ω (j : Fin n) ↦ ω (j.val * τ)))
        (Measure.pi fun _ : Fin n ↦ hπ_prob.toPMF.toMeasure) ∧
      Γ.real {p | p.1 ≠ p.2} ≤ ((n - 1 : ℕ) : ℝ) * mixingDist P π τ := by
  let μSub : Measure (Fin n → S) :=
    (markovChainLaw hπ_prob.toPMF.toMeasure (markovKernel hP)).map
      (fun ω (j : Fin n) ↦ ω (j.val * τ))
  let νIID : Measure (Fin n → S) := Measure.pi fun _ : Fin n ↦ hπ_prob.toPMF.toMeasure
  have hmeas_sub : Measurable (fun (ω : ℕ → S) (j : Fin n) ↦ ω (j.val * τ)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j.val * τ)
  have hProbSub : IsProbabilityMeasure μSub :=
    ⟨by simp [μSub, Measure.map_apply hmeas_sub MeasurableSet.univ]⟩
  let f : ((Fin n → S) × (Fin n → S)) → ℝ := coupledSubsampleVec P π τ n
  have hf_plan : f ∈ TauCeti.RealPlans μSub.toPMF νIID.toPMF := by
    refine ⟨coupledSubsampleVec_nonneg hP hπ_prob τ n, fun x ↦ ?_, fun y ↦ ?_⟩
    · rw [Measure.toPMF_apply]
      cases n with
      | zero =>
        rw [show ({x} : Set (Fin 0 → S)) = Set.univ from by ext z; simp [Subsingleton.elim z x],
          measure_univ, ENNReal.toReal_one]; simp [f, coupledSubsampleVec]
      | succ m =>
        have hsub_eq : μSub = (markovChainLaw hπ_prob.toPMF.toMeasure (markovKernel hP ^ τ)).map
            (fun (y : ℕ → S) (j : Fin (m + 1)) ↦ y j.val) := by
          rw [← markovChainLaw_map_subsample_eq, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
        rw [hsub_eq, markovChainLaw_map_prefix_apply_singleton,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hπ_prob.toPMF_apply]
        simp_rw [markovKernel_pow_apply_singleton hP τ]
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hπ_prob.nonneg _), ENNReal.toReal_prod,
          show (∏ i : Fin m, (ENNReal.ofReal ((P ^ τ) (x i.castSucc) (x i.succ))).toReal) =
            ∏ i : Fin m, (P ^ τ) (x i.castSucc) (x i.succ) from
            prod_congr rfl fun _ _ ↦ ENNReal.toReal_ofReal ((hP.pow τ).nonneg _ _)]
        exact sum_coupledSubsampleVec_snd_succ hP hπ_prob τ m x
    · rw [Measure.toPMF_apply, Measure.pi_singleton, ENNReal.toReal_prod,
        show (∏ j : Fin n, (hπ_prob.toPMF.toMeasure {y j}).toReal) = ∏ j : Fin n, π (y j) from
          prod_congr rfl fun j _ ↦ by
            rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
              hπ_prob.toReal_toPMF_apply]]
      exact sum_coupledSubsampleVec_fst hP hπ_prob τ n y
  let A : TauCeti.TransportMatrix μSub.toPMF νIID.toPMF :=
    TauCeti.TransportMatrix.ofRealFun hf_plan
  let Γ : Measure ((Fin n → S) × (Fin n → S)) := A.toPMF.toMeasure
  refine ⟨Γ, inferInstance, ?_, ?_⟩
  · have hcoup := A.isCoupling_toPMF_toMeasure
    rwa [Measure.toPMF_toMeasure, Measure.toPMF_toMeasure] at hcoup
  · rw [Measure.real_def, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum fun p _ ↦ by
      by_cases hp : p.1 ≠ p.2
      · simp [Set.indicator, hp, A.toPMF_apply, A.apply_ne_top]
      · simp [Set.indicator, hp]]
    have hpt (p : (Fin n → S) × (Fin n → S)) :
        ({q : (Fin n → S) × (Fin n → S) | q.1 ≠ q.2}.indicator A.toPMF p).toReal =
          if p.1 ≠ p.2 then f p else 0 := by
      have hval : (A.toPMF p).toReal = f p := by
        rw [TauCeti.TransportMatrix.toPMF_apply, TauCeti.TransportMatrix.ofRealFun_apply,
          ENNReal.toReal_ofReal (hf_plan.1 p)]
      by_cases hp : p.1 ≠ p.2
      · rw [Set.indicator_of_mem (show p ∈ {q : (Fin n → S) × (Fin n → S) | q.1 ≠ q.2} from hp),
          hval]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hp h).symm
      · rw [Set.indicator_of_notMem (show p ∉ {q : (Fin n → S) × (Fin n → S) | q.1 ≠ q.2} from hp),
          ENNReal.toReal_zero]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hp).symm
    simp_rw [hpt]; rw [Fintype.sum_prod_type]
    exact sum_coupledSubsampleVec_ne_le hP hπ_prob τ n

end FiniteCoupling

end SubsampleCoupling

end Papers.arxiv_2502_04662
