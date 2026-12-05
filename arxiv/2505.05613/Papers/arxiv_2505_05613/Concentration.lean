module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Azize, Yulian Wu, Junya Honda,
   Francesco Orabona, Shinji Ito, Debabrota Basu, "Optimal Regret of Bernoulli Bandits under
   Global Differential Privacy", arXiv:2505.05613 (v1), https://arxiv.org/abs/2505.05613v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05613.TransportDivergence
public import PaperLib.Probability.Concentration.ChernoffKL
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Moments.Basic

/-!
# Concentration Inequalities for Private Bernoulli Sums and Means

Tail bounds for independent Bernoulli sums via binary KL divergence, the asymptotic maximal
Hoeffding inequality for sub-Gaussian partial sums, cumulative Laplace noise tail bounds, finite
and asymptotic concentration inequalities for differentially private Bernoulli sums and means
governed by `privateTransportDiv`, and unit-interval clipping (`arXiv:2505.05613v1`).

## Main declarations
- `Papers.arxiv_2505_05613.measureReal_sum_bernoulli_ge_le`,
  `Papers.arxiv_2505_05613.measureReal_sum_bernoulli_le_le`.
- `Papers.arxiv_2505_05613.tendsto_measureReal_max_sum_div_le_one`,
  `Papers.arxiv_2505_05613.tendsto_measureReal_exists_sum_range_gt_zero`.
- `Papers.arxiv_2505_05613.laplaceTailExponent`,
  `Papers.arxiv_2505_05613.measureReal_sum_laplace_ge_le`,
  `Papers.arxiv_2505_05613.measureReal_sum_pi_laplace_ge_le`.
- `Papers.arxiv_2505_05613.privateSumPrefactorUpper`,
  `Papers.arxiv_2505_05613.privateSumPrefactorLower`,
  `Papers.arxiv_2505_05613.measureReal_privateSum_ge_le_exp_mul`,
  `Papers.arxiv_2505_05613.measureReal_privateSum_le_le_exp_mul`,
  `Papers.arxiv_2505_05613.measureReal_privateSum_ge_le`,
  `Papers.arxiv_2505_05613.measureReal_privateSum_le_le`.
- `Papers.arxiv_2505_05613.exists_privateMean_concentration`,
  `Papers.arxiv_2505_05613.exists_uniform_privateMean_concentration`,
  `Papers.arxiv_2505_05613.exists_stream_privateMean_concentration`.

## Source correspondence
- `appendix/usefull_lemmas.tex`, lines 63–81 (Appendix H, Lemma 32):
  `measureReal_sum_bernoulli_ge_le`, `measureReal_sum_bernoulli_ge_eq_zero`,
  `measureReal_sum_bernoulli_le_le`, `measureReal_sum_bernoulli_le_eq_zero`.
- `appendix/usefull_lemmas.tex`, lines 83–85 (Appendix H, Lemma 33):
  `measureReal_exists_sum_range_gt_le`, `tendsto_measureReal_exists_sum_range_gt_zero`,
  `tendsto_measureReal_max_sum_div_le_one`.
- `appendix/conc_proof.tex`, lines 3–77 (Appendix D, Lemma 18):
  `laplaceTailExponent`, `measureReal_sum_laplace_ge_le`, `measureReal_sum_pi_laplace_ge_le`.
- `appendix/conc_proof.tex`, lines 134–448 (Appendix D, Lemma 19):
  `privateSumPrefactorUpper`, `privateSumPrefactorLower`,
  `measureReal_privateSum_ge_le_exp_mul`, `measureReal_privateSum_le_le_exp_mul`,
  `measureReal_privateSum_ge_le`, `measureReal_privateSum_le_le`.
- `sections/upper_bound.tex`, lines 8–37 & 100 (Section 4, Proposition 7) and
  `appendix/conc_proof.tex`, lines 452–515 (Appendix D, Corollary 20):
  `exists_privateMean_concentration`, `exists_uniform_privateMean_concentration`,
  `exists_stream_privateMean_concentration`, `exists_privateMean_concentration_witness`.

## Formalization Notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2505_05613
open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

/-! ### 1. Binary-KL Chernoff Tail Bounds for Independent Bernoulli Sums -/

private lemma ae_mem_Icc_of_hasLaw_bernoulliMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p : unitInterval} (hX : HasLaw X Ber((1 : ℝ), 0, p) P) :
    ∀ᵐ ω ∂P, X ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  have hpre : {ω | ¬X ω ∈ Set.Icc (0 : ℝ) 1} = X ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hX.aemeasurable isClosed_Icc.measurableSet.compl,
    hX.map_eq]
  exact bernoulliMeasure_apply_of_notMem_of_notMem p isClosed_Icc.measurableSet.compl
    (by simp) (by simp)

/-- Upper-tail binary-KL Chernoff bound for the sum of `n` independent Bernoulli random variables
with success probabilities `p : Fin n → unitInterval` and total mean `μ = ∑ i, (p i : ℝ)`: for
`0 < n`, `0 < μ`, `μ < a`, and `a ≤ n`,
`P.real {ω | a ≤ ∑ i, X i ω} ≤ exp (-n * binaryKLDiv (a / n) (μ / n))`. -/
theorem measureReal_sum_bernoulli_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (hn : 0 < n) {p : Fin n → unitInterval} {X : Fin n → Ω → ℝ} (hIndep : iIndepFun X P)
    (hLaw : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P) {a : ℝ}
    (hμ_pos : 0 < ∑ i : Fin n, (p i : ℝ)) (ha_gt : (∑ i : Fin n, (p i : ℝ)) < a)
    (ha_le : a ≤ (n : ℝ)) :
    P.real {ω | a ≤ ∑ i : Fin n, X i ω} ≤
      Real.exp (-(n : ℝ) * binaryKLDiv (a / (n : ℝ)) ((∑ i : Fin n, (p i : ℝ)) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set μ := ∑ i : Fin n, (p i : ℝ)
  have hmean : ∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, X i ω ∂P ≤
      ((Finset.univ : Finset (Fin n)).card : ℝ) * (μ / (n : ℝ)) := by
    have hcoord : ∀ i : Fin n, ∫ ω, X i ω ∂P = (p i : ℝ) := fun i ↦
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hLaw i)
    simp only [hcoord, Finset.card_univ, Fintype.card_fin]; rw [mul_div_cancel₀ μ hn_pos.ne']
  have hbound := hIndep.measureReal_sum_ge_le_exp_neg_card_mul_binaryKLDiv
    (s := Finset.univ) (p := μ / (n : ℝ)) (q := a / (n : ℝ)) (fun i _ ↦ (hLaw i).aemeasurable)
    (fun i _ ↦ ae_mem_Icc_of_hasLaw_bernoulliMeasure (hLaw i)) (div_pos hμ_pos hn_pos)
    ((div_lt_one hn_pos).mpr (ha_gt.trans_le ha_le)) hmean
    (div_le_div_of_nonneg_right ha_gt.le hn_pos.le) ((div_le_one hn_pos).mpr ha_le)
  simpa only [Finset.card_univ, Fintype.card_fin, div_mul_cancel₀ a hn_pos.ne'] using hbound

/-- Vanishing upper tail above `n` for a sum of `n` Bernoulli random variables (`0 < n < a`). -/
theorem measureReal_sum_bernoulli_ge_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {p : Fin n → unitInterval} {X : Fin n → Ω → ℝ}
    (hLaw : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P) {a : ℝ} (ha : (n : ℝ) < a) :
    P.real {ω | a ≤ ∑ i : Fin n, X i ω} = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h := ProbabilityTheory.measureReal_sum_ge_eq_zero_of_one_lt
    (μ := P) (X := X) (s := (Finset.univ : Finset (Fin n))) (q := a / (n : ℝ))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩ ((one_lt_div hn_pos).mpr ha)
    (fun i _ ↦ (ae_mem_Icc_of_hasLaw_bernoulliMeasure (hLaw i)).mono fun _ hω ↦ hω.2)
  simpa only [Finset.card_univ, Fintype.card_fin, div_mul_cancel₀ a hn_pos.ne'] using h

/-- Lower-tail binary-KL Chernoff bound for the sum of `n` independent Bernoulli random variables
with success probabilities `p : Fin n → unitInterval` and total mean `μ = ∑ i, (p i : ℝ)`: for
`0 < n`, `0 ≤ a`, `a < μ`, and `μ < n`,
`P.real {ω | ∑ i, X i ω ≤ a} ≤ exp (-n * binaryKLDiv (a / n) (μ / n))`. -/
theorem measureReal_sum_bernoulli_le_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (hn : 0 < n) {p : Fin n → unitInterval} {X : Fin n → Ω → ℝ} (hIndep : iIndepFun X P)
    (hLaw : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P) {a : ℝ} (ha_nn : 0 ≤ a)
    (ha_lt : a < ∑ i : Fin n, (p i : ℝ)) (hμ_lt : (∑ i : Fin n, (p i : ℝ)) < (n : ℝ)) :
    P.real {ω | ∑ i : Fin n, X i ω ≤ a} ≤
      Real.exp (-(n : ℝ) * binaryKLDiv (a / (n : ℝ)) ((∑ i : Fin n, (p i : ℝ)) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set μ := ∑ i : Fin n, (p i : ℝ)
  have hmean : ((Finset.univ : Finset (Fin n)).card : ℝ) * (μ / (n : ℝ)) ≤
      ∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, X i ω ∂P := by
    have hcoord : ∀ i : Fin n, ∫ ω, X i ω ∂P = (p i : ℝ) := fun i ↦
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hLaw i)
    simp only [hcoord, Finset.card_univ, Fintype.card_fin]; rw [mul_div_cancel₀ μ hn_pos.ne']
  have hbound := hIndep.measureReal_sum_le_le_exp_neg_card_mul_binaryKLDiv
    (s := Finset.univ) (p := μ / (n : ℝ)) (q := a / (n : ℝ)) (fun i _ ↦ (hLaw i).aemeasurable)
    (fun i _ ↦ ae_mem_Icc_of_hasLaw_bernoulliMeasure (hLaw i))
    (div_pos (ha_nn.trans_lt ha_lt) hn_pos) ((div_lt_one hn_pos).mpr hμ_lt) hmean
    (div_nonneg ha_nn hn_pos.le) (div_le_div_of_nonneg_right ha_lt.le hn_pos.le)
  simpa only [Finset.card_univ, Fintype.card_fin, div_mul_cancel₀ a hn_pos.ne'] using hbound

/-- Vanishing lower tail below `0` for a sum of `n` Bernoulli random variables (`a < 0`). -/
theorem measureReal_sum_bernoulli_le_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {p : Fin n → unitInterval} {X : Fin n → Ω → ℝ}
    (hLaw : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P) {a : ℝ} (ha : a < 0) :
    P.real {ω | ∑ i : Fin n, X i ω ≤ a} = 0 := by
  have hsum_nn : ∀ᵐ ω ∂P, (0 : ℝ) ≤ ∑ i : Fin n, X i ω := by
    filter_upwards [(eventually_all_finset (Finset.univ : Finset (Fin n))).2
      fun i _ ↦ (ae_mem_Icc_of_hasLaw_bernoulliMeasure (hLaw i)).mono fun _ hω ↦ hω.1] with ω hω
    exact Finset.sum_nonneg hω
  have hnull : P {ω | ∑ i : Fin n, X i ω ≤ a} = 0 :=
    measure_mono_null (fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; linarith)
      (ae_iff.1 hsum_nn)
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

/-! ### 2. Asymptotic Maximal Hoeffding Inequality -/

private lemma hasSubgaussianMGF_mono_param {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {c c' : ℝ≥0} (h : HasSubgaussianMGF Y c P) (hle : c ≤ c') :
    HasSubgaussianMGF Y c' P where
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le t := (h.mgf_le t).trans <| by gcongr

/-- Non-asymptotic maximal sub-Gaussian tail bound: for mutually independent random variables
`X : ℕ → Ω → ℝ` with common positive mean `μ > 0` and centered sub-Gaussian parameter `c : ℝ≥0`,
the probability that some partial sum up to `n` exceeds `(1 + ε) * μ * n` is bounded by
`n * exp (-((ε * μ)^2 / (2 * max c 1)) * n)`. -/
theorem measureReal_exists_sum_range_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ : ℝ} {c : ℝ≥0} (hIndep : iIndepFun X P) (hμ : 0 < μ)
    (hMean : ∀ i, ∫ ω, X i ω ∂P = μ)
    (hSubG : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - ∫ ω', X i ω' ∂P) c P)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    P.real {ω | ∃ s ≤ n, (1 + ε) * μ * (n : ℝ) < ∑ i ∈ Finset.range s, X i ω} ≤
      (n : ℝ) * Real.exp (-((ε * μ) ^ 2 / (2 * ((max c 1 : ℝ≥0) : ℝ))) * (n : ℝ)) := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · set c' : ℝ≥0 := max c 1
    have hc'_pos : (0 : ℝ) < (c' : ℝ) := zero_lt_one.trans_le (by exact_mod_cast le_max_right c 1)
    let Y : ℕ → Ω → ℝ := fun i ω ↦ X i ω - μ
    have hY_indep : iIndepFun Y P :=
      hIndep.comp (fun _ x ↦ x - μ) (fun _ ↦ measurable_id.sub measurable_const)
    have hY_subG : ∀ i, HasSubgaussianMGF (Y i) c' P := fun i ↦ by
      have h1 := hSubG i; simp_rw [hMean i] at h1
      exact hasSubgaussianMGF_mono_param h1 (le_max_left c 1)
    have hsub : {ω | ∃ s ≤ n, (1 + ε) * μ * (n : ℝ) < ∑ i ∈ Finset.range s, X i ω} ⊆
        ⋃ s ∈ Finset.Icc 1 n, {ω | ε * μ * (n : ℝ) ≤ ∑ i ∈ Finset.range s, Y i ω} := by
      rintro ω ⟨s, hs_le, hlt⟩
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · simp only [Finset.range_zero, Finset.sum_empty] at hlt
        linarith [mul_pos (mul_pos (by linarith : 0 < 1 + ε) hμ) (Nat.cast_pos.mpr hn)]
      · refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hs_pos, hs_le⟩) ?_
        simp only [Set.mem_ofPred_eq, Y, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        have hsn : (s : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hs_le; nlinarith
    have hterm : ∀ s ∈ Finset.Icc 1 n,
        P.real {ω | ε * μ * (n : ℝ) ≤ ∑ i ∈ Finset.range s, Y i ω} ≤
          Real.exp (-((ε * μ) ^ 2 / (2 * (c' : ℝ))) * (n : ℝ)) := fun s hs ↦ by
      obtain ⟨hs1, hsn⟩ := Finset.mem_Icc.mp hs
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hs_le_n : (s : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hsn
      refine (HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hY_indep (c := c') (n := s)
        (fun i _ ↦ hY_subG i) (mul_nonneg (mul_nonneg hε.le hμ.le) hn_pos.le)).trans
        (Real.exp_le_exp.mpr ?_)
      have hdiv : (ε * μ * (n : ℝ)) ^ 2 / (2 * (n : ℝ) * (c' : ℝ)) ≤
          (ε * μ * (n : ℝ)) ^ 2 / (2 * (s : ℝ) * (c' : ℝ)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
      have heq : (ε * μ * (n : ℝ)) ^ 2 / (2 * (n : ℝ) * (c' : ℝ)) =
          ((ε * μ) ^ 2 / (2 * (c' : ℝ))) * (n : ℝ) := by field_simp [hn_pos.ne', hc'_pos.ne']
      linarith [neg_div (2 * (s : ℝ) * (c' : ℝ)) ((ε * μ * (n : ℝ)) ^ 2)]
    calc
      P.real {ω | ∃ s ≤ n, (1 + ε) * μ * (n : ℝ) < ∑ i ∈ Finset.range s, X i ω}
        ≤ P.real (⋃ s ∈ Finset.Icc 1 n, {ω | ε * μ * (n : ℝ) ≤ ∑ i ∈ Finset.range s, Y i ω}) :=
          measureReal_mono hsub (measure_ne_top P _)
      _ ≤ ∑ s ∈ Finset.Icc 1 n, P.real {ω | ε * μ * (n : ℝ) ≤ ∑ i ∈ Finset.range s, Y i ω} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _s ∈ Finset.Icc 1 n, Real.exp (-((ε * μ) ^ 2 / (2 * (c' : ℝ))) * (n : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (n : ℝ) * Real.exp (-((ε * μ) ^ 2 / (2 * (c' : ℝ))) * (n : ℝ)) := by simp [Nat.card_Icc]

/-- Vanishing upper-tail form of the asymptotic maximal Hoeffding inequality: for mutually
independent random variables `X : ℕ → Ω → ℝ` with positive mean `μ > 0` and centered sub-Gaussian
parameter `c : ℝ≥0`, `P.real {ω | ∃ s ≤ n, (1 + ε) * μ * n < ∑ i < s, X i ω} → 0` as `n → ∞`. -/
theorem tendsto_measureReal_exists_sum_range_gt_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ : ℝ} {c : ℝ≥0} (hIndep : iIndepFun X P) (hμ : 0 < μ)
    (hMean : ∀ i, ∫ ω, X i ω ∂P = μ)
    (hSubG : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - ∫ ω', X i ω' ∂P) c P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ∃ s ≤ n, (1 + ε) * μ * (n : ℝ) < ∑ i ∈ Finset.range s, X i ω})
      atTop (𝓝 0) := by
  set c' : ℝ≥0 := max c 1
  have hc'_pos : (0 : ℝ) < (c' : ℝ) := zero_lt_one.trans_le (by exact_mod_cast le_max_right c 1)
  set K : ℝ := (ε * μ) ^ 2 / (2 * (c' : ℝ))
  have hK : 0 < K := div_pos (sq_pos_of_pos (mul_pos hε hμ)) (mul_pos two_pos hc'_pos)
  have hmul := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop' hK)).const_mul K⁻¹
  rw [mul_zero] at hmul
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-K * (n : ℝ))) atTop (𝓝 0) :=
    hmul.congr fun n ↦ by
      dsimp only [Function.comp_def]
      rw [pow_one, ← mul_assoc, inv_mul_cancel_left₀ hK.ne', neg_mul]
  exact squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ measureReal_exists_sum_range_gt_le hIndep hμ hMean hSubG hε n) hlim

/-- Asymptotic maximal Hoeffding inequality: for mutually independent random variables
`X : ℕ → Ω → ℝ` with positive mean `μ > 0` and centered sub-Gaussian parameter `c : ℝ≥0`, for
every `ε > 0`,
`P.real {ω | (max_{s ≤ n} ∑_{i < s} X i ω) / n ≤ (1 + ε) * μ} → 1` as `n → ∞`. -/
theorem tendsto_measureReal_max_sum_div_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ : ℝ} {c : ℝ≥0} (hIndep : iIndepFun X P) (hμ : 0 < μ)
    (hMean : ∀ i, ∫ ω, X i ω ∂P = μ)
    (hSubG : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - ∫ ω', X i ω' ∂P) c P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      P.real {ω | ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun s ↦ ∑ i ∈ Finset.range s, X i ω)) / (n : ℝ) ≤ (1 + ε) * μ}) atTop (𝓝 1) := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hX_meas : ∀ i : ℕ, AEMeasurable (X i) P := fun i ↦ by
    simpa only [sub_add_cancel] using (hSubG i).aemeasurable.add_const (∫ ω', X i ω' ∂P)
  have hmax_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun s ↦ ∑ i ∈ Finset.range s, X i ω)) P := fun n ↦ by
    induction n with
    | zero =>
      have h0 : (fun ω : Ω ↦ (Finset.range 1).sup' Finset.nonempty_range_add_one
          (fun s ↦ ∑ i ∈ Finset.range s, X i ω)) = fun _ ↦ 0 := by ext ω; simp
      rw [h0]; exact aemeasurable_const
    | succ k ih =>
      have hsum : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range (k + 1), X i ω) P :=
        Finset.aemeasurable_fun_sum _ fun i _ ↦ hX_meas i
      have hsup_eq : (fun ω ↦ (Finset.range (k + 2)).sup' Finset.nonempty_range_add_one
          (fun s ↦ ∑ i ∈ Finset.range s, X i ω)) =
          fun ω ↦ max ((Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
            (fun s ↦ ∑ i ∈ Finset.range s, X i ω))
            (∑ i ∈ Finset.range (k + 1), X i ω) := by
        ext ω; apply le_antisymm
        · refine Finset.sup'_le _ _ fun s hs ↦ ?_
          rcases Nat.of_le_succ (Finset.mem_range_succ_iff.mp hs) with hsk | rfl
          · exact le_max_of_le_left
              (Finset.le_sup' (fun m ↦ ∑ i ∈ Finset.range m, X i ω)
                (Finset.mem_range_succ_iff.mpr hsk))
          · exact le_max_right _ _
        · exact max_le
            (Finset.sup'_le _ _ fun s hs ↦
              Finset.le_sup' (fun m ↦ ∑ i ∈ Finset.range m, X i ω)
                (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hs))))
            (Finset.le_sup' (fun m ↦ ∑ i ∈ Finset.range m, X i ω)
              (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1))))
      rw [hsup_eq]; exact ih.sup hsum
  have h_one_sub : Tendsto (fun n : ℕ ↦ 1 -
      P.real {ω | ∃ s ≤ n, (1 + ε) * μ * (n : ℝ) < ∑ i ∈ Finset.range s, X i ω}) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_measureReal_exists_sum_range_gt_zero hIndep hμ hMean hSubG hε)
  refine h_one_sub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set A : Set Ω := {ω | ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
    (fun s ↦ ∑ i ∈ Finset.range s, X i ω)) / (n : ℝ) ≤ (1 + ε) * μ}
  have hA_null : NullMeasurableSet A P :=
    nullMeasurableSet_le ((hmax_meas n).div_const (n : ℝ)) aemeasurable_const
  have hA_compl : Aᶜ = {ω | ∃ s ≤ n, (1 + ε) * μ * (n : ℝ) < ∑ i ∈ Finset.range s, X i ω} := by
    ext ω; simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, lt_div_iff₀ hn_pos,
      Finset.lt_sup'_iff, Finset.mem_range_succ_iff]
  rw [← hA_compl, probReal_compl_eq_one_sub₀ hA_null, sub_sub_cancel]

/-! ### 3. Tail Bound of Cumulative Laplacian Noise -/

/-- Cumulative Laplace upper-tail exponent
$f_{\epsilon, m}(z) = \epsilon z - 1 - m \log (1 + m \epsilon z)$. -/
noncomputable def laplaceTailExponent (ε : ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  ε * z - 1 - (m : ℝ) * Real.log (1 + (m : ℝ) * ε * z)
/-- Definitional unfolding of `laplaceTailExponent`. -/
theorem laplaceTailExponent_def (ε : ℝ) (m : ℕ) (z : ℝ) :
    laplaceTailExponent ε m z = ε * z - 1 - (m : ℝ) * Real.log (1 + (m : ℝ) * ε * z) := rfl

private lemma mgf_of_hasLaw_laplaceMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {ε t : ℝ} (hε : 0 < ε)
    (hLaw : HasLaw Y (TauCeti.Probability.laplaceMeasure 0 (1 / ε)) P)
    (ht : t ∈ Set.Ioo (-ε) ε) :
    Integrable (fun ω ↦ Real.exp (t * Y ω)) P ∧
      mgf Y P t = 1 / (1 - (1 / ε) ^ 2 * t ^ 2) := by
  have hb : 0 < 1 / ε := one_div_pos.mpr hε
  have ht' : t ∈ Set.Ioo (-(1 / ε)⁻¹) (1 / ε)⁻¹ := by rwa [one_div, inv_inv]
  refine ⟨hLaw.integrable_fun_comp
      ((TauCeti.Probability.integrable_exp_mul_laplaceMeasure_iff hb 0 t).mpr ht'), ?_⟩
  rw [← mgf_id_map hLaw.aemeasurable, hLaw.map_eq,
    TauCeti.Probability.mgf_id_laplaceMeasure 0 ht']
  simp

/-- Upper-tail concentration bound for a sum of `m` mutually independent `Lap(0, 1 / ε)` random
variables: for `0 < ε` and `0 < z`,
`P.real {ω | z ≤ ∑ j : Fin m, Y j ω} ≤ exp (-laplaceTailExponent ε m z)`. -/
theorem measureReal_sum_laplace_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {ε z : ℝ} (hε : 0 < ε) (hz : 0 < z) {Y : Fin m → Ω → ℝ} (hIndep : iIndepFun Y P)
    (hLaw : ∀ j, HasLaw (Y j) (TauCeti.Probability.laplaceMeasure 0 (1 / ε)) P) :
    P.real {ω | z ≤ ∑ j : Fin m, Y j ω} ≤ Real.exp (-laplaceTailExponent ε m z) := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hempty : {ω : Ω | z ≤ ∑ j : Fin 0, Y j ω} = ∅ := by ext ω; simp [hz.not_ge]
    rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
  · have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans_le hm_ge1
    by_cases hsmall : (m : ℝ) * ε * z ≤ 1
    · have hez_pos : 0 < ε * z := mul_pos hε hz
      have hlog_nn : 0 ≤ Real.log (1 + (m : ℝ) * ε * z) :=
        Real.log_nonneg (by linarith [mul_pos hm_pos hez_pos])
      exact measureReal_le_one.trans (Real.one_le_exp (by rw [laplaceTailExponent_def]; nlinarith))
    · push Not at hsmall
      set M : ℝ := (m : ℝ) * ε * z
      have hM_pos : 0 < M := zero_lt_one.trans hsmall
      set c : ℝ := 1 / M
      have hc_pos : 0 < c := one_div_pos.mpr hM_pos
      have hc_lt1 : c < 1 := (div_lt_one hM_pos).mpr hsmall
      have h1mc_pos : 0 < 1 - c := sub_pos.mpr hc_lt1
      have hsqrt_pos : 0 < Real.sqrt (1 - c) := Real.sqrt_pos.mpr h1mc_pos
      have hsqrt_lt1 : Real.sqrt (1 - c) < 1 :=
        (Real.sqrt_lt' one_pos).mpr (by norm_num; linarith)
      set t : ℝ := ε * Real.sqrt (1 - c)
      have ht_nn : 0 ≤ t := (mul_pos hε hsqrt_pos).le
      have ht_mem : t ∈ Set.Ioo (-ε) ε := ⟨by linarith [mul_pos hε hsqrt_pos], by nlinarith⟩
      have hY_mgf : ∀ j : Fin m, Integrable (fun ω ↦ Real.exp (t * Y j ω)) P ∧
          mgf (Y j) P t = M := fun j ↦ by
        obtain ⟨hint, hmgf⟩ := mgf_of_hasLaw_laplaceMeasure hε (hLaw j) ht_mem
        refine ⟨hint, hmgf.trans ?_⟩
        have hsq : (1 / ε) ^ 2 * t ^ 2 = 1 - c := by
          dsimp only [t]
          rw [show (1 / ε) ^ 2 * (ε * Real.sqrt (1 - c)) ^ 2 = (Real.sqrt (1 - c)) ^ 2 by
            field_simp [hε.ne'], Real.sq_sqrt h1mc_pos.le]
        rw [hsq, sub_sub_cancel, show 1 / c = M by dsimp only [c]; rw [one_div_one_div]]
      have hint_sum := hIndep.integrable_exp_mul_sum_of_aemeasurable (s := Finset.univ)
        (fun j _ ↦ (hLaw j).aemeasurable) (fun j _ ↦ (hY_mgf j).1)
      have hmgf_sum : mgf (fun ω ↦ ∑ j : Fin m, Y j ω) P t = M ^ m := by
        rw [hIndep.mgf_sum_of_aemeasurable (s := Finset.univ) (fun j _ ↦ (hLaw j).aemeasurable)]
        simp [fun j ↦ (hY_mgf j).2]
      have h1mc_le_sqrt : 1 - c ≤ Real.sqrt (1 - c) := by
        calc 1 - c = Real.sqrt (1 - c) * Real.sqrt (1 - c) := (Real.mul_self_sqrt h1mc_pos.le).symm
          _ ≤ 1 * Real.sqrt (1 - c) := mul_le_mul_of_nonneg_right hsqrt_lt1.le hsqrt_pos.le
          _ = Real.sqrt (1 - c) := one_mul _
      have htz : ε * z - 1 ≤ t * z := by
        have h1 : ε * z * (1 - c) ≤ t * z := by dsimp only [t]; nlinarith [mul_pos hε hz]
        have h2 : ε * z * c = 1 / (m : ℝ) := by
          dsimp only [c, M]; field_simp [hm_pos.ne', hε.ne', hz.ne']
        linarith [div_le_one_of_le₀ hm_ge1 hm_pos.le]
      have hpow_le : M ^ m ≤ Real.exp ((m : ℝ) * Real.log (1 + M)) := by
        calc M ^ m ≤ (1 + M) ^ m := pow_le_pow_left₀ hM_pos.le (by linarith) m
          _ = (Real.exp (Real.log (1 + M))) ^ m := by rw [Real.exp_log (by linarith)]
          _ = Real.exp ((m : ℝ) * Real.log (1 + M)) := (Real.exp_nat_mul _ m).symm
      calc
        P.real {ω | z ≤ ∑ j : Fin m, Y j ω}
          ≤ Real.exp (-t * z) * mgf (fun ω ↦ ∑ j : Fin m, Y j ω) P t :=
            measure_ge_le_exp_mul_mgf z ht_nn hint_sum
        _ = Real.exp (-t * z) * M ^ m := by rw [hmgf_sum]
        _ ≤ Real.exp (1 - ε * z) * Real.exp ((m : ℝ) * Real.log (1 + M)) :=
            mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hpow_le
              (pow_nonneg hM_pos.le m) (Real.exp_pos _).le
        _ = Real.exp (-laplaceTailExponent ε m z) := by
            rw [← Real.exp_add, laplaceTailExponent_def]; congr 1; dsimp only [M]; ring

/-- Canonical product-measure specialization of the cumulative Laplace tail bound on
`Measure.pi (fun _ : Fin m ↦ TauCeti.Probability.laplaceMeasure 0 (1 / ε))`. -/
theorem measureReal_sum_pi_laplace_ge_le {m : ℕ} {ε z : ℝ} (hε : 0 < ε) (hz : 0 < z) :
    (Measure.pi (fun _ : Fin m ↦ TauCeti.Probability.laplaceMeasure 0 (1 / ε))).real
      {ω : Fin m → ℝ | z ≤ ∑ j : Fin m, ω j} ≤ Real.exp (-laplaceTailExponent ε m z) := by
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 (1 / ε)) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (one_div_pos.mpr hε) 0
  exact measureReal_sum_laplace_ge_le hε hz
    (iIndepFun_pi (fun _ ↦ aemeasurable_id))
    fun j ↦ (measurePreserving_eval
      (fun _ : Fin m ↦ TauCeti.Probability.laplaceMeasure 0 (1 / ε)) j).hasLaw

/-! ### 4. Concentration Bounds for Private Sums and Sample Means -/

/-- Exact linear continuation `privateTransportDiv ε u μ = privateTransportDiv ε 1 μ + ε * (u - 1)`
above `1` for `0 ≤ ε`, `μ ∈ Set.Icc 0 1`, and `1 ≤ u`. -/
theorem privateTransportDiv_of_one_le {ε u μ : ℝ} (hε : 0 ≤ ε) (hμ : μ ∈ Set.Icc 0 1)
    (hu : 1 ≤ u) :
    privateTransportDiv ε u μ = privateTransportDiv ε 1 μ + ε * (u - 1) := by
  by_cases hμ0 : μ = 0
  · subst hμ0; rw [privateTransportDiv_zero_right hε u, privateTransportDiv_zero_right hε 1,
      abs_of_nonneg (zero_le_one.trans hu), abs_one]; ring
  · by_cases hμ1 : μ = 1
    · subst hμ1
      rw [privateTransportDiv_one_right hε u, privateTransportDiv_self ⟨zero_le_one, le_rfl⟩,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu), zero_add]
    · have hμ_Ioo : μ ∈ Set.Ioo 0 1 :=
        ⟨lt_of_le_of_ne hμ.1 (Ne.symm hμ0), lt_of_le_of_ne hμ.2 hμ1⟩
      have h_ub : privateTransportDiv ε u μ ≤ privateTransportDiv ε 1 μ + ε * (u - 1) := by
        obtain ⟨z₀, hz₀, hmin⟩ := exists_eq_privateTransportDiv hε ⟨zero_le_one, le_rfl⟩ hμ_Ioo
        rw [min_eq_right hμ.2, max_eq_left hμ.2] at hz₀
        have hz₀_u : z₀ ∈ Set.Icc (min u μ) (max u μ) := by
          rw [min_eq_right (hμ.2.trans hu), max_eq_left (hμ.2.trans hu)]
          exact ⟨hz₀.1, hz₀.2.trans hu⟩
        have hle := privateTransportDiv_le_of_mem hε ⟨hμ.1.trans hz₀.1, hz₀.2⟩ hμ_Ioo hz₀_u
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hz₀.2.trans hu))] at hle
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hz₀.2)] at hmin; linarith
      have h_lb : ENNReal.ofReal (privateTransportDiv ε 1 μ + ε * (u - 1)) ≤
          ENNReal.ofReal (privateTransportDiv ε u μ) := by
        rw [ofReal_privateTransportDiv ε u hμ, min_eq_right (hμ.2.trans hu),
          max_eq_left (hμ.2.trans hu)]
        refine le_iInf₂ fun z hz ↦ ?_
        by_cases hz1 : z ≤ 1
        · have hz01 : z ∈ Set.Icc 0 1 := ⟨hμ.1.trans hz.1, hz1⟩
          have hz_mem1 : z ∈ Set.Icc (min 1 μ) (max 1 μ) := by
            rw [min_eq_right hμ.2, max_eq_left hμ.2]; exact ⟨hz.1, hz1⟩
          have h1 := privateTransportDiv_le_of_mem hε hz01 hμ_Ioo hz_mem1
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hz1)] at h1
          rw [bernoulliKL_of_mem_Ioo hz01 hμ_Ioo,
            ← ENNReal.ofReal_add (mul_nonneg hε (abs_nonneg (z - u)))
              (binaryKLDiv_nonneg hz01 hμ_Ioo),
            abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hz1.trans hu))]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · push Not at hz1
          have hnot : z ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ hz1.not_ge h.2
          simp [bernoulliKL_def, hnot]
      have h_nn : 0 ≤ privateTransportDiv ε 1 μ + ε * (u - 1) :=
        add_nonneg (privateTransportDiv_nonneg ε 1 μ) (mul_nonneg hε (sub_nonneg.mpr hu))
      exact le_antisymm h_ub (by
        simpa only [ENNReal.toReal_ofReal h_nn,
          ENNReal.toReal_ofReal (privateTransportDiv_nonneg ε u μ)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top h_lb)

private noncomputable def optimalUpperTilt (ε : ℝ) (p : unitInterval) (u : ℝ) : ℝ :=
  if p = 0 then ε
  else if p = 1 then (if u ≤ 1 then 0 else ε)
  else Real.log (min (highPrivacyThreshold (p : ℝ) ε) u * (1 - (p : ℝ)) /
    ((p : ℝ) * (1 - min (highPrivacyThreshold (p : ℝ) ε) u)))

private lemma mgf_tilt_unified_of_ge {ε u : ℝ} (hε : 0 ≤ ε) {p : unitInterval} (hu : (p : ℝ) ≤ u) :
    optimalUpperTilt ε p u ∈ Set.Icc 0 ε ∧
      (optimalUpperTilt ε p u * u -
        Real.log (1 - (p : ℝ) + (p : ℝ) * Real.exp (optimalUpperTilt ε p u)) =
          privateTransportDiv ε u (p : ℝ)) ∧
      ∀ {t : ℝ}, 0 ≤ t → t ≤ optimalUpperTilt ε p u →
        privateTransportDiv ε u (p : ℝ) - (u - (p : ℝ)) * (ε - t) ≤
          t * u - Real.log (1 - (p : ℝ) + (p : ℝ) * Real.exp t) := by
  by_cases hp0 : p = 0
  · subst hp0
    have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    simp only [optimalUpperTilt, ↓reduceIte, h0] at hu ⊢
    rw [privateTransportDiv_zero_right hε u, abs_of_nonneg hu]
    refine ⟨⟨hε, le_rfl⟩, by simp, fun {t} _ _ ↦ ?_⟩
    simp only [sub_zero, zero_mul, add_zero, Real.log_one]; linarith
  · by_cases hp1 : p = 1
    · subst hp1
      have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
      simp only [optimalUpperTilt, hp0, ↓reduceIte, h1] at hu ⊢
      by_cases hu1 : u ≤ 1
      · obtain rfl : u = 1 := le_antisymm hu1 hu
        simp only [le_rfl, ↓reduceIte, privateTransportDiv_self ⟨zero_le_one, le_rfl⟩]
        refine ⟨⟨le_rfl, hε⟩, by simp, fun {t} ht0 ht_le ↦ ?_⟩
        obtain rfl : t = 0 := le_antisymm ht_le ht0; simp
      · simp only [hu1, ↓reduceIte]
        push Not at hu1
        rw [privateTransportDiv_one_right hε u, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu1.le)]
        refine ⟨⟨hε, le_rfl⟩, by simp [Real.log_exp]; ring, fun {t} _ _ ↦ ?_⟩
        simp only [sub_self, zero_add, one_mul, Real.log_exp]; linarith
    · have hp0_val : (p : ℝ) ≠ 0 := fun h ↦ hp0 (Subtype.ext h)
      have hp1_val : (p : ℝ) ≠ 1 := fun h ↦ hp1 (Subtype.ext h)
      have hμ_Ioo : (p : ℝ) ∈ Set.Ioo 0 1 :=
        ⟨lt_of_le_of_ne p.2.1 (Ne.symm hp0_val), lt_of_le_of_ne p.2.2 hp1_val⟩
      set μ : ℝ := (p : ℝ)
      set zStar := min (highPrivacyThreshold μ ε) u
      set tStar := Real.log (zStar * (1 - μ) / (μ * (1 - zStar)))
      simp only [optimalUpperTilt, hp0, hp1, ↓reduceIte]
      change tStar ∈ Set.Icc 0 ε ∧
        (tStar * u - Real.log (1 - μ + μ * Real.exp tStar) = privateTransportDiv ε u μ) ∧
        ∀ {t : ℝ}, 0 ≤ t → t ≤ tStar →
          privateTransportDiv ε u μ - (u - μ) * (ε - t) ≤
            t * u - Real.log (1 - μ + μ * Real.exp t)
      have h_opt_all : tStar ∈ Set.Icc 0 ε ∧
          tStar * u - Real.log (1 - μ + μ * Real.exp tStar) = privateTransportDiv ε u μ := by
        by_cases hu1 : u ≤ 1
        · obtain ⟨_, ht_mem, h_opt⟩ := mgf_tilt_eq_privateTransportDiv_of_ge hε hμ_Ioo ⟨hu, hu1⟩
          exact ⟨ht_mem, h_opt⟩
        · push Not at hu1
          have hz₁_mem := highPrivacyThreshold_mem_Ioo hμ_Ioo ε
          have htStar_eq : tStar = ε := by
            dsimp only [tStar, zStar]
            rw [min_eq_left (hz₁_mem.2.le.trans hu1.le), log_highPrivacyThreshold_ratio hμ_Ioo ε]
          obtain ⟨_, _, h1_opt⟩ :=
            mgf_tilt_eq_privateTransportDiv_of_ge hε hμ_Ioo ⟨hμ_Ioo.2.le, le_rfl⟩
          rw [min_eq_left hz₁_mem.2.le, log_highPrivacyThreshold_ratio hμ_Ioo ε] at h1_opt
          refine ⟨⟨by linarith, by linarith⟩, ?_⟩
          rw [htStar_eq, privateTransportDiv_of_one_le hε ⟨p.2.1, p.2.2⟩ hu1.le, ← h1_opt]; ring
      refine ⟨h_opt_all.1, h_opt_all.2, fun {t} ht0 ht_le ↦ ?_⟩
      have hkl_nn := binaryKLDiv_nonneg
        ⟨(highPrivacyThreshold_pos hμ_Ioo t).le, (highPrivacyThreshold_lt_one hμ_Ioo t).le⟩
        (highPrivacyThreshold_mem_Ioo hμ_Ioo tStar)
      have h_log_ge : (tStar - t) * μ ≤
          Real.log (1 - μ + μ * Real.exp tStar) - Real.log (1 - μ + μ * Real.exp t) := by
        rw [log_mgf_sub_eq_highPrivacyThreshold hμ_Ioo t tStar]
        linarith [mul_le_mul_of_nonneg_left
          (self_le_highPrivacyThreshold ⟨p.2.1, p.2.2⟩ ht0) (sub_nonneg.mpr ht_le)]
      have h_step : (tStar - t) * (u - μ) ≤ (u - μ) * (ε - t) := by
        rw [mul_comm (tStar - t) (u - μ)]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right h_opt_all.1.2 t) (sub_nonneg.mpr hu)
      linarith [h_opt_all.2]

private lemma hasLaw_one_sub_bernoulliMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {p : unitInterval} (hX : HasLaw X Ber((1 : ℝ), 0, p) P) :
    HasLaw (fun ω ↦ 1 - X ω) Ber((1 : ℝ), 0, σ p) P where
  aemeasurable := aemeasurable_const.sub hX.aemeasurable
  map_eq := by
    have hf : Measurable (fun x : ℝ ↦ 1 - x) := by fun_prop
    have hcomp : (fun ω ↦ 1 - X ω) = (fun x : ℝ ↦ 1 - x) ∘ X := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hX.aemeasurable, hX.map_eq,
      map_bernoulliMeasure]
    simp [bernoulliMeasure_def, add_comm]

private lemma laplaceMeasure_zero_map_neg (b : ℝ) :
    (TauCeti.Probability.laplaceMeasure 0 b).map (fun x : ℝ ↦ -x) =
      TauCeti.Probability.laplaceMeasure 0 b := by
  by_cases hb : 0 < b
  · rw [TauCeti.Probability.laplaceMeasure_eq_withDensity]
    have h := MeasurableEquiv.map_withDensity (MeasurableEquiv.neg ℝ) (volume : Measure ℝ)
      (TauCeti.Probability.laplacePDF 0 b)
    have hvol : (volume : Measure ℝ).map (MeasurableEquiv.neg ℝ) = volume :=
      Measure.map_neg_eq_self (volume : Measure ℝ)
    rw [hvol] at h
    refine (show (volume.withDensity (TauCeti.Probability.laplacePDF 0 b)).map
        (MeasurableEquiv.neg ℝ) = _ from h).trans ?_
    congr 1; ext x; simp [TauCeti.Probability.laplacePDF_of_pos hb]
  · simp [TauCeti.Probability.laplaceMeasure_of_nonpos (not_lt.mp hb)]

private lemma hasLaw_neg_laplaceMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {b : ℝ} (hY : HasLaw Y (TauCeti.Probability.laplaceMeasure 0 b) P) :
    HasLaw (fun ω ↦ -Y ω) (TauCeti.Probability.laplaceMeasure 0 b) P where
  aemeasurable := hY.aemeasurable.neg
  map_eq := by
    have hcomp : (fun ω ↦ -Y ω) = (fun x : ℝ ↦ -x) ∘ Y := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hY.aemeasurable,
      hY.map_eq, laplaceMeasure_zero_map_neg]

private lemma iIndepFun_one_sub_neg_sumElim {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} {X : Fin n → Ω → ℝ} {Y : Fin m → Ω → ℝ} (hIndep : iIndepFun (Sum.elim X Y) P) :
    iIndepFun (Sum.elim (fun i ω ↦ 1 - X i ω) (fun j ω ↦ -Y j ω)) P := by
  have heq : Sum.elim (fun i ω ↦ 1 - X i ω) (fun j ω ↦ -Y j ω) = fun k ω ↦
      (Sum.elim (fun _ : Fin n ↦ fun r : ℝ ↦ 1 - r)
        (fun _ : Fin m ↦ fun r : ℝ ↦ -r) k) (Sum.elim X Y k ω) := by ext (i | j) ω <;> rfl
  rw [heq]; refine hIndep.comp _ ?_
  rintro (i | j) <;> [exact measurable_const.sub measurable_id; exact measurable_neg]

private lemma mgf_privateSum_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m : ℕ}
    {ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Set.Ioo (-ε) ε) {p : unitInterval}
    {X : Fin n → Ω → ℝ} {Y : Fin m → Ω → ℝ} (hIndep : iIndepFun (Sum.elim X Y) P)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p) P)
    (hY : ∀ j, HasLaw (Y j) (TauCeti.Probability.laplaceMeasure 0 (1 / ε)) P) :
    Integrable (fun ω ↦ Real.exp (t * (∑ i : Fin n, X i ω + ∑ j : Fin m, Y j ω))) P ∧
      mgf (fun ω ↦ ∑ i : Fin n, X i ω + ∑ j : Fin m, Y j ω) P t =
        (1 - (p : ℝ) + (p : ℝ) * Real.exp t) ^ n * (1 / (1 - (1 / ε) ^ 2 * t ^ 2)) ^ m := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hMeas : ∀ k ∈ (Finset.univ : Finset (Fin n ⊕ Fin m)),
      AEMeasurable (Sum.elim X Y k) P := by
    rintro (i | j) _ <;> [exact (hX i).aemeasurable; exact (hY j).aemeasurable]
  have hX_mgf : ∀ i : Fin n, Integrable (fun ω ↦ Real.exp (t * X i ω)) P ∧
      mgf (X i) P t = 1 - (p : ℝ) + (p : ℝ) * Real.exp t := fun i ↦
    ⟨(hX i).integrable_fun_comp (integrable_bernoulliMeasure (1 : ℝ) 0 p fun x ↦ Real.exp (t * x)),
      by rw [← mgf_id_map (hX i).aemeasurable, (hX i).map_eq,
        TauCeti.Probability.mgf_id_bernoulliMeasure]⟩
  have hY_mgf := fun j ↦ mgf_of_hasLaw_laplaceMeasure hε (hY j) ht
  have hInt_all : ∀ k ∈ (Finset.univ : Finset (Fin n ⊕ Fin m)),
      Integrable (fun ω ↦ Real.exp (t * Sum.elim X Y k ω)) P := by
    rintro (i | j) _ <;> [exact (hX_mgf i).1; exact (hY_mgf j).1]
  have hsum_eq : (fun ω ↦ ∑ k ∈ (Finset.univ : Finset (Fin n ⊕ Fin m)), Sum.elim X Y k ω) =
      fun ω ↦ ∑ i : Fin n, X i ω + ∑ j : Fin m, Y j ω := by
    ext ω; exact Fintype.sum_sum_type _
  have hint_tot := hIndep.integrable_exp_mul_sum_of_aemeasurable (t := t) hMeas hInt_all
  have hint_eq : (fun ω ↦ Real.exp (t * ∑ k ∈ (Finset.univ : Finset (Fin n ⊕ Fin m)),
      Sum.elim X Y k ω)) = fun ω ↦ Real.exp (t * (∑ i : Fin n, X i ω + ∑ j : Fin m, Y j ω)) := by
    ext ω; exact congrArg (fun s ↦ Real.exp (t * s)) (congrFun hsum_eq ω)
  rw [hint_eq] at hint_tot
  have hmgf_tot := hIndep.mgf_sum_of_aemeasurable (t := t) hMeas
  rw [hsum_eq, Fintype.prod_sum_type] at hmgf_tot
  simp only [Sum.elim_inl, Sum.elim_inr, fun i ↦ (hX_mgf i).2, fun j ↦ (hY_mgf j).2,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hmgf_tot
  exact ⟨hint_tot, hmgf_tot⟩

private lemma bernoulli_mgf_pos (p : unitInterval) (t : ℝ) :
    0 < 1 - (p : ℝ) + (p : ℝ) * Real.exp t := by
  rcases eq_or_lt_of_le p.2.1 with hp0 | hp_pos
  · simp [← hp0]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr p.2.2) (mul_pos hp_pos (Real.exp_pos t))

/-- Non-asymptotic upper-tail MGF concentration bound for the private sample mean at tilt slack
`δ ∈ Set.Ioo 0 1`, valid for all `p : unitInterval` (including `0` and `1`) and
`x ∈ Set.Icc (p : ℝ) 1`. -/
theorem measureReal_privateMean_ge_le_of_delta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} (hn : 0 < n) {ε δ x : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo 0 1)
    {p : unitInterval} (hx : x ∈ Set.Icc (p : ℝ) 1) {X : Fin n → Ω → ℝ} {Y : Fin m → Ω → ℝ}
    (hIndep : iIndepFun (Sum.elim X Y) P) (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p) P)
    (hY : ∀ j, HasLaw (Y j) (TauCeti.Probability.laplaceMeasure 0 (1 / ε)) P) :
    P.real {ω | x ≤ (∑ i : Fin n, X i ω + ∑ j : Fin m, Y j ω) / (n : ℝ)} ≤
      (1 / (1 - (1 - δ) ^ 2)) ^ m *
        Real.exp (-(n : ℝ) * (privateTransportDiv ε x (p : ℝ) - δ * ε)) := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set μ : ℝ := (p : ℝ)
  have h1m_sq_pos : 0 < 1 - (1 - δ) ^ 2 := by nlinarith [hδ.1, hδ.2]
  have hset : {ω | x ≤ (∑ i : Fin n, X i ω + ∑ j : Fin m, Y j ω) / (n : ℝ)} =
      {ω | (n : ℝ) * x ≤ ∑ i : Fin n, X i ω + ∑ j : Fin m, Y j ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, le_div_iff₀ hn_pos]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hset]
  obtain ⟨htStar_mem, h_opt, h_sub⟩ := mgf_tilt_unified_of_ge hε.le hx.1
  set tStar : ℝ := optimalUpperTilt ε p x
  set tδ : ℝ := (1 - δ) * ε
  have htδ_pos : 0 < tδ := mul_pos (sub_pos.mpr hδ.2) hε
  set t : ℝ := min tStar tδ
  have ht_nn : 0 ≤ t := le_min htStar_mem.1 htδ_pos.le
  have ht_le_tδ : t ≤ tδ := min_le_right tStar tδ
  have ht_lt_ε : t < ε := ht_le_tδ.trans_lt (by dsimp only [tδ]; nlinarith [hδ.1])
  obtain ⟨hint_tot, hmgf_tot⟩ := mgf_privateSum_eq hε ⟨by linarith, ht_lt_ε⟩ hIndep hX hY
  have hber_pos : 0 < 1 - μ + μ * Real.exp t := bernoulli_mgf_pos p t
  have hsq_tδ : (1 / ε) ^ 2 * tδ ^ 2 = (1 - δ) ^ 2 := by dsimp only [tδ]; field_simp [hε.ne']
  have hsq_le : (1 / ε) ^ 2 * t ^ 2 ≤ (1 - δ) ^ 2 := by rw [← hsq_tδ]; gcongr
  have hden_ge : 1 - (1 - δ) ^ 2 ≤ 1 - (1 / ε) ^ 2 * t ^ 2 := by linarith
  have hden_pos : 0 < 1 - (1 / ε) ^ 2 * t ^ 2 := h1m_sq_pos.trans_le hden_ge
  have hlap_le : (1 / (1 - (1 / ε) ^ 2 * t ^ 2)) ^ m ≤ (1 / (1 - (1 - δ) ^ 2)) ^ m :=
    pow_le_pow_left₀ (one_div_nonneg.mpr hden_pos.le)
      (one_div_le_one_div_of_le h1m_sq_pos hden_ge) m
  have htilt_ge : privateTransportDiv ε x μ - δ * ε ≤
      t * x - Real.log (1 - μ + μ * Real.exp t) := by
    by_cases hcase : tStar ≤ tδ
    · rw [show t = tStar from min_eq_left hcase, h_opt]; linarith [mul_pos hδ.1 hε]
    · push Not at hcase
      have ht_eq : t = tδ := min_eq_right hcase.le
      have htilt := h_sub ht_nn (min_le_left tStar tδ)
      rw [ht_eq] at htilt ⊢
      have hloss : (x - μ) * (ε - tδ) ≤ δ * ε := by
        rw [show ε - tδ = δ * ε by dsimp only [tδ]; ring]
        nlinarith [hx.2, p.2.1, mul_pos hδ.1 hε]
      linarith
  have hber_factor : Real.exp (-t * ((n : ℝ) * x)) * (1 - μ + μ * Real.exp t) ^ n =
      Real.exp (-(n : ℝ) * (t * x - Real.log (1 - μ + μ * Real.exp t))) := by
    have hpow : (1 - μ + μ * Real.exp t) ^ n =
        Real.exp ((n : ℝ) * Real.log (1 - μ + μ * Real.exp t)) := by
      rw [← Real.exp_log hber_pos, ← Real.exp_nat_mul, Real.exp_log hber_pos]
    rw [hpow, ← Real.exp_add]; congr 1; ring
  have hexp_le : Real.exp (-(n : ℝ) * (t * x - Real.log (1 - μ + μ * Real.exp t))) ≤
      Real.exp (-(n : ℝ) * (privateTransportDiv ε x μ - δ * ε)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc
    P.real {ω | (n : ℝ) * x ≤ ∑ i : Fin n, X i ω + ∑ j : Fin m, Y j ω}
      ≤ Real.exp (-t * ((n : ℝ) * x)) *
          mgf (fun ω ↦ ∑ i : Fin n, X i ω + ∑ j : Fin m, Y j ω) P t :=
        measure_ge_le_exp_mul_mgf ((n : ℝ) * x) ht_nn hint_tot
    _ = (Real.exp (-t * ((n : ℝ) * x)) * (1 - μ + μ * Real.exp t) ^ n) *
          (1 / (1 - (1 / ε) ^ 2 * t ^ 2)) ^ m := by rw [hmgf_tot, mul_assoc]
    _ ≤ Real.exp (-(n : ℝ) * (privateTransportDiv ε x μ - δ * ε)) *
          (1 / (1 - (1 - δ) ^ 2)) ^ m := by
        rw [hber_factor]
        exact mul_le_mul hexp_le hlap_le
          (pow_nonneg (one_div_nonneg.mpr hden_pos.le) m) (Real.exp_pos _).le
    _ = (1 / (1 - (1 - δ) ^ 2)) ^ m *
          Real.exp (-(n : ℝ) * (privateTransportDiv ε x μ - δ * ε)) := mul_comm _ _

/-- Non-asymptotic lower-tail MGF concentration bound for the private sample mean at tilt slack
`δ ∈ Set.Ioo 0 1`, valid for all `p : unitInterval` (including `0` and `1`) and
`x ∈ Set.Icc 0 (p : ℝ)`. -/
theorem measureReal_privateMean_le_le_of_delta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} (hn : 0 < n) {ε δ x : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo 0 1)
    {p : unitInterval} (hx : x ∈ Set.Icc 0 (p : ℝ)) {X : Fin n → Ω → ℝ} {Y : Fin m → Ω → ℝ}
    (hIndep : iIndepFun (Sum.elim X Y) P) (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p) P)
    (hY : ∀ j, HasLaw (Y j) (TauCeti.Probability.laplaceMeasure 0 (1 / ε)) P) :
    P.real {ω | (∑ i : Fin n, X i ω + ∑ j : Fin m, Y j ω) / (n : ℝ) ≤ x} ≤
      (1 / (1 - (1 - δ) ^ 2)) ^ m *
        Real.exp (-(n : ℝ) * (privateTransportDiv ε x (p : ℝ) - δ * ε)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx' : 1 - x ∈ Set.Icc ((σ p : unitInterval) : ℝ) 1 := by
    simp only [unitInterval.coe_symm_eq]; exact ⟨sub_le_sub_left hx.2 1, sub_le_self 1 hx.1⟩
  have hset : {ω | (∑ i : Fin n, X i ω + ∑ j : Fin m, Y j ω) / (n : ℝ) ≤ x} =
      {ω | 1 - x ≤ (∑ i : Fin n, (1 - X i ω) + ∑ j : Fin m, (-Y j ω)) / (n : ℝ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_neg_distrib,
      div_le_iff₀ hn_pos, le_div_iff₀ hn_pos]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [hset]
  refine (measureReal_privateMean_ge_le_of_delta hn hε hδ hx'
    (iIndepFun_one_sub_neg_sumElim hIndep)
    (fun i ↦ hasLaw_one_sub_bernoulliMeasure (hX i))
    (fun j ↦ hasLaw_neg_laplaceMeasure (hY j))).trans_eq ?_
  rw [unitInterval.coe_symm_eq, privateTransportDiv_one_sub]

/-- Sharp universal upper-tail concentration bound for private summation of `n` independent
Bernoulli random variables and `m` independent `Lap(0, 1 / ε)` random variables, valid for all
`p : unitInterval` (including `0` and `1`), `0 < ε`, `0 < n`, `m : ℕ`, and `n * p ≤ x`:
`P.real {ω | x ≤ ∑ X i + ∑ Y j} ≤ e * (1 + m * ε * (x - n * p)) ^ m * exp (-n * d_ε(x / n, p))`. -/
theorem measureReal_privateSum_ge_le_exp_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} (hn : 0 < n) {ε x : ℝ} (hε : 0 < ε) {p : unitInterval} (hx : (n : ℝ) * (p : ℝ) ≤ x)
    {X : Fin n → Ω → ℝ} {Y : Fin m → Ω → ℝ} (hIndep : iIndepFun (Sum.elim X Y) P)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p) P)
    (hY : ∀ j, HasLaw (Y j) (TauCeti.Probability.laplaceMeasure 0 (1 / ε)) P) :
    P.real {ω | x ≤ ∑ i : Fin n, X i ω + ∑ j : Fin m, Y j ω} ≤
      Real.exp 1 * (1 + (m : ℝ) * ε * (x - (n : ℝ) * (p : ℝ))) ^ m *
        Real.exp (-(n : ℝ) * privateTransportDiv ε (x / (n : ℝ)) (p : ℝ)) := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set μ : ℝ := (p : ℝ)
  set u : ℝ := x / (n : ℝ)
  have hu_ge : μ ≤ u := (le_div_iff₀ hn_pos).mpr (by linarith)
  have hz_nn : 0 ≤ x - (n : ℝ) * μ := sub_nonneg.mpr hx
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · by_cases hxn : (n : ℝ) < x
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.cast_zero, zero_mul,
        pow_zero, mul_one]
      rw [measureReal_sum_bernoulli_ge_eq_zero hn hX hxn]; positivity
    · push Not at hxn
      set δ : ℝ := min (1 / 2) (1 / (2 * (n : ℝ) * ε))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (one_div_pos.mpr (by positivity))
      have hδ_Ioo : δ ∈ Set.Ioo 0 1 := ⟨hδ_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
      have h_loss : (n : ℝ) * (δ * ε) ≤ 1 := by
        have hle : δ ≤ 1 / (2 * (n : ℝ) * ε) := min_le_right _ _
        have h1 := mul_le_mul_of_nonneg_right hle (mul_pos hn_pos hε).le
        have h2 : 1 / (2 * (n : ℝ) * ε) * ((n : ℝ) * ε) = 1 / 2 := by
          field_simp [hn_pos.ne', hε.ne']
        linarith
      have hset : {ω | x ≤ ∑ i : Fin n, X i ω + ∑ j : Fin 0, Y j ω} =
          {ω | u ≤ (∑ i : Fin n, X i ω + ∑ j : Fin 0, Y j ω) / (n : ℝ)} := by
        ext ω; simp only [u, Set.mem_ofPred_eq, div_le_div_iff_of_pos_right hn_pos]
      rw [hset]
      have h0 := measureReal_privateMean_ge_le_of_delta hn hε hδ_Ioo
        ⟨hu_ge, (div_le_one hn_pos).mpr hxn⟩ hIndep hX hY
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, mul_one] at h0 ⊢
      exact h0.trans (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith))
  · have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans_le hm_ge1
    by_cases hsmall : (m : ℝ) * ε * (x - (n : ℝ) * μ) ≤ 1
    · have hez_le1 : ε * (x - (n : ℝ) * μ) ≤ 1 := by nlinarith [mul_nonneg hε.le hz_nn]
      have hd_le : (n : ℝ) * privateTransportDiv ε u μ ≤ 1 := by
        have h1 := privateTransportDiv_le_mul_abs_sub hε.le u ⟨p.2.1, p.2.2⟩
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu_ge)] at h1
        have h2 : (n : ℝ) * (ε * (u - μ)) = ε * (x - (n : ℝ) * μ) := by
          dsimp only [u]; field_simp [hn_pos.ne']
        nlinarith
      have hpow_ge1 : 1 ≤ (1 + (m : ℝ) * ε * (x - (n : ℝ) * μ)) ^ m :=
        one_le_pow₀ (by linarith [mul_nonneg (mul_nonneg hm_pos.le hε.le) hz_nn])
      have hexp_ge1 : 1 ≤ Real.exp 1 * Real.exp (-(n : ℝ) * privateTransportDiv ε u μ) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      exact measureReal_le_one.trans (by
        nlinarith [Real.exp_pos (-(n : ℝ) * privateTransportDiv ε u μ), Real.exp_pos 1])
    · push Not at hsmall
      set z : ℝ := x - (n : ℝ) * μ
      have hz_pos : 0 < z := by nlinarith [mul_pos hm_pos hε]
      set M : ℝ := (m : ℝ) * ε * z
      have hM_pos : 0 < M := zero_lt_one.trans hsmall
      set c : ℝ := 1 / M
      have hc_pos : 0 < c := one_div_pos.mpr hM_pos
      have hc_lt1 : c < 1 := (div_lt_one hM_pos).mpr hsmall
      have h1mc_pos : 0 < 1 - c := sub_pos.mpr hc_lt1
      have hsqrt_pos : 0 < Real.sqrt (1 - c) := Real.sqrt_pos.mpr h1mc_pos
      have hsqrt_lt1 : Real.sqrt (1 - c) < 1 :=
        (Real.sqrt_lt' one_pos).mpr (by norm_num; linarith)
      set tLap : ℝ := ε * Real.sqrt (1 - c)
      have htLap_pos : 0 < tLap := mul_pos hε hsqrt_pos
      have htLap_lt : tLap < ε := by dsimp only [tLap]; nlinarith
      obtain ⟨htStar_mem, h_opt, h_sub⟩ := mgf_tilt_unified_of_ge hε.le hu_ge
      set tStar : ℝ := optimalUpperTilt ε p u
      set t : ℝ := min tStar tLap
      have ht_nn : 0 ≤ t := le_min htStar_mem.1 htLap_pos.le
      have ht_le_tLap : t ≤ tLap := min_le_right tStar tLap
      have ht_lt_ε : t < ε := ht_le_tLap.trans_lt htLap_lt
      obtain ⟨hint_tot, hmgf_tot⟩ :=
        mgf_privateSum_eq hε ⟨by linarith, ht_lt_ε⟩ hIndep hX hY
      have hber_pos : 0 < 1 - μ + μ * Real.exp t := bernoulli_mgf_pos p t
      have hsq_tLap : (1 / ε) ^ 2 * tLap ^ 2 = 1 - c := by
        dsimp only [tLap]
        rw [show (1 / ε) ^ 2 * (ε * Real.sqrt (1 - c)) ^ 2 = (Real.sqrt (1 - c)) ^ 2 by
          field_simp [hε.ne'], Real.sq_sqrt h1mc_pos.le]
      have hsq_le : (1 / ε) ^ 2 * t ^ 2 ≤ 1 - c := by rw [← hsq_tLap]; gcongr
      have hden_ge : c ≤ 1 - (1 / ε) ^ 2 * t ^ 2 := by linarith
      have hden_pos : 0 < 1 - (1 / ε) ^ 2 * t ^ 2 := hc_pos.trans_le hden_ge
      have hlap_le : (1 / (1 - (1 / ε) ^ 2 * t ^ 2)) ^ m ≤ (1 + M) ^ m := by
        have h1 : 1 / (1 - (1 / ε) ^ 2 * t ^ 2) ≤ 1 / c :=
          one_div_le_one_div_of_le hc_pos hden_ge
        have h2 : 1 / c = M := by dsimp only [c]; rw [one_div_one_div]
        exact pow_le_pow_left₀ (one_div_nonneg.mpr hden_pos.le) (by linarith) m
      have hber_tilt : -(n : ℝ) * (t * u - Real.log (1 - μ + μ * Real.exp t)) ≤
          1 - (n : ℝ) * privateTransportDiv ε u μ := by
        by_cases hcase : tStar ≤ tLap
        · rw [show t = tStar from min_eq_left hcase, h_opt]; linarith
        · push Not at hcase
          have ht_eq : t = tLap := min_eq_right hcase.le
          have htilt := h_sub ht_nn (min_le_left tStar tLap)
          rw [ht_eq] at htilt ⊢
          have h1mc_le_sqrt : 1 - c ≤ Real.sqrt (1 - c) := by
            calc 1 - c = Real.sqrt (1 - c) * Real.sqrt (1 - c) :=
                (Real.mul_self_sqrt h1mc_pos.le).symm
              _ ≤ 1 * Real.sqrt (1 - c) :=
                mul_le_mul_of_nonneg_right hsqrt_lt1.le hsqrt_pos.le
              _ = Real.sqrt (1 - c) := one_mul _
          have hloss_eq : (n : ℝ) * ((u - μ) * (ε - tLap)) =
              ε * z * (1 - Real.sqrt (1 - c)) := by
            dsimp only [u, z, tLap]; field_simp [hn_pos.ne']
          have hloss_le : ε * z * (1 - Real.sqrt (1 - c)) ≤ 1 := by
            have h1 : ε * z * (1 - Real.sqrt (1 - c)) ≤ ε * z * c :=
              mul_le_mul_of_nonneg_left (by linarith) (mul_pos hε hz_pos).le
            have h2 : ε * z * c = 1 / (m : ℝ) := by
              dsimp only [c, M]; field_simp [hm_pos.ne', hε.ne', hz_pos.ne']
            linarith [div_le_one_of_le₀ hm_ge1 hm_pos.le]
          nlinarith
      have hber_factor : Real.exp (-t * x) * (1 - μ + μ * Real.exp t) ^ n =
          Real.exp (-(n : ℝ) * (t * u - Real.log (1 - μ + μ * Real.exp t))) := by
        have hpow : (1 - μ + μ * Real.exp t) ^ n =
            Real.exp ((n : ℝ) * Real.log (1 - μ + μ * Real.exp t)) := by
          rw [← Real.exp_log hber_pos, ← Real.exp_nat_mul, Real.exp_log hber_pos]
        rw [hpow, ← Real.exp_add]; congr 1; dsimp only [u]; field_simp [hn_pos.ne']; ring
      calc
        P.real {ω | x ≤ ∑ i : Fin n, X i ω + ∑ j : Fin m, Y j ω}
          ≤ Real.exp (-t * x) *
              mgf (fun ω ↦ ∑ i : Fin n, X i ω + ∑ j : Fin m, Y j ω) P t :=
            measure_ge_le_exp_mul_mgf x ht_nn hint_tot
        _ = (Real.exp (-t * x) * (1 - μ + μ * Real.exp t) ^ n) *
              (1 / (1 - (1 / ε) ^ 2 * t ^ 2)) ^ m := by rw [hmgf_tot, mul_assoc]
        _ ≤ Real.exp (1 - (n : ℝ) * privateTransportDiv ε u μ) * (1 + M) ^ m := by
            rw [hber_factor]
            exact mul_le_mul (Real.exp_le_exp.mpr hber_tilt) hlap_le
              (pow_nonneg (one_div_nonneg.mpr hden_pos.le) m) (Real.exp_pos _).le
        _ = Real.exp 1 * (1 + M) ^ m *
              Real.exp (-(n : ℝ) * privateTransportDiv ε u μ) := by
            rw [sub_eq_add_neg, Real.exp_add, neg_mul]; ring

/-- Sharp universal lower-tail concentration bound for private summation of `n` independent
Bernoulli random variables and `m` independent `Lap(0, 1 / ε)` random variables, valid for all
`p : unitInterval` (including `0` and `1`), `0 < ε`, `0 < n`, `m : ℕ`, and `x ≤ n * p`:
`P.real {ω | ∑ X i + ∑ Y j ≤ x} ≤ e * (1 + m * ε * (n * p - x)) ^ m * exp (-n * d_ε(x / n, p))`. -/
theorem measureReal_privateSum_le_le_exp_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} (hn : 0 < n) {ε x : ℝ} (hε : 0 < ε) {p : unitInterval} (hx : x ≤ (n : ℝ) * (p : ℝ))
    {X : Fin n → Ω → ℝ} {Y : Fin m → Ω → ℝ} (hIndep : iIndepFun (Sum.elim X Y) P)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p) P)
    (hY : ∀ j, HasLaw (Y j) (TauCeti.Probability.laplaceMeasure 0 (1 / ε)) P) :
    P.real {ω | ∑ i : Fin n, X i ω + ∑ j : Fin m, Y j ω ≤ x} ≤
      Real.exp 1 * (1 + (m : ℝ) * ε * ((n : ℝ) * (p : ℝ) - x)) ^ m *
        Real.exp (-(n : ℝ) * privateTransportDiv ε (x / (n : ℝ)) (p : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx' : (n : ℝ) * ((σ p : unitInterval) : ℝ) ≤ (n : ℝ) - x := by
    simp only [unitInterval.coe_symm_eq]; linarith
  have hset : {ω | ∑ i : Fin n, X i ω + ∑ j : Fin m, Y j ω ≤ x} =
      {ω | (n : ℝ) - x ≤ ∑ i : Fin n, (1 - X i ω) + ∑ j : Fin m, (-Y j ω)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_neg_distrib]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hset]
  refine (measureReal_privateSum_ge_le_exp_mul hn hε hx'
    (iIndepFun_one_sub_neg_sumElim hIndep)
    (fun i ↦ hasLaw_one_sub_bernoulliMeasure (hX i))
    (fun j ↦ hasLaw_neg_laplaceMeasure (hY j))).trans_eq ?_
  rw [show ((n : ℝ) - x) / (n : ℝ) = 1 - x / (n : ℝ) by field_simp [hn_pos.ne'],
    show (n : ℝ) - x - (n : ℝ) * ((σ p : unitInterval) : ℝ) = (n : ℝ) * (p : ℝ) - x by
      simp only [unitInterval.coe_symm_eq]; ring,
    unitInterval.coe_symm_eq, privateTransportDiv_one_sub]

/-- Upper-tail prefactor
$A_\epsilon^+(m, n, x, \mu) = (x - n\mu) \sup_{y \in [\mu, x/n]}
\{e (1 + m\epsilon(x - yn))^m \log(1/\mu)\} + e (1 + m\epsilon(x - n\mu))^m + 1$
for private summation concentration. -/
noncomputable def privateSumPrefactorUpper (ε : ℝ) (m n : ℕ) (x μ : ℝ) : ℝ :=
  (x - (n : ℝ) * μ) *
    sSup ((fun y : ℝ ↦ Real.exp 1 * (1 + (m : ℝ) * ε * (x - y * (n : ℝ))) ^ m *
      Real.log (1 / μ)) '' Set.Icc μ (x / (n : ℝ))) +
    Real.exp 1 * (1 + (m : ℝ) * ε * (x - (n : ℝ) * μ)) ^ m + 1
/-- Definitional unfolding of `privateSumPrefactorUpper`. -/
theorem privateSumPrefactorUpper_def (ε : ℝ) (m n : ℕ) (x μ : ℝ) :
    privateSumPrefactorUpper ε m n x μ =
      (x - (n : ℝ) * μ) *
        sSup ((fun y : ℝ ↦ Real.exp 1 * (1 + (m : ℝ) * ε * (x - y * (n : ℝ))) ^ m *
          Real.log (1 / μ)) '' Set.Icc μ (x / (n : ℝ))) +
        Real.exp 1 * (1 + (m : ℝ) * ε * (x - (n : ℝ) * μ)) ^ m + 1 := rfl
/-- Lower-tail prefactor
$A_\epsilon^-(m, n, x, \mu) = (n\mu - x) \sup_{y \in [x/n, \mu]}
\{e (1 + m\epsilon(yn - x))^m \log(1/(1 - \mu))\} + e (1 + m\epsilon(n\mu - x))^m + 1$
for private summation concentration. -/
noncomputable def privateSumPrefactorLower (ε : ℝ) (m n : ℕ) (x μ : ℝ) : ℝ :=
  ((n : ℝ) * μ - x) *
    sSup ((fun y : ℝ ↦ Real.exp 1 * (1 + (m : ℝ) * ε * (y * (n : ℝ) - x)) ^ m *
      Real.log (1 / (1 - μ))) '' Set.Icc (x / (n : ℝ)) μ) +
    Real.exp 1 * (1 + (m : ℝ) * ε * ((n : ℝ) * μ - x)) ^ m + 1
/-- Definitional unfolding of `privateSumPrefactorLower`. -/
theorem privateSumPrefactorLower_def (ε : ℝ) (m n : ℕ) (x μ : ℝ) :
    privateSumPrefactorLower ε m n x μ =
      ((n : ℝ) * μ - x) *
        sSup ((fun y : ℝ ↦ Real.exp 1 * (1 + (m : ℝ) * ε * (y * (n : ℝ) - x)) ^ m *
          Real.log (1 / (1 - μ))) '' Set.Icc (x / (n : ℝ)) μ) +
        Real.exp 1 * (1 + (m : ℝ) * ε * ((n : ℝ) * μ - x)) ^ m + 1 := rfl

/-- Upper-tail concentration inequality for private summation with prefactor
`privateSumPrefactorUpper`: for `0 < ε`, `0 < n`, `(p : ℝ) ∈ Set.Ioo 0 1`, and `n * p ≤ x`,
`P.real {ω | x ≤ ∑ X i + ∑ Y j} ≤ privateSumPrefactorUpper ε m n x p * exp (-n * d_ε(x/n, p))`. -/
theorem measureReal_privateSum_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m : ℕ}
    (hn : 0 < n) {ε x : ℝ} (hε : 0 < ε) {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo 0 1)
    (hx : (n : ℝ) * (p : ℝ) ≤ x) {X : Fin n → Ω → ℝ} {Y : Fin m → Ω → ℝ}
    (hIndep : iIndepFun (Sum.elim X Y) P) (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p) P)
    (hY : ∀ j, HasLaw (Y j) (TauCeti.Probability.laplaceMeasure 0 (1 / ε)) P) :
    P.real {ω | x ≤ ∑ i : Fin n, X i ω + ∑ j : Fin m, Y j ω} ≤
      privateSumPrefactorUpper ε m n x (p : ℝ) *
        Real.exp (-(n : ℝ) * privateTransportDiv ε (x / (n : ℝ)) (p : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set μ : ℝ := (p : ℝ)
  set g : ℝ → ℝ := fun y ↦ Real.exp 1 * (1 + (m : ℝ) * ε * (x - y * (n : ℝ))) ^ m *
    Real.log (1 / μ)
  have hg_cont : Continuous g := by fun_prop
  have hmem : μ ∈ Set.Icc μ (x / (n : ℝ)) := ⟨le_rfl, (le_div_iff₀ hn_pos).mpr (by linarith)⟩
  have hg_nn : 0 ≤ g μ := by
    dsimp only [g]
    have hlog : 0 ≤ Real.log (1 / μ) := (Real.log_pos ((one_lt_div hp.1).mpr hp.2)).le
    have hbase : 0 ≤ 1 + (m : ℝ) * ε * (x - μ * (n : ℝ)) := by
      have : 0 ≤ x - μ * (n : ℝ) := by linarith
      positivity
    positivity
  have hsup_nn : 0 ≤ sSup (g '' Set.Icc μ (x / (n : ℝ))) :=
    hg_nn.trans (le_csSup (isCompact_Icc.image hg_cont).bddAbove (Set.mem_image_of_mem g hmem))
  have hpref : Real.exp 1 * (1 + (m : ℝ) * ε * (x - (n : ℝ) * μ)) ^ m ≤
      privateSumPrefactorUpper ε m n x μ := by
    rw [privateSumPrefactorUpper_def]
    have hprod_nn := mul_nonneg (sub_nonneg.mpr hx) hsup_nn
    dsimp only [g] at hprod_nn; linarith
  exact (measureReal_privateSum_ge_le_exp_mul hn hε hx hIndep hX hY).trans
    (mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le)

/-- Lower-tail concentration inequality for private summation with prefactor
`privateSumPrefactorLower`: for `0 < ε`, `0 < n`, `(p : ℝ) ∈ Set.Ioo 0 1`, and `x ≤ n * p`,
`P.real {ω | ∑ X i + ∑ Y j ≤ x} ≤ privateSumPrefactorLower ε m n x p * exp (-n * d_ε(x/n, p))`. -/
theorem measureReal_privateSum_le_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m : ℕ}
    (hn : 0 < n) {ε x : ℝ} (hε : 0 < ε) {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo 0 1)
    (hx : x ≤ (n : ℝ) * (p : ℝ)) {X : Fin n → Ω → ℝ} {Y : Fin m → Ω → ℝ}
    (hIndep : iIndepFun (Sum.elim X Y) P) (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p) P)
    (hY : ∀ j, HasLaw (Y j) (TauCeti.Probability.laplaceMeasure 0 (1 / ε)) P) :
    P.real {ω | ∑ i : Fin n, X i ω + ∑ j : Fin m, Y j ω ≤ x} ≤
      privateSumPrefactorLower ε m n x (p : ℝ) *
        Real.exp (-(n : ℝ) * privateTransportDiv ε (x / (n : ℝ)) (p : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set μ : ℝ := (p : ℝ)
  set g : ℝ → ℝ := fun y ↦ Real.exp 1 * (1 + (m : ℝ) * ε * (y * (n : ℝ) - x)) ^ m *
    Real.log (1 / (1 - μ))
  have hg_cont : Continuous g := by fun_prop
  have hmem : μ ∈ Set.Icc (x / (n : ℝ)) μ := ⟨(div_le_iff₀ hn_pos).mpr (by linarith), le_rfl⟩
  have hg_nn : 0 ≤ g μ := by
    dsimp only [g]
    have hlog : 0 ≤ Real.log (1 / (1 - μ)) :=
      (Real.log_pos ((one_lt_div (sub_pos.mpr hp.2)).mpr (by linarith [hp.1]))).le
    have hbase : 0 ≤ 1 + (m : ℝ) * ε * (μ * (n : ℝ) - x) := by
      have : 0 ≤ μ * (n : ℝ) - x := by linarith
      positivity
    positivity
  have hsup_nn : 0 ≤ sSup (g '' Set.Icc (x / (n : ℝ)) μ) :=
    hg_nn.trans (le_csSup (isCompact_Icc.image hg_cont).bddAbove (Set.mem_image_of_mem g hmem))
  have hpref : Real.exp 1 * (1 + (m : ℝ) * ε * ((n : ℝ) * μ - x)) ^ m ≤
      privateSumPrefactorLower ε m n x μ := by
    rw [privateSumPrefactorLower_def]
    have hprod_nn := mul_nonneg (sub_nonneg.mpr hx) hsup_nn
    dsimp only [g] at hprod_nn; linarith
  exact (measureReal_privateSum_le_le_exp_mul hn hε hx hIndep hX hY).trans
    (mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le)

/-- Uniform concentration bound for unclipped and unit-interval-clipped private sample means across
all `p : unitInterval` (including `0` and `1`), all thresholds `x ∈ Set.Icc 0 1`, and any noise
count sequence `l : ℕ → ℕ` with `(l m : ℝ) / (n m : ℝ) → 0`. -/
theorem exists_uniform_privateMean_concentration {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) {l n : ℕ → ℕ} (hn_pos : ∀ m, 0 < n m)
    (h_ratio : Tendsto (fun m : ℕ ↦ (l m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (m : ℕ) (p : unitInterval) {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (X : Fin (n m) → Ω → ℝ) (Y : Fin (l m) → Ω → ℝ),
        iIndepFun (Sum.elim X Y) P →
        (∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p) P) →
        (∀ j, HasLaw (Y j) (TauCeti.Probability.laplaceMeasure 0 (1 / ε)) P) →
        ((x ≤ (p : ℝ) →
            P.real {ω | (∑ i : Fin (n m), X i ω + ∑ j : Fin (l m), Y j ω) / (n m : ℝ) ≤ x} ≤
              A * Real.exp (-(n m : ℝ) * (privateTransportDiv ε x (p : ℝ) - a))) ∧
          ((p : ℝ) ≤ x →
            P.real {ω | x ≤ (∑ i : Fin (n m), X i ω + ∑ j : Fin (l m), Y j ω) / (n m : ℝ)} ≤
              A * Real.exp (-(n m : ℝ) * (privateTransportDiv ε x (p : ℝ) - a))) ∧
          (x ≤ (p : ℝ) →
            P.real {ω | unitClip
                ((∑ i : Fin (n m), X i ω + ∑ j : Fin (l m), Y j ω) / (n m : ℝ)) ≤ x} ≤
              A * Real.exp (-(n m : ℝ) * (privateTransportDiv ε x (p : ℝ) - a))) ∧
          ((p : ℝ) ≤ x →
            P.real {ω | x ≤ unitClip
                ((∑ i : Fin (n m), X i ω + ∑ j : Fin (l m), Y j ω) / (n m : ℝ))} ≤
              A * Real.exp (-(n m : ℝ) * (privateTransportDiv ε x (p : ℝ) - a)))) := by
  set δ : ℝ := min (1 / 2) (a / (2 * ε))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos ha (mul_pos two_pos hε))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_Ioo : δ ∈ Set.Ioo 0 1 := ⟨hδ_pos, hδ_le_half.trans_lt (by norm_num)⟩
  have hδ_mul : δ * ε ≤ a / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (a / (2 * ε))) hε.le
    rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hε.ne'] at this
  set K : ℝ := 1 / (1 - (1 - δ) ^ 2)
  have hden_pos : 0 < 1 - (1 - δ) ^ 2 := by nlinarith
  have hden_lt1 : 1 - (1 - δ) ^ 2 < 1 := by nlinarith [sq_pos_of_pos (by linarith : 0 < 1 - δ)]
  have hK_gt1 : 1 < K := (one_lt_div hden_pos).mpr hden_lt1
  have hK_pos : 0 < K := zero_lt_one.trans hK_gt1
  set C : ℝ := Real.log K
  have hC_pos : 0 < C := Real.log_pos hK_gt1
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (h_ratio.eventually (eventually_le_nhds (div_pos (half_pos ha) hC_pos)))
  set Nmax : ℕ := (Finset.range M).sup n
  set A : ℝ := Real.exp ((Nmax : ℝ) * ε)
  have hA_ge1 : 1 ≤ A := Real.one_le_exp (by positivity)
  refine ⟨A, hA_ge1, fun m p {x} hx X Y hIndep hX hY ↦ ?_⟩
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hnm_pos : (0 : ℝ) < (n m : ℝ) := Nat.cast_pos.mpr (hn_pos m)
  by_cases hm_lt : m < M
  · have hnm_le : n m ≤ Nmax := Finset.le_sup (f := n) (Finset.mem_range.mpr hm_lt)
    have hd_le_ε : privateTransportDiv ε x (p : ℝ) ≤ ε := by
      have h1 := privateTransportDiv_le_mul_abs_sub hε.le x ⟨p.2.1, p.2.2⟩
      have habs : |(p : ℝ) - x| ≤ 1 :=
        abs_le.mpr ⟨by linarith [p.2.1, hx.2], by linarith [p.2.2, hx.1]⟩
      nlinarith
    have h1_le_rhs : 1 ≤ A * Real.exp (-(n m : ℝ) * (privateTransportDiv ε x (p : ℝ) - a)) := by
      dsimp only [A]; rw [← Real.exp_add]; refine Real.one_le_exp ?_
      have hnm_cast : (n m : ℝ) ≤ (Nmax : ℝ) := Nat.cast_le.mpr hnm_le; nlinarith
    exact ⟨fun _ ↦ measureReal_le_one.trans h1_le_rhs,
      fun _ ↦ measureReal_le_one.trans h1_le_rhs,
      fun _ ↦ measureReal_le_one.trans h1_le_rhs,
      fun _ ↦ measureReal_le_one.trans h1_le_rhs⟩
  · push Not at hm_lt
    have hl_le : (l m : ℝ) * C ≤ (a / 2) * (n m : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right (hM m hm_lt) (mul_pos hC_pos hnm_pos).le
      field_simp [hnm_pos.ne', hC_pos.ne'] at h1; linarith
    have hK_pow : K ^ (l m) = Real.exp ((l m : ℝ) * C) := by
      dsimp only [C]; rw [← Real.exp_log hK_pos, ← Real.exp_nat_mul, Real.exp_log hK_pos]
    have hcomb : K ^ (l m) *
        Real.exp (-(n m : ℝ) * (privateTransportDiv ε x (p : ℝ) - δ * ε)) ≤
        A * Real.exp (-(n m : ℝ) * (privateTransportDiv ε x (p : ℝ) - a)) := by
      calc
        K ^ (l m) * Real.exp (-(n m : ℝ) * (privateTransportDiv ε x (p : ℝ) - δ * ε))
          = Real.exp ((l m : ℝ) * C + -(n m : ℝ) * (privateTransportDiv ε x (p : ℝ) - δ * ε)) := by
            rw [hK_pow, ← Real.exp_add]
        _ ≤ 1 * Real.exp (-(n m : ℝ) * (privateTransportDiv ε x (p : ℝ) - a)) := by
            rw [one_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ A * Real.exp (-(n m : ℝ) * (privateTransportDiv ε x (p : ℝ) - a)) :=
            mul_le_mul_of_nonneg_right hA_ge1 (Real.exp_pos _).le
    have h_unclip_le : x ≤ (p : ℝ) →
        P.real {ω | (∑ i : Fin (n m), X i ω + ∑ j : Fin (l m), Y j ω) / (n m : ℝ) ≤ x} ≤
          A * Real.exp (-(n m : ℝ) * (privateTransportDiv ε x (p : ℝ) - a)) := fun hxp ↦
      (measureReal_privateMean_le_le_of_delta (hn_pos m) hε hδ_Ioo ⟨hx.1, hxp⟩ hIndep hX hY).trans
        hcomb
    have h_unclip_ge : (p : ℝ) ≤ x →
        P.real {ω | x ≤ (∑ i : Fin (n m), X i ω + ∑ j : Fin (l m), Y j ω) / (n m : ℝ)} ≤
          A * Real.exp (-(n m : ℝ) * (privateTransportDiv ε x (p : ℝ) - a)) := fun hpx ↦
      (measureReal_privateMean_ge_le_of_delta (hn_pos m) hε hδ_Ioo ⟨hpx, hx.2⟩ hIndep hX hY).trans
        hcomb
    have h_clip_le : x ≤ (p : ℝ) →
        P.real {ω | unitClip
            ((∑ i : Fin (n m), X i ω + ∑ j : Fin (l m), Y j ω) / (n m : ℝ)) ≤ x} ≤
          A * Real.exp (-(n m : ℝ) * (privateTransportDiv ε x (p : ℝ) - a)) := fun hxp ↦ by
      rcases eq_or_lt_of_le hx.2 with rfl | hx_lt1
      · rw [le_antisymm p.2.2 hxp, privateTransportDiv_self ⟨zero_le_one, le_rfl⟩]
        have hexp_ge1 : 1 ≤ Real.exp (-(n m : ℝ) * (0 - a)) := Real.one_le_exp (by nlinarith)
        exact measureReal_le_one.trans (by nlinarith)
      · have hset : {ω | unitClip
            ((∑ i : Fin (n m), X i ω + ∑ j : Fin (l m), Y j ω) / (n m : ℝ)) ≤ x} =
            {ω | (∑ i : Fin (n m), X i ω + ∑ j : Fin (l m), Y j ω) / (n m : ℝ) ≤ x} := by
          ext ω; simp only [Set.mem_ofPred_eq, unitClip_le_iff ⟨hx.1, hx_lt1⟩]
        rw [hset]; exact h_unclip_le hxp
    have h_clip_ge : (p : ℝ) ≤ x →
        P.real {ω | x ≤ unitClip
            ((∑ i : Fin (n m), X i ω + ∑ j : Fin (l m), Y j ω) / (n m : ℝ))} ≤
          A * Real.exp (-(n m : ℝ) * (privateTransportDiv ε x (p : ℝ) - a)) := fun hpx ↦ by
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · rw [le_antisymm hpx p.2.1, privateTransportDiv_self ⟨le_rfl, zero_le_one⟩]
        have hexp_ge1 : 1 ≤ Real.exp (-(n m : ℝ) * (0 - a)) := Real.one_le_exp (by nlinarith)
        exact measureReal_le_one.trans (by nlinarith)
      · have hset : {ω | x ≤ unitClip
            ((∑ i : Fin (n m), X i ω + ∑ j : Fin (l m), Y j ω) / (n m : ℝ))} =
            {ω | x ≤ (∑ i : Fin (n m), X i ω + ∑ j : Fin (l m), Y j ω) / (n m : ℝ)} := by
          ext ω; simp only [Set.mem_ofPred_eq, le_unitClip_iff ⟨hx_pos, hx.2⟩]
        rw [hset]; exact h_unclip_ge hpx
    exact ⟨h_unclip_le, h_unclip_ge, h_clip_le, h_clip_ge⟩

/-- Concentration bound for the private mean of `n m` independent `Ber(μ)` variables and `m`
independent `Lap(0, 1 / ε)` variables when `μ ∈ Set.Ioo 0 1`, `0 < ε`, `x ∈ Set.Icc 0 1`,
`∀ m, 0 < n m`, and `(m : ℝ) / (n m : ℝ) → 0`: for every `a > 0`, there exists `A > 0` such that
both lower-tail (`x ≤ μ`) and upper-tail (`μ ≤ x`) probabilities are bounded by
`A * exp (-n m * (privateTransportDiv ε x μ - a))` for all `m : ℕ`. -/
theorem exists_privateMean_concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ ε x a : ℝ} (hμ : μ ∈ Set.Ioo 0 1) (hε : 0 < ε) (hx : x ∈ Set.Icc 0 1)
    {n : ℕ → ℕ} (hn_pos : ∀ m, 0 < n m)
    (h_ratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) (ha : 0 < a)
    {X : ∀ m, Fin (n m) → Ω → ℝ} {Y : ∀ m, Fin m → Ω → ℝ}
    (hIndep : ∀ m, iIndepFun (Sum.elim (X m) (Y m)) P)
    (hX : ∀ m i, HasLaw (X m i) Ber((1 : ℝ), 0, ⟨μ, hμ.1.le, hμ.2.le⟩) P)
    (hY : ∀ m j, HasLaw (Y m j) (TauCeti.Probability.laplaceMeasure 0 (1 / ε)) P) :
    ∃ A > 0, ∀ m : ℕ,
      (x ≤ μ →
        P.real {ω | (∑ i : Fin (n m), X m i ω + ∑ j : Fin m, Y m j ω) / (n m : ℝ) ≤ x} ≤
          A * Real.exp (-(n m : ℝ) * (privateTransportDiv ε x μ - a))) ∧
      (μ ≤ x →
        P.real {ω | x ≤ (∑ i : Fin (n m), X m i ω + ∑ j : Fin m, Y m j ω) / (n m : ℝ)} ≤
          A * Real.exp (-(n m : ℝ) * (privateTransportDiv ε x μ - a))) := by
  obtain ⟨A, hA_ge1, hA⟩ := exists_uniform_privateMean_concentration P hε ha hn_pos h_ratio
  refine ⟨A, zero_lt_one.trans_le hA_ge1, fun m ↦ ?_⟩
  obtain ⟨h1, h2, _, _⟩ := hA m ⟨μ, hμ.1.le, hμ.2.le⟩ hx (X m) (Y m) (hIndep m) (hX m) (hY m)
  exact ⟨h1, h2⟩

private lemma tendsto_succ_div_zero_of_tendsto_div_zero {n : ℕ → ℕ}
    (h_ratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / (n m : ℝ)) atTop (𝓝 0) := by
  have h_one : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (n m : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h_ratio
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (Nat.cast_nonneg (n m))
  have h_sum := h_ratio.add h_one
  rw [add_zero] at h_sum
  exact h_sum.congr fun m ↦ by push_cast; ring

/-- Stream-indexed private mean concentration for cumulative Bernoulli rewards
`∑ i ∈ Finset.range (n m), X i ω` and `m + 1` cumulative Laplace noises
`∑ j ∈ Finset.range (m + 1), Y j ω` across all `p : unitInterval` (including `p = 0` and `p = 1`)
and uniformly over all thresholds `x ∈ Set.Icc 0 1`, covering both unclipped and
`unitClip`-clipped empirical means. -/
theorem exists_stream_privateMean_concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) {n : ℕ → ℕ} (hn_pos : ∀ m, 0 < n m)
    (h_ratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / (n m : ℝ)) atTop (𝓝 0))
    {p : unitInterval} {X Y : ℕ → Ω → ℝ} (hIndep : iIndepFun (Sum.elim X Y) P)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p) P)
    (hY : ∀ j, HasLaw (Y j) (TauCeti.Probability.laplaceMeasure 0 (1 / ε)) P) :
    ∃ A > 0, ∀ m : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (x ≤ (p : ℝ) →
        P.real {ω | (∑ i ∈ Finset.range (n m), X i ω +
            ∑ j ∈ Finset.range (m + 1), Y j ω) / (n m : ℝ) ≤ x} ≤
          A * Real.exp (-(n m : ℝ) * (privateTransportDiv ε x (p : ℝ) - a))) ∧
      ((p : ℝ) ≤ x →
        P.real {ω | x ≤ (∑ i ∈ Finset.range (n m), X i ω +
            ∑ j ∈ Finset.range (m + 1), Y j ω) / (n m : ℝ)} ≤
          A * Real.exp (-(n m : ℝ) * (privateTransportDiv ε x (p : ℝ) - a))) ∧
      (x ≤ (p : ℝ) →
        P.real {ω | unitClip ((∑ i ∈ Finset.range (n m), X i ω +
            ∑ j ∈ Finset.range (m + 1), Y j ω) / (n m : ℝ)) ≤ x} ≤
          A * Real.exp (-(n m : ℝ) * (privateTransportDiv ε x (p : ℝ) - a))) ∧
      ((p : ℝ) ≤ x →
        P.real {ω | x ≤ unitClip ((∑ i ∈ Finset.range (n m), X i ω +
            ∑ j ∈ Finset.range (m + 1), Y j ω) / (n m : ℝ))} ≤
          A * Real.exp (-(n m : ℝ) * (privateTransportDiv ε x (p : ℝ) - a))) := by
  obtain ⟨A, hA_ge1, hA⟩ := exists_uniform_privateMean_concentration P hε ha hn_pos
    (tendsto_succ_div_zero_of_tendsto_div_zero h_ratio)
  refine ⟨A, zero_lt_one.trans_le hA_ge1, fun m x hx ↦ ?_⟩
  let Xm : Fin (n m) → Ω → ℝ := fun i ↦ X i.1
  let Ym : Fin (m + 1) → Ω → ℝ := fun j ↦ Y j.1
  have hIndep_m : iIndepFun (Sum.elim Xm Ym) P := by
    have hinj :
        Function.Injective (Sum.map (Fin.val : Fin (n m) → ℕ) (Fin.val : Fin (m + 1) → ℕ)) :=
      Fin.val_injective.sumMap Fin.val_injective
    have hpre := hIndep.precomp hinj
    have heq : (fun k ↦ Sum.elim X Y (Sum.map Fin.val Fin.val k)) = Sum.elim Xm Ym := by
      ext (i | j) <;> rfl
    rwa [heq] at hpre
  have hsum_eq : ∀ ω : Ω, ∑ i : Fin (n m), Xm i ω + ∑ j : Fin (m + 1), Ym j ω =
      ∑ i ∈ Finset.range (n m), X i ω + ∑ j ∈ Finset.range (m + 1), Y j ω := fun ω ↦ by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) (n m),
      Fin.sum_univ_eq_sum_range (fun j ↦ Y j ω) (m + 1)]
  simpa only [hsum_eq] using hA m p hx Xm Ym hIndep_m (fun i ↦ hX i.1) (fun j ↦ hY j.1)

/-- Concrete non-vacuity witness on the infinite Bernoulli–Laplace product space `ℕ ⊕ ℕ → ℝ`
instantiating `exists_stream_privateMean_concentration` at `ε = 1`, `μ = 1 / 2`, and
`n m = m ^ 2 + 1`, with positive transport divergence at `x = 3 / 4`. -/
theorem exists_privateMean_concentration_witness :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let P : Measure (ℕ ⊕ ℕ → ℝ) := Measure.infinitePi
      (Sum.elim (fun _ : ℕ ↦ Ber((1 : ℝ), 0, p))
        (fun _ : ℕ ↦ TauCeti.Probability.laplaceMeasure 0 1))
    let X : ℕ → (ℕ ⊕ ℕ → ℝ) → ℝ := fun i ω ↦ ω (Sum.inl i)
    let Y : ℕ → (ℕ ⊕ ℕ → ℝ) → ℝ := fun j ω ↦ ω (Sum.inr j)
    let n : ℕ → ℕ := fun m ↦ m ^ 2 + 1
    Nontrivial (ℕ ⊕ ℕ → ℝ) ∧
      iIndepFun (Sum.elim X Y) P ∧
      (∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p) P) ∧
      (∀ j, HasLaw (Y j) (TauCeti.Probability.laplaceMeasure 0 (1 / (1 : ℝ))) P) ∧
      0 < privateTransportDiv 1 (3 / 4) (1 / 2) ∧
      ∃ A > 0, ∀ m : ℕ,
        P.real {ω | (3 / 4 : ℝ) ≤ unitClip ((∑ i ∈ Finset.range (n m), X i ω +
            ∑ j ∈ Finset.range (m + 1), Y j ω) / (n m : ℝ))} ≤
          A * Real.exp (-(n m : ℝ) * (privateTransportDiv 1 (3 / 4) (1 / 2) / 2)) := by
  intro p P X Y n
  let μ : ℕ ⊕ ℕ → Measure ℝ := Sum.elim (fun _ : ℕ ↦ Ber((1 : ℝ), 0, p))
    (fun _ : ℕ ↦ TauCeti.Probability.laplaceMeasure 0 1)
  have : ∀ k : ℕ ⊕ ℕ, IsProbabilityMeasure (μ k) := by
    rintro (i | j)
    · dsimp only [μ, Sum.elim_inl]; infer_instance
    · dsimp only [μ, Sum.elim_inr]
      exact TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  have hIndep : iIndepFun (Sum.elim X Y) P := by
    have heq : Sum.elim X Y = fun k (ω : ℕ ⊕ ℕ → ℝ) ↦ ω k := by ext (i | j) ω <;> rfl
    rw [heq]; exact iIndepFun_infinitePi (P := μ) (fun _ ↦ measurable_id)
  have hX : ∀ i : ℕ, HasLaw (X i) Ber((1 : ℝ), 0, p) P := fun i ↦
    { aemeasurable := (measurable_pi_apply (Sum.inl i)).aemeasurable
      map_eq := Measure.infinitePi_map_eval (μ := μ) (Sum.inl i) }
  have hY : ∀ j : ℕ, HasLaw (Y j) (TauCeti.Probability.laplaceMeasure 0 (1 / (1 : ℝ))) P :=
    fun j ↦
      { aemeasurable := (measurable_pi_apply (Sum.inr j)).aemeasurable
        map_eq := by
          dsimp only [P, Y]; rw [div_one]
          exact Measure.infinitePi_map_eval (μ := μ) (Sum.inr j) }
  have hd_pos : 0 < privateTransportDiv 1 (3 / 4) (1 / 2) :=
    (privateTransportDiv_pos_iff one_pos ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩).mpr (by norm_num)
  have hn_pos : ∀ m : ℕ, 0 < n m := fun m ↦ Nat.succ_pos (m ^ 2)
  have h_ratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / (n m : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := (1 : ℝ)))
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (hn_pos m)) (Nat.cast_pos.mpr hm)]
    dsimp only [n]; push_cast; linarith
  obtain ⟨A, hA_pos, hA⟩ := exists_stream_privateMean_concentration one_pos (half_pos hd_pos)
    hn_pos h_ratio hIndep hX hY
  refine ⟨inferInstance, hIndep, hX, hY, hd_pos, A, hA_pos, fun m ↦ ?_⟩
  have hp_le : (p : ℝ) ≤ 3 / 4 := by change (1 / 2 : ℝ) ≤ 3 / 4; norm_num
  refine ((hA m (3 / 4) ⟨by norm_num, by norm_num⟩).2.2.2 hp_le).trans_eq ?_
  have hp_val : (p : ℝ) = 1 / 2 := rfl
  rw [hp_val]; congr 2; ring

end Papers.arxiv_2505_05613
