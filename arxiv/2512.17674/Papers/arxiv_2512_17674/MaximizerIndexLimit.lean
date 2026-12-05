module
/- Source paper attribution (adapted work):
Title: On the supremum and its location of the standardized uniform empirical process
Authors: Dietmar Ferger
Source: arXiv:2512.17674 (v1), https://arxiv.org/abs/2512.17674
Copyright: Copyright (c) 2025 Dietmar Ferger
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Probability.Cdf.Basic
public import Papers.arxiv_2512_17674.MainTheorem

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Probability.Independence.InfinitePi

/-!
# Asymptotic Distribution of the Normalized Maximizing Order-Statistic Index

This module formalizes Remark 1 of Dietmar Ferger, *On the supremum and its location of the
standardized uniform empirical process* (`arXiv:2512.17674v1`), together with the repaired
empirical-quantile/empirical-CDF identities and a genuine-carrier counterexample to the transposed
intermediate formula in the source remark:

1. **Normalized maximizing index $r / n$ and quantile/CDF identities**: `stdUniformMaxOrderRatio`
   defines $r / n \in \{1 / n, \dots, 1\}$ for $n \ge 1$ (guarded to `0` at $n = 0$). For all
   $n \ge 1$, $F_n^{-1}((k + 1) / n) = X_{k + 1 : n}$ (so $F_n^{-1}(r / n) = X_{r : n} = \tau_n$ on
   $(0, 1)^n$), and $F_n(X_{r : n}) = r / n$ a.s. under independent $\mathrm{Uniform}(0, 1)$
   marginals, while the literal printed equation $r / n = F_n^{-1}(X_{r : n})$ has probability $0$.
2. **Uniform convergence of $F_n^{-1}$ and Slutsky coupling**: on $(0, 1)^n$,
   $\sup_{u \in (0, 1]} |F_n^{-1}(u) - u| \le d_{\mathrm{KS}}(\hat{\mu}_n, \mathrm{Uniform}(0, 1))$,
   giving almost-sure uniform convergence $F_n^{-1} \to \mathrm{id}$ on $(0, 1)$, almost-sure
   convergence $r / n - \tau_n \to 0$, and $|r / n - \tau_n| \xrightarrow{\mathbb{P}} 0$.
3. **Asymptotic Bernoulli limit and joint independence**: Slutsky's theorem yields
   $r / n \xrightarrow{\mathcal{D}} Z$, $(r / n, a_n V_n - b_n) \xrightarrow{\mathcal{D}} (Z, Y)$,
   and pointwise CDF factorization for $x \neq 0$.

Finite-sample identities, the probability-zero disproof, and almost-sure uniform quantile
convergence rely only on standard Lean axioms; asymptotic limits with $Z$ and $Y$ invoke the
allowlisted pillar `ProbabilityTheory.jaeschke_weighted_empirical_supremum_limit`.

## Main declarations

* `Papers.arxiv_2512_17674.stdUniformMaxOrderRatio`,
  `Papers.arxiv_2512_17674.genInvCdf_empiricalCdfOfFintype_maxOrderRatio`,
  `Papers.arxiv_2512_17674.ae_empiricalCdfOfFintype_maxLoc_eq_maxOrderRatio`.
* `Papers.arxiv_2512_17674.probReal_maxOrderRatio_eq_genInvCdf_orderStatistic_eq_zero`,
  `Papers.arxiv_2512_17674.unifPi_two_maxOrderRatio_eq_genInvCdf_eq_zero`.
* `Papers.arxiv_2512_17674.abs_genInvCdf_empiricalCdfOfFintype_sub_le`,
  `Papers.arxiv_2512_17674.ae_tendstoUniformlyOn_genInvCdf_empiricalCdf_Ioo`,
  `Papers.arxiv_2512_17674.tendsto_probReal_abs_maxOrderRatio_sub_maxLoc_ge`.
* `Papers.arxiv_2512_17674.tendstoInDistribution_stdUniformMaxOrderRatio`,
  `Papers.arxiv_2512_17674.tendstoInDistribution_maxOrderRatio_and_jaeschke`,
  `Papers.arxiv_2512_17674.tendsto_probReal_maxOrderRatio_and_jaeschke_le`,
  `Papers.arxiv_2512_17674.exists_maximizer_index_limit_witness`.

## Source correspondence

* Remark 1 (`MaximizerStandardizedEmpiricalProcess.tex`, `arXiv:2512.17674v1`, lines 252–257):
  `Papers.arxiv_2512_17674.stdUniformMaxOrderRatio`,
  `Papers.arxiv_2512_17674.genInvCdf_empiricalCdfOfFintype_maxOrderRatio`,
  `Papers.arxiv_2512_17674.probReal_maxOrderRatio_eq_genInvCdf_orderStatistic_eq_zero`,
  `Papers.arxiv_2512_17674.ae_tendstoUniformlyOn_genInvCdf_empiricalCdf_Ioo`,
  `Papers.arxiv_2512_17674.tendstoInDistribution_stdUniformMaxOrderRatio`,
  `Papers.arxiv_2512_17674.tendstoInDistribution_maxOrderRatio_and_jaeschke`.

## Formalization Notes

In Remark 1 (line 253 of `arXiv:2512.17674v1`), $\frac{r}{n} = F_n^{-1}(X_{r:n})$ transposes $F_n$
and $F_n^{-1}$: under independent $\mathrm{Uniform}(0, 1)$ observations,
$\mathbb{P}(\frac{r}{n} = F_n^{-1}(X_{r:n})) = 0$ for all $n \ge 1$
(`probReal_maxOrderRatio_eq_genInvCdf_orderStatistic_eq_zero`). Using
$X_{r:n} = F_n^{-1}(\frac{r}{n})$ (`genInvCdf_empiricalCdfOfFintype_maxOrderRatio`) or
$\frac{r}{n} = F_n(X_{r:n})$ a.s. (`ae_empiricalCdfOfFintype_maxLoc_eq_maxOrderRatio`) yields
$\frac{r}{n} \xrightarrow{\mathcal{D}} Z$; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_17674

open Filter MeasureTheory Set TauCeti TauCeti.Probability ProbabilityTheory
open scoped ENNReal Finset Topology

/-! ### 1. Normalized maximizing index $r / n$, quantile/CDF identities, and Remark 1 errata -/

section RatioAndQuantileIdentities

/-- Normalized $1$-indexed maximizing order-statistic index $r / n \in \{1 / n, \dots, 1\}$ for
$n > 0$ (where `stdUniformMaxOrderIdx hn x : Fin n` is the $0$-indexed maximizer), guarded to `0`
when `n = 0`. -/
def stdUniformMaxOrderRatio (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  if hn : 0 < n then (((stdUniformMaxOrderIdx hn x : ℕ) + 1 : ℝ) / (n : ℝ)) else 0

theorem stdUniformMaxOrderRatio_def (n : ℕ) (x : Fin n → ℝ) :
    stdUniformMaxOrderRatio n x =
      if hn : 0 < n then (((stdUniformMaxOrderIdx hn x : ℕ) + 1 : ℝ) / (n : ℝ)) else 0 := by
  rfl

@[simp, grind =]
theorem stdUniformMaxOrderRatio_zero (x : Fin 0 → ℝ) :
    stdUniformMaxOrderRatio 0 x = 0 := by
  simp [stdUniformMaxOrderRatio_def]

@[simp, grind =]
theorem stdUniformMaxOrderRatio_of_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    stdUniformMaxOrderRatio n x =
      (((stdUniformMaxOrderIdx hn x : ℕ) + 1 : ℝ) / (n : ℝ)) := by
  rw [stdUniformMaxOrderRatio_def, dite_eq_left hn]

/-- For `0 < n`, `stdUniformMaxOrderRatio n x` lies in `(0, 1]`. -/
theorem stdUniformMaxOrderRatio_mem_Ioc {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    stdUniformMaxOrderRatio n x ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [stdUniformMaxOrderRatio_of_pos hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨by positivity, (div_le_one hn_pos).mpr ?_⟩
  exact_mod_cast (stdUniformMaxOrderIdx hn x).isLt

/-- Borel measurability of `stdUniformMaxOrderRatio n : (Fin n → ℝ) → ℝ` for every `n : ℕ`. -/
@[fun_prop]
theorem measurable_stdUniformMaxOrderRatio (n : ℕ) :
    Measurable (stdUniformMaxOrderRatio n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [funext stdUniformMaxOrderRatio_zero]
    exact measurable_const
  · have hfn : stdUniformMaxOrderRatio n =
        fun x : Fin n → ℝ ↦ (((stdUniformMaxOrderIdx hn x : ℕ) + 1 : ℝ) / (n : ℝ)) :=
      funext (stdUniformMaxOrderRatio_of_pos hn)
    rw [hfn]
    have hcast : Measurable fun k : Fin n ↦ (((k : ℕ) + 1 : ℝ) / (n : ℝ)) :=
      measurable_of_countable _
    exact hcast.comp (measurable_stdUniformMaxOrderIdx hn)

/-- Compatibility between `ProbabilityTheory.genInvCdf` applied to `empiricalCdfOfFintype` and
`MeasureTheory.Measure.quantile` of `empiricalMeasureOfFintype`. -/
theorem genInvCdf_empiricalCdfOfFintype_eq_quantile {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (u : ℝ) :
    genInvCdf (@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x) u =
      (@empiricalMeasureOfFintype ℝ _ (Fin n) _ ⟨⟨0, hn⟩⟩ x : Measure ℝ).quantile u := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [empiricalCdfOfFintype_def, ← genInvCdf_cdf]

/-- **Deterministic quantile identity $F_n^{-1}((k + 1) / n) = X_{k + 1 : n}$**: for every
`0 < n`, every sample `x : Fin n → ℝ` (even with ties), and every `k : Fin n`, evaluating the
empirical quantile function at `((k : ℕ) + 1) / n` recovers the `k`-th order statistic, proved
under standard Lean axioms. -/
theorem genInvCdf_empiricalCdfOfFintype_div_orderStatistic {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) (k : Fin n) :
    genInvCdf (@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x)
      (((k : ℕ) + 1 : ℝ) / (n : ℝ)) = TauCeti.orderStatistic k x := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [genInvCdf_apply]
  have hset : {t : ℝ | (((k : ℕ) + 1 : ℝ) / (n : ℝ)) ≤
      @empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x t} =
      Set.Ici (TauCeti.orderStatistic k x) := by
    ext t
    rw [Set.mem_ofPred_eq, Set.mem_Ici, empiricalCdfOfFintype_apply, Fintype.card_fin,
      sum_indicator_Iic_eq_card, inv_mul_eq_div, div_le_div_iff_of_pos_right hn_pos,
      TauCeti.orderStatistic_le_iff]
    constructor
    · intro hle
      have hnat : (k : ℕ) + 1 ≤ #{i : Fin n | x i ≤ t} := by exact_mod_cast hle
      omega
    · intro hlt
      exact_mod_cast (Nat.add_one_le_iff.mpr hlt)
  rw [hset, csInf_Ici]

/-- **Empirical quantile identity $F_n^{-1}(r / n) = X_{r : n} = \tau_n$**: on `(0, 1)^n`
(`0 < n`), evaluating the empirical quantile function at `stdUniformMaxOrderRatio n x` equals
`stdUniformMaxLoc n x`, proved under standard Lean axioms. -/
theorem genInvCdf_empiricalCdfOfFintype_maxOrderRatio {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    genInvCdf (@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x) (stdUniformMaxOrderRatio n x) =
      stdUniformMaxLoc n x := by
  rw [stdUniformMaxOrderRatio_of_pos hn, genInvCdf_empiricalCdfOfFintype_div_orderStatistic hn,
    stdUniformMaxLoc_eq_orderStatistic_maxOrderIdx hn hx]

/-- **Forward empirical-CDF identity $F_n(\tau_n) = r / n$ almost surely**: for mutually
independent $\mathrm{Uniform}(0, 1)$ observations (`0 < n`), $F_n(X_{r:n}) = r / n$ holds almost
surely under standard Lean axioms. -/
theorem ae_empiricalCdfOfFintype_maxLoc_eq_maxOrderRatio
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P,
      @empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ (fun i ↦ X i ω)
        (stdUniformMaxLoc n (fun i ↦ X i ω)) =
        stdUniformMaxOrderRatio n (fun i ↦ X i ω) := by
  filter_upwards [ae_empiricalCdfOfFintype_stdUniformMaxLoc hn hX_indep hX_law] with ω hω
  rwa [stdUniformMaxOrderRatio_of_pos hn]

/-- For every `0 < n`, `x : Fin n → ℝ`, and `u ∈ (0, 1]`, the empirical quantile
`genInvCdf (empiricalCdfOfFintype x) u` is attained at one of the sample coordinates `x i`. -/
theorem exists_eq_genInvCdf_empiricalCdfOfFintype {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ i : Fin n,
      genInvCdf (@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x) u = x i := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let F := @empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ u ≤ F (x i)
  obtain ⟨i_max, -, hi_max⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hF_max : F (x i_max) = 1 := by
    rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
    have hsum : (∑ j : Fin n, (Set.Iic (x i_max)).indicator (1 : ℝ → ℝ) (x j)) = (n : ℝ) := by
      have h1 : ∀ j : Fin n, (Set.Iic (x i_max)).indicator (1 : ℝ → ℝ) (x j) = 1 := fun j ↦
        Set.indicator_of_mem (hi_max j (Finset.mem_univ j)) _
      simp [h1]
    rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]
  have hS_ne : S.Nonempty := ⟨i_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF_max ▸ hu.2⟩⟩
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image S x hS_ne
  refine ⟨i₀, ?_⟩
  rw [genInvCdf_apply]
  have hmem : x i₀ ∈ {t : ℝ | u ≤ F t} := (Finset.mem_filter.mp hi₀_mem).2
  have hlb : ∀ t ∈ {t : ℝ | u ≤ F t}, x i₀ ≤ t := by
    intro t ht
    change u ≤ F t at ht
    let T : Finset (Fin n) := Finset.univ.filter fun j ↦ x j ≤ t
    have hT_ne : T.Nonempty := by
      by_contra hT_emp
      rw [Finset.not_nonempty_iff_eq_empty] at hT_emp
      have hFt0 : F t = 0 := by
        rw [empiricalCdfOfFintype_apply, Fintype.card_fin, sum_indicator_Iic_eq_card]
        change (n : ℝ)⁻¹ * ((T.card : ℕ) : ℝ) = 0
        simp [hT_emp]
      linarith [hu.1, ht]
    obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image T x hT_ne
    have hj₀_le_t : x j₀ ≤ t := (Finset.mem_filter.mp hj₀_mem).2
    have hF_eq : F (x j₀) = F t := by
      refine le_antisymm (monotone_empiricalCdfOfFintype x hj₀_le_t) ?_
      rw [empiricalCdfOfFintype_apply, empiricalCdfOfFintype_apply]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
      by_cases hjt : x j ≤ t
      · have hjj₀ : x j ≤ x j₀ := hj₀_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjt⟩)
        simp [hjt, hjj₀]
      · by_cases hjj₀ : x j ≤ x j₀ <;> simp [hjt, hjj₀]
    have hj₀_S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hF_eq.symm ▸ ht⟩
    exact (hi₀_min j₀ hj₀_S).trans hj₀_le_t
  exact le_antisymm (csInf_le ⟨x i₀, hlb⟩ hmem) (le_csInf ⟨x i₀, hmem⟩ hlb)

/-- **Almost-sure refutation of the transposed quantile equation $r / n = F_n^{-1}(X_{r:n})$**:
for every `0 < n` and any mutually independent $\mathrm{Uniform}(0, 1)$ random variables
$X_0, \dots, X_{n - 1}$, $r / n \neq F_n^{-1}(X_{r:n})$ holds $P$-almost surely, proved under
standard Lean axioms. -/
theorem ae_maxOrderRatio_ne_genInvCdf_orderStatistic
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P,
      stdUniformMaxOrderRatio n (fun i ↦ X i ω) ≠
        genInvCdf (@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ (fun i ↦ X i ω))
          (TauCeti.orderStatistic (stdUniformMaxOrderIdx hn (fun i ↦ X i ω))
            (fun i ↦ X i ω)) := by
  let _ : NullSingletonClass (uniformMeasure (0 : ℝ) 1) := by
    rw [uniformMeasure_eq_withDensity]; infer_instance
  have hae_grid : ∀ᵐ ω ∂P, ∀ (i k : Fin n),
      X i ω ≠ (((k : ℕ) + 1 : ℝ) / (n : ℝ)) := by
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ ?_
    let c : ℝ := (((k : ℕ) + 1 : ℝ) / (n : ℝ))
    have hnull : P {ω | X i ω = c} = 0 := by
      have hpre : {ω | X i ω = c} = X i ⁻¹' {c} := rfl
      rw [hpre, ← Measure.map_apply_of_aemeasurable (hX_law i).aemeasurable
        (measurableSet_singleton c), (hX_law i).map_eq]
      exact measure_singleton c
    exact ae_iff.mpr (by simpa using hnull)
  filter_upwards [ae_strictMono_and_score_ne hX_indep hX_law, hae_grid] with ω hω hgrid heq
  have hu_Ioo : TauCeti.orderStatistic (stdUniformMaxOrderIdx hn (fun i ↦ X i ω))
      (fun i ↦ X i ω) ∈ Set.Ioo (0 : ℝ) 1 :=
    orderStatistic_mem_Ioo hω.1 _
  obtain ⟨i, hi⟩ := exists_eq_genInvCdf_empiricalCdfOfFintype hn (fun j ↦ X j ω)
    ⟨hu_Ioo.1, hu_Ioo.2.le⟩
  rw [stdUniformMaxOrderRatio_of_pos hn, hi] at heq
  exact hgrid i (stdUniformMaxOrderIdx hn (fun j ↦ X j ω)) heq.symm

/-- **Probability-zero counterexample to $r / n = F_n^{-1}(X_{r:n})$**: under all standing
assumptions of the paper (`0 < n`, mutually independent $\mathrm{Uniform}(0, 1)$ observations),
$\mathbb{P}(r / n = F_n^{-1}(X_{r:n})) = 0$, proved under standard Lean axioms. -/
theorem probReal_maxOrderRatio_eq_genInvCdf_orderStatistic_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P) :
    P.real {ω |
      stdUniformMaxOrderRatio n (fun i ↦ X i ω) =
        genInvCdf (@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ (fun i ↦ X i ω))
          (TauCeti.orderStatistic (stdUniformMaxOrderIdx hn (fun i ↦ X i ω))
            (fun i ↦ X i ω))} = 0 := by
  have hnull : P {ω |
      stdUniformMaxOrderRatio n (fun i ↦ X i ω) =
        genInvCdf (@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ (fun i ↦ X i ω))
          (TauCeti.orderStatistic (stdUniformMaxOrderIdx hn (fun i ↦ X i ω))
            (fun i ↦ X i ω))} = 0 := by
    simpa [Classical.not_not] using
      ae_iff.mp (ae_maxOrderRatio_ne_genInvCdf_orderStatistic hn hX_indep hX_law)
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

/-- Concrete $n = 2$ realization on `unifPi 2` certifying that the literal printed identity
$r / 2 = F_2^{-1}(X_{r:2})$ has probability `0` on $\mathrm{Uniform}(0, 1)^{\otimes 2}$ while its
repaired form $F_2^{-1}(r / 2) = \tau_2$ holds almost surely, proved under standard Lean axioms. -/
theorem unifPi_two_maxOrderRatio_eq_genInvCdf_eq_zero :
    (unifPi 2).real {x : Fin 2 → ℝ |
      stdUniformMaxOrderRatio 2 x =
        genInvCdf (@empiricalCdfOfFintype (Fin 2) _ ⟨⟨0, by decide⟩⟩ x)
          (TauCeti.orderStatistic (stdUniformMaxOrderIdx (by decide : 0 < 2) x) x)} = 0 ∧
    (∀ᵐ x ∂(unifPi 2),
      genInvCdf (@empiricalCdfOfFintype (Fin 2) _ ⟨⟨0, by decide⟩⟩ x)
        (stdUniformMaxOrderRatio 2 x) = stdUniformMaxLoc 2 x) := by
  have hlaw : ∀ i : Fin 2, HasLaw (fun x : Fin 2 → ℝ ↦ x i) (uniformMeasure 0 1) (unifPi 2) :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin 2 ↦ uniformMeasure 0 1) i).hasLaw
  have hindep : iIndepFun (fun (i : Fin 2) (x : Fin 2 → ℝ) ↦ x i) (unifPi 2) :=
    (iIndepFun_iff_hasLaw_pi_pi hlaw).mpr HasLaw.id
  refine ⟨probReal_maxOrderRatio_eq_genInvCdf_orderStatistic_eq_zero (by decide) hindep hlaw, ?_⟩
  filter_upwards [ae_strictMono_and_score_ne hindep hlaw] with x hx
  exact genInvCdf_empiricalCdfOfFintype_maxOrderRatio (by decide) hx.1

end RatioAndQuantileIdentities

/-! ### 2. Uniform convergence of $F_n^{-1}$ on $(0, 1)$ and vanishing of $r / n - \tau_n$ -/

section UniformQuantileAndCoupling

private lemma cdf_uniformMeasure_zero_one_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    cdf (uniformMeasure (0 : ℝ) 1) t = t := by
  rw [cdf_uniformMeasure zero_lt_one t]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simp
    · simp [ht0.not_ge, ht1.not_ge]

private lemma kolmogorovSmirnovDist_fintype_succ_eq {m : ℕ} (z : ℕ → ℝ) :
    kolmogorovSmirnovDist
      (@empiricalMeasureOfFintype ℝ _ (Fin (m + 1)) _ ⟨⟨0, Nat.succ_pos m⟩⟩
        (fun i : Fin (m + 1) ↦ z i.1) : Measure ℝ)
      (uniformMeasure (0 : ℝ) 1) =
    kolmogorovSmirnovDist
      (empiricalMeasure z m : Measure ℝ) (uniformMeasure (0 : ℝ) 1) := by
  let _ : Nonempty (Fin (m + 1)) := ⟨⟨0, Nat.succ_pos m⟩⟩
  rw [kolmogorovSmirnovDist_def, kolmogorovSmirnovDist_def]
  congr 1
  ext y
  refine exists_congr fun t ↦ ?_
  rw [← empiricalCdfOfFintype_def, ← empiricalCdf_def, empiricalCdf_eq_empiricalCdfOfFintype]

/-- **Deterministic Kolmogorov–Smirnov bound on the uniform empirical quantile function**: for
every `0 < n`, every sample `x : Fin n → ℝ` in `(0, 1)`, and every `u ∈ (0, 1]`,
$$|F_n^{-1}(u) - u| \le d_{\mathrm{KS}}(\hat{\mu}_n, \mathrm{Uniform}(0, 1)),$$
proved under standard Lean axioms. -/
theorem abs_genInvCdf_empiricalCdfOfFintype_sub_le {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    |genInvCdf (@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x) u - u| ≤
      kolmogorovSmirnovDist
        (@empiricalMeasureOfFintype ℝ _ (Fin n) _ ⟨⟨0, hn⟩⟩ x : Measure ℝ)
        (uniformMeasure (0 : ℝ) 1) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let F := @empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x
  set ε := kolmogorovSmirnovDist
    (@empiricalMeasureOfFintype ℝ _ (Fin n) _ ⟨⟨0, hn⟩⟩ x : Measure ℝ)
    (uniformMeasure (0 : ℝ) 1)
  have hε_nn : 0 ≤ ε := kolmogorovSmirnovDist_nonneg _ _
  have hF_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, |F t - t| ≤ ε := by
    intro t ht
    have hks := abs_cdf_sub_le_kolmogorovSmirnovDist
      (@empiricalMeasureOfFintype ℝ _ (Fin n) _ ⟨⟨0, hn⟩⟩ x : Measure ℝ)
      (uniformMeasure (0 : ℝ) 1) t
    rwa [← empiricalCdfOfFintype_def, cdf_uniformMeasure_zero_one_of_mem_Icc ht] at hks
  have hF_zero_of_nonpos : ∀ t ≤ (0 : ℝ), F t = 0 := by
    intro t ht
    rw [empiricalCdfOfFintype_apply]
    have hsum0 : (∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (x i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem
        (fun hmem ↦ by linarith [Set.mem_Iic.mp hmem, (hx i).1]) _
    rw [hsum0, mul_zero]
  have hF_one : F 1 = 1 := by
    rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
    have hsum1 : (∑ i : Fin n, (Set.Iic (1 : ℝ)).indicator (1 : ℝ → ℝ) (x i)) = (n : ℝ) := by
      have h1 : ∀ i : Fin n, (Set.Iic (1 : ℝ)).indicator (1 : ℝ → ℝ) (x i) = 1 := fun i ↦
        Set.indicator_of_mem (hx i).2.le _
      simp [h1]
    rw [hsum1, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]
  have hmem1 : (1 : ℝ) ∈ {t : ℝ | u ≤ F t} := by
    change u ≤ F 1
    rw [hF_one]
    exact hu.2
  have hbdd : BddBelow {t : ℝ | u ≤ F t} := by
    refine ⟨0, fun t ht ↦ ?_⟩
    by_contra! hlt
    have h0 : F t = 0 := hF_zero_of_nonpos t hlt.le
    change u ≤ F t at ht
    linarith [hu.1]
  change |genInvCdf F u - u| ≤ ε
  rw [genInvCdf_apply, abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · rcases le_or_gt (u + ε) 1 with huε | huε
    · have hmem_uε : u + ε ∈ {t : ℝ | u ≤ F t} := by
        have habs := abs_le.mp (hF_diff (u + ε) ⟨by linarith [hu.1], huε⟩)
        change u ≤ F (u + ε)
        linarith [habs.1]
      linarith [csInf_le hbdd hmem_uε]
    · linarith [csInf_le hbdd hmem1]
  · have hlb : u - ε ≤ sInf {t : ℝ | u ≤ F t} := by
      refine le_csInf ⟨1, hmem1⟩ fun t ht ↦ ?_
      change u ≤ F t at ht
      have ht_pos : 0 < t := by
        by_contra! hle
        linarith [hu.1, hF_zero_of_nonpos t hle]
      rcases le_or_gt t 1 with ht1 | ht1
      · have habs := abs_le.mp (hF_diff t ⟨ht_pos.le, ht1⟩)
        linarith [habs.2]
      · linarith [hu.2]
    linarith

/-- On `(0, 1)^n` (`0 < n`), `|r / n - τ_n|` is bounded by the Kolmogorov–Smirnov distance
`d_KS(μ̂_n, Uniform(0, 1))`. -/
theorem abs_maxOrderRatio_sub_maxLoc_le_kolmogorovSmirnovDist {n : ℕ} (hn : 0 < n)
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    |stdUniformMaxOrderRatio n x - stdUniformMaxLoc n x| ≤
      kolmogorovSmirnovDist
        (@empiricalMeasureOfFintype ℝ _ (Fin n) _ ⟨⟨0, hn⟩⟩ x : Measure ℝ)
        (uniformMeasure (0 : ℝ) 1) := by
  rw [← genInvCdf_empiricalCdfOfFintype_maxOrderRatio hn hx, abs_sub_comm]
  exact abs_genInvCdf_empiricalCdfOfFintype_sub_le hn hx (stdUniformMaxOrderRatio_mem_Ioc hn x)

private lemma ae_tendsto_ks_and_mem_Ioo_iid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P,
      (∀ i : ℕ, X i ω ∈ Set.Ioo (0 : ℝ) 1) ∧
      Tendsto (fun m : ℕ ↦
        kolmogorovSmirnovDist
          (empiricalMeasure (fun i ↦ X i ω) m : Measure ℝ)
          (uniformMeasure (0 : ℝ) 1)) atTop (𝓝 0) := by
  let X' : ℕ → Ω → ℝ := fun i ↦ (hX_law i).aemeasurable.mk (X i)
  have hX'_meas : ∀ i, Measurable (X' i) := fun i ↦ (hX_law i).aemeasurable.measurable_mk
  have hX'_ae_eq : ∀ i, X' i =ᵐ[P] X i := fun i ↦ ((hX_law i).aemeasurable.ae_eq_mk).symm
  have hX'_map : ∀ i, P.map (X' i) = uniformMeasure 0 1 := fun i ↦
    (Measure.map_congr (hX'_ae_eq i)).trans (hX_law i).map_eq
  have hX'_pair : Pairwise fun i j ↦ IndepFun (X' i) (X' j) P := fun i j hij ↦
    (hX_indep.indepFun hij).congr (hX'_ae_eq i).symm (hX'_ae_eq j).symm
  have hae_eq_all : ∀ᵐ ω ∂P, ∀ i : ℕ, X' i ω = X i ω := ae_all_iff.mpr hX'_ae_eq
  have hae_Ioo : ∀ᵐ ω ∂P, ∀ i : ℕ, X i ω ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have hnull : P {ω | X i ω ∉ Set.Ioo (0 : ℝ) 1} = 0 := by
      have hpre : {ω | X i ω ∉ Set.Ioo (0 : ℝ) 1} = X i ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ := rfl
      rw [hpre, ← Measure.map_apply_of_aemeasurable (hX_law i).aemeasurable
        measurableSet_Ioo.compl, (hX_law i).map_eq]
      exact ae_iff.mp ae_mem_Ioo_uniformMeasure
    exact ae_iff.mpr hnull
  filter_upwards [hae_Ioo, hae_eq_all,
    tendsto_kolmogorovSmirnovDist_empiricalMeasure_ae hX'_meas hX'_map hX'_pair]
    with ω hIoo heq hks
  refine ⟨hIoo, ?_⟩
  have hfun : (fun i ↦ X i ω) = fun i ↦ X' i ω := funext fun i ↦ (heq i).symm
  rwa [hfun]

/-- **Almost-sure uniform convergence of the uniform empirical quantile function $F_n^{-1}$ on
`(0, 1]`** (and `(0, 1)`) to the identity for any i.i.d. sequence of $\mathrm{Uniform}(0, 1)$
random variables, proved under standard Lean axioms. -/
theorem ae_tendstoUniformlyOn_genInvCdf_empiricalCdf_Ioc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P,
      TendstoUniformlyOn
        (fun m u ↦ genInvCdf (empiricalCdf (fun i ↦ X i ω) m) u)
        id atTop (Set.Ioc (0 : ℝ) 1) := by
  filter_upwards [ae_tendsto_ks_and_mem_Ioo_iid hX_indep hX_law] with ω ⟨hIoo, hks⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hks.eventually (gt_mem_nhds hε)] with m hm u hu
  rw [Real.dist_eq, abs_sub_comm, empiricalCdf_eq_empiricalCdfOfFintype]
  have hle := abs_genInvCdf_empiricalCdfOfFintype_sub_le (Nat.zero_lt_succ m)
    (fun i : Fin (m + 1) ↦ hIoo i.1) hu
  rw [kolmogorovSmirnovDist_fintype_succ_eq (fun i ↦ X i ω)] at hle
  exact hle.trans_lt hm

/-- **Almost-sure uniform convergence of $F_n^{-1}$ on `(0, 1)` to the identity** for an i.i.d.
sequence of $\mathrm{Uniform}(0, 1)$ random variables, proved under standard Lean axioms. -/
theorem ae_tendstoUniformlyOn_genInvCdf_empiricalCdf_Ioo
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P,
      TendstoUniformlyOn
        (fun m u ↦ genInvCdf (empiricalCdf (fun i ↦ X i ω) m) u)
        id atTop (Set.Ioo (0 : ℝ) 1) := by
  filter_upwards [ae_tendstoUniformlyOn_genInvCdf_empiricalCdf_Ioc hX_indep hX_law] with ω hω
  exact hω.mono Set.Ioo_subset_Ioc_self

/-- **Almost-sure vanishing of $r_n / n - \tau_n$** for an i.i.d. sequence of
$\mathrm{Uniform}(0, 1)$ random variables, proved under standard Lean axioms. -/
theorem ae_tendsto_maxOrderRatio_sub_maxLoc_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun n : ℕ ↦ stdUniformMaxOrderRatio n (fun i : Fin n ↦ X i.1 ω) -
          stdUniformMaxLoc n (fun i : Fin n ↦ X i.1 ω))
        atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_ks_and_mem_Ioo_iid hX_indep hX_law] with ω ⟨hIoo, hks⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  refine squeeze_zero_norm (fun m ↦ ?_) hks
  rw [Real.norm_eq_abs]
  have hle := abs_maxOrderRatio_sub_maxLoc_le_kolmogorovSmirnovDist (Nat.zero_lt_succ m)
    (fun i : Fin (m + 1) ↦ hIoo i.1)
  rwa [kolmogorovSmirnovDist_fintype_succ_eq (fun i ↦ X i ω)] at hle

/-- **Convergence in probability $|r_n / n - \tau_n| \xrightarrow{\mathbb{P}_n} 0$** for general
row-wise independent $\mathrm{Uniform}(0, 1)$ arrays across arbitrary probability spaces, proved
under standard Lean axioms. -/
theorem tendsto_probReal_abs_maxOrderRatio_sub_maxLoc_ge
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Fin n → Ω n → ℝ}
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_law : ∀ n i, HasLaw (X n i) (uniformMeasure 0 1) (P n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n ↦ (P n).real
        {ω | ε ≤ |stdUniformMaxOrderRatio n (fun i ↦ X n i ω) -
          stdUniformMaxLoc n (fun i ↦ X n i ω)|})
      atTop (𝓝 0) := by
  let P_inf : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1
  let U : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hU_indep : iIndepFun U P_inf :=
    iIndepFun_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1)
  have hU_law : ∀ i, HasLaw (U i) (uniformMeasure 0 1) P_inf := fun i ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1) i).hasLaw
  have hae_diff := ae_tendsto_maxOrderRatio_sub_maxLoc_zero hU_indep hU_law
  have hmeas_diff : ∀ n : ℕ, Measurable fun x : Fin n → ℝ ↦
      |stdUniformMaxOrderRatio n x - stdUniformMaxLoc n x| := fun n ↦
    continuous_abs.measurable.comp
      ((measurable_stdUniformMaxOrderRatio n).sub (measurable_stdUniformMaxLoc n))
  have hin_meas : TendstoInMeasure P_inf
      (fun (n : ℕ) (ω : ℕ → ℝ) ↦
        stdUniformMaxOrderRatio n (fun i : Fin n ↦ ω i.1) -
          stdUniformMaxLoc n (fun i : Fin n ↦ ω i.1))
      atTop (fun _ ↦ (0 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (((measurable_stdUniformMaxOrderRatio n).sub (measurable_stdUniformMaxLoc n)).comp
        (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply i.1)).aestronglyMeasurable)
      hae_diff
  have hlim_dist := (tendstoInMeasure_iff_measureReal_dist.mp hin_meas) ε hε
  have hlim_real : Tendsto
      (fun n ↦ P_inf.real
        {ω : ℕ → ℝ | ε ≤ |stdUniformMaxOrderRatio n (fun i : Fin n ↦ ω i.1) -
          stdUniformMaxLoc n (fun i : Fin n ↦ ω i.1)|})
      atTop (𝓝 0) := by
    simpa only [Real.dist_eq, sub_zero] using hlim_dist
  refine hlim_real.congr fun n ↦ ?_
  have hVec_n : HasLaw (fun ω (i : Fin n) ↦ X n i ω) (unifPi n) (P n) :=
    (hX_indep n).hasLaw_pi (hX_law n)
  have hVec_inf : HasLaw (fun (ω : ℕ → ℝ) (i : Fin n) ↦ ω i.1) (unifPi n) P_inf :=
    (hU_indep.precomp Fin.val_injective).hasLaw_pi (fun i ↦ hU_law i.1)
  let E : Set (Fin n → ℝ) :=
    {x | ε ≤ |stdUniformMaxOrderRatio n x - stdUniformMaxLoc n x|}
  have hE_meas : MeasurableSet E := (hmeas_diff n) measurableSet_Ici
  exact (hVec_inf.measureReal_eq hE_meas).trans (hVec_n.measureReal_eq hE_meas).symm

end UniformQuantileAndCoupling

/-! ### 3. Asymptotic limit $r / n \xrightarrow{\mathcal{D}} Z$ and joint asymptotic independence -/

section MaximizerIndexLimits

/-- **Asymptotic joint distribution and independence for $(r / n, a_n V_n - b_n)$**: combining
Slutsky's theorem with the joint limit of $(\tau_n, a_n V_n - b_n)$ yields
$(r / n, a_n V_n - b_n) \xrightarrow{\mathcal{D}} (Z, Y)$ for independent $Z \sim
\mathrm{Bernoulli}(1 / 2)$ and $Y \sim \mathrm{Gumbel}(\log 2, 1)$. -/
theorem tendstoInDistribution_maxOrderRatio_and_jaeschke
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → ℝ}
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_law : ∀ n i, HasLaw (X n i) (uniformMeasure 0 1) (P n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z Y : Ω' → ℝ} (hZ_meas : AEMeasurable Z P')
    (hZ1 : P'.real {ω' | Z ω' = 1} = 1 / 2)
    (hZ0 : P'.real {ω' | Z ω' = 0} = 1 / 2)
    (hY_law : HasLaw Y (gumbelMeasure (Real.log 2) 1) P')
    (hZY_indep : IndepFun Z Y P') :
    TendstoInDistribution
      (fun n ω ↦
        (stdUniformMaxOrderRatio n (fun i ↦ X n i ω),
          jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n))
      atTop (fun ω' ↦ (Z ω', Y ω')) P P' := by
  have htau := tendstoInDistribution_maxLoc_and_jaeschke
    hX_indep hX_law hZ_meas hZ1 hZ0 hY_law hZY_indep
  refine tendstoInDistribution_of_tendsto_measure_dist_ge htau
    (fun n ↦ ((measurable_stdUniformMaxOrderRatio n).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ (hX_law n i).aemeasurable)).prodMk
      (aemeasurable_jaeschke_stat (fun i ↦ (hX_law n i).aemeasurable)))
    fun ε hε ↦ ?_
  refine (tendsto_probReal_abs_maxOrderRatio_sub_maxLoc_ge hX_indep hX_law hε).congr fun n ↦ ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Prod.dist_eq, dist_self, Real.dist_eq]
  rw [max_eq_left (abs_nonneg _)]

/-- **Distributional convergence $r / n \xrightarrow{\mathcal{D}} Z$**: as $n \to \infty$, the
normalized maximizing order-statistic index $r / n$ converges in distribution to any random
variable $Z$ satisfying $\mathbb{P}'(Z = 1) = \mathbb{P}'(Z = 0) = 1 / 2$. -/
theorem tendstoInDistribution_stdUniformMaxOrderRatio
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → ℝ}
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_law : ∀ n i, HasLaw (X n i) (uniformMeasure 0 1) (P n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ_meas : AEMeasurable Z P')
    (hZ1 : P'.real {ω' | Z ω' = 1} = 1 / 2)
    (hZ0 : P'.real {ω' | Z ω' = 0} = 1 / 2) :
    TendstoInDistribution
      (fun n ω ↦ stdUniformMaxOrderRatio n (fun i : Fin n ↦ X n i ω))
      atTop Z P P' := by
  have htau := tendstoInDistribution_stdUniformMaxLoc hX_indep hX_law hZ_meas hZ1 hZ0
  refine tendstoInDistribution_of_tendsto_measure_dist_ge htau
    (fun n ↦ (measurable_stdUniformMaxOrderRatio n).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ (hX_law n i).aemeasurable))
    fun ε hε ↦ ?_
  refine (tendsto_probReal_abs_maxOrderRatio_sub_maxLoc_ge hX_indep hX_law hε).congr fun n ↦ ?_
  rfl

/-- Single-space i.i.d. specialization of `tendstoInDistribution_stdUniformMaxOrderRatio`: for an
i.i.d. sequence $(X_i)_{i \in \mathbb{N}}$ of $\mathrm{Uniform}(0, 1)$ random variables on
$(\Omega, P)$, $r_n / n \xrightarrow{\mathcal{D}} Z$ as $n \to \infty$. -/
theorem tendstoInDistribution_stdUniformMaxOrderRatio_iid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ_meas : AEMeasurable Z P')
    (hZ1 : P'.real {ω' | Z ω' = 1} = 1 / 2)
    (hZ0 : P'.real {ω' | Z ω' = 0} = 1 / 2) :
    TendstoInDistribution
      (fun n ω ↦ stdUniformMaxOrderRatio n (fun i : Fin n ↦ X i.1 ω))
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_stdUniformMaxOrderRatio
    (fun _ ↦ hX_indep.precomp Fin.val_injective) (fun _ i ↦ hX_law i.1) hZ_meas hZ1 hZ0

/-- **Pointwise joint cumulative distribution limit for $(r / n, a_n V_n - b_n)$**: for every
$x \in \mathbb{R} \setminus \{0\}$ and $y \in \mathbb{R}$,
$$\lim_{n \to \infty} \mathbb{P}_n(r / n \le x,\, a_n V_n - b_n \le y)
  = \mathbb{P}'(Z \le x) \exp(-2 e^{-y})
  = \mathbb{P}'(Z \le x)\,\mathbb{P}'(Y \le y).$$ -/
theorem tendsto_probReal_maxOrderRatio_and_jaeschke_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → ℝ}
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_law : ∀ n i, HasLaw (X n i) (uniformMeasure 0 1) (P n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z Y : Ω' → ℝ} (hZ_meas : AEMeasurable Z P')
    (hZ1 : P'.real {ω' | Z ω' = 1} = 1 / 2)
    (hZ0 : P'.real {ω' | Z ω' = 0} = 1 / 2)
    (hY_law : HasLaw Y (gumbelMeasure (Real.log 2) 1) P')
    {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    Tendsto
      (fun n ↦ (P n).real
        {ω | stdUniformMaxOrderRatio n (fun i ↦ X n i ω) ≤ x ∧
          jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n ≤ y})
      atTop (𝓝 (P'.real {ω' | Z ω' ≤ x} * Real.exp (-2 * Real.exp (-y)))) ∧
      P'.real {ω' | Z ω' ≤ x} * Real.exp (-2 * Real.exp (-y)) =
        P'.real {ω' | Z ω' ≤ x} * P'.real {ω' | Y ω' ≤ y} := by
  obtain ⟨_, hfac⟩ :=
    tendsto_probReal_maxLoc_and_jaeschke_le hX_indep hX_law hZ_meas hZ1 hZ0 hY_law hx y
  have hZ_law : HasLaw Z stdBernoulliHalfMeasure P' :=
    hasLaw_stdBernoulliHalfMeasure_iff.mpr ⟨hZ_meas, hZ1, hZ0⟩
  have hZ_cdf : P'.real {ω' | Z ω' ≤ x} =
      if x < 0 then 0 else if x < 1 then 1 / 2 else 1 :=
    (hZ_law.measureReal_eq (p := fun t : ℝ ↦ t ≤ x) measurableSet_Iic).trans
      (stdBernoulliHalfMeasure_real_Iic x)
  refine ⟨?_, hfac⟩
  rw [hZ_cdf]
  split_ifs with hx0 hx1
  · rw [zero_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hemp : {ω | stdUniformMaxOrderRatio n (fun i ↦ X n i ω) ≤ x ∧
        jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n ≤ y} =
        ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, _⟩
      linarith [(stdUniformMaxOrderRatio_mem_Ioc hn (fun i ↦ X n i ω)).1, hx0]
    rw [hemp, measureReal_empty]
  · have hx_pos : 0 < x := lt_of_le_of_ne (le_of_not_gt hx0) hx.symm
    let δ : ℝ := min x (1 - x) / 2
    have hδ_pos : 0 < δ := half_pos (lt_min hx_pos (sub_pos.mpr hx1))
    have hx_sub : x - δ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨?_, by linarith⟩
      have hle : δ ≤ x / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      linarith
    have hx_add : x + δ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨by linarith, ?_⟩
      have hle : δ ≤ (1 - x) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      linarith
    have hlow_tau := tendsto_probReal_maxLoc_and_jaeschke_le_of_mem_Ioo hX_indep hX_law hx_sub y
    have hhigh_tau := tendsto_probReal_maxLoc_and_jaeschke_le_of_mem_Ioo hX_indep hX_law hx_add y
    have hdiff := tendsto_probReal_abs_maxOrderRatio_sub_maxLoc_ge hX_indep hX_law hδ_pos
    have hlow : Tendsto
        (fun n ↦
          (P n).real {ω | stdUniformMaxLoc n (fun i ↦ X n i ω) ≤ x - δ ∧
              jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n ≤ y} -
            (P n).real {ω | δ ≤ |stdUniformMaxOrderRatio n (fun i ↦ X n i ω) -
              stdUniformMaxLoc n (fun i ↦ X n i ω)|})
        atTop (𝓝 ((1 / 2 : ℝ) * Real.exp (-2 * Real.exp (-y)))) := by
      simpa only [sub_zero] using hlow_tau.sub hdiff
    have hhigh : Tendsto
        (fun n ↦
          (P n).real {ω | stdUniformMaxLoc n (fun i ↦ X n i ω) ≤ x + δ ∧
              jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n ≤ y} +
            (P n).real {ω | δ ≤ |stdUniformMaxOrderRatio n (fun i ↦ X n i ω) -
              stdUniformMaxLoc n (fun i ↦ X n i ω)|})
        atTop (𝓝 ((1 / 2 : ℝ) * Real.exp (-2 * Real.exp (-y)))) := by
      simpa only [add_zero] using hhigh_tau.add hdiff
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh (fun n ↦ ?_) (fun n ↦ ?_)
    · have hsub : {ω | stdUniformMaxLoc n (fun i ↦ X n i ω) ≤ x - δ ∧
          jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n ≤ y} ⊆
          {ω | stdUniformMaxOrderRatio n (fun i ↦ X n i ω) ≤ x ∧
            jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n ≤ y} ∪
          {ω | δ ≤ |stdUniformMaxOrderRatio n (fun i ↦ X n i ω) -
            stdUniformMaxLoc n (fun i ↦ X n i ω)|} := by
        intro ω hω
        rw [Set.mem_ofPred_eq] at hω
        by_cases hd : δ ≤ |stdUniformMaxOrderRatio n (fun i ↦ X n i ω) -
            stdUniformMaxLoc n (fun i ↦ X n i ω)|
        · exact Or.inr hd
        · push Not at hd
          left
          exact ⟨by linarith [(abs_lt.mp hd).2, hω.1], hω.2⟩
      have hle_u := (measureReal_mono (μ := P n) hsub).trans (measureReal_union_le _ _)
      linarith
    · have hsub : {ω | stdUniformMaxOrderRatio n (fun i ↦ X n i ω) ≤ x ∧
          jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n ≤ y} ⊆
          {ω | stdUniformMaxLoc n (fun i ↦ X n i ω) ≤ x + δ ∧
            jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n ≤ y} ∪
          {ω | δ ≤ |stdUniformMaxOrderRatio n (fun i ↦ X n i ω) -
            stdUniformMaxLoc n (fun i ↦ X n i ω)|} := by
        intro ω hω
        rw [Set.mem_ofPred_eq] at hω
        by_cases hd : δ ≤ |stdUniformMaxOrderRatio n (fun i ↦ X n i ω) -
            stdUniformMaxLoc n (fun i ↦ X n i ω)|
        · exact Or.inr hd
        · push Not at hd
          left
          exact ⟨by linarith [(abs_lt.mp hd).1, hω.1], hω.2⟩
      exact (measureReal_mono (μ := P n) hsub).trans (measureReal_union_le _ _)
  · rw [one_mul]
    have hx_ge1 : 1 ≤ x := le_of_not_gt hx1
    refine (cdf_tendsto_jaeschke_weighted_empirical_supremum_limit
      (k := id) tendsto_id hX_indep hX_law y).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [id]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨(stdUniformMaxOrderRatio_mem_Ioc hn (fun i ↦ X n i ω)).2.trans hx_ge1, h⟩,
      fun h ↦ h.2⟩

/-- **Concrete intended-domain joint realization for the normalized maximizing index**: on
$(\mathbb{R}^{\mathbb{N}}, \mathrm{Uniform}(0, 1)^{\otimes \mathbb{N}})$ and
$(\mathbb{R} \times \mathbb{R}, \mathrm{Bernoulli}(1/2) \otimes \mathrm{Gumbel}(\log 2, 1))$,
$F_n^{-1}$ converges uniformly on $(0, 1)$ to `id` almost surely, $r_n / n - \tau_n \to 0$ almost
surely, $r_n / n \xrightarrow{\mathcal{D}} Z$, and
$(r_n / n, a_n V_n - b_n) \xrightarrow{\mathcal{D}} (Z, Y)$. -/
theorem exists_maximizer_index_limit_witness :
    let P_inf : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1
    let U : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    let P_lim : Measure (ℝ × ℝ) := stdBernoulliHalfMeasure.prod (gumbelMeasure (Real.log 2) 1)
    let Z : ℝ × ℝ → ℝ := Prod.fst
    let Y : ℝ × ℝ → ℝ := Prod.snd
    iIndepFun U P_inf ∧
      (∀ i, HasLaw (U i) (uniformMeasure 0 1) P_inf) ∧
      (∀ᵐ ω ∂P_inf,
        TendstoUniformlyOn
          (fun m u ↦ genInvCdf (empiricalCdf (fun i ↦ U i ω) m) u)
          id atTop (Set.Ioo (0 : ℝ) 1)) ∧
      (∀ᵐ ω ∂P_inf,
        Tendsto
          (fun n : ℕ ↦ stdUniformMaxOrderRatio n (fun i : Fin n ↦ U i.1 ω) -
            stdUniformMaxLoc n (fun i : Fin n ↦ U i.1 ω))
          atTop (𝓝 0)) ∧
      TendstoInDistribution
        (fun n ω ↦ stdUniformMaxOrderRatio n (fun i : Fin n ↦ U i.1 ω))
        atTop Z (fun _ ↦ P_inf) P_lim ∧
      TendstoInDistribution
        (fun n ω ↦
          (stdUniformMaxOrderRatio n (fun i : Fin n ↦ U i.1 ω),
            jaeschkeScale n * stdUniformEmpiricalSup n (fun i : Fin n ↦ U i.1 ω) -
              jaeschkeShift n))
        atTop (fun p ↦ (Z p, Y p)) (fun _ ↦ P_inf) P_lim := by
  intro P_inf U P_lim Z Y
  have _ : IsProbabilityMeasure P_inf := inferInstance
  have _ : IsProbabilityMeasure P_lim := inferInstance
  have hU_indep : iIndepFun U P_inf :=
    iIndepFun_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1)
  have hU_law : ∀ i, HasLaw (U i) (uniformMeasure 0 1) P_inf := fun i ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1) i).hasLaw
  have hZ_law : HasLaw Z stdBernoulliHalfMeasure P_lim := measurePreserving_fst.hasLaw
  have hY_law : HasLaw Y (gumbelMeasure (Real.log 2) 1) P_lim := measurePreserving_snd.hasLaw
  obtain ⟨hZ_meas, hZ1, hZ0⟩ := hasLaw_stdBernoulliHalfMeasure_iff.mp hZ_law
  have hZY_indep : IndepFun Z Y P_lim :=
    (indepFun_iff_hasLaw_prodMk_prod hZ_law hY_law).mpr HasLaw.id
  exact ⟨hU_indep, hU_law,
    ae_tendstoUniformlyOn_genInvCdf_empiricalCdf_Ioo hU_indep hU_law,
    ae_tendsto_maxOrderRatio_sub_maxLoc_zero hU_indep hU_law,
    tendstoInDistribution_stdUniformMaxOrderRatio_iid hU_indep hU_law hZ_meas hZ1 hZ0,
    tendstoInDistribution_maxOrderRatio_and_jaeschke
      (fun _ ↦ hU_indep.precomp Fin.val_injective) (fun _ i ↦ hU_law i.1)
      hZ_meas hZ1 hZ0 hY_law hZY_indep⟩

end MaximizerIndexLimits

end Papers.arxiv_2512_17674
