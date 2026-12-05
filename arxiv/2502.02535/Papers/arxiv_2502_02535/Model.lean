module

/- Source paper attribution (adapted work):
Title: Criticality conditions in the Derrida-Retaux model with a random number of terms
Authors: Alexey Lotnikov, Anna Kotova
Source: arXiv:2502.02535 (v1), https://arxiv.org/abs/2502.02535
Journal: Zapiski Nauchnykh Seminarov POMI, 2024, Vol. 535, pp. 141-149
Copyright: Copyright (c) 2025 Alexey Lotnikov, Anna Kotova
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Probability.BranchingProcess.Semigroup
public import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Derrida–Retaux Model with a Random Number of Terms and Free Energy

This module formalizes the law-level recurrence, random-sum sample-space bridge, first-moment
inequalities, monotonicity of normalized expectations, and free energy $Q$ for the Derrida–Retaux
model with a random number of terms (`arXiv:2502.02535v1`, Section 1.1).

Given tax parameter $a \in \mathbb{N}$, initial energy law $\mu_0$ on $\mathbb{N}$, and
branching-count law $\nu$ on $\mathbb{N}$, the one-step transition maps a law $\mu$ to the
pushforward of `ProbabilityTheory.compoundRandomSumMeasure` $\nu\;\mu$ under $k \mapsto k - a$
(corresponding to $(X_n^{(1)} + \dots + X_n^{(N_{n+1})} - a)^+$). Under finite first moments,
$\nu(\{0\}) = 0$, and $\nu_{\mathbb{R}}((1, \infty)) > 0$, the sequences
$\mathbb{E}[X_n] / (\mathbb{E}[N])^n$ and $(\mathbb{E}[X_n] - a / (\mathbb{E}[N] - 1)) /
(\mathbb{E}[N])^n$ are respectively antitone and monotone, converging to the free energy $Q$.

## Main declarations

- `Papers.arxiv_2502_02535.derridaRetauxStep`: one-step transition law on $\mathbb{N}$ sending
  $\mu$ to
  the pushforward of $\mathcal{C}(\nu, \mu)$ under $k \mapsto k - a$.
- `Papers.arxiv_2502_02535.derridaRetauxLaw`: $n$-step law sequence $X_n$ starting from $\mu_0$.
- `Papers.arxiv_2502_02535.nat_sub_eq_max_sub_cast`: identification of truncated natural
  subtraction with
  the positive part $((k : \mathbb{R}) - (a : \mathbb{R}))^+$.
- `Papers.arxiv_2502_02535.hasLaw_derridaRetauxStep_of_iIndepFun`,
  `Papers.arxiv_2502_02535.hasLaw_derridaRetauxStep_posPart_of_iIndepFun`: sample-space
  realization of the
  Derrida–Retaux recurrence via `ProbabilityTheory.iIndepFun.hasLaw_sum_range_bind`.
- `Papers.arxiv_2502_02535.hasFiniteOffspringMean_of_ae_le`,
  `Papers.arxiv_2502_02535.ae_one_le_of_singleton_zero_eq_zero`,
  `Papers.arxiv_2502_02535.one_lt_offspringMean_of_singleton_zero_eq_zero`,
  `Papers.arxiv_2502_02535.one_lt_bound_of_singleton_zero_eq_zero_of_ae_le`: finite-mean and
  strict
  supercriticality criteria for the count law $\nu$.
- `Papers.arxiv_2502_02535.offspringMean_ν_mul_sub_le_offspringMean_derridaRetauxStep`,
  `Papers.arxiv_2502_02535.offspringMean_derridaRetauxStep_le`: one-step expectation sandwich.
- `Papers.arxiv_2502_02535.antitone_offspringMean_derridaRetauxLaw_div_pow`,
  `Papers.arxiv_2502_02535.monotone_offspringMean_derridaRetauxLaw_sub_div_pow`: monotonicity of
  the
  upper and lower normalized first-moment sequences.
- `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy`: free energy $Q = \inf_n \mathbb{E}[X_n] /
  (\mathbb{E}[N])^n$, with limit, zero-energy mean bound, and bounded-mean vanishing results.

## Source correspondence

- `main.tex`, Section 1.1:
  - `\label{1}`: `Papers.arxiv_2502_02535.derridaRetauxStep`,
    `Papers.arxiv_2502_02535.derridaRetauxLaw`,
    `Papers.arxiv_2502_02535.nat_sub_eq_max_sub_cast`,
    `Papers.arxiv_2502_02535.hasLaw_derridaRetauxStep_of_iIndepFun`,
    `Papers.arxiv_2502_02535.hasLaw_derridaRetauxStep_posPart_of_iIndepFun`.
  - `\label{2}`:
    `Papers.arxiv_2502_02535.offspringMean_ν_mul_sub_le_offspringMean_derridaRetauxStep`,
    `Papers.arxiv_2502_02535.offspringMean_derridaRetauxStep_le`,
    `Papers.arxiv_2502_02535.antitone_offspringMean_derridaRetauxLaw_div_pow`,
    `Papers.arxiv_2502_02535.monotone_offspringMean_derridaRetauxLaw_sub_div_pow`,
    `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy`,
    `Papers.arxiv_2502_02535.tendsto_offspringMean_derridaRetauxLaw_div_pow`,
    `Papers.arxiv_2502_02535.tendsto_offspringMean_derridaRetauxLaw_sub_div_pow`,
    `offspringMean_derridaRetauxLaw_le_of_derridaRetauxFreeEnergy_eq_zero`,
    `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_eq_zero_of_bddAbove`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2502_02535

open ProbabilityTheory

/-! ### 1. One-step transition law, recurrence, and random-sum bridge -/

section StepAndLaw

/-- One-step Derrida–Retaux transition law on $\mathbb{N}$ with tax $a \in \mathbb{N}$ and
random summand count law $\nu$, mapping an offspring law $\mu$ to the pushforward of
$\mathcal{C}(\nu, \mu)$ under $k \mapsto k - a$. -/
def derridaRetauxStep (a : ℕ) (ν μ : Measure ℕ) : Measure ℕ :=
  (compoundRandomSumMeasure ν μ).map (· - a)

/-- Definitional unfolding of `Papers.arxiv_2502_02535.derridaRetauxStep`. -/
theorem derridaRetauxStep_def (a : ℕ) (ν μ : Measure ℕ) :
    derridaRetauxStep a ν μ = (compoundRandomSumMeasure ν μ).map (· - a) := rfl

/-- Evaluation of `Papers.arxiv_2502_02535.derridaRetauxStep` on an arbitrary subset $A \subseteq
\mathbb{N}$. -/
@[simp, grind =]
theorem derridaRetauxStep_apply (a : ℕ) (ν μ : Measure ℕ) (A : Set ℕ) :
    derridaRetauxStep a ν μ A =
      compoundRandomSumMeasure ν μ ((fun k : ℕ ↦ k - a) ⁻¹' A) := by
  rw [derridaRetauxStep_def, Measure.map_apply .of_discrete .of_discrete]

/-- When $\nu$ and $\mu$ are probability measures on $\mathbb{N}$,
`Papers.arxiv_2502_02535.derridaRetauxStep` preserves the probability-measure property. -/
instance instIsProbabilityMeasureDerridaRetauxStep (a : ℕ) (ν μ : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (derridaRetauxStep a ν μ) where
  measure_univ := by rw [derridaRetauxStep_apply, preimage_univ, measure_univ]

/-- Closure of `ProbabilityTheory.HasFiniteOffspringMean` under
`Papers.arxiv_2502_02535.derridaRetauxStep`. -/
instance instHasFiniteOffspringMeanDerridaRetauxStep (a : ℕ) (ν μ : Measure ℕ)
    [HasFiniteOffspringMean ν] [HasFiniteOffspringMean μ] :
    HasFiniteOffspringMean (derridaRetauxStep a ν μ) where
  toIsProbabilityMeasure := inferInstance
  integrable_natCast := by
    rw [derridaRetauxStep_def]
    refine (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aemeasurable).mpr ?_
    have hsum : HasFiniteOffspringMean (compoundRandomSumMeasure ν μ) := inferInstance
    refine hsum.integrable_natCast.mono' (measurable_of_countable _).aestronglyMeasurable ?_
    refine Eventually.of_forall fun k ↦ ?_
    simp only [Function.comp_apply, Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_le]
    exact Nat.sub_le k a

/-- The $n$-step Derrida–Retaux law on $\mathbb{N}$ with tax $a \in \mathbb{N}$, initial law
$\mu_0$, and random summand count law $\nu$. -/
def derridaRetauxLaw (a : ℕ) (μ₀ ν : Measure ℕ) : ℕ → Measure ℕ
  | 0 => μ₀
  | n + 1 => derridaRetauxStep a ν (derridaRetauxLaw a μ₀ ν n)

/-- At step $n = 0$, `Papers.arxiv_2502_02535.derridaRetauxLaw` equals the initial law $\mu_0$. -/
@[simp, grind =]
theorem derridaRetauxLaw_zero (a : ℕ) (μ₀ ν : Measure ℕ) :
    derridaRetauxLaw a μ₀ ν 0 = μ₀ := rfl

/-- One-step recursion for `Papers.arxiv_2502_02535.derridaRetauxLaw`:
$X_{n+1}$ has law `Papers.arxiv_2502_02535.derridaRetauxStep` $a\;\nu$ applied to the law of
$X_n$. -/
@[simp, grind =]
theorem derridaRetauxLaw_succ (a : ℕ) (μ₀ ν : Measure ℕ) (n : ℕ) :
    derridaRetauxLaw a μ₀ ν (n + 1) = derridaRetauxStep a ν (derridaRetauxLaw a μ₀ ν n) := rfl

/-- When $\mu_0$ and $\nu$ are probability measures on $\mathbb{N}$,
`Papers.arxiv_2502_02535.derridaRetauxLaw` is a probability measure at every step $n$. -/
instance instIsProbabilityMeasureDerridaRetauxLaw (a : ℕ) (μ₀ ν : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν] (n : ℕ) :
    IsProbabilityMeasure (derridaRetauxLaw a μ₀ ν n) := by
  induction n with
  | zero => rw [derridaRetauxLaw_zero]; infer_instance
  | succ n ih => rw [derridaRetauxLaw_succ]; infer_instance

/-- Closure of `ProbabilityTheory.HasFiniteOffspringMean` under
`Papers.arxiv_2502_02535.derridaRetauxLaw` for every step $n$. -/
instance instHasFiniteOffspringMeanDerridaRetauxLaw (a : ℕ) (μ₀ ν : Measure ℕ)
    [HasFiniteOffspringMean μ₀] [HasFiniteOffspringMean ν] (n : ℕ) :
    HasFiniteOffspringMean (derridaRetauxLaw a μ₀ ν n) := by
  induction n with
  | zero => rw [derridaRetauxLaw_zero]; infer_instance
  | succ n ih => rw [derridaRetauxLaw_succ]; infer_instance

/-- Real cast of truncated natural subtraction equals the positive part of the real difference:
`((k - a : ℕ) : ℝ) = max ((k : ℝ) - (a : ℝ)) 0`. -/
theorem nat_sub_eq_max_sub_cast (k a : ℕ) : ((k - a : ℕ) : ℝ) = max ((k : ℝ) - (a : ℝ)) 0 := by
  by_cases h : a ≤ k
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · have hlt : k < a := Nat.lt_of_not_ge h
    rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr hlt.le))]

/-- If $(X_i)_{i \in \mathbb{N}}$ are independent random variables with common law $\mu$ and
$N$ is an independent $\mathbb{N}$-valued count with law $\nu$, then
$\left(\sum_{i < N} X_i\right) - a$ has law `Papers.arxiv_2502_02535.derridaRetauxStep`
$a\;\nu\;\mu$. -/
theorem hasLaw_derridaRetauxStep_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν μ : Measure ℕ} {X : ℕ → Ω → ℕ} {N : Ω → ℕ} (a : ℕ)
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P) (hN : HasLaw N ν P)
    (hNX : IndepFun N (fun ω i ↦ X i ω) P) :
    HasLaw (fun ω ↦ (∑ i ∈ Finset.range (N ω), X i ω) - a) (derridaRetauxStep a ν μ) P := by
  have hsum : HasLaw (fun ω ↦ ∑ i ∈ Finset.range (N ω), X i ω)
      (compoundRandomSumMeasure ν μ) P := by
    rw [compoundRandomSumMeasure_def]
    exact hindep.hasLaw_sum_range_bind hX hN hNX
  rw [derridaRetauxStep_def]
  exact (hasLaw_map (measurable_of_countable (fun k : ℕ ↦ k - a)).aemeasurable).fun_comp hsum

/-- Real positive-part form of `Papers.arxiv_2502_02535.hasLaw_derridaRetauxStep_of_iIndepFun`:
$\left(\sum_{i < N} X_i - a\right)^+$ has law
`(derridaRetauxStep a ν μ).map (Nat.cast : ℕ → ℝ)`. -/
theorem hasLaw_derridaRetauxStep_posPart_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν μ : Measure ℕ} {X : ℕ → Ω → ℕ} {N : Ω → ℕ} (a : ℕ)
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P) (hN : HasLaw N ν P)
    (hNX : IndepFun N (fun ω i ↦ X i ω) P) :
    HasLaw (fun ω ↦ max (((∑ i ∈ Finset.range (N ω), X i ω : ℕ) : ℝ) - (a : ℝ)) 0)
      ((derridaRetauxStep a ν μ).map (Nat.cast : ℕ → ℝ)) P := by
  have hstep := hasLaw_derridaRetauxStep_of_iIndepFun a hindep hX hN hNX
  have hcast : HasLaw (fun ω ↦ (((∑ i ∈ Finset.range (N ω), X i ω) - a : ℕ) : ℝ))
      ((derridaRetauxStep a ν μ).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable).fun_comp hstep
  simpa only [nat_sub_eq_max_sub_cast] using hcast

end StepAndLaw

/-! ### 2. Count-law moment and supercriticality criteria -/

section CountLawBounds

/-- A probability measure $\nu$ on $\mathbb{N}$ that is almost surely bounded above by $M \in
\mathbb{R}$ has finite offspring mean. -/
theorem hasFiniteOffspringMean_of_ae_le {ν : Measure ℕ} [IsProbabilityMeasure ν] {M : ℝ}
    (hM : ∀ᵐ k : ℕ ∂ν, (k : ℝ) ≤ M) : HasFiniteOffspringMean ν where
  toIsProbabilityMeasure := inferInstance
  integrable_natCast := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable M ?_
    filter_upwards [hM] with k hk
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg k)] using hk

/-- If $\nu(\{0\}) = 0$, then $k \ge 1$ holds $\nu$-almost everywhere on $\mathbb{N}$. -/
theorem ae_one_le_of_singleton_zero_eq_zero {ν : Measure ℕ} (hν0 : ν {0} = 0) :
    ∀ᵐ k : ℕ ∂ν, 1 ≤ k := by
  rw [ae_iff]
  have hset : {k : ℕ | ¬ 1 ≤ k} = {0} := by
    ext k
    simp [Nat.one_le_iff_ne_zero]
  rw [hset, hν0]

/-- If $\nu$ has finite offspring mean, $\nu(\{0\}) = 0$, and $\nu_{\mathbb{R}}((1, \infty)) > 0$,
then `ProbabilityTheory.offspringMean` $\nu > 1$. -/
theorem one_lt_offspringMean_of_singleton_zero_eq_zero {ν : Measure ℕ}
    [hν : HasFiniteOffspringMean ν] (hν0 : ν {0} = 0) (hν1 : 0 < ν.real (Set.Ioi 1)) :
    1 < offspringMean ν := by
  have h1 : ∀ᵐ k : ℕ ∂ν, (1 : ℝ) ≤ (k : ℝ) := by
    filter_upwards [ae_one_le_of_singleton_zero_eq_zero hν0] with k hk
    exact_mod_cast hk
  have hsub_nn : ∀ᵐ k : ℕ ∂ν, 0 ≤ (k : ℝ) - 1 := by
    filter_upwards [h1] with k hk
    linarith
  have hsub_int : Integrable (fun k : ℕ ↦ (k : ℝ) - 1) ν :=
    hν.integrable_natCast.sub (integrable_const 1)
  have hset_le : ν.real (Set.Ioi 1) ≤ ∫ k : ℕ in Set.Ioi 1, ((k : ℝ) - 1) ∂ν := by
    have hconst : ν.real (Set.Ioi 1) = ∫ _ : ℕ in Set.Ioi 1, (1 : ℝ) ∂ν := by
      simp
    rw [hconst]
    refine setIntegral_mono_on (integrable_const 1).integrableOn hsub_int.integrableOn
      .of_discrete fun k hk ↦ ?_
    have hk2 : (2 : ℕ) ≤ k := hk
    have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hle_tot : ∫ k : ℕ in Set.Ioi 1, ((k : ℝ) - 1) ∂ν ≤ ∫ k : ℕ, ((k : ℝ) - 1) ∂ν :=
    setIntegral_le_integral hsub_int hsub_nn
  have htot : ∫ k : ℕ, ((k : ℝ) - 1) ∂ν = offspringMean ν - 1 := by
    rw [integral_sub hν.integrable_natCast (integrable_const 1), integral_const,
      probReal_univ, smul_eq_mul, mul_one, ← offspringMean_def]
  linarith

/-- If a measure $\nu$ on $\mathbb{N}$ satisfies $\nu_{\mathbb{R}}((1, \infty)) > 0$
and $k \le M$ $\nu$-almost everywhere, then $1 < M$. -/
theorem one_lt_bound_of_singleton_zero_eq_zero_of_ae_le {ν : Measure ℕ} {M : ℝ}
    (hν1 : 0 < ν.real (Set.Ioi 1)) (hM : ∀ᵐ k : ℕ ∂ν, (k : ℝ) ≤ M) : 1 < M := by
  have hpos : 0 < ν (Set.Ioi 1) :=
    (ENNReal.toReal_pos_iff.mp (by rw [← measureReal_def]; exact hν1)).1
  have hne : ∃ k : ℕ, k ∈ Set.Ioi (1 : ℕ) ∧ (k : ℝ) ≤ M := by
    by_contra! hnot
    have hle : ν (Set.Ioi 1) ≤ ν {k : ℕ | ¬ (k : ℝ) ≤ M} :=
      measure_mono fun k hk ↦ not_le.mpr (hnot k hk)
    rw [ae_iff.mp hM] at hle
    exact absurd (lt_of_lt_of_le hpos hle) (lt_irrefl 0)
  obtain ⟨k, hk1, hkM⟩ := hne
  have hk_gt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  linarith

end CountLawBounds

/-! ### 3. Expectation inequalities, monotonicity, and free energy -/

section MomentsAndFreeEnergy

private lemma integrable_sub_cast_compoundRandomSumMeasure (a : ℕ) (ν μ : Measure ℕ)
    [HasFiniteOffspringMean ν] [HasFiniteOffspringMean μ] :
    Integrable (fun k : ℕ ↦ ((k - a : ℕ) : ℝ)) (compoundRandomSumMeasure ν μ) := by
  have hstep : HasFiniteOffspringMean (derridaRetauxStep a ν μ) := inferInstance
  have hm := hstep.integrable_natCast
  rw [derridaRetauxStep_def] at hm
  exact (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable).mp hm

private lemma offspringMean_derridaRetauxStep_eq (a : ℕ) (ν μ : Measure ℕ) :
    offspringMean (derridaRetauxStep a ν μ) =
      ∫ k : ℕ, ((k - a : ℕ) : ℝ) ∂compoundRandomSumMeasure ν μ := by
  rw [offspringMean_def, derridaRetauxStep_def,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]

/-- Under finite first moments for $\nu$ and $\mu$, one Derrida–Retaux step satisfies
`offspringMean ν * offspringMean μ - a ≤ offspringMean (derridaRetauxStep a ν μ)`. -/
theorem offspringMean_ν_mul_sub_le_offspringMean_derridaRetauxStep (a : ℕ) (ν μ : Measure ℕ)
    [HasFiniteOffspringMean ν] [HasFiniteOffspringMean μ] :
    offspringMean ν * offspringMean μ - (a : ℝ) ≤ offspringMean (derridaRetauxStep a ν μ) := by
  have hcrs : HasFiniteOffspringMean (compoundRandomSumMeasure ν μ) := inferInstance
  have hsub_int : Integrable (fun k : ℕ ↦ (k : ℝ) - (a : ℝ)) (compoundRandomSumMeasure ν μ) :=
    hcrs.integrable_natCast.sub (integrable_const (a : ℝ))
  have hstep_int := integrable_sub_cast_compoundRandomSumMeasure a ν μ
  rw [offspringMean_derridaRetauxStep_eq]
  calc
    offspringMean ν * offspringMean μ - (a : ℝ)
        = offspringMean (compoundRandomSumMeasure ν μ) - (a : ℝ) := by
          rw [offspringMean_compoundRandomSumMeasure]
    _ = ∫ k : ℕ, ((k : ℝ) - (a : ℝ)) ∂compoundRandomSumMeasure ν μ := by
          rw [integral_sub hcrs.integrable_natCast (integrable_const (a : ℝ)), integral_const,
            probReal_univ, smul_eq_mul, one_mul, ← offspringMean_def]
    _ ≤ ∫ k : ℕ, ((k - a : ℕ) : ℝ) ∂compoundRandomSumMeasure ν μ := by
          refine integral_mono hsub_int hstep_int fun k ↦ ?_
          rw [nat_sub_eq_max_sub_cast]
          exact le_max_left _ _

/-- Under finite first moments for $\nu$ and $\mu$, one Derrida–Retaux step satisfies
`offspringMean (derridaRetauxStep a ν μ) ≤ offspringMean ν * offspringMean μ`. -/
theorem offspringMean_derridaRetauxStep_le (a : ℕ) (ν μ : Measure ℕ)
    [HasFiniteOffspringMean ν] [HasFiniteOffspringMean μ] :
    offspringMean (derridaRetauxStep a ν μ) ≤ offspringMean ν * offspringMean μ := by
  have hcrs : HasFiniteOffspringMean (compoundRandomSumMeasure ν μ) := inferInstance
  have hstep_int := integrable_sub_cast_compoundRandomSumMeasure a ν μ
  rw [offspringMean_derridaRetauxStep_eq]
  calc
    ∫ k : ℕ, ((k - a : ℕ) : ℝ) ∂compoundRandomSumMeasure ν μ
        ≤ ∫ k : ℕ, (k : ℝ) ∂compoundRandomSumMeasure ν μ := by
          refine integral_mono hstep_int hcrs.integrable_natCast fun k ↦ ?_
          exact_mod_cast Nat.sub_le k a
    _ = offspringMean ν * offspringMean μ := by
          rw [← offspringMean_def, offspringMean_compoundRandomSumMeasure]

/-- Under finite first moments, $\nu(\{0\}) = 0$, and $\nu_{\mathbb{R}}((1, \infty)) > 0$, the
normalized expectation sequence $n \mapsto \mathbb{E}[X_n] / (\mathbb{E}[N])^n$ is antitone. -/
theorem antitone_offspringMean_derridaRetauxLaw_div_pow (a : ℕ) (μ₀ ν : Measure ℕ)
    [HasFiniteOffspringMean μ₀] [HasFiniteOffspringMean ν]
    (hν0 : ν {0} = 0) (hν1 : 0 < ν.real (Set.Ioi 1)) :
    Antitone fun n : ℕ ↦ offspringMean (derridaRetauxLaw a μ₀ ν n) / (offspringMean ν) ^ n := by
  have hm : 1 < offspringMean ν := one_lt_offspringMean_of_singleton_zero_eq_zero hν0 hν1
  have hm0 : 0 < offspringMean ν := by linarith
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [derridaRetauxLaw_succ, pow_succ]
  have hle := offspringMean_derridaRetauxStep_le a ν (derridaRetauxLaw a μ₀ ν n)
  calc
    offspringMean (derridaRetauxStep a ν (derridaRetauxLaw a μ₀ ν n)) /
        ((offspringMean ν) ^ n * offspringMean ν)
        ≤ (offspringMean ν * offspringMean (derridaRetauxLaw a μ₀ ν n)) /
            ((offspringMean ν) ^ n * offspringMean ν) :=
          div_le_div_of_nonneg_right hle (by positivity)
    _ = offspringMean (derridaRetauxLaw a μ₀ ν n) / (offspringMean ν) ^ n := by
          rw [mul_comm ((offspringMean ν) ^ n), mul_div_mul_left _ _ hm0.ne']

/-- Under finite first moments, $\nu(\{0\}) = 0$, and $\nu_{\mathbb{R}}((1, \infty)) > 0$, the
shifted normalized expectation sequence
$n \mapsto (\mathbb{E}[X_n] - a / (\mathbb{E}[N] - 1)) / (\mathbb{E}[N])^n$ is monotone. -/
theorem monotone_offspringMean_derridaRetauxLaw_sub_div_pow (a : ℕ) (μ₀ ν : Measure ℕ)
    [HasFiniteOffspringMean μ₀] [HasFiniteOffspringMean ν]
    (hν0 : ν {0} = 0) (hν1 : 0 < ν.real (Set.Ioi 1)) :
    Monotone fun n : ℕ ↦
      (offspringMean (derridaRetauxLaw a μ₀ ν n) - (a : ℝ) / (offspringMean ν - 1)) /
        (offspringMean ν) ^ n := by
  have hm : 1 < offspringMean ν := one_lt_offspringMean_of_singleton_zero_eq_zero hν0 hν1
  have hm0 : 0 < offspringMean ν := by linarith
  have hm1 : 0 < offspringMean ν - 1 := by linarith
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [derridaRetauxLaw_succ, pow_succ]
  have hle := offspringMean_ν_mul_sub_le_offspringMean_derridaRetauxStep a ν
    (derridaRetauxLaw a μ₀ ν n)
  have halg : (offspringMean (derridaRetauxLaw a μ₀ ν n) - (a : ℝ) / (offspringMean ν - 1)) /
        (offspringMean ν) ^ n =
      (offspringMean ν * offspringMean (derridaRetauxLaw a μ₀ ν n) - (a : ℝ) -
          (a : ℝ) / (offspringMean ν - 1)) /
        ((offspringMean ν) ^ n * offspringMean ν) := by
    have hp : (offspringMean ν) ^ n ≠ 0 := pow_ne_zero n hm0.ne'
    have h1 : offspringMean ν - 1 ≠ 0 := hm1.ne'
    field_simp [hm0.ne', hp, h1]
    ring
  rw [halg]
  refine div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- The Derrida–Retaux free energy
$Q = \inf_{n \in \mathbb{N}} \mathbb{E}[X_n] / (\mathbb{E}[N])^n$. -/
def derridaRetauxFreeEnergy (a : ℕ) (μ₀ ν : Measure ℕ) : ℝ :=
  ⨅ n : ℕ, offspringMean (derridaRetauxLaw a μ₀ ν n) / (offspringMean ν) ^ n

/-- Definitional unfolding of `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy`. -/
theorem derridaRetauxFreeEnergy_def (a : ℕ) (μ₀ ν : Measure ℕ) :
    derridaRetauxFreeEnergy a μ₀ ν =
      ⨅ n : ℕ, offspringMean (derridaRetauxLaw a μ₀ ν n) / (offspringMean ν) ^ n := rfl

private lemma bddBelow_derridaRetaux_div_pow (a : ℕ) (μ₀ ν : Measure ℕ) :
    BddBelow
      (Set.range fun n : ℕ ↦
        offspringMean (derridaRetauxLaw a μ₀ ν n) / (offspringMean ν) ^ n) :=
  ⟨0, Set.forall_mem_range.mpr fun n ↦
    div_nonneg (offspringMean_nonneg _) (pow_nonneg (offspringMean_nonneg _) n)⟩

/-- `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy` is always nonnegative. -/
theorem derridaRetauxFreeEnergy_nonneg (a : ℕ) (μ₀ ν : Measure ℕ) :
    0 ≤ derridaRetauxFreeEnergy a μ₀ ν := by
  rw [derridaRetauxFreeEnergy_def]
  exact Real.iInf_nonneg fun n ↦
    div_nonneg (offspringMean_nonneg _) (pow_nonneg (offspringMean_nonneg _) n)

/-- `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy` is bounded above by every normalized
expectation
$\mathbb{E}[X_n] / (\mathbb{E}[N])^n$. -/
theorem derridaRetauxFreeEnergy_le (a : ℕ) (μ₀ ν : Measure ℕ) (n : ℕ) :
    derridaRetauxFreeEnergy a μ₀ ν ≤
      offspringMean (derridaRetauxLaw a μ₀ ν n) / (offspringMean ν) ^ n := by
  rw [derridaRetauxFreeEnergy_def]
  exact ciInf_le (bddBelow_derridaRetaux_div_pow a μ₀ ν) n

/-- A uniform lower bound on $\mathbb{E}[X_n] / (\mathbb{E}[N])^n$ bounds
`Papers.arxiv_2502_02535.derridaRetauxFreeEnergy` below. -/
theorem le_derridaRetauxFreeEnergy {a : ℕ} {μ₀ ν : Measure ℕ} {c : ℝ}
    (h : ∀ n : ℕ, c ≤ offspringMean (derridaRetauxLaw a μ₀ ν n) / (offspringMean ν) ^ n) :
    c ≤ derridaRetauxFreeEnergy a μ₀ ν := by
  rw [derridaRetauxFreeEnergy_def]
  exact le_ciInf h

/-- Under finite first moments, $\nu(\{0\}) = 0$, and $\nu_{\mathbb{R}}((1, \infty)) > 0$, the
normalized expectation sequence converges downward: $\mathbb{E}[X_n] / (\mathbb{E}[N])^n
\downarrow Q$. -/
theorem tendsto_offspringMean_derridaRetauxLaw_div_pow (a : ℕ) (μ₀ ν : Measure ℕ)
    [HasFiniteOffspringMean μ₀] [HasFiniteOffspringMean ν]
    (hν0 : ν {0} = 0) (hν1 : 0 < ν.real (Set.Ioi 1)) :
    Tendsto
      (fun n : ℕ ↦ offspringMean (derridaRetauxLaw a μ₀ ν n) / (offspringMean ν) ^ n)
      atTop (𝓝 (derridaRetauxFreeEnergy a μ₀ ν)) := by
  rw [derridaRetauxFreeEnergy_def]
  exact tendsto_atTop_ciInf
    (antitone_offspringMean_derridaRetauxLaw_div_pow a μ₀ ν hν0 hν1)
    (bddBelow_derridaRetaux_div_pow a μ₀ ν)

/-- Under finite first moments, $\nu(\{0\}) = 0$, and $\nu_{\mathbb{R}}((1, \infty)) > 0$, the
shifted normalized expectation sequence converges upward:
$(\mathbb{E}[X_n] - a / (\mathbb{E}[N] - 1)) / (\mathbb{E}[N])^n \uparrow Q$. -/
theorem tendsto_offspringMean_derridaRetauxLaw_sub_div_pow (a : ℕ) (μ₀ ν : Measure ℕ)
    [HasFiniteOffspringMean μ₀] [HasFiniteOffspringMean ν]
    (hν0 : ν {0} = 0) (hν1 : 0 < ν.real (Set.Ioi 1)) :
    Tendsto
      (fun n : ℕ ↦
        (offspringMean (derridaRetauxLaw a μ₀ ν n) - (a : ℝ) / (offspringMean ν - 1)) /
          (offspringMean ν) ^ n)
      atTop (𝓝 (derridaRetauxFreeEnergy a μ₀ ν)) := by
  have hm : 1 < offspringMean ν := one_lt_offspringMean_of_singleton_zero_eq_zero hν0 hν1
  have hinv_nn : 0 ≤ (offspringMean ν)⁻¹ := inv_nonneg.mpr (by linarith)
  have hinv_lt : (offspringMean ν)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hm
  have hpow : Tendsto (fun n : ℕ ↦ ((offspringMean ν)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt
  have htail : Tendsto
      (fun n : ℕ ↦ ((a : ℝ) / (offspringMean ν - 1)) * ((offspringMean ν)⁻¹) ^ n)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul ((a : ℝ) / (offspringMean ν - 1))
  have hdiff := (tendsto_offspringMean_derridaRetauxLaw_div_pow a μ₀ ν hν0 hν1).sub htail
  have heq : (fun n : ℕ ↦
        offspringMean (derridaRetauxLaw a μ₀ ν n) / (offspringMean ν) ^ n -
          ((a : ℝ) / (offspringMean ν - 1)) * ((offspringMean ν)⁻¹) ^ n) =
      fun n : ℕ ↦
        (offspringMean (derridaRetauxLaw a μ₀ ν n) - (a : ℝ) / (offspringMean ν - 1)) /
          (offspringMean ν) ^ n := by
    funext n
    rw [inv_pow, ← div_eq_mul_inv, sub_div]
  rw [heq, sub_zero] at hdiff
  exact hdiff

/-- Under finite first moments, $\nu(\{0\}) = 0$, and $\nu_{\mathbb{R}}((1, \infty)) > 0$, if
$Q = 0$ then every step satisfies $\mathbb{E}[X_n] \le a / (\mathbb{E}[N] - 1)$. -/
theorem offspringMean_derridaRetauxLaw_le_of_derridaRetauxFreeEnergy_eq_zero (a : ℕ)
    (μ₀ ν : Measure ℕ) [HasFiniteOffspringMean μ₀] [HasFiniteOffspringMean ν]
    (hν0 : ν {0} = 0) (hν1 : 0 < ν.real (Set.Ioi 1))
    (hQ : derridaRetauxFreeEnergy a μ₀ ν = 0) (n : ℕ) :
    offspringMean (derridaRetauxLaw a μ₀ ν n) ≤ (a : ℝ) / (offspringMean ν - 1) := by
  have hm : 1 < offspringMean ν := one_lt_offspringMean_of_singleton_zero_eq_zero hν0 hν1
  have hm0 : 0 < offspringMean ν := by linarith
  have hle :
      (offspringMean (derridaRetauxLaw a μ₀ ν n) - (a : ℝ) / (offspringMean ν - 1)) /
        (offspringMean ν) ^ n ≤ derridaRetauxFreeEnergy a μ₀ ν :=
    (monotone_offspringMean_derridaRetauxLaw_sub_div_pow a μ₀ ν hν0 hν1).ge_of_tendsto
      (tendsto_offspringMean_derridaRetauxLaw_sub_div_pow a μ₀ ν hν0 hν1) n
  rw [hQ, div_le_iff₀ (pow_pos hm0 n), zero_mul] at hle
  linarith

/-- If the sequence $n \mapsto \mathbb{E}[X_n]$ is bounded above and $\mathbb{E}[N] > 1$, then
the free energy vanishes: $Q = 0$. -/
theorem derridaRetauxFreeEnergy_eq_zero_of_bddAbove (a : ℕ) (μ₀ ν : Measure ℕ)
    (hν : 1 < offspringMean ν)
    (hbdd : BddAbove (Set.range fun n : ℕ ↦ offspringMean (derridaRetauxLaw a μ₀ ν n))) :
    derridaRetauxFreeEnergy a μ₀ ν = 0 := by
  obtain ⟨C, hC⟩ := hbdd
  have hinv_nn : 0 ≤ (offspringMean ν)⁻¹ := inv_nonneg.mpr (by linarith)
  have hinv_lt : (offspringMean ν)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hν
  have hpow : Tendsto (fun n : ℕ ↦ C * ((offspringMean ν)⁻¹) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt).const_mul C
  have hle : ∀ n : ℕ, derridaRetauxFreeEnergy a μ₀ ν ≤ C * ((offspringMean ν)⁻¹) ^ n := fun n ↦ by
    have hn : offspringMean (derridaRetauxLaw a μ₀ ν n) ≤ C := hC ⟨n, rfl⟩
    calc
      derridaRetauxFreeEnergy a μ₀ ν
          ≤ offspringMean (derridaRetauxLaw a μ₀ ν n) / (offspringMean ν) ^ n :=
            derridaRetauxFreeEnergy_le a μ₀ ν n
      _ ≤ C / (offspringMean ν) ^ n := by
            refine div_le_div_of_nonneg_right hn (pow_nonneg (by linarith) n)
      _ = C * ((offspringMean ν)⁻¹) ^ n := by rw [inv_pow, div_eq_mul_inv]
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hpow hle)
    (derridaRetauxFreeEnergy_nonneg a μ₀ ν)

end MomentsAndFreeEnergy

end Papers.arxiv_2502_02535
