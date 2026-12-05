module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beatriz Dias, Robert Koenig, "On the
   sampling complexity of coherent superpositions", arXiv:2501.17071,
   https://arxiv.org/abs/2501.17071. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17071.Pinching
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.Probability.Kernel.Defs

/-!
# Rejection Sampling, Bit-Wise Index Sampling, and Theorem 1

This module formalizes Appendix D (`sec:rejectionsamplingapproach`, `main.tex:512-530`), the
generic bit-wise sampler `samp_p` (`main.tex:164-166`), and Theorem 1 (`thm:main`,
`main.tex:137-150`, proof `main.tex:214-233`).

## Main results

* `Papers.arxiv_2501_17071.rejectionTrialMeasure_accept` and
  `Papers.arxiv_2501_17071.rejectionTrialMeasure_cond_accept`: single-trial rejection sampling
  satisfies `Pr(ξ = 1) = 1 / M` and `Pr(X ∈ A | ξ = 1) = ν(A)` (Lemma 7 /
  `lem:blockpolyanskiy`, `main.tex:514-519`).
* `Papers.arxiv_2501_17071.rejectionIIDMeasure_exists_accept` and
  `Papers.arxiv_2501_17071.rejectionIIDMeasure_firstAccepted_cond`: `n` i.i.d. trials succeed
  with probability at least `1 - exp(-n / M)` and the first accepted sample has exact law `ν`
  (Lemma 7 / `lem:blockpolyanskiy`, `main.tex:520-522`).
* `Papers.arxiv_2501_17071.expected_trials_until_success`: the expected number of trials until
  first acceptance equals `M` (`eq:avg_number_samples`, `main.tex:526-530`).
* `Papers.arxiv_2501_17071.bitwiseSamplerPMF_eq` and `bitwiseSampler_queries_le`: exact
  distribution and `O(χ log χ)` query complexity of the bit-wise sampler `samp_p`
  (`main.tex:164-166`).
* `Papers.arxiv_2501_17071.theorem_1_superposition_sampling`: Theorem 1 (`thm:main`,
  `main.tex:137-150`), combining the oracle acceptance probability from `f^M_Ψ`, `{f^M_{ψ_j}}`,
  and `p` with i.i.d. samples `(J_r, X_r)` to output a sample from `μ^M_Ψ` except with
  probability at most `exp(-n / (χ ‖c‖₂^2))`.
-/

public section

namespace Papers.arxiv_2501_17071

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal ProbabilityTheory

section GeneralRejectionSampling

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The bounded acceptance probability `a(x) = min(1, M⁻¹ * (dν/dμ)(x))` used in rejection
sampling (`lem:blockpolyanskiy`, `main.tex:516`). -/
noncomputable def rejectionAcceptProb (μ ν : Measure Ω) (M : ℝ) (x : Ω) : ℝ≥0∞ :=
  min 1 ((ENNReal.ofReal M)⁻¹ * ν.rnDeriv μ x)

@[fun_prop]
lemma measurable_rejectionAcceptProb (μ ν : Measure Ω) (M : ℝ) :
    Measurable (rejectionAcceptProb μ ν M) :=
  measurable_const.min ((ν.measurable_rnDeriv μ).const_mul _)

lemma rejectionAcceptProb_le_one (μ ν : Measure Ω) (M : ℝ) (x : Ω) :
    rejectionAcceptProb μ ν M x ≤ 1 :=
  min_le_left _ _

/-- The Bernoulli Markov kernel `x ↦ Bern(a(x))` returning `true` with probability
`a(x) = min(1, M⁻¹ (dν/dμ)(x))` and `false` otherwise. -/
noncomputable def rejectionKernel (μ ν : Measure Ω) (M : ℝ) : Kernel Ω Bool where
  toFun x :=
    rejectionAcceptProb μ ν M x • Measure.dirac true +
      (1 - rejectionAcceptProb μ ν M x) • Measure.dirac false
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hfun : (fun x ↦ (rejectionAcceptProb μ ν M x • Measure.dirac true +
        (1 - rejectionAcceptProb μ ν M x) • Measure.dirac false) s) =
        fun x ↦ rejectionAcceptProb μ ν M x * (Measure.dirac true s) +
          (1 - rejectionAcceptProb μ ν M x) * (Measure.dirac false s) := by
      ext x
      simp [add_apply, smul_apply, smul_eq_mul]
    rw [hfun]
    have hm := measurable_rejectionAcceptProb μ ν M
    exact (hm.mul_const _).add ((measurable_const.sub hm).mul_const _)

instance isMarkovKernel_rejectionKernel (μ ν : Measure Ω) (M : ℝ) :
    IsMarkovKernel (rejectionKernel μ ν M) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  change (rejectionAcceptProb μ ν M x • Measure.dirac true +
    (1 - rejectionAcceptProb μ ν M x) • Measure.dirac false) Set.univ = 1
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one]
  exact add_tsub_cancel_of_le (rejectionAcceptProb_le_one μ ν M x)

lemma rejectionKernel_apply_true (μ ν : Measure Ω) (M : ℝ) (x : Ω) :
    rejectionKernel μ ν M x {true} = rejectionAcceptProb μ ν M x := by
  change (rejectionAcceptProb μ ν M x • Measure.dirac true +
    (1 - rejectionAcceptProb μ ν M x) • Measure.dirac false) {true} = _
  simp [add_apply, smul_apply, smul_eq_mul]

lemma rejectionKernel_apply_false (μ ν : Measure Ω) (M : ℝ) (x : Ω) :
    rejectionKernel μ ν M x {false} = 1 - rejectionAcceptProb μ ν M x := by
  change (rejectionAcceptProb μ ν M x • Measure.dirac true +
    (1 - rejectionAcceptProb μ ν M x) • Measure.dirac false) {false} = _
  simp [add_apply, smul_apply, smul_eq_mul]

/-- The single-trial joint distribution of `(X, ξ)` on `Ω × Bool`, where `X ~ μ` and
`ξ | X ~ Bern(M⁻¹ (dν/dμ)(X))` (`lem:blockpolyanskiy`, `main.tex:514-519`). -/
noncomputable def rejectionTrialMeasure (μ ν : Measure Ω) (M : ℝ) : Measure (Ω × Bool) :=
  μ ⊗ₘ rejectionKernel μ ν M

instance isProbabilityMeasure_rejectionTrialMeasure (μ ν : Measure Ω) [IsProbabilityMeasure μ]
    (M : ℝ) : IsProbabilityMeasure (rejectionTrialMeasure μ ν M) :=
  ⟨by rw [rejectionTrialMeasure, Measure.compProd_apply_univ, measure_univ]⟩

/-- The `X`-marginal of `(X, ξ)` is `μ`. -/
theorem map_fst_rejectionTrialMeasure (μ ν : Measure Ω) [IsProbabilityMeasure μ] (M : ℝ) :
    (rejectionTrialMeasure μ ν M).map Prod.fst = μ := by
  simpa [rejectionTrialMeasure, Measure.fst] using
    Measure.fst_compProd μ (rejectionKernel μ ν M)

/-- If `μ, ν` are probability measures with `ν ≪ μ` and `dν/dμ ≤ M` `μ`-a.e., then `1 ≤ M`. -/
lemma one_le_of_rnDeriv_le {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {M : ℝ} (habs : ν ≪ μ) (hbound : ∀ᵐ x ∂μ, ν.rnDeriv μ x ≤ ENNReal.ofReal M) :
    1 ≤ M := by
  have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M := by
    calc (1 : ℝ≥0∞) = ν Set.univ := measure_univ.symm
      _ = ∫⁻ x, ν.rnDeriv μ x ∂μ := by
          conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν μ habs]
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ ≤ ∫⁻ _x, ENNReal.ofReal M ∂μ := lintegral_mono_ae hbound
      _ = ENNReal.ofReal M := by rw [lintegral_const, measure_univ, mul_one]
  by_contra hlt
  push Not at hlt
  have hlt' : ENNReal.ofReal M < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hlt
  exact not_lt_of_ge hle hlt'

/-- Joint event probability `Pr(X ∈ A, ξ = 1) = M⁻¹ * ν(A)` for any measurable `A ⊆ Ω`. -/
theorem rejectionTrialMeasure_inter_accept {μ ν : Measure Ω} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {M : ℝ} (habs : ν ≪ μ)
    (hbound : ∀ᵐ x ∂μ, ν.rnDeriv μ x ≤ ENNReal.ofReal M) {A : Set Ω} (hA : MeasurableSet A) :
    rejectionTrialMeasure μ ν M (A ×ˢ {true}) = (ENNReal.ofReal M)⁻¹ * ν A := by
  have hM1 : 1 ≤ M := one_le_of_rnDeriv_le habs hbound
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hM_ne0 : ENNReal.ofReal M ≠ 0 := (ENNReal.ofReal_pos.mpr hM0).ne'
  have hM_top : ENNReal.ofReal M ≠ ∞ := ENNReal.ofReal_ne_top
  rw [rejectionTrialMeasure, Measure.compProd_apply_prod hA (measurableSet_singleton true)]
  simp_rw [rejectionKernel_apply_true]
  have hae : ∀ᵐ x ∂(μ.restrict A),
      rejectionAcceptProb μ ν M x = (ENNReal.ofReal M)⁻¹ * ν.rnDeriv μ x := by
    refine ae_restrict_of_ae (hbound.mono fun x hx ↦ ?_)
    rw [rejectionAcceptProb, min_eq_right]
    calc (ENNReal.ofReal M)⁻¹ * ν.rnDeriv μ x
        ≤ (ENNReal.ofReal M)⁻¹ * ENNReal.ofReal M := mul_le_mul_of_nonneg_left hx zero_le
      _ = 1 := ENNReal.inv_mul_cancel hM_ne0 hM_top
  rw [lintegral_congr_ae hae, lintegral_const_mul _ (ν.measurable_rnDeriv μ),
    ← withDensity_apply _ hA, Measure.withDensity_rnDeriv_eq ν μ habs]

/-- Lemma 7 (`lem:blockpolyanskiy`, part 1, `main.tex:516`):
the acceptance probability satisfies `Pr(ξ = 1) = 1 / M`. -/
theorem rejectionTrialMeasure_accept {μ ν : Measure Ω} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {M : ℝ} (habs : ν ≪ μ)
    (hbound : ∀ᵐ x ∂μ, ν.rnDeriv μ x ≤ ENNReal.ofReal M) :
    rejectionTrialMeasure μ ν M (Prod.snd ⁻¹' {true}) = (ENNReal.ofReal M)⁻¹ := by
  have hpre : (Prod.snd ⁻¹' ({true} : Set Bool) : Set (Ω × Bool)) = Set.univ ×ˢ {true} := by
    ext ⟨x, b⟩; simp
  rw [hpre, rejectionTrialMeasure_inter_accept habs hbound MeasurableSet.univ,
    measure_univ, mul_one]

/-- Rejection probability of a single trial: `Pr(ξ = 0) = 1 - 1 / M`. -/
theorem rejectionTrialMeasure_reject {μ ν : Measure Ω} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {M : ℝ} (habs : ν ≪ μ)
    (hbound : ∀ᵐ x ∂μ, ν.rnDeriv μ x ≤ ENNReal.ofReal M) :
    rejectionTrialMeasure μ ν M (Prod.snd ⁻¹' {false}) = ENNReal.ofReal (1 - M⁻¹) := by
  have hM1 : 1 ≤ M := one_le_of_rnDeriv_le habs hbound
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hcompl : (Prod.snd ⁻¹' ({false} : Set Bool) : Set (Ω × Bool)) =
      (Prod.snd ⁻¹' ({true} : Set Bool))ᶜ := by
    ext ⟨x, b⟩; cases b <;> simp
  rw [hcompl, prob_compl_eq_one_sub (measurable_snd (measurableSet_singleton true)),
    rejectionTrialMeasure_accept habs hbound, ← ENNReal.ofReal_inv_of_pos hM0,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (inv_nonneg.mpr hM0.le)]

/-- Lemma 7 (`lem:blockpolyanskiy`, part 2, `main.tex:518`):
conditioned on acceptance `ξ = 1`, `X` has exact distribution `ν`:
`Pr(X ∈ A | ξ = 1) = ν(A)` for every measurable `A ⊆ Ω`. -/
theorem rejectionTrialMeasure_cond_accept {μ ν : Measure Ω} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {M : ℝ} (habs : ν ≪ μ)
    (hbound : ∀ᵐ x ∂μ, ν.rnDeriv μ x ≤ ENNReal.ofReal M) {A : Set Ω} (hA : MeasurableSet A) :
    (rejectionTrialMeasure μ ν M)[Prod.fst ⁻¹' A | Prod.snd ⁻¹' {true}] = ν A := by
  have hM1 : 1 ≤ M := one_le_of_rnDeriv_le habs hbound
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hM_ne0 : ENNReal.ofReal M ≠ 0 := (ENNReal.ofReal_pos.mpr hM0).ne'
  have hM_top : ENNReal.ofReal M ≠ ∞ := ENNReal.ofReal_ne_top
  rw [ProbabilityTheory.cond_apply (measurable_snd (measurableSet_singleton true)),
    rejectionTrialMeasure_accept habs hbound, inv_inv]
  have hinter : (Prod.snd ⁻¹' ({true} : Set Bool) ∩ Prod.fst ⁻¹' A : Set (Ω × Bool)) =
      A ×ˢ {true} := by
    ext ⟨x, b⟩; simp [and_comm]
  rw [hinter, rejectionTrialMeasure_inter_accept habs hbound hA, ← mul_assoc,
    ENNReal.mul_inv_cancel hM_ne0 hM_top, one_mul]

/-- Measure-equality form of Lemma 7 (`lem:blockpolyanskiy`, `main.tex:518`). -/
theorem map_fst_cond_rejectionTrialMeasure {μ ν : Measure Ω} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {M : ℝ} (habs : ν ≪ μ)
    (hbound : ∀ᵐ x ∂μ, ν.rnDeriv μ x ≤ ENNReal.ofReal M) :
    ((rejectionTrialMeasure μ ν M)[|Prod.snd ⁻¹' {true}]).map Prod.fst = ν := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA,
    rejectionTrialMeasure_cond_accept habs hbound hA]

/-- The `n`-trial i.i.d. rejection-sampling probability measure on `Fin n → Ω × Bool`. -/
noncomputable def rejectionIIDMeasure (μ ν : Measure Ω) (M : ℝ) (n : ℕ) :
    Measure (Fin n → Ω × Bool) :=
  Measure.pi fun _ : Fin n ↦ rejectionTrialMeasure μ ν M

instance isProbabilityMeasure_rejectionIIDMeasure (μ ν : Measure Ω) [IsProbabilityMeasure μ]
    (M : ℝ) (n : ℕ) : IsProbabilityMeasure (rejectionIIDMeasure μ ν M n) := by
  unfold rejectionIIDMeasure
  infer_instance

/-- The output of `n`-trial rejection sampling: returns `some X_r` for the earliest accepted
trial `r : Fin n`, or `none` ("FAIL") if all `n` trials reject. -/
def firstAccepted {n : ℕ} (ω : Fin n → Ω × Bool) : Option Ω :=
  let S := Finset.univ.filter fun r : Fin n ↦ (ω r).2 = true
  if h : S.Nonempty then some (ω (S.min' h)).1 else none

omit [MeasurableSpace Ω] in
lemma firstAccepted_eq_none_iff {n : ℕ} (ω : Fin n → Ω × Bool) :
    firstAccepted ω = none ↔ ∀ r : Fin n, (ω r).2 = false := by
  simp only [firstAccepted]
  split_ifs with h
  · constructor
    · intro heq; cases heq
    · intro hall
      obtain ⟨r, hr⟩ := h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [hall r] at hr
      exact False.elim (Bool.false_ne_true hr)
  · simp only [true_iff]
    intro r
    by_contra hne
    have ht : (ω r).2 = true := Bool.eq_true_of_not_eq_false hne
    exact h ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, ht⟩⟩

omit [MeasurableSpace Ω] in
lemma firstAccepted_eq_some_iff {n : ℕ} (ω : Fin n → Ω × Bool) (x : Ω) :
    firstAccepted ω = some x ↔
      ∃ r : Fin n, (∀ i : Fin n, i < r → (ω i).2 = false) ∧ (ω r).2 = true ∧ (ω r).1 = x := by
  set S := Finset.univ.filter fun r : Fin n ↦ (ω r).2 = true
  simp only [firstAccepted]
  constructor
  · intro hsome
    split_ifs at hsome with hne
    injection hsome with hrx
    refine ⟨S.min' hne, fun i hi ↦ ?_, ?_, hrx⟩
    · by_contra hne_f
      have ht : (ω i).2 = true := Bool.eq_true_of_not_eq_false hne_f
      have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩
      exact not_le_of_gt hi (S.min'_le i hmem)
    · exact (Finset.mem_filter.mp (S.min'_mem hne)).2
  · rintro ⟨r, hprev, hr, hrx⟩
    have hmem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
    have hne : S.Nonempty := ⟨r, hmem⟩
    split_ifs with hne'
    · congr 1
      have hmin_eq : S.min' hne' = r := by
        refine le_antisymm (S.min'_le r hmem) (le_of_not_gt fun hlt ↦ ?_)
        have hfalse := hprev (S.min' hne') hlt
        have htrue := (Finset.mem_filter.mp (S.min'_mem hne')).2
        rw [hfalse] at htrue
        exact Bool.false_ne_true htrue
      rw [hmin_eq, hrx]
    · exact False.elim (hne' hne)

lemma measurableSet_firstAccepted_none (n : ℕ) :
    MeasurableSet {ω : Fin n → Ω × Bool | firstAccepted ω = none} := by
  have heq : {ω : Fin n → Ω × Bool | firstAccepted ω = none} =
      Set.univ.pi fun _ : Fin n ↦ Prod.snd ⁻¹' ({false} : Set Bool) := by
    ext ω
    simp [firstAccepted_eq_none_iff]
  rw [heq]
  exact MeasurableSet.univ_pi fun _ ↦ measurable_snd (measurableSet_singleton false)

lemma measurableSet_firstAccepted_some (n : ℕ) {A : Set Ω} (hA : MeasurableSet A) :
    MeasurableSet {ω : Fin n → Ω × Bool | ∃ x ∈ A, firstAccepted ω = some x} := by
  have heq : {ω : Fin n → Ω × Bool | ∃ x ∈ A, firstAccepted ω = some x} =
      ⋃ r : Fin n, Set.univ.pi fun i : Fin n ↦
        if i < r then Prod.snd ⁻¹' ({false} : Set Bool)
        else if i = r then A ×ˢ {true}
        else Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_univ_pi]
    constructor
    · rintro ⟨x, hxA, hacc⟩
      obtain ⟨r, hprev, hrt, hrx⟩ := (firstAccepted_eq_some_iff ω x).mp hacc
      refine ⟨r, fun i ↦ ?_⟩
      split_ifs with hlt heq'
      · exact hprev i hlt
      · subst heq'; exact ⟨hrx.symm ▸ hxA, hrt⟩
      · trivial
    · rintro ⟨r, hr⟩
      have hrr := hr r
      simp only [lt_irrefl, ↓reduceIte] at hrr
      refine ⟨(ω r).1, hrr.1, (firstAccepted_eq_some_iff ω (ω r).1).mpr ⟨r, ?_, hrr.2, rfl⟩⟩
      intro i hi
      have hri := hr i
      simpa [hi] using hri
  rw [heq]
  refine MeasurableSet.iUnion fun r ↦ MeasurableSet.univ_pi fun i ↦ ?_
  split_ifs
  · exact measurable_snd (measurableSet_singleton false)
  · exact hA.prod (measurableSet_singleton true)
  · exact MeasurableSet.univ

/-- Failure probability of `n`-trial rejection sampling equals `(1 - M⁻¹)^n`. -/
theorem rejectionIIDMeasure_fail_eq {μ ν : Measure Ω} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {M : ℝ} (habs : ν ≪ μ)
    (hbound : ∀ᵐ x ∂μ, ν.rnDeriv μ x ≤ ENNReal.ofReal M) (n : ℕ) :
    rejectionIIDMeasure μ ν M n {ω | firstAccepted ω = none} =
      ENNReal.ofReal ((1 - M⁻¹) ^ n) := by
  have hM1 : 1 ≤ M := one_le_of_rnDeriv_le habs hbound
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have h1m : 0 ≤ 1 - M⁻¹ := by
    have : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
    linarith
  have heq : {ω : Fin n → Ω × Bool | firstAccepted ω = none} =
      Set.univ.pi fun _ : Fin n ↦ Prod.snd ⁻¹' ({false} : Set Bool) := by
    ext ω; simp [firstAccepted_eq_none_iff]
  rw [heq, rejectionIIDMeasure, Measure.pi_pi]
  simp_rw [rejectionTrialMeasure_reject habs hbound, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow h1m]

/-- Failure probability upper bound: `Pr(FAIL) ≤ exp(-n / M)` (`thm:main`, `main.tex:139`). -/
theorem rejectionIIDMeasure_fail_le_exp {μ ν : Measure Ω} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {M : ℝ} (habs : ν ≪ μ)
    (hbound : ∀ᵐ x ∂μ, ν.rnDeriv μ x ≤ ENNReal.ofReal M) (n : ℕ) :
    rejectionIIDMeasure μ ν M n {ω | firstAccepted ω = none} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) / M)) := by
  have hM1 : 1 ≤ M := one_le_of_rnDeriv_le habs hbound
  have h1m : 0 ≤ 1 - M⁻¹ := by
    have : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
    linarith
  rw [rejectionIIDMeasure_fail_eq habs hbound n]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 - M⁻¹) ^ n
      ≤ (Real.exp (-M⁻¹)) ^ n := by
        gcongr
        have h := Real.add_one_le_exp (-M⁻¹)
        linarith
    _ = Real.exp ((n : ℝ) * (-M⁻¹)) := (Real.exp_nat_mul (-M⁻¹) n).symm
    _ = Real.exp (-(n : ℝ) / M) := by congr 1; ring

/-- Lemma 7 (`lem:blockpolyanskiy`, part 3, `main.tex:520-522`):
at least one of the `n` i.i.d. trials accepts with probability at least `1 - exp(-n / M)`. -/
theorem rejectionIIDMeasure_exists_accept {μ ν : Measure Ω} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {M : ℝ} (habs : ν ≪ μ)
    (hbound : ∀ᵐ x ∂μ, ν.rnDeriv μ x ≤ ENNReal.ofReal M) (n : ℕ) :
    ENNReal.ofReal (1 - Real.exp (-(n : ℝ) / M)) ≤
      rejectionIIDMeasure μ ν M n {ω | ∃ r : Fin n, (ω r).2 = true} := by
  have hcompl : {ω : Fin n → Ω × Bool | ∃ r : Fin n, (ω r).2 = true} =
      {ω : Fin n → Ω × Bool | firstAccepted ω = none}ᶜ := by
    ext ω
    simp [firstAccepted_eq_none_iff]
  rw [hcompl, prob_compl_eq_one_sub (measurableSet_firstAccepted_none n)]
  have hfail := rejectionIIDMeasure_fail_le_exp habs hbound n
  rw [← ENNReal.ofReal_one]
  calc ENNReal.ofReal (1 - Real.exp (-(n : ℝ) / M))
      = ENNReal.ofReal 1 - ENNReal.ofReal (Real.exp (-(n : ℝ) / M)) :=
        ENNReal.ofReal_sub 1 (Real.exp_nonneg _)
    _ ≤ ENNReal.ofReal 1 - rejectionIIDMeasure μ ν M n {ω | firstAccepted ω = none} :=
        tsub_le_tsub_left hfail _

/-- Joint acceptance-and-event probability for `firstAccepted`:
`Pr(firstAccepted ∈ some '' A) = (1 - (1 - M⁻¹)^n) * ν(A)`. -/
theorem rejectionIIDMeasure_firstAccepted_some {μ ν : Measure Ω} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {M : ℝ} (habs : ν ≪ μ)
    (hbound : ∀ᵐ x ∂μ, ν.rnDeriv μ x ≤ ENNReal.ofReal M) (n : ℕ) {A : Set Ω}
    (hA : MeasurableSet A) :
    rejectionIIDMeasure μ ν M n {ω | ∃ x ∈ A, firstAccepted ω = some x} =
      ENNReal.ofReal (1 - (1 - M⁻¹) ^ n) * ν A := by
  have hM1 : 1 ≤ M := one_le_of_rnDeriv_le habs hbound
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have h1m : 0 ≤ 1 - M⁻¹ := by
    have : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
    linarith
  let E : Fin n → Set (Fin n → Ω × Bool) := fun r ↦
    Set.univ.pi fun i : Fin n ↦
      if i < r then Prod.snd ⁻¹' ({false} : Set Bool)
      else if i = r then A ×ˢ {true}
      else Set.univ
  have hE_meas : ∀ r : Fin n, MeasurableSet (E r) := fun r ↦
    MeasurableSet.univ_pi fun i ↦ by
      split_ifs
      · exact measurable_snd (measurableSet_singleton false)
      · exact hA.prod (measurableSet_singleton true)
      · exact MeasurableSet.univ
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    intro r₁ r₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hfalse : (ω r₁).2 = false := by simpa [E, hlt] using h2 r₁ (Set.mem_univ _)
      have htrue : (ω r₁).2 = true := by
        have := h1 r₁ (Set.mem_univ _)
        simp only [lt_irrefl, ↓reduceIte, Set.mem_prod, Set.mem_singleton_iff] at this
        exact this.2
      rw [hfalse] at htrue; exact Bool.false_ne_true htrue
    · have hfalse : (ω r₂).2 = false := by simpa [E, hgt] using h1 r₂ (Set.mem_univ _)
      have htrue : (ω r₂).2 = true := by
        have := h2 r₂ (Set.mem_univ _)
        simp only [lt_irrefl, ↓reduceIte, Set.mem_prod, Set.mem_singleton_iff] at this
        exact this.2
      rw [hfalse] at htrue; exact Bool.false_ne_true htrue
  have hunion : {ω : Fin n → Ω × Bool | ∃ x ∈ A, firstAccepted ω = some x} = ⋃ r : Fin n, E r := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E, Set.mem_univ_pi]
    constructor
    · rintro ⟨x, hxA, hacc⟩
      obtain ⟨r, hprev, hrt, hrx⟩ := (firstAccepted_eq_some_iff ω x).mp hacc
      refine ⟨r, fun i ↦ ?_⟩
      split_ifs with hlt heq'
      · exact hprev i hlt
      · subst heq'; exact ⟨hrx.symm ▸ hxA, hrt⟩
      · trivial
    · rintro ⟨r, hr⟩
      have hrr := hr r
      simp only [lt_irrefl, ↓reduceIte] at hrr
      refine ⟨(ω r).1, hrr.1, (firstAccepted_eq_some_iff ω (ω r).1).mpr ⟨r, ?_, hrr.2, rfl⟩⟩
      intro i hi
      simpa [hi] using hr i
  rw [hunion, measure_iUnion hE_disj hE_meas, tsum_fintype]
  have hE_val : ∀ r : Fin n,
      rejectionIIDMeasure μ ν M n (E r) =
        ENNReal.ofReal ((1 - M⁻¹) ^ r.1 * M⁻¹) * ν A := by
    intro r
    rw [rejectionIIDMeasure, Measure.pi_pi]
    have hprod_split :
        ∏ i : Fin n, rejectionTrialMeasure μ ν M
            (if i < r then Prod.snd ⁻¹' ({false} : Set Bool)
             else if i = r then A ×ˢ {true}
             else Set.univ) =
          (∏ i ∈ Finset.univ.filter (· < r),
            rejectionTrialMeasure μ ν M (Prod.snd ⁻¹' {false})) *
          rejectionTrialMeasure μ ν M (A ×ˢ {true}) := by
      have hite : ∀ i : Fin n,
          rejectionTrialMeasure μ ν M
            (if i < r then Prod.snd ⁻¹' ({false} : Set Bool)
             else if i = r then A ×ˢ {true}
             else Set.univ) =
          if i < r then rejectionTrialMeasure μ ν M (Prod.snd ⁻¹' {false})
          else if i = r then rejectionTrialMeasure μ ν M (A ×ˢ {true})
          else 1 := by
        intro i
        split_ifs
        · rfl
        · rfl
        · exact measure_univ
      simp_rw [hite]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      simp only [lt_irrefl, ↓reduceIte]
      rw [mul_comm]
      congr 1
      have hfilt : ∀ i ∈ Finset.univ.erase r,
          (if i < r then rejectionTrialMeasure μ ν M (Prod.snd ⁻¹' {false})
           else if i = r then rejectionTrialMeasure μ ν M (A ×ˢ {true})
           else 1) =
          if i < r then rejectionTrialMeasure μ ν M (Prod.snd ⁻¹' {false}) else 1 := by
        intro i hi
        have hne : i ≠ r := (Finset.mem_erase.mp hi).1
        by_cases hlt : i < r <;> simp [hlt, hne]
      rw [Finset.prod_congr rfl hfilt, Finset.prod_ite, Finset.prod_const_one, mul_one]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_lt h, h⟩⟩
    rw [hprod_split]
    have hcard : (Finset.univ.filter (· < r)).card = r.1 := by
      have heq_f : Finset.univ.filter (· < r) = (Finset.range r.1).attach.map
          ⟨fun m ↦ ⟨m.1, lt_trans (Finset.mem_range.mp m.2) r.2⟩,
            fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists]
        constructor
        · intro hi; exact ⟨i.1, Finset.mem_range.mpr hi, rfl⟩
        · rintro ⟨m, hm, rfl⟩; exact Finset.mem_range.mp hm
      rw [heq_f, Finset.card_map, Finset.card_attach, Finset.card_range]
    rw [Finset.prod_const, hcard, rejectionTrialMeasure_reject habs hbound,
      rejectionTrialMeasure_inter_accept habs hbound hA, ← mul_assoc,
      ← ENNReal.ofReal_pow h1m, ← ENNReal.ofReal_inv_of_pos hM0,
      ← ENNReal.ofReal_mul (pow_nonneg h1m r.1)]
  simp_rw [hE_val, ← Finset.sum_mul]
  congr 1
  rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ mul_nonneg (pow_nonneg h1m r.1)
    (inv_nonneg.mpr hM0.le)]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (1 - M⁻¹) ^ k * M⁻¹) n, ← Finset.sum_mul]
  have hgeom := geom_sum_mul_neg (1 - M⁻¹) n
  have hsub : 1 - (1 - M⁻¹) = M⁻¹ := by ring
  rw [hsub] at hgeom
  exact hgeom

/-- Conditioned on not failing (`firstAccepted ≠ none`), the output of `n`-trial rejection
sampling has exact law `ν` (`thm:main`, `main.tex:139,217`). -/
theorem rejectionIIDMeasure_firstAccepted_cond {μ ν : Measure Ω} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {M : ℝ} (habs : ν ≪ μ)
    (hbound : ∀ᵐ x ∂μ, ν.rnDeriv μ x ≤ ENNReal.ofReal M) {n : ℕ} (hn : 0 < n) {A : Set Ω}
    (hA : MeasurableSet A) :
    (rejectionIIDMeasure μ ν M n)[{ω | ∃ x ∈ A, firstAccepted ω = some x} |
      {ω | (firstAccepted ω).isSome}] = ν A := by
  have hM1 : 1 ≤ M := one_le_of_rnDeriv_le habs hbound
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have h1m_lt : 1 - M⁻¹ < 1 := by linarith [inv_pos.mpr hM0]
  have h1m_nn : 0 ≤ 1 - M⁻¹ := by linarith [inv_le_one_of_one_le₀ hM1]
  have hpow_lt : (1 - M⁻¹) ^ n < 1 := pow_lt_one₀ h1m_nn h1m_lt hn.ne'
  have hsucc_pos : 0 < 1 - (1 - M⁻¹) ^ n := by linarith
  have hs_meas : MeasurableSet {ω : Fin n → Ω × Bool | (firstAccepted ω).isSome} := by
    have heq : {ω : Fin n → Ω × Bool | (firstAccepted ω).isSome} =
        {ω : Fin n → Ω × Bool | firstAccepted ω = none}ᶜ := by
      ext ω; cases h : firstAccepted ω <;> simp [h]
    rw [heq]
    exact (measurableSet_firstAccepted_none n).compl
  have hsucc_eq : rejectionIIDMeasure μ ν M n {ω | (firstAccepted ω).isSome} =
      ENNReal.ofReal (1 - (1 - M⁻¹) ^ n) := by
    have heq : {ω : Fin n → Ω × Bool | (firstAccepted ω).isSome} =
        {ω : Fin n → Ω × Bool | ∃ x ∈ Set.univ, firstAccepted ω = some x} := by
      ext ω; cases h : firstAccepted ω <;> simp [h]
    rw [heq, rejectionIIDMeasure_firstAccepted_some habs hbound n MeasurableSet.univ, measure_univ,
      mul_one]
  have hinter : {ω : Fin n → Ω × Bool | (firstAccepted ω).isSome} ∩
      {ω | ∃ x ∈ A, firstAccepted ω = some x} =
      {ω | ∃ x ∈ A, firstAccepted ω = some x} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
    rintro ⟨x, _, h⟩; simp [h]
  rw [ProbabilityTheory.cond_apply hs_meas, hinter, hsucc_eq,
    rejectionIIDMeasure_firstAccepted_some habs hbound n hA, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hsucc_pos).ne' ENNReal.ofReal_ne_top, one_mul]

/-- Eq. (`eq:avg_number_samples`, `main.tex:526-530`):
the expected number of independent rejection trials until first acceptance equals `M`. -/
theorem expected_trials_until_success {M : ℝ} (hM : 1 ≤ M) :
    ∑' j : ℕ, ((j + 1 : ℝ) * (1 / M) * (1 - 1 / M) ^ j) = M := by
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hr_nn : 0 ≤ 1 - 1 / M := by
    have : 1 / M ≤ 1 := div_le_one_of_le₀ hM hM0.le
    linarith
  have hr_lt : 1 - 1 / M < 1 := by
    have : 0 < 1 / M := one_div_pos.mpr hM0
    linarith
  have hnorm : ‖(1 - 1 / M : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg hr_nn]
    exact hr_lt
  have h1 : HasSum (fun j : ℕ ↦ (j : ℝ) * (1 - 1 / M) ^ j)
      ((1 - 1 / M) / (1 - (1 - 1 / M)) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have h2 : HasSum (fun j : ℕ ↦ (1 - 1 / M) ^ j) (1 - (1 - 1 / M))⁻¹ :=
    hasSum_geometric_of_norm_lt_one hnorm
  have h12 : HasSum (fun j : ℕ ↦ ((j : ℝ) + 1) * (1 - 1 / M) ^ j)
      ((1 - 1 / M) / (1 - (1 - 1 / M)) ^ 2 + (1 - (1 - 1 / M))⁻¹) := by
    convert h1.add h2 using 1
    ext j; ring
  have hscaled : HasSum (fun j : ℕ ↦ (1 / M) * (((j : ℝ) + 1) * (1 - 1 / M) ^ j))
      ((1 / M) * ((1 - 1 / M) / (1 - (1 - 1 / M)) ^ 2 + (1 - (1 - 1 / M))⁻¹)) :=
    h12.mul_left (1 / M)
  have hfun : (fun j : ℕ ↦ ((j + 1 : ℝ) * (1 / M) * (1 - 1 / M) ^ j)) =
      fun j : ℕ ↦ (1 / M) * (((j : ℝ) + 1) * (1 - 1 / M) ^ j) := by
    ext j; ring
  rw [hfun, hscaled.tsum_eq]
  field_simp [hM0.ne']
  ring

end GeneralRejectionSampling

section BitwiseSampler

/-- The probability mass of `p : PMF (Fin χ)` lying in the interval `[lo, lo + len)`. -/
noncomputable def intervalMass {χ : ℕ} (p : PMF (Fin χ)) (lo len : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin χ ↦ lo ≤ j.1 ∧ j.1 < lo + len), p j

lemma intervalMass_split {χ : ℕ} (p : PMF (Fin χ)) (lo k : ℕ) :
    intervalMass p lo (2 ^ (k + 1)) =
      intervalMass p lo (2 ^ k) + intervalMass p (lo + 2 ^ k) (2 ^ k) := by
  classical
  simp only [intervalMass]
  rw [← Finset.sum_union]
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega
  · rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega

/-- Bernoulli PMF on `Bool` with parameter `p ≤ 1` in `ℝ≥0∞`. -/
private noncomputable def bernoulliPMF (p : ℝ≥0∞) (hp : p ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then p else 1 - p, by
    simpa [Fintype.sum_bool, add_tsub_cancel_of_le hp] using
      hasSum_fintype (fun b : Bool ↦ if b then p else 1 - p)⟩

/-- Generic bit-wise index sampler `samp_p` (`main.tex:164-166`): recursively draws `k` bits
using Bayes' rule conditional probabilities on dyadic intervals `[lo, lo + 2^k)`. -/
noncomputable def bitwiseTreePMF {χ : ℕ} (hχ : 0 < χ) (p : PMF (Fin χ)) :
    (k : ℕ) → (lo : ℕ) → PMF (Fin χ)
  | 0, lo =>
    if h : lo < χ then PMF.pure ⟨lo, h⟩ else PMF.pure ⟨0, hχ⟩
  | k + 1, lo =>
    let total := intervalMass p lo (2 ^ (k + 1))
    let upper := intervalMass p (lo + 2 ^ k) (2 ^ k)
    let probOne : ℝ≥0∞ := if total = 0 then 0 else upper / total
    have hle : probOne ≤ 1 := by
      simp only [probOne]
      split_ifs with h0
      · exact zero_le_one
      · have hle_mass : upper ≤ total := by
          simp only [total, upper, intervalMass_split]
          exact le_add_self
        have htop : total ≠ ∞ := by
          simp only [total, intervalMass]
          exact ne_of_lt (ENNReal.sum_lt_top.mpr fun j _ ↦ (PMF.apply_ne_top p j).lt_top)
        exact (ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl htop)).mpr (by simpa using hle_mass)
    (bernoulliPMF probOne hle).bind fun bit ↦
      if bit then bitwiseTreePMF hχ p k (lo + 2 ^ k) else bitwiseTreePMF hχ p k lo

/-- Exact mass invariant of the bit-wise sampler on every dyadic interval `[lo, lo + 2^k)`. -/
lemma bitwiseTreePMF_apply {χ : ℕ} (hχ : 0 < χ) (p : PMF (Fin χ)) (k lo : ℕ)
    (hpos : intervalMass p lo (2 ^ k) ≠ 0) (j : Fin χ) :
    bitwiseTreePMF hχ p k lo j =
      if lo ≤ j.1 ∧ j.1 < lo + 2 ^ k then p j / intervalMass p lo (2 ^ k) else 0 := by
  induction k generalizing lo with
  | zero =>
    have hlo_lt : lo < χ := by
      by_contra hge
      apply hpos
      simp only [intervalMass, pow_zero]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      omega
    simp only [bitwiseTreePMF, hlo_lt, ↓reduceDIte, PMF.pure_apply, pow_zero]
    have hmass : intervalMass p lo 1 = p ⟨lo, hlo_lt⟩ := by
      simp only [intervalMass]
      rw [Finset.sum_eq_single ⟨lo, hlo_lt⟩]
      · intro i hi hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact False.elim (hne (Fin.ext (show i.1 = lo by omega)))
      · intro hnot
        simp only [Finset.mem_filter, Finset.mem_univ, le_refl, lt_add_iff_pos_right,
          zero_lt_one, and_self, not_true_eq_false] at hnot
    rw [hmass]
    by_cases hj : j = ⟨lo, hlo_lt⟩
    · subst hj
      have hcond : lo ≤ lo ∧ lo < lo + 1 := ⟨le_rfl, Nat.lt_succ_self lo⟩
      simp only [↓reduceIte, hcond]
      exact (ENNReal.div_self (by rwa [← hmass]) (PMF.apply_ne_top p _)).symm
    · have hnotc : ¬ (lo ≤ j.1 ∧ j.1 < lo + 1) := by
        intro hc
        exact hj (Fin.ext (show j.1 = lo by omega))
      simp only [hj, hnotc, ↓reduceIte]
  | succ k ih =>
    set total := intervalMass p lo (2 ^ (k + 1))
    set lower := intervalMass p lo (2 ^ k)
    set upper := intervalMass p (lo + 2 ^ k) (2 ^ k)
    have hsplit : total = lower + upper := intervalMass_split p lo k
    have htop_tot : total ≠ ∞ := by
      simp only [total, intervalMass]
      exact ne_of_lt (ENNReal.sum_lt_top.mpr fun i _ ↦ (PMF.apply_ne_top p i).lt_top)
    have htop_up : upper ≠ ∞ := by
      simp only [upper, intervalMass]
      exact ne_of_lt (ENNReal.sum_lt_top.mpr fun i _ ↦ (PMF.apply_ne_top p i).lt_top)
    have htop_lo : lower ≠ ∞ := by
      simp only [lower, intervalMass]
      exact ne_of_lt (ENNReal.sum_lt_top.mpr fun i _ ↦ (PMF.apply_ne_top p i).lt_top)
    have hprob1 : (if total = 0 then 0 else upper / total) = upper / total := by simp [hpos]
    have hprob0 : 1 - upper / total = lower / total := by
      have hadd : lower / total + upper / total = 1 := by
        rw [← ENNReal.add_div, ← hsplit, ENNReal.div_self hpos htop_tot]
      exact (ENNReal.eq_sub_of_add_eq (ENNReal.div_ne_top htop_up hpos) hadd).symm
    dsimp only [bitwiseTreePMF]
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp only [bernoulliPMF, ↓reduceIte, Bool.false_eq_true]
    change (if total = 0 then 0 else upper / total) * bitwiseTreePMF hχ p k (lo + 2 ^ k) j +
        (1 - if total = 0 then 0 else upper / total) * bitwiseTreePMF hχ p k lo j = _
    rw [hprob1, hprob0]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hj : lo ≤ j.1 ∧ j.1 < lo + 2 ^ (k + 1)
    · simp only [hj, and_self, ↓reduceIte]
      by_cases hhi : lo + 2 ^ k ≤ j.1
      · have hnotlo : ¬ (lo ≤ j.1 ∧ j.1 < lo + 2 ^ k) := by omega
        have hj_hi : lo + 2 ^ k ≤ j.1 ∧ j.1 < lo + 2 ^ k + 2 ^ k := by omega
        have hlo_term : lower / total * bitwiseTreePMF hχ p k lo j = 0 := by
          by_cases hlo0 : lower = 0
          · simp [hlo0]
          · rw [ih lo hlo0]; simp [hnotlo]
        rw [hlo_term, add_zero]
        by_cases hup0 : upper = 0
        · have hpj0 : p j = 0 := by
            have hle : p j ≤ upper := Finset.single_le_sum (f := fun i ↦ p i)
              (fun _ _ ↦ zero_le) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_hi⟩)
            exact le_antisymm (hup0 ▸ hle) zero_le
          simp [hup0, hpj0]
        · rw [ih (lo + 2 ^ k) hup0]
          simp only [hj_hi, and_self, ↓reduceIte]
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm (p j), ← mul_assoc,
            mul_comm (upper * total⁻¹), ← mul_assoc, ENNReal.inv_mul_cancel hup0 htop_up, one_mul,
            mul_comm, div_eq_mul_inv]
      · have hj_lo : lo ≤ j.1 ∧ j.1 < lo + 2 ^ k := by omega
        have hnothi : ¬ (lo + 2 ^ k ≤ j.1 ∧ j.1 < lo + 2 ^ k + 2 ^ k) := by omega
        have hhi_term : upper / total * bitwiseTreePMF hχ p k (lo + 2 ^ k) j = 0 := by
          by_cases hup0 : upper = 0
          · simp [hup0]
          · rw [ih (lo + 2 ^ k) hup0]; simp [hnothi]
        rw [hhi_term, zero_add]
        by_cases hlo0 : lower = 0
        · have hpj0 : p j = 0 := by
            have hle : p j ≤ lower := Finset.single_le_sum (f := fun i ↦ p i)
              (fun _ _ ↦ zero_le) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_lo⟩)
            exact le_antisymm (hlo0 ▸ hle) zero_le
          simp [hlo0, hpj0]
        · rw [ih lo hlo0]
          simp only [hj_lo, and_self, ↓reduceIte]
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm (p j), ← mul_assoc,
            mul_comm (lower * total⁻¹), ← mul_assoc, ENNReal.inv_mul_cancel hlo0 htop_lo, one_mul,
            mul_comm, div_eq_mul_inv]
    · simp only [hj, ↓reduceIte]
      have hnotlo : ¬ (lo ≤ j.1 ∧ j.1 < lo + 2 ^ k) := by omega
      have hnothi : ¬ (lo + 2 ^ k ≤ j.1 ∧ j.1 < lo + 2 ^ k + 2 ^ k) := by omega
      have hhi_term : upper / total * bitwiseTreePMF hχ p k (lo + 2 ^ k) j = 0 := by
        by_cases hup0 : upper = 0
        · simp [hup0]
        · rw [ih (lo + 2 ^ k) hup0]; simp [hnothi]
      have hlo_term : lower / total * bitwiseTreePMF hχ p k lo j = 0 := by
        by_cases hlo0 : lower = 0
        · simp [hlo0]
        · rw [ih lo hlo0]; simp [hnotlo]
      rw [hhi_term, hlo_term, add_zero]

/-- The generic bit-wise sampler `samp_p` on `Fin χ` (`main.tex:164-166`). -/
noncomputable def bitwiseSamplerPMF {χ : ℕ} (hχ : 0 < χ) (p : PMF (Fin χ)) : PMF (Fin χ) :=
  bitwiseTreePMF hχ p (Nat.clog 2 χ) 0

/-- Exact correctness of `samp_p`: `bitwiseSamplerPMF hχ p = p` (`main.tex:164-166`). -/
theorem bitwiseSamplerPMF_eq {χ : ℕ} (hχ : 0 < χ) (p : PMF (Fin χ)) :
    bitwiseSamplerPMF hχ p = p := by
  have hle : χ ≤ 2 ^ Nat.clog 2 χ := Nat.le_pow_clog (by norm_num) χ
  have hmass : intervalMass p 0 (2 ^ Nat.clog 2 χ) = 1 := by
    simp only [intervalMass, zero_add, zero_le, true_and]
    have hfilt : Finset.univ.filter (fun j : Fin χ ↦ j.1 < 2 ^ Nat.clog 2 χ) = Finset.univ := by
      ext j; simp [lt_of_lt_of_le j.2 hle]
    rw [hfilt]
    simpa [tsum_fintype] using p.tsum_coe
  ext j
  rw [bitwiseSamplerPMF, bitwiseTreePMF_apply hχ p (Nat.clog 2 χ) 0 (by simp [hmass]), hmass]
  simp [lt_of_lt_of_le j.2 hle]

/-- Number of oracle queries to `p(·)` used by `samp_p` across the `⌈log₂ χ⌉` bit stages
(`main.tex:165`): at most `χ` calls per bit, hence `χ * ⌈log₂ χ⌉` calls total. -/
def bitwiseSamplerQueries (χ : ℕ) : ℕ :=
  χ * Nat.clog 2 χ

lemma bitwiseSamplerQueries_eq (χ : ℕ) : bitwiseSamplerQueries χ = χ * Nat.clog 2 χ := by rfl

end BitwiseSampler

section MainTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Ω : Type*} [MeasurableSpace Ω] {lam : Measure Ω} [SigmaFinite lam]

/-- Explicit oracle acceptance probability computed by the algorithm of Theorem 1
(`main.tex:228-230`):
`a(x) = (χ ‖c‖₂^2)⁻¹ * f^M_Ψ(x) / (∑_j p(j) f^M_{ψ_j}(x))`. -/
noncomputable def superpositionAcceptProb (M : DecomposablePOVM H Ω lam) {χ : ℕ}
    (c : Fin χ → ℂ) (ψ : Fin χ → H) (x : Ω) : ℝ :=
  ((χ : ℝ) * coeffNormSq c)⁻¹ *
    (M.outcomeDensity (∑ j : Fin χ, c j • ψ j) x / mixtureDensity M c ψ x)

lemma superpositionAcceptProb_nonneg (M : DecomposablePOVM H Ω lam) {χ : ℕ}
    (c : Fin χ → ℂ) (ψ : Fin χ → H) (x : Ω) :
    0 ≤ superpositionAcceptProb M c ψ x := by
  unfold superpositionAcceptProb
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg χ) (coeffNormSq_nonneg c)))
    (div_nonneg (M.outcomeDensity_nonneg _ x) (mixtureDensity_nonneg M c ψ x))

/-- By Lemma 3 (`outcomeDensity_div_mixtureDensity_le`), the oracle acceptance probability lies
in `[0, 1]` for every `x ∈ Ω`. -/
lemma superpositionAcceptProb_le_one (M : DecomposablePOVM H Ω lam) {χ : ℕ}
    {c : Fin χ → ℂ} {ψ : Fin χ → H} (hψ : ∀ j, ‖ψ j‖ = 1)
    (hΨ : ‖∑ j : Fin χ, c j • ψ j‖ = 1) (x : Ω) :
    superpositionAcceptProb M c ψ x ≤ 1 := by
  have hK1 : 1 ≤ (χ : ℝ) * coeffNormSq c := one_le_chi_mul_coeffNormSq hψ hΨ
  have hK_pos : 0 < (χ : ℝ) * coeffNormSq c := lt_of_lt_of_le zero_lt_one hK1
  unfold superpositionAcceptProb
  calc ((χ : ℝ) * coeffNormSq c)⁻¹ *
        (M.outcomeDensity (∑ j : Fin χ, c j • ψ j) x / mixtureDensity M c ψ x)
      ≤ ((χ : ℝ) * coeffNormSq c)⁻¹ * ((χ : ℝ) * coeffNormSq c) :=
        mul_le_mul_of_nonneg_left (outcomeDensity_div_mixtureDensity_le M hψ hΨ x)
          (inv_nonneg.mpr hK_pos.le)
    _ = 1 := inv_mul_cancel₀ hK_pos.ne'

/-- The oracle acceptance probability agrees `μ̄`-a.e. with the abstract Radon-Nikodym acceptance
probability `rejectionAcceptProb μ̄ μ^M_Ψ (χ ‖c‖₂^2)` (`main.tex:228-230`). -/
theorem superpositionAcceptProb_ae_eq_rejectionAcceptProb (M : DecomposablePOVM H Ω lam) {χ : ℕ}
    {c : Fin χ → ℂ} {ψ : Fin χ → H} (hψ : ∀ j, ‖ψ j‖ = 1)
    (hΨ : ‖∑ j : Fin χ, c j • ψ j‖ = 1) :
    (fun x ↦ ENNReal.ofReal (superpositionAcceptProb M c ψ x)) =ᵐ[mixtureMeasure M.toPOVM c ψ]
      rejectionAcceptProb (mixtureMeasure M.toPOVM c ψ)
        (M.toPOVM.outcomeMeasure (∑ j : Fin χ, c j • ψ j))
        ((χ : ℝ) * coeffNormSq c) := by
  set Ψ := ∑ j : Fin χ, c j • ψ j
  set μbar := mixtureMeasure M.toPOVM c ψ
  set ν := M.toPOVM.outcomeMeasure Ψ
  set K := (χ : ℝ) * coeffNormSq c
  have hc : c ≠ 0 := coeff_ne_zero_of_norm_superposition_eq_one hΨ
  have hK1 : 1 ≤ K := one_le_chi_mul_coeffNormSq hψ hΨ
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have : IsProbabilityMeasure μbar := mixtureMeasure_isProbabilityMeasure M.toPOVM hc hψ
  have : IsProbabilityMeasure ν := M.toPOVM.outcomeMeasure_isProbabilityMeasure hΨ
  have hμbar_ac : μbar ≪ lam := by
    rw [show μbar = mixtureMeasure M.toPOVM c ψ from rfl, mixtureMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous lam _
  have hν_ac : ν ≪ lam := M.outcomeMeasure_absolutelyContinuous Ψ
  -- Express `ν.rnDeriv μbar` as `ν.rnDeriv lam / μbar.rnDeriv lam` `μbar`-a.e.
  have hrn_div : ν.rnDeriv μbar =ᵐ[μbar] fun x ↦ ν.rnDeriv lam x / μbar.rnDeriv lam x :=
    Measure.rnDeriv_eq_div hν_ac hμbar_ac
  have hrn_ν : ν.rnDeriv lam =ᵐ[μbar] fun x ↦ ENNReal.ofReal (M.outcomeDensity Ψ x) :=
    hμbar_ac.ae_eq (M.rnDeriv_outcomeMeasure Ψ)
  have hrn_μbar : μbar.rnDeriv lam =ᵐ[μbar] fun x ↦ ENNReal.ofReal (mixtureDensity M c ψ x) :=
    hμbar_ac.ae_eq (rnDeriv_mixtureMeasure M c ψ)
  have hrn_le : ∀ᵐ x ∂μbar, ν.rnDeriv μbar x ≤ ENNReal.ofReal K :=
    rnDeriv_outcomeMeasure_mixtureMeasure_le M hψ hΨ
  -- Also `mixtureDensity M c ψ x > 0` for `μbar`-a.e. `x`!
  have hpos_ae : ∀ᵐ x ∂μbar, 0 < mixtureDensity M c ψ x := by
    rw [ae_iff]
    have hset : {x | ¬ 0 < mixtureDensity M c ψ x} = {x | mixtureDensity M c ψ x = 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, not_lt]
      exact ⟨fun h ↦ le_antisymm h (mixtureDensity_nonneg M c ψ x), fun h ↦ h.le⟩
    rw [hset, show μbar = mixtureMeasure M.toPOVM c ψ from rfl, mixtureMeasure_eq_withDensity,
      withDensity_apply _ (measurableSet_eq_fun (measurable_mixtureDensity M c ψ) measurable_const)]
    refine lintegral_eq_zero_iff (by fun_prop) |>.mpr ?_
    refine ae_restrict_of_forall_mem
      (measurableSet_eq_fun (measurable_mixtureDensity M c ψ) measurable_const) fun x hx ↦ ?_
    have hx0 : mixtureDensity M c ψ x = 0 := hx
    simp [hx0]
  filter_upwards [hrn_div, hrn_ν, hrn_μbar, hrn_le, hpos_ae] with x h1 h2 h3 h4 h5
  rw [rejectionAcceptProb, min_eq_right (by
    calc (ENNReal.ofReal K)⁻¹ * ν.rnDeriv μbar x
        ≤ (ENNReal.ofReal K)⁻¹ * ENNReal.ofReal K := mul_le_mul_of_nonneg_left h4 zero_le
      _ = 1 := ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hK_pos).ne' ENNReal.ofReal_ne_top)]
  rw [h1, h2, h3, superpositionAcceptProb,
    ENNReal.ofReal_mul (inv_nonneg.mpr hK_pos.le),
    ENNReal.ofReal_inv_of_pos hK_pos,
    ENNReal.ofReal_div_of_pos h5]

/-- The oracle-based single-trial Markov kernel on `(Fin χ × Ω) → Bool` taking a sample `(J, X)`
from (B) and flipping an acceptance coin with probability `superpositionAcceptProb M c ψ X`. -/
noncomputable def superpositionOracleKernel (M : DecomposablePOVM H Ω lam) {χ : ℕ}
    {c : Fin χ → ℂ} {ψ : Fin χ → H} (_hψ : ∀ j, ‖ψ j‖ = 1)
    (_hΨ : ‖∑ j : Fin χ, c j • ψ j‖ = 1) : Kernel (Fin χ × Ω) Bool where
  toFun jx :=
    ENNReal.ofReal (superpositionAcceptProb M c ψ jx.2) • Measure.dirac true +
      (1 - ENNReal.ofReal (superpositionAcceptProb M c ψ jx.2)) • Measure.dirac false
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    have hfun : (fun jx : Fin χ × Ω ↦
        (ENNReal.ofReal (superpositionAcceptProb M c ψ jx.2) • Measure.dirac true +
          (1 - ENNReal.ofReal (superpositionAcceptProb M c ψ jx.2)) • Measure.dirac false) s) =
        fun jx ↦ ENNReal.ofReal (superpositionAcceptProb M c ψ jx.2) * Measure.dirac true s +
          (1 - ENNReal.ofReal (superpositionAcceptProb M c ψ jx.2)) * Measure.dirac false s := by
      ext jx; simp [add_apply, smul_apply, smul_eq_mul]
    rw [hfun]
    have hm : Measurable (fun jx : Fin χ × Ω ↦
        ENNReal.ofReal (superpositionAcceptProb M c ψ jx.2)) := by
      unfold superpositionAcceptProb
      fun_prop
    exact (hm.mul_const _).add ((measurable_const.sub hm).mul_const _)

instance isMarkovKernel_superpositionOracleKernel (M : DecomposablePOVM H Ω lam) {χ : ℕ}
    {c : Fin χ → ℂ} {ψ : Fin χ → H} (hψ : ∀ j, ‖ψ j‖ = 1)
    (hΨ : ‖∑ j : Fin χ, c j • ψ j‖ = 1) :
    IsMarkovKernel (superpositionOracleKernel M hψ hΨ) := by
  refine ⟨fun jx ↦ ⟨?_⟩⟩
  change (ENNReal.ofReal (superpositionAcceptProb M c ψ jx.2) • Measure.dirac true +
    (1 - ENNReal.ofReal (superpositionAcceptProb M c ψ jx.2)) • Measure.dirac false) Set.univ = 1
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one]
  exact add_tsub_cancel_of_le
    (ENNReal.ofReal_le_one.mpr (superpositionAcceptProb_le_one M hψ hΨ jx.2))

/-- The single-trial joint distribution on `(Fin χ × Ω) × Bool` induced by drawing `(J, X)` from
`jointIndexOutcomeMeasure M.toPOVM c ψ` and applying `superpositionOracleKernel`. -/
noncomputable def superpositionTrialMeasure (M : DecomposablePOVM H Ω lam) {χ : ℕ}
    {c : Fin χ → ℂ} {ψ : Fin χ → H} (hψ : ∀ j, ‖ψ j‖ = 1)
    (hΨ : ‖∑ j : Fin χ, c j • ψ j‖ = 1) : Measure ((Fin χ × Ω) × Bool) :=
  jointIndexOutcomeMeasure M.toPOVM c ψ ⊗ₘ superpositionOracleKernel M hψ hΨ

/-- Projecting `(J, X, ξ)` onto `(X, ξ)` recovers `rejectionTrialMeasure μ̄ μ^M_Ψ (χ ‖c‖₂^2)`
exactly! -/
theorem map_superpositionTrialMeasure_eq_rejectionTrialMeasure (M : DecomposablePOVM H Ω lam)
    {χ : ℕ} {c : Fin χ → ℂ} {ψ : Fin χ → H} (hψ : ∀ j, ‖ψ j‖ = 1)
    (hΨ : ‖∑ j : Fin χ, c j • ψ j‖ = 1) :
    (superpositionTrialMeasure M hψ hΨ).map (fun p : (Fin χ × Ω) × Bool ↦ (p.1.2, p.2)) =
      rejectionTrialMeasure (mixtureMeasure M.toPOVM c ψ)
        (M.toPOVM.outcomeMeasure (∑ j : Fin χ, c j • ψ j))
        ((χ : ℝ) * coeffNormSq c) := by
  set Ψ := ∑ j : Fin χ, c j • ψ j
  set μbar := mixtureMeasure M.toPOVM c ψ
  set K := (χ : ℝ) * coeffNormSq c
  have hc : c ≠ 0 := coeff_ne_zero_of_norm_superposition_eq_one hΨ
  have : IsProbabilityMeasure (jointIndexOutcomeMeasure M.toPOVM c ψ) :=
    jointIndexOutcomeMeasure_isProbabilityMeasure M.toPOVM hc hψ
  have : IsProbabilityMeasure μbar := mixtureMeasure_isProbabilityMeasure M.toPOVM hc hψ
  -- Define the `Ω → Bool` kernel using `superpositionAcceptProb`.
  let κ_oracle : Kernel Ω Bool :=
    { toFun := fun x ↦
        ENNReal.ofReal (superpositionAcceptProb M c ψ x) • Measure.dirac true +
          (1 - ENNReal.ofReal (superpositionAcceptProb M c ψ x)) • Measure.dirac false
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
        have hfun : (fun x : Ω ↦
            (ENNReal.ofReal (superpositionAcceptProb M c ψ x) • Measure.dirac true +
              (1 - ENNReal.ofReal (superpositionAcceptProb M c ψ x)) • Measure.dirac false) s) =
            fun x ↦ ENNReal.ofReal (superpositionAcceptProb M c ψ x) * Measure.dirac true s +
              (1 - ENNReal.ofReal (superpositionAcceptProb M c ψ x)) * Measure.dirac false s := by
          ext x; simp [add_apply, smul_apply, smul_eq_mul]
        rw [hfun]
        have hm : Measurable (fun x : Ω ↦ ENNReal.ofReal (superpositionAcceptProb M c ψ x)) := by
          unfold superpositionAcceptProb
          fun_prop
        exact (hm.mul_const _).add ((measurable_const.sub hm).mul_const _) }
  have : IsMarkovKernel κ_oracle := ⟨fun x ↦ ⟨by
    change (ENNReal.ofReal (superpositionAcceptProb M c ψ x) • Measure.dirac true +
      (1 - ENNReal.ofReal (superpositionAcceptProb M c ψ x)) • Measure.dirac false) Set.univ = 1
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one]
    exact add_tsub_cancel_of_le
      (ENNReal.ofReal_le_one.mpr (superpositionAcceptProb_le_one M hψ hΨ x))⟩⟩
  have h1 : (superpositionTrialMeasure M hψ hΨ).map (fun p : (Fin χ × Ω) × Bool ↦ (p.1.2, p.2)) =
      μbar ⊗ₘ κ_oracle := by
    ext S hS
    have hm_proj : Measurable (fun p : (Fin χ × Ω) × Bool ↦ (p.1.2, p.2)) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_apply hm_proj hS, superpositionTrialMeasure,
      Measure.compProd_apply (hS.preimage hm_proj), Measure.compProd_apply hS]
    rw [show μbar = (jointIndexOutcomeMeasure M.toPOVM c ψ).map Prod.snd from
      (map_snd_jointIndexOutcomeMeasure M.toPOVM c ψ).symm]
    rw [lintegral_map (Kernel.measurable_kernel_prodMk_left hS) measurable_snd]
    rfl
  rw [h1, rejectionTrialMeasure]
  refine Measure.compProd_congr ?_
  filter_upwards [superpositionAcceptProb_ae_eq_rejectionAcceptProb M hψ hΨ] with x hx
  ext s _
  change (ENNReal.ofReal (superpositionAcceptProb M c ψ x) • Measure.dirac true +
    (1 - ENNReal.ofReal (superpositionAcceptProb M c ψ x)) • Measure.dirac false) s =
    (rejectionAcceptProb μbar (M.toPOVM.outcomeMeasure Ψ) K x • Measure.dirac true +
      (1 - rejectionAcceptProb μbar (M.toPOVM.outcomeMeasure Ψ) K x) • Measure.dirac false) s
  rw [hx]

/-- The `n`-trial i.i.d. measure of the oracle algorithm in Theorem 1 (`thm:main`). -/
noncomputable def superpositionAlgorithmMeasure (M : DecomposablePOVM H Ω lam) {χ : ℕ}
    {c : Fin χ → ℂ} {ψ : Fin χ → H} (hψ : ∀ j, ‖ψ j‖ = 1)
    (hΨ : ‖∑ j : Fin χ, c j • ψ j‖ = 1) (n : ℕ) :
    Measure (Fin n → (Fin χ × Ω) × Bool) :=
  Measure.pi fun _ : Fin n ↦ superpositionTrialMeasure M hψ hΨ

/-- The output of the Theorem 1 oracle algorithm on `n` i.i.d. trials `((J_r, X_r), ξ_r)`. -/
def superpositionAlgorithmOutput {χ n : ℕ} (ω : Fin n → (Fin χ × Ω) × Bool) : Option Ω :=
  firstAccepted fun r ↦ ((ω r).1.2, (ω r).2)

/-- Exact query, sample, and arithmetic operation counts for the Theorem 1 algorithm
(`main.tex:140-149, 225-230`). -/
structure SuperpositionSamplerComplexity (χ n : ℕ) where
  /-- Number of i.i.d. samples `(J_r, X_r)` drawn from (B). -/
  samplesUsed : ℕ
  /-- Number of calls to oracle (A1) `f^M_Ψ(·)`. -/
  targetDensityCalls : ℕ
  /-- Number of calls to each oracle (A2) `f^M_{ψ_j}(·)` (per index `j`). -/
  componentDensityCallsPerState : ℕ
  /-- Number of calls to oracle (A3) `p(·)` when precomputing the `χ` weights once. -/
  weightCallsPrecomputed : ℕ
  /-- Number of calls to oracle (A3) `p(·)` per index `j` without precomputation. -/
  weightCallsPerIndex : ℕ
  /-- Total elementary arithmetic and oracle-dispatch operations. -/
  arithmeticOps : ℕ
  /-- Bound `(B)`: at most `n` i.i.d. samples. -/
  samplesUsed_le : samplesUsed ≤ n
  /-- Bound `(A1)`: at most `n` calls to `f^M_Ψ`. -/
  targetDensityCalls_le : targetDensityCalls ≤ n
  /-- Bound `(A2)`: at most `n` calls to each `f^M_{ψ_j}`. -/
  componentDensityCallsPerState_le : componentDensityCallsPerState ≤ n
  /-- Bound `(A3)` with precomputation: `χ` calls to `p`. -/
  weightCallsPrecomputed_le : weightCallsPrecomputed ≤ χ
  /-- Bound `(A3)` per index: at most `n` calls to each `p(j)`. -/
  weightCallsPerIndex_le : weightCallsPerIndex ≤ n
  /-- Arithmetic runtime bound: `O(n χ)` uniformly (hence `O(n)` for fixed `χ`). -/
  arithmeticOps_le : arithmeticOps ≤ χ + n * (2 * χ + 3)

/-- The canonical complexity witness for the `n`-trial rejection algorithm of Theorem 1:
1 precomputation pass over `p(0), …, p(χ-1)` (`χ` calls), followed by `n` trials each
evaluating `f^M_Ψ(X_r)` (1 call), `f^M_{ψ_j}(X_r)` (1 call per `j`), summing `∑_j p(j) f^M_{ψ_j}`
(`2χ` ops), dividing/scaling (`3` ops), and flipping the acceptance coin. -/
def superpositionSamplerComplexity (χ n : ℕ) : SuperpositionSamplerComplexity χ n where
  samplesUsed := n
  targetDensityCalls := n
  componentDensityCallsPerState := n
  weightCallsPrecomputed := χ
  weightCallsPerIndex := n
  arithmeticOps := χ + n * (2 * χ + 3)
  samplesUsed_le := le_rfl
  targetDensityCalls_le := le_rfl
  componentDensityCallsPerState_le := le_rfl
  weightCallsPrecomputed_le := le_rfl
  weightCallsPerIndex_le := le_rfl
  arithmeticOps_le := le_rfl

/-- **Theorem 1** (`thm:main`, `main.tex:137-150`, proof `main.tex:214-233`):
For any decomposable POVM `M`, any normalized superposition `Ψ = ∑_{j=0}^{χ-1} c_j ψ_j` of unit
states, and any `n : ℕ`, the oracle rejection-sampling algorithm using `n` i.i.d. samples
`(J_r, X_r)` and oracle evaluations of `f^M_Ψ`, `{f^M_{ψ_j}}`, and `p`:
1. outputs `none` ("FAIL") with probability at most `exp(-n / (χ ‖c‖₂^2))`,
2. conditioned on succeeding (`isSome`, for `n > 0`), outputs a sample distributed **exactly**
   according to `μ^M_Ψ`, and
3. obeys the oracle query, sample, and `O(n χ)` arithmetic step bounds of
   `SuperpositionSamplerComplexity χ n`. -/
theorem theorem_1_superposition_sampling (M : DecomposablePOVM H Ω lam) {χ : ℕ}
    {c : Fin χ → ℂ} {ψ : Fin χ → H} (hψ : ∀ j, ‖ψ j‖ = 1)
    (hΨ : ‖∑ j : Fin χ, c j • ψ j‖ = 1) (n : ℕ) :
    let Ψ := ∑ j : Fin χ, c j • ψ j
    let P := superpositionAlgorithmMeasure M hψ hΨ n
    P {ω | superpositionAlgorithmOutput ω = none} ≤
        ENNReal.ofReal (Real.exp (-(n : ℝ) / ((χ : ℝ) * coeffNormSq c))) ∧
      (0 < n → ∀ A : Set Ω, MeasurableSet A →
        P[{ω | ∃ x ∈ A, superpositionAlgorithmOutput ω = some x} |
          {ω | (superpositionAlgorithmOutput ω).isSome}] = M.toPOVM.outcomeMeasure Ψ A) ∧
      Nonempty (SuperpositionSamplerComplexity χ n) := by
  intro Ψ P
  set μbar := mixtureMeasure M.toPOVM c ψ
  set ν := M.toPOVM.outcomeMeasure Ψ
  set K := (χ : ℝ) * coeffNormSq c
  have hc : c ≠ 0 := coeff_ne_zero_of_norm_superposition_eq_one hΨ
  have : IsProbabilityMeasure (jointIndexOutcomeMeasure M.toPOVM c ψ) :=
    jointIndexOutcomeMeasure_isProbabilityMeasure M.toPOVM hc hψ
  have : IsProbabilityMeasure (superpositionTrialMeasure M hψ hΨ) :=
    ⟨by rw [superpositionTrialMeasure, Measure.compProd_apply_univ, measure_univ]⟩
  have : IsProbabilityMeasure μbar := mixtureMeasure_isProbabilityMeasure M.toPOVM hc hψ
  have : IsProbabilityMeasure ν := M.toPOVM.outcomeMeasure_isProbabilityMeasure hΨ
  have habs : ν ≪ μbar := outcomeMeasure_absolutelyContinuous_mixtureMeasure M hψ hΨ
  have hbound : ∀ᵐ x ∂μbar, ν.rnDeriv μbar x ≤ ENNReal.ofReal K :=
    rnDeriv_outcomeMeasure_mixtureMeasure_le M hψ hΨ
  -- The projection `π(ω) r = ((ω r).1.2, (ω r).2)` pushes `P` forward to `rejectionIIDMeasure`.
  let proj1 : (Fin χ × Ω) × Bool → Ω × Bool := fun p ↦ (p.1.2, p.2)
  have hproj1_meas : Measurable proj1 :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hproj1_mp : MeasurePreserving proj1 (superpositionTrialMeasure M hψ hΨ)
      (rejectionTrialMeasure μbar ν K) :=
    ⟨hproj1_meas, map_superpositionTrialMeasure_eq_rejectionTrialMeasure M hψ hΨ⟩
  let projN : (Fin n → (Fin χ × Ω) × Bool) → (Fin n → Ω × Bool) := fun ω r ↦ proj1 (ω r)
  have hprojN_mp : MeasurePreserving projN P (rejectionIIDMeasure μbar ν K n) :=
    measurePreserving_pi _ _ fun _ ↦ hproj1_mp
  refine ⟨?_, ?_, ⟨superpositionSamplerComplexity χ n⟩⟩
  · -- Part 1: Failure probability bound `≤ exp(-n / (χ ‖c‖₂^2))`.
    have hpre : {ω | superpositionAlgorithmOutput ω = none} =
        projN ⁻¹' {ω' | firstAccepted ω' = none} := rfl
    rw [hpre, hprojN_mp.measure_preimage (measurableSet_firstAccepted_none n).nullMeasurableSet]
    exact rejectionIIDMeasure_fail_le_exp habs hbound n
  · -- Part 2: Exact conditional distribution `= μ^M_Ψ`.
    intro hn A hA
    have hs_meas : MeasurableSet {ω' : Fin n → Ω × Bool | (firstAccepted ω').isSome} := by
      have heq : {ω' : Fin n → Ω × Bool | (firstAccepted ω').isSome} =
          {ω' : Fin n → Ω × Bool | firstAccepted ω' = none}ᶜ := by
        ext ω'; cases h : firstAccepted ω' <;> simp [h]
      rw [heq]
      exact (measurableSet_firstAccepted_none n).compl
    have ht_meas : MeasurableSet {ω' : Fin n → Ω × Bool | ∃ x ∈ A, firstAccepted ω' = some x} :=
      measurableSet_firstAccepted_some n hA
    have hpre_s : {ω | (superpositionAlgorithmOutput ω).isSome} =
        projN ⁻¹' {ω' | (firstAccepted ω').isSome} := rfl
    have hpre_t : {ω | ∃ x ∈ A, superpositionAlgorithmOutput ω = some x} =
        projN ⁻¹' {ω' | ∃ x ∈ A, firstAccepted ω' = some x} := rfl
    rw [hpre_s, hpre_t, ProbabilityTheory.cond_apply (hs_meas.preimage hprojN_mp.measurable),
      ← Set.preimage_inter,
      hprojN_mp.measure_preimage hs_meas.nullMeasurableSet,
      hprojN_mp.measure_preimage (hs_meas.inter ht_meas).nullMeasurableSet,
      ← ProbabilityTheory.cond_apply hs_meas]
    exact rejectionIIDMeasure_firstAccepted_cond habs hbound hn hA

end MainTheorem

end Papers.arxiv_2501_17071
