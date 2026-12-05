module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sjoerd Dirksen, Felix Krahmer, Patricia
   Römer, Palina Salanevich, "Spectral method for low-dose Poisson and Bernoulli phase
   retrieval", arXiv:2502.13263 (v1), https://arxiv.org/abs/2502.13263. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13263.Models

import Papers.arxiv_2502_13263.ErrataWitness
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Poisson.SmallRate

/-!
# Maximum Observation Bound for Low-Dose Poisson Phase Retrieval

This module formalizes the single-sample Poisson upper-tail bounds, the parameterized
high-probability maximum-observation bound, and Lemma `l: poisson_rv_bound`
(Section 3, lines 414–477 of `arXiv:2502.13263v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_13263.poissonMeasure_real_Ici_le_factorial_div`,
  `Papers.arxiv_2502_13263.pow_div_factorial_le_exp_div_pow`,
  `Papers.arxiv_2502_13263.poissonMeasure_real_Ici_le_exp_div_pow`:
  upper-tail probability bounds `(poissonMeasure r).real (Set.Ici N) ≤ r ^ N / N! ≤ (e r / N) ^ N`.
- `Papers.arxiv_2502_13263.poisson_max_bound_of_pos`:
  parameterized high-probability maximum bound for every `β > 0` with repaired threshold
  `max (2 * Real.exp 2 * (β + 1) * ‖x‖ ^ 2) (β + 1) * Real.log m` following the repaired
  Gaussian maximum bound in `ErrataWitness.lean`.
- `Papers.arxiv_2502_13263.poisson_max_bound`:
  exact statement of Lemma `l: poisson_rv_bound` with threshold
  `max (Real.exp 2 * ‖x‖ ^ 2) (β + 1) * Real.log m`, proved unconditionally via the joint
  Poisson–Gaussian moment generating function.

## Source correspondence

- `spectral_method_for_poisson_and_bernoulli_PR.tex`:
  - Section 3, Lemma `\label{l: poisson_rv_bound}` (lines 414–477):
    `poissonMeasure_real_Ici_le_factorial_div`, `poissonMeasure_real_Ici_le_exp_div_pow`,
    `poisson_max_bound_of_pos`, `poisson_max_bound`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal RealInnerProductSpace ENNReal

namespace Papers.arxiv_2502_13263

/-! ### Single Poisson upper-tail bounds -/

section PoissonTail

/-- Upper-tail probability bound `(poissonMeasure r).real (Set.Ici N) ≤ r ^ N / N!`. -/
theorem poissonMeasure_real_Ici_le_factorial_div (r : ℝ≥0) (N : ℕ) :
    (poissonMeasure r).real (Set.Ici N) ≤ (r : ℝ) ^ N / (N.factorial : ℝ) :=
  TauCeti.Probability.poissonMeasure_real_Ici_le r N

/-- Elementary Stirling-type inequality `x ^ N / N! ≤ (e * x / N) ^ N` for `1 ≤ N` and `0 ≤ x`. -/
theorem pow_div_factorial_le_exp_div_pow {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    x ^ N / (N.factorial : ℝ) ≤ (Real.exp 1 * x / (N : ℝ)) ^ N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hexp_pos : (0 : ℝ) < Real.exp 1 ^ N := pow_pos (Real.exp_pos 1) N
  have hsum_le : (N : ℝ) ^ N / (N.factorial : ℝ) ≤ Real.exp 1 ^ N := by
    calc
      (N : ℝ) ^ N / (N.factorial : ℝ)
          ≤ ∑ i ∈ Finset.range (N + 1), (N : ℝ) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum
          (fun i _ ↦ (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ i / (i.factorial : ℝ)))
          (Finset.mem_range.mpr (Nat.lt_succ_self N))
      _ ≤ Real.exp (N : ℝ) := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg N) (N + 1)
      _ = Real.exp 1 ^ N := by rw [← Real.exp_nat_mul]; ring_nf
  have hdenom_pos : (0 : ℝ) < (N : ℝ) ^ N / Real.exp 1 ^ N := by positivity
  have hdenom_le : (N : ℝ) ^ N / Real.exp 1 ^ N ≤ (N.factorial : ℝ) := by
    rw [div_le_iff₀ hexp_pos]
    rw [div_le_iff₀ hfac_pos] at hsum_le
    linarith
  calc
    x ^ N / (N.factorial : ℝ)
        ≤ x ^ N / ((N : ℝ) ^ N / Real.exp 1 ^ N) :=
      div_le_div_of_nonneg_left (pow_nonneg hx N) hdenom_pos hdenom_le
    _ = (Real.exp 1 * x / (N : ℝ)) ^ N := by rw [div_pow, mul_pow]; field_simp

/-- Single Poisson upper-tail bound `(poissonMeasure r).real (Set.Ici N) ≤ (e * r / N) ^ N`
for `1 ≤ N`. -/
theorem poissonMeasure_real_Ici_le_exp_div_pow (r : ℝ≥0) {N : ℕ} (hN : 1 ≤ N) :
    (poissonMeasure r).real (Set.Ici N) ≤ (Real.exp 1 * (r : ℝ) / (N : ℝ)) ^ N :=
  (poissonMeasure_real_Ici_le_factorial_div r N).trans
    (pow_div_factorial_le_exp_div_pow hN r.coe_nonneg)

end PoissonTail

/-! ### Conditional Poisson tail and product-law reduction -/

section Conditioning

private lemma measurableSet_tail_and_rate {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t B : ℝ) :
    MeasurableSet {p : EuclideanSpace ℝ (Fin n) × ℝ | t ≤ p.2 ∧ ⟪p.1, x⟫ ^ 2 ≤ B} := by
  change MeasurableSet ({p : EuclideanSpace ℝ (Fin n) × ℝ | t ≤ p.2} ∩
    {p : EuclideanSpace ℝ (Fin n) × ℝ | ⟪p.1, x⟫ ^ 2 ≤ B})
  exact (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le ((continuous_fst.inner continuous_const).pow 2).measurable measurable_const)

private lemma poissonSingleLaw_real_tail_and_rate_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {t B : ℝ} (ht : 0 < t) (hB : 0 ≤ B) :
    (poissonSingleLaw n x).real
        {p : EuclideanSpace ℝ (Fin n) × ℝ | t ≤ p.2 ∧ ⟪p.1, x⟫ ^ 2 ≤ B} ≤
      (Real.exp 1 * B / (⌈t⌉₊ : ℝ)) ^ ⌈t⌉₊ := by
  let E : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {p | t ≤ p.2 ∧ ⟪p.1, x⟫ ^ 2 ≤ B}
  let N : ℕ := ⌈t⌉₊
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ht).ne'
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let C : ℝ := (Real.exp 1 * B / (N : ℝ)) ^ N
  have hker : ∀ a : EuclideanSpace ℝ (Fin n),
      poissonSingleKernel n x a (Prod.mk a ⁻¹' E) ≤ ENNReal.ofReal C := by
    intro a
    by_cases ha : ⟪a, x⟫ ^ 2 ≤ B
    · have hpre : Prod.mk a ⁻¹' E = Set.Ici t := by ext y; simp [E, ha]
      rw [hpre, poissonSingleKernel_apply,
        Measure.map_apply (measurable_of_countable (Nat.cast : ℕ → ℝ)) measurableSet_Ici]
      have hcast_pre : ((Nat.cast : ℕ → ℝ) ⁻¹' Set.Ici t) = Set.Ici N := by
        ext k; simp [N, Nat.ceil_le]
      rw [hcast_pre]
      have htail_real : (poissonMeasure (poissonRate x a)).real (Set.Ici N) ≤ C := by
        calc
          (poissonMeasure (poissonRate x a)).real (Set.Ici N)
              ≤ (Real.exp 1 * (poissonRate x a : ℝ) / (N : ℝ)) ^ N :=
            poissonMeasure_real_Ici_le_exp_div_pow (poissonRate x a) hN
          _ ≤ C := by
            refine pow_le_pow_left₀ (by positivity) ?_ N
            rw [coe_poissonRate]; gcongr
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real_def]
      exact ENNReal.ofReal_le_ofReal htail_real
    · have hpre : Prod.mk a ⁻¹' E = ∅ := by ext y; simp [E, ha]
      simp [hpre]
  rw [Measure.real_def, poissonSingleLaw_def,
    Measure.compProd_apply (measurableSet_tail_and_rate x t B)]
  have hlint :
      ∫⁻ a, poissonSingleKernel n x a (Prod.mk a ⁻¹' E) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
        ENNReal.ofReal C := by
    calc
      ∫⁻ a, poissonSingleKernel n x a (Prod.mk a ⁻¹' E) ∂stdGaussian (EuclideanSpace ℝ (Fin n))
          ≤ ∫⁻ _, ENNReal.ofReal C ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := lintegral_mono hker
      _ = ENNReal.ofReal C := by simp
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma poissonSampleLaw_map_fst (m n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (poissonSampleLaw m n x).map (fun ω : Fin m → EuclideanSpace ℝ (Fin n) × ℝ ↦
      fun i ↦ (ω i).1) =
      Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin m ↦ poissonSingleLaw n x)
    (f := fun _ : Fin m ↦ (Prod.fst : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)))
    (fun _ ↦ measurable_fst.aemeasurable)
  rw [poissonSampleLaw_def, hpi]
  congr 1
  exact funext fun _ ↦ fst_poissonSingleLaw n x

private lemma isPoissonPhaseRetrieval_real_exists_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)}
    {y : Fin m → Ω → ℝ} (h : IsPoissonPhaseRetrieval P x a y)
    {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B) :
    P.real {ω | ∃ i : Fin m, T ≤ y i ω} ≤
      (Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {a' | ∃ i : Fin m, B < ⟪a' i, x⟫ ^ 2} +
      (m : ℝ) * (Real.exp 1 * B / (⌈T⌉₊ : ℝ)) ^ ⌈T⌉₊ := by
  have hlaw : HasLaw (fun ω i ↦ (a i ω, y i ω)) (poissonSampleLaw m n x) P :=
    (isPoissonPhaseRetrieval_def P x a y).mp h
  let Ω₀ := Fin m → EuclideanSpace ℝ (Fin n) × ℝ
  let μ : Measure Ω₀ := poissonSampleLaw m n x
  let Ay : Set Ω₀ := {ω' | ∃ i : Fin m, T ≤ (ω' i).2}
  let Ba : Set Ω₀ := {ω' | ∃ i : Fin m, B < ⟪(ω' i).1, x⟫ ^ 2}
  let Ci : Fin m → Set Ω₀ := fun i ↦ {ω' | T ≤ (ω' i).2 ∧ ⟪(ω' i).1, x⟫ ^ 2 ≤ B}
  have hAy_meas : MeasurableSet Ay := by
    have heq : Ay = ⋃ i : Fin m, {ω' : Ω₀ | T ≤ (ω' i).2} := by ext ω'; simp [Ay]
    rw [heq]
    exact MeasurableSet.iUnion fun i ↦
      measurableSet_le measurable_const (measurable_snd.comp (measurable_pi_apply i))
  have hmap_Ay : P.real {ω | ∃ i : Fin m, T ≤ y i ω} = μ.real Ay := by
    have hpre : {ω | ∃ i : Fin m, T ≤ y i ω} = (fun ω i ↦ (a i ω, y i ω)) ⁻¹' Ay := rfl
    rw [hpre, Measure.real_def,
      ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hAy_meas,
      hlaw.map_eq, ← Measure.real_def]
  have hsub : Ay ⊆ Ba ∪ ⋃ i : Fin m, Ci i := by
    rintro ω' ⟨i, hi⟩
    by_cases hbi : B < ⟪(ω' i).1, x⟫ ^ 2
    · exact Or.inl ⟨i, hbi⟩
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi, not_lt.mp hbi⟩)
  let Ba' : Set (Fin m → EuclideanSpace ℝ (Fin n)) := {a' | ∃ i : Fin m, B < ⟪a' i, x⟫ ^ 2}
  have hBa'_meas : MeasurableSet Ba' := by
    have heq : Ba' = ⋃ i : Fin m, {a' : Fin m → EuclideanSpace ℝ (Fin n) | B < ⟪a' i, x⟫ ^ 2} := by
      ext a'; simp [Ba']
    rw [heq]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const
      (((continuous_apply i).inner continuous_const).pow 2).measurable
  have hBa_eq : μ.real Ba =
      (Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real Ba' := by
    have hpre : Ba = (fun ω' : Ω₀ ↦ fun i ↦ (ω' i).1) ⁻¹' Ba' := by ext ω'; simp [Ba, Ba']
    have hπ₁ : Measurable (fun ω' : Ω₀ ↦ fun i ↦ (ω' i).1) :=
      measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
    rw [hpre, Measure.real_def, ← Measure.map_apply hπ₁ hBa'_meas,
      poissonSampleLaw_map_fst, ← Measure.real_def]
  have hCi_bound : ∀ i : Fin m, μ.real (Ci i) ≤ (Real.exp 1 * B / (⌈T⌉₊ : ℝ)) ^ ⌈T⌉₊ := by
    intro i
    have hpre : Ci i = (Function.eval i) ⁻¹' {p | T ≤ p.2 ∧ ⟪p.1, x⟫ ^ 2 ≤ B} := by
      ext ω'; simp only [Ci, Set.mem_ofPred_eq, Set.mem_preimage]
    have hmp := measurePreserving_eval (fun _ : Fin m ↦ poissonSingleLaw n x) i
    dsimp only [μ]
    rw [hpre, poissonSampleLaw_def, Measure.real_def,
      ← Measure.map_apply (measurable_pi_apply i) (measurableSet_tail_and_rate x T B),
      hmp.map_eq, ← Measure.real_def]
    exact poissonSingleLaw_real_tail_and_rate_le x hT hB
  rw [hmap_Ay]
  calc
    μ.real Ay ≤ μ.real (Ba ∪ ⋃ i : Fin m, Ci i) := measureReal_mono hsub
    _ ≤ μ.real Ba + μ.real (⋃ i : Fin m, Ci i) := measureReal_union_le _ _
    _ ≤ μ.real Ba + ∑ i : Fin m, μ.real (Ci i) := by
      gcongr; exact measureReal_iUnion_fintype_le _
    _ ≤ (Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real Ba' +
          ∑ _ : Fin m, (Real.exp 1 * B / (⌈T⌉₊ : ℝ)) ^ ⌈T⌉₊ := by
      rw [hBa_eq]; gcongr with i; exact hCi_bound i
    _ = (Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real Ba' +
          (m : ℝ) * (Real.exp 1 * B / (⌈T⌉₊ : ℝ)) ^ ⌈T⌉₊ := by simp

end Conditioning

/-! ### Repaired parameterized maximum bound -/

section RepairedBound

/-- Repaired high-probability upper bound on `max_{i ∈ [m]} y_i` under the Poisson phase
retrieval model for any `β > 0`, using the repaired threshold
`max (2 * Real.exp 2 * (β + 1) * ‖x‖ ^ 2) (β + 1) * Real.log m`. -/
theorem poisson_max_bound_of_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ} (hm : 1 ≤ m)
    {β : ℝ} (hβ : 0 < β) {x : EuclideanSpace ℝ (Fin n)}
    {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
    (h : IsPoissonPhaseRetrieval P x a y) :
    P.real {ω | ∃ i : Fin m,
      max (2 * Real.exp 2 * (β + 1) * ‖x‖ ^ 2) (β + 1) * Real.log m ≤ y i ω} ≤
      3 * (m : ℝ) ^ (-β) := by
  have := h.isProbabilityMeasure
  by_cases hm1 : m = 1
  · subst hm1
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  · have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    have hm_pos : (0 : ℝ) < m := by positivity
    have hlog_pos : 0 < Real.log m := Real.log_pos hm_gt1
    let τ : ℝ := max (2 * Real.exp 2 * (β + 1) * ‖x‖ ^ 2) (β + 1)
    let T : ℝ := τ * Real.log m
    let B : ℝ := 2 * (β + 1) * ‖x‖ ^ 2 * Real.log m
    have hτ_ge1 : β + 1 ≤ τ := le_max_right _ _
    have hτ_ge2 : 2 * Real.exp 2 * (β + 1) * ‖x‖ ^ 2 ≤ τ := le_max_left _ _
    have hT_pos : 0 < T := mul_pos (lt_of_lt_of_le (by linarith) hτ_ge1) hlog_pos
    let N : ℕ := ⌈T⌉₊
    have hN_ge_T : T ≤ (N : ℝ) := Nat.le_ceil T
    have hratio_le : Real.exp 1 * B / (N : ℝ) ≤ Real.exp (-1) := by
      have h12 : Real.exp (-1) * Real.exp 2 = Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have hnum : Real.exp 1 * B ≤ Real.exp (-1) * T := by
        calc
          Real.exp 1 * B
              = Real.exp (-1) * (2 * Real.exp 2 * (β + 1) * ‖x‖ ^ 2 * Real.log m) := by
            dsimp only [B]; rw [← h12]; ring
          _ ≤ Real.exp (-1) * (τ * Real.log m) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hτ_ge2 hlog_pos.le)
              (Real.exp_pos _).le
          _ = Real.exp (-1) * T := rfl
      calc
        Real.exp 1 * B / (N : ℝ) ≤ Real.exp 1 * B / T :=
          div_le_div_of_nonneg_left (by positivity) hT_pos hN_ge_T
        _ ≤ (Real.exp (-1) * T) / T := div_le_div_of_nonneg_right hnum hT_pos.le
        _ = Real.exp (-1) := mul_div_cancel_right₀ _ hT_pos.ne'
    have hpow_le : (Real.exp 1 * B / (N : ℝ)) ^ N ≤ (m : ℝ) ^ (-(β + 1)) := by
      have hN_ge_log : (β + 1) * Real.log m ≤ (N : ℝ) :=
        (mul_le_mul_of_nonneg_right hτ_ge1 hlog_pos.le).trans hN_ge_T
      calc
        (Real.exp 1 * B / (N : ℝ)) ^ N ≤ (Real.exp (-1)) ^ N :=
          pow_le_pow_left₀ (by positivity) hratio_le N
        _ = Real.exp (-(N : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-((β + 1) * Real.log m)) := Real.exp_le_exp.mpr (neg_le_neg hN_ge_log)
        _ = (m : ℝ) ^ (-(β + 1)) := by rw [Real.rpow_def_of_pos hm_pos]; ring_nf
    have hm_rpow : (m : ℝ) * (m : ℝ) ^ (-(β + 1)) = (m : ℝ) ^ (-β) := by
      calc
        (m : ℝ) * (m : ℝ) ^ (-(β + 1))
            = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(β + 1)) := by rw [Real.rpow_one]
        _ = (m : ℝ) ^ (1 + -(β + 1)) := (Real.rpow_add hm_pos 1 (-(β + 1))).symm
        _ = (m : ℝ) ^ (-β) := by ring_nf
    calc
      P.real {ω | ∃ i : Fin m, T ≤ y i ω}
          ≤ (Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real
              {a' | ∃ i : Fin m, B < ⟪a' i, x⟫ ^ 2} +
            (m : ℝ) * (Real.exp 1 * B / (N : ℝ)) ^ N :=
        isPoissonPhaseRetrieval_real_exists_ge_le h hT_pos (by positivity)
      _ ≤ 2 * (m : ℝ) ^ (-β) + (m : ℝ) * (m : ℝ) ^ (-(β + 1)) := by
        gcongr; exact errata_intermediate_gaussian_max_repaired_strict hm hβ x
      _ = 3 * (m : ℝ) ^ (-β) := by rw [hm_rpow]; ring

end RepairedBound

/-! ### Joint Poisson–Gaussian MGF bound and Lemma `l: poisson_rv_bound` -/

section PoissonLemma

private lemma lintegral_exp_mul_poissonSingleKernel {n : ℕ}
    (x a : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (θ * y)) ∂poissonSingleKernel n x a =
      ENNReal.ofReal (Real.exp ((Real.exp θ - 1) * ⟪a, x⟫ ^ 2)) := by
  let r : ℝ≥0 := poissonRate x a
  let s : ℝ≥0 := ⟨Real.exp θ * (r : ℝ), mul_nonneg (Real.exp_pos θ).le r.coe_nonneg⟩
  rw [poissonSingleKernel_apply,
    lintegral_map (by fun_prop) (measurable_of_countable (Nat.cast : ℕ → ℝ)),
    lintegral_countable']
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal (Real.exp (θ * (k : ℝ))) * poissonMeasure r {k} =
        ENNReal.ofReal (Real.exp ((Real.exp θ - 1) * (r : ℝ)) *
          (Real.exp (-(s : ℝ)) * (s : ℝ) ^ k / (k.factorial : ℝ))) := by
    intro k
    rw [poissonMeasure_singleton, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have hpow : Real.exp (θ * (k : ℝ)) * (r : ℝ) ^ k = (s : ℝ) ^ k := by
      have hexp_pow : Real.exp (θ * (k : ℝ)) = Real.exp θ ^ k := by
        rw [← Real.exp_nat_mul]; ring_nf
      rw [hexp_pow, ← mul_pow]; rfl
    have hexp_sum : Real.exp (-(r : ℝ)) =
        Real.exp ((Real.exp θ - 1) * (r : ℝ)) * Real.exp (-(s : ℝ)) := by
      change Real.exp (-(r : ℝ)) =
        Real.exp ((Real.exp θ - 1) * (r : ℝ)) * Real.exp (-(Real.exp θ * (r : ℝ)))
      rw [← Real.exp_add]; ring_nf
    calc
      Real.exp (θ * (k : ℝ)) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ))
          = Real.exp (-(r : ℝ)) * ((Real.exp (θ * (k : ℝ)) * (r : ℝ) ^ k) / (k.factorial : ℝ)) := by
        ring
      _ = (Real.exp ((Real.exp θ - 1) * (r : ℝ)) * Real.exp (-(s : ℝ))) *
            ((s : ℝ) ^ k / (k.factorial : ℝ)) := by rw [hpow, hexp_sum]
      _ = Real.exp ((Real.exp θ - 1) * (r : ℝ)) *
            (Real.exp (-(s : ℝ)) * (s : ℝ) ^ k / (k.factorial : ℝ)) := by ring
  let g : ℕ → ℝ := fun k ↦
    Real.exp ((Real.exp θ - 1) * (r : ℝ)) *
      (Real.exp (-(s : ℝ)) * (s : ℝ) ^ k / (k.factorial : ℝ))
  have hg_sum : HasSum g (Real.exp ((Real.exp θ - 1) * (r : ℝ))) := by
    simpa [g] using (hasSum_one_poissonMeasure s).mul_left (Real.exp ((Real.exp θ - 1) * (r : ℝ)))
  rw [tsum_congr hterm,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hg_sum.summable, hg_sum.tsum_eq]
  simp [r]

private lemma map_inner_div_norm_stdGaussian_of_ne_zero {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun a ↦ ⟪a, x⟫ / ‖x‖) =
      gaussianReal 0 1 := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := ‖x‖⁻¹ • innerSL ℝ x
  have hL_apply : ∀ v, L v = ⟪v, x⟫ / ‖x‖ := fun v ↦ by
    simp only [L, smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_comm v x]; ring
  have hL_norm : ‖L‖ = 1 := by
    have hinner : ‖innerSL ℝ x‖ = ‖x‖ :=
      (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin n))).norm_map x
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), hinner]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ (Fin n))) L
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, hL_norm, one_pow] at hmap
  have hfun : (⇑L : EuclideanSpace ℝ (Fin n) → ℝ) = fun v ↦ ⟪v, x⟫ / ‖x‖ := funext hL_apply
  rw [hfun] at hmap; simpa using hmap

private lemma lintegral_exp_mul_poissonSingleLaw {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) {θ : ℝ} (hθ_lt : 2 * (Real.exp θ - 1) * ‖x‖ ^ 2 < 1) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (θ * p.2)) ∂poissonSingleLaw n x =
      ENNReal.ofReal ((1 - 2 * (Real.exp θ - 1) * ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)) := by
  rw [poissonSingleLaw_def, Measure.lintegral_compProd (by fun_prop)]
  simp_rw [lintegral_exp_mul_poissonSingleKernel]
  by_cases hx : x = 0
  · subst hx; simp
  · let w : ℝ := (Real.exp θ - 1) * ‖x‖ ^ 2
    have hw : 2 * 1 * w < 1 := by dsimp only [w]; linarith
    have hrew : ∀ a : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (Real.exp ((Real.exp θ - 1) * ⟪a, x⟫ ^ 2)) =
          ENNReal.ofReal (Real.exp (1 * (w * (⟪a, x⟫ / ‖x‖) ^ 2))) := by
      intro a; congr 2; dsimp only [w]
      rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]; ring
    simp_rw [hrew]
    have hmap_int :=
      lintegral_map (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
        (f := fun z : ℝ ↦ ENNReal.ofReal (Real.exp (1 * (w * z ^ 2))))
        (g := fun a : EuclideanSpace ℝ (Fin n) ↦ ⟪a, x⟫ / ‖x‖)
        (by fun_prop) (by fun_prop)
    rw [← hmap_int, map_inner_div_norm_stdGaussian_of_ne_zero hx]
    have hint : Integrable (fun z : ℝ ↦ Real.exp (1 * (w * z ^ 2))) (gaussianReal 0 1) :=
      (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff w 1).mpr hw
    have hmgf : ∫ z : ℝ, Real.exp (1 * (w * z ^ 2)) ∂gaussianReal 0 1 =
        (1 - 2 * 1 * w) ^ (-1 / 2 : ℝ) := by
      change ProbabilityTheory.mgf (fun z ↦ w * z ^ 2) (gaussianReal 0 1) 1 =
        (1 - 2 * 1 * w) ^ (-1 / 2 : ℝ)
      exact TauCeti.Probability.mgf_mul_sq_gaussianReal hw
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun z ↦ (Real.exp_pos _).le), hmgf]
    congr 2; dsimp only [w]; ring

private lemma poissonSingleLaw_real_ge_le_of_mgf {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) {θ T : ℝ} (hθ_nonneg : 0 ≤ θ)
    (hθ_lt : 2 * (Real.exp θ - 1) * ‖x‖ ^ 2 < 1) :
    (poissonSingleLaw n x).real {p | T ≤ p.2} ≤
      Real.exp (-θ * T) * (1 - 2 * (Real.exp θ - 1) * ‖x‖ ^ 2) ^ (-1 / 2 : ℝ) := by
  let f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (Real.exp (θ * p.2))
  have hsub : {p : EuclideanSpace ℝ (Fin n) × ℝ | T ≤ p.2} ⊆
      {p | ENNReal.ofReal (Real.exp (θ * T)) ≤ f p} := fun p hp ↦
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp hθ_nonneg))
  have hmarkov :
      ENNReal.ofReal (Real.exp (θ * T)) * (poissonSingleLaw n x) {p | T ≤ p.2} ≤
        ENNReal.ofReal ((1 - 2 * (Real.exp θ - 1) * ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)) := by
    calc
      ENNReal.ofReal (Real.exp (θ * T)) * (poissonSingleLaw n x) {p | T ≤ p.2}
          ≤ ENNReal.ofReal (Real.exp (θ * T)) *
              (poissonSingleLaw n x) {p | ENNReal.ofReal (Real.exp (θ * T)) ≤ f p} :=
        mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le
      _ ≤ ∫⁻ p, f p ∂poissonSingleLaw n x := mul_meas_ge_le_lintegral (by fun_prop) _
      _ = ENNReal.ofReal ((1 - 2 * (Real.exp θ - 1) * ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)) :=
        lintegral_exp_mul_poissonSingleLaw x hθ_lt
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Measure.real_def,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith) _)] at htoReal
  calc
    (poissonSingleLaw n x).real {p | T ≤ p.2}
        = Real.exp (-θ * T) * (Real.exp (θ * T) * (poissonSingleLaw n x).real {p | T ≤ p.2}) := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ ≤ Real.exp (-θ * T) * (1 - 2 * (Real.exp θ - 1) * ‖x‖ ^ 2) ^ (-1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left htoReal (Real.exp_pos _).le

/-- Lemma `l: poisson_rv_bound` (Section 3, lines 414–477 of `arXiv:2502.13263v1`):
there exists `β > 0` such that under the Poisson phase retrieval model with `m ≥ 1`
observations and signal `x`,
`P(∃ i ∈ [m], max (e ^ 2 * ‖x‖ ^ 2) (β + 1) * log m ≤ y_i) ≤ 3 * m ^ (-β)`. -/
theorem poisson_max_bound :
    ∃ β : ℝ, 0 < β ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ} (_hm : 1 ≤ m)
        {x : EuclideanSpace ℝ (Fin n)} {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)}
        {y : Fin m → Ω → ℝ},
        IsPoissonPhaseRetrieval P x a y →
        P.real {ω | ∃ i : Fin m,
          max (Real.exp 2 * ‖x‖ ^ 2) (β + 1) * Real.log m ≤ y i ω} ≤
          3 * (m : ℝ) ^ (-β) := by
  refine ⟨1 / 10, by norm_num, ?_⟩
  intro Ω _ P m n hm x a y h
  have hlaw : HasLaw (fun ω i ↦ (a i ω, y i ω)) (poissonSampleLaw m n x) P :=
    (isPoissonPhaseRetrieval_def P x a y).mp h
  have := h.isProbabilityMeasure
  by_cases hm1 : m = 1
  · subst hm1
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  · have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    have hm_pos : (0 : ℝ) < m := by positivity
    have hlog_pos : 0 < Real.log m := Real.log_pos hm_gt1
    let β : ℝ := 1 / 10
    let τ : ℝ := max (Real.exp 2 * ‖x‖ ^ 2) (β + 1)
    let T : ℝ := τ * Real.log m
    have hexp1_lb : (8 / 3 : ℝ) ≤ Real.exp 1 := by
      have hs := Real.sum_le_exp_of_nonneg zero_le_one 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial] at hs
      norm_num at hs; linarith
    have hexp1_ub : Real.exp 1 ≤ 2.72 := (Real.exp_one_lt_d9.le).trans (by norm_num)
    have hexp2_lb : (64 / 9 : ℝ) ≤ Real.exp 2 := by
      have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [he2]; nlinarith
    have hsingle_bound : (poissonSingleLaw n x).real {p | T ≤ p.2} ≤
        3 * (m : ℝ) ^ (-(β + 1)) := by
      have hexist_θ : ∃ θ : ℝ, 0 ≤ θ ∧
          2 * (Real.exp θ - 1) * ‖x‖ ^ 2 ≤ 8 / 9 ∧
          (β + 1) * Real.log m ≤ θ * T := by
        by_cases hx_small : ‖x‖ ^ 2 ≤ 1 / 4
        · refine ⟨1, zero_le_one, ?_, ?_⟩
          · have h1 : 0 ≤ Real.exp 1 - 1 := by linarith
            nlinarith [sq_nonneg ‖x‖]
          · calc
              (β + 1) * Real.log m ≤ τ * Real.log m :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_pos.le
              _ = 1 * T := by simp [T]
        · push Not at hx_small
          have hτ_lb : 16 / 9 ≤ τ := by
            have h1 : Real.exp 2 * ‖x‖ ^ 2 ≤ τ := le_max_left _ _
            nlinarith
          have hτ_pos : 0 < τ := by linarith
          have h3τ_pos : 0 < 3 / τ := by positivity
          refine ⟨Real.log (1 + 3 / τ), Real.log_nonneg (by linarith), ?_, ?_⟩
          · have hexp_eq : Real.exp (Real.log (1 + 3 / τ)) - 1 = 3 / τ := by
              rw [Real.exp_log (by positivity)]; ring
            rw [hexp_eq]
            have h1 : Real.exp 2 * ‖x‖ ^ 2 ≤ τ := le_max_left _ _
            have h2 : ‖x‖ ^ 2 ≤ τ / Real.exp 2 := by
              rw [le_div_iff₀ (Real.exp_pos 2)]; linarith
            calc
              2 * (3 / τ) * ‖x‖ ^ 2 ≤ 2 * (3 / τ) * (τ / Real.exp 2) := by gcongr
              _ = 6 / Real.exp 2 := by field_simp; ring
              _ ≤ 6 / (64 / 9) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hexp2_lb
              _ ≤ 8 / 9 := by norm_num
          · have hlog_lb : (3 / τ) / (1 + 3 / τ) ≤ Real.log (1 + 3 / τ) := by
              have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 3 / τ by positivity)
              have h2 : 1 - (1 + 3 / τ)⁻¹ = (3 / τ) / (1 + 3 / τ) := by field_simp; ring
              linarith
            have hden_ub : 1 + 3 / τ ≤ 43 / 16 := by
              have hdiv : 3 / τ ≤ 3 / (16 / 9) :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) hτ_lb
              linarith
            have hθ_lb : (48 / 43) / τ ≤ Real.log (1 + 3 / τ) := by
              calc
                (48 / 43) / τ = (3 / τ) / (43 / 16) := by ring
                _ ≤ (3 / τ) / (1 + 3 / τ) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ub
                _ ≤ Real.log (1 + 3 / τ) := hlog_lb
            calc
              (β + 1) * Real.log m ≤ (48 / 43) * Real.log m := by dsimp only [β]; nlinarith
              _ = ((48 / 43) / τ) * (τ * Real.log m) := by field_simp
              _ ≤ Real.log (1 + 3 / τ) * T :=
                mul_le_mul_of_nonneg_right hθ_lb (mul_nonneg hτ_pos.le hlog_pos.le)
      rcases hexist_θ with ⟨θ, hθ_nonneg, hθ_lt, hθT⟩
      have hpref : (1 - 2 * (Real.exp θ - 1) * ‖x‖ ^ 2) ^ (-1 / 2 : ℝ) ≤ 3 := by
        have hnine : (1 / 9 : ℝ) ^ (-1 / 2 : ℝ) = 3 := by
          have h9 : (1 / 9 : ℝ) = (3 : ℝ) ^ (-2 : ℝ) := by norm_num
          rw [h9, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith [Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 9)
          (by linarith : (1 / 9 : ℝ) ≤ 1 - 2 * (Real.exp θ - 1) * ‖x‖ ^ 2)
          (by norm_num : (-1 / 2 : ℝ) ≤ 0)]
      have hexp_bound : Real.exp (-θ * T) ≤ (m : ℝ) ^ (-(β + 1)) := by
        calc
          Real.exp (-θ * T) ≤ Real.exp (-((β + 1) * Real.log m)) :=
            Real.exp_le_exp.mpr (by linarith)
          _ = (m : ℝ) ^ (-(β + 1)) := by rw [Real.rpow_def_of_pos hm_pos]; ring_nf
      calc
        (poissonSingleLaw n x).real {p | T ≤ p.2}
            ≤ Real.exp (-θ * T) * (1 - 2 * (Real.exp θ - 1) * ‖x‖ ^ 2) ^ (-1 / 2 : ℝ) :=
          poissonSingleLaw_real_ge_le_of_mgf x hθ_nonneg (lt_of_le_of_lt hθ_lt (by norm_num))
        _ ≤ (m : ℝ) ^ (-(β + 1)) * 3 := mul_le_mul hexp_bound hpref
          (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hm_pos.le _)
        _ = 3 * (m : ℝ) ^ (-(β + 1)) := by ring
    let Ω₀ := Fin m → EuclideanSpace ℝ (Fin n) × ℝ
    let μ : Measure Ω₀ := poissonSampleLaw m n x
    let Ay : Set Ω₀ := {ω' | ∃ i : Fin m, T ≤ (ω' i).2}
    have hAy_meas : MeasurableSet Ay := by
      have heq : Ay = ⋃ i : Fin m, {ω' : Ω₀ | T ≤ (ω' i).2} := by ext ω'; simp [Ay]
      rw [heq]
      exact MeasurableSet.iUnion fun i ↦
        measurableSet_le measurable_const (measurable_snd.comp (measurable_pi_apply i))
    have hAy_union : Ay = ⋃ i : Fin m, (Function.eval i) ⁻¹' {p | T ≤ p.2} := by
      ext ω'; simp only [Ay, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
    have hm_rpow : (m : ℝ) * (3 * (m : ℝ) ^ (-(β + 1))) = 3 * (m : ℝ) ^ (-β) := by
      calc
        (m : ℝ) * (3 * (m : ℝ) ^ (-(β + 1)))
            = 3 * ((m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(β + 1))) := by rw [Real.rpow_one]; ring
        _ = 3 * (m : ℝ) ^ (1 + -(β + 1)) := by rw [← Real.rpow_add hm_pos]
        _ = 3 * (m : ℝ) ^ (-β) := by ring_nf
    calc
      P.real {ω | ∃ i : Fin m, T ≤ y i ω}
          = μ.real Ay := by
        have hpre : {ω | ∃ i : Fin m, T ≤ y i ω} = (fun ω i ↦ (a i ω, y i ω)) ⁻¹' Ay := rfl
        rw [hpre, Measure.real_def,
          ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hAy_meas,
          hlaw.map_eq, ← Measure.real_def]
      _ = μ.real (⋃ i : Fin m, (Function.eval i) ⁻¹' {p | T ≤ p.2}) := by rw [hAy_union]
      _ ≤ ∑ i : Fin m, μ.real ((Function.eval i) ⁻¹' {p | T ≤ p.2}) :=
        measureReal_iUnion_fintype_le _
      _ = ∑ _ : Fin m, (poissonSingleLaw n x).real {p | T ≤ p.2} := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmp := measurePreserving_eval (fun _ : Fin m ↦ poissonSingleLaw n x) i
        dsimp only [μ]
        rw [poissonSampleLaw_def, Measure.real_def,
          ← Measure.map_apply (measurable_pi_apply i)
            (measurableSet_le measurable_const measurable_snd),
          hmp.map_eq, ← Measure.real_def]
      _ ≤ ∑ _ : Fin m, 3 * (m : ℝ) ^ (-(β + 1)) := Finset.sum_le_sum fun _ _ ↦ hsingle_bound
      _ = (m : ℝ) * (3 * (m : ℝ) ^ (-(β + 1))) := by simp
      _ = 3 * (m : ℝ) ^ (-β) := hm_rpow

end PoissonLemma

end Papers.arxiv_2502_13263
