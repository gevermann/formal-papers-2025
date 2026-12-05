/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P\'eter P. Varj\'u, Max Wenqiang Xu, "A
   random polynomial with multiplicative coefficients is almost surely irreducible",
   arXiv:2511.04240 (v2), https://arxiv.org/abs/2511.04240 (DOI:
   https://doi.org/10.1093/imrn/rnag178). Original paper copyright (c) 2025-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2511_04240.FeketeDistribution

import Mathlib.RingTheory.Polynomial.GaussLemma
import Papers.arxiv_2511_04240.DistinctFactors
import Papers.arxiv_2511_04240.NumberOfRoots

/-!
# Irreducibility of Random Multiplicative Polynomials and Fekete Polynomials

This module formalizes Section 5 (`thm: random`, `sc:proof-thm`) and Section 6 (`cr:pd`,
`sc:proof-cor`) of Péter P. Varjú and Max Wenqiang Xu, *A random polynomial with multiplicative
coefficients is almost surely irreducible* (`arXiv:2511.04240`,
`Fekete_Polynomial.tex`), together with the erratum
disproof (under standard Lean axioms) at $d = 0$ and joint intended-domain non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2511_04240.divX_randPoly_of_one_le`, `Papers.arxiv_2511_04240.divX_feketePoly`,
  `isPrimitive_randShiftPoly`, `measurableSet_randShiftPoly`,
  `Papers.arxiv_2511_04240.measurable_comp_randShiftPoly`,
  `Papers.arxiv_2511_04240.integrable_comp_randShiftPoly_of_bound`: bridges between $P_d(x)/x$,
  $F_{d,p}(x)/x$, primitivity, and measurability/integrability on `SampleSpace`.
* `Papers.arxiv_2511_04240.exists_prob_irreducible_randShiftPoly_ge`,
  `Papers.arxiv_2511_04240.exists_prob_irreducible_divX_randPoly_ge`,
  `exists_prob_irreducible_randShiftPoly_succ_ge`: Theorem `thm: random`, proving
  $\mathbb{P}[P_d(x)/x \text{ is irreducible over } \mathbb{Z}] \ge 1 - C d^{-1/2+\varepsilon}$
  for all $d \ge 1$ under `DedekindRiemannHypothesis`, uniformly for every `[IsRandomMultSeq X]`
  (covering both `multCoeff` and `sqfreeMultCoeff`).
* `Papers.arxiv_2511_04240.not_thm_random_at_zero`: disproof (under standard Lean axioms) of
  `thm: random` at $d = 0$ for all $\varepsilon > 1/2$ ($P_0(x)/x = 0$ is never irreducible, while
  $1 - C \cdot 0^{-1/2+\varepsilon} = 1$).
* `Papers.arxiv_2511_04240.toReal_uniformOn_primesInRange_eq_card_div`,
  `Papers.arxiv_2511_04240.exists_prob_irreducible_feketeShiftPoly_uniform_ge`,
  `Papers.arxiv_2511_04240.exists_prob_irreducible_feketeShiftPoly_ge`,
  `Papers.arxiv_2511_04240.exists_prob_irreducible_divX_feketePoly_ge`: Corollary `cr:pd`, proving
  $\mathbb{P}[F_{d,f}(x)/x \text{ is irreducible over } \mathbb{Z}] \ge 1 - C d^{-1/2+\varepsilon}$
  for uniformly sampled primes $p \in (d, f(d)]$ whenever $f(d) > 2^{2\pi(d)} d^4$ under
  `DedekindRiemannHypothesis`.
* `Papers.arxiv_2511_04240.thm_random_intended_domain_witness`,
  `cr_pd_intended_domain_witness`: joint intended-domain non-vacuity witnesses for
  Theorem `thm: random` (distinguishing `multCoeff` and `sqfreeMultCoeff` at $d = 4$) and
  Corollary `cr:pd` (explicit $f(d) = 2^{2\pi(d)} d^4 + 1$ with irreducible $F_{2,3}(x)/x = 1 - x$).

## Source correspondence

Corresponds to `Fekete_Polynomial.tex`:
* Section 1 (`\label{thm: random}`, lines 167–172) and Section 5 (`\label{sc:proof-thm}`,
  lines 971–1029): `Papers.arxiv_2511_04240.exists_prob_irreducible_randShiftPoly_ge`,
  `Papers.arxiv_2511_04240.exists_prob_irreducible_divX_randPoly_ge`, and
  `Papers.arxiv_2511_04240.exists_prob_irreducible_randShiftPoly_succ_ge`.
* Section 1 (`\label{cr:pd}`, lines 220–230) and Section 6 (`\label{sc:proof-cor}`,
  lines 1050–1080): `Papers.arxiv_2511_04240.exists_prob_irreducible_feketeShiftPoly_uniform_ge`,
  `Papers.arxiv_2511_04240.exists_prob_irreducible_feketeShiftPoly_ge`, and
  `Papers.arxiv_2511_04240.exists_prob_irreducible_divX_feketePoly_ge`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial
open scoped ENNReal

namespace Papers.arxiv_2511_04240

/-! ### `divX` Bridges, Primitivity, and Measurability -/

section BridgesAndMeasurability

/-- For `1 ≤ d`, dividing `randPoly X d ω` by `X` yields `randShiftPoly X (d - 1) ω`. -/
theorem divX_randPoly_of_one_le (X : SampleSpace → ℕ → ℤ) {d : ℕ} (hd : 1 ≤ d)
    (ω : SampleSpace) :
    (randPoly X d ω).divX = randShiftPoly X (d - 1) ω := by
  ext k
  simp only [Polynomial.coeff_divX, randPoly_coeff, randShiftPoly_coeff]
  by_cases hk : k ≤ d - 1
  · have h1 : k + 1 ≤ d := by omega
    simp [hk, h1]
  · have h2 : ¬ k + 1 ≤ d := by omega
    simp [hk, h2]

/-- Dividing `feketePoly d p` by `X` yields `feketeShiftPoly d p`. -/
theorem divX_feketePoly (d p : ℕ) : (feketePoly d p).divX = feketeShiftPoly d p := by
  ext k
  simp only [Polynomial.coeff_divX, feketePoly_coeff, feketeShiftPoly_coeff]
  by_cases hk : k + 1 ≤ d
  · simp [hk]
  · simp [hk]

/-- Every realization of `randShiftPoly X d ω` is primitive in `ℤ[X]` since its constant term is
`1`. -/
theorem isPrimitive_randShiftPoly (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X]
    (d : ℕ) (ω : SampleSpace) :
    (randShiftPoly X d ω).IsPrimitive :=
  Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun r hr ↦
    isUnit_of_dvd_one (by
      simpa [Polynomial.coeff_zero_eq_eval_zero, randShiftPoly_eval_zero] using
        (Polynomial.C_dvd_iff_dvd_coeff r (randShiftPoly X d ω)).mp hr 0)

/-- Any event depending solely on `randShiftPoly X m ω` is measurable in `SampleSpace`. -/
theorem measurableSet_randShiftPoly (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X]
    (m : ℕ) (P : ℤ[X] → Prop) :
    MeasurableSet {ω : SampleSpace | P (randShiftPoly X m ω)} := by
  classical
  let polyOfVec : (Fin (m + 1) → ℤ) → ℤ[X] := fun v ↦
    ∑ n : Fin (m + 1), Polynomial.C (v n) * Polynomial.X ^ (n : ℕ)
  have hpoly : ∀ ω : SampleSpace,
      polyOfVec (fun n : Fin (m + 1) ↦ X ω (n.1 + 1)) = randShiftPoly X m ω := fun ω ↦ by
    ext k
    rw [randShiftPoly_coeff]
    dsimp only [polyOfVec]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k ≤ m
    · have hklt : k < m + 1 := by omega
      rw [Finset.sum_eq_single ⟨k, hklt⟩
        (fun n _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [hk]
    · rw [Finset.sum_eq_zero fun n _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hk).symm
  have hset : {ω : SampleSpace | P (randShiftPoly X m ω)} =
      (fun ω (n : Fin (m + 1)) ↦ X ω (n.1 + 1)) ⁻¹' {v : Fin (m + 1) → ℤ | P (polyOfVec v)} := by
    ext ω
    simp [hpoly ω]
  rw [hset]
  have hS_meas : MeasurableSet {v : Fin (m + 1) → ℤ | P (polyOfVec v)} := by
    have hUnion : {v : Fin (m + 1) → ℤ | P (polyOfVec v)} =
        ⋃ v ∈ {v : Fin (m + 1) → ℤ | P (polyOfVec v)}, ({v} : Set (Fin (m + 1) → ℤ)) := by
      ext v
      simp
    rw [hUnion]
    refine MeasurableSet.biUnion (Set.to_countable _) fun v _ ↦ ?_
    have hpi : ({v} : Set (Fin (m + 1) → ℤ)) = Set.univ.pi (fun i ↦ ({v i} : Set ℤ)) := by
      ext w
      simp [funext_iff]
    rw [hpi]
    exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (v i)
  exact hS_meas.preimage (Measurable.of_eval fun i ↦ IsRandomMultSeq.measurable (i.1 + 1))

/-- Any function composed with `randShiftPoly X m` is measurable on `SampleSpace`. -/
theorem measurable_comp_randShiftPoly {β : Type*} [MeasurableSpace β]
    (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X] (m : ℕ) (f : ℤ[X] → β) :
    Measurable fun ω : SampleSpace ↦ f (randShiftPoly X m ω) :=
  fun s _ ↦ measurableSet_randShiftPoly X m fun Q ↦ f Q ∈ s

/-- Any uniformly bounded real-valued function of `randShiftPoly X m ω` is integrable with respect
to `multMeasure`. -/
theorem integrable_comp_randShiftPoly_of_bound (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X]
    (m : ℕ) (f : ℤ[X] → ℝ) (B : ℝ) (hB : ∀ ω : SampleSpace, ‖f (randShiftPoly X m ω)‖ ≤ B) :
    Integrable (fun ω : SampleSpace ↦ f (randShiftPoly X m ω)) multMeasure :=
  Integrable.of_bound (measurable_comp_randShiftPoly X m f).aestronglyMeasurable B
    (Filter.Eventually.of_forall hB)

private lemma toReal_multMeasure_compl_randShiftPoly (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X]
    (m : ℕ) (P : ℤ[X] → Prop) :
    (multMeasure {ω : SampleSpace | P (randShiftPoly X m ω)}).toReal =
      1 - (multMeasure {ω : SampleSpace | ¬ P (randShiftPoly X m ω)}).toReal := by
  have hcompl : {ω : SampleSpace | P (randShiftPoly X m ω)} =
      ({ω : SampleSpace | ¬ P (randShiftPoly X m ω)})ᶜ := by
    ext ω
    simp
  rw [hcompl, measure_compl (measurableSet_randShiftPoly X m fun Q ↦ ¬ P Q) (measure_ne_top _ _),
    measure_univ, ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]

end BridgesAndMeasurability

/-! ### Theorem `thm: random` (Section 5) -/

section MainTheoremSection

private lemma exists_nat_threshold_log_pow_mul_rpow_neg_lt (k : ℕ) {α η : ℝ}
    (hα : 0 < α) (hη : 0 < η) :
    ∃ m₀ : ℕ, 4 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → (Real.log (m : ℝ)) ^ k * (m : ℝ) ^ (-α) < η := by
  rcases eq_or_ne k 0 with rfl | hk
  · refine ⟨max 4 (Nat.ceil (η ^ (-1 / α)) + 1), le_max_left _ _, fun m hm ↦ ?_⟩
    have hm_gt : η ^ (-1 / α) < (m : ℝ) := by
      have : (Nat.ceil (η ^ (-1 / α)) : ℝ) + 1 ≤ m := by
        exact_mod_cast (le_max_right _ _).trans hm
      linarith [Nat.le_ceil (η ^ (-1 / α))]
    have hrpow : (m : ℝ) ^ (-α) < η := by
      have hneg := Real.rpow_lt_rpow_of_neg (by positivity) hm_gt (neg_lt_zero.mpr hα)
      rwa [← Real.rpow_mul hη.le, show (-1 / α) * (-α) = 1 by field_simp, Real.rpow_one] at hneg
    simpa using hrpow
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let β : ℝ := α / (2 * (k : ℝ))
    have hβ : 0 < β := by positivity
    let C : ℝ := (1 / β) ^ k
    have hC : 0 < C := by positivity
    refine ⟨max 4 (Nat.ceil ((C / η) ^ (2 / α)) + 1), le_max_left _ _, fun m hm ↦ ?_⟩
    have hm4 : 4 ≤ m := (le_max_left _ _).trans hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log (m : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have hlog_le : Real.log (m : ℝ) ≤ (1 / β) * (m : ℝ) ^ β := by
      have h1 : β * Real.log (m : ℝ) = Real.log ((m : ℝ) ^ β) := (Real.log_rpow hm_pos β).symm
      have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hm_pos β)
      rw [one_div, inv_mul_eq_div, le_div_iff₀' hβ]
      linarith
    have hlog_pow : (Real.log (m : ℝ)) ^ k ≤ C * (m : ℝ) ^ (α / 2) := by
      calc (Real.log (m : ℝ)) ^ k
          ≤ ((1 / β) * (m : ℝ) ^ β) ^ k := pow_le_pow_left₀ hlog_nn hlog_le k
        _ = C * ((m : ℝ) ^ β) ^ k := by rw [mul_pow]
        _ = C * (m : ℝ) ^ (α / 2) := by
            rw [← Real.rpow_natCast ((m : ℝ) ^ β) k, ← Real.rpow_mul hm_pos.le]
            congr 2
            dsimp only [β]
            field_simp
    have hm_gt : (C / η) ^ (2 / α) < (m : ℝ) := by
      have : (Nat.ceil ((C / η) ^ (2 / α)) : ℝ) + 1 ≤ m := by
        exact_mod_cast (le_max_right _ _).trans hm
      linarith [Nat.le_ceil ((C / η) ^ (2 / α))]
    have hrpow_lt : (m : ℝ) ^ (-α / 2) < η / C := by
      have hneg := Real.rpow_lt_rpow_of_neg (by positivity) hm_gt (show -α / 2 < 0 by linarith)
      rwa [← Real.rpow_mul (by positivity),
        show (2 / α) * (-α / 2) = -1 by field_simp, Real.rpow_neg_one, inv_div] at hneg
    calc (Real.log (m : ℝ)) ^ k * (m : ℝ) ^ (-α)
        ≤ (C * (m : ℝ) ^ (α / 2)) * (m : ℝ) ^ (-α) :=
          mul_le_mul_of_nonneg_right hlog_pow (by positivity)
      _ = C * (m : ℝ) ^ (-α / 2) := by
          rw [mul_assoc, ← Real.rpow_add hm_pos]
          congr 2
          ring
      _ < C * (η / C) := mul_lt_mul_of_pos_left hrpow_lt hC
      _ = η := mul_div_cancel₀ η hC.ne'

private lemma dyadicWindow_prime_params {m q d₁ q₁ l : ℕ} {ε' : ℝ}
    (hm4 : 4 ≤ m) (hmd₁ : d₁ ≤ m) (hmq₁ : q₁ ≤ m) (hε' : 0 < ε')
    (hl : 5 / ε' ≤ (l : ℝ)) (hq_prime : Nat.Prime q)
    (hwin_ne : NumberField.dyadicLogWindow (5 * Real.log (m : ℝ)) (Real.log (q : ℝ)) ≠ 0) :
    q ≠ 2 ∧ q₁ ≤ q ∧ d₁ ≤ m ∧ m < q ∧
      ε'⁻¹ * (Real.log (q : ℝ) / Real.log (m : ℝ)) ≤ (l : ℝ) := by
  have hmem : Real.log (q : ℝ) ∈ Set.Ioc (5 * Real.log (m : ℝ) - Real.log 2)
      (5 * Real.log (m : ℝ)) := by
    by_contra hnot
    exact hwin_ne (NumberField.dyadicLogWindow_of_notMem hnot)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hm5_div2_lt : (m : ℝ) ^ (5 : ℕ) / 2 < (q : ℝ) := by
    have hexp := Real.exp_lt_exp.mpr hmem.1
    rw [Real.exp_sub, Real.exp_log two_pos, Real.exp_log hq_pos,
      show 5 * Real.log (m : ℝ) = ((5 : ℕ) : ℝ) * Real.log (m : ℝ) by norm_num,
      ← Real.log_pow, Real.exp_log (pow_pos hm_pos 5)] at hexp
    exact hexp
  have hmq : m < q := by
    have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    have hm_lt : (m : ℝ) < (m : ℝ) ^ (5 : ℕ) / 2 := by
      have h16 : (16 : ℝ) ≤ (m : ℝ) ^ (4 : ℕ) := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hm_ge4 4
        linarith [show (4 : ℝ) ^ (4 : ℕ) = 256 by norm_num]
      nlinarith [show (m : ℝ) ^ (5 : ℕ) = (m : ℝ) * (m : ℝ) ^ (4 : ℕ) by ring]
    exact_mod_cast hm_lt.trans hm5_div2_lt
  have hratio : ε'⁻¹ * (Real.log (q : ℝ) / Real.log (m : ℝ)) ≤ (l : ℝ) := by
    have hdiv : Real.log (q : ℝ) / Real.log (m : ℝ) ≤ 5 :=
      (div_le_iff₀ hlogm_pos).mpr hmem.2
    calc ε'⁻¹ * (Real.log (q : ℝ) / Real.log (m : ℝ))
        ≤ ε'⁻¹ * 5 := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hε'.le)
      _ = 5 / ε' := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ (l : ℝ) := hl
  exact ⟨by omega, by omega, hmd₁, hmq, hratio⟩

private lemma prob_not_irreducible_of_window_bounds
    (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X]
    {m : ℕ} (hm1 : 1 ≤ m) {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_le1 : δ ≤ 1)
    (W : Finset ℕ) (hW_prime : ∀ q ∈ W, Nat.Prime q) (w : ℕ → ℝ) (hw_nn : ∀ q ∈ W, 0 ≤ w q)
    (hW_hi : ∑ q ∈ W, w q ≤ 1 + (1 / 2 : ℝ) * δ) (hW_le2 : ∑ q ∈ W, w q ≤ 2)
    (hpointwise_df : ∀ ω : SampleSpace,
      |(∑ q ∈ W, (rootsModCount (randShiftPoly X m ω) q : ℝ) * w q) -
          ((distinctIrredFactors (randShiftPoly X m ω)).card : ℝ)| ≤ (1 / 2 : ℝ) * δ)
    (hq_exp_bounds : ∀ q ∈ W,
      (∫ ω, (rootsModCount (randShiftPoly X m ω) q : ℝ) ∂multMeasure) * w q ≤ (1 + δ) * w q ∧
      (∫ ω, (doubleRootsModCount (randShiftPoly X m ω) q : ℝ) ∂multMeasure) * w q ≤ δ * w q) :
    (multMeasure {ω : SampleSpace | ¬ Irreducible (randShiftPoly X m ω)}).toReal ≤ 7 * δ := by
  have hint_card : Integrable
      (fun ω : SampleSpace ↦ ((distinctIrredFactors (randShiftPoly X m ω)).card : ℝ))
      multMeasure :=
    integrable_comp_randShiftPoly_of_bound X m (fun Q ↦ ((distinctIrredFactors Q).card : ℝ))
      (m : ℝ) fun ω ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (card_distinctIrredFactors_le_natDegree
        (randShiftPoly_ne_zero X m ω)).trans (natDegree_randShiftPoly_le X m ω)
  have hint_roots : ∀ q ∈ W, Integrable
      (fun ω : SampleSpace ↦ (rootsModCount (randShiftPoly X m ω) q : ℝ) * w q) multMeasure :=
    fun q _ ↦ (integrable_comp_randShiftPoly_of_bound X m (fun Q ↦ (rootsModCount Q q : ℝ))
      (q : ℝ) fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast rootsModCount_le_card _ q).mul_const (w q)
  have hint_double : ∀ q ∈ W, Integrable
      (fun ω : SampleSpace ↦ (doubleRootsModCount (randShiftPoly X m ω) q : ℝ) * w q)
      multMeasure :=
    fun q _ ↦ (integrable_comp_randShiftPoly_of_bound X m
      (fun Q ↦ (doubleRootsModCount Q q : ℝ)) (q : ℝ) fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (doubleRootsModCount_le_rootsModCount _ q).trans
          (rootsModCount_le_card _ q)).mul_const (w q)
  have hcard_ge1 : ∀ ω : SampleSpace, 1 ≤ (distinctIrredFactors (randShiftPoly X m ω)).card :=
    fun ω ↦ one_le_card_distinctIrredFactors
      (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_natDegree_randShiftPoly X hm1 ω))
  let A : Set SampleSpace :=
    {ω : SampleSpace | 2 ≤ (distinctIrredFactors (randShiftPoly X m ω)).card}
  have hA_meas : MeasurableSet A :=
    measurableSet_randShiftPoly X m fun Q ↦ 2 ≤ (distinctIrredFactors Q).card
  have hint_card_le :
      (∫ ω, ((distinctIrredFactors (randShiftPoly X m ω)).card : ℝ) ∂multMeasure) ≤ 1 + 3 * δ := by
    have hpt : ∀ ω : SampleSpace,
        ((distinctIrredFactors (randShiftPoly X m ω)).card : ℝ) ≤
          (∑ q ∈ W, (rootsModCount (randShiftPoly X m ω) q : ℝ) * w q) + (1 / 2 : ℝ) * δ :=
      fun ω ↦ by linarith [(abs_sub_le_iff.mp (hpointwise_df ω)).2]
    have hmono := integral_mono hint_card
      ((integrable_finsetSum W hint_roots).add (integrable_const _)) hpt
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (integrable_finsetSum W hint_roots) (integrable_const _),
      integral_finsetSum W hint_roots, integral_const, probReal_univ, one_smul] at hmono
    simp_rw [integral_mul_const] at hmono
    have hsum_le : ∑ q ∈ W,
        (∫ ω, (rootsModCount (randShiftPoly X m ω) q : ℝ) ∂multMeasure) * w q ≤
        (1 + δ) * ∑ q ∈ W, w q := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun q hq ↦ (hq_exp_bounds q hq).1
    nlinarith
  have hA_prob : (multMeasure A).toReal ≤ 3 * δ := by
    have hmarkov : ∀ ω : SampleSpace, A.indicator (fun _ ↦ (1 : ℝ)) ω ≤
        ((distinctIrredFactors (randShiftPoly X m ω)).card : ℝ) - 1 := fun ω ↦ by
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]
        have h2 : (2 : ℝ) ≤ ((distinctIrredFactors (randShiftPoly X m ω)).card : ℝ) := by
          exact_mod_cast hω
        linarith
      · rw [Set.indicator_of_notMem hω]
        have h1R : (1 : ℝ) ≤ ((distinctIrredFactors (randShiftPoly X m ω)).card : ℝ) := by
          exact_mod_cast hcard_ge1 ω
        linarith
    have hmono := integral_mono ((integrable_const (1 : ℝ)).indicator hA_meas)
      (hint_card.sub (integrable_const (1 : ℝ))) hmarkov
    dsimp only [Pi.sub_apply] at hmono
    rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      integral_sub hint_card (integrable_const (1 : ℝ)), integral_const, probReal_univ,
      one_smul] at hmono
    linarith
  let B : Set SampleSpace := {ω : SampleSpace |
    (distinctIrredFactors (randShiftPoly X m ω)).card = 1 ∧ ¬ Irreducible (randShiftPoly X m ω)}
  have hB_meas : MeasurableSet B :=
    measurableSet_randShiftPoly X m fun Q ↦ (distinctIrredFactors Q).card = 1 ∧ ¬ Irreducible Q
  have hB_prob : (multMeasure B).toReal ≤ 4 * δ := by
    have hmarkov : ∀ ω : SampleSpace, B.indicator (fun _ ↦ (1 / 2 : ℝ)) ω ≤
        ∑ q ∈ W, (doubleRootsModCount (randShiftPoly X m ω) q : ℝ) * w q := fun ω ↦ by
      by_cases hω : ω ∈ B
      · rw [Set.indicator_of_mem hω]
        have hsum_eq :
            ∑ q ∈ W, (doubleRootsModCount (randShiftPoly X m ω) q : ℝ) * w q =
              ∑ q ∈ W, (rootsModCount (randShiftPoly X m ω) q : ℝ) * w q :=
          Finset.sum_congr rfl fun q hq ↦ by
            rw [doubleRootsModCount_eq_rootsModCount_of_not_irreducible_card_one
              (randShiftPoly_ne_zero X m ω) (randShiftPoly_eval_zero X m ω) hω.1 hω.2
              (hW_prime q hq)]
        rw [hsum_eq]
        have hlo := (abs_sub_le_iff.mp (hpointwise_df ω)).2
        rw [hω.1, Nat.cast_one] at hlo
        linarith
      · rw [Set.indicator_of_notMem hω]
        exact Finset.sum_nonneg fun q hq ↦ mul_nonneg (Nat.cast_nonneg _) (hw_nn q hq)
    have hmono := integral_mono ((integrable_const (1 / 2 : ℝ)).indicator hB_meas)
      (integrable_finsetSum W hint_double) hmarkov
    rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, measureReal_def,
      integral_finsetSum W hint_double] at hmono
    simp_rw [integral_mul_const] at hmono
    have hsum_le : ∑ q ∈ W,
        (∫ ω, (doubleRootsModCount (randShiftPoly X m ω) q : ℝ) ∂multMeasure) * w q ≤ 2 * δ := by
      calc ∑ q ∈ W,
            (∫ ω, (doubleRootsModCount (randShiftPoly X m ω) q : ℝ) ∂multMeasure) * w q
          ≤ ∑ q ∈ W, δ * w q := Finset.sum_le_sum fun q hq ↦ (hq_exp_bounds q hq).2
        _ = δ * ∑ q ∈ W, w q := (Finset.mul_sum _ _ _).symm
        _ ≤ δ * 2 := mul_le_mul_of_nonneg_left hW_le2 hδ_nn
        _ = 2 * δ := by ring
    linarith
  have hsub : {ω : SampleSpace | ¬ Irreducible (randShiftPoly X m ω)} ⊆ A ∪ B := fun ω hω ↦ by
    rcases eq_or_lt_of_le (hcard_ge1 ω) with hcard1 | hcard2
    · exact Or.inr ⟨hcard1.symm, hω⟩
    · exact Or.inl hcard2
  have hmeas_le : multMeasure {ω : SampleSpace | ¬ Irreducible (randShiftPoly X m ω)} ≤
      multMeasure A + multMeasure B :=
    (measure_mono hsub).trans (measure_union_le A B)
  have htoReal : (multMeasure {ω : SampleSpace | ¬ Irreducible (randShiftPoly X m ω)}).toReal ≤
      (multMeasure A).toReal + (multMeasure B).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      hmeas_le
  linarith

private lemma exists_prob_not_irreducible_randShiftPoly_le
    (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X]
    (hDRH : DedekindRiemannHypothesis) {ε' : ℝ} (hε'_pos : 0 < ε') (hε'_le : ε' ≤ 1 / 20) :
    ∃ m₀ : ℕ, 4 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      (multMeasure {ω : SampleSpace | ¬ Irreducible (randShiftPoly X m ω)}).toReal ≤
        7 * (m : ℝ) ^ (-(1 / 2 : ℝ) + ε') := by
  let l : ℕ := Nat.ceil (6 / ε') + 11
  have hl1 : 1 ≤ l := by omega
  have hl_ge : 5 / ε' ≤ (l : ℝ) := by
    have hceil : 6 / ε' ≤ (Nat.ceil (6 / ε') : ℝ) := Nat.le_ceil _
    have hl_cast : (l : ℝ) = (Nat.ceil (6 / ε') : ℝ) + 11 := by
      dsimp only [l]; push_cast; rfl
    have : (0 : ℝ) < 1 / ε' := by positivity
    linarith [show 6 / ε' = 5 / ε' + 1 / ε' by ring]
  obtain ⟨d₁, q₁, _, _, hroots_bd⟩ := exists_expected_roots_and_doubleRoots_bound X l hl1
  obtain ⟨C_q, hCq_pos, hrat_win⟩ := Rat.exists_sum_log_prime_dyadicWindow_le
  obtain ⟨C_df, hCdf_pos, hdf_win⟩ :=
    dedekindRH_sum_rootsModCount_dyadicWindow_sub_card_distinctIrredFactors_le
  obtain ⟨m_q, _, hm_q⟩ := exists_nat_threshold_log_pow_mul_rpow_neg_lt 2
    (α := 2) (η := 1 / (50 * C_q)) (by norm_num) (by positivity)
  obtain ⟨m_df, _, hm_df⟩ := exists_nat_threshold_log_pow_mul_rpow_neg_lt 3
    (α := ε') (η := 1 / (50 * C_df)) hε'_pos (by positivity)
  let m₀ : ℕ := max (max 4 (max d₁ q₁)) (max m_q m_df)
  refine ⟨m₀, le_trans (by norm_num : 4 ≤ 4) (by simp [m₀]), fun m hm ↦ ?_⟩
  have hm4 : 4 ≤ m := le_trans (by simp [m₀]) hm
  have hmd₁ : d₁ ≤ m := le_trans (by simp [m₀]) hm
  have hmq₁ : q₁ ≤ m := le_trans (by simp [m₀]) hm
  have hmm_q : m_q ≤ m := le_trans (by simp [m₀]) hm
  have hmm_df : m_df ≤ m := le_trans (by simp [m₀]) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlogm_ge1 : 1 ≤ Real.log (m : ℝ) := by
    rw [Real.le_log_iff_exp_le hm_pos]
    have hm4R : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    linarith [Real.exp_one_lt_d9]
  set X_w : ℝ := 5 * Real.log (m : ℝ)
  have hXw_gt1 : 1 < X_w := by dsimp [X_w]; linarith
  set W : Finset ℕ := (Finset.Icc 1 ⌊Real.exp X_w⌋₊).filter Nat.Prime
  set w : ℕ → ℝ := fun q ↦ Real.log (q : ℝ) * NumberField.dyadicLogWindow X_w (Real.log (q : ℝ))
  have hw_nn : ∀ q ∈ W, 0 ≤ w q := fun q hq ↦ mul_nonneg
    (Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1))
    (NumberField.dyadicLogWindow_nonneg _ _)
  have hexp_half : Real.exp (-X_w / 2) = (m : ℝ) ^ (-(5 / 2 : ℝ)) := by
    rw [Real.rpow_def_of_pos hm_pos]; congr 1; dsimp [X_w]; ring
  have hpow_le_one : (m : ℝ) ^ (-(1 / 2 : ℝ) + ε') ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hm1 (by linarith)
  have hpow_half_le : (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (m : ℝ) ^ (-(1 / 2 : ℝ) + ε') :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have hW_err : |(∑ q ∈ W, w q) - 1| ≤ (1 / 2 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ) + ε') := by
    have h1 := hrat_win hDRH.riemannHypothesis X_w hXw_gt1
    have h2 : C_q * X_w ^ 2 * Real.exp (-X_w / 2) =
        (25 * C_q) * ((Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (-(2 : ℝ))) *
          (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [hexp_half]
      have hsplit : (m : ℝ) ^ (-(5 / 2 : ℝ)) = (m : ℝ) ^ (-(2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hm_pos]; norm_num
      rw [hsplit]; dsimp [X_w]; ring
    have h3 : (25 * C_q) * ((Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (-(2 : ℝ))) ≤ 1 / 2 := by
      have hlt := mul_lt_mul_of_pos_left (hm_q m hmm_q) (show (0 : ℝ) < 25 * C_q by positivity)
      have hne : C_q ≠ 0 := hCq_pos.ne'
      rw [show (25 * C_q) * (1 / (50 * C_q)) = 1 / 2 by field_simp; ring] at hlt
      exact hlt.le
    calc |(∑ q ∈ W, w q) - 1|
        ≤ C_q * X_w ^ 2 * Real.exp (-X_w / 2) := h1
      _ = (25 * C_q) * ((Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (-(2 : ℝ))) *
            (m : ℝ) ^ (-(1 / 2 : ℝ)) := h2
      _ ≤ (1 / 2 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ ≤ (1 / 2 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ) + ε') :=
          mul_le_mul_of_nonneg_left hpow_half_le (by norm_num)
  have hdf_err_bound :
      C_df * (m : ℝ) ^ 2 * X_w ^ 2 * Real.log ((m : ℝ) * ((1 : ℕ) : ℝ)) * Real.exp (-X_w / 2) ≤
        (1 / 2 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ) + ε') := by
    have heq :
        C_df * (m : ℝ) ^ 2 * X_w ^ 2 * Real.log ((m : ℝ) * ((1 : ℕ) : ℝ)) * Real.exp (-X_w / 2) =
          (25 * C_df) * ((Real.log (m : ℝ)) ^ 3 * (m : ℝ) ^ (-ε')) *
            (m : ℝ) ^ (-(1 / 2 : ℝ) + ε') := by
      rw [Nat.cast_one, mul_one, hexp_half]
      have hm_comb : (m : ℝ) ^ 2 * (m : ℝ) ^ (-(5 / 2 : ℝ)) =
          (m : ℝ) ^ (-ε') * (m : ℝ) ^ (-(1 / 2 : ℝ) + ε') := by
        rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
        congr 1; push_cast; ring
      dsimp [X_w]
      calc C_df * (m : ℝ) ^ 2 * (5 * Real.log (m : ℝ)) ^ 2 * Real.log (m : ℝ) *
            (m : ℝ) ^ (-(5 / 2 : ℝ))
          = (25 * C_df) * (Real.log (m : ℝ)) ^ 3 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (-(5 / 2 : ℝ))) := by
            ring
        _ = (25 * C_df) * ((Real.log (m : ℝ)) ^ 3 * (m : ℝ) ^ (-ε')) *
              (m : ℝ) ^ (-(1 / 2 : ℝ) + ε') := by rw [hm_comb]; ring
    have hlt := mul_lt_mul_of_pos_left (hm_df m hmm_df) (show (0 : ℝ) < 25 * C_df by positivity)
    have hne : C_df ≠ 0 := hCdf_pos.ne'
    rw [show (25 * C_df) * (1 / (50 * C_df)) = 1 / 2 by field_simp; ring] at hlt
    rw [heq]
    exact mul_le_mul_of_nonneg_right hlt.le (by positivity)
  refine prob_not_irreducible_of_window_bounds X (by omega) (by positivity) hpow_le_one W
    (fun q hq ↦ (Finset.mem_filter.mp hq).2) w hw_nn (by linarith [(abs_sub_le_iff.mp hW_err).1])
    (by linarith [(abs_sub_le_iff.mp hW_err).1]) (fun ω ↦ ?_) (fun q hq ↦ ?_)
  · have h1 := hdf_win hDRH m 1 (by omega) le_rfl (randShiftPoly X m ω)
      (isPrimitive_randShiftPoly X m ω) (natDegree_randShiftPoly_le X m ω)
      (fun i ↦ by simpa using abs_randShiftPoly_coeff_le_one X m ω i) X_w hXw_gt1.le
    simpa only [W, w, ← mul_assoc] using h1.trans hdf_err_bound
  · by_cases hwin0 : NumberField.dyadicLogWindow X_w (Real.log (q : ℝ)) = 0
    · simp [w, hwin0]
    · have hqp : Nat.Prime q := (Finset.mem_filter.mp hq).2
      have : Fact (Nat.Prime q) := ⟨hqp⟩
      obtain ⟨hq_odd, hqq₁, hmd₁', hmq, hratio⟩ :=
        dyadicWindow_prime_params hm4 hmd₁ hmq₁ hε'_pos hl_ge hqp hwin0
      obtain ⟨hroot, hdouble⟩ := hroots_bd ε' hε'_pos (by linarith) q m hq_odd hqq₁ hmd₁' hmq hratio
      have hr_eq : (fun ω : SampleSpace ↦ (rootsModCount (randShiftPoly X m ω) q : ℝ)) =
          fun ω ↦ ((Finset.univ.filter fun a : ZMod q ↦
            ((randShiftPoly X m ω).map (Int.castRingHom (ZMod q))).eval a = 0).card : ℝ) := by
        ext ω; simp [rootsModCount_def]
      have hd_eq : (fun ω : SampleSpace ↦ (doubleRootsModCount (randShiftPoly X m ω) q : ℝ)) =
          fun ω ↦ ((Finset.univ.filter fun a : ZMod q ↦
            ((randShiftPoly X m ω).map (Int.castRingHom (ZMod q))).eval a = 0 ∧
            ((randShiftPoly X m ω).derivative.map (Int.castRingHom (ZMod q))).eval a = 0).card :
            ℝ) := by
        ext ω; simp [doubleRootsModCount_def]
      rw [hr_eq, hd_eq]
      exact ⟨mul_le_mul_of_nonneg_right (by linarith [(abs_sub_le_iff.mp hroot.le).1]) (hw_nn q hq),
        mul_le_mul_of_nonneg_right hdouble.le (hw_nn q hq)⟩

/-- **Theorem `thm: random` (shifted form):** assuming `DedekindRiemannHypothesis`, for any
random multiplicative coefficient model `[IsRandomMultSeq X]` (covering both `multCoeff` and
`sqfreeMultCoeff`) and every `ε > 0`, there exists `C > 0` such that for all `d ≥ 1`,
$$\mathbb{P}[P_d(x)/x \text{ is irreducible over } \mathbb{Z}] \ge 1 - C d^{-1/2 + \varepsilon}.$$
-/
theorem exists_prob_irreducible_randShiftPoly_ge
    (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X] :
    DedekindRiemannHypothesis →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ d : ℕ, 1 ≤ d →
          1 - C * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) ≤
            (multMeasure {ω : SampleSpace |
              Irreducible (randShiftPoly X (d - 1) ω)}).toReal := by
  intro hDRH ε hε
  let ε' : ℝ := min (ε / 2) (1 / 20)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  have hε'_le20 : ε' ≤ 1 / 20 := min_le_right _ _
  have hε'_le : ε' ≤ ε := (min_le_left _ _).trans (by linarith)
  obtain ⟨m₀, hm₀4, hm₀⟩ := exists_prob_not_irreducible_randShiftPoly_le X hDRH hε'_pos hε'_le20
  let C : ℝ := max 14 (m₀ : ℝ)
  refine ⟨C, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 14) (le_max_left _ _), fun d hd ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  rcases le_or_gt d m₀ with hdm | hmd
  · have hpow_ge : (m₀ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
      (Real.rpow_le_rpow_of_nonpos hd_pos (by exact_mod_cast hdm) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith))
    have hC_mul : 1 ≤ C * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
      have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm₀_ge1 : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ m₀)
      calc (1 : ℝ) ≤ (m₀ : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hm₀_ge1 (by norm_num)
        _ = (m₀ : ℝ) * (m₀ : ℝ) ^ (-(1 / 2 : ℝ)) := by
            conv_lhs => rw [show (1 / 2 : ℝ) = 1 + -(1 / 2 : ℝ) by norm_num]
            rw [Real.rpow_add hm₀_pos, Real.rpow_one]
        _ ≤ C * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
            mul_le_mul (le_max_right 14 (m₀ : ℝ)) hpow_ge (by positivity) (by positivity)
    linarith [ENNReal.toReal_nonneg (a := multMeasure
      {ω : SampleSpace | Irreducible (randShiftPoly X (d - 1) ω)})]
  · have hm_ge : m₀ ≤ d - 1 := by omega
    have hbad := hm₀ (d - 1) hm_ge
    have hhalf_le : (d : ℝ) / 2 ≤ ((d - 1 : ℕ) : ℝ) := by
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simpa using Nat.cast_sub hd
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
      linarith
    have hm_rpow_le : ((d - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + ε') ≤
        2 * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (d : ℝ) / 2) hhalf_le
        (show -(1 / 2 : ℝ) + ε' ≤ 0 by linarith)
      have hdiv : ((d : ℝ) / 2) ^ (-(1 / 2 : ℝ) + ε') =
          (2 : ℝ) ^ (1 / 2 - ε') * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε') := by
        rw [Real.div_rpow hd_pos.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
        congr 2
        ring
      have h2pow : (2 : ℝ) ^ (1 / 2 - ε') ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)).trans_eq
          (Real.rpow_one 2)
      have hde : (d : ℝ) ^ (-(1 / 2 : ℝ) + ε') ≤ (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
        Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
      calc ((d - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + ε')
          ≤ (2 : ℝ) ^ (1 / 2 - ε') * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε') := hdiv ▸ h1
        _ ≤ 2 * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
            mul_le_mul h2pow hde (by positivity) (by norm_num)
    have hC14 : (14 : ℝ) ≤ C := le_max_left _ _
    rw [toReal_multMeasure_compl_randShiftPoly]
    have hpow_nn : 0 ≤ (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by positivity
    nlinarith

/-- **Theorem `thm: random` (`divX` form):** assuming `DedekindRiemannHypothesis`, for any
random multiplicative coefficient model `[IsRandomMultSeq X]` and every `ε > 0`, there exists
`C > 0` such that for all `d ≥ 1`,
$$\mathbb{P}[\mathrm{divX}(P_d(x)) \text{ is irreducible over } \mathbb{Z}]
  \ge 1 - C d^{-1/2 + \varepsilon}.$$ -/
theorem exists_prob_irreducible_divX_randPoly_ge
    (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X] :
    DedekindRiemannHypothesis →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ d : ℕ, 1 ≤ d →
          1 - C * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) ≤
            (multMeasure {ω : SampleSpace |
              Irreducible ((randPoly X d ω).divX)}).toReal := by
  intro hDRH ε hε
  obtain ⟨C, hC, hmain⟩ := exists_prob_irreducible_randShiftPoly_ge X hDRH ε hε
  refine ⟨C, hC, fun d hd ↦ ?_⟩
  simpa only [divX_randPoly_of_one_le X hd] using hmain d hd

/-- **Theorem `thm: random` (`P_{d+1}(x)/x` form):** assuming `DedekindRiemannHypothesis`, for any
random multiplicative coefficient model `[IsRandomMultSeq X]` and every `ε > 0`, there exists
`C > 0` such that for all `d ≥ 1`,
$$\mathbb{P}[P_{d+1}(x)/x \text{ is irreducible over } \mathbb{Z}]
  \ge 1 - C d^{-1/2 + \varepsilon}.$$ -/
theorem exists_prob_irreducible_randShiftPoly_succ_ge
    (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X] :
    DedekindRiemannHypothesis →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ d : ℕ, 1 ≤ d →
          1 - C * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) ≤
            (multMeasure {ω : SampleSpace |
              Irreducible (randShiftPoly X d ω)}).toReal := by
  intro hDRH ε hε
  let ε' : ℝ := min (ε / 2) (1 / 20)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  obtain ⟨m₀, hm₀4, hm₀⟩ :=
    exists_prob_not_irreducible_randShiftPoly_le X hDRH hε'_pos (min_le_right _ _)
  let C : ℝ := max 7 (m₀ : ℝ)
  refine ⟨C, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7) (le_max_left _ _), fun d hd ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  rcases lt_or_ge d m₀ with hdm | hmd
  · have hpow_ge : (m₀ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
      (Real.rpow_le_rpow_of_nonpos hd_pos (by exact_mod_cast hdm.le) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith))
    have hC_mul : 1 ≤ C * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
      have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm₀_ge1 : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ m₀)
      calc (1 : ℝ) ≤ (m₀ : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hm₀_ge1 (by norm_num)
        _ = (m₀ : ℝ) * (m₀ : ℝ) ^ (-(1 / 2 : ℝ)) := by
            conv_lhs => rw [show (1 / 2 : ℝ) = 1 + -(1 / 2 : ℝ) by norm_num]
            rw [Real.rpow_add hm₀_pos, Real.rpow_one]
        _ ≤ C * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
            mul_le_mul (le_max_right 7 (m₀ : ℝ)) hpow_ge (by positivity) (by positivity)
    linarith [ENNReal.toReal_nonneg (a := multMeasure
      {ω : SampleSpace | Irreducible (randShiftPoly X d ω)})]
  · have hbad := hm₀ d hmd
    have hde : (d : ℝ) ^ (-(1 / 2 : ℝ) + ε') ≤ (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
      Real.rpow_le_rpow_of_exponent_le hd1 (by linarith [min_le_left (ε / 2) (1 / 20)])
    have hC7 : (7 : ℝ) ≤ C := le_max_left _ _
    rw [toReal_multMeasure_compl_randShiftPoly]
    have hpow_nn : 0 ≤ (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by positivity
    nlinarith

/-- **erratum disproof (under standard Lean axioms) (`thm: random` at `d = 0`):** for every
sequence `X : SampleSpace → ℕ → ℤ` (in particular both `multCoeff` and `sqfreeMultCoeff`), every
`ε > 1 / 2` (so `-1 / 2 + ε > 0` and `0 ^ (-1 / 2 + ε) = 0` genuinely without totalization), and
every constant `C : ℝ`, the bound of `thm: random` fails at `d = 0`, because
`(randPoly X 0 ω).divX = 0` is never irreducible while `1 - C * 0 ^ (-1 / 2 + ε) = 1`. -/
theorem not_thm_random_at_zero (X : SampleSpace → ℕ → ℤ) :
    ∀ ε : ℝ, 1 / 2 < ε → ∀ C : ℝ, ¬ (1 - C * (0 : ℝ) ^ (-(1 / 2 : ℝ) + ε) ≤
      (multMeasure {ω : SampleSpace | Irreducible ((randPoly X 0 ω).divX)}).toReal) := by
  intro ε hε C hle
  have hzero : ∀ ω : SampleSpace, (randPoly X 0 ω).divX = 0 := fun ω ↦ by
    have hP0 : randPoly X 0 ω = 0 := by
      ext k
      rw [randPoly_coeff, Polynomial.coeff_zero, ite_eq_right (by omega)]
    rw [hP0, Polynomial.divX_zero]
  have hempty : {ω : SampleSpace | Irreducible ((randPoly X 0 ω).divX)} = ∅ := by
    ext ω
    simp [hzero ω, not_irreducible_zero]
  rw [hempty, measure_empty, ENNReal.toReal_zero, Real.zero_rpow (by linarith), mul_zero,
    sub_zero] at hle
  linarith

end MainTheoremSection

/-! ### Corollary `cr:pd`: Irreducibility of Random Fekete Polynomials (Section 6) -/

section FeketeCorollary

/-- The uniform probability of a predicate `P` on `primesInRange d N` equals the ratio of its
filtered cardinality to `(primesInRange d N).card`. -/
theorem toReal_uniformOn_primesInRange_eq_card_div (d N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (uniformOn (primesInRange d N : Set ℕ) {p : ℕ | P p}).toReal =
      (((primesInRange d N).filter P).card : ℝ) / ((primesInRange d N).card : ℝ) := by
  rw [uniformOn, cond_apply (primesInRange d N).measurableSet,
    Measure.count_apply_finset' (primesInRange d N).measurableSet]
  have hinter : (primesInRange d N : Set ℕ) ∩ {p : ℕ | P p} =
      (((primesInRange d N).filter P : Finset ℕ) : Set ℕ) := by
    ext p
    simp
  rw [hinter, Measure.count_apply_finset' ((primesInRange d N).filter P).measurableSet,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    inv_mul_eq_div]

/-- **Corollary `cr:pd` (uniform form):** assuming `DedekindRiemannHypothesis`, for every `ε > 0`,
there exists a uniform constant `C > 0` such that for all `d ≥ 1` and all
`N > 2 ^ (2 * Nat.primeCounting d) * d ^ 4`, a uniformly random prime `p ∈ (d, N]` satisfies
$$\mathbb{P}[F_{d,p}(x)/x \text{ is irreducible over } \mathbb{Z}]
  \ge 1 - C d^{-1/2 + \varepsilon}.$$ -/
theorem exists_prob_irreducible_feketeShiftPoly_uniform_ge :
    DedekindRiemannHypothesis →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (d N : ℕ), 1 ≤ d → 2 ^ (2 * Nat.primeCounting d) * d ^ 4 < N →
          1 - C * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) ≤
            (uniformOn (primesInRange d N : Set ℕ)
              {p : ℕ | Irreducible (feketeShiftPoly d p)}).toReal := by
  intro hDRH ε hε
  obtain ⟨C₀, C₁, hC₀, hC₁, hcomp⟩ := exists_fekete_event_prob_le_multMeasure
  obtain ⟨C_r, hC_r, hrand⟩ := exists_prob_irreducible_randShiftPoly_ge multCoeff hDRH ε hε
  refine ⟨C₀ * C_r + C₁, by positivity, fun d N hd hN ↦ ?_⟩
  classical
  have hS_pos : (0 : ℝ) < ((primesInRange d N).card : ℝ) :=
    Nat.cast_pos.mpr (primesInRange_nonempty hd hN).card_pos
  rw [toReal_uniformOn_primesInRange_eq_card_div]
  have hsum_one :
      (((primesInRange d N).filter fun p ↦ Irreducible (feketeShiftPoly d p)).card : ℝ) /
          ((primesInRange d N).card : ℝ) +
        (((primesInRange d N).filter fun p ↦ ¬ Irreducible (feketeShiftPoly d p)).card : ℝ) /
          ((primesInRange d N).card : ℝ) = 1 := by
    rw [← add_div, ← Nat.cast_add, Finset.card_filter_add_card_filter_not, div_self hS_pos.ne']
  have hbad_fekete := hcomp hDRH d N hd hN (fun P ↦ ¬ Irreducible P)
  have hbad_rand :
      (multMeasure {ω : SampleSpace | ¬ Irreducible (randShiftPoly multCoeff (d - 1) ω)}).toReal ≤
        C_r * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
    have hgood := hrand d hd
    rw [toReal_multMeasure_compl_randShiftPoly] at hgood
    linarith
  have hd_rpow : (d : ℝ) ^ (-(9 / 10 : ℝ)) ≤ (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hd) (by linarith)
  have hbad_le :
      (((primesInRange d N).filter fun p ↦ ¬ Irreducible (feketeShiftPoly d p)).card : ℝ) /
          ((primesInRange d N).card : ℝ) ≤
        (C₀ * C_r + C₁) * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
    calc (((primesInRange d N).filter fun p ↦ ¬ Irreducible (feketeShiftPoly d p)).card : ℝ) /
          ((primesInRange d N).card : ℝ)
        ≤ C₀ * (multMeasure
              {ω : SampleSpace | ¬ Irreducible (randShiftPoly multCoeff (d - 1) ω)}).toReal +
            C₁ * (d : ℝ) ^ (-(9 / 10 : ℝ)) := hbad_fekete
      _ ≤ C₀ * (C_r * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε)) + C₁ * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
          add_le_add (mul_le_mul_of_nonneg_left hbad_rand hC₀.le)
            (mul_le_mul_of_nonneg_left hd_rpow hC₁.le)
      _ = (C₀ * C_r + C₁) * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by ring
  linarith

/-- **Corollary `cr:pd` (shifted Fekete form):** for any function `f : ℕ → ℕ` with
`2 ^ (2 * Nat.primeCounting d) * d ^ 4 < f d` for all `d ≥ 1`, assuming
`DedekindRiemannHypothesis`, for every `ε > 0` there exists `C > 0` such that for all `d ≥ 1`,
$$\mathbb{P}[F_{d,f}(x)/x \text{ is irreducible over } \mathbb{Z}]
  \ge 1 - C d^{-1/2 + \varepsilon}.$$ -/
theorem exists_prob_irreducible_feketeShiftPoly_ge
    (f : ℕ → ℕ) (hf : ∀ d : ℕ, 1 ≤ d → 2 ^ (2 * Nat.primeCounting d) * d ^ 4 < f d) :
    DedekindRiemannHypothesis →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ d : ℕ, 1 ≤ d →
          1 - C * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) ≤
            (uniformOn (primesInRange d (f d) : Set ℕ)
              {p : ℕ | Irreducible (feketeShiftPoly d p)}).toReal := by
  intro hDRH ε hε
  obtain ⟨C, hC, hmain⟩ := exists_prob_irreducible_feketeShiftPoly_uniform_ge hDRH ε hε
  exact ⟨C, hC, fun d hd ↦ hmain d (f d) hd (hf d hd)⟩

/-- **Corollary `cr:pd` (`divX` form):** for any function `f : ℕ → ℕ` with
`2 ^ (2 * Nat.primeCounting d) * d ^ 4 < f d` for all `d ≥ 1`, assuming
`DedekindRiemannHypothesis`, for every `ε > 0` there exists `C > 0` such that for all `d ≥ 1`,
$$\mathbb{P}[\mathrm{divX}(F_{d,f}(x)) \text{ is irreducible over } \mathbb{Z}]
  \ge 1 - C d^{-1/2 + \varepsilon}.$$ -/
theorem exists_prob_irreducible_divX_feketePoly_ge
    (f : ℕ → ℕ) (hf : ∀ d : ℕ, 1 ≤ d → 2 ^ (2 * Nat.primeCounting d) * d ^ 4 < f d) :
    DedekindRiemannHypothesis →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ d : ℕ, 1 ≤ d →
          1 - C * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) ≤
            (uniformOn (primesInRange d (f d) : Set ℕ)
              {p : ℕ | Irreducible ((feketePoly d p).divX)}).toReal := by
  intro hDRH ε hε
  obtain ⟨C, hC, hmain⟩ := exists_prob_irreducible_feketeShiftPoly_ge f hf hDRH ε hε
  refine ⟨C, hC, fun d hd ↦ ?_⟩
  simpa only [divX_feketePoly] using hmain d hd

end FeketeCorollary

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Joint intended-domain non-vacuity witness for Theorem `thm: random`: both `multCoeff` and
`sqfreeMultCoeff` satisfy `IsRandomMultSeq`, differ nontrivially at `d = 4`
(`coeff 3 = 1 ≠ 0` on `fun _ ↦ true`), and satisfy the conclusion of `thm: random` under
`DedekindRiemannHypothesis`. -/
theorem thm_random_intended_domain_witness :
    IsRandomMultSeq multCoeff ∧
      IsRandomMultSeq sqfreeMultCoeff ∧
      (randShiftPoly multCoeff 3 (fun _ ↦ true)).coeff 3 = 1 ∧
      (randShiftPoly sqfreeMultCoeff 3 (fun _ ↦ true)).coeff 3 = 0 ∧
      (randShiftPoly multCoeff 3 (fun _ ↦ true)).coeff 3 ≠
        (randShiftPoly sqfreeMultCoeff 3 (fun _ ↦ true)).coeff 3 ∧
      (DedekindRiemannHypothesis →
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
          ∀ d : ℕ, 1 ≤ d →
            1 - C * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) ≤
              (multMeasure {ω : SampleSpace |
                Irreducible ((randPoly multCoeff d ω).divX)}).toReal) ∧
      (DedekindRiemannHypothesis →
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
          ∀ d : ℕ, 1 ≤ d →
            1 - C * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) ≤
              (multMeasure {ω : SampleSpace |
                Irreducible ((randPoly sqfreeMultCoeff d ω).divX)}).toReal) := by
  have h4_mult : (randShiftPoly multCoeff 3 (fun _ ↦ true)).coeff 3 = 1 := by
    rw [randShiftPoly_coeff]
    have h2 : primeSign (fun _ ↦ true) 2 = 1 := primeSign_true rfl
    simp only [le_refl, ↓reduceIte, show 3 + 1 = 2 * 2 by norm_num, multCoeff_mul,
      multCoeff_prime _ Nat.prime_two, h2, mul_one]
  have h4_sqf : (randShiftPoly sqfreeMultCoeff 3 (fun _ ↦ true)).coeff 3 = 0 := by
    rw [randShiftPoly_coeff]
    simp only [le_refl, ↓reduceIte]
    refine sqfreeMultCoeff_of_not_squarefree fun hsq ↦ ?_
    have hu : IsUnit (2 : ℕ) := hsq 2 (by decide : 2 * 2 ∣ 3 + 1)
    exact absurd (Nat.isUnit_iff.mp hu) (by decide)
  exact ⟨inferInstance, inferInstance, h4_mult, h4_sqf, by rw [h4_mult, h4_sqf]; decide,
    exists_prob_irreducible_divX_randPoly_ge multCoeff,
    exists_prob_irreducible_divX_randPoly_ge sqfreeMultCoeff⟩

/-- Joint intended-domain non-vacuity witness for Corollary `cr:pd`: the explicit growth function
`f d := 2 ^ (2 * Nat.primeCounting d) * d ^ 4 + 1` satisfies the growth hypothesis for every
`d ≥ 1`, has nonempty prime range `(primesInRange 2 (f 2)).Nonempty`, yields the irreducible
polynomial `feketeShiftPoly 2 3 = 1 - X`, and satisfies Corollary `cr:pd` under
`DedekindRiemannHypothesis`. -/
theorem cr_pd_intended_domain_witness :
    let f : ℕ → ℕ := fun d ↦ 2 ^ (2 * Nat.primeCounting d) * d ^ 4 + 1
    (∀ d : ℕ, 1 ≤ d → 2 ^ (2 * Nat.primeCounting d) * d ^ 4 < f d) ∧
      (primesInRange 2 (f 2)).Nonempty ∧
      Irreducible (feketeShiftPoly 2 3) ∧
      (DedekindRiemannHypothesis →
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
          ∀ d : ℕ, 1 ≤ d →
            1 - C * (d : ℝ) ^ (-(1 / 2 : ℝ) + ε) ≤
              (uniformOn (primesInRange d (f d) : Set ℕ)
                {p : ℕ | Irreducible ((feketePoly d p).divX)}).toReal) := by
  intro f
  have hf : ∀ d : ℕ, 1 ≤ d → 2 ^ (2 * Nat.primeCounting d) * d ^ 4 < f d :=
    fun d _ ↦ Nat.lt_succ_self _
  have hirr : Irreducible (feketeShiftPoly 2 3) := by
    rw [fekete_model_match_witness.2.2.2]
    have hprim : (1 - Polynomial.X : ℤ[X]).IsPrimitive :=
      Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun r hr ↦
        isUnit_of_dvd_one (by simpa using (Polynomial.C_dvd_iff_dvd_coeff r (1 - X)).mp hr 0)
    rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
    refine Polynomial.irreducible_of_degree_eq_one ?_
    have hmap : (1 - Polynomial.X : ℤ[X]).map (Int.castRingHom ℚ) = -(Polynomial.X - 1) := by simp
    rw [hmap, Polynomial.degree_neg]
    exact Polynomial.degree_X_sub_C 1
  exact ⟨hf, primesInRange_nonempty (by decide) (hf 2 (by decide)), hirr,
    exists_prob_irreducible_divX_feketePoly_ge f hf⟩

end NonVacuityWitnesses

end Papers.arxiv_2511_04240

end
