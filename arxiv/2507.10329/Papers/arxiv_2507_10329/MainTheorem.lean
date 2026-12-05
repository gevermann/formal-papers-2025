/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "Computing the
   probability of intersection", arXiv:2507.10329, https://arxiv.org/abs/2507.10329, DOI:
   https://doi.org/10.1017/s0963548326100492. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ZeroFreePoly.LogApprox
public import Papers.arxiv_2507_10329.IntersectionPoly
public import Papers.arxiv_2507_10329.ZeroFreeInduction

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Zero-Freeness Bridge and Main Theorem (Theorem 1.2)

This module connects the multivariate zero-freeness theorem `zero_free_prod_integral_ne_zero_of_le`
to the univariate intersection polynomial `intersectionPoly`, and establishes Theorem `(1.2)`:
additive `ε`-approximation of `log P(⋂ i, (A i)ᶜ)` by a degree-`K` rational multivariate
polynomial `Q_{Δ, n, ε}` in the symmetric intersection sums `(σ_1, ..., σ_K)` with
`K ≤ exp(272 * Δ) * log (n / ε)`, together with its existential constant form and multiplicative
relative-error corollary.

## Main declarations

All declarations live in `Papers.arxiv_2507_10329`:

- **Section (2.2) zero-freeness bridge**:
  - `intersectionPoly_ne_zero_of_infDist_le`, `intersectionPoly_ne_zero_unitIntervalNbhd`:
    zero-freeness of `(intersectionPoly (Measure.pi μ) A).map (algebraMap ℝ ℂ)` on the
    `1 / (6 * Δ)`-neighborhood of `[0, 1] ⊂ ℂ`.
- **Theorem (1.2) polynomial approximation**:
  - `approxInterLogOrder`, `approxInterLogOrder_le`: truncation order `K(Δ, n, ε)` satisfying
    `K ≤ Real.exp (272 * Δ) * Real.log (n / ε)` for `1 ≤ n`.
  - `approxInterLogPoly`, `approxInterLogPoly_totalDegree_le`: explicit rational multivariate
    polynomial `Q_{Δ, n, ε}` of total degree at most `K`.
  - `approx_log_iInter_compl_of_le`, `approx_log_iInter_compl`,
    `exists_poly_approx_log_iInter_compl`, `relative_approx_iInter_compl`: additive `ε`-error
    approximation of `Real.log ((Measure.pi μ).real (⋂ i, (A i)ᶜ))` and multiplicative
    `exp(±ε)` relative-error approximation of `(Measure.pi μ).real (⋂ i, (A i)ᶜ)`.

## Source correspondence

- `markov.tex`:
  - Section `(2.2)` (lines 175–185): `intersectionPoly_ne_zero_of_infDist_le`,
    `intersectionPoly_ne_zero_unitIntervalNbhd`.
  - Theorem `(1.2)` (lines 60–82): `approxInterLogOrder`, `approxInterLogOrder_le`,
    `approxInterLogPoly`, `approxInterLogPoly_totalDegree_le`, `approx_log_iInter_compl`,
    `exists_poly_approx_log_iInter_compl`, `relative_approx_iInter_compl`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_10329

open Finset Function MeasureTheory ProbabilityTheory Set
open scoped Polynomial

universe u_ι u_Ω

section ZeroFreeBridge

/-- **Section (2.2) zero-freeness bridge (closed neighborhood)**: under Barvinok's coordinate and
conflict-degree hypotheses with `5 ≤ Δ` and `∀ i, Δi i ≤ Δ`, the complexified intersection
polynomial `(intersectionPoly (Measure.pi μ) A).map (algebraMap ℝ ℂ)` has no zeros in
`{z : ℂ | Metric.infDist z Complex.unitInterval ≤ 1 / (6 * Δ)}`. -/
theorem intersectionPoly_ne_zero_of_infDist_le {ι : Type u_ι} [Fintype ι] {Ω : ι → Type u_Ω}
    [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    {n : ℕ} (A : Fin n → Set (Π j, Ω j)) (r Δi : Fin n → ℕ) {Δ : ℕ} (hΔ : 5 ≤ Δ)
    (hΔi_le : ∀ i, Δi i ≤ Δ) (hA : ∀ i, MeasurableSet (A i))
    (hr : ∀ i, (Function.essentialCoordFinset (fun x ↦ x ∈ A i)).card ≤ r i)
    (hΔi : ∀ i, ((Function.coordConflictGraph (fun k x ↦ x ∈ A k)).toDigraph.outNeighborFinsetIn
      Finset.univ i).card ≤ Δi i)
    (hp : ∀ i, (Measure.pi μ).real (A i) <
      (3 * (Δ : ℝ)) ^ (-3 * ((min (r i) (Δi i + 1) : ℕ) : ℤ)))
    {z : ℂ} (hz : Metric.infDist z Complex.unitInterval ≤ 1 / (6 * (Δ : ℝ))) :
    ((intersectionPoly (Measure.pi μ) A).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  classical
  let f : Fin n → (Π j, Ω j) → ℂ := fun i x ↦ 1 - z * (A i).indicator (fun _ ↦ (1 : ℂ)) x
  rw [intersectionPoly_eval_complex_eq_integral (Measure.pi μ) hA z]
  refine zero_free_prod_integral_ne_zero_of_le μ f r Δi hΔ hΔi_le
    (fun i ↦ measurable_one_sub_mul_indicator z (hA i)) ?_ ?_ ?_ ?_
  · intro i
    exact (Finset.card_le_card
      (essentialCoordFinset_one_sub_mul_indicator_subset z (A i))).trans (hr i)
  · intro i
    have hsub :
        (Function.coordConflictGraph f).toDigraph.outNeighborFinsetIn Finset.univ i ⊆
          (Function.coordConflictGraph (fun k x ↦ x ∈ A k)).toDigraph.outNeighborFinsetIn
            Finset.univ i := by
      intro j hj
      rw [Digraph.mem_outNeighborFinsetIn, SimpleGraph.toDigraph_adj] at hj ⊢
      exact ⟨hj.1, hj.2.1, coordConflictGraph_one_sub_mul_indicator_le z A hj.2.2⟩
    exact (Finset.card_le_card hsub).trans (hΔi i)
  · intro i x
    exact norm_one_sub_mul_indicator_le (by positivity) hz (A i) x
  · intro i
    exact (measureReal_one_sub_mul_indicator_ne_one_le (Measure.pi μ) z (A i)).trans_lt (hp i)

/-- **Section (2.2) open zero-free neighborhood**: under Barvinok's hypotheses with `5 ≤ Δ`,
`intersectionPoly (Measure.pi μ) A` has no complex zeros in
`Complex.unitIntervalNbhd (1 / (6 * Δ))`. -/
theorem intersectionPoly_ne_zero_unitIntervalNbhd {ι : Type u_ι} [Fintype ι] {Ω : ι → Type u_Ω}
    [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    {n : ℕ} (A : Fin n → Set (Π j, Ω j)) (r Δi : Fin n → ℕ) {Δ : ℕ} (hΔ : 5 ≤ Δ)
    (hΔi_le : ∀ i, Δi i ≤ Δ) (hA : ∀ i, MeasurableSet (A i))
    (hr : ∀ i, (Function.essentialCoordFinset (fun x ↦ x ∈ A i)).card ≤ r i)
    (hΔi : ∀ i, ((Function.coordConflictGraph (fun k x ↦ x ∈ A k)).toDigraph.outNeighborFinsetIn
      Finset.univ i).card ≤ Δi i)
    (hp : ∀ i, (Measure.pi μ).real (A i) <
      (3 * (Δ : ℝ)) ^ (-3 * ((min (r i) (Δi i + 1) : ℕ) : ℤ)))
    {z : ℂ} (hz : z ∈ Complex.unitIntervalNbhd (1 / (6 * (Δ : ℝ)))) :
    ((intersectionPoly (Measure.pi μ) A).map (algebraMap ℝ ℂ)).eval z ≠ 0 :=
  intersectionPoly_ne_zero_of_infDist_le μ A r Δi hΔ hΔi_le hA hr hΔi hp hz.le

end ZeroFreeBridge

section MainTheorem

/-- Truncation order `K(Δ, n, ε)` for the multivariate polynomial logarithm approximation in
Theorem `(1.2)`. Uses `0` in the trivial `n = 0` case and in the `n = 1, 1/1000 ≤ ε` regime
where `log (1 / ε)` can be arbitrarily small while `|log P((A 0)ᶜ)| ≤ 1 / 3374 < ε`. -/
@[expose] noncomputable def approxInterLogOrder (Δ n : ℕ) (ε : ℝ) : ℕ :=
  if n = 0 ∨ (n = 1 ∧ 1 / 1000 ≤ ε) then 0
  else Complex.zeroFreeApproxDeg n (1 / (6 * (Δ : ℝ))) ε

/-- Definitional unfolding of `approxInterLogOrder`. -/
lemma approxInterLogOrder_def (Δ n : ℕ) (ε : ℝ) :
    approxInterLogOrder Δ n ε =
      if n = 0 ∨ (n = 1 ∧ 1 / 1000 ≤ ε) then 0
      else Complex.zeroFreeApproxDeg n (1 / (6 * (Δ : ℝ))) ε := rfl

/-- Exponential-in-`Δ` logarithmic bound on `approxInterLogOrder`: for `5 ≤ Δ`, `1 ≤ n`, and
`0 < ε < 1`, `(approxInterLogOrder Δ n ε : ℝ) ≤ Real.exp (272 * Δ) * Real.log (n / ε)`. -/
theorem approxInterLogOrder_le {Δ n : ℕ} (hΔ : 5 ≤ Δ) (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (approxInterLogOrder Δ n ε : ℝ) ≤ Real.exp (272 * (Δ : ℝ)) * Real.log ((n : ℝ) / ε) := by
  rw [approxInterLogOrder_def]
  split_ifs with htriv
  · rcases htriv with rfl | ⟨rfl, _⟩
    · exact absurd hn (by omega)
    · simp only [Nat.cast_zero, Nat.cast_one]
      have hlog : 0 ≤ Real.log ((1 : ℝ) / ε) :=
        Real.log_nonneg ((one_le_div hε0).mpr hε1.le)
      exact mul_nonneg (Real.exp_pos _).le hlog
  · push Not at htriv
    have hΔpos : (0 : ℝ) < Δ := by positivity
    have hδpos : (0 : ℝ) < 1 / (6 * (Δ : ℝ)) := by positivity
    have hmin_δ : min (1 / (6 * (Δ : ℝ))) (1 / 2) = 1 / (6 * (Δ : ℝ)) := by
      refine min_eq_left ?_
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      have hΔ5 : (5 : ℝ) ≤ Δ := by exact_mod_cast hΔ
      linarith
    have hmin_ε : min ε 1 = ε := min_eq_left hε1.le
    have hdeg := Complex.zeroFreeApproxDeg_le hn hδpos hε0
    have hconst : (45 : ℝ) / (1 / (6 * (Δ : ℝ))) = 270 * (Δ : ℝ) := by
      field_simp; ring
    rw [hmin_δ, hmin_ε, hconst] at hdeg
    have hratio_gt2 : (2 : ℝ) < (n : ℝ) / ε := by
      rcases eq_or_lt_of_le hn with rfl | hn2
      · have hεlt : ε < 1 / 1000 := htriv.2 rfl
        rw [Nat.cast_one, lt_div_iff₀ hε0]
        linarith
      · have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        rw [lt_div_iff₀ hε0]
        nlinarith
    have hlog_gt : (0.69 : ℝ) < Real.log ((n : ℝ) / ε) := by
      have h1 : Real.log 2 < Real.log ((n : ℝ) / ε) := Real.log_lt_log (by norm_num) hratio_gt2
      linarith [Real.log_two_gt_d9]
    have hlin_le : 1 + Real.log ((n : ℝ) / ε) ≤ 3 * Real.log ((n : ℝ) / ε) := by linarith
    have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by
      have h2e : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        calc
          (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2e.le 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hexp_Δ : Real.exp (270 * (Δ : ℝ)) * 3 ≤ Real.exp (272 * (Δ : ℝ)) := by
      have h2Δ : (2 : ℝ) ≤ 2 * (Δ : ℝ) := by
        have hΔ5 : (5 : ℝ) ≤ Δ := by exact_mod_cast hΔ
        linarith
      calc
        Real.exp (270 * (Δ : ℝ)) * 3
            ≤ Real.exp (270 * (Δ : ℝ)) * Real.exp 2 :=
              mul_le_mul_of_nonneg_left hexp2 (Real.exp_pos _).le
        _ = Real.exp (270 * (Δ : ℝ) + 2) := by rw [← Real.exp_add]
        _ ≤ Real.exp (272 * (Δ : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    calc
      (Complex.zeroFreeApproxDeg n (1 / (6 * (Δ : ℝ))) ε : ℝ)
          ≤ Real.exp (270 * (Δ : ℝ)) * (1 + Real.log ((n : ℝ) / ε)) := hdeg
      _ ≤ Real.exp (270 * (Δ : ℝ)) * (3 * Real.log ((n : ℝ) / ε)) :=
          mul_le_mul_of_nonneg_left hlin_le (Real.exp_pos _).le
      _ = (Real.exp (270 * (Δ : ℝ)) * 3) * Real.log ((n : ℝ) / ε) := by ring
      _ ≤ Real.exp (272 * (Δ : ℝ)) * Real.log ((n : ℝ) / ε) :=
          mul_le_mul_of_nonneg_right hexp_Δ (by linarith)

/-- Explicit rational multivariate polynomial `Q_{Δ, n, ε}` in the symmetric intersection sums
`(σ_1, ..., σ_K)` approximating `log P(⋂ i, (A i)ᶜ)` in Theorem `(1.2)`. -/
@[expose] noncomputable def approxInterLogPoly (Δ n : ℕ) (ε : ℝ) :
    MvPolynomial (Fin (approxInterLogOrder Δ n ε)) ℚ :=
  MvPolynomial.aeval
    (fun i : Fin (approxInterLogOrder Δ n ε) ↦
      MvPolynomial.C ((-1 : ℚ) ^ (i.1 + 1)) * MvPolynomial.X i)
    (Complex.zeroFreeApproxCoeffPoly (approxInterLogOrder Δ n ε) (1 / (6 * (Δ : ℝ))))

/-- Definitional unfolding of `approxInterLogPoly`. -/
lemma approxInterLogPoly_def (Δ n : ℕ) (ε : ℝ) :
    approxInterLogPoly Δ n ε =
      MvPolynomial.aeval
        (fun i : Fin (approxInterLogOrder Δ n ε) ↦
          MvPolynomial.C ((-1 : ℚ) ^ (i.1 + 1)) * MvPolynomial.X i)
        (Complex.zeroFreeApproxCoeffPoly (approxInterLogOrder Δ n ε) (1 / (6 * (Δ : ℝ)))) := rfl

/-- The total degree of `approxInterLogPoly Δ n ε` is at most `approxInterLogOrder Δ n ε`. -/
theorem approxInterLogPoly_totalDegree_le (Δ n : ℕ) (ε : ℝ) :
    (approxInterLogPoly Δ n ε).totalDegree ≤ approxInterLogOrder Δ n ε := by
  classical
  let K := approxInterLogOrder Δ n ε
  let f : Fin K → MvPolynomial (Fin K) ℚ :=
    fun i ↦ MvPolynomial.C ((-1 : ℚ) ^ (i.1 + 1)) * MvPolynomial.X i
  let p := Complex.zeroFreeApproxCoeffPoly K (1 / (6 * (Δ : ℝ)))
  have hf : ∀ i : Fin K, (f i).totalDegree ≤ 1 := fun i ↦ by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
  have hsub : (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree := by
    conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
    refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      map_finsuppProd]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    simp only [Finsupp.prod, map_pow, MvPolynomial.aeval_X]
    refine (MvPolynomial.totalDegree_finsetProd s.support fun i ↦ f i ^ s i).trans ?_
    calc
      ∑ i ∈ s.support, (f i ^ s i).totalDegree
          ≤ ∑ i ∈ s.support, s i * (f i).totalDegree :=
            Finset.sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_pow (f i) (s i)
      _ ≤ ∑ i ∈ s.support, s i * 1 :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (s i) (hf i)
      _ = s.sum fun _ e ↦ e := by simp [Finsupp.sum]
      _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hs
  exact hsub.trans (Complex.zeroFreeApproxCoeffPoly_totalDegree_le K (1 / (6 * (Δ : ℝ))))

private lemma aeval_approxInterLogPoly_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Fin n → Set Ω) (Δ : ℕ) (ε : ℝ) :
    MvPolynomial.aeval
        (fun i : Fin (approxInterLogOrder Δ n ε) ↦ intersectionSymmSum P A (i.1 + 1))
        (approxInterLogPoly Δ n ε) =
      MvPolynomial.aeval
        (fun i : Fin (approxInterLogOrder Δ n ε) ↦ (intersectionPoly P A).coeff (i.1 + 1))
        (Complex.zeroFreeApproxCoeffPoly (approxInterLogOrder Δ n ε) (1 / (6 * (Δ : ℝ)))) := by
  let K := approxInterLogOrder Δ n ε
  rw [approxInterLogPoly_def]
  have hcomp :
      (MvPolynomial.aeval (fun i : Fin K ↦ intersectionSymmSum P A (i.1 + 1))).comp
          (MvPolynomial.aeval
            (fun i : Fin K ↦ MvPolynomial.C ((-1 : ℚ) ^ (i.1 + 1)) * MvPolynomial.X i)) =
        MvPolynomial.aeval (fun i : Fin K ↦ (intersectionPoly P A).coeff (i.1 + 1)) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X, map_mul,
      MvPolynomial.aeval_C, eq_ratCast, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
      coeff_intersectionPoly]
  exact congrArg (fun φ ↦ φ (Complex.zeroFreeApproxCoeffPoly K (1 / (6 * (Δ : ℝ))))) hcomp

/-- **Theorem (1.2) (parametric `Δ ≥ 5` form)**: under `5 ≤ Δ`, `∀ i, Δi i ≤ Δ`, and Barvinok's
bound `P(A i) < (3 * Δ)^(-3 * min (r i) (Δi i + 1))`, we have `0 < P(⋂ i, (A i)ᶜ)` and
`approxInterLogPoly Δ n ε` evaluated at `(σ_1, ..., σ_K)` approximates
`Real.log (P(⋂ i, (A i)ᶜ))` within additive error `ε`. -/
theorem approx_log_iInter_compl_of_le {ι : Type u_ι} [Fintype ι] {Ω : ι → Type u_Ω}
    [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    {n : ℕ} (A : Fin n → Set (Π j, Ω j)) (r Δi : Fin n → ℕ) {Δ : ℕ} (hΔ : 5 ≤ Δ)
    (hΔi_le : ∀ i, Δi i ≤ Δ) (hA : ∀ i, MeasurableSet (A i))
    (hr : ∀ i, (Function.essentialCoordFinset (fun x ↦ x ∈ A i)).card ≤ r i)
    (hΔi : ∀ i, ((Function.coordConflictGraph (fun k x ↦ x ∈ A k)).toDigraph.outNeighborFinsetIn
      Finset.univ i).card ≤ Δi i)
    (hp : ∀ i, (Measure.pi μ).real (A i) <
      (3 * (Δ : ℝ)) ^ (-3 * ((min (r i) (Δi i + 1) : ℕ) : ℤ)))
    {ε : ℝ} (hε0 : 0 < ε) :
    0 < (Measure.pi μ).real (⋂ i : Fin n, (A i)ᶜ) ∧
      |Real.log ((Measure.pi μ).real (⋂ i : Fin n, (A i)ᶜ)) -
        MvPolynomial.aeval
          (fun i : Fin (approxInterLogOrder Δ n ε) ↦
            intersectionSymmSum (Measure.pi μ) A (i.1 + 1))
          (approxInterLogPoly Δ n ε)| ≤ ε := by
  classical
  have hP_pos : ∀ _ : n = 0 ∨ (n = 1 ∧ 1 / 1000 ≤ ε),
      approxInterLogOrder Δ n ε = 0 := fun h ↦ by
    rw [approxInterLogOrder_def]
    exact ite_eq_left_iff.mpr fun hne ↦ False.elim (hne h)
  by_cases htriv : n = 0 ∨ (n = 1 ∧ 1 / 1000 ≤ ε)
  · have hK0 : approxInterLogOrder Δ n ε = 0 := hP_pos htriv
    have hQ0 :
        MvPolynomial.aeval
            (fun i : Fin (approxInterLogOrder Δ n ε) ↦
              intersectionSymmSum (Measure.pi μ) A (i.1 + 1))
            (approxInterLogPoly Δ n ε) = 0 := by
      rw [aeval_approxInterLogPoly_eq, hK0, Complex.zeroFreeApproxCoeffPoly_zero, map_zero]
    rw [hQ0, sub_zero]
    rcases htriv with rfl | ⟨rfl, hε_ge⟩
    · simp [MeasureTheory.probReal_univ, hε0.le]
    · have hiInter : (⋂ i : Fin 1, (A i)ᶜ) = (A 0)ᶜ := by
        ext x; simp [Fin.forall_fin_one]
      rw [hiInter, measureReal_compl (hA 0), probReal_univ]
      rcases Nat.eq_zero_or_pos (r 0) with hr0 | hr0
      · have hess : Function.essentialCoords (fun x ↦ x ∈ A 0) = ∅ := by
          rw [← Function.coe_essentialCoordFinset, Finset.coe_eq_empty,
            Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hr 0 |>.trans hr0.le))]
        have hne_prod : Nonempty (Π j, Ω j) :=
          ⟨fun j ↦ (MeasureTheory.nonempty_of_isProbabilityMeasure (μ j)).some⟩
        obtain ⟨c, hc⟩ := @Function.essentialCoords_empty_iff_const ι (fun j ↦ Ω j) Prop _
          hne_prod (fun x ↦ x ∈ A 0) |>.mp hess
        have hA0_empty : A 0 = ∅ := by
          by_cases hc_t : c
          · have hA_u : A 0 = Set.univ := by ext x; simp [hc x, hc_t]
            have hlt1 := hp 0
            simp only [hr0, zero_min, Nat.cast_zero, mul_zero, zpow_zero] at hlt1
            rw [hA_u, probReal_univ] at hlt1
            exact absurd hlt1 (lt_irrefl 1)
          · ext x; simp [hc x, hc_t]
        simp [hA0_empty, hε0.le]
      · have hmin1 : 1 ≤ min (r 0) (Δi 0 + 1) := le_min hr0 (Nat.succ_pos _)
        have hexp_le : -3 * ((min (r 0) (Δi 0 + 1) : ℕ) : ℤ) ≤ (-3 : ℤ) := by omega
        have hΔ5 : (5 : ℝ) ≤ Δ := by exact_mod_cast hΔ
        have hbase : (1 : ℝ) ≤ 3 * (Δ : ℝ) := by linarith
        have hA0_lt : (Measure.pi μ).real (A 0) < 1 / 3375 := by
          have hzpow := zpow_le_zpow_right₀ hbase hexp_le
          have hcub : (3 * (Δ : ℝ)) ^ (-3 : ℤ) ≤ 1 / 3375 := by
            rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast, one_div]
            refine inv_anti₀ (by norm_num) ?_
            calc
              (3375 : ℝ) = 15 ^ 3 := by norm_num
              _ ≤ (3 * (Δ : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
          exact (hp 0).trans_le (hzpow.trans hcub)
        have hcompl_gt : (3374 / 3375 : ℝ) < 1 - (Measure.pi μ).real (A 0) := by linarith
        have hcompl_pos : 0 < 1 - (Measure.pi μ).real (A 0) := by linarith
        have hcompl_le1 : 1 - (Measure.pi μ).real (A 0) ≤ 1 := by
          linarith [measureReal_nonneg (μ := Measure.pi μ) (s := A 0)]
        have hlog_le0 : Real.log (1 - (Measure.pi μ).real (A 0)) ≤ 0 :=
          Real.log_nonpos hcompl_pos.le hcompl_le1
        have hlog_ge : -(1 / 3374 : ℝ) ≤ Real.log (1 - (Measure.pi μ).real (A 0)) := by
          have hinv := Real.one_sub_inv_le_log_of_pos hcompl_pos
          have hinv_le : (1 - (Measure.pi μ).real (A 0))⁻¹ ≤ 3375 / 3374 := by
            rw [← one_div]
            exact (one_div_le_one_div_of_le (by norm_num) hcompl_gt.le).trans_eq (by norm_num)
          linarith
        refine ⟨hcompl_pos, ?_⟩
        rw [abs_of_nonpos hlog_le0]
        linarith
  · have hK_eq : approxInterLogOrder Δ n ε = Complex.zeroFreeApproxDeg n (1 / (6 * (Δ : ℝ))) ε :=
      by rw [approxInterLogOrder_def]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (htriv h)
    have hδpos : (0 : ℝ) < 1 / (6 * (Δ : ℝ)) := by positivity
    let p := intersectionPoly (Measure.pi μ) A
    have hp_deg : p.natDegree ≤ n := intersectionPoly_natDegree_le (Measure.pi μ) A
    have hp0 : p.eval 0 = 1 := intersectionPoly_eval_zero (Measure.pi μ) A
    have hp_nz : ∀ z ∈ Complex.unitIntervalNbhd (1 / (6 * (Δ : ℝ))),
        (p.map (algebraMap ℝ ℂ)).eval z ≠ 0 := fun z hz ↦
      intersectionPoly_ne_zero_unitIntervalNbhd μ A r Δi hΔ hΔi_le hA hr hΔi hp hz
    have hmain := Complex.abs_log_sub_zeroFreeApproxCoeffPoly_le hδpos hε0 hp_deg hp0 hp_nz
    rw [intersectionPoly_eval_one (Measure.pi μ) hA] at hmain
    rw [aeval_approxInterLogPoly_eq, hK_eq]
    exact hmain

/-- **Theorem (1.2) (canonical `Δ = max 5 (sup Δi)` statement)**: for `Δ = max 5 (sup Δi)`,
`μ_i = min (r i) (Δi i + 1)`, and `0 < ε`, if `(Measure.pi μ).real (A i) < (3 * Δ)^(-3 * μ_i)`
for all `i`, then `(Measure.pi μ).real (⋂ i, (A i)ᶜ) > 0` and `approxInterLogPoly Δ n ε` of total
degree `≤ approxInterLogOrder Δ n ε` (with `approxInterLogOrder Δ n ε ≤ exp(272 * Δ) * log(n / ε)`
for `1 ≤ n` and `ε < 1`) approximates `Real.log ((Measure.pi μ).real (⋂ i, (A i)ᶜ))` within
additive error `ε`. -/
theorem approx_log_iInter_compl {ι : Type u_ι} [Fintype ι] {Ω : ι → Type u_Ω}
    [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    {n : ℕ} (A : Fin n → Set (Π j, Ω j)) (r Δi : Fin n → ℕ) (hA : ∀ i, MeasurableSet (A i))
    (hr : ∀ i, (Function.essentialCoordFinset (fun x ↦ x ∈ A i)).card ≤ r i)
    (hΔi : ∀ i, ((Function.coordConflictGraph (fun k x ↦ x ∈ A k)).toDigraph.outNeighborFinsetIn
      Finset.univ i).card ≤ Δi i)
    (hp : ∀ i,
      let Δ := max 5 (Finset.univ.sup Δi)
      (Measure.pi μ).real (A i) <
        (3 * (Δ : ℝ)) ^ (-3 * ((min (r i) (Δi i + 1) : ℕ) : ℤ)))
    {ε : ℝ} (hε0 : 0 < ε) :
    let Δ := max 5 (Finset.univ.sup Δi)
    0 < (Measure.pi μ).real (⋂ i : Fin n, (A i)ᶜ) ∧
      |Real.log ((Measure.pi μ).real (⋂ i : Fin n, (A i)ᶜ)) -
        MvPolynomial.aeval
          (fun i : Fin (approxInterLogOrder Δ n ε) ↦
            intersectionSymmSum (Measure.pi μ) A (i.1 + 1))
          (approxInterLogPoly Δ n ε)| ≤ ε :=
  approx_log_iInter_compl_of_le μ A r Δi (le_max_left 5 _)
    (fun i ↦ (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right 5 _)) hA hr hΔi hp hε0

/-- **Theorem (1.2) (existential universal-polynomial formulation)**: there exists an absolute
constant `C > 0` such that for all `Δ ≥ 5`, `n ≥ 1`, and `0 < ε < 1`, there exist a truncation
order `K ≤ Real.exp (C * Δ) * Real.log (n / ε)` and a multivariate rational polynomial
`Q : MvPolynomial (Fin K) ℚ` of total degree at most `K` that uniformly approximates
`Real.log ((Measure.pi μ).real (⋂ i, (A i)ᶜ))` within `ε` from `σ_1, ..., σ_K` across every
finite product probability space and family of events satisfying Barvinok's condition. -/
theorem exists_poly_approx_log_iInter_compl :
    ∃ C : ℝ, 0 < C ∧ ∀ (Δ n : ℕ) (ε : ℝ), 5 ≤ Δ → 1 ≤ n → 0 < ε → ε < 1 →
      ∃ K : ℕ, (K : ℝ) ≤ Real.exp (C * (Δ : ℝ)) * Real.log ((n : ℝ) / ε) ∧
        ∃ Q : MvPolynomial (Fin K) ℚ, Q.totalDegree ≤ K ∧
          ∀ {ι : Type u_ι} [Fintype ι] {Ω : ι → Type u_Ω} [∀ j, MeasurableSpace (Ω j)]
            (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
            (A : Fin n → Set (Π j, Ω j)) (r Δi : Fin n → ℕ),
            (∀ i, Δi i ≤ Δ) →
            (∀ i, MeasurableSet (A i)) →
            (∀ i, (Function.essentialCoordFinset (fun x ↦ x ∈ A i)).card ≤ r i) →
            (∀ i, ((Function.coordConflictGraph
              (fun k x ↦ x ∈ A k)).toDigraph.outNeighborFinsetIn Finset.univ i).card ≤ Δi i) →
            (∀ i, (Measure.pi μ).real (A i) <
              (3 * (Δ : ℝ)) ^ (-3 * ((min (r i) (Δi i + 1) : ℕ) : ℤ))) →
            0 < (Measure.pi μ).real (⋂ i : Fin n, (A i)ᶜ) ∧
              |Real.log ((Measure.pi μ).real (⋂ i : Fin n, (A i)ᶜ)) -
                MvPolynomial.aeval (fun i : Fin K ↦ intersectionSymmSum (Measure.pi μ) A (i.1 + 1))
                  Q| ≤ ε := by
  refine ⟨272, by norm_num, fun Δ n ε hΔ hn hε0 hε1 ↦
    ⟨approxInterLogOrder Δ n ε, approxInterLogOrder_le hΔ hn hε0 hε1,
      approxInterLogPoly Δ n ε, approxInterLogPoly_totalDegree_le Δ n ε,
      fun μ _ A r Δi hΔi_le hA hr hΔi hp ↦
        approx_log_iInter_compl_of_le μ A r Δi hΔ hΔi_le hA hr hΔi hp hε0⟩⟩

/-- **Theorem (1.2) multiplicative relative-error form**: additive `ε`-approximation of `log P`
yields `exp (-ε) * exp (Q(σ)) ≤ P(⋂ (A i)ᶜ) ≤ exp ε * exp (Q(σ))`. -/
theorem relative_approx_iInter_compl {ι : Type u_ι} [Fintype ι] {Ω : ι → Type u_Ω}
    [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    {n : ℕ} (A : Fin n → Set (Π j, Ω j)) (r Δi : Fin n → ℕ) {Δ : ℕ} (hΔ : 5 ≤ Δ)
    (hΔi_le : ∀ i, Δi i ≤ Δ) (hA : ∀ i, MeasurableSet (A i))
    (hr : ∀ i, (Function.essentialCoordFinset (fun x ↦ x ∈ A i)).card ≤ r i)
    (hΔi : ∀ i, ((Function.coordConflictGraph (fun k x ↦ x ∈ A k)).toDigraph.outNeighborFinsetIn
      Finset.univ i).card ≤ Δi i)
    (hp : ∀ i, (Measure.pi μ).real (A i) <
      (3 * (Δ : ℝ)) ^ (-3 * ((min (r i) (Δi i + 1) : ℕ) : ℤ)))
    {ε : ℝ} (hε0 : 0 < ε) :
    let val := MvPolynomial.aeval
      (fun i : Fin (approxInterLogOrder Δ n ε) ↦
        intersectionSymmSum (Measure.pi μ) A (i.1 + 1))
      (approxInterLogPoly Δ n ε)
    Real.exp (-ε) * Real.exp val ≤ (Measure.pi μ).real (⋂ i : Fin n, (A i)ᶜ) ∧
      (Measure.pi μ).real (⋂ i : Fin n, (A i)ᶜ) ≤ Real.exp ε * Real.exp val := by
  obtain ⟨hpos, herr⟩ :=
    approx_log_iInter_compl_of_le μ A r Δi hΔ hΔi_le hA hr hΔi hp hε0
  set val := MvPolynomial.aeval
    (fun i : Fin (approxInterLogOrder Δ n ε) ↦ intersectionSymmSum (Measure.pi μ) A (i.1 + 1))
    (approxInterLogPoly Δ n ε)
  have hbounds := abs_sub_le_iff.mp herr
  have h1 : val - ε ≤ Real.log ((Measure.pi μ).real (⋂ i : Fin n, (A i)ᶜ)) := by linarith
  have h2 : Real.log ((Measure.pi μ).real (⋂ i : Fin n, (A i)ᶜ)) ≤ val + ε := by linarith
  rw [← Real.exp_log hpos]
  refine ⟨?_, ?_⟩
  · rw [← Real.exp_add, add_comm]
    exact Real.exp_le_exp.mpr h1
  · rw [← Real.exp_add, add_comm]
    exact Real.exp_le_exp.mpr h2

end MainTheorem

end Papers.arxiv_2507_10329
