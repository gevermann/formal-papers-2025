module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Geißler, Tobias Winkler,
   "Probabilistic Programming Meets Automata Theory: Exact Inference using Weighted Automata",
   arXiv:2512.13185, https://arxiv.org/abs/2512.13185. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13185.Semantics

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Worked Examples, Equations (1)–(2), Figure 1, and Witnesses

This module formalizes every concrete example, equation, and figure from Geißler and Winkler
(`arXiv:2512.13185`, `main.tex:596-608, 620-627, 637-677, 682-714`), together with non-degenerate
joint non-vacuity and sharpness witnesses:

- **Equation (1) (`eq:geom`, `main.tex:596-608`)**: the 1-state geometric PGA `geomHalfExamplePGA`
  with parameter `1/2`, its infinite support, exact coefficients `1/2, 1/4, 1/8, ...`, and bridge
  to Mathlib's `ProbabilityTheory.geometricMeasure`.
- **Equation (2) & Section 3 constant assignment example (`eq:semantics`, `main.tex:630-677`)**:
  applying `X := 1` to the geometric `1/2` prior yields `‖A[X/1]‖ = 2 · (1/2) = 1` and
  `‖⟦X := 1⟧(A)‖ = X`.
- **Figure 1 (`fig:example-pga`, `main.tex:620-627, 682-714`)**: the Goldfish-Piranha
  probabilistic program `goldfishPiranhaProg`, the explicit 5-state non-connected posterior PGA
  `goldfishPiranhaFigPGA`, proof that normalizing `progSemantics goldfishPiranhaProg FinPGA.one`
  produces the exact same posterior PGF `(2/3) P R + (1/3) R`, and proof that the marginal
  posterior probability of an initial piranha (`P = 1`) is `(4/3) · (1/2) = 2/3`.
- **Non-vacuity and sharpness witnesses**: multi-variable cyclic PGA inhabitation, divergence of
  a unit-weight self-loop (`¬ IsPGF`), and non-admissibility of quadratic labels `P · R`.
-/

public section

namespace Papers.arxiv_2512_13185

open scoped ENNReal NNReal

universe u

/-! ### Example 1: Geometric(1/2) PGA and Equation (1) (`main.tex:596-608`) -/

/-- The 1-state geometric PGA with parameter `1/2` (`main.tex:596-608`). -/
noncomputable def geomHalfExamplePGA {V : Type u} (x : V) :
    WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Unit :=
  geomPGA x (1 / 2 : ℝ≥0)

/-- The geometric `1/2` automaton is a normalized PGA. -/
theorem geomHalfExamplePGA_isNormalizedPGF {V : Type u} (x : V) :
    IsNormalizedPGF (geomHalfExamplePGA x).semantics :=
  geomPGA_isNormalizedPGF x (by norm_num) (by norm_num)

/-- The geometric `1/2` automaton is a valid PGA (`main.tex:596-608`). -/
theorem geomHalfExamplePGA_isPGA {V : Type u} (x : V) :
    IsPGA (geomHalfExamplePGA x) :=
  geomPGA_isPGA x (by norm_num) (by norm_num)

/-- The geometric `1/2` PGA encodes an infinite-support distribution (`main.tex:604`). -/
theorem geomHalfExamplePGA_infinite_support {V : Type u} (x : V) :
    (seriesSupport (geomHalfExamplePGA x).semantics).Infinite :=
  geomPGA_infinite_support x (by norm_num) (by norm_num)

/-- Equation (1) (`eq:geom`, `main.tex:605-608`): the `X^n`-coefficient of `‖A‖` is
`(1/2)^(n+1)`. -/
theorem eq_geom_coeff {V : Type u} (x : V) (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single x n) (geomHalfExamplePGA x).semantics =
      (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
  rw [geomHalfExamplePGA, coeff_geomPGA_single]
  have hhalf : ((1 - (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
    have h1 : (1 - (1 / 2 : ℝ≥0) : ℝ≥0) = (1 / 2 : ℝ≥0) := by
      apply NNReal.eq
      norm_num
    rw [h1]
    simp only [ENNReal.coe_div two_ne_zero, ENNReal.coe_one, ENNReal.coe_ofNat]
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
    simp only [ENNReal.coe_div two_ne_zero, ENNReal.coe_one, ENNReal.coe_ofNat]
  rw [hhalf, hcoe, pow_succ]

private lemma ennreal_coe_div_nat (a b : ℕ) (hb : (b : ℝ≥0) ≠ 0) :
    (((a : ℝ≥0) / (b : ℝ≥0) : ℝ≥0) : ℝ≥0∞) = (a : ℝ≥0∞) / (b : ℝ≥0∞) := by
  simp only [ENNReal.coe_div hb, ENNReal.coe_natCast]

/-- Explicit first three coefficients `(1/2, 1/4, 1/8)` displayed in `Eq. (1)`
(`main.tex:606`). -/
theorem eq_geom_first_three_terms {V : Type u} (x : V) :
    MvPowerSeries.coeff (Finsupp.single x 0) (geomHalfExamplePGA x).semantics = 1 / 2 ∧
    MvPowerSeries.coeff (Finsupp.single x 1) (geomHalfExamplePGA x).semantics = 1 / 4 ∧
    MvPowerSeries.coeff (Finsupp.single x 2) (geomHalfExamplePGA x).semantics = 1 / 8 := by
  have h12 : (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using (ennreal_coe_div_nat 1 2 (by norm_num)).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_geom_coeff, zero_add, pow_one]
  · rw [eq_geom_coeff, h12, ← ENNReal.coe_pow]
    have h14 : (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
      simpa only [Nat.cast_one, Nat.cast_ofNat] using (ennreal_coe_div_nat 1 4 (by norm_num)).symm
    rw [h14]
    congr 1
    apply NNReal.eq
    norm_num
  · rw [eq_geom_coeff, h12, ← ENNReal.coe_pow]
    have h18 : (1 / 8 : ℝ≥0∞) = ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by
      simpa only [Nat.cast_one, Nat.cast_ofNat] using (ennreal_coe_div_nat 1 8 (by norm_num)).symm
    rw [h18]
    congr 1
    apply NNReal.eq
    norm_num

/-- Equation (1) agrees with Mathlib's `ProbabilityTheory.geometricMeasure (1/2)`. -/
theorem eq_geom_geometricMeasure {V : Type u} (x : V) (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single x n) (geomHalfExamplePGA x).semantics =
      ProbabilityTheory.geometricMeasure ⟨(1 / 2 : ℝ), by norm_num⟩ {n} := by
  have hp : (⟨(1 / 2 : ℝ), by norm_num⟩ : Set.Icc (0 : ℝ) 1) ≠ 0 := by
    intro h
    have hv := congr_arg Subtype.val h
    norm_num at hv
  have h := coeff_geomPGA_eq_geometricMeasure x ⟨(1 / 2 : ℝ), by norm_num⟩ hp n
  have hnn : unitInterval.toNNReal ⟨(1 / 2 : ℝ), by norm_num⟩ = (1 / 2 : ℝ≥0) := by
    apply NNReal.eq
    norm_num
  rw [hnn] at h
  exact h

/-! ### Example 2: Constant Assignment `X := 1` on Geometric(1/2) Prior (`main.tex:630-677`) -/

/-- Explicit geometric-series computation `∑_{i=0}^∞ (1/2)^i · (1/2) = 2 · (1/2) = 1` from
`main.tex:674-675`. -/
theorem assign_geom_one_substOne {V : Type u} (x : V) :
    (substOne x (geomHalfExamplePGA x)).semantics = 1 := by
  classical
  rw [substOne_semantics]
  ext σ
  rw [coeff_substOneSeries, MvPowerSeries.coeff_one]
  by_cases hσ0 : σ = 0
  · subst hσ0
    simp only [Finsupp.zero_apply, ↓reduceIte, zero_add]
    simp_rw [eq_geom_coeff, pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 := by
      have h1 : (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) := rfl
      have h2 : (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
        simp only [ENNReal.coe_div two_ne_zero, ENNReal.coe_one, ENNReal.coe_ofNat]
      rw [h2, h1, ← ENNReal.coe_sub]
      congr 1
      apply NNReal.eq
      norm_num
    rw [hsub]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  · simp only [hσ0, ↓reduceIte]
    by_cases hσx : σ x = 0
    · simp only [hσx, ↓reduceIte]
      trans ∑' _ : ℕ, (0 : ℝ≥0∞)
      · refine tsum_congr fun k ↦ ?_
        rw [geomHalfExamplePGA, coeff_geomPGA]
        have hne : σ + Finsupp.single x k ≠ Finsupp.single x ((σ + Finsupp.single x k) x) := by
          intro hEq
          apply hσ0
          ext z
          by_cases hz : z = x
          · subst hz
            exact hσx
          · have hv := congr_arg (fun g : V →₀ ℕ ↦ g z) hEq
            simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hz, add_zero] at hv
            exact hv
        simp only [hne, ↓reduceIte]
      · exact tsum_zero
    · simp only [hσx, ↓reduceIte]

/-- Section 3 worked calculation (`main.tex:673-677`): assigning `X := 1` to the geometric `1/2`
prior via `Eq. (2)` yields the exact PGF `X`. -/
theorem assign_geom_one_semantics {V : Type u} (x : V) :
    (assignConstPGA x 1 (geomHalfExamplePGA x)).semantics = MvPowerSeries.X x := by
  rw [assignConstPGA_semantics, ← substOne_semantics, assign_geom_one_substOne, one_mul, pow_one]

/-! ### Example 3: The Goldfish-Piranha Problem (`fig:example-pga`, `main.tex:620-627, 682-714`) -/

/-- Program variables for the Goldfish-Piranha problem (`main.tex:620-621, 686-693`):
`P` indicates whether the initial fish was a piranha (`1`) or goldfish (`0`), and `R` indicates
whether the caught fish is a piranha (`1`). -/
inductive GoldfishVar : Type
  /-- Initial fish indicator (`P = 1` piranha, `P = 0` goldfish). -/
  | P : GoldfishVar
  /-- Caught fish indicator (`R = 1` piranha, `R = 0` goldfish). -/
  | R : GoldfishVar
  deriving DecidableEq

/-- Exact valuation encoding `(P = a, R = b)`. -/
noncomputable def gpVal (a b : ℕ) : GoldfishVar →₀ ℕ :=
  Finsupp.single GoldfishVar.P a + Finsupp.single GoldfishVar.R b

/-- Evaluation of `gpVal` at `P`. -/
@[simp]
theorem gpVal_P (a b : ℕ) : gpVal a b GoldfishVar.P = a := by
  simp only [gpVal, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : GoldfishVar.P ≠ GoldfishVar.R), add_zero]

/-- Evaluation of `gpVal` at `R`. -/
@[simp]
theorem gpVal_R (a b : ℕ) : gpVal a b GoldfishVar.R = b := by
  simp only [gpVal, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : GoldfishVar.R ≠ GoldfishVar.P), zero_add]

/-- Every valuation on `GoldfishVar` equals `gpVal (σ .P) (σ .R)`. -/
theorem eq_gpVal (σ : GoldfishVar →₀ ℕ) : σ = gpVal (σ .P) (σ .R) := by
  ext v
  cases v <;> simp only [gpVal_P, gpVal_R]

/-- The Goldfish-Piranha probabilistic program from Figure 1 (left) (`main.tex:686-693`):
```
P := Bern(1/2);
if (P = 1) { R := 1 } else { R := Bern(1/2) };
observe(R = 1)
``` -/
noncomputable def goldfishPiranhaProg : ReDiPProg GoldfishVar :=
  .seq (.assignBern .P (1 / 2 : ℝ≥0) (by norm_num))
    (.seq (.ite (.eqConst .P 1)
            (.assignConst .R 1)
            (.assignBern .R (1 / 2 : ℝ≥0) (by norm_num)))
          (.observe (.eqConst .R 1)))

/-- The explicit 5-state non-connected normalized posterior PGA from Figure 1 (right)
(`main.tex:696-708`):
- upper branch `0 →^{(1/2)P} 1 →^{R} 2` with `I(0) = 4/3`, `F(2) = 1`;
- lower branch `3 →^{(1/4)R} 4` with `I(3) = 4/3`, `F(4) = 1`. -/
noncomputable def goldfishPiranhaFigPGA :
    WeightedAutomaton (MvPowerSeries GoldfishVar ℝ≥0∞) (Fin 5) where
  trans i j :=
    if i = 0 ∧ j = 1 then MvPowerSeries.C ((1 / 2 : ℝ≥0) : ℝ≥0∞) * MvPowerSeries.X .P
    else if i = 1 ∧ j = 2 then MvPowerSeries.X .R
    else if i = 3 ∧ j = 4 then MvPowerSeries.C ((1 / 4 : ℝ≥0) : ℝ≥0∞) * MvPowerSeries.X .R
    else 0
  init i :=
    if i = 0 ∨ i = 3 then MvPowerSeries.C ((4 / 3 : ℝ≥0) : ℝ≥0∞) else 0
  final i :=
    if i = 2 ∨ i = 4 then 1 else 0

/-- Exact PGF semantics of the 5-state PGA from Figure 1 (right) (`main.tex:696-711`):
`‖A_fig‖ = (2/3) P R + (1/3) R`. -/
theorem goldfishPiranhaFigPGA_semantics :
    goldfishPiranhaFigPGA.semantics =
      MvPowerSeries.C (2 / 3 : ℝ≥0∞) * MvPowerSeries.X .P * MvPowerSeries.X .R +
        MvPowerSeries.C (1 / 3 : ℝ≥0∞) * MvPowerSeries.X .R := by
  have hsq : goldfishPiranhaFigPGA.trans ^ 2 =
      Matrix.of (fun i j : Fin 5 ↦
        if i = 0 ∧ j = 2 then
          MvPowerSeries.C ((1 / 2 : ℝ≥0) : ℝ≥0∞) * MvPowerSeries.X .P * MvPowerSeries.X .R
        else 0) := by
    apply Matrix.ext
    intro i j
    rw [sq, Matrix.mul_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> simp [goldfishPiranhaFigPGA]
  have hcube : goldfishPiranhaFigPGA.trans ^ 3 = 0 := by
    apply Matrix.ext
    intro i j
    rw [pow_succ, hsq, Matrix.mul_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> simp [goldfishPiranhaFigPGA]
  have hpow : ∀ k : ℕ, 3 ≤ k → goldfishPiranhaFigPGA.trans ^ k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, hcube, Matrix.zero_mul]
  have hstar : OmegaContinuousSemiring.kleeneStar goldfishPiranhaFigPGA.trans =
      1 + goldfishPiranhaFigPGA.trans + goldfishPiranhaFigPGA.trans ^ 2 := by
    rw [OmegaContinuousSemiring.kleeneStar_eq_omegaSum,
      OmegaContinuousSemiring.omegaSum_eq_sum_range (N := 3) hpow]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one]
  have h43_12 : ((4 / 3 : ℝ≥0) : ℝ≥0∞) * ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (2 / 3 : ℝ≥0∞) := by
    rw [← ENNReal.coe_mul]
    have hnn : (4 / 3 : ℝ≥0) * (1 / 2 : ℝ≥0) = (2 / 3 : ℝ≥0) := by
      apply NNReal.eq
      norm_num
    rw [hnn]
    simpa only [Nat.cast_ofNat] using ennreal_coe_div_nat 2 3 (by norm_num)
  have h43_14 : ((4 / 3 : ℝ≥0) : ℝ≥0∞) * ((1 / 4 : ℝ≥0) : ℝ≥0∞) = (1 / 3 : ℝ≥0∞) := by
    rw [← ENNReal.coe_mul]
    have hnn : (4 / 3 : ℝ≥0) * (1 / 4 : ℝ≥0) = (1 / 3 : ℝ≥0) := by
      apply NNReal.eq
      norm_num
    rw [hnn]
    simpa only [Nat.cast_one, Nat.cast_ofNat] using ennreal_coe_div_nat 1 3 (by norm_num)
  rw [WeightedAutomaton.semantics_eq_sum, hstar, hsq]
  simp only [Fin.sum_univ_five, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  simp only [goldfishPiranhaFigPGA, Fin.isValue, Fin.reduceEq, or_false, false_or, or_self,
    and_self, and_false, false_and, ↓reduceIte, add_zero, zero_add, zero_mul, mul_zero, mul_one]
  simp only [← mul_assoc, ← map_mul, h43_12, h43_14]

/-- The 5-state PGA from Figure 1 (right) is normalized (`totalMass = 2/3 + 1/3 = 1`). -/
theorem goldfishPiranhaFigPGA_isNormalizedPGF :
    IsNormalizedPGF goldfishPiranhaFigPGA.semantics := by
  rw [isNormalizedPGF_iff, goldfishPiranhaFigPGA_semantics, totalMass_add, mul_assoc,
    totalMass_C_mul, totalMass_mul, totalMass_X, totalMass_X, mul_one, mul_one,
    totalMass_C_mul, totalMass_X, mul_one]
  have h : (2 / 3 : ℝ≥0∞) + (1 / 3 : ℝ≥0∞) = 1 := by
    have h2 : (2 / 3 : ℝ≥0∞) = ((2 / 3 : ℝ≥0) : ℝ≥0∞) := by
      simpa only [Nat.cast_ofNat] using (ennreal_coe_div_nat 2 3 (by norm_num)).symm
    have h1 : (1 / 3 : ℝ≥0∞) = ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
      simpa only [Nat.cast_one, Nat.cast_ofNat] using (ennreal_coe_div_nat 1 3 (by norm_num)).symm
    rw [h2, h1, ← ENNReal.coe_add]
    have hnn : (2 / 3 : ℝ≥0) + (1 / 3 : ℝ≥0) = 1 := by
      apply NNReal.eq
      norm_num
    rw [hnn, ENNReal.coe_one]
  exact h

/-- The 5-state PGA from Figure 1 (right) is a valid PGA (`main.tex:624-625`). -/
theorem goldfishPiranhaFigPGA_isPGA : IsPGA goldfishPiranhaFigPGA := by
  refine isPGA_iff.mpr ⟨⟨0⟩, WeightedAutomaton.IsAdmissible.mk (fun i j ↦ ?_) (fun i ↦ ?_)
    (fun i ↦ ?_), goldfishPiranhaFigPGA_isNormalizedPGF.isPGF⟩
  · change (if i = 0 ∧ j = 1 then
      MvPowerSeries.C ((1 / 2 : ℝ≥0) : ℝ≥0∞) * MvPowerSeries.X GoldfishVar.P
    else if i = 1 ∧ j = 2 then MvPowerSeries.X GoldfishVar.R
    else if i = 3 ∧ j = 4 then
      MvPowerSeries.C ((1 / 4 : ℝ≥0) : ℝ≥0∞) * MvPowerSeries.X GoldfishVar.R
    else 0) ∈ admissibleLabels GoldfishVar
    by_cases h01 : i = 0 ∧ j = 1
    · simp only [h01]
      exact var_mul_mem_admissibleLabels (1 / 2 : ℝ≥0) GoldfishVar.P
    · simp only [h01, ↓reduceIte]
      by_cases h12 : i = 1 ∧ j = 2
      · simp only [h12]
        exact X_mem_admissibleLabels GoldfishVar.R
      · simp only [h12, ↓reduceIte]
        by_cases h34 : i = 3 ∧ j = 4
        · simp only [h34]
          exact var_mul_mem_admissibleLabels (1 / 4 : ℝ≥0) GoldfishVar.R
        · simp only [h34, ↓reduceIte]
          exact zero_mem_admissibleLabels GoldfishVar
  · change (if i = 0 ∨ i = 3 then MvPowerSeries.C ((4 / 3 : ℝ≥0) : ℝ≥0∞) else 0) ∈
      admissibleLabels GoldfishVar
    by_cases h03 : i = 0 ∨ i = 3
    · simp only [h03, ↓reduceIte]
      exact const_mem_admissibleLabels (4 / 3 : ℝ≥0)
    · simp only [h03, ↓reduceIte]
      exact zero_mem_admissibleLabels GoldfishVar
  · change (if i = 2 ∨ i = 4 then (1 : MvPowerSeries GoldfishVar ℝ≥0∞) else 0) ∈
      admissibleLabels GoldfishVar
    by_cases h24 : i = 2 ∨ i = 4
    · simp only [h24, ↓reduceIte]
      exact one_mem_admissibleLabels GoldfishVar
    · simp only [h24, ↓reduceIte]
      exact zero_mem_admissibleLabels GoldfishVar

/-- Exact coefficient formula for a linear combination `a · P · R + b · R`. -/
private lemma coeff_gp_series (a b : ℝ≥0∞) (σ : GoldfishVar →₀ ℕ) :
    MvPowerSeries.coeff σ
        (MvPowerSeries.C a * MvPowerSeries.X .P * MvPowerSeries.X .R +
          MvPowerSeries.C b * MvPowerSeries.X .R) =
      if σ = gpVal 1 1 then a else if σ = gpVal 0 1 then b else 0 := by
  have h1 : (MvPowerSeries.C a * MvPowerSeries.X .P * MvPowerSeries.X .R :
      MvPowerSeries GoldfishVar ℝ≥0∞) = MvPowerSeries.monomial (gpVal 1 1) a := by
    rw [mvPowerSeries_C_mul_X_eq_monomial]
    have hR : (MvPowerSeries.X .R : MvPowerSeries GoldfishVar ℝ≥0∞) =
        MvPowerSeries.monomial (Finsupp.single .R 1) 1 := by
      simpa only [map_one, one_mul] using
        mvPowerSeries_C_mul_X_eq_monomial (V := GoldfishVar) 1 .R
    rw [hR, mvPowerSeries_monomial_mul_monomial, mul_one]
    rfl
  have h2 : (MvPowerSeries.C b * MvPowerSeries.X .R :
      MvPowerSeries GoldfishVar ℝ≥0∞) = MvPowerSeries.monomial (gpVal 0 1) b := by
    rw [mvPowerSeries_C_mul_X_eq_monomial]
    congr 1
    simp only [gpVal, Finsupp.single_zero, zero_add]
  have hne : gpVal 1 1 ≠ gpVal 0 1 := by
    intro hEq
    have hv := congr_arg (fun g : GoldfishVar →₀ ℕ ↦ g .P) hEq
    simp only [gpVal_P] at hv
    exact one_ne_zero hv
  rw [h1, h2, map_add, MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
  by_cases h11 : σ = gpVal 1 1
  · subst h11
    simp only [↓reduceIte, hne, add_zero]
  · by_cases h01 : σ = gpVal 0 1
    · subst h01
      simp only [h11, ↓reduceIte, zero_add]
    · simp only [h11, h01, ↓reduceIte, add_zero]

/-- Executing `goldfishPiranhaProg` via `progSemantics` from `FinPGA.one` yields the unnormalized
posterior PGF `(1/2) P R + (1/4) R`. -/
theorem goldfishPiranhaProg_unnormalized_semantics :
    (progSemantics goldfishPiranhaProg FinPGA.one).semantics =
      MvPowerSeries.C (1 / 2 : ℝ≥0∞) * MvPowerSeries.X .P * MvPowerSeries.X .R +
        MvPowerSeries.C (1 / 4 : ℝ≥0∞) * MvPowerSeries.X .R := by
  have hcoe12 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using ennreal_coe_div_nat 1 2 (by norm_num)
  have hsub12 : ((1 - (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
    have hnn : (1 - (1 / 2 : ℝ≥0) : ℝ≥0) = (1 / 2 : ℝ≥0) := by
      apply NNReal.eq; norm_num
    rw [hnn, hcoe12]
  have h12_12 : (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = (1 / 4 : ℝ≥0∞) := by
    rw [← hcoe12, ← ENNReal.coe_mul]
    have hnn : (1 / 2 : ℝ≥0) * (1 / 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by
      apply NNReal.eq; norm_num
    rw [hnn]
    simpa only [Nat.cast_one, Nat.cast_ofNat] using ennreal_coe_div_nat 1 4 (by norm_num)
  rw [progSemantics_semantics, FinPGA.one_semantics, goldfishPiranhaProg,
    evalSeries_seq, evalSeries_seq, evalSeries_assignBern, evalSeries_ite,
    evalSeries_assignConst, evalSeries_assignBern, evalSeries_observe,
    map_one, one_mul, hsub12, hcoe12, pow_one]
  -- Simplify the `P = 1` and `¬(P = 1)` branches of `C (1/2) + C (1/2) * X .P`.
  have hbranch1 :
      filterSeries (RectGuard.eqConst GoldfishVar.P 1)
          (MvPowerSeries.C (1 / 2 : ℝ≥0∞) +
            MvPowerSeries.C (1 / 2 : ℝ≥0∞) * MvPowerSeries.X GoldfishVar.P) =
        MvPowerSeries.C (1 / 2 : ℝ≥0∞) * MvPowerSeries.X GoldfishVar.P := by
    ext σ
    rw [coeff_filterSeries, RectGuard.eval_eqConst, map_add, MvPowerSeries.coeff_C,
      mvPowerSeries_C_mul_X_eq_monomial, MvPowerSeries.coeff_monomial]
    by_cases h1 : σ = Finsupp.single GoldfishVar.P 1
    · subst h1
      have hne : Finsupp.single GoldfishVar.P 1 ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
      simp only [Finsupp.single_eq_same, decide_true, ↓reduceIte, hne, zero_add]
    · by_cases h0 : σ = 0
      · subst h0
        simp only [Finsupp.zero_apply, Nat.zero_ne_one, decide_false, Bool.false_eq_true,
          ↓reduceIte, h1]
      · simp only [h0, h1, ↓reduceIte, add_zero, ite_self]
  have hbranch0 :
      filterSeries (RectGuard.not (RectGuard.eqConst GoldfishVar.P 1))
          (MvPowerSeries.C (1 / 2 : ℝ≥0∞) +
            MvPowerSeries.C (1 / 2 : ℝ≥0∞) * MvPowerSeries.X GoldfishVar.P) =
        MvPowerSeries.C (1 / 2 : ℝ≥0∞) := by
    ext σ
    rw [coeff_filterSeries, RectGuard.eval_not, RectGuard.eval_eqConst, map_add,
      MvPowerSeries.coeff_C, mvPowerSeries_C_mul_X_eq_monomial, MvPowerSeries.coeff_monomial]
    by_cases h0 : σ = 0
    · subst h0
      have hne : (0 : GoldfishVar →₀ ℕ) ≠ Finsupp.single GoldfishVar.P 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      simp only [Finsupp.zero_apply, Nat.zero_ne_one, decide_false, Bool.not_false, ↓reduceIte,
        hne, add_zero]
    · by_cases h1 : σ = Finsupp.single GoldfishVar.P 1
      · subst h1
        simp only [Finsupp.single_eq_same, decide_true, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, h0]
      · simp only [h0, h1, ↓reduceIte, add_zero, ite_self]
  rw [hbranch1, hbranch0]
  -- Simplify `(substOneSeries .R)` on `C (1/2) * X .P` and `C (1/2)`.
  have hsubC : (substOneSeries GoldfishVar.R).toRingHom (MvPowerSeries.C (1 / 2 : ℝ≥0∞)) =
      MvPowerSeries.C (1 / 2 : ℝ≥0∞) := by
    rw [substOneSeries_apply, mapExpFun_C]
  have hsubCP : (substOneSeries GoldfishVar.R).toRingHom
      (MvPowerSeries.C (1 / 2 : ℝ≥0∞) * MvPowerSeries.X GoldfishVar.P) =
      MvPowerSeries.C (1 / 2 : ℝ≥0∞) * MvPowerSeries.X GoldfishVar.P := by
    rw [map_mul, hsubC, substOneSeries_X_ne (by decide : GoldfishVar.P ≠ GoldfishVar.R)]
  rw [hsubCP, hsubC, mul_add, ← mul_assoc, ← map_mul, h12_12]
  -- Finally apply `observe (R = 1)`.
  ext σ
  rw [coeff_filterSeries, RectGuard.eval_eqConst]
  have hadd :
      MvPowerSeries.C (1 / 2 : ℝ≥0∞) * MvPowerSeries.X GoldfishVar.P *
            MvPowerSeries.X GoldfishVar.R +
          (MvPowerSeries.C (1 / 4 : ℝ≥0∞) +
            MvPowerSeries.C (1 / 4 : ℝ≥0∞) * MvPowerSeries.X GoldfishVar.R) =
        (MvPowerSeries.C (1 / 2 : ℝ≥0∞) * MvPowerSeries.X GoldfishVar.P *
            MvPowerSeries.X GoldfishVar.R +
          MvPowerSeries.C (1 / 4 : ℝ≥0∞) * MvPowerSeries.X GoldfishVar.R) +
          MvPowerSeries.C (1 / 4 : ℝ≥0∞) := by
    ring
  rw [hadd, map_add, coeff_gp_series, MvPowerSeries.coeff_C]
  by_cases h11 : σ = gpVal 1 1
  · subst h11
    have hne0 : gpVal 1 1 ≠ 0 := by
      intro h0
      have hv := congr_arg (fun g : GoldfishVar →₀ ℕ ↦ g .P) h0
      simp only [gpVal_P, Finsupp.zero_apply] at hv
      exact one_ne_zero hv
    simp only [gpVal_R, decide_true, ↓reduceIte, hne0, add_zero]
  · by_cases h01 : σ = gpVal 0 1
    · subst h01
      have hne0 : gpVal 0 1 ≠ 0 := by
        intro h0
        have hv := congr_arg (fun g : GoldfishVar →₀ ℕ ↦ g .R) h0
        simp only [gpVal_R, Finsupp.zero_apply] at hv
        exact one_ne_zero hv
      simp only [gpVal_R, decide_true, ↓reduceIte, h11, hne0, add_zero]
    · by_cases h0 : σ = 0
      · subst h0
        simp only [Finsupp.zero_apply, Nat.zero_ne_one, decide_false, Bool.false_eq_true,
          ↓reduceIte, h11, h01]
      · simp only [h11, h01, h0, ↓reduceIte, add_zero, ite_self]

/-- The unnormalized Goldfish-Piranha posterior has total probability mass `3/4` (nonzero). -/
theorem goldfishPiranhaProg_totalMass :
    totalMass (progSemantics goldfishPiranhaProg FinPGA.one).semantics = 3 / 4 := by
  rw [goldfishPiranhaProg_unnormalized_semantics, totalMass_add, mul_assoc, totalMass_C_mul,
    totalMass_mul, totalMass_X, totalMass_X, mul_one, mul_one, totalMass_C_mul, totalMass_X,
    mul_one]
  have h12 : (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using (ennreal_coe_div_nat 1 2 (by norm_num)).symm
  have h14 : (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using (ennreal_coe_div_nat 1 4 (by norm_num)).symm
  have h34 : (3 / 4 : ℝ≥0∞) = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
    simpa only [Nat.cast_ofNat] using (ennreal_coe_div_nat 3 4 (by norm_num)).symm
  rw [h12, h14, h34, ← ENNReal.coe_add]
  congr 1
  apply NNReal.eq
  norm_num

/-- Nonzero observation probability for the Goldfish-Piranha problem (`3/4 ≠ 0`). -/
theorem goldfishPiranhaProg_totalMass_ne_zero :
    totalMass (progSemantics goldfishPiranhaProg FinPGA.one).semantics ≠ 0 := by
  rw [goldfishPiranhaProg_totalMass]
  norm_num

/-- Main Figure 1 Theorem (`fig:example-pga`, `main.tex:623-626, 682-714`): normalizing the PGA
produced by `progSemantics goldfishPiranhaProg FinPGA.one` yields the exact same PGF as the
5-state PGA depicted in Figure 1 (right), namely `(2/3) P R + (1/3) R`. -/
theorem goldfishPiranhaProg_normalized_eq_figPGA :
    ((progSemantics goldfishPiranhaProg FinPGA.one).normalize
        goldfishPiranhaProg_totalMass_ne_zero).semantics =
      goldfishPiranhaFigPGA.semantics := by
  ext σ
  rw [FinPGA.coeff_normalize, goldfishPiranhaProg_totalMass,
    goldfishPiranhaProg_unnormalized_semantics, goldfishPiranhaFigPGA_semantics, coeff_gp_series,
    coeff_gp_series]
  have hdiv1 : (1 / 2 : ℝ≥0∞) / (3 / 4 : ℝ≥0∞) = (2 / 3 : ℝ≥0∞) := by
    have h12 : (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      simpa only [Nat.cast_one, Nat.cast_ofNat] using (ennreal_coe_div_nat 1 2 (by norm_num)).symm
    have h34 : (3 / 4 : ℝ≥0∞) = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
      simpa only [Nat.cast_ofNat] using (ennreal_coe_div_nat 3 4 (by norm_num)).symm
    have h23 : (2 / 3 : ℝ≥0∞) = ((2 / 3 : ℝ≥0) : ℝ≥0∞) := by
      simpa only [Nat.cast_ofNat] using (ennreal_coe_div_nat 2 3 (by norm_num)).symm
    rw [h12, h34, h23, ← ENNReal.coe_div (by norm_num)]
    congr 1
    apply NNReal.eq
    norm_num
  have hdiv2 : (1 / 4 : ℝ≥0∞) / (3 / 4 : ℝ≥0∞) = (1 / 3 : ℝ≥0∞) := by
    have h14 : (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
      simpa only [Nat.cast_one, Nat.cast_ofNat] using (ennreal_coe_div_nat 1 4 (by norm_num)).symm
    have h34 : (3 / 4 : ℝ≥0∞) = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
      simpa only [Nat.cast_ofNat] using (ennreal_coe_div_nat 3 4 (by norm_num)).symm
    have h13 : (1 / 3 : ℝ≥0∞) = ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
      simpa only [Nat.cast_one, Nat.cast_ofNat] using (ennreal_coe_div_nat 1 3 (by norm_num)).symm
    rw [h14, h34, h13, ← ENNReal.coe_div (by norm_num)]
    congr 1
    apply NNReal.eq
    norm_num
  split_ifs
  · exact hdiv1
  · exact hdiv2
  · exact ENNReal.zero_div

/-- Posterior marginal probabilities in the Goldfish-Piranha problem (`main.tex:626, 711`):
the probability that a piranha originally occupied the bowl (`P = 1`) is `(4/3) · (1/2) = 2/3`,
and the probability of a goldfish (`P = 0`) is `(4/3) · (1/4) = 1/3`. -/
theorem goldfishPiranha_posterior_piranha_prob :
    (∑' σ : GoldfishVar →₀ ℕ,
        if σ .P = 1 then MvPowerSeries.coeff σ goldfishPiranhaFigPGA.semantics else 0) = 2 / 3 ∧
    (∑' σ : GoldfishVar →₀ ℕ,
        if σ .P = 0 then MvPowerSeries.coeff σ goldfishPiranhaFigPGA.semantics else 0) = 1 / 3 := by
  rw [goldfishPiranhaFigPGA_semantics]
  constructor
  · trans ∑' σ : GoldfishVar →₀ ℕ, if σ = gpVal 1 1 then (2 / 3 : ℝ≥0∞) else 0
    · refine tsum_congr fun σ ↦ ?_
      rw [coeff_gp_series]
      by_cases h11 : σ = gpVal 1 1
      · subst h11; simp only [gpVal_P, ↓reduceIte]
      · by_cases h01 : σ = gpVal 0 1
        · subst h01; simp only [gpVal_P, Nat.zero_ne_one, ↓reduceIte, h11]
        · simp only [h11, h01, ↓reduceIte, ite_self]
    · exact tsum_ite_eq (gpVal 1 1) (fun _ ↦ (2 / 3 : ℝ≥0∞))
  · trans ∑' σ : GoldfishVar →₀ ℕ, if σ = gpVal 0 1 then (1 / 3 : ℝ≥0∞) else 0
    · refine tsum_congr fun σ ↦ ?_
      rw [coeff_gp_series]
      by_cases h01 : σ = gpVal 0 1
      · subst h01
        have hne : gpVal 0 1 ≠ gpVal 1 1 := by
          intro h
          have hv := congr_arg (fun g : GoldfishVar →₀ ℕ ↦ g .P) h
          simp only [gpVal_P] at hv
          exact Nat.zero_ne_one hv
        simp only [gpVal_P, ↓reduceIte, hne]
      · by_cases h11 : σ = gpVal 1 1
        · subst h11; simp only [gpVal_P, one_ne_zero, ↓reduceIte, h01]
        · simp only [h11, h01, ↓reduceIte, ite_self]
    · exact tsum_ite_eq (gpVal 0 1) (fun _ ↦ (1 / 3 : ℝ≥0∞))

/-- Operational Markov-chain posterior for `goldfishPiranhaProg` confirms the exact `2/3`
posterior probability of `(P = 1, R = 1)`. -/
theorem goldfishPiranha_operationalMC_posterior :
    operationalReachProb goldfishPiranhaProg 1 (gpVal 1 1) /
        (∑' σ' : GoldfishVar →₀ ℕ, operationalReachProb goldfishPiranhaProg 1 σ') = 2 / 3 := by
  have hsound := pgaTransformer_normalized_posterior_sound goldfishPiranhaProg FinPGA.one
    goldfishPiranhaProg_totalMass_ne_zero (gpVal 1 1)
  rw [FinPGA.one_semantics, goldfishPiranhaProg_normalized_eq_figPGA,
    goldfishPiranhaFigPGA_semantics, coeff_gp_series] at hsound
  simp only [↓reduceIte] at hsound
  exact hsound.symm

/-! ### Non-Degenerate Joint Non-Vacuity & Sharpness Witnesses -/

/-- Non-degenerate intended-domain joint witness: a 2-variable, 4-state cyclic PGA encoding
independent `P ~ Bern(1/2)` and `R ~ Geom(1/2)` jointly satisfies `IsPGA`, `IsNormalizedPGF`,
`HasScalarBoundary`, and infinite support (`docs/CHECKLIST.md`). -/
theorem pga_nonvacuity_multivar_cyclic :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q)
      (A : WeightedAutomaton (MvPowerSeries GoldfishVar ℝ≥0∞) Q),
      1 < Fintype.card Q ∧
      IsPGA A ∧
      IsNormalizedPGF A.semantics ∧
      HasScalarBoundary A ∧
      (seriesSupport A.semantics).Infinite := by
  let A := concat (bernoulliPGA GoldfishVar.P (1 / 2 : ℝ≥0))
    (geomPGA GoldfishVar.R (1 / 2 : ℝ≥0))
  refine ⟨Fin 2 ⊕ (Unit ⊕ Unit), inferInstance, inferInstance, A, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · exact concat_isPGA (bernoulliPGA_isPGA GoldfishVar.P (p := (1 / 2 : ℝ≥0)) (by norm_num))
      (geomPGA_isPGA GoldfishVar.R (p := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num))
  · rw [isNormalizedPGF_iff, concat_semantics, totalMass_mul,
      isNormalizedPGF_iff.mp (bernoulliPGA_isNormalizedPGF GoldfishVar.P
        (p := (1 / 2 : ℝ≥0)) (by norm_num)),
      isNormalizedPGF_iff.mp (geomPGA_isNormalizedPGF GoldfishVar.R
        (p := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num)),
      one_mul]
  · exact concat_hasScalarBoundary (bernoulliPGA_hasScalarBoundary GoldfishVar.P (1 / 2 : ℝ≥0))
      (geomPGA_hasScalarBoundary GoldfishVar.R (1 / 2 : ℝ≥0))
  · have hinj : Function.Injective (fun n : ℕ ↦ gpVal 1 n) := by
      intro m n hEq
      have hv := congr_arg (fun g : GoldfishVar →₀ ℕ ↦ g .R) hEq
      simpa only [gpVal_R] using hv
    apply Set.infinite_of_injective_forall_mem hinj
    intro n
    simp only [mem_seriesSupport_iff, A, concat_semantics, bernoulliPGA_semantics, add_mul]
    rw [map_add, MvPowerSeries.coeff_C_mul, mvPowerSeries_C_mul_X_eq_monomial,
      MvPowerSeries.coeff_monomial_mul]
    have hle : Finsupp.single GoldfishVar.P 1 ≤ gpVal 1 n := by
      intro v
      cases v <;> simp [gpVal]
    simp only [hle, ↓reduceIte]
    have hsub : gpVal 1 n - Finsupp.single GoldfishVar.P 1 = Finsupp.single GoldfishVar.R n := by
      ext v
      cases v <;> simp [gpVal]
    rw [hsub, coeff_geomPGA_single]
    have hpos : ((1 / 2 : ℝ≥0) : ℝ≥0∞) *
        (((1 - (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ^ n * ((1 / 2 : ℝ≥0) : ℝ≥0∞)) ≠ 0 := by
      have h1 : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
      have h2 : (1 - (1 / 2 : ℝ≥0) : ℝ≥0) ≠ 0 := by
        intro h0
        have hv := congr_arg NNReal.toReal h0
        norm_num at hv
      exact mul_ne_zero (ENNReal.coe_ne_zero.mpr h1)
        (mul_ne_zero (pow_ne_zero n (ENNReal.coe_ne_zero.mpr h2)) (ENNReal.coe_ne_zero.mpr h1))
    intro hzero
    exact hpos (add_eq_zero.mp hzero).2

/-- Sharpness witness for `IsPGF` / `IsPGA`: a 1-state admissible weighted automaton with a
unit-weight self-loop has divergent semantics (`totalMass = ⊤`), hence is NOT a PGA. -/
theorem not_isPGA_unit_self_loop :
    ∃ A : WeightedAutomaton (MvPowerSeries GoldfishVar ℝ≥0∞) Unit,
      A.IsAdmissible (admissibleLabels GoldfishVar) ∧ ¬ IsPGA A := by
  let A : WeightedAutomaton (MvPowerSeries GoldfishVar ℝ≥0∞) Unit :=
    { trans := fun _ _ ↦ 1
      init := fun _ ↦ 1
      final := fun _ ↦ 1 }
  refine ⟨A, WeightedAutomaton.IsAdmissible.mk (fun _ _ ↦ one_mem_admissibleLabels GoldfishVar)
    (fun _ ↦ one_mem_admissibleLabels GoldfishVar)
    (fun _ ↦ one_mem_admissibleLabels GoldfishVar), ?_⟩
  intro hPGA
  have hle : MvPowerSeries.coeff 0 A.semantics ≤ 1 := (isPGA_iff.mp hPGA).2.2.coeff_le_one 0
  have htop : MvPowerSeries.coeff 0 A.semantics = ⊤ := by
    rw [WeightedAutomaton.semantics_eq_omegaSum_pow, coeff_omegaSum]
    have hterm : ∀ n : ℕ, MvPowerSeries.coeff 0
        (∑ p : Unit, ∑ q : Unit, A.init p * (A.trans ^ n) p q * A.final q) = 1 := by
      intro n
      have hpow : (A.trans ^ n) () () = 1 := by
        induction n with
        | zero => simp only [pow_zero, Matrix.one_apply_eq]
        | succ k ih =>
          rw [pow_succ, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, ih, mul_one]
      simp only [Finset.univ_unique, Finset.sum_singleton, hpow, A, mul_one,
        MvPowerSeries.coeff_zero_one]
    simp_rw [hterm]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  rw [htop] at hle
  exact ENNReal.one_ne_top (top_le_iff.mp hle)

/-- Sharpness witness for `admissibleLabels`: a quadratic monomial `P · R` is NOT an admissible
transition label (`main.tex:592`). -/
theorem not_mem_admissibleLabels_quadratic :
    (MvPowerSeries.X .P * MvPowerSeries.X .R : MvPowerSeries GoldfishVar ℝ≥0∞) ∉
      admissibleLabels GoldfishVar := by
  intro hmem
  have hcoeff : MvPowerSeries.coeff (gpVal 1 1)
      (MvPowerSeries.X .P * MvPowerSeries.X .R : MvPowerSeries GoldfishVar ℝ≥0∞) = 1 := by
    have h1 := coeff_gp_series 1 0 (gpVal 1 1)
    simpa only [map_one, one_mul, map_zero, zero_mul, add_zero, ↓reduceIte] using h1
  rcases mem_admissibleLabels_iff.mp hmem with ⟨r, hr⟩ | ⟨r, v, hr⟩
  · rw [hr, MvPowerSeries.coeff_C] at hcoeff
    have hne : gpVal 1 1 ≠ 0 := by
      intro h0
      have hv := congr_arg (fun g : GoldfishVar →₀ ℕ ↦ g .P) h0
      simp only [gpVal_P, Finsupp.zero_apply] at hv
      exact one_ne_zero hv
    simp only [hne, ↓reduceIte] at hcoeff
    exact zero_ne_one hcoeff
  · rw [hr, mvPowerSeries_C_mul_X_eq_monomial, MvPowerSeries.coeff_monomial] at hcoeff
    have hne : gpVal 1 1 ≠ Finsupp.single v 1 := by
      intro hEq
      cases v with
      | P =>
        have hv := congr_arg (fun g : GoldfishVar →₀ ℕ ↦ g .R) hEq
        simp only [gpVal_R, Finsupp.single_eq_of_ne (by decide : GoldfishVar.R ≠ GoldfishVar.P)]
          at hv
        exact one_ne_zero hv
      | R =>
        have hv := congr_arg (fun g : GoldfishVar →₀ ℕ ↦ g .P) hEq
        simp only [gpVal_P, Finsupp.single_eq_of_ne (by decide : GoldfishVar.P ≠ GoldfishVar.R)]
          at hv
        exact one_ne_zero hv
    simp only [hne, ↓reduceIte] at hcoeff
    exact zero_ne_one hcoeff

end Papers.arxiv_2512_13185
