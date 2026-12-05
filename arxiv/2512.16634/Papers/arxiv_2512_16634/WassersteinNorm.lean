module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fabian Michel, "Wasserstein error bounds for aggregations of continuous-time Markov chains",
arXiv:2512.16634 (2025-12-18), https://arxiv.org/abs/2512.16634. Original paper copyright (c)
2025 Fabian Michel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2512_16634.Preliminaries

/-!
# Wasserstein Vector and Matrix Norms

This module formalizes Section 2.2.1 of Fabian Michel, *"Wasserstein error bounds for aggregations
of continuous-time Markov chains"* (`arXiv:2512.16634`), establishing:

* The row-wise Wasserstein vector norm `rowWassersteinNorm` (`\label{def:row_wd_norm}`), attainment
  on bounded $1$-Lipschitz potentials, equivalence with the unrestricted $1$-Lipschitz supremum on
  zero-sum rows, identification with `wassersteinVec (D i)⁺ (D i)⁻` and
  `wassersteinVec (B i) (C i)`, discrete-metric reduction to half the row $\ell^1$ sum, and
  row-norm pairing bounds.
* The operator Wasserstein matrix norm `wassersteinMatrixNorm`
  (`\label{def:wasserstein_matrix_norm}`) in `ℝ≥0∞`, its finiteness characterization on zero-row-sum
  matrices, norm properties (homogeneity, subadditivity, definiteness on metric spaces), and
  discrete-metric reduction to half the row-sum $L_\infty$ matrix norm `linftyMatrixNorm`.

## Main declarations

* `Papers.«arxiv-2512.16634».rowWassersteinNorm`,
  `Papers.«arxiv-2512.16634».exists_isBoundedLipPot_rowWassersteinNorm_eq`,
  `Papers.«arxiv-2512.16634».rowWassersteinNorm_eq_sSup_isLipOne`,
  `Papers.«arxiv-2512.16634».rowWassersteinNorm_eq_wassersteinVec_posPart_negPart`,
  `Papers.«arxiv-2512.16634».rowWassersteinNorm_sub_eq_wassersteinVec`,
  `Papers.«arxiv-2512.16634».rowWassersteinNorm_eq_half_sum_abs_of_discrete`,
  `Papers.«arxiv-2512.16634».vecMul_dotProduct_le_dotProduct_rowWassersteinNorm`.
* `Papers.«arxiv-2512.16634».wassersteinMatrixNorm`,
  `Papers.«arxiv-2512.16634».wassersteinMatrixNorm_ne_top_iff`,
  `Papers.«arxiv-2512.16634».wassersteinMatrixNorm_smul`,
  `Papers.«arxiv-2512.16634».wassersteinMatrixNorm_add_le`,
  `Papers.«arxiv-2512.16634».wassersteinMatrixNorm_eq_zero_iff`,
  `Papers.«arxiv-2512.16634».linftyMatrixNorm`,
  `Papers.«arxiv-2512.16634».wassersteinMatrixNorm_toReal_eq_half_linftyMatrixNorm_of_discrete`.

## Source correspondence

`main.tex`, `arXiv:2512.16634` (Section 2.2.1):
* Definition `\label{def:row_wd_norm}` and following Remark: `rowWassersteinNorm`,
  `rowWassersteinNorm_eq_wassersteinVec_posPart_negPart`,
  `rowWassersteinNorm_sub_eq_wassersteinVec`, `rowWassersteinNorm_eq_half_sum_abs_of_discrete`,
  `vecMul_dotProduct_le_dotProduct_rowWassersteinNorm`.
* Definition `\label{def:wasserstein_matrix_norm}`: `wassersteinMatrixNorm`,
  `wassersteinMatrixNorm_ne_top_iff`, `wassersteinMatrixNorm_smul`, `wassersteinMatrixNorm_add_le`,
  `wassersteinMatrixNorm_eq_zero_iff`, `linftyMatrixNorm`,
  `wassersteinMatrixNorm_toReal_eq_half_linftyMatrixNorm_of_discrete`.

-/

@[expose] public section

open scoped BigOperators Matrix ENNReal NNReal
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2512_16634

section WassersteinNorms

/-- Row-wise Wasserstein norm `rowWassersteinNorm D i` of a matrix `D : Matrix SBar S ℝ`, defined
as the supremum of `D i ⬝ᵥ f` over bounded $1$-Lipschitz potentials `IsBoundedLipPot f`. -/
noncomputable def rowWassersteinNorm {SBar S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] (D : Matrix SBar S ℝ) (i : SBar) : ℝ :=
  sSup {r : ℝ | ∃ f : S → ℝ, IsBoundedLipPot f ∧ D i ⬝ᵥ f = r}

theorem rowWassersteinNorm_def {SBar S : Type*} [Fintype S] [Nonempty S] [PseudoMetricSpace S]
    (D : Matrix SBar S ℝ) (i : SBar) :
    rowWassersteinNorm D i =
      sSup {r : ℝ | ∃ f : S → ℝ, IsBoundedLipPot f ∧ D i ⬝ᵥ f = r} :=
  rfl

private theorem rowWassersteinNorm_bddAbove {SBar S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] (D : Matrix SBar S ℝ) (i : SBar) :
    BddAbove {r : ℝ | ∃ f : S → ℝ, IsBoundedLipPot f ∧ D i ⬝ᵥ f = r} := by
  refine ⟨(∑ j, |D i j|) * stateDiam S, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  rw [dotProduct, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc
    D i j * f j ≤ |D i j * f j| := le_abs_self _
    _ = |D i j| * |f j| := abs_mul _ _
    _ ≤ |D i j| * stateDiam S := mul_le_mul_of_nonneg_left
      (by rw [abs_of_nonneg (hf.nonneg j)]; exact hf.le_stateDiam j) (abs_nonneg _)

/-- Every entry `rowWassersteinNorm D i` is nonnegative. -/
theorem rowWassersteinNorm_nonneg {SBar S : Type*} [Fintype S] [Nonempty S] [PseudoMetricSpace S]
    (D : Matrix SBar S ℝ) (i : SBar) : 0 ≤ rowWassersteinNorm D i :=
  le_csSup (rowWassersteinNorm_bddAbove D i) ⟨0, isBoundedLipPot_zero, dotProduct_zero _⟩

/-- Every bounded $1$-Lipschitz potential `f` satisfies `D i ⬝ᵥ f ≤ rowWassersteinNorm D i`. -/
theorem dotProduct_le_rowWassersteinNorm {SBar S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] (D : Matrix SBar S ℝ) (i : SBar) {f : S → ℝ} (hf : IsBoundedLipPot f) :
    D i ⬝ᵥ f ≤ rowWassersteinNorm D i :=
  le_csSup (rowWassersteinNorm_bddAbove D i) ⟨f, hf, rfl⟩

/-- Attainment: some bounded $1$-Lipschitz potential `f` realizes
`D i ⬝ᵥ f = rowWassersteinNorm D i`. -/
theorem exists_isBoundedLipPot_rowWassersteinNorm_eq {SBar S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] (D : Matrix SBar S ℝ) (i : SBar) :
    ∃ f : S → ℝ, IsBoundedLipPot f ∧ D i ⬝ᵥ f = rowWassersteinNorm D i := by
  have hcont : Continuous (fun f : S → ℝ ↦ D i ⬝ᵥ f) :=
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
  obtain ⟨f, hf, hmax⟩ := (isCompact_setOf_isBoundedLipPot S).exists_isMaxOn
    ⟨0, isBoundedLipPot_zero⟩ hcont.continuousOn
  refine ⟨f, hf, le_antisymm (dotProduct_le_rowWassersteinNorm D i hf) ?_⟩
  refine csSup_le ⟨0, 0, isBoundedLipPot_zero, dotProduct_zero _⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  exact isMaxOn_iff.mp hmax g hg

/-- For a zero-sum row `D i`, `rowWassersteinNorm D i` equals the supremum of `D i ⬝ᵥ f` over all
$1$-Lipschitz potentials `f`. -/
theorem rowWassersteinNorm_eq_sSup_isLipOne {SBar S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] {D : Matrix SBar S ℝ} {i : SBar} (hrow : ∑ j, D i j = 0) :
    rowWassersteinNorm D i = sSup {r : ℝ | ∃ f : S → ℝ, IsLipOne f ∧ D i ⬝ᵥ f = r} := by
  have hbd : ∀ r ∈ {r : ℝ | ∃ f : S → ℝ, IsLipOne f ∧ D i ⬝ᵥ f = r},
      r ≤ rowWassersteinNorm D i := by
    rintro r ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hgf⟩ := hf.exists_shift_isBoundedLipPot
    rw [← dotProduct_eq_of_forall_sub_eq hrow hgf]
    exact dotProduct_le_rowWassersteinNorm D i hg
  obtain ⟨f, hf, hfeq⟩ := exists_isBoundedLipPot_rowWassersteinNorm_eq D i
  refine le_antisymm ?_ (csSup_le ⟨0, 0, isLipOne_zero, dotProduct_zero _⟩ hbd)
  rw [← hfeq]
  exact le_csSup ⟨rowWassersteinNorm D i, hbd⟩ ⟨f, hf.isLipOne, rfl⟩

/-- When row `i` of `D` sums to `0`, every $1$-Lipschitz potential `f` satisfies
`D i ⬝ᵥ f ≤ rowWassersteinNorm D i`. -/
theorem dotProduct_le_rowWassersteinNorm_of_isLipOne {SBar S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] {D : Matrix SBar S ℝ} {i : SBar} (hrow : ∑ j, D i j = 0)
    {f : S → ℝ} (hf : IsLipOne f) : D i ⬝ᵥ f ≤ rowWassersteinNorm D i := by
  obtain ⟨g, hg, hgf⟩ := hf.exists_shift_isBoundedLipPot
  rw [← dotProduct_eq_of_forall_sub_eq hrow hgf]
  exact dotProduct_le_rowWassersteinNorm D i hg

/-- When row `i` of `D` sums to `0`, `|D i ⬝ᵥ f| ≤ rowWassersteinNorm D i` for any $1$-Lipschitz
potential `f`. -/
theorem abs_dotProduct_le_rowWassersteinNorm_of_isLipOne {SBar S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] {D : Matrix SBar S ℝ} {i : SBar} (hrow : ∑ j, D i j = 0)
    {f : S → ℝ} (hf : IsLipOne f) : |D i ⬝ᵥ f| ≤ rowWassersteinNorm D i := by
  refine abs_le.mpr ⟨?_, dotProduct_le_rowWassersteinNorm_of_isLipOne hrow hf⟩
  have hneg := dotProduct_le_rowWassersteinNorm_of_isLipOne hrow hf.neg
  rw [dotProduct_neg] at hneg
  linarith

/-- For a zero-sum row `D i`, `rowWassersteinNorm D i` equals the finite Wasserstein distance
between its positive part `(D i)⁺` and negative part `(D i)⁻`. -/
theorem rowWassersteinNorm_eq_wassersteinVec_posPart_negPart {SBar S : Type*} [Fintype S]
    [Nonempty S] [PseudoMetricSpace S] {D : Matrix SBar S ℝ} {i : SBar}
    (hrow : ∑ j, D i j = 0) :
    rowWassersteinNorm D i = wassersteinVec (D i)⁺ (D i)⁻ := by
  have hsub : (D i)⁺ - (D i)⁻ = D i := posPart_sub_negPart (D i)
  have hmass : ∑ j, (D i)⁺ j = ∑ j, (D i)⁻ j := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl fun j _ ↦ congr_fun hsub j).trans hrow
  rw [wassersteinVec_eq_sSup_isBoundedLipPot (p := (D i)⁺) (q := (D i)⁻)
    (fun j ↦ posPart_nonneg (D i j)) (fun j ↦ negPart_nonneg (D i j)) hmass,
    hsub, rowWassersteinNorm_def]

/-- For two matrices `B, C` with nonnegative rows of equal sum at row `i`,
`rowWassersteinNorm (B - C) i = wassersteinVec (B i) (C i)`. -/
theorem rowWassersteinNorm_sub_eq_wassersteinVec {SBar S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] {B C : Matrix SBar S ℝ} {i : SBar} (hB : ∀ j, 0 ≤ B i j)
    (hC : ∀ j, 0 ≤ C i j) (hmass : ∑ j, B i j = ∑ j, C i j) :
    rowWassersteinNorm (B - C) i = wassersteinVec (B i) (C i) := by
  rw [wassersteinVec_eq_sSup_isBoundedLipPot hB hC hmass, rowWassersteinNorm_def]
  rfl

/-- Under the discrete metric, for a zero-sum row `D i`,
`rowWassersteinNorm D i = (1 / 2 : ℝ) * ∑ j, |D i j|`. -/
theorem rowWassersteinNorm_eq_half_sum_abs_of_discrete {SBar S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] (hdisc : ∀ ⦃r s : S⦄, r ≠ s → dist r s = 1) {D : Matrix SBar S ℝ}
    {i : SBar} (hrow : ∑ j, D i j = 0) :
    rowWassersteinNorm D i = (1 / 2 : ℝ) * ∑ j, |D i j| := by
  have hsub : (D i)⁺ - (D i)⁻ = D i := posPart_sub_negPart (D i)
  have hmass : ∑ j, (D i)⁺ j = ∑ j, (D i)⁻ j := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl fun j _ ↦ congr_fun hsub j).trans hrow
  rw [rowWassersteinNorm_eq_wassersteinVec_posPart_negPart hrow,
    wassersteinVec_eq_tvDistVec_of_discrete hdisc (p := (D i)⁺) (q := (D i)⁻)
      (fun j ↦ posPart_nonneg (D i j)) (fun j ↦ negPart_nonneg (D i j)) hmass, tvDistVec_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact congrArg abs (congr_fun hsub j)

/-- Row-norm pairing bound: for nonnegative `π : SBar → ℝ` and any bounded $1$-Lipschitz potential
`f`, `(π ᵥ* D) ⬝ᵥ f ≤ π ⬝ᵥ rowWassersteinNorm D`. -/
theorem vecMul_dotProduct_le_dotProduct_rowWassersteinNorm {SBar S : Type*} [Fintype SBar]
    [Fintype S] [Nonempty S] [PseudoMetricSpace S] {π : SBar → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (D : Matrix SBar S ℝ) {f : S → ℝ} (hf : IsBoundedLipPot f) :
    (π ᵥ* D) ⬝ᵥ f ≤ π ⬝ᵥ rowWassersteinNorm D := by
  calc
    (π ᵥ* D) ⬝ᵥ f = ∑ j : S, (∑ i : SBar, π i * D i j) * f j := rfl
    _ = ∑ i : SBar, π i * (D i ⬝ᵥ f) := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
    _ ≤ ∑ i : SBar, π i * rowWassersteinNorm D i :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (dotProduct_le_rowWassersteinNorm D i hf) (hπ i)

@[simp, grind =]
theorem rowWassersteinNorm_zero {SBar S : Type*} [Fintype S] [Nonempty S] [PseudoMetricSpace S]
    (i : SBar) : rowWassersteinNorm (0 : Matrix SBar S ℝ) i = 0 := by
  have hrow : ∑ j : S, (0 : Matrix SBar S ℝ) i j = 0 := by simp
  rw [rowWassersteinNorm_eq_wassersteinVec_posPart_negPart hrow]
  have hz : ((0 : Matrix SBar S ℝ) i)⁺ = 0 := by ext j; simp
  have hz' : ((0 : Matrix SBar S ℝ) i)⁻ = 0 := by ext j; simp
  rw [hz, hz']
  exact wassersteinVec_self (fun _ ↦ le_rfl)

/-- Scaling a zero-sum row of `D` by `c : ℝ` scales `rowWassersteinNorm D i` by `|c|`. -/
theorem rowWassersteinNorm_smul {SBar S : Type*} [Fintype S] [Nonempty S] [PseudoMetricSpace S]
    (c : ℝ) {D : Matrix SBar S ℝ} {i : SBar} (hrow : ∑ j, D i j = 0) :
    rowWassersteinNorm (c • D) i = |c| * rowWassersteinNorm D i := by
  have hrow' : ∑ j, (c • D) i j = 0 := by
    simp [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hrow]
  rw [rowWassersteinNorm_eq_sSup_isLipOne hrow', rowWassersteinNorm_eq_sSup_isLipOne hrow]
  have hbd : ∀ r ∈ {r : ℝ | ∃ f : S → ℝ, IsLipOne f ∧ (c • D) i ⬝ᵥ f = r},
      r ≤ |c| * rowWassersteinNorm D i := by
    rintro _ ⟨f, hf, rfl⟩
    have hdot : (c • D) i ⬝ᵥ f = c * (D i ⬝ᵥ f) := by
      simp [dotProduct, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [hdot]
    calc
      c * (D i ⬝ᵥ f) ≤ |c * (D i ⬝ᵥ f)| := le_abs_self _
      _ = |c| * |D i ⬝ᵥ f| := abs_mul _ _
      _ ≤ |c| * rowWassersteinNorm D i := mul_le_mul_of_nonneg_left
            (abs_dotProduct_le_rowWassersteinNorm_of_isLipOne hrow hf) (abs_nonneg c)
  refine le_antisymm ?_ ?_
  · rw [← rowWassersteinNorm_eq_sSup_isLipOne hrow]
    exact csSup_le ⟨0, 0, isLipOne_zero, dotProduct_zero _⟩ hbd
  · rw [← rowWassersteinNorm_eq_sSup_isLipOne hrow]
    obtain ⟨f, hf, hfeq⟩ := exists_isBoundedLipPot_rowWassersteinNorm_eq D i
    rw [← hfeq]
    by_cases hc : 0 ≤ c
    · have hdot : (c • D) i ⬝ᵥ f = |c| * (D i ⬝ᵥ f) := by
        rw [abs_of_nonneg hc]
        simp [dotProduct, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      rw [← hdot]
      exact le_csSup ⟨|c| * rowWassersteinNorm D i, hbd⟩ ⟨f, hf.isLipOne, rfl⟩
    · have hc' : c < 0 := not_le.mp hc
      have hdot : (c • D) i ⬝ᵥ (-f) = |c| * (D i ⬝ᵥ f) := by
        rw [abs_of_neg hc', dotProduct_neg]
        simp [dotProduct, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      rw [← hdot]
      exact le_csSup ⟨|c| * rowWassersteinNorm D i, hbd⟩ ⟨-f, hf.isLipOne.neg, rfl⟩

/-- Triangle inequality for `rowWassersteinNorm`. -/
theorem rowWassersteinNorm_add_le {SBar S : Type*} [Fintype S] [Nonempty S] [PseudoMetricSpace S]
    (D₁ D₂ : Matrix SBar S ℝ) (i : SBar) :
    rowWassersteinNorm (D₁ + D₂) i ≤ rowWassersteinNorm D₁ i + rowWassersteinNorm D₂ i := by
  obtain ⟨f, hf, hfeq⟩ := exists_isBoundedLipPot_rowWassersteinNorm_eq (D₁ + D₂) i
  rw [← hfeq, show (D₁ + D₂) i = D₁ i + D₂ i from rfl, add_dotProduct]
  exact add_le_add (dotProduct_le_rowWassersteinNorm D₁ i hf)
    (dotProduct_le_rowWassersteinNorm D₂ i hf)

/-- The Wasserstein matrix norm `‖D‖_W` in `ℝ≥0∞`: if every row of `D` sums to `0`, it is the
maximum of `rowWassersteinNorm D i` over `i : SBar` (embedded in `ℝ≥0∞`); otherwise `⊤`. -/
noncomputable def wassersteinMatrixNorm {SBar S : Type*} [Fintype SBar] [Nonempty SBar] [Fintype S]
    [Nonempty S] [PseudoMetricSpace S] (D : Matrix SBar S ℝ) : ℝ≥0∞ :=
  if ∀ i, ∑ j, D i j = 0 then
    ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty (rowWassersteinNorm D))
  else ⊤

theorem wassersteinMatrixNorm_def {SBar S : Type*} [Fintype SBar] [Nonempty SBar] [Fintype S]
    [Nonempty S] [PseudoMetricSpace S] (D : Matrix SBar S ℝ) :
    wassersteinMatrixNorm D =
      if ∀ i, ∑ j, D i j = 0 then
        ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty (rowWassersteinNorm D))
      else ⊤ :=
  rfl

/-- Evaluation of `wassersteinMatrixNorm D` when all rows of `D` sum to `0`. -/
theorem wassersteinMatrixNorm_of_row_sum {SBar S : Type*} [Fintype SBar] [Nonempty SBar] [Fintype S]
    [Nonempty S] [PseudoMetricSpace S] {D : Matrix SBar S ℝ} (hrow : ∀ i, ∑ j, D i j = 0) :
    wassersteinMatrixNorm D =
      ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty (rowWassersteinNorm D)) :=
  ite_eq_left hrow

/-- `wassersteinMatrixNorm D ≠ ⊤` if and only if every row of `D` sums to `0`. -/
theorem wassersteinMatrixNorm_ne_top_iff {SBar S : Type*} [Fintype SBar] [Nonempty SBar] [Fintype S]
    [Nonempty S] [PseudoMetricSpace S] (D : Matrix SBar S ℝ) :
    wassersteinMatrixNorm D ≠ ⊤ ↔ ∀ i, ∑ j, D i j = 0 := by
  rw [wassersteinMatrixNorm_def]
  split_ifs with h
  · simp [h, ENNReal.ofReal_ne_top]
  · simp [h]

/-- If some row of `D` does not sum to `0`, then `wassersteinMatrixNorm D = ⊤`. -/
theorem wassersteinMatrixNorm_eq_top_of_not_row_sum {SBar S : Type*} [Fintype SBar] [Nonempty SBar]
    [Fintype S] [Nonempty S] [PseudoMetricSpace S] {D : Matrix SBar S ℝ}
    (hnot : ¬ ∀ i, ∑ j, D i j = 0) : wassersteinMatrixNorm D = ⊤ :=
  ite_eq_right hnot

/-- Real value of `wassersteinMatrixNorm D` when all rows of `D` sum to `0`. -/
theorem wassersteinMatrixNorm_toReal_of_row_sum {SBar S : Type*} [Fintype SBar] [Nonempty SBar]
    [Fintype S] [Nonempty S] [PseudoMetricSpace S] {D : Matrix SBar S ℝ}
    (hrow : ∀ i, ∑ j, D i j = 0) :
    (wassersteinMatrixNorm D).toReal =
      Finset.univ.sup' Finset.univ_nonempty (rowWassersteinNorm D) := by
  rw [wassersteinMatrixNorm_of_row_sum hrow, ENNReal.toReal_ofReal]
  obtain ⟨i⟩ := ‹Nonempty SBar›
  exact (rowWassersteinNorm_nonneg D i).trans
    (Finset.le_sup' (rowWassersteinNorm D) (Finset.mem_univ i))

/-- Each row norm `rowWassersteinNorm D i` is bounded above by `(wassersteinMatrixNorm D).toReal`
when every row of `D` sums to `0`. -/
theorem rowWassersteinNorm_le_wassersteinMatrixNorm_toReal {SBar S : Type*} [Fintype SBar]
    [Nonempty SBar] [Fintype S] [Nonempty S] [PseudoMetricSpace S] {D : Matrix SBar S ℝ}
    (hrow : ∀ i, ∑ j, D i j = 0) (i : SBar) :
    rowWassersteinNorm D i ≤ (wassersteinMatrixNorm D).toReal := by
  rw [wassersteinMatrixNorm_toReal_of_row_sum hrow]
  exact Finset.le_sup' (rowWassersteinNorm D) (Finset.mem_univ i)

@[simp, grind =]
theorem wassersteinMatrixNorm_zero {SBar S : Type*} [Fintype SBar] [Nonempty SBar] [Fintype S]
    [Nonempty S] [PseudoMetricSpace S] :
    wassersteinMatrixNorm (0 : Matrix SBar S ℝ) = 0 := by
  have hrow : ∀ i : SBar, ∑ j : S, (0 : Matrix SBar S ℝ) i j = 0 := fun _ ↦ by simp
  rw [wassersteinMatrixNorm_of_row_sum hrow]
  simp [rowWassersteinNorm_zero]

/-- Scalar homogeneity of `wassersteinMatrixNorm`:
`wassersteinMatrixNorm (c • D) = ENNReal.ofReal |c| * wassersteinMatrixNorm D`. -/
theorem wassersteinMatrixNorm_smul {SBar S : Type*} [Fintype SBar] [Nonempty SBar] [Fintype S]
    [Nonempty S] [PseudoMetricSpace S] (c : ℝ) (D : Matrix SBar S ℝ) :
    wassersteinMatrixNorm (c • D) = ENNReal.ofReal |c| * wassersteinMatrixNorm D := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hrow : ∀ i, ∑ j, D i j = 0
    · have hrow' : ∀ i, ∑ j, (c • D) i j = 0 := fun i ↦ by
        simp [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hrow i]
      rw [wassersteinMatrixNorm_of_row_sum hrow', wassersteinMatrixNorm_of_row_sum hrow]
      have hsup : Finset.univ.sup' Finset.univ_nonempty (rowWassersteinNorm (c • D)) =
          |c| * Finset.univ.sup' Finset.univ_nonempty (rowWassersteinNorm D) := by
        obtain ⟨i₀⟩ := ‹Nonempty SBar›
        have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (rowWassersteinNorm D) :=
          (rowWassersteinNorm_nonneg D i₀).trans
            (Finset.le_sup' (rowWassersteinNorm D) (Finset.mem_univ i₀))
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le _ _ fun i _ ↦ ?_
          rw [rowWassersteinNorm_smul c (hrow i)]
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (rowWassersteinNorm D) (Finset.mem_univ i)) (abs_nonneg c)
        · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (rowWassersteinNorm D)
          rw [hi, ← rowWassersteinNorm_smul c (hrow i)]
          exact Finset.le_sup' (rowWassersteinNorm (c • D)) (Finset.mem_univ i)
      rw [hsup, ENNReal.ofReal_mul (abs_nonneg c)]
    · have hnot : ¬ ∀ i, ∑ j, (c • D) i j = 0 := fun h ↦ hrow fun i ↦ by
        have hi := h i
        simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_eq_zero, hc,
          false_or] at hi
        exact hi
      rw [wassersteinMatrixNorm_eq_top_of_not_row_sum hnot,
        wassersteinMatrixNorm_eq_top_of_not_row_sum hrow,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (abs_pos.mpr hc)).ne']

/-- Subadditivity of `wassersteinMatrixNorm`. -/
theorem wassersteinMatrixNorm_add_le {SBar S : Type*} [Fintype SBar] [Nonempty SBar] [Fintype S]
    [Nonempty S] [PseudoMetricSpace S] (D₁ D₂ : Matrix SBar S ℝ) :
    wassersteinMatrixNorm (D₁ + D₂) ≤ wassersteinMatrixNorm D₁ + wassersteinMatrixNorm D₂ := by
  by_cases h1 : ∀ i, ∑ j, D₁ i j = 0
  · by_cases h2 : ∀ i, ∑ j, D₂ i j = 0
    · have h12 : ∀ i, ∑ j, (D₁ + D₂) i j = 0 := fun i ↦ by
        simp [Matrix.add_apply, Finset.sum_add_distrib, h1 i, h2 i]
      rw [wassersteinMatrixNorm_of_row_sum h12, wassersteinMatrixNorm_of_row_sum h1,
        wassersteinMatrixNorm_of_row_sum h2]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
      refine Finset.sup'_le _ _ fun i _ ↦ (rowWassersteinNorm_add_le D₁ D₂ i).trans ?_
      exact add_le_add (Finset.le_sup' (rowWassersteinNorm D₁) (Finset.mem_univ i))
        (Finset.le_sup' (rowWassersteinNorm D₂) (Finset.mem_univ i))
    · rw [wassersteinMatrixNorm_eq_top_of_not_row_sum h2, add_top]; exact le_top
  · rw [wassersteinMatrixNorm_eq_top_of_not_row_sum h1, top_add]; exact le_top

/-- On the space of zero-row-sum matrices over a metric space `S`, `wassersteinMatrixNorm D = 0` if
and only if `D = 0`. -/
theorem wassersteinMatrixNorm_eq_zero_iff {SBar S : Type*} [Fintype SBar] [Nonempty SBar]
    [Fintype S] [Nonempty S] [MetricSpace S] {D : Matrix SBar S ℝ} (hrow : ∀ i, ∑ j, D i j = 0) :
    wassersteinMatrixNorm D = 0 ↔ D = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ wassersteinMatrixNorm_zero⟩
  rw [wassersteinMatrixNorm_of_row_sum hrow] at h
  have hsup0 : Finset.univ.sup' Finset.univ_nonempty (rowWassersteinNorm D) = 0 := by
    have hle := ENNReal.ofReal_eq_zero.mp h
    obtain ⟨i⟩ := ‹Nonempty SBar›
    exact le_antisymm hle ((rowWassersteinNorm_nonneg D i).trans
      (Finset.le_sup' (rowWassersteinNorm D) (Finset.mem_univ i)))
  ext i j
  have hi0 : rowWassersteinNorm D i = 0 :=
    le_antisymm ((Finset.le_sup' (rowWassersteinNorm D) (Finset.mem_univ i)).trans_eq hsup0)
      (rowWassersteinNorm_nonneg D i)
  rw [rowWassersteinNorm_eq_wassersteinVec_posPart_negPart (hrow i)] at hi0
  have hsub : (D i)⁺ - (D i)⁻ = D i := posPart_sub_negPart (D i)
  have hmass : ∑ k, (D i)⁺ k = ∑ k, (D i)⁻ k := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl fun k _ ↦ congr_fun hsub k).trans (hrow i)
  have heq := (wassersteinVec_eq_zero_iff (p := (D i)⁺) (q := (D i)⁻)
    (fun k ↦ posPart_nonneg (D i k)) (fun k ↦ negPart_nonneg (D i k)) hmass).mp hi0
  have hij := congr_fun heq j
  rw [← hsub, Pi.sub_apply, hij, sub_self, Matrix.zero_apply]

/-- Row-sum $L_\infty$ matrix norm `‖D‖_∞ = max_i ∑_j |D i j|`. -/
noncomputable def linftyMatrixNorm {SBar S : Type*} [Fintype SBar] [Nonempty SBar] [Fintype S]
    (D : Matrix SBar S ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j, |D i j|

theorem linftyMatrixNorm_def {SBar S : Type*} [Fintype SBar] [Nonempty SBar] [Fintype S]
    (D : Matrix SBar S ℝ) :
    linftyMatrixNorm D = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j, |D i j| :=
  rfl

/-- `linftyMatrixNorm D` is nonnegative. -/
theorem linftyMatrixNorm_nonneg {SBar S : Type*} [Fintype SBar] [Nonempty SBar] [Fintype S]
    (D : Matrix SBar S ℝ) : 0 ≤ linftyMatrixNorm D := by
  obtain ⟨i⟩ := ‹Nonempty SBar›
  exact (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
    (Finset.le_sup' (fun k ↦ ∑ j, |D k j|) (Finset.mem_univ i))

/-- Each row $\ell^1$ sum is bounded above by `linftyMatrixNorm D`. -/
theorem sum_abs_row_le_linftyMatrixNorm {SBar S : Type*} [Fintype SBar] [Nonempty SBar]
    [Fintype S] (D : Matrix SBar S ℝ) (i : SBar) : ∑ j, |D i j| ≤ linftyMatrixNorm D :=
  Finset.le_sup' (fun k ↦ ∑ j, |D k j|) (Finset.mem_univ i)

/-- Under the discrete metric, for any zero-row-sum matrix `D`,
`(wassersteinMatrixNorm D).toReal = (1 / 2 : ℝ) * linftyMatrixNorm D`. -/
theorem wassersteinMatrixNorm_toReal_eq_half_linftyMatrixNorm_of_discrete {SBar S : Type*}
    [Fintype SBar] [Nonempty SBar] [Fintype S] [Nonempty S] [PseudoMetricSpace S]
    (hdisc : ∀ ⦃r s : S⦄, r ≠ s → dist r s = 1) {D : Matrix SBar S ℝ}
    (hrow : ∀ i, ∑ j, D i j = 0) :
    (wassersteinMatrixNorm D).toReal = (1 / 2 : ℝ) * linftyMatrixNorm D := by
  rw [wassersteinMatrixNorm_toReal_of_row_sum hrow, linftyMatrixNorm_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [rowWassersteinNorm_eq_half_sum_abs_of_discrete hdisc (hrow i)]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun k ↦ ∑ j, |D k j|) (Finset.mem_univ i)) (by norm_num)
  · obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ ∑ j, |D k j|)
    rw [hi, ← rowWassersteinNorm_eq_half_sum_abs_of_discrete hdisc (hrow i)]
    exact Finset.le_sup' (rowWassersteinNorm D) (Finset.mem_univ i)

end WassersteinNorms

end Papers.arxiv_2512_16634
