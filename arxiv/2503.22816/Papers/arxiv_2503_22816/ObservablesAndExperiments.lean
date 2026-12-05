/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Lexing Ying, "Solving the
   Fokker–Planck Equation of Discretized Dean–Kawasaki Models with Functional Hierarchical
   Tensor", arXiv:2503.22816, https://arxiv.org/abs/2503.22816, DOI:
   https://doi.org/10.1137/25m1746318. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.CenteredLogRatio
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.Statistics.Dependence.Correlation

/-!
# Physical Observables, Accuracy Metrics, and Table 1 Divisibility Check

This module formalizes the physical observables, prediction accuracy metrics, and the Table 1
time-step divisibility counterexample from Tang and Ying, *Solving the Fokker–Planck Equation of
Discretized Dean–Kawasaki Models with Functional Hierarchical Tensor*
(`main.tex`, Sections 3.3 and 4, and
`supplemental_material.tex`):

1. **Shannon entropy observable on the open simplex**:
   `uniformOpenSimplex` and `shannonObservable`, reusing
   `InformationTheory.finiteShannonEntropy` and `Convexity.openSimplex`, with exact bridges to
   `InformationTheory.pmfShannonEntropyReal` and `InformationTheory.pmfShannonEntropy`, sharp
   strict positivity and uniform-maximum characterizations, continuity on `Convexity.openSimplex`,
   and the exact uniform evaluation `6 * Real.log 2` at dimension `d = 64`.
2. **2-Rényi entropy observable on the open simplex**:
   `renyiTwoObservable`, with exact bridge to `InformationTheory.pmfRenyiEntropy 2`,
   sharp nonnegativity, strict positivity, and uniform-maximum characterizations, Rényi–Shannon
   monotonicity `renyiTwoObservable π ≤ shannonObservable π`, and continuity on
   `Convexity.openSimplex`.
3. **Site-wise correlation matrix and 2D two-point correlation function**:
   `siteCorrelationMatrix` and `twoPointCorr2D` built on
   `ProbabilityTheory.pearsonCorr`, establishing symmetry, `[-1, 1]` entrywise bounds, diagonal
   characterizations, unconditional positive semidefiniteness under coordinate `L²` integrability,
   positive-scaling invariance (identifying cell-average and cell-mass correlations), automatic
   square-integrability for simplex-supported laws, and the `8 × 8` 2D reference site
   `refSite2D8`.
4. **Domain-guarded accuracy metrics**:
   Mean relative prediction error `mrpe` (with positive-denominator guards `0 < ∑ |trueVal b|`)
   and square-matrix correlation error metrics `matrixMaxErr` and `matrixMeanErr` (with
   `[Nonempty ι]` guards and the sandwich `matrixMeanErr ≤ matrixMaxErr ≤ d² * matrixMeanErr`).
5. **Source erratum counterexample**:
   `not_exists_int_exp2D_steps_pot`, disproving `∃ K : ℤ, (K : ℝ) = 1 / (3 / 10000)` for the
   Table 1 2D potential time step (`T = 1`, `δt = 0.0003`).
6. **Nontrivial concrete witnesses** on `Fin 4`, `Fin 2`, and `(Bool, fairBoolMeasure)`.

## Main declarations

- `uniformOpenSimplex`, `shannonObservable`,
  `shannonObservable_eq_pmfShannonEntropyReal`,
  `shannonObservable_pos_iff`, `shannonObservable_le_log_card`,
  `shannonObservable_eq_log_card_iff`, `continuous_shannonObservable`,
  `shannonObservable_uniform_fin_64`.
- `renyiTwoObservable`, `ofReal_renyiTwoObservable_eq_pmfRenyiEntropy`,
  `renyiTwoObservable_eq_toReal_pmfRenyiEntropy`,
  `renyiTwoObservable_pos_iff`, `renyiTwoObservable_le_log_card`,
  `renyiTwoObservable_eq_log_card_iff`,
  `renyiTwoObservable_le_shannonObservable`,
  `continuous_renyiTwoObservable`.
- `siteCorrelationMatrix`, `isSymm_siteCorrelationMatrix`,
  `siteCorrelationMatrix_apply_mem_Icc`,
  `siteCorrelationMatrix_diag_of_pos`,
  `posSemidef_siteCorrelationMatrix`, `siteCorrelationMatrix_map_smul`,
  `posSemidef_siteCorrelationMatrix_of_ae_mem_openSimplex`,
  `twoPointCorr2D`, `refSite2D8`.
- `mrpe`, `mrpe_nonneg`, `mrpe_eq_zero_iff`, `mrpe_const_mul`, `mrpe_triangle`,
  `mrpe_le_sup_div_of_abs_ge`.
- `matrixMaxErr`, `matrixMeanErr`, `matrixMaxErr_eq_zero_iff`, `matrixMeanErr_eq_zero_iff`,
  `matrixMeanErr_le_matrixMaxErr`, `matrixMaxErr_le_sq_card_mul_matrixMeanErr`.
- `not_exists_int_exp2D_steps_pot`.

## Source correspondence

Read against `main.tex` and
`supplemental_material.tex`:

- `\label{sec: interpolation}` (L542–546) and `\label{sec: 1D numerical experiment}` (L710–726):
  `shannonObservable`, `renyiTwoObservable`, `shannonObservable_uniform_fin_64`.
- `\label{sec: 1D numerical experiment}` (L728–733) and `\label{sec: 2D numerical experiment}`
  (L770–774): `siteCorrelationMatrix`, `posSemidef_siteCorrelationMatrix`,
  `twoPointCorr2D`, `refSite2D8`.
- `\label{sec: protocol}` (L680–684): `mrpe`.
- `\label{tab:parameters}` (L662–678) and `\label{sec: 1D discretization}` (L191):
  `not_exists_int_exp2D_steps_pot`.
- `\label{sec:sensitivity}` in `supplemental_material.tex` (L37–46):
  `matrixMaxErr`, `matrixMeanErr`, `matrixMeanErr_le_matrixMaxErr`,
  `matrixMaxErr_le_sq_card_mul_matrixMeanErr`.

## Formalization Notes

One time-step divisibility discrepancy between Section 2.1 (line 191) and Table 1 (line 674) of
`main.tex` (`arXiv:2503.22816`) is verified formally:

1. Line 191 assumes that the fixed time step `δt` is an integer fraction of the terminal time `T`
   with `K = T / δt ∈ ℤ`, and line 320 applies the same temporal discretization to 2D. While the
   1D zero-potential (`1 / 0.005 = 200`), 1D potential (`1 / 0.0002 = 5000`), and 2D zero-potential
   (`1 / 0.001 = 1000`) configurations satisfy this assumption, Table 1 line 674 lists `T = 1` and
   `δt = 0.0003` for the 2D potential configuration, where `1 / 0.0003 = 10000 / 3` is not an
   integer (`not_exists_int_exp2D_steps_pot`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2503_22816

open MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators ENNReal Matrix ProbabilityTheory Topology

/-! ### 1. Uniform Simplex Point and Shannon Entropy Observable -/

section ShannonObservable

/-- The uniform probability vector `(1 / |ι|, ..., 1 / |ι|)` as a point of
`Convexity.openSimplex ι`. -/
noncomputable def uniformOpenSimplex (ι : Type*) [Fintype ι] [Nonempty ι] :
    Convexity.openSimplex ι :=
  ⟨fun _ ↦ (Fintype.card ι : ℝ)⁻¹, Convexity.uniform_mem_openSimplex⟩

/-- Definitional unfolding of `uniformOpenSimplex`. -/
lemma uniformOpenSimplex_def (ι : Type*) [Fintype ι] [Nonempty ι] :
    uniformOpenSimplex ι = ⟨fun _ ↦ (Fintype.card ι : ℝ)⁻¹, Convexity.uniform_mem_openSimplex⟩ :=
  rfl

variable {ι : Type*} [Fintype ι]

/-- Coordinate evaluation of `uniformOpenSimplex`. -/
@[simp, grind =]
lemma uniformOpenSimplex_apply [Nonempty ι] (i : ι) :
    (uniformOpenSimplex ι).1 i = (Fintype.card ι : ℝ)⁻¹ :=
  rfl

/-- Every point of `Convexity.openSimplex ι` defines a finite probability distribution
(`ProbabilityTheory.IsProbDist`). -/
theorem isProbDist_openSimplex (π : Convexity.openSimplex ι) :
    ProbabilityTheory.IsProbDist π.1 :=
  (Convexity.openSimplex_iff_isProbDist_pos.mp π.2).1

/-- Shannon entropy observable $M_{\mathrm{Sh}}(\pi) = -\sum_{j} \pi_j \log \pi_j$ on the open
probability simplex `Convexity.openSimplex ι`, defined via
`InformationTheory.finiteShannonEntropy`. -/
noncomputable def shannonObservable (π : Convexity.openSimplex ι) : ℝ :=
  InformationTheory.finiteShannonEntropy π.1

/-- Definitional unfolding of `shannonObservable`. -/
lemma shannonObservable_def (π : Convexity.openSimplex ι) :
    shannonObservable π = InformationTheory.finiteShannonEntropy π.1 :=
  rfl

/-- Representation of `shannonObservable` as $-\sum_{i} \pi_i \log \pi_i$. -/
theorem shannonObservable_eq_neg_sum_mul_log (π : Convexity.openSimplex ι) :
    shannonObservable π = -∑ i : ι, π.1 i * Real.log (π.1 i) :=
  InformationTheory.finiteShannonEntropy_def π.1

/-- Representation of `shannonObservable` as a sum of `Real.negMulLog`. -/
theorem shannonObservable_eq_sum_negMulLog (π : Convexity.openSimplex ι) :
    shannonObservable π = ∑ i : ι, Real.negMulLog (π.1 i) :=
  InformationTheory.finiteShannonEntropy_eq_sum_negMulLog π.1

/-- Exact bridge from `shannonObservable` to
`InformationTheory.pmfShannonEntropyReal`. -/
theorem shannonObservable_eq_pmfShannonEntropyReal (π : Convexity.openSimplex ι) :
    shannonObservable π =
      InformationTheory.pmfShannonEntropyReal (isProbDist_openSimplex π).toPMF :=
  (isProbDist_openSimplex π).finiteShannonEntropy_eq_pmfShannonEntropyReal

/-- Exact bridge from `shannonObservable` to extended-real
`InformationTheory.pmfShannonEntropy`. -/
theorem ofReal_shannonObservable_eq_pmfShannonEntropy (π : Convexity.openSimplex ι) :
    ENNReal.ofReal (shannonObservable π) =
      InformationTheory.pmfShannonEntropy (isProbDist_openSimplex π).toPMF := by
  rw [shannonObservable_eq_pmfShannonEntropyReal,
    InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]

/-- Real-part bridge from `InformationTheory.pmfShannonEntropy` back to
`shannonObservable`. -/
theorem shannonObservable_eq_toReal_pmfShannonEntropy (π : Convexity.openSimplex ι) :
    shannonObservable π =
      (InformationTheory.pmfShannonEntropy (isProbDist_openSimplex π).toPMF).toReal := by
  rw [shannonObservable_eq_pmfShannonEntropyReal, InformationTheory.toReal_pmfShannonEntropy]

/-- The Shannon entropy observable is nonnegative on `Convexity.openSimplex ι`. -/
theorem shannonObservable_nonneg (π : Convexity.openSimplex ι) : 0 ≤ shannonObservable π :=
  InformationTheory.finiteShannonEntropy_nonneg (isProbDist_openSimplex π)

/-- On an open simplex with at least two coordinates, `shannonObservable` is strictly
positive everywhere. -/
theorem shannonObservable_pos (hcard : 2 ≤ Fintype.card ι) (π : Convexity.openSimplex ι) :
    0 < shannonObservable π := by
  have _ : Nonempty ι := Convexity.nonempty_of_mem_openSimplex π.2
  rw [shannonObservable_eq_sum_negMulLog]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  have hpos : 0 < π.1 i := (Convexity.mem_openSimplex_iff.mp π.2).1 i
  have hlt1 : π.1 i < 1 := Convexity.apply_lt_one_of_mem_openSimplex hcard π.2 i
  rw [Real.negMulLog]
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hpos) (Real.log_neg hpos hlt1)

/-- Strict positivity of `shannonObservable` holds if and only if
`2 ≤ Fintype.card ι`. -/
theorem shannonObservable_pos_iff (π : Convexity.openSimplex ι) :
    0 < shannonObservable π ↔ 2 ≤ Fintype.card ι := by
  refine ⟨fun hpos ↦ ?_, fun hcard ↦ shannonObservable_pos hcard π⟩
  have _ : Nonempty ι := Convexity.nonempty_of_mem_openSimplex π.2
  by_contra hlt
  have hcard1 : Fintype.card ι = 1 := by
    have := Fintype.card_pos (α := ι)
    omega
  have hle : shannonObservable π ≤ Real.log (Fintype.card ι) :=
    InformationTheory.finiteShannonEntropy_le_log_card (isProbDist_openSimplex π)
  rw [hcard1, Nat.cast_one, Real.log_one] at hle
  linarith

/-- Uniform upper bound: `shannonObservable π ≤ Real.log (Fintype.card ι)` on
`Convexity.openSimplex ι`. -/
theorem shannonObservable_le_log_card (π : Convexity.openSimplex ι) :
    shannonObservable π ≤ Real.log (Fintype.card ι) :=
  InformationTheory.finiteShannonEntropy_le_log_card (isProbDist_openSimplex π)

/-- Equality characterization: `shannonObservable π = Real.log (Fintype.card ι)` if and only if
`π` is the uniform distribution `uniformOpenSimplex ι`. -/
theorem shannonObservable_eq_log_card_iff [Nonempty ι] (π : Convexity.openSimplex ι) :
    shannonObservable π = Real.log (Fintype.card ι) ↔ π = uniformOpenSimplex ι := by
  rw [shannonObservable_def,
    InformationTheory.finiteShannonEntropy_eq_log_card_iff (isProbDist_openSimplex π),
    Subtype.ext_iff, funext_iff]
  rfl

/-- The uniform distribution on a nonempty finite type attains Shannon entropy
`Real.log (Fintype.card ι)`. -/
@[simp, grind =]
theorem shannonObservable_uniform [Nonempty ι] :
    shannonObservable (uniformOpenSimplex ι) = Real.log (Fintype.card ι) :=
  (shannonObservable_eq_log_card_iff (uniformOpenSimplex ι)).mpr rfl

/-- `shannonObservable` is continuous on `Convexity.openSimplex ι`. -/
theorem continuous_shannonObservable : Continuous (shannonObservable (ι := ι)) := by
  have heq : (shannonObservable (ι := ι)) = fun π ↦ ∑ i : ι, Real.negMulLog (π.1 i) :=
    funext shannonObservable_eq_sum_negMulLog
  rw [heq]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    Real.continuous_negMulLog.comp ((continuous_apply i).comp continuous_subtype_val)

/-- At dimension `d = 64 = 2 ^ 6`, the uniform-state Shannon entropy equals `6 * Real.log 2`. -/
theorem shannonObservable_uniform_fin_64 :
    shannonObservable (uniformOpenSimplex (Fin 64)) = 6 * Real.log 2 := by
  rw [shannonObservable_uniform, Fintype.card_fin, Nat.cast_ofNat,
    show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]
  norm_num

end ShannonObservable

/-! ### 2. 2-Rényi Entropy Observable -/

section RenyiTwoObservable

variable {ι : Type*} [Fintype ι]

/-- The 2-Rényi (collision) entropy observable $M_{R_2}(\pi) = -\log\bigl(\sum_j \pi_j^2\bigr)$ on
the open probability simplex `Convexity.openSimplex ι`. -/
noncomputable def renyiTwoObservable (π : Convexity.openSimplex ι) : ℝ :=
  -Real.log (∑ i : ι, (π.1 i) ^ 2)

/-- Definitional unfolding of `renyiTwoObservable`. -/
lemma renyiTwoObservable_def (π : Convexity.openSimplex ι) :
    renyiTwoObservable π = -Real.log (∑ i : ι, (π.1 i) ^ 2) :=
  rfl

/-- The sum of squared coordinates of any point in `Convexity.openSimplex ι` is strictly
positive. -/
theorem sum_sq_pos_of_mem_openSimplex (π : Convexity.openSimplex ι) :
    0 < ∑ i : ι, (π.1 i) ^ 2 := by
  have _ : Nonempty ι := Convexity.nonempty_of_mem_openSimplex π.2
  exact Finset.sum_pos (fun i _ ↦ sq_pos_of_pos ((Convexity.mem_openSimplex_iff.mp π.2).1 i))
    Finset.univ_nonempty

/-- The sum of squared coordinates of any point in `Convexity.openSimplex ι` is at most `1`. -/
theorem sum_sq_le_one_of_mem_openSimplex (π : Convexity.openSimplex ι) :
    ∑ i : ι, (π.1 i) ^ 2 ≤ 1 := by
  have hsum := (Convexity.mem_openSimplex_iff.mp π.2).2
  calc
    ∑ i : ι, (π.1 i) ^ 2 ≤ ∑ i : ι, π.1 i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hpos : 0 < π.1 i := (Convexity.mem_openSimplex_iff.mp π.2).1 i
      have hle1 : π.1 i ≤ 1 := Convexity.apply_le_one_of_mem_openSimplex π.2 i
      nlinarith
    _ = 1 := hsum

/-- Variance-expansion identity on the simplex:
$\sum_i (\pi_i - |\iota|^{-1})^2 = \sum_i \pi_i^2 - |\iota|^{-1}$. -/
theorem sum_sq_sub_inv_card_eq [Nonempty ι] (π : Convexity.openSimplex ι) :
    ∑ i : ι, (π.1 i - (Fintype.card ι : ℝ)⁻¹) ^ 2 =
      (∑ i : ι, (π.1 i) ^ 2) - (Fintype.card ι : ℝ)⁻¹ := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ i : ι, π.1 i = 1 := (Convexity.mem_openSimplex_iff.mp π.2).2
  have hexp : ∀ i : ι, (π.1 i - (Fintype.card ι : ℝ)⁻¹) ^ 2 =
      (π.1 i) ^ 2 - 2 * (Fintype.card ι : ℝ)⁻¹ * π.1 i + ((Fintype.card ι : ℝ)⁻¹) ^ 2 := by
    intro i; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]
  ring

/-- Cauchy–Schwarz lower bound: $|\iota|^{-1} \le \sum_i \pi_i^2$ on `Convexity.openSimplex ι`. -/
theorem inv_card_le_sum_sq_of_mem_openSimplex [Nonempty ι] (π : Convexity.openSimplex ι) :
    (Fintype.card ι : ℝ)⁻¹ ≤ ∑ i : ι, (π.1 i) ^ 2 := by
  have hnn : 0 ≤ ∑ i : ι, (π.1 i - (Fintype.card ι : ℝ)⁻¹) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [sum_sq_sub_inv_card_eq π]

/-- `renyiTwoObservable` is nonnegative on `Convexity.openSimplex ι`. -/
theorem renyiTwoObservable_nonneg (π : Convexity.openSimplex ι) :
    0 ≤ renyiTwoObservable π := by
  rw [renyiTwoObservable_def, neg_nonneg]
  exact Real.log_nonpos (sum_sq_pos_of_mem_openSimplex π).le (sum_sq_le_one_of_mem_openSimplex π)

/-- Exact bridge from `renyiTwoObservable` to extended-real
`InformationTheory.pmfRenyiEntropy 2`. -/
theorem ofReal_renyiTwoObservable_eq_pmfRenyiEntropy (π : Convexity.openSimplex ι) :
    ENNReal.ofReal (renyiTwoObservable π) =
      InformationTheory.pmfRenyiEntropy 2 (isProbDist_openSimplex π).toPMF := by
  rw [InformationTheory.pmfRenyiEntropy_fintype (by norm_num) (by norm_num) (by simp),
    renyiTwoObservable_def]
  congr 1
  have hsum : ∑ i : ι, ((isProbDist_openSimplex π).toPMF i).toReal ^ (2 : ℝ≥0∞).toReal =
      ∑ i : ι, (π.1 i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(isProbDist_openSimplex π).toReal_toPMF_apply i,
      show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, Real.rpow_two]
  rw [hsum, show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num]
  norm_num

/-- Real-part bridge from `InformationTheory.pmfRenyiEntropy 2` to
`renyiTwoObservable`. -/
theorem renyiTwoObservable_eq_toReal_pmfRenyiEntropy (π : Convexity.openSimplex ι) :
    renyiTwoObservable π =
      (InformationTheory.pmfRenyiEntropy 2 (isProbDist_openSimplex π).toPMF).toReal := by
  rw [← ofReal_renyiTwoObservable_eq_pmfRenyiEntropy,
    ENNReal.toReal_ofReal (renyiTwoObservable_nonneg π)]

/-- On an open simplex with at least two coordinates, `renyiTwoObservable` is strictly
positive everywhere. -/
theorem renyiTwoObservable_pos (hcard : 2 ≤ Fintype.card ι) (π : Convexity.openSimplex ι) :
    0 < renyiTwoObservable π := by
  have _ : Nonempty ι := Convexity.nonempty_of_mem_openSimplex π.2
  rw [renyiTwoObservable_def, neg_pos]
  refine Real.log_neg (sum_sq_pos_of_mem_openSimplex π) ?_
  have hsum := (Convexity.mem_openSimplex_iff.mp π.2).2
  calc
    ∑ i : ι, (π.1 i) ^ 2 < ∑ i : ι, π.1 i := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
      have hpos : 0 < π.1 i := (Convexity.mem_openSimplex_iff.mp π.2).1 i
      have hlt1 : π.1 i < 1 := Convexity.apply_lt_one_of_mem_openSimplex hcard π.2 i
      nlinarith
    _ = 1 := hsum

/-- Uniform upper bound: `renyiTwoObservable π ≤ Real.log (Fintype.card ι)`. -/
theorem renyiTwoObservable_le_log_card (π : Convexity.openSimplex ι) :
    renyiTwoObservable π ≤ Real.log (Fintype.card ι) := by
  have _ : Nonempty ι := Convexity.nonempty_of_mem_openSimplex π.2
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [renyiTwoObservable_def, ← Real.log_inv]
  have hlog : Real.log (Fintype.card ι : ℝ)⁻¹ ≤ Real.log (∑ i : ι, (π.1 i) ^ 2) :=
    Real.log_le_log (inv_pos.mpr hcard) (inv_card_le_sum_sq_of_mem_openSimplex π)
  rw [Real.log_inv] at hlog ⊢
  linarith

/-- Strict positivity of `renyiTwoObservable` holds if and only if
`2 ≤ Fintype.card ι`. -/
theorem renyiTwoObservable_pos_iff (π : Convexity.openSimplex ι) :
    0 < renyiTwoObservable π ↔ 2 ≤ Fintype.card ι := by
  refine ⟨fun hpos ↦ ?_, fun hcard ↦ renyiTwoObservable_pos hcard π⟩
  have _ : Nonempty ι := Convexity.nonempty_of_mem_openSimplex π.2
  by_contra hlt
  have hcard1 : Fintype.card ι = 1 := by
    have := Fintype.card_pos (α := ι)
    omega
  have hle := renyiTwoObservable_le_log_card π
  rw [hcard1, Nat.cast_one, Real.log_one] at hle
  linarith

/-- Equality characterization: `renyiTwoObservable π = Real.log (Fintype.card ι)` if and only if
`π` is the uniform distribution `uniformOpenSimplex ι`. -/
theorem renyiTwoObservable_eq_log_card_iff [Nonempty ι] (π : Convexity.openSimplex ι) :
    renyiTwoObservable π = Real.log (Fintype.card ι) ↔ π = uniformOpenSimplex ι := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [renyiTwoObservable_def, neg_eq_iff_eq_neg, ← Real.log_inv,
    Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr (sum_sq_pos_of_mem_openSimplex π))
      (Set.mem_Ioi.mpr (inv_pos.mpr hcard))]
  have hzero : (∑ i : ι, (π.1 i) ^ 2) = (Fintype.card ι : ℝ)⁻¹ ↔
      ∑ i : ι, (π.1 i - (Fintype.card ι : ℝ)⁻¹) ^ 2 = 0 := by
    rw [sum_sq_sub_inv_card_eq π, sub_eq_zero]
  rw [hzero, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _, Subtype.ext_iff, funext_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    rw [sq_eq_zero_iff, sub_eq_zero] at hi
    exact hi
  · rw [h i, uniformOpenSimplex_apply, sub_self, zero_pow (by norm_num)]

/-- The uniform distribution on a nonempty finite type attains 2-Rényi entropy
`Real.log (Fintype.card ι)`. -/
@[simp, grind =]
theorem renyiTwoObservable_uniform [Nonempty ι] :
    renyiTwoObservable (uniformOpenSimplex ι) = Real.log (Fintype.card ι) :=
  (renyiTwoObservable_eq_log_card_iff (uniformOpenSimplex ι)).mpr rfl

/-- Monotonicity of Rényi entropy ($H_2 \le H_1$): `renyiTwoObservable π ≤ shannonObservable π`
for every `π ∈ Convexity.openSimplex ι`. -/
theorem renyiTwoObservable_le_shannonObservable (π : Convexity.openSimplex ι) :
    renyiTwoObservable π ≤ shannonObservable π := by
  have hanti : InformationTheory.pmfRenyiEntropy 2 (isProbDist_openSimplex π).toPMF ≤
      InformationTheory.pmfRenyiEntropy 1 (isProbDist_openSimplex π).toPMF :=
    InformationTheory.pmfRenyiEntropy_anti (isProbDist_openSimplex π).toPMF (by norm_num)
  rw [InformationTheory.pmfRenyiEntropy_one, ← ofReal_renyiTwoObservable_eq_pmfRenyiEntropy,
    ← ofReal_shannonObservable_eq_pmfShannonEntropy] at hanti
  exact (ENNReal.ofReal_le_ofReal_iff (shannonObservable_nonneg π)).mp hanti

/-- `renyiTwoObservable` is continuous on `Convexity.openSimplex ι`. -/
theorem continuous_renyiTwoObservable : Continuous (renyiTwoObservable (ι := ι)) := by
  have heq : (renyiTwoObservable (ι := ι)) = fun π ↦ -Real.log (∑ i : ι, (π.1 i) ^ 2) :=
    funext renyiTwoObservable_def
  rw [heq]
  have hsum : Continuous (fun π : Convexity.openSimplex ι ↦ ∑ i : ι, (π.1 i) ^ 2) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).comp continuous_subtype_val).pow 2
  exact (hsum.log fun π ↦ (sum_sq_pos_of_mem_openSimplex π).ne').neg

end RenyiTwoObservable

/-! ### 3. Site-Wise Correlation Matrix and 2D Two-Point Correlation Function -/

section CorrelationMatrix

variable {ι : Type*}

/-- Site-wise Pearson correlation matrix $R(i, i') = \mathrm{Corr}_{X \sim P}(X_i, X_{i'})$ of a
measure `P` on `ι → ℝ`, built directly on `ProbabilityTheory.pearsonCorr`. -/
noncomputable def siteCorrelationMatrix (P : Measure (ι → ℝ)) : Matrix ι ι ℝ :=
  Matrix.of fun i i' ↦ ProbabilityTheory.pearsonCorr (fun x ↦ x i) (fun x ↦ x i') P

/-- Definitional unfolding of `siteCorrelationMatrix`. -/
lemma siteCorrelationMatrix_def (P : Measure (ι → ℝ)) :
    siteCorrelationMatrix P =
      Matrix.of fun i i' ↦ ProbabilityTheory.pearsonCorr (fun x ↦ x i) (fun x ↦ x i') P :=
  rfl

/-- Entrywise evaluation of `siteCorrelationMatrix`. -/
@[simp, grind =]
lemma siteCorrelationMatrix_apply (P : Measure (ι → ℝ)) (i i' : ι) :
    siteCorrelationMatrix P i i' =
      ProbabilityTheory.pearsonCorr (fun x ↦ x i) (fun x ↦ x i') P :=
  rfl

/-- The site-wise correlation matrix is symmetric. -/
theorem isSymm_siteCorrelationMatrix (P : Measure (ι → ℝ)) :
    (siteCorrelationMatrix P).IsSymm :=
  Matrix.IsSymm.ext_iff.mpr fun _ _ ↦ ProbabilityTheory.pearsonCorr_comm _ _ P

/-- The site-wise correlation matrix is Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_siteCorrelationMatrix (P : Measure (ι → ℝ)) :
    (siteCorrelationMatrix P).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_siteCorrelationMatrix P)

/-- Under a finite measure with square-integrable coordinate projections, every entry of
`siteCorrelationMatrix` has absolute value at most `1`. -/
theorem abs_siteCorrelationMatrix_apply_le_one {P : Measure (ι → ℝ)} [IsFiniteMeasure P]
    (hP : ∀ i : ι, MemLp (fun x : ι → ℝ ↦ x i) 2 P) (i i' : ι) :
    |siteCorrelationMatrix P i i'| ≤ 1 :=
  ProbabilityTheory.abs_pearsonCorr_le_one (hP i) (hP i')

/-- Under a finite measure with square-integrable coordinate projections, every entry of
`siteCorrelationMatrix` lies in `[-1, 1]`. -/
theorem siteCorrelationMatrix_apply_mem_Icc {P : Measure (ι → ℝ)} [IsFiniteMeasure P]
    (hP : ∀ i : ι, MemLp (fun x : ι → ℝ ↦ x i) 2 P) (i i' : ι) :
    siteCorrelationMatrix P i i' ∈ Set.Icc (-1) 1 :=
  ProbabilityTheory.pearsonCorr_mem_Icc (hP i) (hP i')

/-- Diagonal entry equals `1` at any square-integrable site with strictly positive variance. -/
theorem siteCorrelationMatrix_diag_of_pos {P : Measure (ι → ℝ)} {i : ι}
    (hXi : MemLp (fun x : ι → ℝ ↦ x i) 2 P) (hV : 0 < Var[fun x : ι → ℝ ↦ x i; P]) :
    siteCorrelationMatrix P i i = 1 :=
  ProbabilityTheory.pearsonCorr_self hXi hV

/-- Any row indexed by a zero-variance site vanishes identically in
`siteCorrelationMatrix`. -/
theorem siteCorrelationMatrix_apply_eq_zero_of_variance_eq_zero_left {P : Measure (ι → ℝ)}
    {i : ι} (hV : Var[fun x : ι → ℝ ↦ x i; P] = 0) (i' : ι) :
    siteCorrelationMatrix P i i' = 0 := by
  rw [siteCorrelationMatrix_apply, ProbabilityTheory.pearsonCorr_def, hV, Real.sqrt_zero,
    zero_mul, div_zero]

/-- Any column indexed by a zero-variance site vanishes identically in
`siteCorrelationMatrix`. -/
theorem siteCorrelationMatrix_apply_eq_zero_of_variance_eq_zero_right {P : Measure (ι → ℝ)}
    (i : ι) {i' : ι} (hV : Var[fun x : ι → ℝ ↦ x i'; P] = 0) :
    siteCorrelationMatrix P i i' = 0 := by
  rw [siteCorrelationMatrix_apply, ProbabilityTheory.pearsonCorr_def, hV, Real.sqrt_zero,
    mul_zero, div_zero]

/-- Diagonal entry equals `0` at any zero-variance site (matching totalized division in
`ProbabilityTheory.pearsonCorr`). -/
theorem siteCorrelationMatrix_diag_of_variance_eq_zero {P : Measure (ι → ℝ)} {i : ι}
    (hV : Var[fun x : ι → ℝ ↦ x i; P] = 0) :
    siteCorrelationMatrix P i i = 0 :=
  siteCorrelationMatrix_apply_eq_zero_of_variance_eq_zero_left hV i

/-- **Positive semidefiniteness of the site-wise correlation matrix**: for any finite measure `P`
on `ι → ℝ` with finite second moments at all sites, `siteCorrelationMatrix P` is positive
semidefinite, including in the presence of degenerate zero-variance sites. -/
theorem posSemidef_siteCorrelationMatrix [Finite ι] {P : Measure (ι → ℝ)} [IsFiniteMeasure P]
    (hP : ∀ i : ι, MemLp (fun x : ι → ℝ ↦ x i) 2 P) :
    (siteCorrelationMatrix P).PosSemidef := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_siteCorrelationMatrix P)
    fun u ↦ ?_
  let v : ι → ℝ := fun i ↦ Var[fun x : ι → ℝ ↦ x i; P]
  let c : ι → ℝ := fun i ↦ if v i = 0 then 0 else u i / √(v i)
  let Y : ι → (ι → ℝ) → ℝ := fun i x ↦ c i * x i
  have hY : ∀ i : ι, MemLp (Y i) 2 P := fun i ↦ (hP i).const_mul (c i)
  have hvar_eq : Var[∑ i : ι, Y i; P] = star u ⬝ᵥ (siteCorrelationMatrix P *ᵥ u) := by
    rw [variance_sum hY]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show Y i = fun x ↦ c i * x i from rfl, show Y j = fun x ↦ c j * x j from rfl,
      covariance_const_mul_left, covariance_const_mul_right, siteCorrelationMatrix_apply,
      ProbabilityTheory.pearsonCorr_def]
    by_cases hi : v i = 0
    · simp only [c, hi, ↓reduceIte, zero_mul, mul_zero, v, Real.sqrt_zero, div_zero]
    · by_cases hj : v j = 0
      · simp only [c, hj, ↓reduceIte, zero_mul, mul_zero, v, Real.sqrt_zero, div_zero]
      · simp only [c, hi, hj, ↓reduceIte, v]
        ring
  rw [← hvar_eq]
  exact variance_nonneg _ P

/-- Positive-scaling invariance of `siteCorrelationMatrix`: scaling all site values
by a constant `c > 0` (such as passing between cell masses `π` and cell averages `Π = d · π`)
leaves the correlation matrix unchanged. -/
theorem siteCorrelationMatrix_map_smul {P : Measure (ι → ℝ)} [IsProbabilityMeasure P]
    (hP : ∀ i : ι, MemLp (fun x : ι → ℝ ↦ x i) 2 P) {c : ℝ} (hc : 0 < c) :
    siteCorrelationMatrix (P.map (fun x : ι → ℝ ↦ c • x)) = siteCorrelationMatrix P := by
  have hsmul_meas : Measurable (fun x : ι → ℝ ↦ c • x) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply i).const_smul c
  ext i j
  rw [siteCorrelationMatrix_apply, siteCorrelationMatrix_apply, ProbabilityTheory.pearsonCorr_def,
    ProbabilityTheory.pearsonCorr_def]
  have hcov : cov[fun x : ι → ℝ ↦ x i, fun x : ι → ℝ ↦ x j; P.map (fun x ↦ c • x)] =
      cov[fun x : ι → ℝ ↦ c * x i, fun x : ι → ℝ ↦ c * x j; P] :=
    covariance_map (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable hsmul_meas.aemeasurable
  have hvi : Var[fun x : ι → ℝ ↦ x i; P.map (fun x ↦ c • x)] =
      Var[fun x : ι → ℝ ↦ c * x i; P] :=
    variance_map (measurable_pi_apply i).aemeasurable hsmul_meas.aemeasurable
  have hvj : Var[fun x : ι → ℝ ↦ x j; P.map (fun x ↦ c • x)] =
      Var[fun x : ι → ℝ ↦ c * x j; P] :=
    variance_map (measurable_pi_apply j).aemeasurable hsmul_meas.aemeasurable
  rw [hcov, hvi, hvj, ← ProbabilityTheory.pearsonCorr_def]
  have haff := ProbabilityTheory.pearsonCorr_affine_pos (hP i) (hP j) hc hc 0 0
  simpa only [add_zero, ProbabilityTheory.pearsonCorr_def] using haff

/-- Any finite measure supported almost everywhere on `Convexity.openSimplex ι` automatically has
square-integrable coordinate projections. -/
theorem memLp_coord_of_ae_mem_openSimplex [Fintype ι] {P : Measure (ι → ℝ)} [IsFiniteMeasure P]
    (hsupp : ∀ᵐ x ∂P, x ∈ Convexity.openSimplex ι) (i : ι) :
    MemLp (fun x : ι → ℝ ↦ x i) 2 P := by
  refine MemLp.of_bound (measurable_pi_apply i).aestronglyMeasurable 1 ?_
  filter_upwards [hsupp] with x hx
  rw [Real.norm_eq_abs, abs_of_pos ((Convexity.mem_openSimplex_iff.mp hx).1 i)]
  exact Convexity.apply_le_one_of_mem_openSimplex hx i

/-- For any finite measure supported almost everywhere on `Convexity.openSimplex ι`, the
site-wise correlation matrix is automatically positive semidefinite. -/
theorem posSemidef_siteCorrelationMatrix_of_ae_mem_openSimplex [Fintype ι] {P : Measure (ι → ℝ)}
    [IsFiniteMeasure P] (hsupp : ∀ᵐ x ∂P, x ∈ Convexity.openSimplex ι) :
    (siteCorrelationMatrix P).PosSemidef :=
  posSemidef_siteCorrelationMatrix (memLp_coord_of_ae_mem_openSimplex hsupp)

/-- Two-point correlation function $f(i, j) = \mathrm{Corr}(X_{(i, j)}, X_{\mathrm{ref}})$ on an
`m × m` periodic 2D grid relative to reference site `ref`. -/
noncomputable def twoPointCorr2D {m : ℕ} (P : Measure (ZMod m × ZMod m → ℝ))
    (ref : ZMod m × ZMod m) (i j : ZMod m) : ℝ :=
  siteCorrelationMatrix P (i, j) ref

/-- Definitional unfolding of `twoPointCorr2D`. -/
lemma twoPointCorr2D_def {m : ℕ} (P : Measure (ZMod m × ZMod m → ℝ))
    (ref : ZMod m × ZMod m) (i j : ZMod m) :
    twoPointCorr2D P ref i j = siteCorrelationMatrix P (i, j) ref :=
  rfl

/-- Pointwise evaluation of `twoPointCorr2D` via `ProbabilityTheory.pearsonCorr`. -/
@[simp, grind =]
lemma twoPointCorr2D_apply {m : ℕ} (P : Measure (ZMod m × ZMod m → ℝ))
    (ref : ZMod m × ZMod m) (i j : ZMod m) :
    twoPointCorr2D P ref i j =
      ProbabilityTheory.pearsonCorr (fun x ↦ x (i, j)) (fun x ↦ x ref) P :=
  rfl

/-- Every value of `twoPointCorr2D` lies in `[-1, 1]` under finite second moments. -/
theorem twoPointCorr2D_mem_Icc {m : ℕ} {P : Measure (ZMod m × ZMod m → ℝ)} [IsFiniteMeasure P]
    (hP : ∀ p : ZMod m × ZMod m, MemLp (fun x : ZMod m × ZMod m → ℝ ↦ x p) 2 P)
    (ref : ZMod m × ZMod m) (i j : ZMod m) :
    twoPointCorr2D P ref i j ∈ Set.Icc (-1) 1 :=
  siteCorrelationMatrix_apply_mem_Icc hP (i, j) ref

/-- At the reference site itself, `twoPointCorr2D` equals `1` whenever the reference
coordinate is square-integrable with strictly positive variance. -/
theorem twoPointCorr2D_self_of_pos {m : ℕ} {P : Measure (ZMod m × ZMod m → ℝ)}
    {ref : ZMod m × ZMod m} (hX : MemLp (fun x : ZMod m × ZMod m → ℝ ↦ x ref) 2 P)
    (hV : 0 < Var[fun x : ZMod m × ZMod m → ℝ ↦ x ref; P]) :
    twoPointCorr2D P ref ref.1 ref.2 = 1 :=
  siteCorrelationMatrix_diag_of_pos hX hV

/-- Zero-based reference site `(3, 3) : ZMod 8 × ZMod 8`, corresponding to the 1-based reference
site `(4, 4)` in the `8 × 8` two-dimensional experiments. -/
def refSite2D8 : ZMod 8 × ZMod 8 := (3, 3)

/-- Definitional unfolding of `refSite2D8`. -/
lemma refSite2D8_def : refSite2D8 = ((3 : ZMod 8), (3 : ZMod 8)) := rfl

/-- Converting `refSite2D8` to 1-based coordinates yields `(4, 4)`. -/
theorem refSite2D8_oneBased : (refSite2D8.1.val + 1, refSite2D8.2.val + 1) = (4, 4) := by
  decide

end CorrelationMatrix

/-! ### 4. Domain-Guarded Accuracy Metrics: MRPE, Matrix MaxErr, and Matrix MeanErr -/

section ErrorMetrics

section MRPE

variable {β : Type*} [Fintype β]

/-- Mean relative prediction error
$\mathrm{MRPE}(\widehat{y}, y) = (\sum_b |\widehat{y}_b - y_b|) / (\sum_b |y_b|)$
over a finite test set `β`. -/
noncomputable def mrpe (pred trueVal : β → ℝ) : ℝ :=
  (∑ b : β, |pred b - trueVal b|) / (∑ b : β, |trueVal b|)

/-- Definitional unfolding of `mrpe`. -/
lemma mrpe_def (pred trueVal : β → ℝ) :
    mrpe pred trueVal = (∑ b : β, |pred b - trueVal b|) / (∑ b : β, |trueVal b|) :=
  rfl

/-- The $\ell^1$ denominator $\sum_b |f(b)|$ is strictly positive if and only if $f \ne 0$. -/
theorem sum_abs_pos_iff_ne_zero (f : β → ℝ) : 0 < ∑ b : β, |f b| ↔ f ≠ 0 := by
  have hnn : 0 ≤ ∑ b : β, |f b| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [hnn.lt_iff_ne', ne_eq, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp [funext_iff]

/-- Nonnegativity of `mrpe` when the reference $\ell^1$ denominator is strictly positive. -/
theorem mrpe_nonneg {pred trueVal : β → ℝ} (htrue : 0 < ∑ b : β, |trueVal b|) :
    0 ≤ mrpe pred trueVal :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) htrue.le

/-- Vanishing characterization: when the reference $\ell^1$ norm is strictly positive,
`mrpe pred trueVal = 0` if and only if `pred = trueVal`. -/
theorem mrpe_eq_zero_iff {pred trueVal : β → ℝ} (htrue : 0 < ∑ b : β, |trueVal b|) :
    mrpe pred trueVal = 0 ↔ pred = trueVal := by
  rw [mrpe_def, div_eq_zero_iff, or_iff_left htrue.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp [sub_eq_zero, funext_iff]

/-- Joint nonzero scalar rescaling leaves `mrpe` invariant when the denominator is positive. -/
theorem mrpe_const_mul {c : ℝ} (hc : c ≠ 0) {pred trueVal : β → ℝ}
    (htrue : 0 < ∑ b : β, |trueVal b|) :
    mrpe (fun b ↦ c * pred b) (fun b ↦ c * trueVal b) = mrpe pred trueVal := by
  rw [mrpe_def, mrpe_def]
  have hnum : ∑ b : β, |c * pred b - c * trueVal b| = |c| * ∑ b : β, |pred b - trueVal b| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by rw [← mul_sub, abs_mul]
  have hden : ∑ b : β, |c * trueVal b| = |c| * ∑ b : β, |trueVal b| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ abs_mul c (trueVal b)
  rw [hnum, hden, div_eq_div_iff (mul_pos (abs_pos.mpr hc) htrue).ne' htrue.ne']
  ring

/-- Triangle inequality for `mrpe` against a fixed reference vector with positive $\ell^1$ norm. -/
theorem mrpe_triangle (pred₁ pred₂ : β → ℝ) {trueVal : β → ℝ}
    (htrue : 0 < ∑ b : β, |trueVal b|) :
    mrpe pred₁ trueVal ≤
      mrpe pred₂ trueVal + (∑ b : β, |pred₁ b - pred₂ b|) / (∑ b : β, |trueVal b|) := by
  rw [mrpe_def, mrpe_def, ← add_div, div_le_div_iff_of_pos_right htrue, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  calc
    |pred₁ b - trueVal b| = |(pred₁ b - pred₂ b) + (pred₂ b - trueVal b)| := by ring_nf
    _ ≤ |pred₁ b - pred₂ b| + |pred₂ b - trueVal b| := abs_add_le _ _
    _ = |pred₂ b - trueVal b| + |pred₁ b - pred₂ b| := add_comm _ _

/-- Uniform lower-bounded denominator estimate: if `0 < δ ≤ |trueVal b|` for all test points `b`,
then `mrpe pred trueVal` is at most the supremum absolute error divided by `δ`. -/
theorem mrpe_le_sup_div_of_abs_ge [Nonempty β] {δ : ℝ} (hδ : 0 < δ) {trueVal : β → ℝ}
    (hmin : ∀ b : β, δ ≤ |trueVal b|) (pred : β → ℝ) :
    mrpe pred trueVal ≤
      (Finset.sup' Finset.univ Finset.univ_nonempty fun b ↦ |pred b - trueVal b|) / δ := by
  set M := Finset.sup' Finset.univ Finset.univ_nonempty fun b ↦ |pred b - trueVal b|
  have hM : 0 ≤ M := by
    obtain ⟨b₀⟩ := (inferInstance : Nonempty β)
    exact (abs_nonneg _).trans (Finset.le_sup' (f := fun b ↦ |pred b - trueVal b|)
      (Finset.mem_univ b₀))
  have hcard : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have hden : (Fintype.card β : ℝ) * δ ≤ ∑ b : β, |trueVal b| := by
    calc
      (Fintype.card β : ℝ) * δ = ∑ _b : β, δ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b : β, |trueVal b| := Finset.sum_le_sum fun b _ ↦ hmin b
  have hnum : ∑ b : β, |pred b - trueVal b| ≤ (Fintype.card β : ℝ) * M := by
    calc
      ∑ b : β, |pred b - trueVal b| ≤ ∑ _b : β, M :=
        Finset.sum_le_sum fun b _ ↦
          Finset.le_sup' (f := fun b' ↦ |pred b' - trueVal b'|) (Finset.mem_univ b)
      _ = (Fintype.card β : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]
  calc
    mrpe pred trueVal ≤ ((Fintype.card β : ℝ) * M) / (∑ b : β, |trueVal b|) :=
      div_le_div_of_nonneg_right hnum ((mul_pos hcard hδ).le.trans hden)
    _ ≤ ((Fintype.card β : ℝ) * M) / ((Fintype.card β : ℝ) * δ) :=
      div_le_div_of_nonneg_left (mul_nonneg hcard.le hM) (mul_pos hcard hδ) hden
    _ = M / δ := mul_div_mul_left M δ hcard.ne'

end MRPE

section MatrixErrors

variable {ι : Type*} [Fintype ι]

/-- Maximum absolute entrywise error
$\mathrm{MaxErr}(\widehat{R}, R) = \max_{i, i'} |\widehat{R}_{ii'} - R_{ii'}|$
between two square matrices on a nonempty finite index type `ι`. -/
def matrixMaxErr [Nonempty ι] (Rhat R : Matrix ι ι ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun p : ι × ι ↦ |Rhat p.1 p.2 - R p.1 p.2|

/-- Definitional unfolding of `matrixMaxErr`. -/
lemma matrixMaxErr_def [Nonempty ι] (Rhat R : Matrix ι ι ℝ) :
    matrixMaxErr Rhat R =
      Finset.sup' Finset.univ Finset.univ_nonempty fun p : ι × ι ↦ |Rhat p.1 p.2 - R p.1 p.2| :=
  rfl

/-- Mean absolute entrywise error
$\mathrm{MeanErr}(\widehat{R}, R) = |\iota|^{-2} \sum_{i, i'} |\widehat{R}_{ii'} - R_{ii'}|$
between two square matrices on a finite index type `ι`. -/
noncomputable def matrixMeanErr (Rhat R : Matrix ι ι ℝ) : ℝ :=
  (∑ i : ι, ∑ j : ι, |Rhat i j - R i j|) / ((Fintype.card ι : ℝ) ^ 2)

/-- Definitional unfolding of `matrixMeanErr`. -/
lemma matrixMeanErr_def (Rhat R : Matrix ι ι ℝ) :
    matrixMeanErr Rhat R =
      (∑ i : ι, ∑ j : ι, |Rhat i j - R i j|) / ((Fintype.card ι : ℝ) ^ 2) :=
  rfl

/-- Every entrywise absolute difference is bounded above by `matrixMaxErr`. -/
theorem abs_sub_le_matrixMaxErr [Nonempty ι] (Rhat R : Matrix ι ι ℝ) (i j : ι) :
    |Rhat i j - R i j| ≤ matrixMaxErr Rhat R :=
  Finset.le_sup' (f := fun p : ι × ι ↦ |Rhat p.1 p.2 - R p.1 p.2|) (Finset.mem_univ (i, j))

/-- Upper-bound characterization of `matrixMaxErr`. -/
theorem matrixMaxErr_le_iff [Nonempty ι] {Rhat R : Matrix ι ι ℝ} {c : ℝ} :
    matrixMaxErr Rhat R ≤ c ↔ ∀ i j : ι, |Rhat i j - R i j| ≤ c := by
  rw [matrixMaxErr_def, Finset.sup'_le_iff]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h p _ ↦ h p.1 p.2⟩

/-- `matrixMaxErr` is nonnegative. -/
theorem matrixMaxErr_nonneg [Nonempty ι] (Rhat R : Matrix ι ι ℝ) : 0 ≤ matrixMaxErr Rhat R := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  exact (abs_nonneg _).trans (abs_sub_le_matrixMaxErr Rhat R i₀ i₀)

/-- `matrixMeanErr` is nonnegative on any nonempty finite index type. -/
theorem matrixMeanErr_nonneg [Nonempty ι] (Rhat R : Matrix ι ι ℝ) : 0 ≤ matrixMeanErr Rhat R :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (sq_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos)).le

/-- Vanishing characterization for `matrixMaxErr`: `matrixMaxErr Rhat R = 0` if and
only if `Rhat = R`. -/
theorem matrixMaxErr_eq_zero_iff [Nonempty ι] {Rhat R : Matrix ι ι ℝ} :
    matrixMaxErr Rhat R = 0 ↔ Rhat = R := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    subst h
    exact le_antisymm (matrixMaxErr_le_iff.mpr fun _ _ ↦ by simp) (matrixMaxErr_nonneg Rhat Rhat)⟩
  ext i j
  have hij : |Rhat i j - R i j| ≤ 0 := h ▸ abs_sub_le_matrixMaxErr Rhat R i j
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hij)

/-- Vanishing characterization for `matrixMeanErr` on a nonempty finite index type:
`matrixMeanErr Rhat R = 0` if and only if `Rhat = R`. -/
theorem matrixMeanErr_eq_zero_iff [Nonempty ι] {Rhat R : Matrix ι ι ℝ} :
    matrixMeanErr Rhat R = 0 ↔ Rhat = R := by
  have hden : (0 : ℝ) < (Fintype.card ι : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos)
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [matrixMeanErr_def]⟩
  rw [matrixMeanErr_def, div_eq_zero_iff, or_iff_left hden.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _] at h
  ext i j
  have hi := h i (Finset.mem_univ i)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _] at hi
  exact sub_eq_zero.mp (abs_eq_zero.mp (hi j (Finset.mem_univ j)))

/-- Lower sandwich inequality: `matrixMeanErr Rhat R ≤ matrixMaxErr Rhat R`. -/
theorem matrixMeanErr_le_matrixMaxErr [Nonempty ι] (Rhat R : Matrix ι ι ℝ) :
    matrixMeanErr Rhat R ≤ matrixMaxErr Rhat R := by
  have hden : (0 : ℝ) < (Fintype.card ι : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos)
  rw [matrixMeanErr_def, div_le_iff₀ hden]
  calc
    ∑ i : ι, ∑ j : ι, |Rhat i j - R i j|
        ≤ ∑ _i : ι, ∑ _j : ι, matrixMaxErr Rhat R :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ abs_sub_le_matrixMaxErr Rhat R i j
    _ = matrixMaxErr Rhat R * (Fintype.card ι : ℝ) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, sq]
      ring

/-- Upper sandwich inequality: `matrixMaxErr Rhat R ≤ |ι|² * matrixMeanErr Rhat R`. -/
theorem matrixMaxErr_le_sq_card_mul_matrixMeanErr [Nonempty ι] (Rhat R : Matrix ι ι ℝ) :
    matrixMaxErr Rhat R ≤ (Fintype.card ι : ℝ) ^ 2 * matrixMeanErr Rhat R := by
  have hden : (Fintype.card ι : ℝ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [matrixMeanErr_def, mul_div_cancel₀ _ hden]
  refine matrixMaxErr_le_iff.mpr fun i j ↦ ?_
  calc
    |Rhat i j - R i j| ≤ ∑ j' : ι, |Rhat i j' - R i j'| :=
      Finset.single_le_sum (f := fun j' ↦ |Rhat i j' - R i j'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i' : ι, ∑ j' : ι, |Rhat i' j' - R i' j'| :=
      Finset.single_le_sum (f := fun i' ↦ ∑ j' : ι, |Rhat i' j' - R i' j'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

end MatrixErrors

end ErrorMetrics

/-! ### 5. Source Erratum: Table 1 Time-Step Divisibility -/

section SourceErratum

/-- **Source erratum counterexample** (`main.tex` Section 2.1 L191, Section 2.2 L320, and Table 1
L664/L674): for the 2D potential configuration (`T = 1`, `δt = 0.0003 = 3 / 10000`), the ratio
`T / δt = 10000 / 3` is not an integer, refuting the Section 2.1 assumption that `δt` divides `T`
into an integer number of time steps `K = T / δt`. -/
theorem not_exists_int_exp2D_steps_pot :
    ¬ ∃ K : ℤ, (K : ℝ) = (1 : ℝ) / (3 / 10000) := by
  rintro ⟨K, hK⟩
  have hreal : ((3 * K : ℤ) : ℝ) = ((10000 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hint : 3 * K = 10000 := Int.cast_injective hreal
  omega

end SourceErratum

/-! ### 6. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Concrete non-uniform open-simplex distribution `(1/2, 1/4, 1/8, 1/8)` on `Fin 4`. -/
noncomputable def witnessSimplexFin4 : Convexity.openSimplex (Fin 4) :=
  ⟨![(1 / 2 : ℝ), 1 / 4, 1 / 8, 1 / 8], by
    refine Convexity.mem_openSimplex_iff.mpr ⟨fun i ↦ ?_, by rw [Fin.sum_univ_four]; norm_num⟩
    fin_cases i <;> norm_num⟩

/-- Definitional unfolding of `witnessSimplexFin4`. -/
lemma witnessSimplexFin4_def :
    witnessSimplexFin4.1 = ![(1 / 2 : ℝ), 1 / 4, 1 / 8, 1 / 8] :=
  rfl

/-- Exact Shannon entropy of `(1/2, 1/4, 1/8, 1/8)` is `(7 / 4) * Real.log 2`. -/
theorem shannonObservable_witnessSimplexFin4 :
    shannonObservable witnessSimplexFin4 = (7 / 4 : ℝ) * Real.log 2 := by
  rw [shannonObservable_eq_neg_sum_mul_log, Fin.sum_univ_four, witnessSimplexFin4_def]
  have h4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have h8 : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
    rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by simp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h2, h4, h8]
  ring

/-- Exact 2-Rényi entropy of `(1/2, 1/4, 1/8, 1/8)` is `Real.log (32 / 11)`. -/
theorem renyiTwoObservable_witnessSimplexFin4 :
    renyiTwoObservable witnessSimplexFin4 = Real.log (32 / 11) := by
  rw [renyiTwoObservable_def, Fin.sum_univ_four, witnessSimplexFin4_def]
  have hsum : (1 / 2 : ℝ) ^ 2 + (1 / 4) ^ 2 + (1 / 8) ^ 2 + (1 / 8) ^ 2 = (32 / 11 : ℝ)⁻¹ := by
    norm_num
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hsum, Real.log_inv, neg_neg]

/-- Nontrivial strict-ordering witness on `Fin 4`:
`0 < H₂(π₄) < H₁(π₄) < log 4` for `π₄ = (1/2, 1/4, 1/8, 1/8)`. -/
theorem witnessSimplexFin4_strict_entropy_chain :
    0 < renyiTwoObservable witnessSimplexFin4 ∧
      renyiTwoObservable witnessSimplexFin4 < shannonObservable witnessSimplexFin4 ∧
      shannonObservable witnessSimplexFin4 < Real.log (Fintype.card (Fin 4)) := by
  rw [renyiTwoObservable_witnessSimplexFin4, shannonObservable_witnessSimplexFin4,
    Fintype.card_fin]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hmid : Real.log (32 / 11) < (7 / 4 : ℝ) * Real.log 2 := by
    have hpow : Real.log ((32 / 11 : ℝ) ^ (4 : ℕ)) < Real.log ((2 : ℝ) ^ (7 : ℕ)) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow
    push_cast at hpow
    linarith
  refine ⟨Real.log_pos (by norm_num), hmid, ?_⟩
  rw [Nat.cast_ofNat, hlog4]
  linarith

/-- Concrete anti-correlated two-site law on `Fin 2 → ℝ`, obtained by pushing forward
`ProbabilityTheory.fairBoolMeasure` along `b ↦ ![rademacherBool b, -rademacherBool b]`. -/
noncomputable def witnessCorrLawFin2 : Measure (Fin 2 → ℝ) :=
  ProbabilityTheory.fairBoolMeasure.map
    fun b : Bool ↦ ![ProbabilityTheory.rademacherBool b, -ProbabilityTheory.rademacherBool b]

/-- Definitional unfolding of `witnessCorrLawFin2`. -/
lemma witnessCorrLawFin2_def :
    witnessCorrLawFin2 =
      ProbabilityTheory.fairBoolMeasure.map
        (fun b : Bool ↦
          ![ProbabilityTheory.rademacherBool b, -ProbabilityTheory.rademacherBool b]) :=
  rfl

/-- Concrete `2 × 2` correlation matrix evaluation and positive semidefiniteness witness:
`siteCorrelationMatrix witnessCorrLawFin2` has `1` on the diagonal and `-1` off the diagonal,
and is positive semidefinite. -/
theorem siteCorrelationMatrix_witnessCorrLawFin2 :
    siteCorrelationMatrix witnessCorrLawFin2 =
        Matrix.of (fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else -1) ∧
      (siteCorrelationMatrix witnessCorrLawFin2).PosSemidef := by
  let f : Bool → Fin 2 → ℝ :=
    fun b ↦ ![ProbabilityTheory.rademacherBool b, -ProbabilityTheory.rademacherBool b]
  have hf_meas : Measurable f := Measurable.of_discrete
  have hprob : IsProbabilityMeasure witnessCorrLawFin2 := by
    rw [witnessCorrLawFin2_def]
    infer_instance
  have hcoord : ∀ i : Fin 2, MemLp (fun x : Fin 2 → ℝ ↦ x i) 2 witnessCorrLawFin2 := by
    intro i
    rw [witnessCorrLawFin2_def,
      memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hf_meas.aemeasurable]
    fin_cases i
    · exact ProbabilityTheory.memLp_rademacherBool
    · exact ProbabilityTheory.memLp_rademacherBool.neg
  have hcorr_eq : siteCorrelationMatrix witnessCorrLawFin2 =
      Matrix.of (fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else -1) := by
    ext i j
    rw [siteCorrelationMatrix_apply, witnessCorrLawFin2_def, ProbabilityTheory.pearsonCorr_def,
      covariance_map (measurable_pi_apply i).aestronglyMeasurable
        (measurable_pi_apply j).aestronglyMeasurable hf_meas.aemeasurable,
      variance_map (measurable_pi_apply i).aemeasurable hf_meas.aemeasurable,
      variance_map (measurable_pi_apply j).aemeasurable hf_meas.aemeasurable,
      ← ProbabilityTheory.pearsonCorr_def]
    have h0 : ((fun x : Fin 2 → ℝ ↦ x 0) ∘ f) = ProbabilityTheory.rademacherBool := by
      ext b; rfl
    have h1 : ((fun x : Fin 2 → ℝ ↦ x 1) ∘ f) = -ProbabilityTheory.rademacherBool := by
      ext b; rfl
    fin_cases i <;> fin_cases j
    · change ProbabilityTheory.pearsonCorr ((fun x : Fin 2 → ℝ ↦ x 0) ∘ f)
        ((fun x : Fin 2 → ℝ ↦ x 0) ∘ f) ProbabilityTheory.fairBoolMeasure = _
      rw [h0]; simpa using ProbabilityTheory.pearsonCorr_rademacherBool_self
    · change ProbabilityTheory.pearsonCorr ((fun x : Fin 2 → ℝ ↦ x 0) ∘ f)
        ((fun x : Fin 2 → ℝ ↦ x 1) ∘ f) ProbabilityTheory.fairBoolMeasure = _
      rw [h0, h1]; simpa using ProbabilityTheory.pearsonCorr_rademacherBool_neg
    · change ProbabilityTheory.pearsonCorr ((fun x : Fin 2 → ℝ ↦ x 1) ∘ f)
        ((fun x : Fin 2 → ℝ ↦ x 0) ∘ f) ProbabilityTheory.fairBoolMeasure = _
      rw [h0, h1, ProbabilityTheory.pearsonCorr_comm]
      simpa using ProbabilityTheory.pearsonCorr_rademacherBool_neg
    · change ProbabilityTheory.pearsonCorr ((fun x : Fin 2 → ℝ ↦ x 1) ∘ f)
        ((fun x : Fin 2 → ℝ ↦ x 1) ∘ f) ProbabilityTheory.fairBoolMeasure = _
      rw [h1, ProbabilityTheory.pearsonCorr_neg_neg]
      simpa using ProbabilityTheory.pearsonCorr_rademacherBool_self
  exact ⟨hcorr_eq, posSemidef_siteCorrelationMatrix hcoord⟩

/-- Concrete `2 × 2` strict sandwich witness for `matrixMeanErr` and `matrixMaxErr`: comparing
the identity matrix with `Matrix.of fun i j ↦ if i = j then 1 else -1` gives `MaxErr = 1` and
`MeanErr = 1 / 2`, strictly inside `(MeanErr, 4 * MeanErr)`. -/
theorem witness_matrixErr_fin2 :
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else -1
    matrixMaxErr (1 : Matrix (Fin 2) (Fin 2) ℝ) R = 1 ∧
      matrixMeanErr (1 : Matrix (Fin 2) (Fin 2) ℝ) R = 1 / 2 ∧
      matrixMeanErr (1 : Matrix (Fin 2) (Fin 2) ℝ) R <
        matrixMaxErr (1 : Matrix (Fin 2) (Fin 2) ℝ) R ∧
      matrixMaxErr (1 : Matrix (Fin 2) (Fin 2) ℝ) R <
        (Fintype.card (Fin 2) : ℝ) ^ 2 * matrixMeanErr (1 : Matrix (Fin 2) (Fin 2) ℝ) R := by
  intro R
  have hmax : matrixMaxErr (1 : Matrix (Fin 2) (Fin 2) ℝ) R = 1 := by
    refine le_antisymm (matrixMaxErr_le_iff.mpr fun i j ↦ ?_) ?_
    · fin_cases i <;> fin_cases j <;> simp [R]
    · have h01 := abs_sub_le_matrixMaxErr (1 : Matrix (Fin 2) (Fin 2) ℝ) R 0 1
      simpa [R] using h01
  have hmean : matrixMeanErr (1 : Matrix (Fin 2) (Fin 2) ℝ) R = 1 / 2 := by
    rw [matrixMeanErr_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fintype.card_fin]
    simp only [Matrix.one_apply, Matrix.of_apply, R]
    norm_num
  rw [hmax, hmean, Fintype.card_fin]
  norm_num

/-- Concrete `mrpe` evaluation witness on `Fin 2`:
`mrpe ![4, 5] ![3, 5] = 1 / 8`. -/
theorem witness_mrpe_fin2 :
    mrpe ![(4 : ℝ), 5] ![(3 : ℝ), 5] = 1 / 8 ∧ mrpe ![(4 : ℝ), 5] ![(3 : ℝ), 5] ≠ 0 := by
  have heval : mrpe ![(4 : ℝ), 5] ![(3 : ℝ), 5] = 1 / 8 := by
    rw [mrpe_def, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
  rw [heval]
  exact ⟨rfl, by norm_num⟩

end Witnesses

end Papers.arxiv_2503_22816
