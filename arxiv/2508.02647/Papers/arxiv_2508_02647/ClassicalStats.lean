module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contador, Zheyang Wu, "Optimal
   Adjustment and Combination of Independent Discrete $p$-Values", arXiv:2508.02647 (v1),
   https://arxiv.org/abs/2508.02647. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02647.Defs
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Logistic.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import PaperLib.Probability.Cdf.QuantileConvergence

/-!
# Classical `p`-Value Combination Statistics, Adjusted Cells, Variances, and Surrogates

This module defines the five classical `p`-value combination statistics (Fisher, Pearson, George,
Stouffer, Edgington), their minimum-distance discrete cell adjustments, closed-form variance
series, and moment-matched continuous surrogate distributions studied in Contador and Wu, *Optimal
Adjustment and Combination of Independent Discrete `p`-Values* (`arXiv:2508.02647v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_02647.fisherStat`, `pearsonStat`, `georgeStat`, `stoufferStat`,
  `edgingtonStat`: classical unadjusted `p`-value combination statistics.
* `Papers.arxiv_2508_02647.gaussianQuantileDensity`: `K(u) = φ(Φ⁻¹(u))` on `(0, 1)`, extended
  continuously by `0` outside `(0, 1)`.
* `Papers.arxiv_2508_02647.fisherCell`, `pearsonCell`, `georgeCell`, `stoufferCell`,
  `edgingtonCell` and `fisherZMap`, `pearsonZMap`, `georgeZMap`, `stoufferZMap`, `edgingtonZMap`:
  closed-form adjusted cell values and measurable random-variable maps.
* `Papers.arxiv_2508_02647.fisherNu`, `pearsonNu`, `georgeNu`, `stoufferNu`, `edgingtonNu`:
  closed-form variance series of the five adjusted discrete statistics.
* `Papers.arxiv_2508_02647.chiSqGammaSurrogate`, `chiSqGammaSumSurrogate`,
  `centeredNormalSurrogate`, `centeredNormalSumSurrogate`, `edgingtonNormalSurrogate`,
  `edgingtonNormalSumSurrogate`: moment-matched Gamma and Gaussian surrogate laws, together with
  location-scale Logistic and Uniform surrogates `georgeLogisticSurrogate` and
  `edgingtonUniformSurrogate`.

## Source correspondence

* `main.tex:148-167`: classical `p`-value combination statistics and
  continuous null laws.
* `main.tex:255-270`: explicit adjusted `Z` statistics for Fisher, Pearson,
  George, Stouffer, and Edgington.
* `main.tex:288-330`: variances and
  surrogate testing distributions.

## Formalization Notes

None in this definitions module; see `README.md#formalization-notes` for the comparison between
Gaussian and location-scale surrogates in the upper-bound lemma.
-/

public section

namespace Papers.arxiv_2508_02647

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

/-! ### Classical unadjusted combination statistics -/

/-- Fisher's `p`-value combination statistic `T_F = -2 ∑ j, log P_j`. -/
noncomputable def fisherStat {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  -2 * ∑ j, Real.log (p j)

theorem fisherStat_def {n : ℕ} (p : Fin n → ℝ) :
    fisherStat p = -2 * ∑ j, Real.log (p j) := by
  rfl

/-- Pearson's `p`-value combination statistic `T_P = -2 ∑ j, log (1 - P_j)`. -/
noncomputable def pearsonStat {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  -2 * ∑ j, Real.log (1 - p j)

theorem pearsonStat_def {n : ℕ} (p : Fin n → ℝ) :
    pearsonStat p = -2 * ∑ j, Real.log (1 - p j) := by
  rfl

/-- George's logit `p`-value combination statistic `T_G = ∑ j, log (P_j / (1 - P_j))`. -/
noncomputable def georgeStat {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  ∑ j, Real.log (p j / (1 - p j))

theorem georgeStat_def {n : ℕ} (p : Fin n → ℝ) :
    georgeStat p = ∑ j, Real.log (p j / (1 - p j)) := by
  rfl

/-- Stouffer's normal-quantile `p`-value combination statistic `T_S = ∑ j, Φ⁻¹(P_j)`. -/
noncomputable def stoufferStat {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  ∑ j, stdNormalQuantile (p j)

theorem stoufferStat_def {n : ℕ} (p : Fin n → ℝ) :
    stoufferStat p = ∑ j, stdNormalQuantile (p j) := by
  rfl

/-- Edgington's additive `p`-value combination statistic `T_E = ∑ j, P_j`. -/
def edgingtonStat {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  ∑ j, p j

theorem edgingtonStat_def {n : ℕ} (p : Fin n → ℝ) :
    edgingtonStat p = ∑ j, p j := by
  rfl

/-- George's statistic equals `(T_P - T_F) / 2` whenever every `p j ∈ (0, 1)`. -/
theorem georgeStat_eq_sub_div_two {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, p j ∈ Ioo (0 : ℝ) 1) :
    georgeStat p = (pearsonStat p - fisherStat p) / 2 := by
  rw [georgeStat_def, pearsonStat_def, fisherStat_def]
  have hlog : ∀ j, Real.log (p j / (1 - p j)) = Real.log (p j) - Real.log (1 - p j) := by
    intro j
    exact Real.log_div (hp j).1.ne' (sub_pos.mpr (hp j).2).ne'
  simp_rw [hlog, Finset.sum_sub_distrib]
  ring

/-- Symmetry relation `∑ j, Φ⁻¹(1 - P_j) = -T_S` for Stouffer's alternative sign convention. -/
theorem stoufferStat_one_sub {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, p j ∈ Ioo (0 : ℝ) 1) :
    stoufferStat (fun j ↦ 1 - p j) = -stoufferStat p := by
  rw [stoufferStat_def, stoufferStat_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact stdNormalQuantile_one_sub (hp j).1 (hp j).2

/-- Symmetry relation `∑ j, log ((1 - P_j) / P_j) = -T_G` for George's alternative sign
convention. -/
theorem georgeStat_one_sub {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, p j ∈ Ioo (0 : ℝ) 1) :
    georgeStat (fun j ↦ 1 - p j) = -georgeStat p := by
  rw [georgeStat_def, georgeStat_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : 0 < p j := (hp j).1
  have h2 : 0 < 1 - p j := sub_pos.mpr (hp j).2
  rw [sub_sub_cancel, Real.log_div h2.ne' h1.ne', Real.log_div h1.ne' h2.ne']
  ring

/-! ### Explicit adjusted cell sequences and maps -/

/-- Standard normal density composed with the standard normal quantile `K(u) = φ(Φ⁻¹(u))`,
extended continuously by `0` outside `(0, 1)` (matching `lim_{u → 0⁺} φ(Φ⁻¹(u)) = 0` and
`lim_{u → 1⁻} φ(Φ⁻¹(u)) = 0`). -/
noncomputable def gaussianQuantileDensity (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then
    (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(stdNormalQuantile u) ^ 2 / 2)
  else 0

theorem gaussianQuantileDensity_def (u : ℝ) :
    gaussianQuantileDensity u =
      if 0 < u ∧ u < 1 then
        (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(stdNormalQuantile u) ^ 2 / 2)
      else 0 := by
  rfl

@[simp]
theorem gaussianQuantileDensity_of_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    gaussianQuantileDensity u =
      (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(stdNormalQuantile u) ^ 2 / 2) := by
  rw [gaussianQuantileDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hu.1, hu.2⟩ h]

@[simp]
theorem gaussianQuantileDensity_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    gaussianQuantileDensity u = 0 := by
  rw [gaussianQuantileDensity_def]
  refine ite_eq_right_iff.mpr ?_
  rintro ⟨hu0, _⟩
  linarith

@[simp]
theorem gaussianQuantileDensity_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    gaussianQuantileDensity u = 0 := by
  rw [gaussianQuantileDensity_def]
  refine ite_eq_right_iff.mpr ?_
  rintro ⟨_, hu1⟩
  linarith

/-- Fisher's adjusted cell values `z_{F, k}` on `{P = F (k + 1)}`. -/
noncomputable def fisherCell (F : ℕ → ℝ) (k : ℕ) : ℝ :=
  if F k < F (k + 1) then
    2 - 2 * (F (k + 1) - F k)⁻¹ * (F (k + 1) * Real.log (F (k + 1)) - F k * Real.log (F k))
  else 0

theorem fisherCell_def (F : ℕ → ℝ) (k : ℕ) :
    fisherCell F k =
      if F k < F (k + 1) then
        2 - 2 * (F (k + 1) - F k)⁻¹ * (F (k + 1) * Real.log (F (k + 1)) - F k * Real.log (F k))
      else 0 := by
  rfl

@[simp]
theorem fisherCell_of_lt {F : ℕ → ℝ} {k : ℕ} (hk : F k < F (k + 1)) :
    fisherCell F k =
      2 - 2 * (F (k + 1) - F k)⁻¹ * (F (k + 1) * Real.log (F (k + 1)) - F k * Real.log (F k)) := by
  rw [fisherCell_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-- Pearson's adjusted cell values `z_{P, k}` on `{P = F (k + 1)}`. -/
noncomputable def pearsonCell (F : ℕ → ℝ) (k : ℕ) : ℝ :=
  if F k < F (k + 1) then
    2 - 2 * (F (k + 1) - F k)⁻¹ *
      ((1 - F k) * Real.log (1 - F k) - (1 - F (k + 1)) * Real.log (1 - F (k + 1)))
  else 0

theorem pearsonCell_def (F : ℕ → ℝ) (k : ℕ) :
    pearsonCell F k =
      if F k < F (k + 1) then
        2 - 2 * (F (k + 1) - F k)⁻¹ *
          ((1 - F k) * Real.log (1 - F k) - (1 - F (k + 1)) * Real.log (1 - F (k + 1)))
      else 0 := by
  rfl

@[simp]
theorem pearsonCell_of_lt {F : ℕ → ℝ} {k : ℕ} (hk : F k < F (k + 1)) :
    pearsonCell F k =
      2 - 2 * (F (k + 1) - F k)⁻¹ *
        ((1 - F k) * Real.log (1 - F k) - (1 - F (k + 1)) * Real.log (1 - F (k + 1))) := by
  rw [pearsonCell_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-- George's adjusted cell values `z_{G, k} = (z_{P, k} - z_{F, k}) / 2` on `{P = F (k + 1)}`. -/
noncomputable def georgeCell (F : ℕ → ℝ) (k : ℕ) : ℝ :=
  (pearsonCell F k - fisherCell F k) / 2

theorem georgeCell_def (F : ℕ → ℝ) (k : ℕ) :
    georgeCell F k = (pearsonCell F k - fisherCell F k) / 2 := by
  rfl

/-- Stouffer's adjusted cell values `z_{S, k} = (F_{k+1} - F_k)⁻¹ (K_k - K_{k+1})`. -/
noncomputable def stoufferCell (F : ℕ → ℝ) (k : ℕ) : ℝ :=
  (F (k + 1) - F k)⁻¹ * (gaussianQuantileDensity (F k) - gaussianQuantileDensity (F (k + 1)))

theorem stoufferCell_def (F : ℕ → ℝ) (k : ℕ) :
    stoufferCell F k =
      (F (k + 1) - F k)⁻¹ *
        (gaussianQuantileDensity (F k) - gaussianQuantileDensity (F (k + 1))) := by
  rfl

/-- Edgington's adjusted cell values `z_{E, k} = (F_{k+1} + F_k) / 2` (the mid-`p`-value). -/
noncomputable def edgingtonCell (F : ℕ → ℝ) (k : ℕ) : ℝ :=
  if F k < F (k + 1) then (F (k + 1) + F k) / 2 else 0

theorem edgingtonCell_def (F : ℕ → ℝ) (k : ℕ) :
    edgingtonCell F k = if F k < F (k + 1) then (F (k + 1) + F k) / 2 else 0 := by
  rfl

@[simp]
theorem edgingtonCell_of_lt {F : ℕ → ℝ} {k : ℕ} (hk : F k < F (k + 1)) :
    edgingtonCell F k = (F (k + 1) + F k) / 2 := by
  rw [edgingtonCell_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-- Measurable map sending `P` to Fisher's adjusted statistic `Z_F`. -/
noncomputable def fisherZMap (F : ℕ → ℝ) : ℝ → ℝ := stepFromSeq F (fisherCell F)

theorem fisherZMap_def (F : ℕ → ℝ) : fisherZMap F = stepFromSeq F (fisherCell F) := by rfl

/-- Measurable map sending `P` to Pearson's adjusted statistic `Z_P`. -/
noncomputable def pearsonZMap (F : ℕ → ℝ) : ℝ → ℝ := stepFromSeq F (pearsonCell F)

theorem pearsonZMap_def (F : ℕ → ℝ) : pearsonZMap F = stepFromSeq F (pearsonCell F) := by rfl

/-- Measurable map sending `P` to George's adjusted statistic `Z_G`. -/
noncomputable def georgeZMap (F : ℕ → ℝ) : ℝ → ℝ := stepFromSeq F (georgeCell F)

theorem georgeZMap_def (F : ℕ → ℝ) : georgeZMap F = stepFromSeq F (georgeCell F) := by rfl

/-- Measurable map sending `P` to Stouffer's adjusted statistic `Z_S`. -/
noncomputable def stoufferZMap (F : ℕ → ℝ) : ℝ → ℝ := stepFromSeq F (stoufferCell F)

theorem stoufferZMap_def (F : ℕ → ℝ) : stoufferZMap F = stepFromSeq F (stoufferCell F) := by rfl

/-- Measurable map sending `P` to Edgington's adjusted statistic `Z_E`. -/
noncomputable def edgingtonZMap (F : ℕ → ℝ) : ℝ → ℝ := stepFromSeq F (edgingtonCell F)

theorem edgingtonZMap_def (F : ℕ → ℝ) : edgingtonZMap F = stepFromSeq F (edgingtonCell F) := by
  rfl

/-! ### Closed-form variance series and surrogate laws -/

/-- Variance series `ν_F = 4 ∑_k (F_{k+1} log F_{k+1} - F_k log F_k)^2 / (F_{k+1} - F_k)` for
Fisher's adjusted statistic. -/
noncomputable def fisherNu (F : ℕ → ℝ) : ℝ :=
  4 * ∑' k : ℕ, (F (k + 1) * Real.log (F (k + 1)) - F k * Real.log (F k)) ^ 2 / (F (k + 1) - F k)

theorem fisherNu_def (F : ℕ → ℝ) :
    fisherNu F =
      4 * ∑' k : ℕ,
        (F (k + 1) * Real.log (F (k + 1)) - F k * Real.log (F k)) ^ 2 / (F (k + 1) - F k) := by
  rfl

/-- Variance series `ν_P = 4 ∑_k ((1 - F_k) log(1 - F_k) - (1 - F_{k+1}) log(1 - F_{k+1}))^2 /
(F_{k+1} - F_k)` for Pearson's adjusted statistic. -/
noncomputable def pearsonNu (F : ℕ → ℝ) : ℝ :=
  4 * ∑' k : ℕ,
    ((1 - F k) * Real.log (1 - F k) - (1 - F (k + 1)) * Real.log (1 - F (k + 1))) ^ 2 /
      (F (k + 1) - F k)

theorem pearsonNu_def (F : ℕ → ℝ) :
    pearsonNu F =
      4 * ∑' k : ℕ,
        ((1 - F k) * Real.log (1 - F k) - (1 - F (k + 1)) * Real.log (1 - F (k + 1))) ^ 2 /
          (F (k + 1) - F k) := by
  rfl

/-- Variance series `ν_G` for George's adjusted statistic (expressed via the binary-entropy
increment `x log x + (1 - x) log (1 - x)`, which agrees with `x log(x / (1 - x)) + log(1 - x)` on
`(0, 1)` and extends continuously to `{0, 1}`). -/
noncomputable def georgeNu (F : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ,
    ((F (k + 1) * Real.log (F (k + 1)) + (1 - F (k + 1)) * Real.log (1 - F (k + 1))) -
      (F k * Real.log (F k) + (1 - F k) * Real.log (1 - F k))) ^ 2 / (F (k + 1) - F k)

theorem georgeNu_def (F : ℕ → ℝ) :
    georgeNu F =
      ∑' k : ℕ,
        ((F (k + 1) * Real.log (F (k + 1)) + (1 - F (k + 1)) * Real.log (1 - F (k + 1))) -
          (F k * Real.log (F k) + (1 - F k) * Real.log (1 - F k))) ^ 2 / (F (k + 1) - F k) := by
  rfl

/-- Variance series `ν_S = ∑_k (K_{k+1} - K_k)^2 / (F_{k+1} - F_k)` for Stouffer's adjusted
statistic. -/
noncomputable def stoufferNu (F : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ,
    (gaussianQuantileDensity (F (k + 1)) - gaussianQuantileDensity (F k)) ^ 2 / (F (k + 1) - F k)

theorem stoufferNu_def (F : ℕ → ℝ) :
    stoufferNu F =
      ∑' k : ℕ,
        (gaussianQuantileDensity (F (k + 1)) - gaussianQuantileDensity (F k)) ^ 2 /
          (F (k + 1) - F k) := by
  rfl

/-- Variance series `ν_E = ∑_k F_{k+1} F_k (F_{k+1} - F_k) / 4` for Edgington's adjusted
statistic. -/
noncomputable def edgingtonNu (F : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, F (k + 1) * F k * (F (k + 1) - F k) / 4

theorem edgingtonNu_def (F : ℕ → ℝ) :
    edgingtonNu F = ∑' k : ℕ, F (k + 1) * F k * (F (k + 1) - F k) / 4 := by
  rfl

/-- Moment-matched Gamma surrogate `Gamma(shape = 4 / ν, scale = ν / 2)` (rate `2 / ν` in
`ProbabilityTheory.gammaMeasure`) for Fisher's and Pearson's single-test adjusted statistics,
degenerating to `Measure.dirac 2` at `ν ≤ 0`. -/
noncomputable def chiSqGammaSurrogate (ν : ℝ) : Measure ℝ :=
  if 0 < ν then gammaMeasure (4 / ν) (2 / ν) else Measure.dirac 2

theorem chiSqGammaSurrogate_def (ν : ℝ) :
    chiSqGammaSurrogate ν =
      if 0 < ν then gammaMeasure (4 / ν) (2 / ν) else Measure.dirac 2 := by
  rfl

@[simp]
theorem chiSqGammaSurrogate_of_pos {ν : ℝ} (hν : 0 < ν) :
    chiSqGammaSurrogate ν = gammaMeasure (4 / ν) (2 / ν) := by
  rw [chiSqGammaSurrogate_def, ite_eq_left_iff.mpr fun h ↦ absurd hν h]

/-- Moment-matched Gamma surrogate `Gamma(shape = 4 n / ν, scale = ν / 2)` (rate `2 / ν`) for the
sum of `n` adjusted Fisher or Pearson statistics. -/
noncomputable def chiSqGammaSumSurrogate (n : ℕ) (ν : ℝ) : Measure ℝ :=
  if 0 < ν ∧ 0 < n then gammaMeasure (4 * (n : ℝ) / ν) (2 / ν) else Measure.dirac (2 * (n : ℝ))

theorem chiSqGammaSumSurrogate_def (n : ℕ) (ν : ℝ) :
    chiSqGammaSumSurrogate n ν =
      if 0 < ν ∧ 0 < n then gammaMeasure (4 * (n : ℝ) / ν) (2 / ν)
      else Measure.dirac (2 * (n : ℝ)) := by
  rfl

@[simp]
theorem chiSqGammaSumSurrogate_of_pos {n : ℕ} {ν : ℝ} (hν : 0 < ν) (hn : 0 < n) :
    chiSqGammaSumSurrogate n ν = gammaMeasure (4 * (n : ℝ) / ν) (2 / ν) := by
  rw [chiSqGammaSumSurrogate_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hν, hn⟩ h]

/-- Gaussian surrogate `N(0, ν)` for Stouffer's and George's single-test adjusted statistics. -/
noncomputable def centeredNormalSurrogate (ν : ℝ) : Measure ℝ :=
  gaussianReal 0 (Real.toNNReal ν)

theorem centeredNormalSurrogate_def (ν : ℝ) :
    centeredNormalSurrogate ν = gaussianReal 0 (Real.toNNReal ν) := by
  rfl

/-- Gaussian surrogate `N(0, n ν)` for the sum of `n` Stouffer or George adjusted statistics. -/
noncomputable def centeredNormalSumSurrogate (n : ℕ) (ν : ℝ) : Measure ℝ :=
  gaussianReal 0 (Real.toNNReal ((n : ℝ) * ν))

theorem centeredNormalSumSurrogate_def (n : ℕ) (ν : ℝ) :
    centeredNormalSumSurrogate n ν = gaussianReal 0 (Real.toNNReal ((n : ℝ) * ν)) := by
  rfl

/-- Gaussian surrogate `N(1/2, ν)` for Edgington's single-test adjusted statistic. -/
noncomputable def edgingtonNormalSurrogate (ν : ℝ) : Measure ℝ :=
  gaussianReal (1 / 2) (Real.toNNReal ν)

theorem edgingtonNormalSurrogate_def (ν : ℝ) :
    edgingtonNormalSurrogate ν = gaussianReal (1 / 2) (Real.toNNReal ν) := by
  rfl

/-- Gaussian surrogate `N(n / 2, n ν)` for the sum of `n` Edgington adjusted statistics. -/
noncomputable def edgingtonNormalSumSurrogate (n : ℕ) (ν : ℝ) : Measure ℝ :=
  gaussianReal ((n : ℝ) / 2) (Real.toNNReal ((n : ℝ) * ν))

theorem edgingtonNormalSumSurrogate_def (n : ℕ) (ν : ℝ) :
    edgingtonNormalSumSurrogate n ν = gaussianReal ((n : ℝ) / 2) (Real.toNNReal ((n : ℝ) * ν)) := by
  rfl

/-- Location-scale Logistic surrogate `Logistic(0, √(3 ν) / π)` matching George's mean `0` and
variance `ν`. -/
noncomputable def georgeLogisticSurrogate (ν : ℝ) : Measure ℝ :=
  if 0 < ν then TauCeti.Probability.logisticMeasure 0 (Real.sqrt (3 * ν) / Real.pi)
  else Measure.dirac 0

theorem georgeLogisticSurrogate_def (ν : ℝ) :
    georgeLogisticSurrogate ν =
      if 0 < ν then TauCeti.Probability.logisticMeasure 0 (Real.sqrt (3 * ν) / Real.pi)
      else Measure.dirac 0 := by
  rfl

/-- Location-scale Uniform surrogate `Uniform(1/2 - √(3 ν), 1/2 + √(3 ν))` matching Edgington's
mean `1/2` and variance `ν`. -/
noncomputable def edgingtonUniformSurrogate (ν : ℝ) : Measure ℝ :=
  if 0 < ν then
    TauCeti.Probability.uniformMeasure (1 / 2 - Real.sqrt (3 * ν)) (1 / 2 + Real.sqrt (3 * ν))
  else Measure.dirac (1 / 2)

theorem edgingtonUniformSurrogate_def (ν : ℝ) :
    edgingtonUniformSurrogate ν =
      if 0 < ν then
        TauCeti.Probability.uniformMeasure (1 / 2 - Real.sqrt (3 * ν)) (1 / 2 + Real.sqrt (3 * ν))
      else Measure.dirac (1 / 2) := by
  rfl

end Papers.arxiv_2508_02647
