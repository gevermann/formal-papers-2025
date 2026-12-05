module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Moreno Pintore and Bruno Després,
"A 3D Machine Learning based Volume Of Fluid scheme without explicit interface reconstruction",
arXiv:2507.05218 (v1), https://arxiv.org/abs/2507.05218. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Order.Chebyshev

/-!
# 3D Cartesian Mesh, Volume Fractions, Neural Network Architecture, and Loss Metrics

Formalization of the 3D Cartesian mesh, cell volume fractions, cubic stencils, feedforward neural
network hidden-layer recurrence, ReLU `minmod` slope-limiter realization, five-layer
`[28, 50, 50, 50, 50, 1]` VOF-ML architecture, training/output datasets, and MSE/MAE loss
functionals from Sections 1, 2, 2.1–2.3, 3.2, and 4 of Moreno Pintore and Bruno Després,
*A 3D Machine Learning based Volume Of Fluid scheme without explicit interface reconstruction*
(`arXiv:2507.05218v1`, `main.tex`). All declarations in this module
are proved under standard Lean axioms.

## Main declarations

- **Mesh and volume fractions**: `cubicDomain`, `cartesianCell`, `measurableSet_cartesianCell`,
  `cartesianCell_nonempty`, `cartesianCell_subset_cubicDomain`, `volume_cartesianCell`,
  `volumeReal_cartesianCell`, `disjoint_cartesianCell`, `cellVolumeFraction`,
  `cellVolumeFraction_indicator_eq`, `cellVolumeFraction_mem_Icc_of_indicator`,
  `cellVolumeFraction_mem_Ioo_of_indicator`, `cellVolumeFraction_one`, `cellVolumeFraction_univ`,
  `cellVolumeFraction_zero`, `cellVolumeFraction_empty`, `cellVolumeFraction_add_compl`,
  `cellVolumeFraction_cartesianCell_mem_Icc`.
- **Cubic stencils**: `stencilIndices`, `mem_stencilIndices_iff`, `card_stencilIndices`,
  `card_stencilIndices_one`, `card_stencilIndices_two_ne_two_pow_three`,
  `card_stencilIndices_ne_pow_three`.
- **Feedforward network recurrence and ReLU `minmod`**: `chainHiddenState`, `annHiddenState`,
  `annHiddenState_zero`, `annHiddenState_succ_of_lt`, `realize_ann_eq_layerAt_last`,
  `minmod_eq_ite_sign`, `minmod_eq_relu_expr`, `minmodLayer1`, `minmodLayer2`, `minmodLayer3`,
  `minmodReluANN`, `hasPosDims_minmodReluANN`, `realize_minmodReluANN`,
  `realizeAt_minmodReluANN`.
- **Five-layer VOF-ML architecture**: `mkVofmlANN`, `inDim_mkVofmlANN`, `outDim_mkVofmlANN`,
  `length_mkVofmlANN`, `dims_mkVofmlANN`, `paramCount_mkVofmlANN`, `hasPosDims_mkVofmlANN`,
  `inDim_mkVofmlANN_eq_card_stencilIndices_succ`, `sampleVofmlANN`, `inDim_sampleVofmlANN`,
  `outDim_sampleVofmlANN`, `sampleVofmlANN_spec`.
- **Datasets and MSE/MAE loss functionals**: `trainingDataset`, `datasetOutputs`,
  `datasetOutputs_subset_Icc`, `trainingDataset_mem_Icc`, `mseLoss`, `maeLoss`,
  `mseLoss_trainingDataset`, `maeLoss_trainingDataset`, `mseLoss_nonneg`, `maeLoss_nonneg`,
  `mseLoss_eq_zero_iff`, `maeLoss_eq_zero_iff`, `sq_maeLoss_le_mseLoss`.

## Source correspondence

From `main.tex` (`arXiv:2507.05218v1`):

- Section 1 (`\label{eq:prob}`, lines 103–108): `cellVolumeFraction`,
  `cellVolumeFraction_indicator_eq`, `cellVolumeFraction_mem_Icc_of_indicator`,
  `cellVolumeFraction_mem_Ioo_of_indicator`, `cellVolumeFraction_one`, `cellVolumeFraction_univ`,
  `cellVolumeFraction_zero`, `cellVolumeFraction_empty`, `cellVolumeFraction_add_compl`.
- Section 2 (`\label{sec:method}`, lines 135–147): `cubicDomain`, `cartesianCell`,
  `measurableSet_cartesianCell`, `cartesianCell_nonempty`, `cartesianCell_subset_cubicDomain`,
  `volume_cartesianCell`, `volumeReal_cartesianCell`, `disjoint_cartesianCell`, `stencilIndices`,
  `card_stencilIndices`, `card_stencilIndices_one`, `card_stencilIndices_two_ne_two_pow_three`,
  `card_stencilIndices_ne_pow_three`.
- Section 2.1 (`\label{sec:network}`, `\label{eq:nn_formula}`, lines 188–210): `chainHiddenState`,
  `annHiddenState`, `annHiddenState_zero`, `annHiddenState_succ_of_lt`,
  `realize_ann_eq_layerAt_last`, `minmod_eq_ite_sign`, `minmod_eq_relu_expr`, `minmodLayer1`,
  `minmodLayer2`, `minmodLayer3`, `minmodReluANN`, `hasPosDims_minmodReluANN`,
  `realize_minmodReluANN`, `realizeAt_minmodReluANN`.
- Section 2.2 (`\label{sec:dataset}`, `\label{eq:dodo}`, lines 369–396) and Section 3.2
  (`\label{sec:non-neg}`, lines 790–794): `trainingDataset`, `datasetOutputs`,
  `datasetOutputs_subset_Icc`, `trainingDataset_mem_Icc`.
- Section 2.3 (`\label{sec:training}`, `\label{eq:loss}`, lines 410–424) and Section 4
  (`\label{sec:numerical_results}`, lines 932–963): `mkVofmlANN`, `paramCount_mkVofmlANN`,
  `hasPosDims_mkVofmlANN`, `inDim_mkVofmlANN_eq_card_stencilIndices_succ`, `sampleVofmlANN`,
  `sampleVofmlANN_spec`, `mseLoss`, `maeLoss`, `mseLoss_trainingDataset`,
  `maeLoss_trainingDataset`, `mseLoss_nonneg`, `maeLoss_nonneg`, `mseLoss_eq_zero_iff`,
  `maeLoss_eq_zero_iff`, `sq_maeLoss_le_mseLoss`.

## Formalization notes

- **Stencil cardinality prose expression (`main.tex` Section 2, lines 143–145 & 198,
  `arXiv:2507.05218v1`)**: The prose refers to the stencil
  `S_{i,j,k}^m = {(i', j', k') : |i - i'| ≤ m, |j - j'| ≤ m, |k - k'| ≤ m}` of margin `m ∈ ℕ`
  as containing `m^3` cells (and writes `a_0 = m^3 + 1`). Each axis index runs over `2m + 1`
  integers, so `card(S_{i,j,k}^m) = (2m + 1)^3` (`card_stencilIndices`), which never equals `m^3`
  (`card_stencilIndices_ne_pow_three`; e.g., `125 ≠ 2^3` at `m = 2` via
  `card_stencilIndices_two_ne_two_pow_three`, and `3^3 = 27` at `m = 1` via
  `card_stencilIndices_one`, matching `a_0 = 3^3 + 1 = 28` on line 935).
- **Exact flux domain notation (`main.tex` Section 2.2, line 377, `arXiv:2507.05218v1`)**: Line 377
  prints `\alpha : \mathbb{R}^{m^3+1} \times \mathbb{R} \to \mathbb{R}` for the target flux map
  taking `(x, β) ∈ \mathcal{D}_{\rm inp} \subset \mathbb{R}^{m^3} \times \mathbb{R} \cong
  \mathbb{R}^d` (`d = (2m + 1)^3 + 1` at `m = 1`).
-/

public section

namespace Papers.arxiv_2507_05218

open MeasureTheory Set
open scoped Matrix

/-! ### 1. 3D Cartesian Mesh, Cell Volume Fractions, and Stencil Geometry -/

section MeshAndVolumeFractions

/-- Closed cubic spatial domain `[0, L]^3` in `ℝ^3`. -/
def cubicDomain (L : ℝ) : Set (Fin 3 → ℝ) := Set.Icc (0 : Fin 3 → ℝ) (fun _ ↦ L)

lemma cubicDomain_def (L : ℝ) : cubicDomain L = Set.Icc (0 : Fin 3 → ℝ) (fun _ ↦ L) := by rfl

@[simp, grind =] lemma mem_cubicDomain_iff (L : ℝ) (p : Fin 3 → ℝ) :
    p ∈ cubicDomain L ↔ ∀ d : Fin 3, 0 ≤ p d ∧ p d ≤ L := by
  simp only [cubicDomain_def, Set.mem_Icc]
  exact ⟨fun h d ↦ ⟨h.1 d, h.2 d⟩, fun h ↦ ⟨fun d ↦ (h d).1, fun d ↦ (h d).2⟩⟩

/-- Open uniform 3D Cartesian cell `(i h, (i+1)h) × (j h, (j+1)h) × (k h, (k+1)h)`. -/
def cartesianCell (h : ℝ) (i j k : ℤ) : Set (Fin 3 → ℝ) :=
  {p | (i : ℝ) * h < p 0 ∧ p 0 < ((i : ℝ) + 1) * h ∧ (j : ℝ) * h < p 1 ∧
       p 1 < ((j : ℝ) + 1) * h ∧ (k : ℝ) * h < p 2 ∧ p 2 < ((k : ℝ) + 1) * h}

lemma cartesianCell_def (h : ℝ) (i j k : ℤ) :
    cartesianCell h i j k =
      {p | (i : ℝ) * h < p 0 ∧ p 0 < ((i : ℝ) + 1) * h ∧ (j : ℝ) * h < p 1 ∧
           p 1 < ((j : ℝ) + 1) * h ∧ (k : ℝ) * h < p 2 ∧ p 2 < ((k : ℝ) + 1) * h} := by rfl

@[simp, grind =] lemma mem_cartesianCell_iff (h : ℝ) (i j k : ℤ) (p : Fin 3 → ℝ) :
    p ∈ cartesianCell h i j k ↔
      (i : ℝ) * h < p 0 ∧ p 0 < ((i : ℝ) + 1) * h ∧ (j : ℝ) * h < p 1 ∧
      p 1 < ((j : ℝ) + 1) * h ∧ (k : ℝ) * h < p 2 ∧ p 2 < ((k : ℝ) + 1) * h := by rfl

private def cellLower (h : ℝ) (i j k : ℤ) : Fin 3 → ℝ :=
  ![(i : ℝ) * h, (j : ℝ) * h, (k : ℝ) * h]

private def cellUpper (h : ℝ) (i j k : ℤ) : Fin 3 → ℝ :=
  ![((i : ℝ) + 1) * h, ((j : ℝ) + 1) * h, ((k : ℝ) + 1) * h]

private lemma cartesianCell_eq_pi (h : ℝ) (i j k : ℤ) :
    cartesianCell h i j k =
      Set.univ.pi (fun d : Fin 3 ↦ Set.Ioo (cellLower h i j k d) (cellUpper h i j k d)) := by
  ext p
  simp only [mem_cartesianCell_iff, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ioo]
  refine ⟨fun ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩ d ↦ ?_,
    fun hp ↦ ⟨(hp 0).1, (hp 0).2, (hp 1).1, (hp 1).2, (hp 2).1, (hp 2).2⟩⟩
  fin_cases d <;> exact ⟨by assumption, by assumption⟩

/-- Every uniform Cartesian cell is Borel measurable in `Fin 3 → ℝ`. -/
theorem measurableSet_cartesianCell (h : ℝ) (i j k : ℤ) :
    MeasurableSet (cartesianCell h i j k) := by
  rw [cartesianCell_eq_pi]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

/-- Every uniform Cartesian cell of mesh spacing `h > 0` is nonempty. -/
theorem cartesianCell_nonempty {h : ℝ} (hh : 0 < h) (i j k : ℤ) :
    (cartesianCell h i j k).Nonempty := by
  refine ⟨![((i : ℝ) + 1 / 2) * h, ((j : ℝ) + 1 / 2) * h, ((k : ℝ) + 1 / 2) * h], ?_⟩
  simp only [mem_cartesianCell_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- A Cartesian cell with `0 ≤ i, j, k` and `(i+1)h, (j+1)h, (k+1)h ≤ L` lies in `[0, L]^3`. -/
theorem cartesianCell_subset_cubicDomain {h L : ℝ} (hh : 0 < h) {i j k : ℤ}
    (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) (hk0 : 0 ≤ k)
    (hiL : ((i : ℝ) + 1) * h ≤ L) (hjL : ((j : ℝ) + 1) * h ≤ L) (hkL : ((k : ℝ) + 1) * h ≤ L) :
    cartesianCell h i j k ⊆ cubicDomain L := by
  intro p hp; rw [mem_cartesianCell_iff] at hp; rw [mem_cubicDomain_iff]
  have hi' : (0 : ℝ) ≤ (i : ℝ) * h := mul_nonneg (by exact_mod_cast hi0) hh.le
  have hj' : (0 : ℝ) ≤ (j : ℝ) * h := mul_nonneg (by exact_mod_cast hj0) hh.le
  have hk' : (0 : ℝ) ≤ (k : ℝ) * h := mul_nonneg (by exact_mod_cast hk0) hh.le
  intro d; fin_cases d
  · exact ⟨(hi'.trans_lt hp.1).le, hp.2.1.le.trans hiL⟩
  · exact ⟨(hj'.trans_lt hp.2.2.1).le, hp.2.2.2.1.le.trans hjL⟩
  · exact ⟨(hk'.trans_lt hp.2.2.2.2.1).le, hp.2.2.2.2.2.le.trans hkL⟩

/-- Exact Lebesgue volume `ENNReal.ofReal (h ^ 3)` of a uniform Cartesian cell for `h > 0`. -/
theorem volume_cartesianCell {h : ℝ} (hh : 0 < h) (i j k : ℤ) :
    MeasureTheory.volume (cartesianCell h i j k) = ENNReal.ofReal (h ^ 3) := by
  rw [cartesianCell_eq_pi, Real.volume_pi_Ioo, Fin.prod_univ_three]
  have hd : ∀ d : Fin 3, cellUpper h i j k d - cellLower h i j k d = h := fun d ↦ by
    fin_cases d <;> simp [cellUpper, cellLower] <;> ring
  simp only [hd]
  rw [show ENNReal.ofReal h * ENNReal.ofReal h * ENNReal.ofReal h = ENNReal.ofReal h ^ 3 by ring,
    ENNReal.ofReal_pow hh.le]

/-- Exact real-valued Lebesgue volume `h ^ 3` of a uniform Cartesian cell for `h > 0`. -/
theorem volumeReal_cartesianCell {h : ℝ} (hh : 0 < h) (i j k : ℤ) :
    MeasureTheory.volume.real (cartesianCell h i j k) = h ^ 3 := by
  rw [Measure.real_def, volume_cartesianCell hh, ENNReal.toReal_ofReal (pow_nonneg hh.le 3)]

private lemma not_both_mem_Ioo_int {h : ℝ} (hh : 0 < h) {a b : ℤ} (hab : a ≠ b) {x : ℝ}
    (ha : (a : ℝ) * h < x ∧ x < ((a : ℝ) + 1) * h)
    (hb : (b : ℝ) * h < x ∧ x < ((b : ℝ) + 1) * h) : False := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have h1 : ((a : ℝ) + 1) ≤ (b : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    nlinarith
  · have h1 : ((b : ℝ) + 1) ≤ (a : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    nlinarith

/-- Distinct Cartesian cells with `h > 0` are pairwise disjoint. -/
theorem disjoint_cartesianCell {h : ℝ} (hh : 0 < h) {i j k i' j' k' : ℤ}
    (hne : (i, j, k) ≠ (i', j', k')) :
    Disjoint (cartesianCell h i j k) (cartesianCell h i' j' k') := by
  rw [Set.disjoint_left]; intro p hp hp'; rw [mem_cartesianCell_iff] at hp hp'
  by_cases hi : i = i'
  · by_cases hj : j = j'
    · exact not_both_mem_Ioo_int hh (fun hkk ↦ hne (by rw [hi, hj, hkk]))
        hp.2.2.2.2 hp'.2.2.2.2
    · exact not_both_mem_Ioo_int hh hj ⟨hp.2.2.1, hp.2.2.2.1⟩ ⟨hp'.2.2.1, hp'.2.2.2.1⟩
  · exact not_both_mem_Ioo_int hh hi ⟨hp.1, hp.2.1⟩ ⟨hp'.1, hp'.2.1⟩

/-- Volume fraction `|C|⁻¹ ∫_C α(x) dx` of a scalar field `α` over a cell `C ⊆ ℝ^3`. -/
noncomputable def cellVolumeFraction (C : Set (Fin 3 → ℝ)) (α : (Fin 3 → ℝ) → ℝ) : ℝ :=
  (MeasureTheory.volume.real C)⁻¹ * ∫ x in C, α x

lemma cellVolumeFraction_def (C : Set (Fin 3 → ℝ)) (α : (Fin 3 → ℝ) → ℝ) :
    cellVolumeFraction C α = (MeasureTheory.volume.real C)⁻¹ * ∫ x in C, α x := by rfl

/-- On any cell `C`, the volume fraction of a measurable indicator `A.indicator 1` equals
`(volume.real C)⁻¹ * volume.real (C ∩ A)`. -/
theorem cellVolumeFraction_indicator_eq {C A : Set (Fin 3 → ℝ)} (hA : MeasurableSet A) :
    cellVolumeFraction C (A.indicator (1 : (Fin 3 → ℝ) → ℝ)) =
      (MeasureTheory.volume.real C)⁻¹ * MeasureTheory.volume.real (C ∩ A) := by
  rw [cellVolumeFraction_def, setIntegral_indicator hA]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]

/-- Physical volume-fraction bounds: for a measurable fluid region `A` and any cell `C` of finite
positive measure, `cellVolumeFraction C (A.indicator 1) ∈ [0, 1]`. -/
theorem cellVolumeFraction_mem_Icc_of_indicator {C A : Set (Fin 3 → ℝ)}
    (hC_pos : 0 < MeasureTheory.volume C) (hC_top : MeasureTheory.volume C ≠ ⊤)
    (hA : MeasurableSet A) :
    cellVolumeFraction C (A.indicator (1 : (Fin 3 → ℝ) → ℝ)) ∈ Set.Icc 0 1 := by
  rw [cellVolumeFraction_indicator_eq hA]
  have hvol_pos : 0 < MeasureTheory.volume.real C := ENNReal.toReal_pos hC_pos.ne' hC_top
  refine ⟨mul_nonneg (inv_nonneg.mpr hvol_pos.le) measureReal_nonneg, ?_⟩
  rw [← div_eq_inv_mul]
  exact (div_le_one hvol_pos).mpr (measureReal_mono Set.inter_subset_left hC_top)

/-- Constant unit scalar field `(1 : (Fin 3 → ℝ) → ℝ)` has volume fraction `1` on any cell `C` of
finite positive measure. -/
@[simp] theorem cellVolumeFraction_one {C : Set (Fin 3 → ℝ)}
    (hC_pos : 0 < MeasureTheory.volume C) (hC_top : MeasureTheory.volume C ≠ ⊤) :
    cellVolumeFraction C 1 = 1 := by
  rw [cellVolumeFraction_def]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (ENNReal.toReal_pos hC_pos.ne' hC_top).ne'

/-- A finite-measure positive-volume cell filled entirely with fluid A (`Set.univ`) has volume
fraction `1`. -/
theorem cellVolumeFraction_univ {C : Set (Fin 3 → ℝ)}
    (hC_pos : 0 < MeasureTheory.volume C) (hC_top : MeasureTheory.volume C ≠ ⊤) :
    cellVolumeFraction C (Set.univ.indicator (1 : (Fin 3 → ℝ) → ℝ)) = 1 := by
  rw [Set.indicator_univ, cellVolumeFraction_one hC_pos hC_top]

/-- Constant zero scalar field `(0 : (Fin 3 → ℝ) → ℝ)` has volume fraction `0` on every cell `C`. -/
@[simp] theorem cellVolumeFraction_zero (C : Set (Fin 3 → ℝ)) :
    cellVolumeFraction C 0 = 0 := by
  simp [cellVolumeFraction_def]

/-- A cell filled entirely with fluid B (`∅` for fluid A) has volume fraction `0`. -/
theorem cellVolumeFraction_empty (C : Set (Fin 3 → ℝ)) :
    cellVolumeFraction C ((∅ : Set (Fin 3 → ℝ)).indicator (1 : (Fin 3 → ℝ) → ℝ)) = 0 := by
  simp [cellVolumeFraction_def]

/-- Fluid A/B interchange additivity on any measurable finite-measure positive-volume cell:
`α_C(A) + α_C(Aᶜ) = 1`. -/
theorem cellVolumeFraction_add_compl {C A : Set (Fin 3 → ℝ)}
    (hC : MeasurableSet C) (hC_pos : 0 < MeasureTheory.volume C)
    (hC_top : MeasureTheory.volume C ≠ ⊤) (hA : MeasurableSet A) :
    cellVolumeFraction C (A.indicator (1 : (Fin 3 → ℝ) → ℝ)) +
      cellVolumeFraction C (Aᶜ.indicator (1 : (Fin 3 → ℝ) → ℝ)) = 1 := by
  rw [cellVolumeFraction_indicator_eq hA, cellVolumeFraction_indicator_eq hA.compl, ← mul_add]
  have hdisj : Disjoint (C ∩ A) (C ∩ Aᶜ) := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2
  have hfin₁ : MeasureTheory.volume (C ∩ A) ≠ ⊤ :=
    ne_top_of_le_ne_top hC_top (measure_mono Set.inter_subset_left)
  have hfin₂ : MeasureTheory.volume (C ∩ Aᶜ) ≠ ⊤ :=
    ne_top_of_le_ne_top hC_top (measure_mono Set.inter_subset_left)
  rw [← measureReal_union hdisj (hC.inter hA.compl) hfin₁ hfin₂, Set.inter_union_compl]
  exact inv_mul_cancel₀ (ENNReal.toReal_pos hC_pos.ne' hC_top).ne'

/-- Strict interior volume-fraction bounds: if a measurable finite-measure cell `C` contains
positive-measure portions of both fluid A (`C ∩ A`) and fluid B (`C ∩ Aᶜ`), then
`cellVolumeFraction C (A.indicator 1) ∈ (0, 1)`. -/
theorem cellVolumeFraction_mem_Ioo_of_indicator {C A : Set (Fin 3 → ℝ)}
    (hC : MeasurableSet C) (hA : MeasurableSet A) (hC_top : MeasureTheory.volume C ≠ ⊤)
    (hCA : 0 < MeasureTheory.volume (C ∩ A)) (hCAc : 0 < MeasureTheory.volume (C ∩ Aᶜ)) :
    cellVolumeFraction C (A.indicator (1 : (Fin 3 → ℝ) → ℝ)) ∈ Set.Ioo 0 1 := by
  have hC_pos : 0 < MeasureTheory.volume C :=
    hCA.trans_le (measure_mono Set.inter_subset_left)
  have hC_real_pos : 0 < MeasureTheory.volume.real C := ENNReal.toReal_pos hC_pos.ne' hC_top
  have hCA_top : MeasureTheory.volume (C ∩ A) ≠ ⊤ :=
    ne_top_of_le_ne_top hC_top (measure_mono Set.inter_subset_left)
  have hCAc_top : MeasureTheory.volume (C ∩ Aᶜ) ≠ ⊤ :=
    ne_top_of_le_ne_top hC_top (measure_mono Set.inter_subset_left)
  have hposA : 0 < cellVolumeFraction C (A.indicator (1 : (Fin 3 → ℝ) → ℝ)) := by
    rw [cellVolumeFraction_indicator_eq hA]
    exact mul_pos (inv_pos.mpr hC_real_pos) (ENNReal.toReal_pos hCA.ne' hCA_top)
  have hposAc : 0 < cellVolumeFraction C (Aᶜ.indicator (1 : (Fin 3 → ℝ) → ℝ)) := by
    rw [cellVolumeFraction_indicator_eq hA.compl]
    exact mul_pos (inv_pos.mpr hC_real_pos) (ENNReal.toReal_pos hCAc.ne' hCAc_top)
  have hsum := cellVolumeFraction_add_compl hC hC_pos hC_top hA
  exact ⟨hposA, by linarith⟩

/-- Volume-fraction bounds specialized to a uniform Cartesian cell `cartesianCell h i j k`
(`h > 0`). -/
theorem cellVolumeFraction_cartesianCell_mem_Icc {h : ℝ} (hh : 0 < h) (i j k : ℤ)
    {A : Set (Fin 3 → ℝ)} (hA : MeasurableSet A) :
    cellVolumeFraction (cartesianCell h i j k) (A.indicator (1 : (Fin 3 → ℝ) → ℝ)) ∈
      Set.Icc 0 1 :=
  cellVolumeFraction_mem_Icc_of_indicator
    (by rw [volume_cartesianCell hh]; exact ENNReal.ofReal_pos.mpr (pow_pos hh 3))
    (by rw [volume_cartesianCell hh]; exact ENNReal.ofReal_ne_top) hA

/-- Cubic stencil index set
`S_{i,j,k}^m = {(i', j', k') : |i - i'| ≤ m, |j - j'| ≤ m, |k - k'| ≤ m}` of margin `m : ℕ`
centered at `(i, j, k)`. -/
def stencilIndices (m : ℕ) (i j k : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc (i - m) (i + m) ×ˢ (Finset.Icc (j - m) (j + m) ×ˢ Finset.Icc (k - m) (k + m))

lemma stencilIndices_def (m : ℕ) (i j k : ℤ) :
    stencilIndices m i j k =
      Finset.Icc (i - m) (i + m) ×ˢ
        (Finset.Icc (j - m) (j + m) ×ˢ Finset.Icc (k - m) (k + m)) := by rfl

@[simp, grind =] lemma mem_stencilIndices_iff (m : ℕ) (i j k i' j' k' : ℤ) :
    (i', j', k') ∈ stencilIndices m i j k ↔
      |i - i'| ≤ (m : ℤ) ∧ |j - j'| ≤ (m : ℤ) ∧ |k - k'| ≤ (m : ℤ) := by
  simp only [stencilIndices_def, Finset.mem_product, Finset.mem_Icc, abs_le]; omega

/-- Exact cardinality `(2 * m + 1) ^ 3` of the cubic stencil `S_{i,j,k}^m` of margin `m`. -/
theorem card_stencilIndices (m : ℕ) (i j k : ℤ) :
    (stencilIndices m i j k).card = (2 * m + 1) ^ 3 := by
  have hline : ∀ c : ℤ, (Finset.Icc (c - m) (c + m)).card = 2 * m + 1 := fun c ↦ by
    rw [Int.card_Icc]; omega
  simp only [stencilIndices_def, Finset.card_product, hline]; ring

/-- For margin `m = 1`, the cubic stencil contains `3 ^ 3 = 27` cells. -/
theorem card_stencilIndices_one (i j k : ℤ) : (stencilIndices 1 i j k).card = 3 ^ 3 :=
  card_stencilIndices 1 i j k

/-- Witness showing that for margin `m = 2`, the stencil cardinality is `125 ≠ 2 ^ 3`. -/
theorem card_stencilIndices_two_ne_two_pow_three :
    (stencilIndices 2 0 0 0).card = 125 ∧ (stencilIndices 2 0 0 0).card ≠ 2 ^ 3 := by
  rw [card_stencilIndices]; norm_num

/-- For every margin `m : ℕ` and center `(i, j, k)`, `(stencilIndices m i j k).card ≠ m ^ 3`. -/
theorem card_stencilIndices_ne_pow_three (m : ℕ) (i j k : ℤ) :
    (stencilIndices m i j k).card ≠ m ^ 3 := by
  rw [card_stencilIndices]
  exact (Nat.pow_lt_pow_left (by omega : m < 2 * m + 1) (by decide : 3 ≠ 0)).ne'

end MeshAndVolumeFractions

/-! ### 2. Neural Network Architecture, ReLU `minmod`, `L = 5` Network, and Loss Functionals -/

section NeuralArchitectureAndLoss

/-- Intermediate hidden-layer state `x_k` (`x_0 = x`, `x_ℓ = ρ(A_ℓ x_{ℓ-1} + b_ℓ)`) along an
`ANNChain` evaluated at activation `ρ`. -/
def chainHiddenState : {m n : ℕ} → (c : NeuralNetwork.ANNChain m n) → (ℝ → ℝ) →
    (Fin m → ℝ) → (k : ℕ) → Fin (c.dimAt k) → ℝ
  | _, _, .single _, _, x, 0 => x
  | _, _, .single _, _, _, _ + 1 => 0
  | _, _, .cons _ _, _, x, 0 => x
  | _, _, .cons head tail, ρ, x, k + 1 =>
      chainHiddenState tail ρ (NeuralNetwork.multidimAct ρ (head.eval x)) k

/-- Base case `k = 0` of `chainHiddenState`: `x_0 = x`. -/
@[simp] theorem chainHiddenState_zero {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (ρ : ℝ → ℝ)
    (x : Fin m → ℝ) : chainHiddenState c ρ x 0 = x := by cases c <;> rfl

/-- Hidden-layer recurrence `x_{k+1} = ρ(A_{k+1} x_k + b_{k+1})` for `k + 1 < c.length`. -/
theorem chainHiddenState_succ_of_lt {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (ρ : ℝ → ℝ)
    (x : Fin m → ℝ) {k : ℕ} (hk : k + 1 < c.length) :
    chainHiddenState c ρ x (k + 1) =
      NeuralNetwork.multidimAct ρ ((c.layerAt k).eval (chainHiddenState c ρ x k)) := by
  induction c generalizing k with
  | single _ => simp only [NeuralNetwork.ANNChain.length_single] at hk; omega
  | cons head tail ih =>
    cases k with
    | zero => cases tail <;> rfl
    | succ k' =>
      simp only [NeuralNetwork.ANNChain.length_cons] at hk
      exact ih (NeuralNetwork.multidimAct ρ (head.eval x)) (by omega)

/-- Evaluating layer `k` (`k + 1 = c.length`) on `chainHiddenState c ρ x k` recovers
`c.realize ρ x`. -/
theorem realize_chain_eq_layerAt {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (ρ : ℝ → ℝ)
    (x : Fin m → ℝ) {k : ℕ} (hk : k + 1 = c.length) :
    c.realize ρ x =
      NeuralNetwork.castVec ((congrArg c.dimAt hk).trans c.dimAt_length).symm
        ((c.layerAt k).eval (chainHiddenState c ρ x k)) := by
  induction c generalizing k with
  | single _ =>
    have hk0 : k = 0 := by simp only [NeuralNetwork.ANNChain.length_single] at hk; omega
    subst hk0; rfl
  | cons head tail ih =>
    cases k with
    | zero =>
      have hlen := tail.one_le_length
      simp only [NeuralNetwork.ANNChain.length_cons] at hk; omega
    | succ k' =>
      simp only [NeuralNetwork.ANNChain.length_cons] at hk
      exact ih (NeuralNetwork.multidimAct ρ (head.eval x)) (Nat.succ.inj hk)

/-- Hidden-layer state `x_k` of a bundled `ANN` under scalar activation `ρ`. -/
def annHiddenState (Φ : NeuralNetwork.ANN) (ρ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) (k : ℕ) :
    Fin (Φ.dimAt k) → ℝ :=
  chainHiddenState Φ.chain ρ x k

lemma annHiddenState_def (Φ : NeuralNetwork.ANN) (ρ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) (k : ℕ) :
    annHiddenState Φ ρ x k = chainHiddenState Φ.chain ρ x k := by rfl

@[simp] theorem annHiddenState_zero (Φ : NeuralNetwork.ANN) (ρ : ℝ → ℝ)
    (x : Fin Φ.inDim → ℝ) : annHiddenState Φ ρ x 0 = x := by
  exact chainHiddenState_zero Φ.chain ρ x

/-- Hidden-layer recurrence `x_{k+1} = ρ(A_{k+1} x_k + b_{k+1})` for `k + 1 < Φ.length`. -/
theorem annHiddenState_succ_of_lt (Φ : NeuralNetwork.ANN) (ρ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ)
    {k : ℕ} (hk : k + 1 < Φ.length) :
    annHiddenState Φ ρ x (k + 1) =
      NeuralNetwork.multidimAct ρ ((Φ.layerAt k).eval (annHiddenState Φ ρ x k)) := by
  exact chainHiddenState_succ_of_lt Φ.chain ρ x hk

/-- Output realization of any bundled `ANN` equals its final affine layer applied to the last
hidden state `annHiddenState Φ ρ x (Φ.length - 1)`. -/
theorem realize_ann_eq_layerAt_last (Φ : NeuralNetwork.ANN) (ρ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    Φ.realize ρ x =
      NeuralNetwork.castVec
        ((congrArg Φ.dimAt (Nat.sub_add_cancel Φ.one_le_length)).trans Φ.chain.dimAt_length).symm
        ((Φ.layerAt (Φ.length - 1)).eval (annHiddenState Φ ρ x (Φ.length - 1))) := by
  exact realize_chain_eq_layerAt Φ.chain ρ x (Nat.sub_add_cancel Φ.one_le_length)

/-- Sign-and-magnitude characterization of the two-argument `minmod` slope limiter:
`minmod a b = if a * b ≤ 0 then 0 else min |a| |b| * Real.sign a`. -/
theorem minmod_eq_ite_sign (a b : ℝ) :
    NumericalAnalysis.FiniteVolume.minmod a b =
      if a * b ≤ 0 then 0 else min |a| |b| * Real.sign a := by
  rw [NumericalAnalysis.FiniteVolume.minmod_def]
  split_ifs with hp hab₁ hn hab₂ hab₃
  · exact absurd (mul_pos hp.1 hp.2) (not_lt.mpr hab₁)
  · rw [abs_of_pos hp.1, abs_of_pos hp.2, Real.sign_of_pos hp.1, mul_one]
  · exact absurd (mul_pos_of_neg_of_neg hn.1 hn.2) (not_lt.mpr hab₂)
  · rw [abs_of_neg hn.1, abs_of_neg hn.2, Real.sign_of_neg hn.1, min_neg_neg]; ring
  · rfl
  · exfalso
    rcases mul_pos_iff.mp (not_le.mp hab₃) with hpos | hneg
    · exact hp hpos
    · exact hn hneg

/-- Exact ReLU decomposition of the two-argument `minmod` slope limiter:
`minmod a b = relu (a - relu (a - b)) - relu (-a - relu (b - a))`. -/
theorem minmod_eq_relu_expr (a b : ℝ) :
    NumericalAnalysis.FiniteVolume.minmod a b =
      NeuralNetwork.relu (a - NeuralNetwork.relu (a - b)) -
        NeuralNetwork.relu (-a - NeuralNetwork.relu (b - a)) := by
  rw [NumericalAnalysis.FiniteVolume.minmod_def, NeuralNetwork.relu_def,
    NeuralNetwork.relu_def, NeuralNetwork.relu_def, NeuralNetwork.relu_def]
  rcases le_total a b with hab | hab
  · rw [max_eq_right (sub_nonpos.mpr hab), sub_zero, max_eq_left (sub_nonneg.mpr hab),
      show -a - (b - a) = -b by ring]
    split_ifs with hp hn
    · rw [max_eq_left hp.1.le, max_eq_right (neg_nonpos.mpr hp.2.le), sub_zero, min_eq_left hab]
    · rw [max_eq_right hn.1.le, max_eq_left (neg_nonneg.mpr hn.2.le), zero_sub, neg_neg,
        max_eq_right hab]
    · have ha : a ≤ 0 := le_of_not_gt fun h ↦ hp ⟨h, h.trans_le hab⟩
      have hb : 0 ≤ b := le_of_not_gt fun h ↦ hn ⟨hab.trans_lt h, h⟩
      rw [max_eq_right ha, max_eq_right (neg_nonpos.mpr hb), sub_zero]
  · rw [max_eq_left (sub_nonneg.mpr hab), sub_sub_cancel, max_eq_right (sub_nonpos.mpr hab),
      sub_zero]
    split_ifs with hp hn
    · rw [max_eq_left hp.2.le, max_eq_right (neg_nonpos.mpr hp.1.le), sub_zero, min_eq_right hab]
    · rw [max_eq_right hn.2.le, max_eq_left (neg_nonneg.mpr hn.1.le), zero_sub, neg_neg,
        max_eq_left hab]
    · have hb : b ≤ 0 := le_of_not_gt fun h ↦ hp ⟨h.trans_le hab, h⟩
      have ha : 0 ≤ a := le_of_not_gt fun h ↦ hn ⟨h, hab.trans_lt h⟩
      rw [max_eq_right hb, max_eq_right (neg_nonpos.mpr ha), sub_zero]

/-- First hidden affine layer (`2 → 4`) of the ReLU `minmod` network. -/
def minmodLayer1 : NeuralNetwork.AffineLayer 2 4 where
  weight := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 1, 0 => -1 | 2, 0 => 1 | 2, 1 => -1 | 3, 0 => -1 | 3, 1 => 1 | _, _ => 0
  bias := 0

/-- Second hidden affine layer (`4 → 2`) of the ReLU `minmod` network. -/
def minmodLayer2 : NeuralNetwork.AffineLayer 4 2 where
  weight := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => -1 | 1, 0 => -1 | 1, 1 => 1 | 1, 3 => -1 | _, _ => 0
  bias := 0

/-- Output affine layer (`2 → 1`) of the ReLU `minmod` network. -/
def minmodLayer3 : NeuralNetwork.AffineLayer 2 1 where
  weight := Matrix.of fun _ j ↦ if j = (0 : Fin 2) then 1 else -1
  bias := 0

private lemma minmodLayer1_eval (a b : ℝ) : minmodLayer1.eval ![a, b] = ![a, -a, a - b, b - a] := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, minmodLayer1] <;> ring

private lemma minmodLayer2_eval (u₀ u₁ u₂ u₃ : ℝ) :
    minmodLayer2.eval ![u₀, u₁, u₂, u₃] = ![u₀ - u₁ - u₂, -u₀ + u₁ - u₃] := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, minmodLayer2] <;> ring

private lemma minmodLayer3_eval (v₀ v₁ : ℝ) : minmodLayer3.eval ![v₀, v₁] = ![v₀ - v₁] := by
  ext i; fin_cases i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, minmodLayer3]; ring

/-- Explicit depth-3 ReLU neural network (`[2, 4, 2, 1]`) realizing `minmod a b`. -/
@[expose] def minmodReluANN : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.mk 2 1
    (NeuralNetwork.ANNChain.cons minmodLayer1
      (NeuralNetwork.ANNChain.cons minmodLayer2 (NeuralNetwork.ANNChain.single minmodLayer3)))

lemma minmodReluANN_def :
    minmodReluANN =
      NeuralNetwork.ANN.mk 2 1
        (NeuralNetwork.ANNChain.cons minmodLayer1
          (NeuralNetwork.ANNChain.cons minmodLayer2
            (NeuralNetwork.ANNChain.single minmodLayer3))) := by rfl

@[simp] lemma inDim_minmodReluANN : minmodReluANN.inDim = 2 := by rfl
@[simp] lemma outDim_minmodReluANN : minmodReluANN.outDim = 1 := by rfl
@[simp] lemma length_minmodReluANN : minmodReluANN.length = 3 := by rfl
@[simp] lemma dims_minmodReluANN : minmodReluANN.dims = [2, 4, 2, 1] := by rfl
@[simp] lemma paramCount_minmodReluANN : minmodReluANN.paramCount = 25 := by rfl

/-- `minmodReluANN` has strictly positive layer dimensions. -/
theorem hasPosDims_minmodReluANN : minmodReluANN.HasPosDims := by simp [minmodReluANN_def]

/-- Realizing `minmodReluANN` with `relu` on `![a, b]` computes `![minmod a b]` exactly. -/
@[simp, grind =] theorem realize_minmodReluANN (a b : ℝ) :
    minmodReluANN.realize NeuralNetwork.relu ![a, b] =
      ![NumericalAnalysis.FiniteVolume.minmod a b] := by
  rw [minmod_eq_relu_expr]
  change minmodLayer3.eval (NeuralNetwork.multidimAct NeuralNetwork.relu (minmodLayer2.eval
    (NeuralNetwork.multidimAct NeuralNetwork.relu (minmodLayer1.eval ![a, b])))) = _
  rw [minmodLayer1_eval]
  have hact1 : NeuralNetwork.multidimAct NeuralNetwork.relu ![a, -a, a - b, b - a] =
      ![NeuralNetwork.relu a, NeuralNetwork.relu (-a),
        NeuralNetwork.relu (a - b), NeuralNetwork.relu (b - a)] := by
    ext i; fin_cases i <;> rfl
  rw [hact1, minmodLayer2_eval]
  have hact2 : NeuralNetwork.multidimAct NeuralNetwork.relu
      ![NeuralNetwork.relu a - NeuralNetwork.relu (-a) - NeuralNetwork.relu (a - b),
        -NeuralNetwork.relu a + NeuralNetwork.relu (-a) - NeuralNetwork.relu (b - a)] =
      ![NeuralNetwork.relu (a - NeuralNetwork.relu (a - b)),
        NeuralNetwork.relu (-a - NeuralNetwork.relu (b - a))] := by
    have hid := NeuralNetwork.relu_sub_relu_neg a
    ext i; fin_cases i <;> dsimp
    · rw [hid]
    · rw [show -NeuralNetwork.relu a + NeuralNetwork.relu (-a) - NeuralNetwork.relu (b - a) =
        -a - NeuralNetwork.relu (b - a) by linarith]
  rw [hact2, minmodLayer3_eval]

/-- Dimension-transported `realizeAt` evaluation of `minmodReluANN` on `![a, b]`. -/
theorem realizeAt_minmodReluANN (a b : ℝ) :
    minmodReluANN.realizeAt NeuralNetwork.relu inDim_minmodReluANN outDim_minmodReluANN
        ![a, b] 0 =
      NumericalAnalysis.FiniteVolume.minmod a b := by
  exact (congr_fun (minmodReluANN.realizeAt_rfl NeuralNetwork.relu ![a, b]) (0 : Fin 1)).trans
    (by rw [realize_minmodReluANN]; rfl)

section VofmlArchitecture

variable (L₁ : NeuralNetwork.AffineLayer 28 50) (L₂ : NeuralNetwork.AffineLayer 50 50)
  (L₃ : NeuralNetwork.AffineLayer 50 50) (L₄ : NeuralNetwork.AffineLayer 50 50)
  (L₅ : NeuralNetwork.AffineLayer 50 1)

/-- Concrete `L = 5` neural network architecture with input dimension `28`, hidden widths
`50, 50, 50, 50`, and output dimension `1`. -/
def mkVofmlANN : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.mk 28 1
    (NeuralNetwork.ANNChain.cons L₁ (NeuralNetwork.ANNChain.cons L₂
      (NeuralNetwork.ANNChain.cons L₃ (NeuralNetwork.ANNChain.cons L₄
        (NeuralNetwork.ANNChain.single L₅)))))

lemma mkVofmlANN_def :
    mkVofmlANN L₁ L₂ L₃ L₄ L₅ =
      NeuralNetwork.ANN.mk 28 1
        (NeuralNetwork.ANNChain.cons L₁ (NeuralNetwork.ANNChain.cons L₂
          (NeuralNetwork.ANNChain.cons L₃ (NeuralNetwork.ANNChain.cons L₄
            (NeuralNetwork.ANNChain.single L₅))))) := by rfl

@[simp] lemma inDim_mkVofmlANN : (mkVofmlANN L₁ L₂ L₃ L₄ L₅).inDim = 28 := by rfl
@[simp] lemma outDim_mkVofmlANN : (mkVofmlANN L₁ L₂ L₃ L₄ L₅).outDim = 1 := by rfl
@[simp] lemma length_mkVofmlANN : (mkVofmlANN L₁ L₂ L₃ L₄ L₅).length = 5 := by rfl
@[simp] lemma dims_mkVofmlANN : (mkVofmlANN L₁ L₂ L₃ L₄ L₅).dims = [28, 50, 50, 50, 50, 1] := by
  rfl

/-- Exact trainable parameter count `9151` of the five-layer `[28, 50, 50, 50, 50, 1]`
architecture (`50*29 + 50*51 + 50*51 + 50*51 + 1*51 = 9151`). -/
@[simp, grind =] theorem paramCount_mkVofmlANN :
    (mkVofmlANN L₁ L₂ L₃ L₄ L₅).paramCount = 9151 := by
  simp only [mkVofmlANN_def, NeuralNetwork.ANN.paramCount_mk,
    NeuralNetwork.ANNChain.paramCount_cons, NeuralNetwork.ANNChain.paramCount_single]

/-- Every `mkVofmlANN` network has strictly positive layer dimensions. -/
theorem hasPosDims_mkVofmlANN : (mkVofmlANN L₁ L₂ L₃ L₄ L₅).HasPosDims := by
  simp [mkVofmlANN_def]

/-- The input dimension `28` of `mkVofmlANN` equals the `m = 1` stencil size `27` plus `1`. -/
theorem inDim_mkVofmlANN_eq_card_stencilIndices_succ (i j k : ℤ) :
    (mkVofmlANN L₁ L₂ L₃ L₄ L₅).inDim = (stencilIndices 1 i j k).card + 1 := by
  rw [inDim_mkVofmlANN, card_stencilIndices_one]; norm_num

end VofmlArchitecture

/-- Non-degenerate explicit inhabitant of the `L = 5` `[28, 50, 50, 50, 50, 1]` architecture. -/
def sampleVofmlANN : NeuralNetwork.ANN :=
  mkVofmlANN
    ⟨Matrix.of fun i j ↦ if i.val = j.val then 1 else 0, fun _ ↦ 0⟩
    ⟨1, fun _ ↦ 0⟩ ⟨1, fun _ ↦ 0⟩ ⟨1, fun _ ↦ 0⟩
    ⟨Matrix.of fun _ j ↦ if j.val = 0 then 1 else 0, fun _ ↦ 0⟩

lemma sampleVofmlANN_def :
    sampleVofmlANN =
      mkVofmlANN
        ⟨Matrix.of fun i j ↦ if i.val = j.val then 1 else 0, fun _ ↦ 0⟩
        ⟨1, fun _ ↦ 0⟩ ⟨1, fun _ ↦ 0⟩ ⟨1, fun _ ↦ 0⟩
        ⟨Matrix.of fun _ j ↦ if j.val = 0 then 1 else 0, fun _ ↦ 0⟩ := by rfl

@[simp] lemma inDim_sampleVofmlANN : sampleVofmlANN.inDim = 28 := by rfl
@[simp] lemma outDim_sampleVofmlANN : sampleVofmlANN.outDim = 1 := by rfl
@[simp] lemma length_sampleVofmlANN : sampleVofmlANN.length = 5 := by rfl
@[simp] lemma dims_sampleVofmlANN : sampleVofmlANN.dims = [28, 50, 50, 50, 50, 1] := by rfl
@[simp] lemma paramCount_sampleVofmlANN : sampleVofmlANN.paramCount = 9151 := by
  rw [sampleVofmlANN_def]; exact paramCount_mkVofmlANN _ _ _ _ _

/-- `sampleVofmlANN` has strictly positive layer dimensions. -/
theorem hasPosDims_sampleVofmlANN : sampleVofmlANN.HasPosDims := by
  rw [sampleVofmlANN_def]; exact hasPosDims_mkVofmlANN _ _ _ _ _

/-- `sampleVofmlANN` has depth `5`, positive dimensions, and `9151` trainable parameters. -/
theorem sampleVofmlANN_spec :
    sampleVofmlANN.length = 5 ∧ sampleVofmlANN.HasPosDims ∧ sampleVofmlANN.paramCount = 9151 :=
  ⟨length_sampleVofmlANN, hasPosDims_sampleVofmlANN, paramCount_sampleVofmlANN⟩

/-- Finite labeled dataset `{ (z, target z) : z ∈ Dinp }` from input samples and exact flux. -/
noncomputable def trainingDataset {d : ℕ} (Dinp : Finset (Fin d → ℝ))
    (target : (Fin d → ℝ) → ℝ) : Finset ((Fin d → ℝ) × ℝ) :=
  by classical exact Dinp.image fun z ↦ (z, target z)

lemma trainingDataset_def {d : ℕ} (Dinp : Finset (Fin d → ℝ)) (target : (Fin d → ℝ) → ℝ) :
    trainingDataset Dinp target =
      by classical exact Dinp.image fun z ↦ (z, target z) := by rfl

@[simp, grind =] lemma mem_trainingDataset_iff {d : ℕ} (Dinp : Finset (Fin d → ℝ))
    (target : (Fin d → ℝ) → ℝ) (p : (Fin d → ℝ) × ℝ) :
    p ∈ trainingDataset Dinp target ↔ ∃ z ∈ Dinp, (z, target z) = p := by
  classical simp [trainingDataset_def]

/-- Finite dataset of target outputs `{ target z : z ∈ Dinp } ⊆ ℝ` associated with `Dinp`. -/
noncomputable def datasetOutputs {d : ℕ} (Dinp : Finset (Fin d → ℝ))
    (target : (Fin d → ℝ) → ℝ) : Finset ℝ :=
  by classical exact Dinp.image target

lemma datasetOutputs_def {d : ℕ} (Dinp : Finset (Fin d → ℝ)) (target : (Fin d → ℝ) → ℝ) :
    datasetOutputs Dinp target = by classical exact Dinp.image target := by rfl

@[simp, grind =] lemma mem_datasetOutputs_iff {d : ℕ} (Dinp : Finset (Fin d → ℝ))
    (target : (Fin d → ℝ) → ℝ) (γ : ℝ) :
    γ ∈ datasetOutputs Dinp target ↔ ∃ z ∈ Dinp, target z = γ := by
  classical simp [datasetOutputs_def]

/-- Whenever `target z ∈ [0, 1]` for every `z ∈ Dinp`, the output dataset `datasetOutputs` lies in
`[0, 1]`. -/
theorem datasetOutputs_subset_Icc {d : ℕ} {Dinp : Finset (Fin d → ℝ)}
    {target : (Fin d → ℝ) → ℝ}
    (htarget : ∀ z ∈ Dinp, target z ∈ Set.Icc (0 : ℝ) 1) :
    (datasetOutputs Dinp target : Set ℝ) ⊆ Set.Icc 0 1 := by
  intro γ hγ
  rw [Finset.mem_coe, mem_datasetOutputs_iff] at hγ
  rcases hγ with ⟨z, hz, rfl⟩
  exact htarget z hz

/-- Whenever every input vector in `Dinp` has coordinates in `[0, 1]` and every exact flux value
`target z` lies in `[0, 1]`, every labeled pair `p ∈ trainingDataset Dinp target` has all input
coordinates and target output in `[0, 1]`. -/
theorem trainingDataset_mem_Icc {d : ℕ} {Dinp : Finset (Fin d → ℝ)}
    {target : (Fin d → ℝ) → ℝ}
    (hDinp : ∀ z ∈ Dinp, ∀ i : Fin d, z i ∈ Set.Icc (0 : ℝ) 1)
    (htarget : ∀ z ∈ Dinp, target z ∈ Set.Icc (0 : ℝ) 1)
    {p : (Fin d → ℝ) × ℝ} (hp : p ∈ trainingDataset Dinp target) :
    (∀ i : Fin d, p.1 i ∈ Set.Icc (0 : ℝ) 1) ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [mem_trainingDataset_iff] at hp
  rcases hp with ⟨z, hz, rfl⟩
  exact ⟨hDinp z hz, htarget z hz⟩

/-- Mean squared error (MSE) loss functional over a finite dataset `D ⊆ ℝ^d × ℝ`. -/
noncomputable def mseLoss {d : ℕ} (D : Finset ((Fin d → ℝ) × ℝ)) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  (D.card : ℝ)⁻¹ * ∑ p ∈ D, (f p.1 - p.2) ^ 2

lemma mseLoss_def {d : ℕ} (D : Finset ((Fin d → ℝ) × ℝ)) (f : (Fin d → ℝ) → ℝ) :
    mseLoss D f = (D.card : ℝ)⁻¹ * ∑ p ∈ D, (f p.1 - p.2) ^ 2 := by rfl

/-- Mean absolute error (MAE) loss functional over a finite dataset `D ⊆ ℝ^d × ℝ`. -/
noncomputable def maeLoss {d : ℕ} (D : Finset ((Fin d → ℝ) × ℝ)) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  (D.card : ℝ)⁻¹ * ∑ p ∈ D, |f p.1 - p.2|

lemma maeLoss_def {d : ℕ} (D : Finset ((Fin d → ℝ) × ℝ)) (f : (Fin d → ℝ) → ℝ) :
    maeLoss D f = (D.card : ℝ)⁻¹ * ∑ p ∈ D, |f p.1 - p.2| := by rfl

/-- Rewriting `mseLoss` on `trainingDataset Dinp target` as an average over `Dinp`. -/
theorem mseLoss_trainingDataset {d : ℕ} (Dinp : Finset (Fin d → ℝ))
    (target f : (Fin d → ℝ) → ℝ) :
    mseLoss (trainingDataset Dinp target) f =
      (Dinp.card : ℝ)⁻¹ * ∑ z ∈ Dinp, (f z - target z) ^ 2 := by
  classical
  have hinj : Function.Injective (fun z : Fin d → ℝ ↦ (z, target z)) :=
    fun _ _ h ↦ (Prod.mk.inj h).1
  rw [mseLoss_def, trainingDataset_def, Finset.card_image_of_injective _ hinj,
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]

/-- Rewriting `maeLoss` on `trainingDataset Dinp target` as an average over `Dinp`. -/
theorem maeLoss_trainingDataset {d : ℕ} (Dinp : Finset (Fin d → ℝ))
    (target f : (Fin d → ℝ) → ℝ) :
    maeLoss (trainingDataset Dinp target) f =
      (Dinp.card : ℝ)⁻¹ * ∑ z ∈ Dinp, |f z - target z| := by
  classical
  have hinj : Function.Injective (fun z : Fin d → ℝ ↦ (z, target z)) :=
    fun _ _ h ↦ (Prod.mk.inj h).1
  rw [maeLoss_def, trainingDataset_def, Finset.card_image_of_injective _ hinj,
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]

/-- Nonnegativity of `mseLoss`. -/
theorem mseLoss_nonneg {d : ℕ} (D : Finset ((Fin d → ℝ) × ℝ)) (f : (Fin d → ℝ) → ℝ) :
    0 ≤ mseLoss D f := by
  rw [mseLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `maeLoss`. -/
theorem maeLoss_nonneg {d : ℕ} (D : Finset ((Fin d → ℝ) × ℝ)) (f : (Fin d → ℝ) → ℝ) :
    0 ≤ maeLoss D f := by
  rw [maeLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- On a nonempty dataset, `mseLoss D f = 0` iff `f` matches every target output in `D`. -/
theorem mseLoss_eq_zero_iff {d : ℕ} {D : Finset ((Fin d → ℝ) × ℝ)} (hD : D.Nonempty)
    (f : (Fin d → ℝ) → ℝ) : mseLoss D f = 0 ↔ ∀ p ∈ D, f p.1 = p.2 := by
  have hcard : (0 : ℝ) < D.card := Nat.cast_pos.mpr hD.card_pos
  rw [mseLoss_def, mul_eq_zero, inv_eq_zero, or_iff_right hcard.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- On a nonempty dataset, `maeLoss D f = 0` iff `f` matches every target output in `D`. -/
theorem maeLoss_eq_zero_iff {d : ℕ} {D : Finset ((Fin d → ℝ) × ℝ)} (hD : D.Nonempty)
    (f : (Fin d → ℝ) → ℝ) : maeLoss D f = 0 ↔ ∀ p ∈ D, f p.1 = p.2 := by
  have hcard : (0 : ℝ) < D.card := Nat.cast_pos.mpr hD.card_pos
  rw [maeLoss_def, mul_eq_zero, inv_eq_zero, or_iff_right hcard.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp [sub_eq_zero]

/-- Cauchy–Schwarz inequality relating MAE and MSE on any nonempty finite dataset:
`maeLoss D f ^ 2 ≤ mseLoss D f`. -/
theorem sq_maeLoss_le_mseLoss {d : ℕ} {D : Finset ((Fin d → ℝ) × ℝ)} (hD : D.Nonempty)
    (f : (Fin d → ℝ) → ℝ) : maeLoss D f ^ 2 ≤ mseLoss D f := by
  have hcard : (0 : ℝ) < D.card := Nat.cast_pos.mpr hD.card_pos
  rw [maeLoss_def, mseLoss_def, mul_pow, inv_pow]
  have hcs := sq_sum_le_card_mul_sum_sq (s := D) (f := fun p ↦ |f p.1 - p.2|)
  have hsq : ∑ p ∈ D, |f p.1 - p.2| ^ 2 = ∑ p ∈ D, (f p.1 - p.2) ^ 2 :=
    Finset.sum_congr rfl fun p _ ↦ sq_abs _
  rw [hsq] at hcs
  calc ((D.card : ℝ) ^ 2)⁻¹ * (∑ p ∈ D, |f p.1 - p.2|) ^ 2
      ≤ ((D.card : ℝ) ^ 2)⁻¹ * ((D.card : ℝ) * ∑ p ∈ D, (f p.1 - p.2) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (D.card : ℝ)⁻¹ * ∑ p ∈ D, (f p.1 - p.2) ^ 2 := by field_simp [hcard.ne']

end NeuralArchitectureAndLoss

end Papers.arxiv_2507_05218
