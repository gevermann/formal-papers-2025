module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Le Digabel, Antoine
   Lesage-Landry, Ludovic Salomon, Christophe Tribes, "Efficient search strategies for
   constrained multiobjective blackbox optimization", arXiv:2504.02986 (v1),
   https://arxiv.org/abs/2504.02986v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Hypervolume

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypervolume Normalization, Hadamard Scaling, and Convergence/Data Profiles

This module formalizes under standard Lean axioms the hypervolume-based Pareto front normalization,
Hadamard scaling transformations, convergence test, and multiobjective data/convergence profiles
from Section 7 of Le Digabel, Lesage-Landry, Salomon, and Tribes, `arXiv:2504.02986v1`.

## Main declarations

- **Hypervolume filtering and ideal/nadir bounds**: `hypervolume_filter_not_ref_le`, `approxIdeal`,
  `approxNadir`, `approxIdeal_le`, `le_approxNadir`.
- **Hadamard normalization and partial-degeneracy analysis**: `paperHadamardTransform`,
  `coordHadamardTransform`, `paperHadamardTransform_eq_coordHadamardTransform`,
  `partialDegenerateFront`, `partialDegenerateFront_properties`.
- **Normalized hypervolume and convergence/data profiles**: `normalizedHypervolume`,
  `approxIdeal_lt_approxNadir_of_ref_hypervolume_pos`, `normalizedHypervolume_eq_hypervolume_div`,
  `normalizedHypervolume_mono_of_forall_exists_le`, `normalizedHypervolume_mem_Icc`,
  `normalizedHypervolume_eq_zero_iff`, `IsSolvedWithTolerance`, `dataProfileFraction`,
  `dataProfileFraction_mem_Icc`, `dataProfileFraction_mono_budget`,
  `biobjectiveHypervolume_witness`.

## Source correspondence

- Section 7 (`main.tex:980–1004, 1098–1101`):
  `hypervolume_filter_not_ref_le`, `approxIdeal`, `approxNadir`, `paperHadamardTransform`,
  `coordHadamardTransform`, `partialDegenerateFront`, `normalizedHypervolume`,
  `IsSolvedWithTolerance`, `dataProfileFraction`.

## Formalization Notes

- In Section 7 (`arXiv:2504.02986v1`, lines 991–995), `T(y)` tests the vector inequality
  `ỹ^{N,p} ≠ ỹ^{I,p}` before applying Hadamard division by `ỹ^{N,p} - ỹ^{I,p}`. For `m ≥ 3`, a
  pairwise non-dominated front `Y^p` can satisfy `ỹ^{N,p} ≠ ỹ^{I,p}` while having
  `ỹ^{N,p}_i = ỹ^{I,p}_i` in some coordinate `i` (`partialDegenerateFront`), giving a zero
  component in `ỹ^{N,p} - ỹ^{I,p}` and zero `m`-dimensional reference hypervolume unless
  `∀ i, ỹ^{I,p}_i < ỹ^{N,p}_i` (which holds whenever `0 < HV(T(Y^p), T(ỹ^{N,p}))`, proved in
  `approxIdeal_lt_approxNadir_of_ref_hypervolume_pos`). Both `paperHadamardTransform` and
  `coordHadamardTransform` are formalized and proved equal under `∀ i, yI i < yN i`.
-/

public section

namespace Papers.arxiv_2504_02986

/-! ### Hypervolume normalization, Hadamard transformations, and convergence/data profiles -/

section HypervolumeProfiles

variable {m : ℕ}

/-- Removing objective vectors dominated by or equal to `ref` (`ref ≤ y`) in positive objective
dimension `[NeZero m]` leaves `Multiobjective.hypervolume` unchanged. -/
theorem hypervolume_filter_not_ref_le [NeZero m] (Y : Finset (Fin m → ℝ)) (ref : Fin m → ℝ) :
    Multiobjective.hypervolume (Y.filter fun y ↦ ¬ ref ≤ y) ref =
      Multiobjective.hypervolume Y ref := by
  let Y' := Y.filter fun y ↦ ¬ ref ≤ y
  refine le_antisymm (Multiobjective.hypervolume_mono_subset (Finset.filter_subset _ Y) ref) ?_
  have hsub : Multiobjective.dominatedRegion Y ref ⊆
      Multiobjective.dominatedRegion Y' ref ∪ Set.Icc ref ref := fun z hz ↦ by
    obtain ⟨y, hy, hyz, hzref⟩ := Multiobjective.mem_dominatedRegion_iff.mp hz
    by_cases hrefy : ref ≤ y
    · exact Or.inr ⟨le_antisymm (hyz.trans hzref) hrefy ▸ hyz, hzref⟩
    · exact Or.inl (Multiobjective.mem_dominatedRegion_iff.mpr
        ⟨y, Finset.mem_filter.mpr ⟨hy, hrefy⟩, hyz, hzref⟩)
  have hpt : MeasureTheory.volume.real (Set.Icc ref ref) = 0 := by
    rw [← Multiobjective.dominatedRegion_singleton, ← Multiobjective.hypervolume_def,
      Multiobjective.hypervolume_singleton]
    exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin m)) (by simp)
  have hfin : MeasureTheory.volume
      (Multiobjective.dominatedRegion Y' ref ∪ Set.Icc ref ref) ≠ ⊤ :=
    (lt_of_le_of_lt (MeasureTheory.measure_union_le _ _)
      (ENNReal.add_lt_top.mpr ⟨Multiobjective.volume_dominatedRegion_lt_top Y' ref, by
        rw [Real.volume_Icc_pi]; exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top⟩)).ne
  calc Multiobjective.hypervolume Y ref
      ≤ MeasureTheory.volume.real (Multiobjective.dominatedRegion Y' ref ∪ Set.Icc ref ref) :=
        MeasureTheory.measureReal_mono hsub hfin
    _ ≤ Multiobjective.hypervolume Y' ref + MeasureTheory.volume.real (Set.Icc ref ref) :=
        MeasureTheory.measureReal_union_le _ _
    _ = Multiobjective.hypervolume Y' ref := by rw [hpt, add_zero]

/-- Approximated ideal objective vector `ỹ^{I,p}_i = min_{y ∈ Yp} y_i` of `Yp`. -/
@[expose, nolint defsWithUnderscore]
def approxIdeal (Yp : Finset (Fin m → ℝ)) (hYp : Yp.Nonempty) : Fin m → ℝ :=
  fun i ↦ Yp.inf' hYp fun y ↦ y i

/-- Definitional unfolding of `approxIdeal`. -/
theorem approxIdeal_def (Yp : Finset (Fin m → ℝ)) (hYp : Yp.Nonempty) :
    approxIdeal Yp hYp = fun i ↦ Yp.inf' hYp fun y ↦ y i := rfl

/-- Coordinate evaluation of `approxIdeal`. -/
@[simp, grind =]
theorem approxIdeal_apply (Yp : Finset (Fin m → ℝ)) (hYp : Yp.Nonempty) (i : Fin m) :
    approxIdeal Yp hYp i = Yp.inf' hYp fun y ↦ y i := rfl

/-- Approximated nadir objective vector `ỹ^{N,p}_i = max_{y ∈ Yp} y_i` of `Yp`. -/
@[expose, nolint defsWithUnderscore]
def approxNadir (Yp : Finset (Fin m → ℝ)) (hYp : Yp.Nonempty) : Fin m → ℝ :=
  fun i ↦ Yp.sup' hYp fun y ↦ y i

/-- Definitional unfolding of `approxNadir`. -/
theorem approxNadir_def (Yp : Finset (Fin m → ℝ)) (hYp : Yp.Nonempty) :
    approxNadir Yp hYp = fun i ↦ Yp.sup' hYp fun y ↦ y i := rfl

/-- Coordinate evaluation of `approxNadir`. -/
@[simp, grind =]
theorem approxNadir_apply (Yp : Finset (Fin m → ℝ)) (hYp : Yp.Nonempty) (i : Fin m) :
    approxNadir Yp hYp i = Yp.sup' hYp fun y ↦ y i := rfl

/-- Lower bound `approxIdeal Yp hYp ≤ y` for `y ∈ Yp`. -/
theorem approxIdeal_le {Yp : Finset (Fin m → ℝ)} (hYp : Yp.Nonempty) {y : Fin m → ℝ} (hy : y ∈ Yp) :
    approxIdeal Yp hYp ≤ y := fun i ↦ Finset.inf'_le (fun z ↦ z i) hy

/-- Upper bound `y ≤ approxNadir Yp hYp` for `y ∈ Yp`. -/
theorem le_approxNadir {Yp : Finset (Fin m → ℝ)} (hYp : Yp.Nonempty) {y : Fin m → ℝ} (hy : y ∈ Yp) :
    y ≤ approxNadir Yp hYp := fun i ↦ Finset.le_sup' (fun z ↦ z i) hy

/-- Vector-guarded Hadamard transformation `T(y)` dividing `(y - yI)` componentwise by `(yN - yI)`
when `yN ≠ yI` and returning `y - yI` when `yN = yI`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def paperHadamardTransform (yI yN y : Fin m → ℝ) : Fin m → ℝ :=
  @ite _ (yN ≠ yI) (Classical.propDecidable _)
    (fun i ↦ (y i - yI i) / (yN i - yI i)) (fun i ↦ y i - yI i)

/-- Definitional unfolding of `paperHadamardTransform`. -/
theorem paperHadamardTransform_def (yI yN y : Fin m → ℝ) :
    paperHadamardTransform yI yN y =
      @ite _ (yN ≠ yI) (Classical.propDecidable _)
        (fun i ↦ (y i - yI i) / (yN i - yI i)) (fun i ↦ y i - yI i) := rfl

/-- Evaluation of `paperHadamardTransform` when `yN ≠ yI`. -/
theorem paperHadamardTransform_of_ne {yI yN : Fin m → ℝ} (h : yN ≠ yI) (y : Fin m → ℝ) (i : Fin m) :
    paperHadamardTransform yI yN y i = (y i - yI i) / (yN i - yI i) :=
  congrFun (ite_eq_left (h := Classical.propDecidable _) h) i

/-- Evaluation of `paperHadamardTransform` when `yN = yI`. -/
theorem paperHadamardTransform_of_eq (yI y : Fin m → ℝ) (i : Fin m) :
    paperHadamardTransform yI yI y i = y i - yI i :=
  congrFun (ite_eq_right (h := Classical.propDecidable _) (not_not.mpr rfl)) i

/-- Coordinatewise-guarded Hadamard transformation dividing `(y i - yI i)` by `(yN i - yI i)` on
coordinates with `yN i ≠ yI i` and translating `y i - yI i` on constant coordinates. -/
@[expose, nolint defsWithUnderscore]
noncomputable def coordHadamardTransform (yI yN y : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ if yN i ≠ yI i then (y i - yI i) / (yN i - yI i) else y i - yI i

/-- Definitional unfolding of `coordHadamardTransform`. -/
theorem coordHadamardTransform_def (yI yN y : Fin m → ℝ) :
    coordHadamardTransform yI yN y =
      fun i ↦ if yN i ≠ yI i then (y i - yI i) / (yN i - yI i) else y i - yI i := rfl

/-- Coordinate evaluation of `coordHadamardTransform`. -/
@[simp, grind =]
theorem coordHadamardTransform_apply (yI yN y : Fin m → ℝ) (i : Fin m) :
    coordHadamardTransform yI yN y i =
      if yN i ≠ yI i then (y i - yI i) / (yN i - yI i) else y i - yI i := rfl

/-- `coordHadamardTransform` maps `yI` to `0`. -/
@[simp, grind =]
theorem coordHadamardTransform_ideal (yI yN : Fin m → ℝ) :
    coordHadamardTransform yI yN yI = 0 := by ext i; simp [coordHadamardTransform_apply]

/-- `paperHadamardTransform` maps `yI` to `0`. -/
@[simp, grind =]
theorem paperHadamardTransform_ideal (yI yN : Fin m → ℝ) :
    paperHadamardTransform yI yN yI = 0 := by
  ext i
  by_cases h : yN ≠ yI
  · simp [paperHadamardTransform_of_ne h]
  · push Not at h; subst h; simp [paperHadamardTransform_of_eq]

/-- Under strict spread `∀ i, yI i < yN i`, `paperHadamardTransform` equals
`coordHadamardTransform`. -/
theorem paperHadamardTransform_eq_coordHadamardTransform {yI yN : Fin m → ℝ}
    (h : ∀ i, yI i < yN i) : paperHadamardTransform yI yN = coordHadamardTransform yI yN := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext y i; exact i.elim0
  · have hne : yN ≠ yI := fun heq ↦ lt_irrefl _ (heq ▸ h ⟨0, hm⟩)
    ext y i
    rw [paperHadamardTransform_of_ne hne, coordHadamardTransform_apply, ite_eq_left (h i).ne']

/-- Under strict spread `∀ i, yI i < yN i`, `paperHadamardTransform yI yN yN = 1`. -/
theorem paperHadamardTransform_nadir {yI yN : Fin m → ℝ} (h : ∀ i, yI i < yN i) :
    paperHadamardTransform yI yN yN = 1 := by
  rw [paperHadamardTransform_eq_coordHadamardTransform h]
  ext i; have hne : yN i ≠ yI i := (h i).ne'
  rw [coordHadamardTransform_apply, ite_eq_left hne, div_self (sub_ne_zero.mpr hne), Pi.one_apply]

/-- Whenever `yI ≤ yN`, `coordHadamardTransform yI yN` strictly preserves componentwise `≤`. -/
theorem coordHadamardTransform_le_iff {yI yN : Fin m → ℝ} (h : yI ≤ yN) (y₁ y₂ : Fin m → ℝ) :
    coordHadamardTransform yI yN y₁ ≤ coordHadamardTransform yI yN y₂ ↔ y₁ ≤ y₂ := by
  refine forall_congr' fun i ↦ ?_
  rw [coordHadamardTransform_apply, coordHadamardTransform_apply]
  by_cases hne : yN i ≠ yI i
  · have hpos : 0 < yN i - yI i := sub_pos.mpr (lt_of_le_of_ne (h i) hne.symm)
    rw [ite_eq_left hne, ite_eq_left hne, div_le_div_iff_of_pos_right hpos, sub_le_sub_iff_right]
  · rw [ite_eq_right hne, ite_eq_right hne, sub_le_sub_iff_right]

/-- Under strict spread `∀ i, yI i < yN i`, `paperHadamardTransform yI yN` preserves `≤`. -/
theorem paperHadamardTransform_le_iff {yI yN : Fin m → ℝ} (h : ∀ i, yI i < yN i)
    (y₁ y₂ : Fin m → ℝ) :
    paperHadamardTransform yI yN y₁ ≤ paperHadamardTransform yI yN y₂ ↔ y₁ ≤ y₂ := by
  rw [paperHadamardTransform_eq_coordHadamardTransform h]
  exact coordHadamardTransform_le_iff (fun i ↦ (h i).le) y₁ y₂

/-- Under strict spread `∀ i, yI i < yN i`, `paperHadamardTransform yI yN` preserves `<`. -/
theorem paperHadamardTransform_lt_iff {yI yN : Fin m → ℝ} (h : ∀ i, yI i < yN i)
    (y₁ y₂ : Fin m → ℝ) :
    paperHadamardTransform yI yN y₁ < paperHadamardTransform yI yN y₂ ↔ y₁ < y₂ := by
  simp only [lt_iff_le_not_ge, paperHadamardTransform_le_iff h]

/-- Three-objective non-dominated Pareto front `{![0, 1, 5], ![1, 0, 5]}` exhibiting partial
ideal–nadir degeneracy (`yN ≠ yI` while `yN 2 = yI 2 = 5`). -/
@[nolint defsWithUnderscore]
noncomputable def partialDegenerateFront : Finset (Fin 3 → ℝ) := {![0, 1, 5], ![1, 0, 5]}

/-- Nonemptiness of `partialDegenerateFront`. -/
theorem partialDegenerateFront_nonempty : partialDegenerateFront.Nonempty :=
  ⟨![0, 1, 5], by simp [partialDegenerateFront]⟩

/-- `partialDegenerateFront` has cardinality `2`, is pairwise Pareto-incomparable, satisfies
`yN ≠ yI`, yet has `(yN - yI) 2 = 0` and zero 3D unnormalized and transformed reference
hypervolume. -/
theorem partialDegenerateFront_properties :
    let hYp := partialDegenerateFront_nonempty
    let yI := approxIdeal partialDegenerateFront hYp
    let yN := approxNadir partialDegenerateFront hYp
    let T := paperHadamardTransform yI yN
    partialDegenerateFront.card = 2 ∧
      Multiobjective.paretoFinset partialDegenerateFront id = partialDegenerateFront ∧
      yI = ![0, 0, 5] ∧ yN = ![1, 1, 5] ∧ yN ≠ yI ∧ yN 2 - yI 2 = 0 ∧
      Multiobjective.hypervolume partialDegenerateFront yN = 0 ∧
      Multiobjective.hypervolume
        (Multiobjective.objImageFinset partialDegenerateFront T) (T yN) = 0 := by
  have hmem0 : (![0, 1, 5] : Fin 3 → ℝ) ∈ partialDegenerateFront := by simp [partialDegenerateFront]
  have hmem1 : (![1, 0, 5] : Fin 3 → ℝ) ∈ partialDegenerateFront := by simp [partialDegenerateFront]
  have hcard : partialDegenerateFront.card = 2 :=
    Finset.card_pair fun h ↦ by have h0 := congrFun h 0; norm_num at h0
  have hpareto :
      Multiobjective.paretoFinset partialDegenerateFront id = partialDegenerateFront := by
    ext y; simp only [Multiobjective.mem_paretoFinset_iff, Multiobjective.isEfficient_iff,
      Finset.mem_coe, id_eq]
    refine ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, fun z hz hlt ↦ ?_⟩⟩
    simp only [partialDegenerateFront, Finset.mem_insert, Finset.mem_singleton] at hy hz
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · exact lt_irrefl _ hlt
    · have h0 := hlt.le 0; norm_num at h0
    · have h1 := hlt.le 1; norm_num at h1
    · exact lt_irrefl _ hlt
  have hyI : approxIdeal partialDegenerateFront partialDegenerateFront_nonempty = ![0, 0, 5] := by
    ext i; rw [approxIdeal_apply]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun y hy ↦ ?_)
    · fin_cases i <;> [exact (Finset.inf'_le _ hmem0).trans (by norm_num);
        exact (Finset.inf'_le _ hmem1).trans (by norm_num);
        exact (Finset.inf'_le _ hmem0).trans (by norm_num)]
    · simp only [partialDegenerateFront, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> (fin_cases i <;> norm_num)
  have hyN : approxNadir partialDegenerateFront partialDegenerateFront_nonempty = ![1, 1, 5] := by
    ext i; rw [approxNadir_apply]
    refine le_antisymm (Finset.sup'_le _ _ fun y hy ↦ ?_) ?_
    · simp only [partialDegenerateFront, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> (fin_cases i <;> norm_num)
    · fin_cases i <;> [exact (by norm_num : _ ≤ _).trans (Finset.le_sup' _ hmem1);
        exact (by norm_num : _ ≤ _).trans (Finset.le_sup' _ hmem0);
        exact (by norm_num : _ ≤ _).trans (Finset.le_sup' _ hmem0)]
  have hne : approxNadir partialDegenerateFront partialDegenerateFront_nonempty ≠
      approxIdeal partialDegenerateFront partialDegenerateFront_nonempty := by
    rw [hyN, hyI]; intro h; have h0 := congrFun h 0; norm_num at h0
  have hzero2 : approxNadir partialDegenerateFront partialDegenerateFront_nonempty 2 -
      approxIdeal partialDegenerateFront partialDegenerateFront_nonempty 2 = 0 := by
    rw [hyN, hyI]; norm_num
  have hhv_raw : Multiobjective.hypervolume partialDegenerateFront
      (approxNadir partialDegenerateFront partialDegenerateFront_nonempty) = 0 := by
    refine le_antisymm ?_ (Multiobjective.hypervolume_nonneg _ _)
    by_contra! hpos
    obtain ⟨y, hy, hdom⟩ := Multiobjective.hypervolume_pos_iff.mp hpos
    have h2 := Multiobjective.stronglyDominates_iff.mp hdom 2
    rw [hyN] at h2
    simp only [partialDegenerateFront, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> norm_num at h2
  have hT2 : ∀ y : Fin 3 → ℝ,
      paperHadamardTransform
        (approxIdeal partialDegenerateFront partialDegenerateFront_nonempty)
        (approxNadir partialDegenerateFront partialDegenerateFront_nonempty) y 2 = 0 := fun y ↦ by
    rw [paperHadamardTransform_of_ne hne, hzero2, div_zero]
  refine ⟨hcard, hpareto, hyI, hyN, hne, hzero2, hhv_raw, le_antisymm ?_
    (Multiobjective.hypervolume_nonneg _ _)⟩
  by_contra! hpos
  obtain ⟨w, hw, hdom⟩ := Multiobjective.hypervolume_pos_iff.mp hpos
  obtain ⟨y, -, rfl⟩ := Multiobjective.mem_objImageFinset_iff.mp hw
  have h2 := Multiobjective.stronglyDominates_iff.mp hdom 2
  rw [hT2 y, hT2] at h2; exact lt_irrefl (0 : ℝ) h2

/-- Normalized hypervolume ratio `HV(T(Ye), T(yN)) / HV(T(Yp), T(yN))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def normalizedHypervolume (Ye Yp : Finset (Fin m → ℝ)) (hYp : Yp.Nonempty) : ℝ :=
  let yI := approxIdeal Yp hYp
  let yN := approxNadir Yp hYp
  let T := paperHadamardTransform yI yN
  Multiobjective.hypervolume (Multiobjective.objImageFinset Ye T) (T yN) /
    Multiobjective.hypervolume (Multiobjective.objImageFinset Yp T) (T yN)

/-- Definitional unfolding of `normalizedHypervolume`. -/
theorem normalizedHypervolume_def (Ye Yp : Finset (Fin m → ℝ)) (hYp : Yp.Nonempty) :
    normalizedHypervolume Ye Yp hYp =
      (let yI := approxIdeal Yp hYp
      let yN := approxNadir Yp hYp
      let T := paperHadamardTransform yI yN
      Multiobjective.hypervolume (Multiobjective.objImageFinset Ye T) (T yN) /
        Multiobjective.hypervolume (Multiobjective.objImageFinset Yp T) (T yN)) := rfl

/-- Positive reference hypervolume `0 < HV(T(Yp), T(yN))` implies strict ideal-to-nadir spread. -/
theorem approxIdeal_lt_approxNadir_of_ref_hypervolume_pos {Yp : Finset (Fin m → ℝ)}
    (hYp : Yp.Nonempty)
    (hpos : 0 < Multiobjective.hypervolume
      (Multiobjective.objImageFinset Yp
        (paperHadamardTransform (approxIdeal Yp hYp) (approxNadir Yp hYp)))
      (paperHadamardTransform (approxIdeal Yp hYp) (approxNadir Yp hYp) (approxNadir Yp hYp))) :
    ∀ i, approxIdeal Yp hYp i < approxNadir Yp hYp i := by
  intro i
  obtain ⟨w, hw, hdom⟩ := Multiobjective.hypervolume_pos_iff.mp hpos
  obtain ⟨y, hy, rfl⟩ := Multiobjective.mem_objImageFinset_iff.mp hw
  have hi := Multiobjective.stronglyDominates_iff.mp hdom i
  have hy_ne : y i ≠ approxNadir Yp hYp i := fun heq ↦ by
    by_cases hN : approxNadir Yp hYp ≠ approxIdeal Yp hYp
    · rw [paperHadamardTransform_of_ne hN, paperHadamardTransform_of_ne hN, heq] at hi
      exact lt_irrefl _ hi
    · push Not at hN
      rw [hN, paperHadamardTransform_of_eq, paperHadamardTransform_of_eq] at hi
      rw [hN] at heq; rw [heq] at hi; exact lt_irrefl _ hi
  exact (approxIdeal_le hYp hy i).trans_lt (lt_of_le_of_ne (le_approxNadir hYp hy i) hy_ne)

/-- Under strict spread, Hadamard scaling cancels out of `normalizedHypervolume`. -/
theorem normalizedHypervolume_eq_hypervolume_div (Ye : Finset (Fin m → ℝ))
    {Yp : Finset (Fin m → ℝ)} (hYp : Yp.Nonempty)
    (hspread : ∀ i, approxIdeal Yp hYp i < approxNadir Yp hYp i) :
    normalizedHypervolume Ye Yp hYp =
      Multiobjective.hypervolume Ye (approxNadir Yp hYp) /
        Multiobjective.hypervolume Yp (approxNadir Yp hYp) := by
  let yI := approxIdeal Yp hYp
  let yN := approxNadir Yp hYp
  let a : Fin m → ℝ := fun i ↦ (yN i - yI i)⁻¹
  let b : Fin m → ℝ := fun i ↦ -(a i * yI i)
  have ha : ∀ i, 0 < a i := fun i ↦ inv_pos.mpr (sub_pos.mpr (hspread i))
  have hT_eq : paperHadamardTransform yI yN = fun z i ↦ a i * z i + b i := by
    rw [paperHadamardTransform_eq_coordHadamardTransform hspread]
    ext z i; rw [coordHadamardTransform_apply, ite_eq_left (hspread i).ne']
    dsimp only [a, b]; ring
  change Multiobjective.hypervolume
      (Multiobjective.objImageFinset Ye (paperHadamardTransform yI yN))
      (paperHadamardTransform yI yN yN) /
    Multiobjective.hypervolume
      (Multiobjective.objImageFinset Yp (paperHadamardTransform yI yN))
      (paperHadamardTransform yI yN yN) = _
  rw [hT_eq, Multiobjective.hypervolume_affine_pos Ye yN a b ha,
    Multiobjective.hypervolume_affine_pos Yp yN a b ha,
    mul_div_mul_left _ _ (Finset.prod_pos fun i _ ↦ ha i).ne']

/-- Nonnegativity of `normalizedHypervolume`. -/
theorem normalizedHypervolume_nonneg (Ye Yp : Finset (Fin m → ℝ)) (hYp : Yp.Nonempty) :
    0 ≤ normalizedHypervolume Ye Yp hYp :=
  div_nonneg (Multiobjective.hypervolume_nonneg _ _) (Multiobjective.hypervolume_nonneg _ _)

/-- Dominance monotonicity of `normalizedHypervolume`. -/
theorem normalizedHypervolume_mono_of_forall_exists_le {Ye₁ Ye₂ Yp : Finset (Fin m → ℝ)}
    (hYp : Yp.Nonempty) (hdom : ∀ y₁ ∈ Ye₁, ∃ y₂ ∈ Ye₂, y₂ ≤ y₁) :
    normalizedHypervolume Ye₁ Yp hYp ≤ normalizedHypervolume Ye₂ Yp hYp := by
  let T := paperHadamardTransform (approxIdeal Yp hYp) (approxNadir Yp hYp)
  rcases eq_or_lt_of_le (Multiobjective.hypervolume_nonneg
      (Multiobjective.objImageFinset Yp T) (T (approxNadir Yp hYp))) with hzero | hpos
  · rw [normalizedHypervolume_def, normalizedHypervolume_def]
    change _ / Multiobjective.hypervolume (Multiobjective.objImageFinset Yp T)
      (T (approxNadir Yp hYp)) ≤ _ / Multiobjective.hypervolume (Multiobjective.objImageFinset Yp T)
      (T (approxNadir Yp hYp))
    rw [← hzero, div_zero, div_zero]
  · have hspread := approxIdeal_lt_approxNadir_of_ref_hypervolume_pos hYp hpos
    rw [normalizedHypervolume_eq_hypervolume_div Ye₁ hYp hspread,
      normalizedHypervolume_eq_hypervolume_div Ye₂ hYp hspread]
    exact div_le_div_of_nonneg_right
      (Multiobjective.hypervolume_le_of_forall_exists_le hdom (approxNadir Yp hYp))
      (Multiobjective.hypervolume_nonneg Yp (approxNadir Yp hYp))

/-- Subset monotonicity of `normalizedHypervolume` for `Ye₁ ⊆ Ye₂`. -/
theorem normalizedHypervolume_mono_subset {Ye₁ Ye₂ Yp : Finset (Fin m → ℝ)} (hYp : Yp.Nonempty)
    (hsub : Ye₁ ⊆ Ye₂) : normalizedHypervolume Ye₁ Yp hYp ≤ normalizedHypervolume Ye₂ Yp hYp :=
  normalizedHypervolume_mono_of_forall_exists_le hYp fun y hy ↦ ⟨y, hsub hy, le_rfl⟩

/-- At `Ye = Yp` with positive reference hypervolume, `normalizedHypervolume Yp Yp hYp = 1`. -/
theorem normalizedHypervolume_self {Yp : Finset (Fin m → ℝ)} (hYp : Yp.Nonempty)
    (hpos : 0 < Multiobjective.hypervolume
      (Multiobjective.objImageFinset Yp
        (paperHadamardTransform (approxIdeal Yp hYp) (approxNadir Yp hYp)))
      (paperHadamardTransform (approxIdeal Yp hYp) (approxNadir Yp hYp) (approxNadir Yp hYp))) :
    normalizedHypervolume Yp Yp hYp = 1 := div_self hpos.ne'

/-- Upper bound `normalizedHypervolume Ye Yp hYp ≤ 1` when `Ye` is dominated by `Yp`. -/
theorem normalizedHypervolume_le_one_of_dominated_by_ref {Ye Yp : Finset (Fin m → ℝ)}
    (hYp : Yp.Nonempty) (hdom : ∀ y ∈ Ye, ∃ yRef ∈ Yp, yRef ≤ y) :
    normalizedHypervolume Ye Yp hYp ≤ 1 := by
  let T := paperHadamardTransform (approxIdeal Yp hYp) (approxNadir Yp hYp)
  rcases eq_or_lt_of_le (Multiobjective.hypervolume_nonneg
      (Multiobjective.objImageFinset Yp T) (T (approxNadir Yp hYp))) with hzero | hpos
  · rw [normalizedHypervolume_def]
    change _ / Multiobjective.hypervolume (Multiobjective.objImageFinset Yp T)
      (T (approxNadir Yp hYp)) ≤ 1
    rw [← hzero, div_zero]; exact zero_le_one
  · exact (normalizedHypervolume_mono_of_forall_exists_le hYp hdom).trans_eq
      (normalizedHypervolume_self hYp hpos)

/-- Unit-interval enclosure `normalizedHypervolume Ye Yp hYp ∈ Set.Icc 0 1` when `Ye` is dominated
by `Yp`. -/
theorem normalizedHypervolume_mem_Icc {Ye Yp : Finset (Fin m → ℝ)} (hYp : Yp.Nonempty)
    (hdom : ∀ y ∈ Ye, ∃ yRef ∈ Yp, yRef ≤ y) : normalizedHypervolume Ye Yp hYp ∈ Set.Icc 0 1 :=
  ⟨normalizedHypervolume_nonneg Ye Yp hYp,
    normalizedHypervolume_le_one_of_dominated_by_ref hYp hdom⟩

/-- Transformed unit-box bound: under strict spread and `∀ v ∈ T(Ye), ∀ i, 0 ≤ v i`,
`HV(T(Ye), T(yN)) ≤ 1`. -/
theorem transformed_hypervolume_le_one {Ye Yp : Finset (Fin m → ℝ)} (hYp : Yp.Nonempty)
    (hspread : ∀ i, approxIdeal Yp hYp i < approxNadir Yp hYp i)
    (hnonneg : ∀ v ∈ Multiobjective.objImageFinset Ye
        (paperHadamardTransform (approxIdeal Yp hYp) (approxNadir Yp hYp)), ∀ i, 0 ≤ v i) :
    Multiobjective.hypervolume
      (Multiobjective.objImageFinset Ye
        (paperHadamardTransform (approxIdeal Yp hYp) (approxNadir Yp hYp)))
      (paperHadamardTransform (approxIdeal Yp hYp) (approxNadir Yp hYp) (approxNadir Yp hYp)) ≤
        1 := by
  rw [paperHadamardTransform_nadir hspread]
  calc Multiobjective.hypervolume
        (Multiobjective.objImageFinset Ye
          (paperHadamardTransform (approxIdeal Yp hYp) (approxNadir Yp hYp))) 1
      ≤ ∏ i : Fin m, max 0 ((1 : Fin m → ℝ) i - (0 : Fin m → ℝ) i) :=
        Multiobjective.hypervolume_le_box_of_forall_le fun v hv i ↦ hnonneg v hv i
    _ = 1 := by simp

/-- Zero characterization of `normalizedHypervolume` under positive reference hypervolume. -/
theorem normalizedHypervolume_eq_zero_iff {Ye Yp : Finset (Fin m → ℝ)} (hYp : Yp.Nonempty)
    (hpos : 0 < Multiobjective.hypervolume
      (Multiobjective.objImageFinset Yp
        (paperHadamardTransform (approxIdeal Yp hYp) (approxNadir Yp hYp)))
      (paperHadamardTransform (approxIdeal Yp hYp) (approxNadir Yp hYp) (approxNadir Yp hYp))) :
    normalizedHypervolume Ye Yp hYp = 0 ↔
      ¬ ∃ y ∈ Ye, Multiobjective.StronglyDominates y (approxNadir Yp hYp) := by
  have hspread := approxIdeal_lt_approxNadir_of_ref_hypervolume_pos hYp hpos
  rw [normalizedHypervolume_eq_hypervolume_div Ye hYp hspread]
  have href_pos : 0 < Multiobjective.hypervolume Yp (approxNadir Yp hYp) := by
    have h1 := normalizedHypervolume_self hYp hpos
    rw [normalizedHypervolume_eq_hypervolume_div Yp hYp hspread] at h1
    by_contra hle; push Not at hle
    rw [le_antisymm hle (Multiobjective.hypervolume_nonneg _ _), div_zero] at h1
    norm_num at h1
  rw [div_eq_zero_iff, or_iff_left href_pos.ne', ← Multiobjective.hypervolume_pos_iff]
  exact ⟨fun h hlt ↦ (h ▸ hlt).false,
    fun h ↦ le_antisymm (not_lt.mp h) (Multiobjective.hypervolume_nonneg _ _)⟩

/-- Convergence test: solved with tolerance `ετ` iff `1 - ετ ≤ normalizedHypervolume Ye Yp hYp`. -/
@[expose, nolint defsWithUnderscore]
def IsSolvedWithTolerance (Ye Yp : Finset (Fin m → ℝ)) (hYp : Yp.Nonempty) (ετ : ℝ) : Prop :=
  1 - ετ ≤ normalizedHypervolume Ye Yp hYp

/-- Definitional unfolding of `IsSolvedWithTolerance`. -/
theorem isSolvedWithTolerance_def (Ye Yp : Finset (Fin m → ℝ)) (hYp : Yp.Nonempty) (ετ : ℝ) :
    IsSolvedWithTolerance Ye Yp hYp ετ = (1 - ετ ≤ normalizedHypervolume Ye Yp hYp) := rfl

/-- Characterization of `IsSolvedWithTolerance`. -/
@[simp, grind =]
theorem isSolvedWithTolerance_iff {Ye Yp : Finset (Fin m → ℝ)} {hYp : Yp.Nonempty} {ετ : ℝ} :
    IsSolvedWithTolerance Ye Yp hYp ετ ↔ 1 - ετ ≤ normalizedHypervolume Ye Yp hYp := Iff.rfl

/-- Tolerance monotonicity of `IsSolvedWithTolerance`. -/
theorem IsSolvedWithTolerance.mono_tol {Ye Yp : Finset (Fin m → ℝ)} {hYp : Yp.Nonempty}
    {ετ₁ ετ₂ : ℝ} (hε : ετ₁ ≤ ετ₂) (hsol : IsSolvedWithTolerance Ye Yp hYp ετ₁) :
    IsSolvedWithTolerance Ye Yp hYp ετ₂ := (sub_le_sub_left hε 1).trans hsol

/-- Front-dominance monotonicity of `IsSolvedWithTolerance`. -/
theorem IsSolvedWithTolerance.mono_front {Ye₁ Ye₂ Yp : Finset (Fin m → ℝ)} {hYp : Yp.Nonempty}
    {ετ : ℝ} (hdom : ∀ y₁ ∈ Ye₁, ∃ y₂ ∈ Ye₂, y₂ ≤ y₁)
    (hsol : IsSolvedWithTolerance Ye₁ Yp hYp ετ) : IsSolvedWithTolerance Ye₂ Yp hYp ετ :=
  hsol.trans (normalizedHypervolume_mono_of_forall_exists_le hYp hdom)

/-- Intended-domain biobjective reference front `Yp = {![0, 2], ![1, 1], ![2, 0]}` with strict
ideal–nadir spread `(0, 0) < (2, 2)`, positive reference hypervolume, and `normalizedHypervolume Yp
Yp hYp = 1`. -/
theorem biobjectiveHypervolume_witness :
    let Yp : Finset (Fin 2 → ℝ) := {![0, 2], ![1, 1], ![2, 0]}
    ∃ hYp : Yp.Nonempty,
      approxIdeal Yp hYp = ![0, 0] ∧
      approxNadir Yp hYp = ![2, 2] ∧
      (∀ i, approxIdeal Yp hYp i < approxNadir Yp hYp i) ∧
      0 < Multiobjective.hypervolume
        (Multiobjective.objImageFinset Yp
          (paperHadamardTransform (approxIdeal Yp hYp) (approxNadir Yp hYp)))
        (paperHadamardTransform (approxIdeal Yp hYp) (approxNadir Yp hYp)
          (approxNadir Yp hYp)) ∧
      normalizedHypervolume Yp Yp hYp = 1 ∧
      IsSolvedWithTolerance Yp Yp hYp (1 / 100) := by
  intro Yp
  have hm0 : (![0, 2] : Fin 2 → ℝ) ∈ Yp := by simp [Yp]
  have hm1 : (![1, 1] : Fin 2 → ℝ) ∈ Yp := by simp [Yp]
  have hm2 : (![2, 0] : Fin 2 → ℝ) ∈ Yp := by simp [Yp]
  have hYp : Yp.Nonempty := ⟨![0, 2], hm0⟩
  have hyI : approxIdeal Yp hYp = ![0, 0] := by
    ext i; rw [approxIdeal_apply]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun y hy ↦ ?_)
    · fin_cases i <;> [exact (Finset.inf'_le _ hm0).trans (by norm_num);
        exact (Finset.inf'_le _ hm2).trans (by norm_num)]
    · simp only [Yp, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> (fin_cases i <;> norm_num)
  have hyN : approxNadir Yp hYp = ![2, 2] := by
    ext i; rw [approxNadir_apply]
    refine le_antisymm (Finset.sup'_le _ _ fun y hy ↦ ?_) ?_
    · simp only [Yp, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> (fin_cases i <;> norm_num)
    · fin_cases i <;> [exact (by norm_num : _ ≤ _).trans (Finset.le_sup' _ hm2);
        exact (by norm_num : _ ≤ _).trans (Finset.le_sup' _ hm0)]
  have hsp : ∀ i, approxIdeal Yp hYp i < approxNadir Yp hYp i := fun i ↦ by
    rw [hyI, hyN]; fin_cases i <;> norm_num
  have hpos : 0 < Multiobjective.hypervolume
      (Multiobjective.objImageFinset Yp
        (paperHadamardTransform (approxIdeal Yp hYp) (approxNadir Yp hYp)))
      (paperHadamardTransform (approxIdeal Yp hYp) (approxNadir Yp hYp)
        (approxNadir Yp hYp)) := by
    rw [Multiobjective.hypervolume_pos_iff]
    refine ⟨paperHadamardTransform (approxIdeal Yp hYp) (approxNadir Yp hYp) ![1, 1],
      Multiobjective.mem_objImageFinset_iff.mpr ⟨![1, 1], hm1, rfl⟩, ?_⟩
    rw [Multiobjective.stronglyDominates_iff]
    intro i
    rw [paperHadamardTransform_nadir hsp, paperHadamardTransform_eq_coordHadamardTransform hsp,
      coordHadamardTransform_apply, hyI, hyN]
    fin_cases i <;> norm_num
  refine ⟨hYp, hyI, hyN, hsp, hpos, normalizedHypervolume_self hYp hpos, ?_⟩
  rw [isSolvedWithTolerance_iff, normalizedHypervolume_self hYp hpos]
  norm_num

end HypervolumeProfiles

section DataProfiles

variable {prob : Type*} (P : Finset prob) (dim nObj : prob → ℕ)
  (Yp : ∀ p, Finset (Fin (nObj p) → ℝ)) (hYp : ∀ p, (Yp p).Nonempty)
  (frontAtEval : ∀ p, ℕ → Finset (Fin (nObj p) → ℝ))

/-- Data-profile solved fraction across `P` at `κ` simplex-gradient evaluation groups (`κ * (n + 1)`
evaluations) and tolerance `ετ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dataProfileFraction (κ : ℕ) (ετ : ℝ) : ℝ :=
  ((@Finset.filter _
    (fun p ↦ IsSolvedWithTolerance (frontAtEval p (κ * (dim p + 1))) (Yp p) (hYp p) ετ)
    (Classical.decPred _) P).card : ℝ) / (P.card : ℝ)

/-- Definitional unfolding of `dataProfileFraction`. -/
theorem dataProfileFraction_def (κ : ℕ) (ετ : ℝ) :
    dataProfileFraction P dim nObj Yp hYp frontAtEval κ ετ =
      ((@Finset.filter _
        (fun p ↦ IsSolvedWithTolerance (frontAtEval p (κ * (dim p + 1))) (Yp p) (hYp p) ετ)
        (Classical.decPred _) P).card : ℝ) / (P.card : ℝ) := rfl

/-- Every data-profile value lies in `[0, 1]`. -/
theorem dataProfileFraction_mem_Icc (κ : ℕ) (ετ : ℝ) :
    dataProfileFraction P dim nObj Yp hYp frontAtEval κ ετ ∈ Set.Icc 0 1 := by
  rw [dataProfileFraction_def]
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rcases Nat.eq_zero_or_pos P.card with h0 | hpos
  · simp [h0]
  · exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr
      (by exact_mod_cast @Finset.card_filter_le prob P _ (Classical.decPred _))

/-- Budget monotonicity of `dataProfileFraction` under monotonically refining evaluation fronts. -/
theorem dataProfileFraction_mono_budget
    (hfront : ∀ p e₁ e₂, e₁ ≤ e₂ → ∀ y₁ ∈ frontAtEval p e₁, ∃ y₂ ∈ frontAtEval p e₂, y₂ ≤ y₁)
    {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂) (ετ : ℝ) :
    dataProfileFraction P dim nObj Yp hYp frontAtEval κ₁ ετ ≤
      dataProfileFraction P dim nObj Yp hYp frontAtEval κ₂ ετ := by
  rw [dataProfileFraction_def, dataProfileFraction_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun p hp ↦ by
    obtain ⟨hpP, hsol⟩ := @Finset.mem_filter prob _ (Classical.decPred _) P p |>.mp hp
    exact @Finset.mem_filter prob _ (Classical.decPred _) P p |>.mpr
      ⟨hpP, IsSolvedWithTolerance.mono_front (hfront p _ _ (Nat.mul_le_mul_right _ hκ)) hsol⟩

end DataProfiles

end Papers.arxiv_2504_02986
