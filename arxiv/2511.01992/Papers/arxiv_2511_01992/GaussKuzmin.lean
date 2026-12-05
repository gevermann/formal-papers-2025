module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shreyas Singh, Zhuo Zhang, and AJ Hildebrand, "An Elementary Characterization of the
Gauss--Kuzmin Measure in the Theory of Continued Fractions", arXiv:2511.01992 (v1),
https://arxiv.org/abs/2511.01992v1 (Integers 25 (2025), Paper No. A89, 32 pp.). Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Algebra.GeneralisedGaussKuzmin.InvariantMeasure
public import PaperLib.Algebra.GeneralisedGaussKuzmin.KhinchinLaw
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2511_01992.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Fundamental Intervals, the Gauss--Kuzmin Distribution, and Reversal Symmetry

Oriented half-open intervals `⟨α, β⟩`, symbolic digit cylinders `I(a)`, continued-fraction
fundamental intervals, explicit formulas under string reversal and single-digit extension, the
Gauss--Kuzmin distribution and cylinder probabilities `P_{GK}(a)`, reversal symmetry, and complete
length-`3` evaluations and comparisons for the six permutations of `(3, 1, 4)` under standard Lean
axioms.

## Main declarations

`orientedIco`, `cfCylinder`, `fundamentalInterval`, `fundamentalInterval_eq_orientedIco`,
`fundamentalInterval_eq_orientedIco_add_pow`, `cfCylinder_eq_fundamentalInterval_of_two_le_getLast`,
`measure_cfCylinder_eq_fundamentalInterval`, `fundamentalInterval_reverse`,
`fundamentalInterval_concat`, `fundamentalInterval_cons`, `fundamentalInterval_cons_reverse`,
`gaussMeasure_real_eq_div_log_integral`, `gaussKuzminDigitProb`, `hasSum_gaussKuzminDigitProb`,
`gaussKuzminProb`, `gaussKuzminProb_eq_abs_logb`, `gaussKuzminProb_reverse`,
`gaussMeasure_cfCylinder_reverse`, `gaussMeasure_fundamentalInterval_reverse`,
`gaussKuzminProb_three_one_four`, `gaussKuzminProb_three_one_four_ne_paper_formula`,
`gaussKuzminProb_three_four_one_ne_paper_formula`,
`gaussKuzminProb_one_three_four_ne_paper_formula`,
`gaussKuzminProb_four_one_three_ne_paper_formula`,
`gaussKuzminProb_one_four_three_ne_paper_formula`,
`gaussKuzminProb_four_three_one_ne_paper_formula`,
`gaussKuzminProb_three_one_four_ne_three_four_one`, `gaussKuzminProb_three_one_four_ne_prod`.

## Source correspondence

In `cf-uniqueness-final-revised2.tex` (`arXiv:2511.01992v1`):
- `\label{eq:gk-distribution-def}`: `gaussKuzminDigitProb`, `gaussKuzminDigitProb_pos`,
  `hasSum_gaussKuzminDigitProb`.
- `\label{eq:Ibfa-def}`, `\label{eq:Pbfa-formula}`: `cfCylinder`,
  `gaussMeasure_real_eq_div_log_integral`, `gaussKuzminProb`, `gaussKuzminProb_singleton`.
- `\label{eq:example-P314}`, `\label{tab:table1}`: `fundamentalInterval_one_three_four`..
  `gaussKuzminProb_three_one_four_ne_prod`.
- `\label{lem:symmetry-property}`, `\label{eq:symmetry-alt}`:
  `gaussMeasure_cfCylinder_reverse`, `gaussMeasure_fundamentalInterval_reverse`,
  `gaussKuzminProb_reverse`.
- `\label{eq:fundint-formula0}`,
  `\label{lem:fundamental-intervals1}`:
  `orientedIco`, `fundamentalInterval`, `fundamentalInterval_eq_orientedIco`,
  `fundamentalInterval_eq_orientedIco_add_pow`, `fundamentalInterval_reverse`,
  `fundamentalInterval_concat`, `fundamentalInterval_cons`, `fundamentalInterval_cons_reverse`.
- `\label{lem:gk-formulas}`, `\label{eq:gk-formula}`: `gaussKuzminProb_eq_abs_logb`.

## Formalization Notes

In `arXiv:2511.01992v1`, Equation `\eqref{eq:example-P314}`, lines 420 and 436--438, and Table 1
write `-\log_2(1 - 1/551)` instead of `-\log_2(1 - 1/552) =
\log_2(1 + 1/551)` for `(3, 1, 4)` and `(4, 1, 3)`, `-\log_2(1 - 1/608)` instead of
`-\log_2(1 - 1/609)` for `(1, 4, 3)` and `(3, 4, 1)`, and `-\log_2(1 - 1/629)` instead of
`-\log_2(1 - 1/630)` for `(1, 3, 4)` and `(4, 3, 1)`
(`gaussKuzminProb_three_one_four_ne_paper_formula`,
`gaussKuzminProb_four_one_three_ne_paper_formula`,
`gaussKuzminProb_three_four_one_ne_paper_formula`,
`gaussKuzminProb_one_four_three_ne_paper_formula`,
`gaussKuzminProb_one_three_four_ne_paper_formula`,
`gaussKuzminProb_four_three_one_ne_paper_formula`).
-/

public section

namespace Papers.arxiv_2511_01992

open Filter Function MeasureTheory Set Topology
open GenContFract hiding gaussKuzminProb

/-! ### 1. Oriented Intervals, Digit Cylinders, and Fundamental Intervals -/

section FundamentalIntervals

/-- Oriented half-open interval `⟨α, β⟩`: `[α, β)` when `α ≤ β` and `(β, α]` when `β < α`. -/
noncomputable def orientedIco (α β : ℝ) : Set ℝ := if α ≤ β then Ico α β else Ioc β α

theorem orientedIco_def (α β : ℝ) : orientedIco α β = if α ≤ β then Ico α β else Ioc β α := by rfl

@[simp, grind =]
theorem orientedIco_self (α : ℝ) : orientedIco α α = ∅ := by simp [orientedIco_def]

theorem orientedIco_of_le {α β : ℝ} (h : α ≤ β) : orientedIco α β = Ico α β := by
  simp [orientedIco_def, h]

/-- When `α < β`, `orientedIco α β = Set.Ico α β`. -/
theorem orientedIco_of_lt {α β : ℝ} (h : α < β) : orientedIco α β = Ico α β :=
  orientedIco_of_le h.le

/-- When `β < α`, `orientedIco α β = Set.Ioc β α`. -/
theorem orientedIco_of_gt {α β : ℝ} (h : β < α) : orientedIco α β = Ioc β α := by
  simp [orientedIco_def, not_le_of_gt h]

/-- Every oriented half-open interval `orientedIco α β` is Borel measurable. -/
theorem measurableSet_orientedIco (α β : ℝ) : MeasurableSet (orientedIco α β) := by
  rw [orientedIco_def]; split_ifs <;> [exact measurableSet_Ico; exact measurableSet_Ioc]

/-- If `α` and `β` both belong to `[a, b]`, then `orientedIco α β ⊆ [a, b]`. -/
theorem orientedIco_subset_Icc {α β a b : ℝ} (hα : α ∈ Icc a b) (hβ : β ∈ Icc a b) :
    orientedIco α β ⊆ Icc a b := by
  refine Subset.trans ?_ (uIcc_subset_Icc hα hβ)
  rw [orientedIco_def]
  split_ifs with h
  · rw [uIcc_of_le h]; exact Ico_subset_Icc_self
  · rw [uIcc_of_ge (le_of_not_ge h)]; exact Ioc_subset_Icc_self

/-- Real Lebesgue measure `volume.real (orientedIco α β) = |β - α|`. -/
theorem volume_real_orientedIco (α β : ℝ) : volume.real (orientedIco α β) = |β - α| := by
  rw [orientedIco_def, measureReal_def]
  split_ifs with h
  · rw [Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h)]
  · have hlt : β < α := lt_of_not_ge h
    rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le),
      abs_of_neg (sub_neg.mpr hlt), neg_sub]

/-- Real measure of `orientedIco α β` under `volume.withDensity (ENNReal.ofReal ∘ f)`. -/
theorem measure_real_withDensity_orientedIco {f : ℝ → ℝ} {α β : ℝ}
    (hf : IntegrableOn f (orientedIco α β) volume) (hnn : ∀ x ∈ orientedIco α β, 0 ≤ f x) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (f x)).real (orientedIco α β) =
      ∫ x in orientedIco α β, f x := by
  have hm := measurableSet_orientedIco α β
  have hae : 0 ≤ᵐ[volume.restrict (orientedIco α β)] f := ae_restrict_of_forall_mem hm hnn
  rw [measureReal_def, withDensity_apply _ hm, ← ofReal_integral_eq_lintegral_ofReal hf hae,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hae)]

/-- Symbolic digit cylinder `I(a) = {x ∈ [0, 1) : ∀ i < a.length, a_{i+1}(x) = a[i]}`. -/
def cfCylinder (a : List ℕ) : Set ℝ :=
  {x ∈ Ico (0 : ℝ) 1 | ∀ (i : ℕ) (hi : i < a.length), cfDigit x (i + 1) = a[i]}

theorem cfCylinder_def (a : List ℕ) :
    cfCylinder a =
      {x ∈ Ico (0 : ℝ) 1 | ∀ (i : ℕ) (hi : i < a.length), cfDigit x (i + 1) = a[i]} := by rfl

theorem mem_cfCylinder_iff {a : List ℕ} {x : ℝ} :
    x ∈ cfCylinder a ↔
      x ∈ Ico (0 : ℝ) 1 ∧ ∀ (i : ℕ) (hi : i < a.length), cfDigit x (i + 1) = a[i] := by rfl

@[simp, grind =]
theorem cfCylinder_nil : cfCylinder [] = Ico (0 : ℝ) 1 := by
  ext; simp [cfCylinder_def]

/-- Every symbolic digit cylinder `cfCylinder a` is contained in `[0, 1)`. -/
theorem cfCylinder_subset_Ico (a : List ℕ) : cfCylinder a ⊆ Ico (0 : ℝ) 1 := fun _ hx ↦ hx.1

/-- Every symbolic digit cylinder `cfCylinder a` is contained in `[0, 1]`. -/
theorem cfCylinder_subset_Icc (a : List ℕ) : cfCylinder a ⊆ Icc (0 : ℝ) 1 :=
  (cfCylinder_subset_Ico a).trans Ico_subset_Icc_self

private lemma measurable_cfDigit (k : ℕ) : Measurable fun x : ℝ ↦ cfDigit x k := by
  cases k with
  | zero =>
    rw [show (fun x : ℝ ↦ cfDigit x 0) = fun _ ↦ 0 from funext cfDigit_zero]
    exact measurable_const
  | succ m =>
    rw [show (fun x : ℝ ↦ cfDigit x (m + 1)) =
        Int.toNat ∘ gaussDigit ∘ (gaussMap : ℝ → ℝ)^[m] from funext fun x ↦ cfDigit_succ x m]
    exact (measurable_of_countable Int.toNat).comp
      (measurable_gaussDigit.comp (measurable_gaussMap.iterate m))

/-- Every symbolic digit cylinder `cfCylinder a` is Borel measurable. -/
theorem measurableSet_cfCylinder (a : List ℕ) : MeasurableSet (cfCylinder a) := by
  rw [show cfCylinder a = Ico (0 : ℝ) 1 ∩
      ⋂ i : Fin a.length, (fun x : ℝ ↦ cfDigit x (i.val + 1)) ⁻¹' {a[i]} by
    ext x; simp [mem_cfCylinder_iff, Fin.forall_iff]]
  exact measurableSet_Ico.inter
    (MeasurableSet.iInter fun i ↦ (measurable_cfDigit (i.val + 1)) (measurableSet_singleton _))

/-- Distinct digit strings of equal length have disjoint symbolic digit cylinders. -/
theorem disjoint_cfCylinder_of_ne {a b : List ℕ} (hlen : a.length = b.length) (hne : a ≠ b) :
    Disjoint (cfCylinder a) (cfCylinder b) := by
  rw [disjoint_left]
  intro x hxa hxb
  apply hne
  refine List.ext_getElem hlen fun i hia hib ↦ ?_
  rw [← (mem_cfCylinder_iff.mp hxa).2 i hia, (mem_cfCylinder_iff.mp hxb).2 i hib]

/-- Extending a digit string shrinks its symbolic digit cylinder. -/
theorem cfCylinder_append_subset_left (a b : List ℕ) : cfCylinder (a ++ b) ⊆ cfCylinder a :=
  fun x hx ↦ by
    rw [mem_cfCylinder_iff] at hx ⊢
    refine ⟨hx.1, fun i hi ↦ ?_⟩
    rw [hx.2 i (by simp; omega), List.getElem_append_left hi]

/-- Half-open fundamental interval `cylinder (cfStringSeq a) a.length` of a digit string `a`. -/
noncomputable def fundamentalInterval (a : List ℕ) : Set ℝ := cylinder (cfStringSeq a) a.length

theorem fundamentalInterval_def (a : List ℕ) :
    fundamentalInterval a = cylinder (cfStringSeq a) a.length := by rfl

@[simp, grind =]
theorem fundamentalInterval_nil : fundamentalInterval [] = Ico (0 : ℝ) 1 := by
  simp [fundamentalInterval_def]

/-- Every fundamental interval `fundamentalInterval a` is Borel measurable. -/
theorem measurableSet_fundamentalInterval (a : List ℕ) :
    MeasurableSet (fundamentalInterval a) := by
  rw [fundamentalInterval_def]
  exact measurableSet_cylinder (cfStringSeq a) a.length

/-- Distinct positive-integer strings of equal length have disjoint fundamental intervals. -/
theorem disjoint_fundamentalInterval_of_ne {a b : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d)
    (hb : ∀ d ∈ b, 1 ≤ d) (hlen : a.length = b.length) (hne : a ≠ b) :
    Disjoint (fundamentalInterval a) (fundamentalInterval b) := by
  rw [fundamentalInterval_def, fundamentalInterval_def, ← hlen]
  refine disjoint_cylinder_of_exists_ne (one_le_cfStringSeq_of_pos ha)
    (hlen ▸ one_le_cfStringSeq_of_pos hb) ?_
  by_contra! hall
  apply hne
  refine List.ext_getElem hlen fun i hia hib ↦ ?_
  have heq := hall (i + 1) (by omega) (by omega)
  rwa [cfStringSeq_succ_of_lt a hia, cfStringSeq_succ_of_lt b hib] at heq

/-- Every fundamental interval of a positive-integer string is contained in `[0, 1]`. -/
theorem fundamentalInterval_subset_Icc {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    fundamentalInterval a ⊆ Icc (0 : ℝ) 1 := by
  rw [fundamentalInterval_def]
  exact cylinder_subset_Icc_zero_one (one_le_cfStringSeq_of_pos ha)

/-- Oriented-interval formula `fundamentalInterval a = ⟨p / q, (p' + p) / (q' + q)⟩`. -/
theorem fundamentalInterval_eq_orientedIco {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    fundamentalInterval a = orientedIco ((convergentMatrix a 0 1 : ℝ) / convergentMatrix a 1 1)
      (((convergentMatrix a 0 0 : ℝ) + convergentMatrix a 0 1) /
        ((convergentMatrix a 1 0 : ℝ) + convergentMatrix a 1 1)) := by
  have hpos := one_le_cfStringSeq_of_pos ha
  have hlt := cylinderLeft_lt_cylinderRight hpos
  have hp : (convergentMatrix a 0 1 : ℝ) = (cfNumSeqInt 0 (cfStringSeq a) a.length : ℝ) := by
    rw [convergentMatrix_zero_one, show (0 : ℤ) = (cfStringSeq a 0 : ℤ) by simp,
      cfNumSeqInt_natCast, Int.cast_natCast]
  have hp' := cast_convergentMatrix_zero_zero_real a
  rw [fundamentalInterval_def, cylinder_def]
  rcases Nat.even_or_odd a.length with he | ho
  · simp only [he, ↓reduceIte]
    rw [cylinderLeft_of_even _ he, cylinderRight_of_even _ he] at hlt ⊢
    rw [hp, hp', convergentMatrix_one_zero, convergentMatrix_one_one,
      add_comm (cfNumZeroPrev _ _ : ℝ), add_comm (cfDenPrev _ _ : ℝ)] at *
    rw [orientedIco_of_lt hlt]
  · simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte]
    rw [cylinderLeft_of_odd _ ho, cylinderRight_of_odd _ ho] at hlt ⊢
    rw [hp, hp', convergentMatrix_one_zero, convergentMatrix_one_one,
      add_comm (cfNumZeroPrev _ _ : ℝ), add_comm (cfDenPrev _ _ : ℝ)] at *
    rw [orientedIco_of_gt hlt]

/-- Signed-length formula `fundamentalInterval a = ⟨p / q, p / q + (-1)^n / (q (q' + q))⟩`. -/
theorem fundamentalInterval_eq_orientedIco_add_pow {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    fundamentalInterval a = orientedIco ((convergentMatrix a 0 1 : ℝ) / convergentMatrix a 1 1)
      ((convergentMatrix a 0 1 : ℝ) / convergentMatrix a 1 1 + (-1 : ℝ) ^ a.length /
        ((convergentMatrix a 1 1 : ℝ) *
          ((convergentMatrix a 1 0 : ℝ) + convergentMatrix a 1 1))) := by
  rw [fundamentalInterval_eq_orientedIco ha]
  congr 1
  have hq : (0 : ℝ) < convergentMatrix a 1 1 :=
    Nat.cast_pos.mpr (one_le_convergentMatrix_one_one ha)
  have hsum := add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) (convergentMatrix a 1 0)) hq
  have hdet : (convergentMatrix a 0 0 : ℝ) * convergentMatrix a 1 1 -
      (convergentMatrix a 0 1 : ℝ) * convergentMatrix a 1 0 = (-1 : ℝ) ^ a.length := by
    have hz := det_convergentMatrix_int a
    rw [Matrix.det_fin_two] at hz
    simp only [Matrix.map_apply] at hz
    exact_mod_cast hz
  field_simp [hq.ne', hsum.ne']
  linear_combination hdet

/-- The open fundamental cylinder is contained in `cfCylinder a` whenever `∀ d ∈ a, 1 ≤ d`. -/
theorem openCylinder_subset_cfCylinder {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    openCylinder (cfStringSeq a) a.length ⊆ cfCylinder a := fun x hx ↦ by
  obtain ⟨hx01, hd⟩ := cfDigit_eq_of_mem_openCylinder (one_le_cfStringSeq_of_pos ha) hx
  rw [mem_cfCylinder_iff]
  refine ⟨hx01, fun i hi ↦ ?_⟩
  rw [hd (i + 1) (by omega) (by omega), cfStringSeq_succ_of_lt a hi]

/-- Every `cfCylinder a` is contained in `fundamentalInterval a` whenever `∀ d ∈ a, 1 ≤ d`. -/
theorem cfCylinder_subset_fundamentalInterval {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    cfCylinder a ⊆ fundamentalInterval a := fun x hx ↦ by
  obtain ⟨hx01, hd⟩ := mem_cfCylinder_iff.mp hx
  rw [fundamentalInterval_def]
  refine mem_cylinder_of_cfDigit_eq hx01 (one_le_cfStringSeq_of_pos ha) fun k hk1 hk2 ↦ ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hi : i < a.length := by omega
  rw [hd i hi, cfStringSeq_succ_of_lt a hi]

/-- When `a ≠ []` and `2 ≤ a.getLast`, `cfCylinder a = fundamentalInterval a`. -/
theorem cfCylinder_eq_fundamentalInterval_of_two_le_getLast {a : List ℕ} (ha_ne : a ≠ [])
    (ha : ∀ d ∈ a, 1 ≤ d) (h2 : 2 ≤ a.getLast ha_ne) : cfCylinder a = fundamentalInterval a := by
  refine Subset.antisymm (cfCylinder_subset_fundamentalInterval ha) fun x hx ↦ ?_
  have hn : 1 ≤ a.length := List.length_pos_of_ne_nil ha_ne
  have hlast : 2 ≤ cfStringSeq a a.length := by
    rw [cfStringSeq_of_mem_Icc a ⟨hn, le_rfl⟩, ← List.getLast_eq_getElem]
    exact h2
  rw [fundamentalInterval_def,
    mem_cylinder_iff_of_two_le hn (one_le_cfStringSeq_of_pos ha) hlast] at hx
  rw [mem_cfCylinder_iff]
  refine ⟨hx.1, fun i hi ↦ ?_⟩
  rw [hx.2 (i + 1) (by omega) (by omega), cfStringSeq_succ_of_lt a hi]

/-- Under any `[NullSingletonClass μ]`, `μ (cfCylinder a) = μ (fundamentalInterval a)`. -/
theorem measure_cfCylinder_eq_fundamentalInterval {μ : Measure ℝ} [NullSingletonClass μ]
    {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) : μ (cfCylinder a) = μ (fundamentalInterval a) := by
  set s := cfStringSeq a
  set n := a.length
  have hdiff_sub : fundamentalInterval a \ cfCylinder a ⊆
      {cylinderLeft s n, cylinderRight s n} := fun x ⟨hxf, hxc⟩ ↦ by
    have hcl : x ∈ Icc (cylinderLeft s n) (cylinderRight s n) := by
      rw [← closedCylinder_def]
      rw [fundamentalInterval_def] at hxf
      exact cylinder_subset_closedCylinder s n hxf
    have hno : x ∉ Ioo (cylinderLeft s n) (cylinderRight s n) := by
      rw [← openCylinder_def]
      exact fun ho ↦ hxc (openCylinder_subset_cfCylinder ha ho)
    rw [mem_Icc] at hcl
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hno
    exact hno.imp (fun hle ↦ le_antisymm hle hcl.1) (fun hge ↦ le_antisymm hcl.2 hge)
  have hnull := measure_mono_null hdiff_sub
    ((Set.Finite.insert _ (Set.finite_singleton _)).measure_zero μ)
  refine le_antisymm (measure_mono (cfCylinder_subset_fundamentalInterval ha)) ?_
  rw [← union_sdiff_cancel (cfCylinder_subset_fundamentalInterval ha)]
  exact (measure_union_le _ _).trans_eq (by rw [hnull, add_zero])

/-- Under any `[NullSingletonClass μ]`, `μ.real (cfCylinder a) = μ.real (fundamentalInterval a)`. -/
theorem measure_real_cfCylinder_eq_fundamentalInterval {μ : Measure ℝ} [NullSingletonClass μ]
    {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    μ.real (cfCylinder a) = μ.real (fundamentalInterval a) := by
  simp only [measureReal_def, measure_cfCylinder_eq_fundamentalInterval ha]

/-- Explicit oriented-interval formula for `fundamentalInterval a.reverse`. -/
theorem fundamentalInterval_reverse {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    fundamentalInterval a.reverse =
      orientedIco ((convergentMatrix a 1 0 : ℝ) / convergentMatrix a 1 1)
        ((convergentMatrix a 1 0 : ℝ) / convergentMatrix a 1 1 + (-1 : ℝ) ^ a.length /
          ((convergentMatrix a 1 1 : ℝ) *
            ((convergentMatrix a 0 1 : ℝ) + convergentMatrix a 1 1))) := by
  have har : ∀ d ∈ a.reverse, 1 ≤ d := by simpa using ha
  rw [fundamentalInterval_eq_orientedIco_add_pow har, List.length_reverse,
    convergentMatrix_reverse_eq_of]
  simp only [Matrix.of_apply]

/-- Explicit oriented-interval formula for `fundamentalInterval (a ++ [t])` (`1 ≤ t`). -/
theorem fundamentalInterval_concat {a : List ℕ} {t : ℕ} (ha : ∀ d ∈ a, 1 ≤ d) (ht : 1 ≤ t) :
    fundamentalInterval (a ++ [t]) = orientedIco
      (((convergentMatrix a 0 0 : ℝ) + t * convergentMatrix a 0 1) /
        ((convergentMatrix a 1 0 : ℝ) + t * convergentMatrix a 1 1))
      (((convergentMatrix a 0 0 : ℝ) + t * convergentMatrix a 0 1) /
        ((convergentMatrix a 1 0 : ℝ) + t * convergentMatrix a 1 1) + (-1 : ℝ) ^ (a.length + 1) /
        (((convergentMatrix a 1 0 : ℝ) + t * convergentMatrix a 1 1) *
          ((convergentMatrix a 1 0 : ℝ) + (t + 1 : ℝ) * convergentMatrix a 1 1))) := by
  have hat : ∀ d ∈ a ++ [t], 1 ≤ d := fun d hd ↦ by
    rcases List.mem_append.mp hd with h | h <;> [exact ha d h; exact List.mem_singleton.mp h ▸ ht]
  rw [fundamentalInterval_eq_orientedIco_add_pow hat, List.length_append, List.length_singleton,
    convergentMatrix_concat]
  simp only [Matrix.of_apply]
  push_cast
  congr 2
  ring

/-- Explicit oriented-interval formula for `fundamentalInterval (t :: a)` (`1 ≤ t`). -/
theorem fundamentalInterval_cons {t : ℕ} {a : List ℕ} (ht : 1 ≤ t) (ha : ∀ d ∈ a, 1 ≤ d) :
    fundamentalInterval (t :: a) = orientedIco
      ((convergentMatrix a 1 1 : ℝ) / ((convergentMatrix a 0 1 : ℝ) + t * convergentMatrix a 1 1))
      ((convergentMatrix a 1 1 : ℝ) /
        ((convergentMatrix a 0 1 : ℝ) + t * convergentMatrix a 1 1) + (-1 : ℝ) ^ (a.length + 1) /
        (((convergentMatrix a 0 1 : ℝ) + t * convergentMatrix a 1 1) *
          ((convergentMatrix a 0 0 : ℝ) + convergentMatrix a 0 1 +
            t * ((convergentMatrix a 1 0 : ℝ) + convergentMatrix a 1 1)))) := by
  have hta : ∀ d ∈ t :: a, 1 ≤ d := fun d hd ↦ by
    rcases List.mem_cons.mp hd with rfl | h <;> [exact ht; exact ha d h]
  rw [fundamentalInterval_eq_orientedIco_add_pow hta, List.length_cons, convergentMatrix_cons]
  simp only [Matrix.of_apply]
  push_cast
  congr 2
  ring

/-- Explicit oriented-interval formula for `fundamentalInterval (t :: a.reverse)` (`1 ≤ t`). -/
theorem fundamentalInterval_cons_reverse {t : ℕ} {a : List ℕ} (ht : 1 ≤ t) (ha : ∀ d ∈ a, 1 ≤ d) :
    fundamentalInterval (t :: a.reverse) = orientedIco
      ((convergentMatrix a 1 1 : ℝ) / ((convergentMatrix a 1 0 : ℝ) + t * convergentMatrix a 1 1))
      ((convergentMatrix a 1 1 : ℝ) /
        ((convergentMatrix a 1 0 : ℝ) + t * convergentMatrix a 1 1) + (-1 : ℝ) ^ (a.length + 1) /
        (((convergentMatrix a 1 0 : ℝ) + t * convergentMatrix a 1 1) *
          ((convergentMatrix a 0 0 : ℝ) + convergentMatrix a 1 0 +
            t * ((convergentMatrix a 0 1 : ℝ) + convergentMatrix a 1 1)))) := by
  have har : ∀ d ∈ a.reverse, 1 ≤ d := by simpa using ha
  rw [fundamentalInterval_cons ht har, List.length_reverse, convergentMatrix_reverse_eq_of]
  simp only [Matrix.of_apply]

end FundamentalIntervals

/-! ### 2. Gauss--Kuzmin Measure, Reversal Symmetry, and Length-3 Benchmarks -/

section GaussKuzmin

/-- Scoped non-atomicity instance for `gaussMeasure` inside `Papers.arxiv_2511_01992`. -/
scoped instance instNullSingletonClassGaussMeasure : NullSingletonClass gaussMeasure :=
  ⟨gaussMeasure_singleton⟩

/-- Formula `gaussMeasure.real s = (1 / Real.log 2) * ∫ x in s, 1 / (1 + x)` on `[0, 1]`. -/
theorem gaussMeasure_real_eq_div_log_integral {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Icc (0 : ℝ) 1) :
    gaussMeasure.real s = (1 / Real.log 2) * ∫ x in s, 1 / (1 + x) := by
  rw [gaussMeasure_def, genGaussMeasure_real_apply zero_lt_one hs, inter_eq_left.mpr hsub,
    show genGaussDensity 1 = fun x : ℝ ↦ (1 / Real.log 2) * (1 / (1 + x)) from funext fun x ↦ by
      rw [← gaussDensity_def, gaussDensity_eq_one_div, one_div_mul_one_div], integral_const_mul]

/-- Discrete Gauss--Kuzmin single-digit probability `P_{GK}(d) = log₂(1 + 1 / (d (d + 2)))`. -/
noncomputable abbrev gaussKuzminDigitProb : ℕ → ℝ := GenContFract.gaussKuzminProb

theorem gaussKuzminDigitProb_def (d : ℕ) :
    gaussKuzminDigitProb d = Real.logb 2 (1 + 1 / ((d : ℝ) * ((d : ℝ) + 2))) := by
  cases d with
  | zero => simp [GenContFract.gaussKuzminProb_zero]
  | succ k => exact GenContFract.gaussKuzminProb_eq_logb (Nat.succ_pos k)

theorem gaussKuzminDigitProb_zero : gaussKuzminDigitProb 0 = 0 := GenContFract.gaussKuzminProb_zero

/-- For every positive integer `1 ≤ d`, `0 < gaussKuzminDigitProb d`. -/
theorem gaussKuzminDigitProb_pos {d : ℕ} (hd : 1 ≤ d) : 0 < gaussKuzminDigitProb d :=
  GenContFract.gaussKuzminProb_pos hd

/-- Normalization `∑_{k=0}^∞ P_{GK}(k + 1) = 1` of the Gauss--Kuzmin digit law. -/
theorem hasSum_gaussKuzminDigitProb : HasSum (fun k : ℕ ↦ gaussKuzminDigitProb (k + 1)) 1 := by
  simpa [GenContFract.gaussKuzminProb_zero] using
    (hasSum_nat_add_iff' 1).mpr GenContFract.hasSum_gaussKuzminProb

/-- Gauss--Kuzmin probability `P_{GK}(a) = gaussMeasure.real (cfCylinder a)` of `a : List ℕ`. -/
noncomputable def gaussKuzminProb (a : List ℕ) : ℝ := gaussMeasure.real (cfCylinder a)

theorem gaussKuzminProb_def (a : List ℕ) :
    gaussKuzminProb a = gaussMeasure.real (cfCylinder a) := by rfl

@[simp, grind =]
theorem gaussKuzminProb_nil : gaussKuzminProb [] = 1 := by
  have hmeas : gaussMeasure (Ico (0 : ℝ) 1) = gaussMeasure (Icc (0 : ℝ) 1) := by
    rw [← Ico_union_right zero_le_one, measure_union (by simp) (measurableSet_singleton 1),
      gaussMeasure_singleton, add_zero]
  rw [gaussKuzminProb_def, cfCylinder_nil, measureReal_def, hmeas, ← measureReal_def,
    gaussMeasure_real_Icc_zero ⟨zero_le_one, le_rfl⟩, gaussCDF_one]

/-- For positive-digit strings, `gaussKuzminProb a = gaussMeasure.real (fundamentalInterval a)`. -/
theorem gaussKuzminProb_eq_fundamentalInterval {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    gaussKuzminProb a = gaussMeasure.real (fundamentalInterval a) := by
  rw [gaussKuzminProb_def, measure_real_cfCylinder_eq_fundamentalInterval ha]

private lemma gaussMeasure_real_orientedIco {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) :
    gaussMeasure.real (orientedIco α β) = |Real.logb 2 ((1 + β) / (1 + α))| := by
  have hα0 : 0 ≤ α := hα.1
  have hβ0 : 0 ≤ β := hβ.1
  have hcdf : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      gaussCDF y - gaussCDF x = Real.logb 2 ((1 + y) / (1 + x)) := fun x y hx hy ↦ by
    rw [gaussCDF_eq, gaussCDF_eq, ← sub_div, ← Real.log_div (by linarith) (by linarith),
      Real.log_div_log]
  rcases le_or_gt α β with h | h
  · have hm : gaussMeasure (Ico α β) = gaussMeasure (Icc α β) := by
      rw [← Ico_union_right h, measure_union (by simp) (measurableSet_singleton β),
        gaussMeasure_singleton, add_zero]
    rw [orientedIco_of_le h, measureReal_def, hm, ← measureReal_def,
      gaussMeasure_real_Icc hα0 h hβ.2, hcdf α β hα0 hβ0,
      abs_of_nonneg (Real.logb_nonneg (by norm_num) ((one_le_div (by linarith)).mpr (by linarith)))]
  · rw [orientedIco_of_gt h, gaussMeasure_real_Ioc hβ0 h.le hα.2, hcdf β α hβ0 hα0,
      show (1 + α) / (1 + β) = ((1 + β) / (1 + α))⁻¹ from (inv_div _ _).symm, Real.logb_inv]
    exact (abs_of_neg (Real.logb_neg (by norm_num) (div_pos (by linarith) (by linarith))
      ((div_lt_one (by linarith)).mpr (by linarith)))).symm

/-- Explicit logarithmic formula `P_{GK}(a) = |log₂(1 + (-1)^n / ((p + q)(q' + q)))|`. -/
theorem gaussKuzminProb_eq_abs_logb {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    gaussKuzminProb a = |Real.logb 2 (1 + (-1 : ℝ) ^ a.length /
      (((convergentMatrix a 0 1 : ℝ) + convergentMatrix a 1 1) *
        ((convergentMatrix a 1 0 : ℝ) + convergentMatrix a 1 1)))| := by
  set p' : ℝ := (convergentMatrix a 0 0 : ℝ)
  set p : ℝ := (convergentMatrix a 0 1 : ℝ)
  set q' : ℝ := (convergentMatrix a 1 0 : ℝ)
  set q : ℝ := (convergentMatrix a 1 1 : ℝ)
  have hpos := one_le_cfStringSeq_of_pos ha
  have hq : 0 < q := Nat.cast_pos.mpr (one_le_convergentMatrix_one_one ha)
  have hq' : 0 ≤ q' := Nat.cast_nonneg _
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have hseq0 : cfNumSeqInt 0 (cfStringSeq a) a.length = (cfNumSeq (cfStringSeq a) a.length : ℤ) :=
    by rw [show (0 : ℤ) = (cfStringSeq a 0 : ℤ) by simp, cfNumSeqInt_natCast]
  have hα_mem : p / q ∈ Icc (0 : ℝ) 1 := cylinder_subset_Icc_zero_one hpos <| by
    rw [cylinder_eq_image hpos]
    refine ⟨0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
    rw [cylinderParamEval_at_zero]
    simp [p, q, convergentMatrix_zero_one, convergentMatrix_one_one, hseq0]
  have hβ_mem : (p' + p) / (q' + q) ∈ Icc (0 : ℝ) 1 := closedCylinder_subset_Icc_zero_one hpos <| by
    rw [closedCylinder_eq_image hpos]
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [cylinderParamEval_at_one, add_comm (cfNumSeqInt _ _ _ : ℝ), add_comm (cfDenSeq _ _ : ℝ)]
    simp [p', p, q', q, cast_convergentMatrix_zero_zero_real, convergentMatrix_zero_one,
      convergentMatrix_one_zero, convergentMatrix_one_one, hseq0]
  rw [gaussKuzminProb_eq_fundamentalInterval ha, fundamentalInterval_eq_orientedIco ha,
    gaussMeasure_real_orientedIco hα_mem hβ_mem]
  congr 2
  have hdet : p' * q - p * q' = (-1 : ℝ) ^ a.length := by
    have hz := det_convergentMatrix_int a
    rw [Matrix.det_fin_two] at hz
    simp only [Matrix.map_apply] at hz
    dsimp only [p', p, q', q]
    exact_mod_cast hz
  have hqp : 0 < p + q := by linarith
  have hqq' : 0 < q' + q := by linarith
  rw [show 1 + p / q = (p + q) / q by field_simp [hq.ne']; ring,
    show 1 + (p' + p) / (q' + q) = (p' + p + q' + q) / (q' + q) by field_simp [hqq'.ne']; ring]
  field_simp [hq.ne', hqp.ne', hqq'.ne']
  linear_combination hdet

/-- On single-digit strings `[d]` (`1 ≤ d`), `gaussKuzminProb [d] = gaussKuzminDigitProb d`. -/
theorem gaussKuzminProb_singleton {d : ℕ} (hd : 1 ≤ d) :
    gaussKuzminProb [d] = gaussKuzminDigitProb d := by
  have ha : ∀ x ∈ [d], 1 ≤ x := by simp [hd]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [gaussKuzminProb_eq_abs_logb ha, convergentMatrix_singleton, List.length_singleton, pow_one,
    cfDigitMatrix_zero_one, cfDigitMatrix_one_zero, cfDigitMatrix_one_one, Nat.cast_one,
    gaussKuzminDigitProb_def, show 1 + (-1 : ℝ) / ((1 + (d : ℝ)) * (1 + (d : ℝ))) =
      (1 + 1 / ((d : ℝ) * ((d : ℝ) + 2)))⁻¹ by
    field_simp [(by linarith : 1 + (d : ℝ) ≠ 0), (by positivity : (d : ℝ) * ((d : ℝ) + 2) ≠ 0)]
    ring, Real.logb_inv, abs_neg]
  exact abs_of_pos (Real.logb_pos (by norm_num) (lt_add_of_pos_right 1 (by positivity)))

/-- For every string `a` of positive integers, `0 < gaussKuzminProb a`. -/
theorem gaussKuzminProb_pos {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) : 0 < gaussKuzminProb a := by
  cases a with
  | nil => simp
  | cons d₀ rest =>
    rw [gaussKuzminProb_eq_abs_logb ha, abs_pos]
    set D : ℝ := ((convergentMatrix (d₀ :: rest) 0 1 : ℝ) + convergentMatrix (d₀ :: rest) 1 1) *
      ((convergentMatrix (d₀ :: rest) 1 0 : ℝ) + convergentMatrix (d₀ :: rest) 1 1)
    have hp : (1 : ℝ) ≤ convergentMatrix (d₀ :: rest) 0 1 :=
      Nat.one_le_cast.mpr (one_le_convergentMatrix_zero_one (List.cons_ne_nil d₀ rest) ha)
    have hq : (1 : ℝ) ≤ convergentMatrix (d₀ :: rest) 1 1 :=
      Nat.one_le_cast.mpr (one_le_convergentMatrix_one_one ha)
    have hq' : (0 : ℝ) ≤ convergentMatrix (d₀ :: rest) 1 0 := Nat.cast_nonneg _
    have hD : 2 ≤ D := by dsimp only [D]; nlinarith
    rcases Nat.even_or_odd (d₀ :: rest).length with he | ho
    · rw [he.neg_one_pow]
      exact (Real.logb_pos (by norm_num) (lt_add_of_pos_right 1 (by positivity))).ne'
    · rw [ho.neg_one_pow, show 1 + (-1 : ℝ) / D = 1 - 1 / D by ring]
      have hdiv_pos : 0 < 1 / D := by positivity
      have hdiv_lt : 1 / D < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      exact (Real.logb_neg (by norm_num) (by linarith) (by linarith)).ne

/-- Reversal symmetry `gaussKuzminProb a = gaussKuzminProb a.reverse` for positive-digit strings. -/
theorem gaussKuzminProb_reverse {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    gaussKuzminProb a = gaussKuzminProb a.reverse := by
  have har : ∀ d ∈ a.reverse, 1 ≤ d := by simpa using ha
  rw [gaussKuzminProb_eq_abs_logb ha, gaussKuzminProb_eq_abs_logb har, List.length_reverse,
    convergentMatrix_reverse_eq_of]
  simp only [Matrix.of_apply]
  congr 4
  ring

/-- Reversal symmetry `gaussMeasure (cfCylinder a) = gaussMeasure (cfCylinder a.reverse)`. -/
theorem gaussMeasure_cfCylinder_reverse {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    gaussMeasure (cfCylinder a) = gaussMeasure (cfCylinder a.reverse) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top gaussMeasure (cfCylinder a)),
    ← ENNReal.ofReal_toReal (measure_ne_top gaussMeasure (cfCylinder a.reverse)),
    ← measureReal_def, ← measureReal_def, ← gaussKuzminProb_def, ← gaussKuzminProb_def,
    gaussKuzminProb_reverse ha]

/-- Reversal symmetry `gaussMeasure (fundamentalInterval a) = gaussMeasure (fundamentalInterval
a.reverse)`. -/
theorem gaussMeasure_fundamentalInterval_reverse {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    gaussMeasure (fundamentalInterval a) = gaussMeasure (fundamentalInterval a.reverse) := by
  have har : ∀ d ∈ a.reverse, 1 ≤ d := by simpa using ha
  rw [← measure_cfCylinder_eq_fundamentalInterval ha,
    ← measure_cfCylinder_eq_fundamentalInterval har, gaussMeasure_cfCylinder_reverse ha]

private lemma fundamentalInterval_triple_eq {d₁ d₂ d₃ : ℕ} {l r : ℝ}
    (ha : ∀ d ∈ [d₁, d₂, d₃], 1 ≤ d := by simp) (hgt : l < r := by norm_num)
    (hl : ((convergentMatrix [d₁, d₂, d₃] 0 0 : ℝ) + convergentMatrix [d₁, d₂, d₃] 0 1) /
      ((convergentMatrix [d₁, d₂, d₃] 1 0 : ℝ) + convergentMatrix [d₁, d₂, d₃] 1 1) = l := by
        norm_num [convergentMatrix_cons, convergentMatrix_singleton])
    (hr : (convergentMatrix [d₁, d₂, d₃] 0 1 : ℝ) / convergentMatrix [d₁, d₂, d₃] 1 1 = r := by
      norm_num [convergentMatrix_cons, convergentMatrix_singleton]) :
    fundamentalInterval [d₁, d₂, d₃] = Ioc l r := by
  rw [fundamentalInterval_eq_orientedIco ha, hl, hr, orientedIco_of_gt hgt]

private lemma fundamentalInterval_and_cfCylinder_triple_eq {d₁ d₂ d₃ : ℕ} {l r : ℝ}
    (ha : ∀ d ∈ [d₁, d₂, d₃], 1 ≤ d := by simp) (h2 : 2 ≤ d₃ := by omega)
    (hf : fundamentalInterval [d₁, d₂, d₃] = Ioc l r := by exact fundamentalInterval_triple_eq) :
    fundamentalInterval [d₁, d₂, d₃] = Ioc l r ∧ cfCylinder [d₁, d₂, d₃] = Ioc l r :=
  ⟨hf, (cfCylinder_eq_fundamentalInterval_of_two_le_getLast (by simp) ha (by simpa)).trans hf⟩

private lemma gaussKuzminProb_triple_eq {d₁ d₂ d₃ : ℕ} {m : ℝ}
    (ha : ∀ d ∈ [d₁, d₂, d₃], 1 ≤ d := by simp) (hm : 2 ≤ m := by norm_num)
    (hD : ((convergentMatrix [d₁, d₂, d₃] 0 1 : ℝ) + convergentMatrix [d₁, d₂, d₃] 1 1) *
      ((convergentMatrix [d₁, d₂, d₃] 1 0 : ℝ) + convergentMatrix [d₁, d₂, d₃] 1 1) = m := by
        norm_num [convergentMatrix_cons, convergentMatrix_singleton]) :
    gaussKuzminProb [d₁, d₂, d₃] = -Real.logb 2 (1 - 1 / m) := by
  rw [gaussKuzminProb_eq_abs_logb ha, hD, show (1 : ℝ) +
      (-1 : ℝ) ^ ([d₁, d₂, d₃] : List ℕ).length / m = 1 - 1 / m by simp [List.length_cons]; ring]
  have hpos : 0 < 1 / m := by positivity
  have hlt : 1 / m < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  exact abs_of_neg (Real.logb_neg (by norm_num) (by linarith) (by linarith))

private lemma neg_logb_one_sub_ne {m n : ℝ} (hm : 1 < m := by norm_num)
    (hn : 1 < n := by norm_num) (hne : m ≠ n := by norm_num) :
    -Real.logb 2 (1 - 1 / m) ≠ -Real.logb 2 (1 - 1 / n) := by
  intro heq
  have hlog := neg_inj.mp heq
  have hm_pos : 0 < 1 - 1 / m := by linarith [(div_lt_one (by linarith)).mpr hm]
  have hn_pos : 0 < 1 - 1 / n := by linarith [(div_lt_one (by linarith)).mpr hn]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (Real.logb_lt_logb (by norm_num) hm_pos
      (by linarith [one_div_lt_one_div_of_lt (by linarith) hlt])).ne hlog
  · exact (Real.logb_lt_logb (by norm_num) hn_pos
      (by linarith [one_div_lt_one_div_of_lt (by linarith) hgt])).ne' hlog

/-- Exact fundamental interval and symbolic cylinder `(16 / 21, 13 / 17]` for `[1, 3, 4]`. -/
theorem fundamentalInterval_one_three_four :
    fundamentalInterval [1, 3, 4] = Ioc (16 / 21 : ℝ) (13 / 17) ∧
      cfCylinder [1, 3, 4] = Ioc (16 / 21 : ℝ) (13 / 17) :=
  fundamentalInterval_and_cfCylinder_triple_eq

/-- Exact fundamental interval and symbolic cylinder `(17 / 21, 13 / 16]` for `[1, 4, 3]`. -/
theorem fundamentalInterval_one_four_three :
    fundamentalInterval [1, 4, 3] = Ioc (17 / 21 : ℝ) (13 / 16) ∧
      cfCylinder [1, 4, 3] = Ioc (17 / 21 : ℝ) (13 / 16) :=
  fundamentalInterval_and_cfCylinder_triple_eq

/-- Exact fundamental interval and symbolic cylinder `(6 / 23, 5 / 19]` for `[3, 1, 4]`. -/
theorem fundamentalInterval_three_one_four :
    fundamentalInterval [3, 1, 4] = Ioc (6 / 23 : ℝ) (5 / 19) ∧
      cfCylinder [3, 1, 4] = Ioc (6 / 23 : ℝ) (5 / 19) :=
  fundamentalInterval_and_cfCylinder_triple_eq

/-- Exact fundamental interval `fundamentalInterval [3, 4, 1] = (9 / 29, 5 / 16]`. -/
theorem fundamentalInterval_three_four_one :
    fundamentalInterval [3, 4, 1] = Ioc (9 / 29 : ℝ) (5 / 16) :=
  fundamentalInterval_triple_eq

/-- Exact fundamental interval and symbolic cylinder `(5 / 24, 4 / 19]` for `[4, 1, 3]`. -/
theorem fundamentalInterval_four_one_three :
    fundamentalInterval [4, 1, 3] = Ioc (5 / 24 : ℝ) (4 / 19) ∧
      cfCylinder [4, 1, 3] = Ioc (5 / 24 : ℝ) (4 / 19) :=
  fundamentalInterval_and_cfCylinder_triple_eq

/-- Exact fundamental interval `fundamentalInterval [4, 3, 1] = (7 / 30, 4 / 17]`. -/
theorem fundamentalInterval_four_three_one :
    fundamentalInterval [4, 3, 1] = Ioc (7 / 30 : ℝ) (4 / 17) :=
  fundamentalInterval_triple_eq

/-- Exact evaluation `gaussKuzminProb [3, 1, 4] = -Real.logb 2 (1 - 1 / 552)`. -/
theorem gaussKuzminProb_three_one_four_eq_neg_logb :
    gaussKuzminProb [3, 1, 4] = -Real.logb 2 (1 - 1 / 552) :=
  gaussKuzminProb_triple_eq

/-- Exact evaluation `gaussKuzminProb [3, 1, 4] = Real.logb 2 (1 + 1 / 551)`. -/
theorem gaussKuzminProb_three_one_four :
    gaussKuzminProb [3, 1, 4] = Real.logb 2 (1 + 1 / 551) := by
  rw [gaussKuzminProb_three_one_four_eq_neg_logb,
    show (1 - 1 / 552 : ℝ) = (1 + 1 / 551)⁻¹ by norm_num, Real.logb_inv, neg_neg]

/-- Exact evaluations `gaussKuzminProb [4, 1, 3] = -Real.logb 2 (1 - 1 / 552)` and
`Real.logb 2 (1 + 1 / 551)`. -/
theorem gaussKuzminProb_four_one_three :
    gaussKuzminProb [4, 1, 3] = -Real.logb 2 (1 - 1 / 552) ∧
      gaussKuzminProb [4, 1, 3] = Real.logb 2 (1 + 1 / 551) := by
  have hrev := gaussKuzminProb_reverse (a := [4, 1, 3]) (by simp)
  exact ⟨hrev.trans gaussKuzminProb_three_one_four_eq_neg_logb,
    hrev.trans gaussKuzminProb_three_one_four⟩

/-- Exact evaluation `gaussKuzminProb [1, 4, 3] = -Real.logb 2 (1 - 1 / 609)`. -/
theorem gaussKuzminProb_one_four_three :
    gaussKuzminProb [1, 4, 3] = -Real.logb 2 (1 - 1 / 609) :=
  gaussKuzminProb_triple_eq

/-- Exact evaluation `gaussKuzminProb [3, 4, 1] = -Real.logb 2 (1 - 1 / 609)`. -/
theorem gaussKuzminProb_three_four_one :
    gaussKuzminProb [3, 4, 1] = -Real.logb 2 (1 - 1 / 609) :=
  gaussKuzminProb_triple_eq

/-- Exact evaluation `gaussKuzminProb [1, 3, 4] = -Real.logb 2 (1 - 1 / 630)`. -/
theorem gaussKuzminProb_one_three_four :
    gaussKuzminProb [1, 3, 4] = -Real.logb 2 (1 - 1 / 630) :=
  gaussKuzminProb_triple_eq

/-- Exact evaluation `gaussKuzminProb [4, 3, 1] = -Real.logb 2 (1 - 1 / 630)`. -/
theorem gaussKuzminProb_four_three_one :
    gaussKuzminProb [4, 3, 1] = -Real.logb 2 (1 - 1 / 630) :=
  gaussKuzminProb_triple_eq

/-- Disproof of the off-by-one denominator `-Real.logb 2 (1 - 1 / 551)` for `[3, 1, 4]`. -/
theorem gaussKuzminProb_three_one_four_ne_paper_formula :
    gaussKuzminProb [3, 1, 4] ≠ -Real.logb 2 (1 - 1 / 551) :=
  gaussKuzminProb_three_one_four_eq_neg_logb.trans_ne neg_logb_one_sub_ne

/-- Disproof of the off-by-one denominator `-Real.logb 2 (1 - 1 / 608)` for `[3, 4, 1]`. -/
theorem gaussKuzminProb_three_four_one_ne_paper_formula :
    gaussKuzminProb [3, 4, 1] ≠ -Real.logb 2 (1 - 1 / 608) :=
  gaussKuzminProb_three_four_one.trans_ne neg_logb_one_sub_ne

/-- Disproof of the off-by-one denominator `-Real.logb 2 (1 - 1 / 629)` for `[1, 3, 4]`. -/
theorem gaussKuzminProb_one_three_four_ne_paper_formula :
    gaussKuzminProb [1, 3, 4] ≠ -Real.logb 2 (1 - 1 / 629) :=
  gaussKuzminProb_one_three_four.trans_ne neg_logb_one_sub_ne

/-- Disproof of the off-by-one denominator `-Real.logb 2 (1 - 1 / 551)` for `[4, 1, 3]`. -/
theorem gaussKuzminProb_four_one_three_ne_paper_formula :
    gaussKuzminProb [4, 1, 3] ≠ -Real.logb 2 (1 - 1 / 551) :=
  gaussKuzminProb_four_one_three.1.trans_ne neg_logb_one_sub_ne

/-- Disproof of the off-by-one denominator `-Real.logb 2 (1 - 1 / 608)` for `[1, 4, 3]`. -/
theorem gaussKuzminProb_one_four_three_ne_paper_formula :
    gaussKuzminProb [1, 4, 3] ≠ -Real.logb 2 (1 - 1 / 608) :=
  gaussKuzminProb_one_four_three.trans_ne neg_logb_one_sub_ne

/-- Disproof of the off-by-one denominator `-Real.logb 2 (1 - 1 / 629)` for `[4, 3, 1]`. -/
theorem gaussKuzminProb_four_three_one_ne_paper_formula :
    gaussKuzminProb [4, 3, 1] ≠ -Real.logb 2 (1 - 1 / 629) :=
  gaussKuzminProb_four_three_one.trans_ne neg_logb_one_sub_ne

/-- Order-dependence witness: `gaussKuzminProb [3, 1, 4] ≠ gaussKuzminProb [3, 4, 1]`. -/
theorem gaussKuzminProb_three_one_four_ne_three_four_one :
    gaussKuzminProb [3, 1, 4] ≠ gaussKuzminProb [3, 4, 1] := by
  rw [gaussKuzminProb_three_one_four_eq_neg_logb, gaussKuzminProb_three_four_one]
  exact neg_logb_one_sub_ne

private lemma gaussKuzminDigitProb_le_div {d : ℕ} (hd : 1 ≤ d) :
    gaussKuzminDigitProb d ≤ (1 / ((d : ℝ) * ((d : ℝ) + 2))) / (69 / 100) := by
  have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) hlog2_lo
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlog : Real.log (1 + 1 / ((d : ℝ) * ((d : ℝ) + 2))) ≤ 1 / ((d : ℝ) * ((d : ℝ) + 2)) := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((d : ℝ) * (d + 2)) by positivity)]
  rw [gaussKuzminDigitProb_def, ← Real.log_div_log]
  exact (div_le_div_of_nonneg_right hlog hlog2_pos.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog2_lo.le)

/-- Non-independence witness: `P_{GK}([3, 1, 4]) ≠ P_{GK}(3) P_{GK}(1) P_{GK}(4)`. -/
theorem gaussKuzminProb_three_one_four_ne_prod :
    gaussKuzminProb [3, 1, 4] ≠
      gaussKuzminDigitProb 3 * gaussKuzminDigitProb 1 * gaussKuzminDigitProb 4 := by
  have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) hlog2_lo
  have hlhs_lo : 5 / 1932 < gaussKuzminProb [3, 1, 4] := by
    rw [gaussKuzminProb_three_one_four, ← Real.log_div_log]
    have h552 : (1 / 552 : ℝ) ≤ Real.log (1 + 1 / 551) := by
      have hlog_inv := Real.log_le_sub_one_of_pos (x := 551 / 552) (by norm_num)
      rw [show (551 / 552 : ℝ) = (1 + 1 / 551)⁻¹ by norm_num, Real.log_inv] at hlog_inv
      linarith
    exact (by norm_num : (5 / 1932 : ℝ) = (1 / 552) / (7 / 10)).trans_lt <|
      (div_lt_div_of_pos_left (by norm_num) hlog2_pos hlog2_hi).trans_le
        (div_le_div_of_nonneg_right h552 hlog2_pos.le)
  have hp3 : gaussKuzminDigitProb 3 ≤ (1 / 15) / (69 / 100) :=
    (gaussKuzminDigitProb_le_div (d := 3) (by omega)).trans_eq (by norm_num)
  have hp4 : gaussKuzminDigitProb 4 ≤ (1 / 24) / (69 / 100) :=
    (gaussKuzminDigitProb_le_div (d := 4) (by omega)).trans_eq (by norm_num)
  have hp1 : gaussKuzminDigitProb 1 ≤ (3 / 10) / (69 / 100) := by
    rw [gaussKuzminDigitProb_def, ← Real.log_div_log]
    have h43 : Real.log (1 + 1 / ((1 : ℕ) * ((1 : ℕ) + 2) : ℝ)) ≤ 3 / 10 := by
      rw [show (1 + 1 / ((1 : ℕ) * ((1 : ℕ) + 2) : ℝ)) = (4 : ℝ) / 3 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
      linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
    exact (div_le_div_of_nonneg_right h43 hlog2_pos.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog2_lo.le)
  have hnn1 := (gaussKuzminDigitProb_pos (d := 1) (by omega)).le
  have hnn4 := (gaussKuzminDigitProb_pos (d := 4) (by omega)).le
  have hrhs_hi := (mul_le_mul (mul_le_mul hp3 hp1 hnn1 (by norm_num)) hp4 hnn4
    (by norm_num)).trans_eq (by norm_num : ((1 / 15 : ℝ) / (69 / 100)) *
      ((3 / 10) / (69 / 100)) * ((1 / 24) / (69 / 100)) = 2500 / 985527)
  exact (lt_of_le_of_lt hrhs_hi (lt_trans (by norm_num) hlhs_lo)).ne'

end GaussKuzmin

end Papers.arxiv_2511_01992
