module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chakraborty, Angelia Nedić,
   "Randomized Feasibility-Update Algorithms for Stochastic Variational Inequality Problems",
   arXiv:2509.12613 (v3), https://arxiv.org/abs/2509.12613v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12613.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Infinite Constraint Families, Worked Examples, and Expectation Reformulation Degeneracy

Verification of Assumption 5 for infinite constraint families via
error bounds and sampling probability lower bounds (`Lemma 4`), worked
uncountable and countable infinite constraint examples (`Example 1` and `Example 2`), and the
failure of strict Slater feasibility and the Mangasarian–Fromovitz constraint qualification (MFCQ)
for the positive-part expectation reformulation (`Appendix A`).

## Main definitions

- `supPosConstraint`: the supremum positive violation `G^+(x) = sSup {r | ∃ a, r = max (g a x) 0}`.
- `example1Y`, `example1Constraint`, `example1BaseMeasure`, `example1RV`: uncountable constraint
  family on `Y = [-1, 1]` indexed by `a ∈ [0, 1]` with uniform sampling.
- `example2Y`, `example2Constraint`, `example2Measure`: countable constraint family on
  `Y = [-1, 1]` indexed by `n ∈ ℕ` (representing `j = n + 1`) with geometric weights `2^{-(n+1)}`.
- `expectationReformulation`: the positive-part expectation reformulation
  `ψ̄(x) = ∫ a, max (g a x) 0 ∂P`.

## Main results

- `lem_inf_const`, `lem_inf_const_rv`: `Lemma 4` showing that a global
  error bound with constant `γbar` and sampling condition with constants `(ρ, p₀)` imply
  Assumption 5 with `c = γbar ^ 2 / (p₀ * ρ ^ 2)`.
- `example1_assumption5`, `example2_assumption5`: concrete verifications of Assumption 5 with
  `c = 8 / 9` (`Example 1`) and `c = 16 / 27` (`Example 2`).
- `expectationReformulation_nonneg`, `not_exists_strict_slater_expectationReformulation`,
  `zero_mem_hilbertSubdiff_expectationReformulation`, `not_mfcq_expectationReformulation`:
  nonnegativity, absence of strict Slater points, inclusion `0 ∈ ∂ψ̄(x^*)`, and incompatibility
  with MFCQ (`Appendix A`).

## Source correspondence

Read against `main.tex` (`arXiv:2509.12613v3`):

- Section 4 (`\label{sec:rand_feas_updates}`, lines 583–623): `\label{asum-regularmod}`,
  `G^+(x)`, `Example 1`, and `Example 2`.
- Appendix A (`\label{app_flaw}`, lines 1639–1664): positive-part expectation reformulation
  `ψ̄(x)` and failure of `\eqref{MFCQ}`.
-/

public section

open Set MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2509_12613

noncomputable section

section SupremumViolation

variable {H α : Type*}

/-- The supremum positive constraint violation `G^+(x) = sup_{a ∈ α} max (g a x) 0`. -/
def supPosConstraint (g : α → H → ℝ) (x : H) : ℝ :=
  sSup {r : ℝ | ∃ a : α, r = max (g a x) 0}

private lemma supPosConstraint_set_eq_range (g : α → H → ℝ) (x : H) :
    {r : ℝ | ∃ a : α, r = max (g a x) 0} = Set.range (fun a ↦ max (g a x) 0) := by
  ext r
  simp [eq_comm]

/-- The supremum positive violation `supPosConstraint g x` is always nonnegative. -/
theorem supPosConstraint_nonneg (g : α → H → ℝ) (x : H) :
    0 ≤ supPosConstraint g x := by
  apply Real.sSup_nonneg
  rintro r ⟨a, rfl⟩
  exact le_max_right (g a x) 0

/-- Every individual positive constraint violation is bounded above by `supPosConstraint g x`
whenever the violations are bounded above. -/
theorem le_supPosConstraint {g : α → H → ℝ} {x : H}
    (hbd : BddAbove (Set.range fun a ↦ max (g a x) 0)) (a : α) :
    max (g a x) 0 ≤ supPosConstraint g x := by
  change max (g a x) 0 ≤ sSup {r : ℝ | ∃ b : α, r = max (g b x) 0}
  rw [supPosConstraint_set_eq_range]
  exact le_csSup hbd ⟨a, rfl⟩

/-- If every positive violation is at most `c` with `0 ≤ c`, then `supPosConstraint g x ≤ c`. -/
theorem supPosConstraint_le_of_forall {g : α → H → ℝ} {x : H} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ a, max (g a x) 0 ≤ c) :
    supPosConstraint g x ≤ c := by
  apply Real.sSup_le _ hc
  rintro r ⟨a, rfl⟩
  exact h a

/-- If `g a x ≤ 0` for all `a`, then `supPosConstraint g x = 0`. -/
theorem supPosConstraint_eq_zero_of_forall_nonpos {g : α → H → ℝ} {x : H}
    (h : ∀ a, g a x ≤ 0) :
    supPosConstraint g x = 0 := by
  refine le_antisymm (supPosConstraint_le_of_forall le_rfl fun a ↦ ?_) (supPosConstraint_nonneg g x)
  exact max_le (h a) le_rfl

/-- At any feasible point `x ∈ feasibleSet Y g`, the supremum violation vanishes. -/
theorem supPosConstraint_eq_zero_of_mem {Y : Set H} {g : α → H → ℝ} {x : H}
    (hx : x ∈ feasibleSet Y g) :
    supPosConstraint g x = 0 :=
  supPosConstraint_eq_zero_of_forall_nonpos (mem_feasibleSet_iff.mp hx).1

end SupremumViolation

section InfiniteConstraintsLemma

/-- If a global error bound with constant `γbar` and a sampling probability lower bound `(ρ, p₀)`
hold on `Y`, then the squared distance to `feasibleSet Y g` is bounded by
`(γbar ^ 2 / (p₀ * ρ ^ 2))` times the second moment of the positive constraint violation. -/
theorem lem_inf_const {H α : Type*} [PseudoMetricSpace H] [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {Y : Set H} {g : α → H → ℝ}
    {γbar ρ p₀ : ℝ} (hρ₀ : 0 < ρ) (hp₀ : 0 < p₀)
    (herr : ∀ x ∈ Y, Metric.infDist x (feasibleSet Y g) ≤ γbar * supPosConstraint g x)
    (hsamp : ∀ x ∈ Y,
      ENNReal.ofReal p₀ ≤ P {a : α | ρ * supPosConstraint g x ≤ max (g a x) 0})
    (hmeas : ∀ x ∈ Y, Measurable (fun a ↦ max (g a x) 0))
    (hint : ∀ x ∈ Y, Integrable (fun a ↦ (max (g a x) 0) ^ 2) P) :
    ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤
        (γbar ^ 2 / (p₀ * ρ ^ 2)) * ∫ a, (max (g a x) 0) ^ 2 ∂P := by
  intro x hx
  set E : Set α := {a : α | ρ * supPosConstraint g x ≤ max (g a x) 0}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const (hmeas x hx)
  have hG_nn : 0 ≤ supPosConstraint g x := supPosConstraint_nonneg g x
  have hρG_nn : 0 ≤ ρ * supPosConstraint g x := mul_nonneg hρ₀.le hG_nn
  have hpt : ∀ a : α,
      E.indicator (fun _ ↦ (ρ * supPosConstraint g x) ^ 2) a ≤ (max (g a x) 0) ^ 2 := by
    intro a
    by_cases ha : a ∈ E
    · rw [Set.indicator_of_mem ha]
      exact pow_le_pow_left₀ hρG_nn ha 2
    · rw [Set.indicator_of_notMem ha]
      exact sq_nonneg _
  have hind_int : Integrable (E.indicator (fun _ ↦ (ρ * supPosConstraint g x) ^ 2)) P :=
    (integrable_const _).indicator hE_meas
  have hint_mono :
      ∫ a, E.indicator (fun _ ↦ (ρ * supPosConstraint g x) ^ 2) a ∂P ≤
        ∫ a, (max (g a x) 0) ^ 2 ∂P :=
    integral_mono hind_int (hint x hx) hpt
  have hind_eval :
      ∫ a, E.indicator (fun _ ↦ (ρ * supPosConstraint g x) ^ 2) a ∂P =
        (P E).toReal * (ρ * supPosConstraint g x) ^ 2 := by
    rw [integral_indicator_const _ hE_meas, smul_eq_mul, Measure.real_def]
  have hp_le : p₀ ≤ (P E).toReal := by
    have h1 := ENNReal.toReal_mono (measure_ne_top P E) (hsamp x hx)
    rwa [ENNReal.toReal_ofReal hp₀.le] at h1
  have hlower : p₀ * (ρ * supPosConstraint g x) ^ 2 ≤ ∫ a, (max (g a x) 0) ^ 2 ∂P := by
    calc p₀ * (ρ * supPosConstraint g x) ^ 2
        ≤ (P E).toReal * (ρ * supPosConstraint g x) ^ 2 :=
          mul_le_mul_of_nonneg_right hp_le (sq_nonneg _)
      _ = ∫ a, E.indicator (fun _ ↦ (ρ * supPosConstraint g x) ^ 2) a ∂P := hind_eval.symm
      _ ≤ ∫ a, (max (g a x) 0) ^ 2 ∂P := hint_mono
  have hdist_sq : Metric.infDist x (feasibleSet Y g) ^ 2 ≤ (γbar * supPosConstraint g x) ^ 2 :=
    pow_le_pow_left₀ Metric.infDist_nonneg (herr x hx) 2
  have hden_pos : 0 < p₀ * ρ ^ 2 := mul_pos hp₀ (sq_pos_of_pos hρ₀)
  have hcoeff_nn : 0 ≤ γbar ^ 2 / (p₀ * ρ ^ 2) := div_nonneg (sq_nonneg γbar) hden_pos.le
  have hcancel :
      (γbar * supPosConstraint g x) ^ 2 =
        (γbar ^ 2 / (p₀ * ρ ^ 2)) * (p₀ * (ρ * supPosConstraint g x) ^ 2) := by
    have hden_ne : p₀ * ρ ^ 2 ≠ 0 := hden_pos.ne'
    field_simp
  calc Metric.infDist x (feasibleSet Y g) ^ 2
      ≤ (γbar * supPosConstraint g x) ^ 2 := hdist_sq
    _ = (γbar ^ 2 / (p₀ * ρ ^ 2)) * (p₀ * (ρ * supPosConstraint g x) ^ 2) := hcancel
    _ ≤ (γbar ^ 2 / (p₀ * ρ ^ 2)) * ∫ a, (max (g a x) 0) ^ 2 ∂P :=
        mul_le_mul_of_nonneg_left hlower hcoeff_nn

/-- Random-variable form of the infinite-constraint regularity bound for a measurable index sampler
`ω : Ω → α` on a probability space `(Ω, P)`, matching the regularity hypothesis of
`thm_inf_updates_condExp_sum`. -/
theorem lem_inf_const_rv {H α Ω : Type*} [PseudoMetricSpace H]
    [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Set H} {g : α → H → ℝ} {ω : Ω → α} (hω : Measurable ω)
    {γbar ρ p₀ : ℝ} (hρ₀ : 0 < ρ) (hp₀ : 0 < p₀)
    (herr : ∀ x ∈ Y, Metric.infDist x (feasibleSet Y g) ≤ γbar * supPosConstraint g x)
    (hsamp : ∀ x ∈ Y,
      ENNReal.ofReal p₀ ≤ P {s : Ω | ρ * supPosConstraint g x ≤ max (g (ω s) x) 0})
    (hmeas : ∀ x ∈ Y, Measurable (fun a ↦ max (g a x) 0))
    (hint : ∀ x ∈ Y, Integrable (fun s ↦ (max (g (ω s) x) 0) ^ 2) P) :
    ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤
        (γbar ^ 2 / (p₀ * ρ ^ 2)) * ∫ s, (max (g (ω s) x) 0) ^ 2 ∂P := by
  have : IsProbabilityMeasure (P.map ω) :=
    ⟨by rw [Measure.map_apply hω MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsamp_map : ∀ x ∈ Y,
      ENNReal.ofReal p₀ ≤ (P.map ω) {a : α | ρ * supPosConstraint g x ≤ max (g a x) 0} := by
    intro x hx
    have hE : MeasurableSet {a : α | ρ * supPosConstraint g x ≤ max (g a x) 0} :=
      measurableSet_le measurable_const (hmeas x hx)
    rw [Measure.map_apply hω hE]
    exact hsamp x hx
  have hint_map : ∀ x ∈ Y, Integrable (fun a ↦ (max (g a x) 0) ^ 2) (P.map ω) := by
    intro x hx
    have hf_meas : AEStronglyMeasurable (fun a ↦ (max (g a x) 0) ^ 2) (P.map ω) :=
      ((hmeas x hx).pow_const 2).aestronglyMeasurable
    exact (integrable_map_measure hf_meas hω.aemeasurable).mpr (hint x hx)
  intro x hx
  have hmain := lem_inf_const (P := P.map ω) hρ₀ hp₀ herr hsamp_map hmeas hint_map x hx
  have hf_meas : AEStronglyMeasurable (fun a ↦ (max (g a x) 0) ^ 2) (P.map ω) :=
    ((hmeas x hx).pow_const 2).aestronglyMeasurable
  rw [integral_map hω.aemeasurable hf_meas] at hmain
  exact hmain

end InfiniteConstraintsLemma

section Example1

/-- Base domain `Y = [-1, 1]` for the uncountable linear constraint family. -/
def example1Y : Set ℝ := Set.Icc (-1 : ℝ) 1

/-- Uncountable constraint family `g_a(x) = (1 + a) x` for `a ∈ [0, 1]`. -/
def example1Constraint (a : Set.Icc (0 : ℝ) 1) (x : ℝ) : ℝ :=
  (1 + (a : ℝ)) * x

/-- Lebesgue measure restricted to `[0, 1]`, modeling `Unif[0, 1]` on `ℝ`. -/
def example1BaseMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Clamping map `ℝ → [0, 1]` realizing a uniform `[0, 1]` random index under
`example1BaseMeasure`. -/
def example1RV (t : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 t), by
    constructor
    · exact le_max_left 0 _
    · exact max_le zero_le_one (min_le_left 1 t)⟩

/-- `example1BaseMeasure` is a probability measure on `ℝ`. -/
theorem example1BaseMeasure_isProbabilityMeasure :
    IsProbabilityMeasure example1BaseMeasure := by
  constructor
  change (volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ = 1
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num

/-- `example1RV` is measurable. -/
theorem measurable_example1RV : Measurable example1RV := by
  have hcont : Continuous (fun t : ℝ ↦ max (0 : ℝ) (min 1 t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact hcont.measurable.subtype_mk

private lemma example1RV_val_of_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (example1RV t : ℝ) = t := by
  change max 0 (min 1 t) = t
  rw [min_eq_right ht.2, max_eq_right ht.1]

/-- The feasible set for `example1Constraint` on `example1Y` is `[-1, 0]`. -/
theorem example1_feasibleSet :
    feasibleSet example1Y example1Constraint = Set.Icc (-1 : ℝ) 0 := by
  ext x
  rw [mem_feasibleSet_iff]
  constructor
  · rintro ⟨hcon, hxY⟩
    refine ⟨hxY.1, ?_⟩
    have h0 := hcon ⟨0, by norm_num⟩
    change (1 + (0 : ℝ)) * x ≤ 0 at h0
    linarith
  · intro hx
    refine ⟨fun a ↦ ?_, ⟨hx.1, hx.2.trans zero_le_one⟩⟩
    change (1 + (a : ℝ)) * x ≤ 0
    have ha : 0 ≤ 1 + (a : ℝ) := by linarith [a.2.1]
    exact mul_nonpos_of_nonneg_of_nonpos ha hx.2

/-- For `x > 0`, the supremum violation of `example1Constraint` equals `2 * x`. -/
theorem example1_supPosConstraint_of_pos {x : ℝ} (hx : 0 < x) :
    supPosConstraint example1Constraint x = 2 * x := by
  have hupper : ∀ a : Set.Icc (0 : ℝ) 1, max (example1Constraint a x) 0 ≤ 2 * x := by
    intro a
    refine max_le ?_ (by linarith)
    change (1 + (a : ℝ)) * x ≤ 2 * x
    nlinarith [a.2.2]
  have hbdd : BddAbove (Set.range fun a : Set.Icc (0 : ℝ) 1 ↦ max (example1Constraint a x) 0) :=
    ⟨2 * x, by rintro _ ⟨a, rfl⟩; exact hupper a⟩
  refine le_antisymm (supPosConstraint_le_of_forall (by linarith) hupper) ?_
  have h1 := le_supPosConstraint hbdd ⟨1, by norm_num⟩
  have heq : max (example1Constraint ⟨1, by norm_num⟩ x) 0 = 2 * x := by
    change max ((1 + (1 : ℝ)) * x) 0 = 2 * x
    rw [max_eq_left (by linarith)]
    ring
  rwa [heq] at h1

private lemma infDist_Icc_neg_one_zero_of_pos {x : ℝ} (hx : 0 < x) :
    Metric.infDist x (Set.Icc (-1 : ℝ) 0) = x := by
  have hne : (Set.Icc (-1 : ℝ) 0).Nonempty := ⟨0, by norm_num⟩
  refine le_antisymm ?_ ?_
  · calc Metric.infDist x (Set.Icc (-1 : ℝ) 0)
        ≤ dist x 0 := Metric.infDist_le_dist_of_mem (by norm_num)
      _ = x := by rw [Real.dist_eq, sub_zero, abs_of_pos hx]
  · refine (Metric.le_infDist hne).mpr fun y hy ↦ ?_
    rw [Real.dist_eq, abs_of_pos (by linarith [hy.2])]
    linarith [hy.2]

/-- For `x > 0`, the distance to `feasibleSet example1Y example1Constraint` equals `x`. -/
theorem example1_infDist_of_pos {x : ℝ} (hx : 0 < x) :
    Metric.infDist x (feasibleSet example1Y example1Constraint) = x := by
  rw [example1_feasibleSet]
  exact infDist_Icc_neg_one_zero_of_pos hx

/-- The uncountable constraint family satisfies the error bound with `γbar = 1 / 2`. -/
theorem example1_errorBound :
    ∀ x ∈ example1Y,
      Metric.infDist x (feasibleSet example1Y example1Constraint) ≤
        (1 / 2 : ℝ) * supPosConstraint example1Constraint x := by
  intro x hxY
  by_cases hx : 0 < x
  · rw [example1_infDist_of_pos hx, example1_supPosConstraint_of_pos hx]
    linarith
  · have hx_mem : x ∈ feasibleSet example1Y example1Constraint := by
      rw [example1_feasibleSet]
      exact ⟨hxY.1, not_lt.mp hx⟩
    rw [Metric.infDist_zero_of_mem hx_mem, supPosConstraint_eq_zero_of_mem hx_mem]
    norm_num

/-- The uncountable constraint family satisfies the sampling condition with
`ρ = 3 / 4` and `p₀ = 1 / 2`. -/
theorem example1_samplingCondition :
    ∀ x ∈ example1Y,
      ENNReal.ofReal (1 / 2 : ℝ) ≤
        example1BaseMeasure
          {t : ℝ |
            (3 / 4 : ℝ) * supPosConstraint example1Constraint x ≤
              max (example1Constraint (example1RV t) x) 0} := by
  intro x hxY
  have : IsProbabilityMeasure example1BaseMeasure := example1BaseMeasure_isProbabilityMeasure
  by_cases hx : 0 < x
  · rw [example1_supPosConstraint_of_pos hx]
    have hset :
        {t : ℝ | (3 / 4 : ℝ) * (2 * x) ≤ max (example1Constraint (example1RV t) x) 0} ∩
          Set.Icc (0 : ℝ) 1 = Set.Icc (1 / 2 : ℝ) 1 := by
      ext t
      constructor
      · rintro ⟨ht_ineq, ht_Icc⟩
        have hval := example1RV_val_of_mem ht_Icc
        have hpos : 0 ≤ (1 + (example1RV t : ℝ)) * x := by
          rw [hval]
          nlinarith [ht_Icc.1]
        change (3 / 4 : ℝ) * (2 * x) ≤ max ((1 + (example1RV t : ℝ)) * x) 0 at ht_ineq
        rw [max_eq_left hpos, hval] at ht_ineq
        exact ⟨by nlinarith, ht_Icc.2⟩
      · intro ht
        have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
        refine ⟨?_, ht_Icc⟩
        have hval := example1RV_val_of_mem ht_Icc
        change (3 / 4 : ℝ) * (2 * x) ≤ max ((1 + (example1RV t : ℝ)) * x) 0
        rw [hval]
        exact le_trans (by nlinarith [ht.1]) (le_max_left _ _)
    have hmeas_set :
        MeasurableSet
          {t : ℝ | (3 / 4 : ℝ) * (2 * x) ≤ max (example1Constraint (example1RV t) x) 0} := by
      have hcont : Continuous (fun t : ℝ ↦ max (example1Constraint (example1RV t) x) 0) := by
        have h1 : Continuous (fun t : ℝ ↦ (example1RV t : ℝ)) :=
          continuous_const.max (continuous_const.min continuous_id)
        exact (((continuous_const.add h1).mul continuous_const).max continuous_const)
      exact measurableSet_le measurable_const hcont.measurable
    change (volume.restrict (Set.Icc (0 : ℝ) 1)) _ ≥ ENNReal.ofReal (1 / 2 : ℝ)
    rw [ge_iff_le, Measure.restrict_apply hmeas_set, hset, Real.volume_Icc]
    norm_num
  · have hx_mem : x ∈ feasibleSet example1Y example1Constraint := by
      rw [example1_feasibleSet]
      exact ⟨hxY.1, not_lt.mp hx⟩
    rw [supPosConstraint_eq_zero_of_mem hx_mem, mul_zero]
    have huniv :
        {t : ℝ | (0 : ℝ) ≤ max (example1Constraint (example1RV t) x) 0} = Set.univ := by
      ext t
      simp
    rw [huniv, measure_univ]
    calc ENNReal.ofReal (1 / 2 : ℝ)
        ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by norm_num)
      _ = 1 := ENNReal.ofReal_one

/-- For the uncountable uniform constraint family, the quadratic regularity inequality holds
with constant `c = 8 / 9`. -/
theorem example1_assumption5 :
    ∀ x ∈ example1Y,
      Metric.infDist x (feasibleSet example1Y example1Constraint) ^ 2 ≤
        (8 / 9 : ℝ) * ∫ t, (max (example1Constraint (example1RV t) x) 0) ^ 2
          ∂example1BaseMeasure := by
  have : IsProbabilityMeasure example1BaseMeasure := example1BaseMeasure_isProbabilityMeasure
  have hmeas : ∀ x ∈ example1Y, Measurable (fun a ↦ max (example1Constraint a x) 0) := by
    intro x _
    have hcont : Continuous (fun a : Set.Icc (0 : ℝ) 1 ↦ max (example1Constraint a x) 0) :=
      (((continuous_const.add continuous_subtype_val).mul continuous_const).max continuous_const)
    exact hcont.measurable
  have hint : ∀ x ∈ example1Y,
      Integrable (fun t ↦ (max (example1Constraint (example1RV t) x) 0) ^ 2)
        example1BaseMeasure := by
    intro x _
    have hcont : Continuous (fun t : ℝ ↦ (max (example1Constraint (example1RV t) x) 0) ^ 2) := by
      have h1 : Continuous (fun t : ℝ ↦ (example1RV t : ℝ)) :=
        continuous_const.max (continuous_const.min continuous_id)
      exact ((((continuous_const.add h1).mul continuous_const).max continuous_const).pow 2)
    refine Integrable.of_bound hcont.aestronglyMeasurable ((2 * |x|) ^ 2)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : max (example1Constraint (example1RV t) x) 0 ≤ 2 * |x| := by
      refine max_le ?_ (by positivity)
      change (1 + (example1RV t : ℝ)) * x ≤ 2 * |x|
      have h1 : 0 ≤ 1 + (example1RV t : ℝ) := by linarith [(example1RV t).2.1]
      have h2 : 1 + (example1RV t : ℝ) ≤ 2 := by linarith [(example1RV t).2.2]
      calc (1 + (example1RV t : ℝ)) * x
          ≤ (1 + (example1RV t : ℝ)) * |x| := mul_le_mul_of_nonneg_left (le_abs_self x) h1
        _ ≤ 2 * |x| := mul_le_mul_of_nonneg_right h2 (abs_nonneg x)
    exact pow_le_pow_left₀ (le_max_right _ _) hle 2
  have hconst : (1 / 2 : ℝ) ^ 2 / ((1 / 2 : ℝ) * (3 / 4 : ℝ) ^ 2) = (8 / 9 : ℝ) := by norm_num
  intro x hx
  have hres := lem_inf_const_rv (P := example1BaseMeasure) measurable_example1RV
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (0 : ℝ) < 1 / 2)
    example1_errorBound example1_samplingCondition hmeas hint x hx
  rwa [hconst] at hres

end Example1

section Example2

/-- Base domain `Y = [-1, 1]` for the countable linear constraint family. -/
def example2Y : Set ℝ := Set.Icc (-1 : ℝ) 1

/-- Countable constraint family `g_n(x) = (1 + 1 / (n + 1)) x` for `n ∈ ℕ`. -/
def example2Constraint (n : ℕ) (x : ℝ) : ℝ :=
  (1 + 1 / ((n : ℝ) + 1)) * x

/-- Geometric probability distribution `P({n}) = 2^{-(n + 1)}` on `ℕ`. -/
def example2Measure : Measure ℕ :=
  Measure.sum (fun n : ℕ ↦ ((2 : ENNReal)⁻¹ ^ (n + 1)) • Measure.dirac n)

/-- `example2Measure` is a probability measure on `ℕ`. -/
theorem example2Measure_isProbabilityMeasure :
    IsProbabilityMeasure example2Measure := by
  constructor
  change (Measure.sum (fun n : ℕ ↦ ((2 : ENNReal)⁻¹ ^ (n + 1)) • Measure.dirac n)) Set.univ = 1
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one, pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ENNReal) - (2 : ENNReal)⁻¹ = (2 : ENNReal)⁻¹ := by
    rw [ENNReal.sub_eq_of_eq_add (by norm_num)]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  rw [hsub, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- The feasible set for `example2Constraint` on `example2Y` is `[-1, 0]`. -/
theorem example2_feasibleSet :
    feasibleSet example2Y example2Constraint = Set.Icc (-1 : ℝ) 0 := by
  ext x
  rw [mem_feasibleSet_iff]
  constructor
  · rintro ⟨hcon, hxY⟩
    refine ⟨hxY.1, ?_⟩
    have h0 := hcon 0
    change (1 + 1 / ((0 : ℕ) + 1 : ℝ)) * x ≤ 0 at h0
    norm_num at h0
    linarith
  · intro hx
    refine ⟨fun n ↦ ?_, ⟨hx.1, hx.2.trans zero_le_one⟩⟩
    change (1 + 1 / ((n : ℝ) + 1)) * x ≤ 0
    have hpos : (0 : ℝ) ≤ 1 + 1 / ((n : ℝ) + 1) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hpos hx.2

/-- For `x > 0`, the supremum violation of `example2Constraint` equals `2 * x`. -/
theorem example2_supPosConstraint_of_pos {x : ℝ} (hx : 0 < x) :
    supPosConstraint example2Constraint x = 2 * x := by
  have hupper : ∀ n : ℕ, max (example2Constraint n x) 0 ≤ 2 * x := by
    intro n
    refine max_le ?_ (by linarith)
    change (1 + 1 / ((n : ℝ) + 1)) * x ≤ 2 * x
    have hfrac : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    nlinarith
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ max (example2Constraint n x) 0) :=
    ⟨2 * x, by rintro _ ⟨n, rfl⟩; exact hupper n⟩
  refine le_antisymm (supPosConstraint_le_of_forall (by linarith) hupper) ?_
  have h0 := le_supPosConstraint hbdd 0
  have heq : max (example2Constraint 0 x) 0 = 2 * x := by
    change max ((1 + 1 / ((0 : ℕ) + 1 : ℝ)) * x) 0 = 2 * x
    norm_num
    exact hx.le
  rwa [heq] at h0

/-- The countable constraint family satisfies the error bound with `γbar = 1 / 2`. -/
theorem example2_errorBound :
    ∀ x ∈ example2Y,
      Metric.infDist x (feasibleSet example2Y example2Constraint) ≤
        (1 / 2 : ℝ) * supPosConstraint example2Constraint x := by
  intro x hxY
  by_cases hx : 0 < x
  · rw [example2_feasibleSet, infDist_Icc_neg_one_zero_of_pos hx,
      example2_supPosConstraint_of_pos hx]
    linarith
  · have hx_mem : x ∈ feasibleSet example2Y example2Constraint := by
      rw [example2_feasibleSet]
      exact ⟨hxY.1, not_lt.mp hx⟩
    rw [Metric.infDist_zero_of_mem hx_mem, supPosConstraint_eq_zero_of_mem hx_mem]
    norm_num

private lemma example2Measure_pair_zero_one :
    example2Measure ({0, 1} : Set ℕ) = ENNReal.ofReal (3 / 4 : ℝ) := by
  change (Measure.sum (fun n : ℕ ↦ ((2 : ENNReal)⁻¹ ^ (n + 1)) • Measure.dirac n))
    ({0, 1} : Set ℕ) = ENNReal.ofReal (3 / 4 : ℝ)
  rw [Measure.sum_apply _ (MeasurableSet.of_discrete)]
  have hterm : ∀ n : ℕ,
      (((2 : ENNReal)⁻¹ ^ (n + 1)) • Measure.dirac n) ({0, 1} : Set ℕ) =
        if n = 0 ∨ n = 1 then (2 : ENNReal)⁻¹ ^ (n + 1) else 0 := by
    intro n
    rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
    by_cases hn : n = 0 ∨ n = 1
    · have hmem : n ∈ ({0, 1} : Set ℕ) := by simpa using hn
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one,
        ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    · have hnot : n ∉ ({0, 1} : Set ℕ) := by simpa using hn
      rw [Set.indicator_of_notMem hnot, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · norm_num [Finset.sum_pair]
    rw [show (3 / 4 : ℝ) = (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ ^ 2 by norm_num,
      ENNReal.ofReal_add (by norm_num) (by norm_num),
      ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  · intro n hn
    have hnot : ¬ (n = 0 ∨ n = 1) := by simpa using hn
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

/-- The countable constraint family satisfies the sampling condition with
`ρ = 3 / 4` and `p₀ = 3 / 4`. -/
theorem example2_samplingCondition :
    ∀ x ∈ example2Y,
      ENNReal.ofReal (3 / 4 : ℝ) ≤
        example2Measure
          {n : ℕ |
            (3 / 4 : ℝ) * supPosConstraint example2Constraint x ≤
              max (example2Constraint n x) 0} := by
  intro x hxY
  have : IsProbabilityMeasure example2Measure := example2Measure_isProbabilityMeasure
  by_cases hx : 0 < x
  · rw [example2_supPosConstraint_of_pos hx]
    have hset :
        {n : ℕ | (3 / 4 : ℝ) * (2 * x) ≤ max (example2Constraint n x) 0} = ({0, 1} : Set ℕ) := by
      ext n
      change (3 / 4 : ℝ) * (2 * x) ≤ max ((1 + 1 / ((n : ℝ) + 1)) * x) 0 ↔ n = 0 ∨ n = 1
      have hpos : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * x := by positivity
      rw [max_eq_left hpos]
      constructor
      · intro h
        have h1 : (3 / 2 : ℝ) ≤ 1 + 1 / ((n : ℝ) + 1) := by nlinarith
        have h2 : (1 / 2 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by linarith
        have h3 : (n : ℝ) + 1 ≤ 2 := by
          have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hm := (le_div_iff₀ hd).mp h2
          linarith
        have hnat : n ≤ 1 := by exact_mod_cast (by linarith : (n : ℝ) ≤ 1)
        omega
      · rintro (rfl | rfl) <;> norm_num <;> linarith
    rw [hset, example2Measure_pair_zero_one]
  · have hx_mem : x ∈ feasibleSet example2Y example2Constraint := by
      rw [example2_feasibleSet]
      exact ⟨hxY.1, not_lt.mp hx⟩
    rw [supPosConstraint_eq_zero_of_mem hx_mem, mul_zero]
    have huniv : {n : ℕ | (0 : ℝ) ≤ max (example2Constraint n x) 0} = Set.univ := by
      ext n
      simp
    rw [huniv, measure_univ]
    calc ENNReal.ofReal (3 / 4 : ℝ)
        ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by norm_num)
      _ = 1 := ENNReal.ofReal_one

/-- For the countable geometric constraint family, the quadratic regularity inequality holds
with constant `c = 16 / 27`. -/
theorem example2_assumption5 :
    ∀ x ∈ example2Y,
      Metric.infDist x (feasibleSet example2Y example2Constraint) ^ 2 ≤
        (16 / 27 : ℝ) * ∫ n, (max (example2Constraint n x) 0) ^ 2 ∂example2Measure := by
  have : IsProbabilityMeasure example2Measure := example2Measure_isProbabilityMeasure
  have hmeas : ∀ x ∈ example2Y, Measurable (fun n ↦ max (example2Constraint n x) 0) :=
    fun _ _ ↦ measurable_of_countable _
  have hint : ∀ x ∈ example2Y,
      Integrable (fun n ↦ (max (example2Constraint n x) 0) ^ 2) example2Measure := by
    intro x _
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ((2 * |x|) ^ 2)
      (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : max (example2Constraint n x) 0 ≤ 2 * |x| := by
      refine max_le ?_ (by positivity)
      change (1 + 1 / ((n : ℝ) + 1)) * x ≤ 2 * |x|
      have hfrac : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have h1 : (0 : ℝ) ≤ 1 + 1 / ((n : ℝ) + 1) := by positivity
      calc (1 + 1 / ((n : ℝ) + 1)) * x
          ≤ (1 + 1 / ((n : ℝ) + 1)) * |x| := mul_le_mul_of_nonneg_left (le_abs_self x) h1
        _ ≤ 2 * |x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x)
    exact pow_le_pow_left₀ (le_max_right _ _) hle 2
  have hconst : (1 / 2 : ℝ) ^ 2 / ((3 / 4 : ℝ) * (3 / 4 : ℝ) ^ 2) = (16 / 27 : ℝ) := by norm_num
  intro x hx
  have hres := lem_inf_const (P := example2Measure)
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (0 : ℝ) < 3 / 4)
    example2_errorBound example2_samplingCondition hmeas hint x hx
  rwa [hconst] at hres

end Example2

section AppendixA

/-- The positive-part expectation reformulation `ψ̄(x) = ∫ a, max (g a x) 0 ∂P`. -/
def expectationReformulation {H α : Type*} [MeasurableSpace α]
    (g : α → H → ℝ) (P : Measure α) (x : H) : ℝ :=
  ∫ a, max (g a x) 0 ∂P

/-- `expectationReformulation` is everywhere nonnegative by construction. -/
theorem expectationReformulation_nonneg {H α : Type*} [MeasurableSpace α]
    (g : α → H → ℝ) (P : Measure α) (x : H) :
    0 ≤ expectationReformulation g P x :=
  integral_nonneg fun a ↦ le_max_right (g a x) 0

/-- No strictly feasible (Slater) point exists for the reformulated constraint `ψ̄(x) ≤ 0`. -/
theorem not_exists_strict_slater_expectationReformulation {H α : Type*} [MeasurableSpace α]
    (g : α → H → ℝ) (P : Measure α) :
    ¬ ∃ x : H, expectationReformulation g P x < 0 := by
  rintro ⟨x, hx⟩
  exact not_lt_of_ge (expectationReformulation_nonneg g P x) hx

/-- At every point `x ∈ constraintSet g`, the expectation reformulation vanishes. -/
theorem expectationReformulation_eq_zero_of_mem {H α : Type*} [MeasurableSpace α]
    {g : α → H → ℝ} {P : Measure α} {x : H} (hx : x ∈ constraintSet g) :
    expectationReformulation g P x = 0 := by
  have hzero : (fun a ↦ max (g a x) 0) = 0 := by
    funext a
    exact max_eq_right ((mem_constraintSet_iff.mp hx) a)
  change ∫ a, max (g a x) 0 ∂P = 0
  rw [hzero]
  simp

/-- Any point `xStar` satisfying `ψ̄(xStar) = 0` is a global minimizer of `ψ̄`, so
`0 ∈ ∂ψ̄(xStar)`. -/
theorem zero_mem_hilbertSubdiff_expectationReformulation {H α : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace α]
    {g : α → H → ℝ} {P : Measure α} {xStar : H}
    (hx : expectationReformulation g P xStar = 0) :
    (0 : H) ∈ Optimization.hilbertSubdiff (expectationReformulation g P) xStar := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  rw [hx, inner_zero_left, add_zero]
  exact expectationReformulation_nonneg g P y

/-- Failure of the Mangasarian–Fromovitz constraint qualification (MFCQ): at any point `xStar`
with `ψ̄(xStar) = 0`, no direction `ν : H` (in particular, no `ν ∈ N_Y^*(xStar)` or `N_Y(xStar)`)
satisfies `0 < ⟪s, ν⟫_ℝ` for all `s ∈ ∂ψ̄(xStar)`. -/
theorem not_mfcq_expectationReformulation {H α : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace α]
    {g : α → H → ℝ} {P : Measure α} {xStar : H}
    (hx : expectationReformulation g P xStar = 0) :
    ¬ ∃ ν : H, ∀ s ∈ Optimization.hilbertSubdiff (expectationReformulation g P) xStar,
      0 < ⟪s, ν⟫_ℝ := by
  rintro ⟨ν, hν⟩
  have h0 := hν 0 (zero_mem_hilbertSubdiff_expectationReformulation hx)
  rw [inner_zero_left] at h0
  exact lt_irrefl 0 h0

end AppendixA

end

end Papers.arxiv_2509_12613
