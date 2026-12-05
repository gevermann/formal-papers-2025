module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bělík, Jesse Chan, Akil Narayan,
   "Efficient and Robust Carathéodory-Steinitz Pruning of Positive Discrete Measures",
   arXiv:2510.14916 (v3), https://arxiv.org/abs/2510.14916v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Operations

import PaperLib.MeasureTheory.Measure.RadonDecomposition
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Finitely Supported Measures, Total Variation Metric, and Quadrature Moments

This module formalizes finitely supported discrete nonnegative measures, the normalized total
variation distance $d_{\mathrm{TV}}$, and Vandermonde moment conditions for positive quadrature
rules on measurable spaces, following Section 2 and Section 4 of `arXiv:2510.14916`.

## Main declarations

* `discreteMeasure`, `discreteFinsetMeasure`: discrete nonnegative measures built from nodes and
  weights via `MeasureTheory.Measure.dirac`.
* `IsFinitelySupportedMeasure`, `discreteSupport`: finite-support predicate and canonical finite
  support `Finset` of a discrete measure.
* `tvNorm`, `tvDiffNorm`, `dTV`: $\ell_1$ total mass, Jordan total variation distance between
  discrete measures, and the normalized total variation distance $d_{\mathrm{TV}}(\alpha, \beta)$.
* `tvDiffNorm_le_three_mul`: total-variation weight perturbation bound
  $\lvert \alpha - \beta \rvert \leq 3 \lvert \alpha \rvert \delta$
  for $d_{\mathrm{TV}}(\alpha, \beta) < 1/3$.
* `tvDiffNorm_eq_tvDist`, `half_hellingerSq_le_dTV`, `dTV_le_sqrt_hellingerSq`,
  `ofReal_two_mul_dTV_sq_le_klDiv`, `klDiv_le_ofReal_two_div_mul_dTV`,
  `klDiv_le_ofReal_four_div_mul_dTV_sq`, `lpow_div_two_le_dTV_discreteMeasure`,
  `dTV_discreteMeasure_le_lpow`, `half_norm_le_dTV_discreteMeasure`,
  `dTV_discreteMeasure_le_half_card_mul_norm`: equivalences on finitely supported probability
  measures between $d_{\mathrm{TV}}$, Mathlib's `MeasureTheory.tvDist`, Hellinger distance,
  KL divergence, and $\ell^p / \ell^\infty$ vector norms (`contents.tex:332`).
* `IsPositiveQuadrature`, `vandermondeMatrix`, `momentVec`: positive quadrature rules and
  Vandermonde moment equations $\mathbf{V}^T \mathbf{w} = \boldsymbol{\eta}$.

## Source correspondence

* `contents.tex` (`arXiv:2510.14916`):
  - Section `\label{ssec:tchakaloff}`, `\eqref{eq:tchakaloff}`, `\eqref{eq:mu-finitely-supported}`,
    `\eqref{eq:eta_n}`: `IsPositiveQuadrature`, `discreteMeasure`, `momentVec`.
  - Section `\label{ssec:cs-pruning}`, `\eqref{eq:moment-conditions}`, `\eqref{eq:v-def}`:
    `vandermondeMatrix`, `vandermondeMatrix_transpose_mulVec_eq_momentVec`.
  - Section `\label{sec:stability}`, `\eqref{eq:P-def}`, `\eqref{eq:Pplus-def}`, `\eqref{eq:dTV}`,
    `contents.tex:332`: `IsFinitelySupportedMeasure`, `tvNorm`, `tvDiffNorm`, `dTV`,
    `dTV_prob_eq`, `dTV_eq_half_tvDist`, `half_hellingerSq_le_dTV`, `dTV_le_sqrt_hellingerSq`,
    `ofReal_two_mul_dTV_sq_le_klDiv`, `klDiv_le_ofReal_two_div_mul_dTV`,
    `klDiv_le_ofReal_four_div_mul_dTV_sq`, `lpow_div_two_le_dTV_discreteMeasure`,
    `dTV_discreteMeasure_le_lpow`, `half_norm_le_dTV_discreteMeasure`,
    `dTV_discreteMeasure_le_half_card_mul_norm`.
* `appendix.tex`:
  - Section `\label{sec:scsp-proof}`, `\eqref{eq:wtilde-1}`: `tvDiffNorm_le_three_mul`,
    `sum_abs_sub_le_three_mul`.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2510_14916

section DiscreteMeasureConstruction

variable {X : Type*} [MeasurableSpace X]

private lemma measure_finset_sum_apply {ι : Type*} (S : Finset ι)
    (μ : ι → Measure X) (s : Set X) :
    (∑ i ∈ S, μ i) s = ∑ i ∈ S, μ i s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

private lemma isFiniteMeasure_finset_sum_measure {ι : Type*} (S : Finset ι)
    (μ : ι → Measure X) (hμ : ∀ i ∈ S, IsFiniteMeasure (μ i)) :
    IsFiniteMeasure (∑ i ∈ S, μ i) := by
  refine ⟨?_⟩
  rw [measure_finset_sum_apply]
  exact ENNReal.sum_lt_top.mpr fun i hi ↦ (hμ i hi).measure_univ_lt_top

/-- Construct a discrete nonnegative measure $\sum_{m} w_m \delta_{x_m}$ from finite nodes
`x : Fin M → X` and real weights `w : Fin M → ℝ`. -/
noncomputable def discreteMeasure {M : ℕ} (x : Fin M → X) (w : Fin M → ℝ) : Measure X :=
  ∑ m : Fin M, ENNReal.ofReal (w m) • Measure.dirac (x m)

/-- Definitional unfolding of `discreteMeasure`. -/
theorem discreteMeasure_def {M : ℕ} (x : Fin M → X) (w : Fin M → ℝ) :
    discreteMeasure x w = ∑ m : Fin M, ENNReal.ofReal (w m) • Measure.dirac (x m) := by rfl

/-- Construct a discrete nonnegative measure $\sum_{x \in S} w(x) \delta_x$ over a `Finset X`. -/
noncomputable def discreteFinsetMeasure (S : Finset X) (w : X → ℝ) : Measure X :=
  ∑ x ∈ S, ENNReal.ofReal (w x) • Measure.dirac x

/-- Definitional unfolding of `discreteFinsetMeasure`. -/
theorem discreteFinsetMeasure_def (S : Finset X) (w : X → ℝ) :
    discreteFinsetMeasure S w = ∑ x ∈ S, ENNReal.ofReal (w x) • Measure.dirac x := by rfl

/-- Every `discreteMeasure` is a finite measure. -/
instance isFiniteMeasure_discreteMeasure {M : ℕ} (x : Fin M → X) (w : Fin M → ℝ) :
    IsFiniteMeasure (discreteMeasure x w) := by
  rw [discreteMeasure_def]
  exact isFiniteMeasure_finset_sum_measure Finset.univ _ fun m _ ↦ by
    have : IsFiniteMeasure ((w m).toNNReal • Measure.dirac (x m)) :=
      @MeasureTheory.isFiniteMeasureSMulNNReal _ _ _ MeasureTheory.isFiniteMeasure_dirac _
    simpa [ENNReal.ofReal] using this

/-- Every `discreteFinsetMeasure` is a finite measure. -/
instance isFiniteMeasure_discreteFinsetMeasure (S : Finset X) (w : X → ℝ) :
    IsFiniteMeasure (discreteFinsetMeasure S w) := by
  rw [discreteFinsetMeasure_def]
  exact isFiniteMeasure_finset_sum_measure S _ fun x _ ↦ by
    have : IsFiniteMeasure ((w x).toNNReal • Measure.dirac x) :=
      @MeasureTheory.isFiniteMeasureSMulNNReal _ _ _ MeasureTheory.isFiniteMeasure_dirac _
    simpa [ENNReal.ofReal] using this

section SingletonMeasurable

variable [MeasurableSingletonClass X]

@[simp, grind =]
theorem discreteMeasure_singleton {M : ℕ} (x : Fin M → X) (w : Fin M → ℝ) (z : X) :
    discreteMeasure x w {z} =
      ∑ m : Fin M, Set.indicator {z} (fun _ ↦ ENNReal.ofReal (w m)) (x m) := by
  rw [discreteMeasure_def, measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton z)]
  by_cases hm : x m ∈ ({z} : Set X) <;> simp [hm]

@[simp, grind =]
theorem discreteMeasure_real_singleton {M : ℕ} (x : Fin M → X) (w : Fin M → ℝ) (z : X) :
    (discreteMeasure x w).real {z} =
      ∑ m : Fin M, Set.indicator {z} (fun _ ↦ max (w m) 0) (x m) := by
  rw [Measure.real, discreteMeasure_singleton, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : x m = z <;> simp [hm, ENNReal.toReal_ofReal']
  · intro m _
    by_cases hm : x m = z <;> simp [hm]

/-- Singleton mass of `discreteMeasure` at injective nodes equals the corresponding weight. -/
theorem discreteMeasure_real_singleton_of_injective {M : ℕ} {x : Fin M → X}
    (hx : Function.Injective x) {w : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m) (m : Fin M) :
    (discreteMeasure x w).real {x m} = w m := by
  rw [discreteMeasure_real_singleton, Finset.sum_eq_single m]
  · simp [max_eq_left (hw m)]
  · intro k _ hkm
    simp [hx.ne hkm]
  · intro hm
    exact False.elim (hm (Finset.mem_univ m))

@[simp, grind =]
theorem discreteFinsetMeasure_real_singleton (S : Finset X) (w : X → ℝ) (z : X) :
    (discreteFinsetMeasure S w).real {z} =
      Set.indicator (S : Set X) (fun x ↦ max (w x) 0) z := by
  classical
  rw [Measure.real, discreteFinsetMeasure_def, measure_finset_sum_apply]
  have hterm : ∀ x ∈ S,
      (ENNReal.ofReal (w x) • Measure.dirac x) {z} =
        if x = z then ENNReal.ofReal (w x) else 0 := by
    intro x _
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton z),
      Set.indicator_apply]
    simp [eq_comm]
  rw [Finset.sum_congr rfl hterm, ENNReal.toReal_sum (fun x _ ↦ by
    by_cases hxz : x = z <;> simp [hxz])]
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hz), Finset.sum_eq_single z]
    · simp [ENNReal.toReal_ofReal']
    · intro x _ hxz
      simp [hxz]
    · intro hz'
      exact False.elim (hz' hz)
  · rw [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hz)]
    exact Finset.sum_eq_zero fun x hx ↦ by
      have hne : x ≠ z := fun h ↦ hz (h ▸ hx)
      simp [hne]

/-- Bochner integral of a real-valued function against `discreteMeasure`. -/
theorem integral_discreteMeasure {M : ℕ} (x : Fin M → X) {w : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m)
    (f : X → ℝ) :
    ∫ z, f z ∂(discreteMeasure x w) = ∑ m : Fin M, w m * f (x m) := by
  rw [discreteMeasure_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_smul_measure, integral_dirac f (x m), smul_eq_mul,
      ENNReal.toReal_ofReal (hw m)]
  · intro m _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne

/-- Bochner integral of a real-valued function against `discreteFinsetMeasure`. -/
theorem integral_discreteFinsetMeasure (S : Finset X) {w : X → ℝ} (hw : ∀ x ∈ S, 0 ≤ w x)
    (f : X → ℝ) :
    ∫ z, f z ∂(discreteFinsetMeasure S w) = ∑ x ∈ S, w x * f x := by
  rw [discreteFinsetMeasure_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [integral_smul_measure, integral_dirac f x, smul_eq_mul,
      ENNReal.toReal_ofReal (hw x hx)]
  · intro x _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne

end SingletonMeasurable

end DiscreteMeasureConstruction

section FinitelySupportedMeasures

variable {X : Type*} [MeasurableSpace X]

/-- Predicate characterizing finite discrete nonnegative measures $\mu \in P_+$, i.e.,
$\mu = \sum_{x \in S} w_x \delta_x$ for a finite set $S \subset X$ and weights $w_x \geq 0$. -/
def IsFinitelySupportedMeasure (μ : Measure X) : Prop :=
  ∃ (S : Finset X) (w : X → ℝ), (∀ x ∈ S, 0 ≤ w x) ∧ μ = discreteFinsetMeasure S w

/-- Definitional unfolding of `IsFinitelySupportedMeasure`. -/
theorem isFinitelySupportedMeasure_def (μ : Measure X) :
    IsFinitelySupportedMeasure μ ↔
      ∃ (S : Finset X) (w : X → ℝ), (∀ x ∈ S, 0 ≤ w x) ∧ μ = discreteFinsetMeasure S w := by
  rfl

/-- Every `discreteMeasure` with nonnegative weights satisfies `IsFinitelySupportedMeasure`. -/
theorem isFinitelySupportedMeasure_discreteMeasure {M : ℕ} (x : Fin M → X)
    {w : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m) :
    IsFinitelySupportedMeasure (discreteMeasure x w) := by
  classical
  rw [isFinitelySupportedMeasure_def]
  refine ⟨Finset.univ.image x, fun z ↦ ∑ m : Fin M, if x m = z then w m else 0, ?_, ?_⟩
  · intro z _
    exact Finset.sum_nonneg fun m _ ↦ by split_ifs <;> [exact hw m; exact le_rfl]
  · rw [discreteMeasure_def, discreteFinsetMeasure_def]
    have hsum : ∑ m : Fin M, ENNReal.ofReal (w m) • Measure.dirac (x m) =
        ∑ z ∈ Finset.univ.image x,
          ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ x m = z),
            ENNReal.ofReal (w m) • Measure.dirac (x m) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := x) (fun m _ ↦ Finset.mem_image_of_mem x
        (Finset.mem_univ m))]
    rw [hsum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hinner : (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ x m = z),
        ENNReal.ofReal (w m) • Measure.dirac (x m)) =
        (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ x m = z),
          ENNReal.ofReal (w m)) • Measure.dirac z := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [(Finset.mem_filter.mp hm).2]
    rw [hinner]
    congr 1
    rw [← Finset.sum_filter]
    symm
    exact ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ hw m)

/-- Every `discreteFinsetMeasure` with nonnegative weights satisfies
`IsFinitelySupportedMeasure`. -/
theorem isFinitelySupportedMeasure_discreteFinsetMeasure (S : Finset X)
    {w : X → ℝ} (hw : ∀ x ∈ S, 0 ≤ w x) :
    IsFinitelySupportedMeasure (discreteFinsetMeasure S w) := by
  exact ⟨S, w, hw, rfl⟩

/-- Every finitely supported measure is finite. -/
theorem IsFinitelySupportedMeasure.isFiniteMeasure {μ : Measure X}
    (hμ : IsFinitelySupportedMeasure μ) : IsFiniteMeasure μ := by
  rcases hμ with ⟨S, w, _, rfl⟩
  infer_instance

private lemma discreteFinsetMeasure_subset_eq {S T : Finset X} (hST : S ⊆ T) (w : X → ℝ)
    (hw : ∀ x ∈ T, x ∉ S → w x ≤ 0) :
    discreteFinsetMeasure S w = discreteFinsetMeasure T w := by
  rw [discreteFinsetMeasure_def, discreteFinsetMeasure_def]
  exact Finset.sum_subset hST fun x hxT hxS ↦ by
    rw [ENNReal.ofReal_eq_zero.mpr (hw x hxT hxS), zero_smul]

/-- Canonical finite support `Finset` of a finitely supported measure $\mu$:
$\mathrm{supp}(\mu) = \{x \in X \mid \mu(\{x\}) \neq 0\}$. -/
noncomputable def discreteSupport (μ : Measure X) : Finset X := by
  classical
  exact if h : IsFinitelySupportedMeasure μ then
    ((isFinitelySupportedMeasure_def μ).mp h).choose.filter (fun x ↦ μ {x} ≠ 0)
  else ∅

section SupportProps

variable [MeasurableSingletonClass X]

/-- Membership in `discreteSupport` characterizes points of positive singleton mass. -/
@[simp, grind =]
theorem mem_discreteSupport_iff {μ : Measure X} (hμ : IsFinitelySupportedMeasure μ) (x : X) :
    x ∈ discreteSupport μ ↔ μ {x} ≠ 0 := by
  classical
  unfold discreteSupport
  simp only [hμ, ↓reduceDIte, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun hx ↦ ⟨?_, hx⟩⟩
  by_contra hxS
  obtain ⟨w, _, hμ_eq⟩ := ((isFinitelySupportedMeasure_def μ).mp hμ).choose_spec
  have hzero : μ {x} = 0 := by
    rw [hμ_eq, discreteFinsetMeasure_def, measure_finset_sum_apply]
    exact Finset.sum_eq_zero fun y hy ↦ by
      have hyx : y ≠ x := fun h ↦ hxS (h ▸ hy)
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton x),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hyx), mul_zero]
  exact hx hzero

/-- Every element of `discreteSupport μ` has strictly positive real singleton mass. -/
theorem discreteSupport_pos {μ : Measure X} (hμ : IsFinitelySupportedMeasure μ) {x : X}
    (hx : x ∈ discreteSupport μ) : 0 < μ.real {x} := by
  have hne : μ {x} ≠ 0 := (mem_discreteSupport_iff hμ x).mp hx
  have hlt : μ {x} < ⊤ := by
    have : IsFiniteMeasure μ := hμ.isFiniteMeasure
    exact measure_lt_top μ {x}
  exact ENNReal.toReal_pos hne hlt.ne

/-- Canonical reconstruction of a finitely supported measure from its `discreteSupport`. -/
theorem eq_discreteFinsetMeasure_discreteSupport {μ : Measure X}
    (hμ : IsFinitelySupportedMeasure μ) :
    μ = discreteFinsetMeasure (discreteSupport μ) (fun x ↦ μ.real {x}) := by
  classical
  have hμ' : IsFinitelySupportedMeasure μ := hμ
  rcases hμ with ⟨S, w, hw, rfl⟩
  let ν := discreteFinsetMeasure S w
  let U := S ∪ discreteSupport ν
  have hL : ν = discreteFinsetMeasure U w :=
    discreteFinsetMeasure_subset_eq Finset.subset_union_left w fun x hxU hxS ↦ by
      have hxD : x ∈ discreteSupport ν := (Finset.mem_union.mp hxU).resolve_left hxS
      have hzero : ν {x} = 0 := by
        dsimp [ν]
        rw [discreteFinsetMeasure_def, measure_finset_sum_apply]
        exact Finset.sum_eq_zero fun y hy ↦ by
          have hyx : y ≠ x := fun h ↦ hxS (h ▸ hy)
          rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton x),
            Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hyx), mul_zero]
      exact False.elim (((mem_discreteSupport_iff hμ' x).mp hxD) hzero)
  have hR : discreteFinsetMeasure (discreteSupport ν) (fun x ↦ ν.real {x}) =
      discreteFinsetMeasure U (fun x ↦ ν.real {x}) :=
    discreteFinsetMeasure_subset_eq Finset.subset_union_right _ fun x _ hxD ↦ by
      have hzero : ν {x} = 0 := by
        by_contra hne
        exact hxD ((mem_discreteSupport_iff hμ' x).mpr hne)
      simp [Measure.real, hzero]
  change ν = discreteFinsetMeasure (discreteSupport ν) (fun x ↦ ν.real {x})
  conv_lhs => rw [hL]
  conv_rhs => rw [hR]
  rw [discreteFinsetMeasure_def, discreteFinsetMeasure_def]
  refine Finset.sum_congr rfl fun x hxU ↦ ?_
  by_cases hxS : x ∈ S
  · have hreal : ν.real {x} = w x := by
      simp [ν, discreteFinsetMeasure_real_singleton, Finset.mem_coe.mpr hxS,
        max_eq_left (hw x hxS)]
    rw [hreal]
  · have hzero : ν {x} = 0 := by
      dsimp [ν]
      rw [discreteFinsetMeasure_def, measure_finset_sum_apply]
      exact Finset.sum_eq_zero fun y hy ↦ by
        have hyx : y ≠ x := fun h ↦ hxS (h ▸ hy)
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton x),
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hyx), mul_zero]
    have hxD : x ∉ discreteSupport ν := by
      rw [mem_discreteSupport_iff hμ']
      exact not_not.mpr hzero
    exact False.elim (hxS ((Finset.mem_union.mp hxU).resolve_right hxD))

/-- For strictly positive weights, `discreteSupport (discreteMeasure x w)` equals `Set.range x`. -/
theorem mem_discreteSupport_discreteMeasure_iff {M : ℕ} (x : Fin M → X)
    {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) (z : X) :
    z ∈ discreteSupport (discreteMeasure x w) ↔ z ∈ Set.range x := by
  have hμ : IsFinitelySupportedMeasure (discreteMeasure x w) :=
    isFinitelySupportedMeasure_discreteMeasure x (fun m ↦ (hw m).le)
  rw [mem_discreteSupport_iff hμ, Set.mem_range]
  constructor
  · intro hz
    by_contra hnot
    push Not at hnot
    apply hz
    rw [discreteMeasure_singleton]
    exact Finset.sum_eq_zero fun m _ ↦
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (hnot m)) _
  · rintro ⟨m, rfl⟩ hzero
    have hge : ENNReal.ofReal (w m) ≤ discreteMeasure x w {x m} := by
      rw [discreteMeasure_singleton]
      have hterm : ENNReal.ofReal (w m) =
          Set.indicator {x m} (fun _ ↦ ENNReal.ofReal (w m)) (x m) := by simp
      rw [hterm]
      exact Finset.single_le_sum
        (f := fun k ↦ Set.indicator {x m} (fun _ ↦ ENNReal.ofReal (w k)) (x k))
        (fun _ _ ↦ zero_le) (Finset.mem_univ m)
    rw [hzero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hge
    exact (hw m).not_ge hge

/-- For injective nodes and positive weights, `discreteSupport` has cardinality `M`. -/
theorem card_discreteSupport_discreteMeasure_of_injective {M : ℕ} {x : Fin M → X}
    (hx : Function.Injective x) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    (discreteSupport (discreteMeasure x w)).card = M := by
  have hcard : (Finset.univ : Finset (Fin M)).card =
      (discreteSupport (discreteMeasure x w)).card := by
    refine Finset.card_bij (fun m _ ↦ x m)
      (fun m _ ↦ (mem_discreteSupport_discreteMeasure_iff x hw (x m)).mpr ⟨m, rfl⟩)
      (fun a _ b _ hab ↦ hx hab) ?_
    intro z hz
    rcases (mem_discreteSupport_discreteMeasure_iff x hw z).mp hz with ⟨m, rfl⟩
    exact ⟨m, Finset.mem_univ m, rfl⟩
  rw [← hcard, Finset.card_fin]

end SupportProps

end FinitelySupportedMeasures

section TotalVariationMetric

variable {X : Type*} [MeasurableSpace X]

/-- Total mass $\lvert \mu \rvert = \mu(X)$ of a finite measure $\mu$. -/
noncomputable def tvNorm (μ : Measure X) : ℝ := μ.real Set.univ

/-- Definitional unfolding of `tvNorm`. -/
theorem tvNorm_def (μ : Measure X) : tvNorm μ = μ.real Set.univ := by rfl

theorem tvNorm_nonneg (μ : Measure X) : 0 ≤ tvNorm μ := by
  exact ENNReal.toReal_nonneg

/-- Total mass of a finitely supported measure equals the sum of singleton masses over its
support. -/
theorem tvNorm_eq_sum_discreteSupport [MeasurableSingletonClass X] {μ : Measure X}
    (hμ : IsFinitelySupportedMeasure μ) :
    tvNorm μ = ∑ x ∈ discreteSupport μ, μ.real {x} := by
  conv_lhs => rw [tvNorm_def, eq_discreteFinsetMeasure_discreteSupport hμ]
  rw [discreteFinsetMeasure_def, Measure.real, measure_finset_sum_apply,
    ENNReal.toReal_sum (fun x _ ↦ by simp)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ]
  simp [Measure.real]

/-- Total mass of `discreteMeasure x w` with nonnegative weights equals `∑ m, w m`. -/
@[simp, grind =]
theorem tvNorm_discreteMeasure {M : ℕ} (x : Fin M → X) {w : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m) :
    tvNorm (discreteMeasure x w) = ∑ m : Fin M, w m := by
  rw [tvNorm_def, discreteMeasure_def, Measure.real, measure_finset_sum_apply,
    ENNReal.toReal_sum (fun m _ ↦ by simp)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ]
  simp [ENNReal.toReal_ofReal (hw m)]

theorem tvNorm_pos_of_nonempty_discreteSupport [MeasurableSingletonClass X] {μ : Measure X}
    (hμ : IsFinitelySupportedMeasure μ) (hne : (discreteSupport μ).Nonempty) :
    0 < tvNorm μ := by
  rw [tvNorm_eq_sum_discreteSupport hμ]
  exact Finset.sum_pos (fun x hx ↦ discreteSupport_pos hμ hx) hne

/-- Total variation norm $\lvert \alpha - \beta \rvert$ of the difference of two finite measures,
defined via Jordan total variation `(α.toSignedMeasure - β.toSignedMeasure).totalVariation`. -/
noncomputable def tvDiffNorm (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] : ℝ :=
  (α.toSignedMeasure - β.toSignedMeasure).totalVariation.real Set.univ

/-- Definitional unfolding of `tvDiffNorm`. -/
theorem tvDiffNorm_def (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    tvDiffNorm α β = (α.toSignedMeasure - β.toSignedMeasure).totalVariation.real Set.univ := by
  rfl

theorem tvDiffNorm_nonneg (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    0 ≤ tvDiffNorm α β := by
  exact ENNReal.toReal_nonneg

theorem tvDiffNorm_symm (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    tvDiffNorm α β = tvDiffNorm β α := by
  rw [tvDiffNorm_def, tvDiffNorm_def, ← neg_sub α.toSignedMeasure β.toSignedMeasure,
    SignedMeasure.totalVariation_neg]

@[simp]
theorem tvDiffNorm_self (α : Measure X) [IsFiniteMeasure α] : tvDiffNorm α α = 0 := by
  rw [tvDiffNorm_def, sub_self, SignedMeasure.totalVariation_zero]
  simp

private lemma toSignedMeasure_discreteFinsetMeasure [MeasurableSingletonClass X] (S : Finset X)
    {w : X → ℝ} (hw : ∀ x ∈ S, 0 ≤ w x) :
    (discreteFinsetMeasure S w).toSignedMeasure =
      ∑ x ∈ S, w x • (Measure.dirac x).toSignedMeasure := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [discreteFinsetMeasure_def]
  | @insert a s has ih =>
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hws : ∀ x ∈ s, 0 ≤ w x := fun x hx ↦ hw x (Finset.mem_insert_of_mem hx)
    have hfin_a : IsFiniteMeasure (ENNReal.ofReal (w a) • Measure.dirac a) := by
      have : IsFiniteMeasure ((w a).toNNReal • Measure.dirac a) :=
        @MeasureTheory.isFiniteMeasureSMulNNReal _ _ _ MeasureTheory.isFiniteMeasure_dirac _
      simpa [ENNReal.ofReal] using this
    have hfin_s : IsFiniteMeasure (discreteFinsetMeasure s w) := inferInstance
    have hmeas : discreteFinsetMeasure (insert a s) w =
        ENNReal.ofReal (w a) • Measure.dirac a + discreteFinsetMeasure s w := by
      rw [discreteFinsetMeasure_def, Finset.sum_insert has, discreteFinsetMeasure_def]
    rw [Measure.toSignedMeasure_congr hmeas, Measure.toSignedMeasure_add,
      Finset.sum_insert has, ih hws]
    congr 1
    ext t ht
    simp [Measure.toSignedMeasure_apply_measurable ht, Measure.real, ENNReal.toReal_ofReal hwa]

private lemma mutuallySingular_smul_dirac [MeasurableSingletonClass X] {a b : ℝ} {x y : X}
    (hxy : x ≠ y) :
    (a • (Measure.dirac x).toSignedMeasure) ⟂ᵥ (b • (Measure.dirac y).toSignedMeasure) := by
  refine VectorMeasure.MutuallySingular.mk {y} (MeasurableSet.singleton y) ?_ ?_
  · intro t ht_sub ht
    have hxt : x ∉ t := fun hx ↦ hxy (Set.mem_singleton_iff.mp (ht_sub hx))
    simp [Measure.toSignedMeasure_apply_measurable ht, Set.indicator_of_notMem hxt]
  · intro t ht_sub ht
    have hyt : y ∉ t := fun hy ↦ ht_sub hy rfl
    simp [Measure.toSignedMeasure_apply_measurable ht, Set.indicator_of_notMem hyt]

private lemma mutuallySingular_smul_dirac_sum [MeasurableSingletonClass X] (s : Finset X)
    (c : X → ℝ) {a : X} (has : a ∉ s) :
    (c a • (Measure.dirac a).toSignedMeasure) ⟂ᵥ
      (∑ x ∈ s, c x • (Measure.dirac x).toSignedMeasure) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact VectorMeasure.MutuallySingular.zero_right
  | @insert b t hbt ih =>
    rw [Finset.sum_insert hbt]
    have hab : a ≠ b := fun h ↦ has (h ▸ Finset.mem_insert_self b t)
    have hat : a ∉ t := fun h ↦ has (Finset.mem_insert_of_mem h)
    exact (mutuallySingular_smul_dirac hab).add_right (ih hat)

private lemma totalVariation_sum_smul_dirac [MeasurableSingletonClass X] (S : Finset X)
    (c : X → ℝ) :
    (∑ x ∈ S, c x • (Measure.dirac x).toSignedMeasure).totalVariation =
      ∑ x ∈ S, ‖c x‖₊ • Measure.dirac x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [SignedMeasure.totalVariation_zero]
  | @insert a s has ih =>
    have hms := mutuallySingular_smul_dirac_sum s c has
    have hsmul : (c a • (Measure.dirac a).toSignedMeasure).totalVariation =
        ‖c a‖₊ • Measure.dirac a := by
      rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_smul,
        Measure.variation_toSignedMeasure]
    rw [Finset.sum_insert has, Finset.sum_insert has,
      SignedMeasure.totalVariation_add_of_mutuallySingular hms, hsmul, ih]

/-- Explicit $\ell_1$ formula for `tvDiffNorm` over any finite set `U` containing the supports
of both finitely supported measures $\alpha$ and $\beta$. -/
theorem tvDiffNorm_eq_sum_of_subset [MeasurableSingletonClass X] {α β : Measure X}
    [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hα : IsFinitelySupportedMeasure α) (hβ : IsFinitelySupportedMeasure β)
    {U : Finset X} (hUα : discreteSupport α ⊆ U) (hUβ : discreteSupport β ⊆ U) :
    tvDiffNorm α β = ∑ x ∈ U, |α.real {x} - β.real {x}| := by
  have hα_eq : α = discreteFinsetMeasure U (fun x ↦ α.real {x}) := by
    have hsub := discreteFinsetMeasure_subset_eq hUα (fun x ↦ α.real {x}) fun x _ hxα ↦ by
      have hzero : α {x} = 0 := by
        by_contra hne
        exact hxα ((mem_discreteSupport_iff hα x).mpr hne)
      rw [Measure.real, hzero, ENNReal.toReal_zero]
    exact (eq_discreteFinsetMeasure_discreteSupport hα).trans hsub
  have hβ_eq : β = discreteFinsetMeasure U (fun x ↦ β.real {x}) := by
    have hsub := discreteFinsetMeasure_subset_eq hUβ (fun x ↦ β.real {x}) fun x _ hxβ ↦ by
      have hzero : β {x} = 0 := by
        by_contra hne
        exact hxβ ((mem_discreteSupport_iff hβ x).mpr hne)
      rw [Measure.real, hzero, ENNReal.toReal_zero]
    exact (eq_discreteFinsetMeasure_discreteSupport hβ).trans hsub
  have hdiff : α.toSignedMeasure - β.toSignedMeasure =
      ∑ x ∈ U, (α.real {x} - β.real {x}) • (Measure.dirac x).toSignedMeasure := by
    rw [Measure.toSignedMeasure_congr hα_eq, Measure.toSignedMeasure_congr hβ_eq,
      toSignedMeasure_discreteFinsetMeasure U (w := fun x ↦ α.real {x})
        (fun _ _ ↦ ENNReal.toReal_nonneg),
      toSignedMeasure_discreteFinsetMeasure U (w := fun x ↦ β.real {x})
        (fun _ _ ↦ ENNReal.toReal_nonneg),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ (sub_smul _ _ _).symm
  rw [tvDiffNorm_def, hdiff, totalVariation_sum_smul_dirac, Measure.real,
    measure_finset_sum_apply, ENNReal.toReal_sum (fun x _ ↦ by simp)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hdir : (‖α.real {x} - β.real {x}‖₊ • Measure.dirac x) Set.univ =
      (‖α.real {x} - β.real {x}‖₊ : ℝ≥0∞) := by
    rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ]
    simp
  rw [hdir, ENNReal.coe_toReal]
  rfl

/-- Explicit $\ell_1$ formula for `tvDiffNorm` between two `discreteMeasure`s sharing injective
nodes `x : Fin M → X`. -/
theorem tvDiffNorm_discreteMeasure_of_injective [MeasurableSingletonClass X] {M : ℕ}
    {x : Fin M → X} (hx : Function.Injective x) {w₁ w₂ : Fin M → ℝ}
    (hw₁ : ∀ m, 0 ≤ w₁ m) (hw₂ : ∀ m, 0 ≤ w₂ m) :
    tvDiffNorm (discreteMeasure x w₁) (discreteMeasure x w₂) =
      ∑ m : Fin M, |w₁ m - w₂ m| := by
  classical
  have h₁ := isFinitelySupportedMeasure_discreteMeasure x hw₁
  have h₂ := isFinitelySupportedMeasure_discreteMeasure x hw₂
  let U := Finset.univ.image x
  have hsub : ∀ {w : Fin M → ℝ} (hw : IsFinitelySupportedMeasure (discreteMeasure x w)),
      discreteSupport (discreteMeasure x w) ⊆ U := by
    intro w hw z hz
    have hne := (mem_discreteSupport_iff hw z).mp hz
    by_contra hzU
    apply hne
    rw [discreteMeasure_singleton]
    exact Finset.sum_eq_zero fun m _ ↦ Set.indicator_of_notMem
      (Set.mem_singleton_iff.not.mpr fun h ↦ by
        rw [← h] at hzU
        exact hzU (Finset.mem_image_of_mem x (Finset.mem_univ m))) _
  rw [tvDiffNorm_eq_sum_of_subset h₁ h₂ (hsub h₁) (hsub h₂),
    Finset.sum_image (fun a _ b _ h ↦ hx h)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [discreteMeasure_real_singleton_of_injective hx hw₁ m,
    discreteMeasure_real_singleton_of_injective hx hw₂ m]

/-- Normalized total variation distance between two finite measures, `\eqref{eq:dTV}`:
$d_{\mathrm{TV}}(\alpha, \beta) = \lvert \alpha - \beta \rvert / (\lvert \alpha \rvert +
\lvert \beta \rvert)$ (returning `0` when both $\alpha$ and $\beta$ are the zero measure). -/
noncomputable def dTV (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] : ℝ :=
  if tvNorm α + tvNorm β = 0 then 0 else tvDiffNorm α β / (tvNorm α + tvNorm β)

/-- Definitional unfolding of `dTV`. -/
theorem dTV_def (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    dTV α β =
      if tvNorm α + tvNorm β = 0 then 0 else tvDiffNorm α β / (tvNorm α + tvNorm β) := by rfl

theorem dTV_eq_div {α β : Measure X} [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hpos : 0 < tvNorm α + tvNorm β) :
    dTV α β = tvDiffNorm α β / (tvNorm α + tvNorm β) := by
  rw [dTV_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hpos.ne')]

theorem dTV_nonneg (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    0 ≤ dTV α β := by
  rw [dTV_def]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (tvDiffNorm_nonneg α β) (add_nonneg (tvNorm_nonneg α) (tvNorm_nonneg β))

theorem dTV_symm (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    dTV α β = dTV β α := by
  rw [dTV_def, dTV_def, add_comm (tvNorm α) (tvNorm β), tvDiffNorm_symm]

@[simp]
theorem dTV_self (α : Measure X) [IsFiniteMeasure α] : dTV α α = 0 := by
  rw [dTV_def, tvDiffNorm_self, zero_div, ite_self]

/-- For probability measures ($\lvert \alpha \rvert = \lvert \beta \rvert = 1$), $d_{\mathrm{TV}}$
reduces to $\frac{1}{2} \lvert \alpha - \beta \rvert$ (`contents.tex:332`). -/
theorem dTV_prob_eq {α β : Measure X} [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hα : tvNorm α = 1) (hβ : tvNorm β = 1) :
    dTV α β = (1 / 2 : ℝ) * tvDiffNorm α β := by
  rw [dTV_def, hα, hβ]
  norm_num [div_eq_mul_inv, mul_comm]

/-- Weight-perturbation bound (`appendix.tex:55-58`): if $d_{\mathrm{TV}}(\alpha, \beta) < 1/3$ for
finitely supported measures $\alpha, \beta$, then
$\lvert \alpha - \beta \rvert \leq 3 \lvert \alpha \rvert d_{\mathrm{TV}}(\alpha, \beta)$. -/
theorem tvDiffNorm_le_three_mul [MeasurableSingletonClass X] {α β : Measure X}
    [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hα : IsFinitelySupportedMeasure α) (hβ : IsFinitelySupportedMeasure β)
    (hlt : dTV α β < 1 / 3) :
    tvDiffNorm α β ≤ 3 * tvNorm α * dTV α β := by
  classical
  let U := discreteSupport α ∪ discreteSupport β
  by_cases hsum0 : tvNorm α + tvNorm β = 0
  · have hα0 : tvNorm α = 0 :=
      le_antisymm (hsum0 ▸ le_add_of_nonneg_right (tvNorm_nonneg β)) (tvNorm_nonneg α)
    have hβ0 : tvNorm β = 0 :=
      le_antisymm (hsum0 ▸ le_add_of_nonneg_left (tvNorm_nonneg α)) (tvNorm_nonneg β)
    have hsuppα : discreteSupport α = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      linarith [tvNorm_pos_of_nonempty_discreteSupport hα ⟨x, hx⟩]
    have hsuppβ : discreteSupport β = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      linarith [tvNorm_pos_of_nonempty_discreteSupport hβ ⟨x, hx⟩]
    rw [tvDiffNorm_eq_sum_of_subset hα hβ (U := U) Finset.subset_union_left
      Finset.subset_union_right]
    simp [U, hsuppα, hsuppβ, hα0]
  · have hpos : 0 < tvNorm α + tvNorm β :=
      lt_of_le_of_ne (add_nonneg (tvNorm_nonneg α) (tvNorm_nonneg β)) (Ne.symm hsum0)
    have hd : dTV α β = tvDiffNorm α β / (tvNorm α + tvNorm β) := dTV_eq_div hpos
    have hsum_ext : ∀ {γ : Measure X} (hγ : IsFinitelySupportedMeasure γ)
        (hsub : discreteSupport γ ⊆ U),
        (∑ x ∈ discreteSupport γ, γ.real {x}) = ∑ x ∈ U, γ.real {x} := by
      intro γ hγ hsub
      refine Finset.sum_subset hsub fun x _ hx ↦ ?_
      by_contra hne
      exact hx ((mem_discreteSupport_iff hγ x).mpr fun h0 ↦ hne (by simp [Measure.real, h0]))
    have hrev : tvNorm β ≤ tvNorm α + tvDiffNorm α β := by
      rw [tvNorm_eq_sum_discreteSupport hα, tvNorm_eq_sum_discreteSupport hβ,
        tvDiffNorm_eq_sum_of_subset hα hβ (U := U) Finset.subset_union_left
          Finset.subset_union_right,
        hsum_ext hα Finset.subset_union_left, hsum_ext hβ Finset.subset_union_right,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      linarith [le_abs_self (β.real {x} - α.real {x}), abs_sub_comm (α.real {x}) (β.real {x})]
    have hmul : tvDiffNorm α β = dTV α β * (tvNorm α + tvNorm β) := by
      rw [hd, div_mul_cancel₀ _ hpos.ne']
    have hd_nonneg : 0 ≤ dTV α β := dTV_nonneg α β
    have h_step : tvDiffNorm α β ≤ 2 * tvNorm α * dTV α β + dTV α β * tvDiffNorm α β := by
      nlinarith
    have h_one_sub : (1 - dTV α β) * tvDiffNorm α β ≤ 2 * tvNorm α * dTV α β := by linarith
    have h_two_thirds : (2 / 3 : ℝ) * tvDiffNorm α β ≤ (1 - dTV α β) * tvDiffNorm α β :=
      mul_le_mul_of_nonneg_right (by linarith) (tvDiffNorm_nonneg α β)
    linarith [h_two_thirds.trans h_one_sub]

/-- Componentwise weight bound deduced from `tvDiffNorm_le_three_mul` (`appendix.tex:60-62`). -/
theorem sum_abs_sub_le_three_mul [MeasurableSingletonClass X] {α β : Measure X}
    [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hα : IsFinitelySupportedMeasure α) (hβ : IsFinitelySupportedMeasure β)
    (hlt : dTV α β < 1 / 3) (T : Finset X) :
    ∑ x ∈ T, |α.real {x} - β.real {x}| ≤ 3 * tvNorm α * dTV α β := by
  classical
  let U := discreteSupport α ∪ discreteSupport β
  have hle : ∑ x ∈ T, |α.real {x} - β.real {x}| ≤ ∑ x ∈ U, |α.real {x} - β.real {x}| := by
    have hsplit : (∑ x ∈ T, |α.real {x} - β.real {x}|) =
        ∑ x ∈ T ∩ U, |α.real {x} - β.real {x}| := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun x hxT hxTU ↦ ?_
      have hxU : x ∉ U := fun h ↦ hxTU (Finset.mem_inter.mpr ⟨hxT, h⟩)
      have hxα : α {x} = 0 := by
        by_contra hne
        exact hxU (Finset.mem_union_left _ ((mem_discreteSupport_iff hα x).mpr hne))
      have hxβ : β {x} = 0 := by
        by_contra hne
        exact hxU (Finset.mem_union_right _ ((mem_discreteSupport_iff hβ x).mpr hne))
      simp [Measure.real, hxα, hxβ]
    rw [hsplit]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ ↦ abs_nonneg _)
  exact hle.trans ((tvDiffNorm_eq_sum_of_subset hα hβ (U := U) Finset.subset_union_left
    Finset.subset_union_right).symm ▸ tvDiffNorm_le_three_mul hα hβ hlt)

end TotalVariationMetric

section MetricEquivalences

variable {X : Type*} [MeasurableSpace X]

/-- Every probability measure has `tvNorm α = 1`. -/
theorem tvNorm_eq_one_of_isProbabilityMeasure (α : Measure X) [IsProbabilityMeasure α] :
    tvNorm α = 1 := by
  rw [tvNorm_def, probReal_univ]

/-- Any finite measure with `tvNorm α = 1` is a probability measure. -/
theorem isProbabilityMeasure_of_tvNorm_eq_one {α : Measure X} [IsFiniteMeasure α]
    (hα : tvNorm α = 1) : IsProbabilityMeasure α := by
  refine ⟨?_⟩
  have hreal : α.real Set.univ = 1 := by simpa [tvNorm_def] using hα
  rw [← ENNReal.ofReal_one, ← hreal]
  simp [Measure.real, ENNReal.ofReal_toReal (measure_ne_top α Set.univ)]

/-- `tvDiffNorm` agrees with Mathlib's `MeasureTheory.tvDist` on finite measures. -/
theorem tvDiffNorm_eq_tvDist (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    tvDiffNorm α β = MeasureTheory.tvDist α β := by
  rw [tvDiffNorm_def, SignedMeasure.totalVariation_eq_variation, Measure.real,
    MeasureTheory.tvDist, etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]

/-- Extended total variation distance `etvDist` agrees with `ENNReal.ofReal (tvDiffNorm α β)`. -/
theorem ofReal_tvDiffNorm_eq_etvDist (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    ENNReal.ofReal (tvDiffNorm α β) = etvDist α β := by
  rw [tvDiffNorm_eq_tvDist, ofReal_tvDist]

/-- For probability measures ($\lvert \alpha \rvert = \lvert \beta \rvert = 1$), $d_{\mathrm{TV}}$
equals $\frac{1}{2}$ times Mathlib's `MeasureTheory.tvDist` (`contents.tex:332`). -/
theorem dTV_eq_half_tvDist {α β : Measure X} [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hα : tvNorm α = 1) (hβ : tvNorm β = 1) :
    dTV α β = (1 / 2 : ℝ) * MeasureTheory.tvDist α β := by
  rw [dTV_prob_eq hα hβ, tvDiffNorm_eq_tvDist]

/-- **Hellinger lower bound on $d_{\mathrm{TV}}$** (`contents.tex:332`):
$\frac{1}{2} H^2(\alpha, \beta) \le d_{\mathrm{TV}}(\alpha, \beta)$ for probability measures. -/
theorem half_hellingerSq_le_dTV (α β : Measure X)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    (1 / 2 : ℝ) * InformationTheory.hellingerSq α β ≤ dTV α β := by
  rw [dTV_eq_half_tvDist (tvNorm_eq_one_of_isProbabilityMeasure α)
    (tvNorm_eq_one_of_isProbabilityMeasure β)]
  exact mul_le_mul_of_nonneg_left (InformationTheory.hellingerSq_le_tvDist α β) (by norm_num)

/-- **Hellinger upper bound on $d_{\mathrm{TV}}^2$** (`contents.tex:332`):
$d_{\mathrm{TV}}(\alpha, \beta)^2 \le H^2(\alpha, \beta)$ for probability measures. -/
theorem dTV_sq_le_hellingerSq (α β : Measure X)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    dTV α β ^ 2 ≤ InformationTheory.hellingerSq α β := by
  have hcam := InformationTheory.tvDist_sq_le_hellingerSq_mul_four_sub α β
  have hdtv : MeasureTheory.tvDist α β = 2 * dTV α β := by
    rw [dTV_eq_half_tvDist (tvNorm_eq_one_of_isProbabilityMeasure α)
      (tvNorm_eq_one_of_isProbabilityMeasure β)]
    ring
  have h0 : 0 ≤ InformationTheory.hellingerSq α β := InformationTheory.hellingerSq_nonneg α β
  have hmul : InformationTheory.hellingerSq α β * (4 - InformationTheory.hellingerSq α β) ≤
      4 * InformationTheory.hellingerSq α β := by nlinarith
  rw [hdtv] at hcam
  linarith

/-- **Hellinger upper bound on $d_{\mathrm{TV}}$** (`contents.tex:332`):
$d_{\mathrm{TV}}(\alpha, \beta) \le \sqrt{H^2(\alpha, \beta)}$ for probability measures. -/
theorem dTV_le_sqrt_hellingerSq (α β : Measure X)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    dTV α β ≤ Real.sqrt (InformationTheory.hellingerSq α β) := by
  calc dTV α β = Real.sqrt (dTV α β ^ 2) := (Real.sqrt_sq (dTV_nonneg α β)).symm
    _ ≤ Real.sqrt (InformationTheory.hellingerSq α β) :=
        Real.sqrt_le_sqrt (dTV_sq_le_hellingerSq α β)

/-- **Pinsker's inequality for $d_{\mathrm{TV}}$** (`contents.tex:332`):
$2\, d_{\mathrm{TV}}(\alpha, \beta)^2 \le D_{\mathrm{KL}}(\alpha \,\|\, \beta)$ for probability
measures. -/
theorem ofReal_two_mul_dTV_sq_le_klDiv (α β : Measure X)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    ENNReal.ofReal (2 * dTV α β ^ 2) ≤ InformationTheory.klDiv α β := by
  have hp := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := α) (ν := β)
  have hetv : etvDist α β = ENNReal.ofReal (2 * dTV α β) := by
    rw [← ofReal_tvDist, dTV_eq_half_tvDist (tvNorm_eq_one_of_isProbabilityMeasure α)
      (tvNorm_eq_one_of_isProbabilityMeasure β)]
    congr 1; ring
  have hd0 : 0 ≤ 2 * dTV α β := mul_nonneg (by norm_num) (dTV_nonneg α β)
  rw [hetv, ← ENNReal.ofReal_pow hd0] at hp
  have hmul : (2 : ℝ≥0∞) * ENNReal.ofReal (2 * dTV α β ^ 2) ≤
      (2 : ℝ≥0∞) * InformationTheory.klDiv α β := by
    calc (2 : ℝ≥0∞) * ENNReal.ofReal (2 * dTV α β ^ 2)
        = ENNReal.ofReal (2 * (2 * dTV α β ^ 2)) := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      _ = ENNReal.ofReal ((2 * dTV α β) ^ 2) := by ring_nf
      _ ≤ 2 * InformationTheory.klDiv α β := hp
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) ENNReal.ofNat_ne_top).mp hmul

/-- Real-valued Pinsker bound when `klDiv α β ≠ ⊤`. -/
theorem two_mul_dTV_sq_le_toReal_klDiv {α β : Measure X}
    [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hfin : InformationTheory.klDiv α β ≠ ⊤) :
    2 * dTV α β ^ 2 ≤ (InformationTheory.klDiv α β).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp (ofReal_two_mul_dTV_sq_le_klDiv α β)

/-- Absolute continuity for finitely supported measures when $\beta(\{x\}) \neq 0$ on
$\mathrm{supp}(\alpha)$. -/
theorem absolutelyContinuous_of_discreteSupport [MeasurableSingletonClass X]
    {α β : Measure X} (hα : IsFinitelySupportedMeasure α)
    (hsupp : ∀ x ∈ discreteSupport α, β {x} ≠ 0) :
    α ≪ β := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hsβ ↦ ?_
  have : IsFiniteMeasure α := hα.isFiniteMeasure
  conv_lhs => rw [eq_discreteFinsetMeasure_discreteSupport hα, discreteFinsetMeasure_def]
  rw [measure_finset_sum_apply]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hx_not : x ∉ s := fun hxs ↦
    hsupp x hx (le_zero_iff.mp ((measure_mono (Set.singleton_subset_iff.mpr hxs)).trans hsβ.le))
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, Set.indicator_of_notMem hx_not,
    mul_zero]

private lemma integrable_discreteFinsetMeasure [MeasurableSingletonClass X]
    (S : Finset X) (w : X → ℝ) (f : X → ℝ) :
    Integrable f (discreteFinsetMeasure S w) := by
  classical
  rw [discreteFinsetMeasure_def]
  induction S using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne).add_measure ih

/-- Closed-form KL divergence for finitely supported probability measures when
$\mathrm{supp}(\alpha) \subseteq \mathrm{supp}(\beta)$. -/
theorem klDiv_discreteSupport_eq [MeasurableSingletonClass X] {α β : Measure X}
    [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hα : IsFinitelySupportedMeasure α)
    (hsupp : ∀ x ∈ discreteSupport α, β {x} ≠ 0) :
    InformationTheory.klDiv α β =
      ENNReal.ofReal
        (∑ x ∈ discreteSupport α, α.real {x} * Real.log (α.real {x} / β.real {x})) := by
  have hac : α ≪ β := absolutelyContinuous_of_discreteSupport hα hsupp
  have hint : Integrable (MeasureTheory.llr α β) α := by
    rw [eq_discreteFinsetMeasure_discreteSupport hα]
    exact integrable_discreteFinsetMeasure _ _ _
  rw [InformationTheory.klDiv_of_ac_of_integrable hac hint, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  congr 1
  have hint_eq : (∫ x, MeasureTheory.llr α β x ∂α) =
      ∫ x, MeasureTheory.llr α β x ∂(discreteFinsetMeasure (discreteSupport α)
        fun x ↦ α.real {x}) :=
    congrArg (fun μ ↦ ∫ x, MeasureTheory.llr α β x ∂μ) (eq_discreteFinsetMeasure_discreteSupport hα)
  rw [hint_eq, integral_discreteFinsetMeasure (discreteSupport α) (w := fun x ↦ α.real {x})
    (fun _ _ ↦ ENNReal.toReal_nonneg)]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Measure.llr_eq_log_real_div_real_singleton α β x (hsupp x hx) (measure_ne_top β {x})]

/-- Discrete reverse-Pinsker upper bound under a positive weight floor on `discreteSupport α`. -/
theorem sum_mul_log_le_two_div_mul_dTV [MeasurableSingletonClass X] {α β : Measure X}
    [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hα : IsFinitelySupportedMeasure α) (hβ : IsFinitelySupportedMeasure β)
    {c : ℝ} (hc0 : 0 < c) (hc : ∀ x ∈ discreteSupport α, c ≤ β.real {x}) :
    ∑ x ∈ discreteSupport α, α.real {x} * Real.log (α.real {x} / β.real {x}) ≤
      (2 / c) * dTV α β := by
  classical
  let U := discreteSupport α ∪ discreteSupport β
  have hterm : ∀ x ∈ discreteSupport α,
      α.real {x} * Real.log (α.real {x} / β.real {x}) ≤
        (1 / c) * |α.real {x} - β.real {x}| := by
    intro x hx
    have hpx : 0 < α.real {x} := discreteSupport_pos hα hx
    have hpx_le : α.real {x} ≤ 1 := by
      calc α.real {x} ≤ α.real Set.univ := measureReal_mono (Set.subset_univ {x})
        _ = 1 := probReal_univ
    have hqx : 0 < β.real {x} := lt_of_lt_of_le hc0 (hc x hx)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpx hqx)
    have hstep : α.real {x} * Real.log (α.real {x} / β.real {x}) ≤
        α.real {x} * (α.real {x} - β.real {x}) / β.real {x} := by
      calc α.real {x} * Real.log (α.real {x} / β.real {x})
          ≤ α.real {x} * (α.real {x} / β.real {x} - 1) :=
            mul_le_mul_of_nonneg_left hlog hpx.le
        _ = α.real {x} * (α.real {x} - β.real {x}) / β.real {x} := by
            field_simp [hqx.ne']
    refine hstep.trans ?_
    by_cases hle : β.real {x} ≤ α.real {x}
    · have hsub : 0 ≤ α.real {x} - β.real {x} := sub_nonneg.mpr hle
      have hnum : α.real {x} * (α.real {x} - β.real {x}) ≤ |α.real {x} - β.real {x}| := by
        rw [abs_of_nonneg hsub]
        exact mul_le_of_le_one_left hsub hpx_le
      calc α.real {x} * (α.real {x} - β.real {x}) / β.real {x}
          ≤ |α.real {x} - β.real {x}| / β.real {x} := div_le_div_of_nonneg_right hnum hqx.le
        _ ≤ |α.real {x} - β.real {x}| / c :=
            div_le_div_of_nonneg_left (abs_nonneg _) hc0 (hc x hx)
        _ = (1 / c) * |α.real {x} - β.real {x}| := by ring
    · have hsub : α.real {x} - β.real {x} ≤ 0 := sub_nonpos.mpr (le_of_not_ge hle)
      have hneg : α.real {x} * (α.real {x} - β.real {x}) / β.real {x} ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hpx.le hsub) hqx.le
      exact hneg.trans (mul_nonneg (div_nonneg zero_le_one hc0.le) (abs_nonneg _))
  have hsum_le :
      ∑ x ∈ discreteSupport α, α.real {x} * Real.log (α.real {x} / β.real {x}) ≤
        (1 / c) * ∑ x ∈ discreteSupport α, |α.real {x} - β.real {x}| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hsub_sum :
      ∑ x ∈ discreteSupport α, |α.real {x} - β.real {x}| ≤
        ∑ x ∈ U, |α.real {x} - β.real {x}| :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ ↦ abs_nonneg _)
  have htv : ∑ x ∈ U, |α.real {x} - β.real {x}| = 2 * dTV α β := by
    rw [← tvDiffNorm_eq_sum_of_subset hα hβ (U := U) Finset.subset_union_left
      Finset.subset_union_right, dTV_prob_eq (tvNorm_eq_one_of_isProbabilityMeasure α)
        (tvNorm_eq_one_of_isProbabilityMeasure β)]
    ring
  calc ∑ x ∈ discreteSupport α, α.real {x} * Real.log (α.real {x} / β.real {x})
      ≤ (1 / c) * ∑ x ∈ discreteSupport α, |α.real {x} - β.real {x}| := hsum_le
    _ ≤ (1 / c) * ∑ x ∈ U, |α.real {x} - β.real {x}| :=
        mul_le_mul_of_nonneg_left hsub_sum (div_nonneg zero_le_one hc0.le)
    _ = (2 / c) * dTV α β := by rw [htv]; ring

/-- Discrete reverse-Pinsker upper bound on `InformationTheory.klDiv` under a positive weight floor
on `discreteSupport α` (`contents.tex:332`). -/
theorem klDiv_le_ofReal_two_div_mul_dTV [MeasurableSingletonClass X] {α β : Measure X}
    [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hα : IsFinitelySupportedMeasure α) (hβ : IsFinitelySupportedMeasure β)
    {c : ℝ} (hc0 : 0 < c) (hc : ∀ x ∈ discreteSupport α, c ≤ β.real {x}) :
    InformationTheory.klDiv α β ≤ ENNReal.ofReal ((2 / c) * dTV α β) := by
  have hsupp : ∀ x ∈ discreteSupport α, β {x} ≠ 0 := fun x hx h0 ↦ by
    have hreal : β.real {x} = 0 := by simp [Measure.real, h0]
    linarith [hc x hx]
  rw [klDiv_discreteSupport_eq hα hsupp]
  exact ENNReal.ofReal_le_ofReal (sum_mul_log_le_two_div_mul_dTV hα hβ hc0 hc)

/-- Quadratic discrete reverse-Pinsker upper bound when $\mathrm{supp}(\alpha) \subseteq
\mathrm{supp}(\beta)$ and $\beta$ has weight floor $c > 0$ on $\mathrm{supp}(\beta)$
(`contents.tex:332`). -/
theorem sum_mul_log_le_four_div_mul_dTV_sq [MeasurableSingletonClass X] {α β : Measure X}
    [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hα : IsFinitelySupportedMeasure α) (hβ : IsFinitelySupportedMeasure β)
    {c : ℝ} (hc0 : 0 < c) (hsub : discreteSupport α ⊆ discreteSupport β)
    (hc : ∀ x ∈ discreteSupport β, c ≤ β.real {x}) :
    ∑ x ∈ discreteSupport α, α.real {x} * Real.log (α.real {x} / β.real {x}) ≤
      (4 / c) * dTV α β ^ 2 := by
  have hsum_term :
      ∑ x ∈ discreteSupport α, α.real {x} * Real.log (α.real {x} / β.real {x}) ≤
        ∑ x ∈ discreteSupport α,
          ((α.real {x} - β.real {x}) ^ 2 / β.real {x} + (α.real {x} - β.real {x})) := by
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hpx : 0 < α.real {x} := discreteSupport_pos hα hx
    have hqx : 0 < β.real {x} := lt_of_lt_of_le hc0 (hc x (hsub hx))
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpx hqx)
    calc α.real {x} * Real.log (α.real {x} / β.real {x})
        ≤ α.real {x} * (α.real {x} / β.real {x} - 1) :=
          mul_le_mul_of_nonneg_left hlog hpx.le
      _ = (α.real {x} - β.real {x}) ^ 2 / β.real {x} + (α.real {x} - β.real {x}) := by
          field_simp [hqx.ne']; ring
  have hext :
      (∑ x ∈ discreteSupport α,
        ((α.real {x} - β.real {x}) ^ 2 / β.real {x} + (α.real {x} - β.real {x}))) =
      ∑ x ∈ discreteSupport β,
        ((α.real {x} - β.real {x}) ^ 2 / β.real {x} + (α.real {x} - β.real {x})) := by
    refine Finset.sum_subset hsub fun x hxβ hxα ↦ ?_
    have hxα0 : α.real {x} = 0 := by
      have h0 : α {x} = 0 := by
        by_contra hne
        exact hxα ((mem_discreteSupport_iff hα x).mpr hne)
      simp [Measure.real, h0]
    have hqx : β.real {x} ≠ 0 := (lt_of_lt_of_le hc0 (hc x hxβ)).ne'
    rw [hxα0]; field_simp [hqx]; ring
  have hdiff0 : (∑ x ∈ discreteSupport β, (α.real {x} - β.real {x})) = 0 := by
    have hαsum : (∑ x ∈ discreteSupport β, α.real {x}) = 1 := by
      rw [← Finset.sum_subset hsub (fun x _ hxα ↦ by
        have h0 : α {x} = 0 := by
          by_contra hne
          exact hxα ((mem_discreteSupport_iff hα x).mpr hne)
        simp [Measure.real, h0]), ← tvNorm_eq_sum_discreteSupport hα,
        tvNorm_eq_one_of_isProbabilityMeasure]
    have hβsum : (∑ x ∈ discreteSupport β, β.real {x}) = 1 := by
      rw [← tvNorm_eq_sum_discreteSupport hβ, tvNorm_eq_one_of_isProbabilityMeasure]
    rw [Finset.sum_sub_distrib, hαsum, hβsum, sub_self]
  have hchi :
      (∑ x ∈ discreteSupport β, (α.real {x} - β.real {x}) ^ 2 / β.real {x}) ≤
        (1 / c) * (∑ x ∈ discreteSupport β, |α.real {x} - β.real {x}|) ^ 2 := by
    have h1 : (∑ x ∈ discreteSupport β, (α.real {x} - β.real {x}) ^ 2 / β.real {x}) ≤
        (1 / c) * ∑ x ∈ discreteSupport β, (α.real {x} - β.real {x}) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      calc (α.real {x} - β.real {x}) ^ 2 / β.real {x}
          ≤ (α.real {x} - β.real {x}) ^ 2 / c :=
            div_le_div_of_nonneg_left (sq_nonneg _) hc0 (hc x hx)
        _ = (1 / c) * (α.real {x} - β.real {x}) ^ 2 := by ring
    have hsq : ∑ x ∈ discreteSupport β, (α.real {x} - β.real {x}) ^ 2 =
        ∑ x ∈ discreteSupport β, |α.real {x} - β.real {x}| ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm
    have h2 : ∑ x ∈ discreteSupport β, (α.real {x} - β.real {x}) ^ 2 ≤
        (∑ x ∈ discreteSupport β, |α.real {x} - β.real {x}|) ^ 2 := by
      rw [hsq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_one hc0.le))
  have htv : ∑ x ∈ discreteSupport β, |α.real {x} - β.real {x}| = 2 * dTV α β := by
    rw [← tvDiffNorm_eq_sum_of_subset hα hβ hsub Finset.Subset.rfl,
      dTV_prob_eq (tvNorm_eq_one_of_isProbabilityMeasure α)
        (tvNorm_eq_one_of_isProbabilityMeasure β)]
    ring
  calc ∑ x ∈ discreteSupport α, α.real {x} * Real.log (α.real {x} / β.real {x})
      ≤ ∑ x ∈ discreteSupport β,
          ((α.real {x} - β.real {x}) ^ 2 / β.real {x} + (α.real {x} - β.real {x})) :=
          hsum_term.trans_eq hext
    _ = (∑ x ∈ discreteSupport β, (α.real {x} - β.real {x}) ^ 2 / β.real {x}) +
          ∑ x ∈ discreteSupport β, (α.real {x} - β.real {x}) := Finset.sum_add_distrib
    _ = ∑ x ∈ discreteSupport β, (α.real {x} - β.real {x}) ^ 2 / β.real {x} := by
          rw [hdiff0, add_zero]
    _ ≤ (1 / c) * (∑ x ∈ discreteSupport β, |α.real {x} - β.real {x}|) ^ 2 := hchi
    _ = (4 / c) * dTV α β ^ 2 := by rw [htv]; ring

/-- Quadratic reverse-Pinsker bound on `InformationTheory.klDiv` when
$\mathrm{supp}(\alpha) \subseteq \mathrm{supp}(\beta)$ and $\beta$ has positive weight floor
`c` (`contents.tex:332`). -/
theorem klDiv_le_ofReal_four_div_mul_dTV_sq [MeasurableSingletonClass X] {α β : Measure X}
    [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hα : IsFinitelySupportedMeasure α) (hβ : IsFinitelySupportedMeasure β)
    {c : ℝ} (hc0 : 0 < c) (hsub : discreteSupport α ⊆ discreteSupport β)
    (hc : ∀ x ∈ discreteSupport β, c ≤ β.real {x}) :
    InformationTheory.klDiv α β ≤ ENNReal.ofReal ((4 / c) * dTV α β ^ 2) := by
  have hsupp : ∀ x ∈ discreteSupport α, β {x} ≠ 0 := fun x hx h0 ↦ by
    have hreal : β.real {x} = 0 := by simp [Measure.real, h0]
    linarith [hc x (hsub hx)]
  rw [klDiv_discreteSupport_eq hα hsupp]
  exact ENNReal.ofReal_le_ofReal (sum_mul_log_le_four_div_mul_dTV_sq hα hβ hc0 hsub hc)

/-- Exact formula for $d_{\mathrm{TV}}$ between two `discreteMeasure` probability distributions
sharing injective nodes (`contents.tex:332`). -/
theorem dTV_discreteMeasure_of_injective [MeasurableSingletonClass X] {M : ℕ}
    {x : Fin M → X} (hx : Function.Injective x) {w₁ w₂ : Fin M → ℝ}
    (hw₁ : ∀ m, 0 ≤ w₁ m) (hw₂ : ∀ m, 0 ≤ w₂ m)
    (hsum₁ : ∑ m : Fin M, w₁ m = 1) (hsum₂ : ∑ m : Fin M, w₂ m = 1) :
    dTV (discreteMeasure x w₁) (discreteMeasure x w₂) =
      (1 / 2 : ℝ) * ∑ m : Fin M, |w₁ m - w₂ m| := by
  have h1 : tvNorm (discreteMeasure x w₁) = 1 := by rw [tvNorm_discreteMeasure x hw₁, hsum₁]
  have h2 : tvNorm (discreteMeasure x w₂) = 1 := by rw [tvNorm_discreteMeasure x hw₂, hsum₂]
  rw [dTV_prob_eq h1 h2, tvDiffNorm_discreteMeasure_of_injective hx hw₁ hw₂]

/-- Lower equivalence between $d_{\mathrm{TV}}$ and any $\ell^p$ norm ($1 \le p$) on probability
vectors (`contents.tex:332`): $\frac{1}{2} \|w_1 - w_2\|_p \le d_{\mathrm{TV}}(\alpha, \beta)$. -/
theorem lpow_div_two_le_dTV_discreteMeasure [MeasurableSingletonClass X] {M : ℕ}
    {x : Fin M → X} (hx : Function.Injective x) {w₁ w₂ : Fin M → ℝ}
    (hw₁ : ∀ m, 0 ≤ w₁ m) (hw₂ : ∀ m, 0 ≤ w₂ m)
    (hsum₁ : ∑ m : Fin M, w₁ m = 1) (hsum₂ : ∑ m : Fin M, w₂ m = 1)
    {p : ℝ} (hp : 1 ≤ p) :
    ((∑ m : Fin M, |w₁ m - w₂ m| ^ p) ^ (1 / p)) / 2 ≤
      dTV (discreteMeasure x w₁) (discreteMeasure x w₂) := by
  rw [dTV_discreteMeasure_of_injective hx hw₁ hw₂ hsum₁ hsum₂]
  set S : ℝ := ∑ m : Fin M, |w₁ m - w₂ m|
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hle_S : (∑ m : Fin M, |w₁ m - w₂ m| ^ p) ^ (1 / p) ≤ S := by
    rcases hS_nonneg.eq_or_lt with hS0 | hSpos
    · have hzero : ∀ m : Fin M, |w₁ m - w₂ m| = 0 := fun m ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp hS0.symm m
          (Finset.mem_univ m)
      have hp0 : p ≠ 0 := by linarith
      have hinv0 : p⁻¹ ≠ 0 := inv_ne_zero hp0
      simp [hzero, Real.zero_rpow hp0, Real.zero_rpow hinv0, ← hS0]
    · have hterm : ∀ m : Fin M, |w₁ m - w₂ m| ^ p / S ^ p ≤ |w₁ m - w₂ m| / S := fun m ↦ by
        have hm_le : |w₁ m - w₂ m| ≤ S := by
          dsimp [S]
          exact Finset.single_le_sum (f := fun k : Fin M ↦ |w₁ k - w₂ k|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ m)
        have hdiv_nonneg : 0 ≤ |w₁ m - w₂ m| / S := div_nonneg (abs_nonneg _) hSpos.le
        have hdiv_le : |w₁ m - w₂ m| / S ≤ 1 := (div_le_one hSpos).mpr hm_le
        rw [← Real.div_rpow (abs_nonneg _) hSpos.le]
        exact Real.rpow_le_self_of_le_one hdiv_nonneg hdiv_le hp
      have hsum_div : (∑ m : Fin M, |w₁ m - w₂ m| ^ p) / S ^ p ≤ 1 := by
        calc (∑ m : Fin M, |w₁ m - w₂ m| ^ p) / S ^ p
            = ∑ m : Fin M, |w₁ m - w₂ m| ^ p / S ^ p := Finset.sum_div _ _ _
          _ ≤ ∑ m : Fin M, |w₁ m - w₂ m| / S := Finset.sum_le_sum fun m _ ↦ hterm m
          _ = S / S := (Finset.sum_div _ _ _).symm
          _ = 1 := div_self hSpos.ne'
      have hSp_pos : 0 < S ^ p := Real.rpow_pos_of_pos hSpos p
      have hpow_le : ∑ m : Fin M, |w₁ m - w₂ m| ^ p ≤ S ^ p :=
        (div_le_one hSp_pos).mp hsum_div
      have h1p_nonneg : 0 ≤ (1 / p : ℝ) := by positivity
      calc (∑ m : Fin M, |w₁ m - w₂ m| ^ p) ^ (1 / p)
          ≤ (S ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              hpow_le h1p_nonneg
        _ = S ^ (p * (1 / p)) := (Real.rpow_mul hSpos.le p (1 / p)).symm
        _ = S := by rw [mul_one_div_cancel (by linarith : p ≠ 0), Real.rpow_one]
  linarith

/-- Upper equivalence between $d_{\mathrm{TV}}$ and any $\ell^p$ norm ($1 \le p$) on probability
vectors of fixed length $M$ (`contents.tex:332`):
$d_{\mathrm{TV}}(\alpha, \beta) \le \frac{M^{1 - 1/p}}{2} \|w_1 - w_2\|_p$. -/
theorem dTV_discreteMeasure_le_lpow [MeasurableSingletonClass X] {M : ℕ}
    {x : Fin M → X} (hx : Function.Injective x) {w₁ w₂ : Fin M → ℝ}
    (hw₁ : ∀ m, 0 ≤ w₁ m) (hw₂ : ∀ m, 0 ≤ w₂ m)
    (hsum₁ : ∑ m : Fin M, w₁ m = 1) (hsum₂ : ∑ m : Fin M, w₂ m = 1)
    {p : ℝ} (hp : 1 ≤ p) :
    dTV (discreteMeasure x w₁) (discreteMeasure x w₂) ≤
      (M : ℝ) ^ (1 - 1 / p) / 2 * (∑ m : Fin M, |w₁ m - w₂ m| ^ p) ^ (1 / p) := by
  rw [dTV_discreteMeasure_of_injective hx hw₁ hw₂ hsum₁ hsum₂]
  have hMpos : 0 < M := by
    by_contra hM0
    have h0 : M = 0 := by omega
    subst h0
    simp at hsum₁
  have hMRpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hw_sum : ∑ _m : Fin M, (1 / (M : ℝ)) = 1 := by
    simp [Finset.sum_const, hMRpos.ne']
  have hj := Real.arith_mean_le_rpow_mean (s := (Finset.univ : Finset (Fin M)))
    (fun _ ↦ 1 / (M : ℝ)) (fun m ↦ |w₁ m - w₂ m|)
    (fun _ _ ↦ by positivity) hw_sum (fun _ _ ↦ abs_nonneg _) hp
  have hL : ∑ m : Fin M, (1 / (M : ℝ)) * |w₁ m - w₂ m| =
      (1 / (M : ℝ)) * ∑ m : Fin M, |w₁ m - w₂ m| := by
    rw [← Finset.mul_sum]
  have hR : (∑ m : Fin M, (1 / (M : ℝ)) * |w₁ m - w₂ m| ^ p) ^ (1 / p) =
      (1 / (M : ℝ)) ^ (1 / p) * (∑ m : Fin M, |w₁ m - w₂ m| ^ p) ^ (1 / p) := by
    rw [← Finset.mul_sum, Real.mul_rpow (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  rw [hL, hR] at hj
  have hS_le : ∑ m : Fin M, |w₁ m - w₂ m| ≤
      (M : ℝ) * (1 / (M : ℝ)) ^ (1 / p) * (∑ m : Fin M, |w₁ m - w₂ m| ^ p) ^ (1 / p) := by
    have := mul_le_mul_of_nonneg_left hj hMRpos.le
    calc ∑ m : Fin M, |w₁ m - w₂ m|
        = (M : ℝ) * ((1 / (M : ℝ)) * ∑ m : Fin M, |w₁ m - w₂ m|) := by
          field_simp [hMRpos.ne']
      _ ≤ (M : ℝ) * ((1 / (M : ℝ)) ^ (1 / p) * (∑ m : Fin M, |w₁ m - w₂ m| ^ p) ^ (1 / p)) :=
          this
      _ = _ := by ring
  have hconst : (M : ℝ) * (1 / (M : ℝ)) ^ (1 / p) = (M : ℝ) ^ (1 - 1 / p) := by
    rw [one_div, Real.inv_rpow hMRpos.le, ← Real.rpow_neg hMRpos.le]
    conv_lhs => lhs; rw [← Real.rpow_one (M : ℝ)]
    rw [← Real.rpow_add hMRpos]; ring_nf
  rw [hconst] at hS_le
  linarith

/-- Lower equivalence between $d_{\mathrm{TV}}$ and the $\ell^\infty$ sup norm on probability
vectors (`contents.tex:332`): $\frac{1}{2} \|w_1 - w_2\|_\infty \le d_{\mathrm{TV}}(\alpha, \beta)$.
-/
theorem half_norm_le_dTV_discreteMeasure [MeasurableSingletonClass X] {M : ℕ}
    {x : Fin M → X} (hx : Function.Injective x) {w₁ w₂ : Fin M → ℝ}
    (hw₁ : ∀ m, 0 ≤ w₁ m) (hw₂ : ∀ m, 0 ≤ w₂ m)
    (hsum₁ : ∑ m : Fin M, w₁ m = 1) (hsum₂ : ∑ m : Fin M, w₂ m = 1) :
    (1 / 2 : ℝ) * ‖w₁ - w₂‖ ≤ dTV (discreteMeasure x w₁) (discreteMeasure x w₂) := by
  rw [dTV_discreteMeasure_of_injective hx hw₁ hw₂ hsum₁ hsum₂]
  have hle : ‖w₁ - w₂‖ ≤ ∑ m : Fin M, |w₁ m - w₂ m| := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr fun m ↦ ?_
    simpa [Real.norm_eq_abs] using Finset.single_le_sum (f := fun k : Fin M ↦ |w₁ k - w₂ k|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ m)
  linarith

/-- Upper equivalence between $d_{\mathrm{TV}}$ and the $\ell^\infty$ sup norm on probability
vectors of fixed length $M$ (`contents.tex:332`):
$d_{\mathrm{TV}}(\alpha, \beta) \le \frac{M}{2} \|w_1 - w_2\|_\infty$. -/
theorem dTV_discreteMeasure_le_half_card_mul_norm [MeasurableSingletonClass X] {M : ℕ}
    {x : Fin M → X} (hx : Function.Injective x) {w₁ w₂ : Fin M → ℝ}
    (hw₁ : ∀ m, 0 ≤ w₁ m) (hw₂ : ∀ m, 0 ≤ w₂ m)
    (hsum₁ : ∑ m : Fin M, w₁ m = 1) (hsum₂ : ∑ m : Fin M, w₂ m = 1) :
    dTV (discreteMeasure x w₁) (discreteMeasure x w₂) ≤ (M : ℝ) / 2 * ‖w₁ - w₂‖ := by
  rw [dTV_discreteMeasure_of_injective hx hw₁ hw₂ hsum₁ hsum₂]
  have hsum_le : ∑ m : Fin M, |w₁ m - w₂ m| ≤ (M : ℝ) * ‖w₁ - w₂‖ := by
    calc ∑ m : Fin M, |w₁ m - w₂ m|
        ≤ ∑ _m : Fin M, ‖w₁ - w₂‖ := Finset.sum_le_sum fun m _ ↦ by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (w₁ - w₂) m
      _ = (M : ℝ) * ‖w₁ - w₂‖ := by simp [Finset.sum_const]
  linarith

end MetricEquivalences

section QuadratureAndMoments

variable {X : Type*}

/-- A $Q$-point positive quadrature rule $(x_q, w_q)_{q \in [Q]}$ is exact for a measure $\mu$ on a
function subspace $V \subset L^1_\mu(X)$ if $w_q > 0$ for all $q$ and
$\int_X f(x)\, \mathrm{d}\mu(x) = \sum_{q} w_q f(x_q)$ for all $f \in V$
(`\eqref{eq:tchakaloff}`). -/
def IsPositiveQuadrature [MeasurableSpace X] {Q : ℕ} (x : Fin Q → X) (w : Fin Q → ℝ)
    (μ : Measure X) (V : Submodule ℝ (X → ℝ)) : Prop :=
  (∀ q : Fin Q, 0 < w q) ∧ ∀ f ∈ V, ∫ z, f z ∂μ = ∑ q : Fin Q, w q * f (x q)

/-- Definitional unfolding of `IsPositiveQuadrature`. -/
theorem isPositiveQuadrature_def [MeasurableSpace X] {Q : ℕ} (x : Fin Q → X) (w : Fin Q → ℝ)
    (μ : Measure X) (V : Submodule ℝ (X → ℝ)) :
    IsPositiveQuadrature x w μ V ↔
      (∀ q : Fin Q, 0 < w q) ∧ ∀ f ∈ V, ∫ z, f z ∂μ = ∑ q : Fin Q, w q * f (x q) := by rfl

/-- Exactness on $V = \mathrm{span}\{v_1, \dots, v_N\}$ reduces to moment matching on the spanning
basis functions $v_n \in L^1_\mu(X)$ (`\eqref{eq:eta_n}`). -/
theorem isPositiveQuadrature_span_iff [MeasurableSpace X] {Q N : ℕ} (x : Fin Q → X) (w : Fin Q → ℝ)
    (μ : Measure X) (v : Fin N → X → ℝ) (hv_int : ∀ n : Fin N, Integrable (v n) μ) :
    IsPositiveQuadrature x w μ (Submodule.span ℝ (Set.range v)) ↔
      (∀ q : Fin Q, 0 < w q) ∧ ∀ n : Fin N, ∫ z, v n z ∂μ = ∑ q : Fin Q, w q * v n (x q) := by
  have hspan_int : ∀ {g : X → ℝ}, g ∈ Submodule.span ℝ (Set.range v) → Integrable g μ := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem _ h => rcases h with ⟨n, rfl⟩; exact hv_int n
    | zero => exact integrable_zero X ℝ μ
    | add _ _ _ _ ha hb => exact ha.add hb
    | smul r _ _ ha => exact ha.smul r
  rw [isPositiveQuadrature_def]
  refine and_congr_right fun _ ↦ ⟨fun h n ↦ h (v n) (Submodule.subset_span ⟨n, rfl⟩), ?_⟩
  intro hbasis f hf
  induction hf using Submodule.span_induction with
  | mem g hg => rcases hg with ⟨n, rfl⟩; exact hbasis n
  | zero => simp
  | add f g hf_mem hg_mem hf_eq hg_eq =>
    change ∫ z, f z + g z ∂μ = _
    rw [integral_add (hspan_int hf_mem) (hspan_int hg_mem), hf_eq, hg_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [mul_add]
  | smul r f _ hf_eq =>
    change ∫ z, r • f z ∂μ = _
    rw [integral_smul, hf_eq, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [mul_left_comm]

/-- Vandermonde-like evaluation matrix $\mathbf{V} \in \mathbb{R}^{M \times N}$ with entries
$\mathbf{V}_{m, n} = v_n(x_m)$ (`\eqref{eq:moment-conditions}`). -/
def vandermondeMatrix {M N : ℕ} (v : Fin N → X → ℝ) (x : Fin M → X) :
    Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun m n ↦ v n (x m)

/-- Definitional unfolding of `vandermondeMatrix`. -/
theorem vandermondeMatrix_def {M N : ℕ} (v : Fin N → X → ℝ) (x : Fin M → X) :
    vandermondeMatrix v x = Matrix.of fun m n ↦ v n (x m) := by rfl

@[simp, grind =]
theorem vandermondeMatrix_apply {M N : ℕ} (v : Fin N → X → ℝ) (x : Fin M → X)
    (m : Fin M) (n : Fin N) :
    vandermondeMatrix v x m n = v n (x m) := by rfl

/-- Moment vector $\boldsymbol{\eta} \in \mathbb{R}^N$ with components
$\eta_n = \sum_{m=1}^M w_m v_n(x_m)$ (`\eqref{eq:eta_n}`). -/
def momentVec {M N : ℕ} (v : Fin N → X → ℝ) (x : Fin M → X) (w : Fin M → ℝ) :
    Fin N → ℝ :=
  fun n ↦ ∑ m : Fin M, w m * v n (x m)

/-- Definitional unfolding of `momentVec`. -/
theorem momentVec_def {M N : ℕ} (v : Fin N → X → ℝ) (x : Fin M → X) (w : Fin M → ℝ) :
    momentVec v x w = fun n ↦ ∑ m : Fin M, w m * v n (x m) := by rfl

@[simp, grind =]
theorem momentVec_apply {M N : ℕ} (v : Fin N → X → ℝ) (x : Fin M → X) (w : Fin M → ℝ)
    (n : Fin N) :
    momentVec v x w n = ∑ m : Fin M, w m * v n (x m) := by rfl

/-- Linear-algebraic formulation of the moment equations (`\eqref{eq:moment-conditions}`):
$\mathbf{V}^T \mathbf{w} = \boldsymbol{\eta}$. -/
@[simp]
theorem vandermondeMatrix_transpose_mulVec_eq_momentVec {M N : ℕ} (v : Fin N → X → ℝ)
    (x : Fin M → X) (w : Fin M → ℝ) :
    (vandermondeMatrix v x)ᵀ *ᵥ w = momentVec v x w := by
  ext n
  rw [Matrix.mulVec, dotProduct, momentVec_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.transpose_apply, vandermondeMatrix_apply, mul_comm]

/-- Moment vector entries equal Bochner integrals against `discreteMeasure x w`. -/
theorem momentVec_eq_integral_discreteMeasure [MeasurableSpace X] [MeasurableSingletonClass X]
    {M N : ℕ} (v : Fin N → X → ℝ) (x : Fin M → X)
    {w : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m) (n : Fin N) :
    momentVec v x w n = ∫ z, v n z ∂(discreteMeasure x w) := by
  rw [integral_discreteMeasure x hw (v n), momentVec_apply]

end QuadratureAndMoments

end Papers.arxiv_2510_14916
