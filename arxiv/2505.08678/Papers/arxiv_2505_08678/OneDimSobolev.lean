module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "Critical point
   localization and multiplicity results in Banach spaces via Nehari manifold technique",
   arXiv:2505.08678, https://arxiv.org/abs/2505.08678, DOI:
   https://doi.org/10.1007/s00030-025-01185-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.D1p0.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import PaperLib.Analysis.Sobolev.Duality.Basic

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Sobolev Space on `(0, 1)`

This module formalizes the one-dimensional Sobolev space `W_0^{1,p}(0, 1)` and its homogeneous
energetic identification `D_0^{1,p}(0, 1)` for `1 ≤ p ≤ ∞` (and `1 < p < ∞` for reflexivity,
compact embedding into `C[0, 1]`, and the optimal Poincaré/Sobolev constant), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2505.08678».unitIntervalOpen`: the open unit interval `(0, 1)` in `ℝ`.
* `Papers.«arxiv-2505.08678».w1p0ToD1p0`, `Papers.«arxiv-2505.08678».w1p0EquivD1p0`:
  topological linear isomorphism `W_0^{1,p}(0, 1) ≃L[ℝ] D_0^{1,p}(0, 1)` induced by weak
  differentiation and the 1D Poincaré inequality.
* `Papers.«arxiv-2505.08678».d1p0ValueL`, `Papers.«arxiv-2505.08678».d1p0RepL`: canonical `L^p`
  value map and continuous `C[0, 1]` representative on `D_0^{1,p}(0, 1)`, with boundary
  vanishing, FTC, and pointwise supremum bounds `|u(t)| ≤ (1 / 2) * |u|_{1,p} ≤ |u|_{1,p}`.
* `Papers.«arxiv-2505.08678».abs_d1p0RepL_sub_le`,
  `Papers.«arxiv-2505.08678».isCompact_closure_d1p0RepL_image`,
  `Papers.«arxiv-2505.08678».isCompactOperator_d1p0RepL`: Hölder equicontinuity and Arzelà–Ascoli
  compactness of `D_0^{1,p}(0, 1) →L[ℝ] C[0, 1]` for `1 < p`.
* `Papers.«arxiv-2505.08678».sobolevEigenvalue`, `Papers.«arxiv-2505.08678».sobolevConst`,
  `Papers.«arxiv-2505.08678».norm_d1p0ValueL_le_sobolevConst_mul_norm`,
  `Papers.«arxiv-2505.08678».sobolevConst_le_of_forall`: first `p`-Laplacian eigenvalue `λ_p`,
  optimal Sobolev constant `c_p = λ_p^{-1/p}`, and its optimality.
* `Papers.«arxiv-2505.08678».lpToDualD1p0`, `Papers.«arxiv-2505.08678».cIccToDualD1p0`:
  continuous dual embeddings of `L^q(0, 1)` and `C[0, 1]` into `(D_0^{1,p}(0, 1))^*`.

## Source correspondence

- Specification file: `main.tex` (`arXiv:2505.08678`, lines
  231–248, 580–615, 688–695), including `\label{sobolev}`.

-/

public section

noncomputable section

namespace Papers.arxiv_2505_08678

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Topology

/-! ### Open unit interval and exponent conversion helpers -/

section UnitInterval

/-- The open unit interval `(0, 1)` in `ℝ`. -/
abbrev unitIntervalOpen : Opens ℝ :=
  ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- Definitional formula for `unitIntervalOpen`. -/
theorem unitIntervalOpen_def :
    unitIntervalOpen = ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ := by
  rfl

/-- Coercion of `unitIntervalOpen` to a subset of `ℝ`. -/
theorem coe_unitIntervalOpen : (unitIntervalOpen : Set ℝ) = Set.Ioo (0 : ℝ) 1 := by
  rfl

/-- The open unit interval `(0, 1)` is nonempty. -/
theorem nonempty_unitIntervalOpen : (unitIntervalOpen : Set ℝ).Nonempty :=
  ⟨1 / 2, by norm_num⟩

/-- The Lebesgue measure of `unitIntervalOpen` equals `1`. -/
theorem volume_unitIntervalOpen : volume (unitIntervalOpen : Set ℝ) = 1 := by
  simp

/-- The restricted Lebesgue measure on `unitIntervalOpen` is finite. -/
theorem isFiniteMeasure_unitIntervalOpen :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

/-- Conversion of `1 ≤ p₀` on `ℝ` to `Fact (1 ≤ ENNReal.ofReal p₀)`. -/
theorem fact_one_le_ofReal {p₀ : ℝ} (hp₀ : 1 ≤ p₀) : Fact (1 ≤ ENNReal.ofReal p₀) :=
  ⟨by simpa using ENNReal.ofReal_le_ofReal hp₀⟩

/-- Every `p : ℝ≥0∞` with `1 ≤ p` is nonzero. -/
theorem p_ne_zero_of_one_le {p : ℝ≥0∞} [Fact (1 ≤ p)] : p ≠ 0 :=
  (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'

end UnitInterval

/-! ### 1D Poincaré inequality and equivalence `W_0^{1,p}(0, 1) ≃L[ℝ] D_0^{1,p}(0, 1)` -/

section PoincareAndEquiv

local instance instIsFiniteMeasureUnitIntervalPoincare :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  isFiniteMeasure_unitIntervalOpen

private lemma intervalTrace_zero_of_w1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.W1p0 volume unitIntervalOpen p) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one
      (u : TauCeti.W1p volume unitIntervalOpen p) ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 ∧
    TauCeti.W1p.intervalRepresentativeL zero_lt_one
      (u : TauCeti.W1p volume unitIntervalOpen p) ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0 := by
  have htr : TauCeti.W1p.intervalTraceL zero_lt_one
      (u : TauCeti.W1p volume unitIntervalOpen p) = 0 :=
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one u.2
  rw [TauCeti.W1p.intervalTraceL_apply] at htr
  exact ⟨congrArg Prod.fst htr, congrArg Prod.snd htr⟩

/-- Pointwise half-norm bound on `(0, 1)` for `W_0^{1,p}(0, 1)`:
`|u_rep t| ≤ (1 / 2) * ‖∇u‖_{L^p}`. -/
theorem abs_intervalRepresentativeL_le_half_norm_gradient {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.W1p0 volume unitIntervalOpen p) (t : Set.Icc (0 : ℝ) 1) :
    |TauCeti.W1p.intervalRepresentativeL zero_lt_one
        (u : TauCeti.W1p volume unitIntervalOpen p) t| ≤
      (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume unitIntervalOpen p)‖ := by
  let v := (u : TauCeti.W1p volume unitIntervalOpen p)
  let rep := TauCeti.W1p.intervalRepresentativeL zero_lt_one v
  have h0 : rep ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 := (intervalTrace_zero_of_w1p0 u).1
  have h1 : rep ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0 := (intervalTrace_zero_of_w1p0 u).2
  have hleft : ∫ s in (0 : ℝ)..t.1, TauCeti.W1p.gradient v s = rep t := by
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub
      zero_lt_one v ⟨0, left_mem_Icc.mpr zero_le_one⟩ t
    change ∫ s in (0 : ℝ)..t.1, TauCeti.W1p.gradient v s = rep t - rep ⟨0, _⟩ at hftc
    rw [h0, sub_zero] at hftc
    exact hftc
  have hright : ∫ s in t.1..(1 : ℝ), TauCeti.W1p.gradient v s = -rep t := by
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub
      zero_lt_one v t ⟨1, right_mem_Icc.mpr zero_le_one⟩
    change ∫ s in t.1..(1 : ℝ), TauCeti.W1p.gradient v s = rep ⟨1, _⟩ - rep t at hftc
    rw [h1, zero_sub] at hftc
    exact hftc
  have hint_Ioo : IntegrableOn (fun s ↦ |TauCeti.W1p.gradient v s|) (Set.Ioo (0 : ℝ) 1) :=
    ((MeasureTheory.Lp.memLp (TauCeti.W1p.gradient v)).integrable Fact.out).norm
  have hint_Ioc : IntegrableOn (fun s ↦ |TauCeti.W1p.gradient v s|) (Set.Ioc (0 : ℝ) 1) :=
    hint_Ioo.congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc.symm
  have hint_0t : IntervalIntegrable (fun s ↦ |TauCeti.W1p.gradient v s|) volume 0 t.1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.2.1]
    exact hint_Ioc.mono (Set.Ioc_subset_Ioc_right t.2.2) le_rfl
  have hint_t1 : IntervalIntegrable (fun s ↦ |TauCeti.W1p.gradient v s|) volume t.1 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.2.2]
    exact hint_Ioc.mono (Set.Ioc_subset_Ioc_left t.2.1) le_rfl
  have hgrad_lp : ∫ s in Set.Ioo (0 : ℝ) 1, ‖TauCeti.W1p.gradient v s‖ ≤
      ‖TauCeti.W1p.gradient v‖ := by
    have h := MeasureTheory.Lp.integral_norm_le_mul_norm (TauCeti.W1p.gradient v)
    simp only [Measure.restrict_apply_univ, coe_unitIntervalOpen, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one, ENNReal.one_rpow, ENNReal.toReal_one, one_mul] at h
    exact h
  have h2 : 2 * |rep t| ≤ ‖TauCeti.W1p.gradient v‖ := by
    calc
      2 * |rep t| = |rep t| + |-rep t| := by rw [abs_neg]; ring
      _ = |∫ s in (0 : ℝ)..t.1, TauCeti.W1p.gradient v s| +
            |∫ s in t.1..(1 : ℝ), TauCeti.W1p.gradient v s| := by rw [hleft, hright]
      _ ≤ (∫ s in (0 : ℝ)..t.1, |TauCeti.W1p.gradient v s|) +
            (∫ s in t.1..(1 : ℝ), |TauCeti.W1p.gradient v s|) :=
          add_le_add (intervalIntegral.abs_integral_le_integral_abs t.2.1)
            (intervalIntegral.abs_integral_le_integral_abs t.2.2)
      _ = ∫ s in (0 : ℝ)..1, |TauCeti.W1p.gradient v s| :=
          intervalIntegral.integral_add_adjacent_intervals hint_0t hint_t1
      _ = ∫ s in Set.Ioo (0 : ℝ) 1, ‖TauCeti.W1p.gradient v s‖ := by
          rw [intervalIntegral.integral_of_le zero_le_one,
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
          simp [Real.norm_eq_abs]
      _ ≤ ‖TauCeti.W1p.gradient v‖ := hgrad_lp
  change |rep t| ≤ (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient v‖
  linarith

/-- One-dimensional `L^p` Poincaré inequality with factor `1 / 2`:
`‖W1p.value u‖ ≤ (1 / 2) * ‖W1p.gradient u‖` for `u ∈ W_0^{1,p}(0, 1)`. -/
theorem norm_value_le_half_norm_gradient {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.W1p0 volume unitIntervalOpen p) :
    ‖TauCeti.W1p.value (u : TauCeti.W1p volume unitIntervalOpen p)‖ ≤
      (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume unitIntervalOpen p)‖ := by
  let v := (u : TauCeti.W1p volume unitIntervalOpen p)
  have hae : ∀ᵐ t ∂volume.restrict (unitIntervalOpen : Set ℝ),
      ‖TauCeti.W1p.value v t‖ ≤ (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient v‖ := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v] with t ht
    change |(TauCeti.W1p.value v : ℝ → ℝ) t| ≤ (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient v‖
    rw [ht]
    exact abs_intervalRepresentativeL_le_half_norm_gradient u (Set.projIcc 0 1 zero_le_one t)
  have hle := MeasureTheory.Lp.norm_le_of_ae_bound (by positivity) hae
  have hmeas_enn : (MeasureTheory.measureUnivNNReal
      (volume.restrict (unitIntervalOpen : Set ℝ)) : ℝ≥0∞) = 1 := by
    simp [MeasureTheory.coe_measureUnivNNReal]
  have hmeas : MeasureTheory.measureUnivNNReal
      (volume.restrict (unitIntervalOpen : Set ℝ)) = 1 :=
    ENNReal.coe_injective hmeas_enn
  rw [hmeas, NNReal.coe_one, Real.one_rpow, one_mul] at hle
  exact hle

/-- One-dimensional `L^p` Poincaré inequality on `(0, 1)`:
`‖W1p.value u‖ ≤ ‖W1p.gradient u‖` for `u ∈ W_0^{1,p}(0, 1)`. -/
theorem norm_value_le_norm_gradient {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.W1p0 volume unitIntervalOpen p) :
    ‖TauCeti.W1p.value (u : TauCeti.W1p volume unitIntervalOpen p)‖ ≤
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume unitIntervalOpen p)‖ := by
  have h := norm_value_le_half_norm_gradient u
  linarith [norm_nonneg (TauCeti.W1p.gradient (u : TauCeti.W1p volume unitIntervalOpen p))]

/-- The `W^{1,p}` graph norm on `W_0^{1,p}(0, 1)` is controlled by `2 * ‖∇u‖_{L^p}`. -/
theorem norm_w1p0_le_two_mul_norm_gradient {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.W1p0 volume unitIntervalOpen p) :
    ‖u‖ ≤ 2 * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume unitIntervalOpen p)‖ := by
  have h1 : ‖u‖ = ‖(u : TauCeti.W1p volume unitIntervalOpen p)‖ := Submodule.norm_coe u
  have h2 := TauCeti.W1p.norm_le_norm_value_add_norm_gradient
    (u : TauCeti.W1p volume unitIntervalOpen p)
  have h3 := norm_value_le_norm_gradient u
  linarith

/-- The weak gradient of every `u ∈ W_0^{1,p}(0, 1)` lies in `d1p0Submodule volume (0, 1) p`. -/
theorem gradient_mem_d1p0Submodule {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.W1p0 volume unitIntervalOpen p) :
    TauCeti.W1p.gradient (u : TauCeti.W1p volume unitIntervalOpen p) ∈
      TauCeti.d1p0Submodule volume unitIntervalOpen p := by
  let s : Set (TauCeti.W1p volume unitIntervalOpen p) :=
    TauCeti.W1p.gradientL ⁻¹' (TauCeti.d1p0Submodule volume unitIntervalOpen p : Set _)
  have hs_closed : IsClosed s :=
    (TauCeti.d1p0Submodule volume unitIntervalOpen p).isClosed.preimage
      TauCeti.W1p.gradientL.continuous
  have hs_sub : (TauCeti.w1p0Submodule volume unitIntervalOpen p : Set _) ⊆ s := by
    refine TauCeti.w1p0Submodule_subset_of_isClosed hs_closed fun phi ↦ ?_
    change TauCeti.W1p.gradientL
        (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen p phi) ∈
      (TauCeti.d1p0Submodule volume unitIntervalOpen p : Set _)
    rw [TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradient_ofTestFunctionₗ,
      ← TauCeti.D1p0.coe_ofTestFunctionₗ (mu := volume) (Omega := unitIntervalOpen) (p := p) phi]
    exact (TauCeti.D1p0.ofTestFunctionₗ volume unitIntervalOpen p phi).2
  have hu_mem : (u : TauCeti.W1p volume unitIntervalOpen p) ∈ s := hs_sub u.2
  simpa only [s, Set.mem_preimage, SetLike.mem_coe, TauCeti.W1p.gradientL_apply] using hu_mem

/-- Weak differentiation as a continuous linear map `W_0^{1,p}(0, 1) →L[ℝ] D_0^{1,p}(0, 1)`. -/
def w1p0ToD1p0 (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TauCeti.W1p0 volume unitIntervalOpen p →L[ℝ]
      TauCeti.D1p0 volume unitIntervalOpen p :=
  TauCeti.W1p0.gradientL.codRestrict
    (TauCeti.d1p0Submodule volume unitIntervalOpen p).toSubmodule
    fun u ↦ by
      rw [TauCeti.W1p0.gradientL_apply]
      exact gradient_mem_d1p0Submodule u

/-- Definitional formula for `w1p0ToD1p0`. -/
theorem w1p0ToD1p0_def (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    w1p0ToD1p0 p =
      TauCeti.W1p0.gradientL.codRestrict
        (TauCeti.d1p0Submodule volume unitIntervalOpen p).toSubmodule
        (fun u ↦ by
          rw [TauCeti.W1p0.gradientL_apply]
          exact gradient_mem_d1p0Submodule u) := by
  rfl

/-- Coercion formula for `w1p0ToD1p0 u` as the weak gradient in `L^p(0, 1)`. -/
theorem coe_w1p0ToD1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.W1p0 volume unitIntervalOpen p) :
    (w1p0ToD1p0 p u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) =
      TauCeti.W1p.gradient (u : TauCeti.W1p volume unitIntervalOpen p) := by
  exact TauCeti.W1p0.gradientL_apply u

/-- `w1p0ToD1p0` is norm non-expanding. -/
theorem norm_w1p0ToD1p0_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.W1p0 volume unitIntervalOpen p) :
    ‖w1p0ToD1p0 p u‖ ≤ ‖u‖ := by
  rw [← Submodule.norm_coe, coe_w1p0ToD1p0, ← Submodule.norm_coe]
  exact TauCeti.W1p.norm_gradient_le (u : TauCeti.W1p volume unitIntervalOpen p)

/-- Poincaré lower bound for `w1p0ToD1p0`: `‖u‖ ≤ 2 * ‖w1p0ToD1p0 p u‖`. -/
theorem norm_le_two_mul_norm_w1p0ToD1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.W1p0 volume unitIntervalOpen p) :
    ‖u‖ ≤ 2 * ‖w1p0ToD1p0 p u‖ := by
  have h := norm_w1p0_le_two_mul_norm_gradient u
  rwa [← coe_w1p0ToD1p0, Submodule.norm_coe] at h

/-- `w1p0ToD1p0` is injective. -/
theorem w1p0ToD1p0_injective (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (w1p0ToD1p0 p) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hnorm : ‖u‖ ≤ 0 := by
    have h := norm_le_two_mul_norm_w1p0ToD1p0 u
    simpa [hu] using h
  exact norm_le_zero_iff.mp hnorm

/-- Action of `w1p0ToD1p0` on embedded test functions. -/
theorem w1p0ToD1p0_ofTestFunctionₗ {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (phi : 𝓓(unitIntervalOpen, ℝ)) :
    w1p0ToD1p0 p ⟨TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen p phi,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩ =
      TauCeti.D1p0.ofTestFunctionₗ volume unitIntervalOpen p phi := by
  apply Subtype.ext
  rw [coe_w1p0ToD1p0, TauCeti.D1p0.coe_ofTestFunctionₗ]
  exact TauCeti.W1p.gradient_ofTestFunctionₗ phi

/-- `w1p0ToD1p0` has closed range in `D_0^{1,p}(0, 1)`. -/
theorem isClosed_range_w1p0ToD1p0 (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (Set.range (w1p0ToD1p0 p)) := by
  have hanti : AntilipschitzWith 2 (w1p0ToD1p0 p) := by
    refine AddMonoidHomClass.antilipschitz_of_bound (w1p0ToD1p0 p) fun u ↦ ?_
    simpa using norm_le_two_mul_norm_w1p0ToD1p0 u
  exact hanti.isClosed_range (w1p0ToD1p0 p).uniformContinuous

/-- `w1p0ToD1p0` is surjective onto `D_0^{1,p}(0, 1)`. -/
theorem w1p0ToD1p0_surjective (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Surjective (w1p0ToD1p0 p) := by
  have hsub : Set.range (TauCeti.D1p0.ofTestFunctionₗ volume unitIntervalOpen p) ⊆
      Set.range (w1p0ToD1p0 p) := by
    rintro _ ⟨phi, rfl⟩
    exact ⟨⟨TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen p phi,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩, w1p0ToD1p0_ofTestFunctionₗ phi⟩
  have hdense : Dense (Set.range (w1p0ToD1p0 p)) := by
    rw [dense_iff_closure_eq]
    exact Set.eq_univ_of_univ_subset ((TauCeti.D1p0.denseRange_ofTestFunctionₗ
      (mu := volume) (Omega := unitIntervalOpen) (p := p)).closure_eq ▸ closure_mono hsub)
  rw [← Set.range_eq_univ, ← (isClosed_range_w1p0ToD1p0 p).closure_eq, hdense.closure_eq]

/-- `w1p0ToD1p0` is bijective. -/
theorem w1p0ToD1p0_bijective (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Bijective (w1p0ToD1p0 p) :=
  ⟨w1p0ToD1p0_injective p, w1p0ToD1p0_surjective p⟩

/-- Topological linear isomorphism `W_0^{1,p}(0, 1) ≃L[ℝ] D_0^{1,p}(0, 1)` induced by weak
differentiation and the one-dimensional Poincaré inequality, under standard Lean axioms. -/
def w1p0EquivD1p0 (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TauCeti.W1p0 volume unitIntervalOpen p ≃L[ℝ]
      TauCeti.D1p0 volume unitIntervalOpen p :=
  ContinuousLinearEquiv.ofBijective (w1p0ToD1p0 p)
    (LinearMap.ker_eq_bot.mpr (w1p0ToD1p0_injective p))
    (LinearMap.range_eq_top.mpr (w1p0ToD1p0_surjective p))

/-- Definitional formula for `w1p0EquivD1p0`. -/
theorem w1p0EquivD1p0_def (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    w1p0EquivD1p0 p =
      ContinuousLinearEquiv.ofBijective (w1p0ToD1p0 p)
        (LinearMap.ker_eq_bot.mpr (w1p0ToD1p0_injective p))
        (LinearMap.range_eq_top.mpr (w1p0ToD1p0_surjective p)) := by
  rfl

/-- Action of `w1p0EquivD1p0` agrees with `w1p0ToD1p0`. -/
theorem w1p0EquivD1p0_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.W1p0 volume unitIntervalOpen p) :
    w1p0EquivD1p0 p u = w1p0ToD1p0 p u := by
  rfl

/-- Weak gradient of `(w1p0EquivD1p0 p).symm u` recovers `u` in `L^p(0, 1)`. -/
theorem gradient_w1p0EquivD1p0_symm {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    TauCeti.W1p.gradient ((w1p0EquivD1p0 p).symm u : TauCeti.W1p volume unitIntervalOpen p) =
      (u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) := by
  have h := congrArg (fun x : TauCeti.D1p0 volume unitIntervalOpen p ↦
    (x : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))))
    ((w1p0EquivD1p0 p).apply_symm_apply u)
  rwa [w1p0EquivD1p0_apply, coe_w1p0ToD1p0] at h

/-- Boundedness of the inverse isomorphism `(w1p0EquivD1p0 p).symm`:
`‖(w1p0EquivD1p0 p).symm u‖ ≤ 2 * ‖u‖`. -/
theorem norm_w1p0EquivD1p0_symm_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    ‖(w1p0EquivD1p0 p).symm u‖ ≤ 2 * ‖u‖ := by
  have h := norm_le_two_mul_norm_w1p0ToD1p0 ((w1p0EquivD1p0 p).symm u)
  rwa [← w1p0EquivD1p0_apply, (w1p0EquivD1p0 p).apply_symm_apply u] at h

/-- Energetic norm identity for `1 ≤ p < ∞`: `‖u‖ ^ p = ∫_0^1 |u'(s)|^p ds`. -/
theorem norm_rpow_eq_intervalIntegral_d1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    ‖u‖ ^ p.toReal =
      ∫ s in (0 : ℝ)..1,
        |(u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) s| ^ p.toReal := by
  have hp0 : p ≠ 0 := p_ne_zero_of_one_le
  have h := MeasureTheory.Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top
    (u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)))
  rw [Submodule.norm_coe] at h
  rw [← h, intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  simp [Real.norm_eq_abs]

/-- Energetic norm formula for `1 ≤ p < ∞`: `‖u‖ = (∫_0^1 |u'(s)|^p ds)^{1/p}`. -/
theorem norm_eq_intervalIntegral_rpow_d1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    ‖u‖ =
      (∫ s in (0 : ℝ)..1,
        |(u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) s| ^ p.toReal) ^
        (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos p_ne_zero_of_one_le hp_top
  rw [← norm_rpow_eq_intervalIntegral_d1p0 hp_top u, one_div,
    Real.rpow_rpow_inv (norm_nonneg u) hp_pos.ne']

/-- For `1 < p < ∞`, `D_0^{1,p}(0, 1)` is uniformly convex. -/
theorem uniformConvexSpace_d1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    UniformConvexSpace (TauCeti.D1p0 volume unitIntervalOpen p) :=
  TauCeti.D1p0.uniformConvexSpace hp hp_top

/-- For `1 < p < ∞`, `D_0^{1,p}(0, 1)` is reflexive. -/
theorem surjective_inclusionInDoubleDual_d1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (TauCeti.D1p0 volume unitIntervalOpen p)) :=
  TauCeti.D1p0.surjective_inclusionInDoubleDual hp hp_top

end PoincareAndEquiv

/-! ### Value map and continuous representative on `D_0^{1,p}(0, 1)` -/

section ValueAndRepresentative

local instance instIsFiniteMeasureUnitIntervalRep :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  isFiniteMeasure_unitIntervalOpen

/-- Canonical `L^p(0, 1)` value map on `D_0^{1,p}(0, 1)`. -/
def d1p0ValueL (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TauCeti.D1p0 volume unitIntervalOpen p →L[ℝ]
      Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  TauCeti.W1p0.valueL.comp (w1p0EquivD1p0 p).symm.toContinuousLinearMap

/-- Definitional formula for `d1p0ValueL`. -/
theorem d1p0ValueL_def (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    d1p0ValueL p =
      TauCeti.W1p0.valueL.comp (w1p0EquivD1p0 p).symm.toContinuousLinearMap := by
  rfl

/-- Evaluation formula for `d1p0ValueL` in terms of `TauCeti.W1p.value`. -/
theorem d1p0ValueL_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    d1p0ValueL p u =
      TauCeti.W1p.value ((w1p0EquivD1p0 p).symm u : TauCeti.W1p volume unitIntervalOpen p) := by
  exact TauCeti.W1p0.valueL_apply ((w1p0EquivD1p0 p).symm u)

/-- `d1p0ValueL` is injective: elements of `D_0^{1,p}(0, 1)` are determined by their `L^p`
values. -/
theorem d1p0ValueL_injective (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (d1p0ValueL p) := by
  intro u v huv
  simp only [d1p0ValueL_apply] at huv
  have hw : ((w1p0EquivD1p0 p).symm u : TauCeti.W1p volume unitIntervalOpen p) =
      ((w1p0EquivD1p0 p).symm v : TauCeti.W1p volume unitIntervalOpen p) :=
    TauCeti.W1p.ext_value huv
  exact (w1p0EquivD1p0 p).symm.injective (Subtype.ext hw)

/-- On embedded test functions, `d1p0ValueL` recovers `testFunctionLp`. -/
theorem d1p0ValueL_ofTestFunctionₗ {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (phi : 𝓓(unitIntervalOpen, ℝ)) :
    d1p0ValueL p (TauCeti.D1p0.ofTestFunctionₗ volume unitIntervalOpen p phi) =
      TauCeti.testFunctionLp p phi := by
  let w : TauCeti.W1p0 volume unitIntervalOpen p :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen p phi,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
  have hsymm : (w1p0EquivD1p0 p).symm
      (TauCeti.D1p0.ofTestFunctionₗ volume unitIntervalOpen p phi) = w := by
    apply (w1p0EquivD1p0 p).injective
    rw [(w1p0EquivD1p0 p).apply_symm_apply, w1p0EquivD1p0_apply]
    exact (w1p0ToD1p0_ofTestFunctionₗ phi).symm
  rw [d1p0ValueL_apply, hsymm]
  exact TauCeti.W1p.value_ofTestFunctionₗ phi

/-- Sharp `L^p` Poincaré bound on `D_0^{1,p}(0, 1)`: `‖d1p0ValueL p u‖ ≤ (1 / 2) * ‖u‖`. -/
theorem norm_d1p0ValueL_le_half_norm {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    ‖d1p0ValueL p u‖ ≤ (1 / 2 : ℝ) * ‖u‖ := by
  have h := norm_value_le_half_norm_gradient ((w1p0EquivD1p0 p).symm u)
  rwa [← d1p0ValueL_apply, gradient_w1p0EquivD1p0_symm, Submodule.norm_coe] at h

/-- `L^p` Poincaré bound on `D_0^{1,p}(0, 1)`: `‖d1p0ValueL p u‖ ≤ ‖u‖`. -/
theorem norm_d1p0ValueL_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    ‖d1p0ValueL p u‖ ≤ ‖u‖ := by
  have h := norm_d1p0ValueL_le_half_norm u
  linarith [norm_nonneg u]

/-- Continuous representative embedding `D_0^{1,p}(0, 1) →L[ℝ] C[0, 1]`. -/
def d1p0RepL (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TauCeti.D1p0 volume unitIntervalOpen p →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL zero_lt_one).comp
    ((TauCeti.w1p0Submodule volume unitIntervalOpen p).toSubmodule.subtypeL.comp
      (w1p0EquivD1p0 p).symm.toContinuousLinearMap)

/-- Definitional formula for `d1p0RepL`. -/
theorem d1p0RepL_def (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    d1p0RepL p =
      (TauCeti.W1p.intervalRepresentativeL zero_lt_one).comp
        ((TauCeti.w1p0Submodule volume unitIntervalOpen p).toSubmodule.subtypeL.comp
          (w1p0EquivD1p0 p).symm.toContinuousLinearMap) := by
  rfl

/-- Evaluation formula for `d1p0RepL` in terms of `TauCeti.W1p.intervalRepresentativeL`. -/
theorem d1p0RepL_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    d1p0RepL p u = TauCeti.W1p.intervalRepresentativeL zero_lt_one
      ((w1p0EquivD1p0 p).symm u : TauCeti.W1p volume unitIntervalOpen p) := by
  rfl

/-- Almost everywhere on `(0, 1)`, `d1p0ValueL p u` agrees with the continuous representative
`d1p0RepL p u`. -/
theorem d1p0ValueL_ae_eq_d1p0RepL {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    (d1p0ValueL p u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t ↦ d1p0RepL p u (Set.projIcc 0 1 zero_le_one t) := by
  rw [d1p0ValueL_apply, d1p0RepL_apply]
  exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
    ((w1p0EquivD1p0 p).symm u : TauCeti.W1p volume unitIntervalOpen p)

/-- Left-endpoint Dirichlet boundary condition: `(d1p0RepL p u) 0 = 0`. -/
theorem d1p0RepL_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    d1p0RepL p u 0 = 0 := by
  rw [d1p0RepL_apply]
  exact (intervalTrace_zero_of_w1p0 ((w1p0EquivD1p0 p).symm u)).1

/-- Right-endpoint Dirichlet boundary condition: `(d1p0RepL p u) 1 = 0`. -/
theorem d1p0RepL_one {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    d1p0RepL p u 1 = 0 := by
  rw [d1p0RepL_apply]
  exact (intervalTrace_zero_of_w1p0 ((w1p0EquivD1p0 p).symm u)).2

/-- Fundamental theorem of calculus on `[0, 1]` for `d1p0RepL`. -/
theorem integral_coe_eq_d1p0RepL_sub {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p) (s t : Set.Icc (0 : ℝ) 1) :
    ∫ r in s.1..t.1, (u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) r =
      d1p0RepL p u t - d1p0RepL p u s := by
  rw [d1p0RepL_apply, ← gradient_w1p0EquivD1p0_symm u]
  exact TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one
    ((w1p0EquivD1p0 p).symm u : TauCeti.W1p volume unitIntervalOpen p) s t

/-- Primitive representation of `d1p0RepL` from `0`. -/
theorem integral_coe_zero_eq_d1p0RepL {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p) (t : Set.Icc (0 : ℝ) 1) :
    ∫ r in (0 : ℝ)..t.1, (u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) r =
      d1p0RepL p u t := by
  have h := integral_coe_eq_d1p0RepL_sub u 0 t
  rw [d1p0RepL_zero, sub_zero] at h
  exact h

/-- Almost everywhere on `(0, 1)`, `d1p0RepL p u` has classical derivative equal to the
recorded gradient `u` in `L^p(0, 1)`. -/
theorem ae_hasDerivAt_d1p0RepL {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    ∀ᵐ t, t ∈ Set.uIoc (0 : ℝ) 1 →
      HasDerivAt (fun t ↦ d1p0RepL p u (Set.projIcc 0 1 zero_le_one t))
        ((u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t) t := by
  rw [d1p0RepL_apply, ← gradient_w1p0EquivD1p0_symm u]
  exact TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one
    ((w1p0EquivD1p0 p).symm u : TauCeti.W1p volume unitIntervalOpen p)

/-- On embedded test functions, `d1p0RepL` agrees pointwise with the test function on `[0, 1]`. -/
theorem d1p0RepL_ofTestFunctionₗ {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (phi : 𝓓(unitIntervalOpen, ℝ)) (t : Set.Icc (0 : ℝ) 1) :
    d1p0RepL p (TauCeti.D1p0.ofTestFunctionₗ volume unitIntervalOpen p phi) t = phi t.1 := by
  let w : TauCeti.W1p0 volume unitIntervalOpen p :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen p phi,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
  have hsymm : (w1p0EquivD1p0 p).symm
      (TauCeti.D1p0.ofTestFunctionₗ volume unitIntervalOpen p phi) = w := by
    apply (w1p0EquivD1p0 p).injective
    rw [(w1p0EquivD1p0 p).apply_symm_apply, w1p0EquivD1p0_apply]
    exact (w1p0ToD1p0_ofTestFunctionₗ phi).symm
  have hrep : d1p0RepL p (TauCeti.D1p0.ofTestFunctionₗ volume unitIntervalOpen p phi) =
      ⟨fun s : Set.Icc (0 : ℝ) 1 ↦ phi s.1,
        (phi.continuous.comp continuous_subtype_val)⟩ := by
    rw [d1p0RepL_apply, hsymm, TauCeti.W1p.intervalRepresentativeL_eq_iff]
    filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume)
      (Omega := unitIntervalOpen) (p := p) phi, ae_restrict_mem measurableSet_Ioo]
      with x hx hmem
    change (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen p phi) :
      ℝ → ℝ) x = phi (Set.projIcc 0 1 zero_le_one x).1
    rw [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hmem)]
    exact hx
  exact congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ f t) hrep

/-- Sharp pointwise supremum bound on `[0, 1]`: `|d1p0RepL p u t| ≤ (1 / 2) * ‖u‖`. -/
theorem abs_d1p0RepL_le_half_norm {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p) (t : Set.Icc (0 : ℝ) 1) :
    |d1p0RepL p u t| ≤ (1 / 2 : ℝ) * ‖u‖ := by
  have h := abs_intervalRepresentativeL_le_half_norm_gradient ((w1p0EquivD1p0 p).symm u) t
  rwa [← d1p0RepL_apply, gradient_w1p0EquivD1p0_symm, Submodule.norm_coe] at h

/-- Pointwise supremum bound on `[0, 1]`: `|d1p0RepL p u t| ≤ ‖u‖`. -/
theorem abs_d1p0RepL_le_norm {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p) (t : Set.Icc (0 : ℝ) 1) :
    |d1p0RepL p u t| ≤ ‖u‖ := by
  have h := abs_d1p0RepL_le_half_norm u t
  linarith [norm_nonneg u]

/-- Supremum-norm bound on `C[0, 1]`: `‖d1p0RepL p u‖ ≤ (1 / 2) * ‖u‖`. -/
theorem norm_d1p0RepL_le_half_norm {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    ‖d1p0RepL p u‖ ≤ (1 / 2 : ℝ) * ‖u‖ :=
  (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦
    (Real.norm_eq_abs _).trans_le (abs_d1p0RepL_le_half_norm u t)

/-- Supremum-norm bound on `C[0, 1]`: `‖d1p0RepL p u‖ ≤ ‖u‖`. -/
theorem norm_d1p0RepL_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    ‖d1p0RepL p u‖ ≤ ‖u‖ := by
  have h := norm_d1p0RepL_le_half_norm u
  linarith [norm_nonneg u]

/-- `d1p0RepL` is injective on `D_0^{1,p}(0, 1)`. -/
theorem d1p0RepL_injective (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (d1p0RepL p) := by
  intro u v huv
  rw [d1p0RepL_apply, d1p0RepL_apply] at huv
  have hrep := TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one huv
  exact (w1p0EquivD1p0 p).symm.injective (Subtype.ext hrep)

/-- `D_0^{1,p}(0, 1)` is nontrivial and admits an element with nonzero `L^p` value. -/
theorem exists_d1p0ValueL_ne_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ u : TauCeti.D1p0 volume unitIntervalOpen p, u ≠ 0 ∧ d1p0ValueL p u ≠ 0 := by
  obtain ⟨w, hw⟩ := TauCeti.W1p0.exists_value_ne_zero (mu := volume) (Omega := unitIntervalOpen)
    (p := p) nonempty_unitIntervalOpen
  refine ⟨w1p0EquivD1p0 p w, ?_, ?_⟩
  · intro h0
    have hw0 : w = 0 := (w1p0EquivD1p0 p).injective (h0.trans (map_zero _).symm)
    rw [hw0, Submodule.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero] at hw
    exact hw rfl
  · rw [d1p0ValueL_apply, (w1p0EquivD1p0 p).symm_apply_apply]
    exact hw

end ValueAndRepresentative

/-! ### Hölder equicontinuity and Arzelà–Ascoli compact embedding into `C[0, 1]` -/

section CompactEmbedding

local instance instIsFiniteMeasureUnitIntervalCompact :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  isFiniteMeasure_unitIntervalOpen

/-- Hölder equicontinuity estimate on `[0, 1]` for `1 ≤ p ≤ ∞`:
`|u(t) - u(s)| ≤ |t - s|^{1 - 1/p} * |u|_{1,p}` (with `1 / p.toReal = 0` when `p = ∞`). -/
theorem abs_d1p0RepL_sub_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p) (s t : Set.Icc (0 : ℝ) 1) :
    |d1p0RepL p u t - d1p0RepL p u s| ≤ |t.1 - s.1| ^ (1 - 1 / p.toReal) * ‖u‖ := by
  let a : ℝ := min s.1 t.1
  let b : ℝ := max s.1 t.1
  have hab : a ≤ b := min_le_max
  have ha0 : 0 ≤ a := le_min s.2.1 t.2.1
  have hb1 : b ≤ 1 := max_le s.2.2 t.2.2
  have hba : b - a = |t.1 - s.1| := by
    rcases le_total s.1 t.1 with hst | hts
    · simp [a, b, min_eq_left hst, max_eq_right hst, abs_of_nonneg (sub_nonneg.mpr hst)]
    · simp [a, b, min_eq_right hts, max_eq_left hts, abs_of_nonpos (sub_nonpos.mpr hts)]
  have hint_eq : |d1p0RepL p u t - d1p0RepL p u s| =
      |∫ r in a..b, (u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) r| := by
    rw [← integral_coe_eq_d1p0RepL_sub u s t]
    rcases le_total s.1 t.1 with hst | hts
    · simp [a, b, min_eq_left hst, max_eq_right hst]
    · simp only [a, b, min_eq_right hts, max_eq_left hts]
      rw [intervalIntegral.integral_symm, abs_neg]
  have hf_lp : MemLp (u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) p
      (volume.restrict (Set.Ioo a b)) := by
    refine (MeasureTheory.Lp.memLp _).mono_measure ?_
    exact Measure.restrict_mono (Set.Ioo_subset_Ioo ha0 hb1) le_rfl
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
    Real.isFiniteMeasure_restrict_Ioo a b
  have hholder := MeasureTheory.MemLp.integral_norm_le_mul_eLpNorm (Fact.out : 1 ≤ p) hf_lp
  have hvol : (volume.restrict (Set.Ioo a b) Set.univ ^ (1 - 1 / p.toReal)).toReal =
      (b - a) ^ (1 - 1 / p.toReal) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hel : (eLpNorm (u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) p
      (volume.restrict (Set.Ioo a b))).toReal ≤ ‖u‖ := by
    let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
    have hmono : eLpNorm (uLp : ℝ → ℝ) p (volume.restrict (Set.Ioo a b)) ≤
        eLpNorm (uLp : ℝ → ℝ) p (volume.restrict (unitIntervalOpen : Set ℝ)) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono (Set.Ioo_subset_Ioo ha0 hb1) le_rfl)
    have hlt : eLpNorm (uLp : ℝ → ℝ) p (volume.restrict (unitIntervalOpen : Set ℝ)) ≠ ∞ :=
      (MeasureTheory.Lp.eLpNorm_lt_top uLp).ne
    have hto := ENNReal.toReal_mono hlt hmono
    rw [← MeasureTheory.Lp.norm_def uLp, Submodule.norm_coe] at hto
    exact hto
  calc
    |d1p0RepL p u t - d1p0RepL p u s|
        = |∫ r in a..b, (u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) r| := hint_eq
    _ ≤ ∫ r in a..b, |(u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) r| :=
        intervalIntegral.abs_integral_le_integral_abs hab
    _ = ∫ r in Set.Ioo a b, ‖(u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) r‖ := by
        rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        simp [Real.norm_eq_abs]
    _ ≤ (volume.restrict (Set.Ioo a b) Set.univ ^ (1 - 1 / p.toReal)).toReal *
          (eLpNorm (u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) p
            (volume.restrict (Set.Ioo a b))).toReal := hholder
    _ ≤ (b - a) ^ (1 - 1 / p.toReal) * ‖u‖ := by
        rw [hvol]
        exact mul_le_mul_of_nonneg_left hel (Real.rpow_nonneg (sub_nonneg.mpr hab) _)
    _ = |t.1 - s.1| ^ (1 - 1 / p.toReal) * ‖u‖ := by rw [hba]

private lemma one_sub_inv_toReal_pos {p : ℝ≥0∞} (hp : 1 < p) :
    0 < 1 - 1 / p.toReal := by
  by_cases hp_top : p = ∞
  · subst hp_top
    norm_num
  · have hp1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
    have hinv : 1 / p.toReal < 1 := (div_lt_one (zero_lt_one.trans hp1)).mpr hp1
    linarith

/-- Arzelà–Ascoli compactness of the embedding `D_0^{1,p}(0, 1) →L[ℝ] C[0, 1]` for `1 < p`:
every bounded subset of `D_0^{1,p}(0, 1)` has compact closure in `C[0, 1]`. -/
theorem isCompact_closure_d1p0RepL_image {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    {S : Set (TauCeti.D1p0 volume unitIntervalOpen p)} (hS : Bornology.IsBounded S) :
    IsCompact (closure (d1p0RepL p '' S)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hS
  let R : ℝ := max C 0
  have hS_le : ∀ u ∈ S, ‖u‖ ≤ R := fun u hu ↦ (hC u hu).trans (le_max_left C 0)
  let e : C(Set.Icc (0 : ℝ) 1, ℝ) ≃ₗᵢ[ℝ] BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ :=
    ContinuousMap.linearIsometryBoundedOfCompact (Set.Icc (0 : ℝ) 1) ℝ ℝ
  let A : Set (BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ) := e '' (d1p0RepL p '' S)
  have h_in : ∀ (f : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ)
      (t : Set.Icc (0 : ℝ) 1), f ∈ A → f t ∈ Set.Icc (-R) R := by
    rintro f t ⟨g, ⟨u, hu, rfl⟩, rfl⟩
    have hgt : |d1p0RepL p u t| ≤ R := (abs_d1p0RepL_le_norm u t).trans (hS_le u hu)
    simpa [e, ContinuousMap.linearIsometryBoundedOfCompact_apply_apply] using abs_le.mp hgt
  have hθ : 0 < 1 - 1 / p.toReal := one_sub_inv_toReal_pos hp
  let b : ℝ → ℝ := fun δ ↦ δ ^ (1 - 1 / p.toReal) * R
  have hb_lim : Filter.Tendsto b (𝓝 0) (𝓝 0) := by
    have hpow : Continuous (fun δ : ℝ ↦ δ ^ (1 - 1 / p.toReal)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hθ.le
    have hcont : Continuous b := hpow.mul continuous_const
    have hb0 : b 0 = 0 := by
      dsimp only [b]
      rw [Real.zero_rpow hθ.ne', zero_mul]
    simpa only [hb0] using hcont.tendsto 0
  have h_equi : Equicontinuous (fun (f : A) (t : Set.Icc (0 : ℝ) 1) ↦
      (f : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ) t) := by
    refine Metric.equicontinuous_of_continuity_modulus b hb_lim _ fun t₁ t₂ f ↦ ?_
    obtain ⟨g, ⟨u, hu, rfl⟩, hgf⟩ := f.2
    have hft : ∀ t : Set.Icc (0 : ℝ) 1,
        (f : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ) t = d1p0RepL p u t := fun t ↦ by
      rw [← hgf]
      exact ContinuousMap.linearIsometryBoundedOfCompact_apply_apply (d1p0RepL p u) t
    rw [hft t₁, hft t₂, Real.dist_eq]
    have hsub := abs_d1p0RepL_sub_le u t₂ t₁
    have hdist : |t₁.1 - t₂.1| = dist t₁ t₂ := by
      simp [Subtype.dist_eq, Real.dist_eq]
    rw [hdist] at hsub
    exact hsub.trans (mul_le_mul_of_nonneg_left (hS_le u hu) (Real.rpow_nonneg dist_nonneg _))
  have hA_comp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc (-R) R) isCompact_Icc A h_in h_equi
  have he_inv : e.symm.toHomeomorph '' closure A = closure (d1p0RepL p '' S) := by
    rw [e.symm.toHomeomorph.image_closure]
    congr 1
    ext g
    simp only [A, Set.mem_image, LinearIsometryEquiv.coe_toHomeomorph]
    constructor
    · rintro ⟨f, ⟨g', hg', rfl⟩, rfl⟩
      simpa using hg'
    · intro hg
      exact ⟨e g, ⟨g, hg, rfl⟩, e.symm_apply_apply g⟩
  rw [← he_inv]
  exact hA_comp.image e.symm.continuous

/-- For `1 < p`, the continuous representative embedding
`d1p0RepL p : D_0^{1,p}(0, 1) →L[ℝ] C[0, 1]` is a compact linear operator,
under standard Lean axioms. -/
theorem isCompactOperator_d1p0RepL {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) :
    IsCompactOperator (d1p0RepL p) := by
  rw [isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image]
  exact ⟨Metric.closedBall 0 1, Metric.closedBall_mem_nhds 0 zero_lt_one,
    isCompact_closure_d1p0RepL_image hp Metric.isBounded_closedBall⟩

end CompactEmbedding

/-! ### First eigenvalue `λ_p` and optimal Sobolev constant `c_p = λ_p^{-1/p}` -/

section SobolevConstant

local instance instIsFiniteMeasureUnitIntervalSobolev :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  isFiniteMeasure_unitIntervalOpen

/-- First eigenvalue `λ_p` of the one-dimensional Dirichlet `p`-Laplacian on `(0, 1)`:
`λ_p = inf_{u ∈ D_0^{1,p}(0, 1) \ {0}} |u|_{1,p}^p / |u|_p^p`. -/
def sobolevEigenvalue (p : ℝ≥0∞) [Fact (1 ≤ p)] : ℝ :=
  sInf {q : ℝ | ∃ u : TauCeti.D1p0 volume unitIntervalOpen p,
    u ≠ 0 ∧ q = ‖u‖ ^ p.toReal / ‖d1p0ValueL p u‖ ^ p.toReal}

/-- Definitional formula for `sobolevEigenvalue`. -/
theorem sobolevEigenvalue_def (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    sobolevEigenvalue p =
      sInf {q : ℝ | ∃ u : TauCeti.D1p0 volume unitIntervalOpen p,
        u ≠ 0 ∧ q = ‖u‖ ^ p.toReal / ‖d1p0ValueL p u‖ ^ p.toReal} := by
  rfl

private lemma sobolevRatio_nonempty (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    {q : ℝ | ∃ u : TauCeti.D1p0 volume unitIntervalOpen p,
      u ≠ 0 ∧ q = ‖u‖ ^ p.toReal / ‖d1p0ValueL p u‖ ^ p.toReal}.Nonempty := by
  obtain ⟨u, hu, _⟩ := exists_d1p0ValueL_ne_zero p
  exact ⟨‖u‖ ^ p.toReal / ‖d1p0ValueL p u‖ ^ p.toReal, u, hu, rfl⟩

/-- Sharp lower bound `2^p ≤ λ_p` (from `|u|_p ≤ (1 / 2) * |u|_{1,p}`) for `1 ≤ p < ∞`. -/
theorem two_rpow_le_sobolevEigenvalue {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    (2 : ℝ) ^ p.toReal ≤ sobolevEigenvalue p := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos p_ne_zero_of_one_le hp_top
  refine le_csInf (sobolevRatio_nonempty p) ?_
  rintro q ⟨u, hu, rfl⟩
  have hval_ne : d1p0ValueL p u ≠ 0 := fun h0 ↦
    hu ((d1p0ValueL_injective p) (h0.trans (map_zero _).symm))
  have hval_pos : 0 < ‖d1p0ValueL p u‖ := norm_pos_iff.mpr hval_ne
  have hval_rpow_pos : 0 < ‖d1p0ValueL p u‖ ^ p.toReal := Real.rpow_pos_of_pos hval_pos _
  have hhalf : 2 * ‖d1p0ValueL p u‖ ≤ ‖u‖ := by
    have h := norm_d1p0ValueL_le_half_norm u
    linarith
  have hrpow : (2 * ‖d1p0ValueL p u‖) ^ p.toReal ≤ ‖u‖ ^ p.toReal :=
    Real.rpow_le_rpow (by positivity) hhalf hp_pos.le
  rw [Real.mul_rpow (by norm_num) hval_pos.le] at hrpow
  exact (le_div_iff₀ hval_rpow_pos).mpr hrpow

/-- For `1 ≤ p < ∞`, `1 ≤ sobolevEigenvalue p`. -/
theorem one_le_sobolevEigenvalue {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    1 ≤ sobolevEigenvalue p := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos p_ne_zero_of_one_le hp_top
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ p.toReal := Real.one_le_rpow (by norm_num) hp_pos.le
  exact h1.trans (two_rpow_le_sobolevEigenvalue hp_top)

/-- For `1 ≤ p < ∞`, `0 < sobolevEigenvalue p`. -/
theorem sobolevEigenvalue_pos {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    0 < sobolevEigenvalue p :=
  lt_of_lt_of_le zero_lt_one (one_le_sobolevEigenvalue hp_top)

/-- Optimal Sobolev constant `c_p = λ_p^{-1/p}` for `W_0^{1,p}(0, 1) ↪ L^p(0, 1)`. -/
def sobolevConst (p : ℝ≥0∞) [Fact (1 ≤ p)] : ℝ :=
  (sobolevEigenvalue p) ^ (-(1 / p.toReal))

/-- Definitional formula for `sobolevConst`. -/
theorem sobolevConst_def (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    sobolevConst p = (sobolevEigenvalue p) ^ (-(1 / p.toReal)) := by
  rfl

/-- For `1 ≤ p < ∞`, `0 < sobolevConst p`. -/
theorem sobolevConst_pos {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    0 < sobolevConst p :=
  Real.rpow_pos_of_pos (sobolevEigenvalue_pos hp_top) _

/-- For `1 ≤ p < ∞`, `sobolevConst p ≤ 1 / 2`. -/
theorem sobolevConst_le_half {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    sobolevConst p ≤ 1 / 2 := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos p_ne_zero_of_one_le hp_top
  have hexp_neg : -(1 / p.toReal) ≤ 0 := by
    rw [neg_nonpos]
    positivity
  have h2_pos : 0 < (2 : ℝ) ^ p.toReal := by positivity
  have hmono := Real.rpow_le_rpow_of_nonpos h2_pos (two_rpow_le_sobolevEigenvalue hp_top) hexp_neg
  have h2_eval : ((2 : ℝ) ^ p.toReal) ^ (-(1 / p.toReal)) = 1 / 2 := by
    rw [Real.rpow_neg (by positivity), one_div, Real.rpow_rpow_inv (by norm_num) hp_pos.ne']
    norm_num
  rw [sobolevConst_def]
  exact hmono.trans_eq h2_eval

/-- For `1 ≤ p < ∞`, `sobolevConst p ≤ 1`. -/
theorem sobolevConst_le_one {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    sobolevConst p ≤ 1 :=
  (sobolevConst_le_half hp_top).trans (by norm_num)

/-- Identity `(sobolevConst p) ^ p.toReal = (sobolevEigenvalue p)⁻¹`. -/
theorem sobolevConst_rpow_eq_inv_sobolevEigenvalue {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) :
    sobolevConst p ^ p.toReal = (sobolevEigenvalue p)⁻¹ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos p_ne_zero_of_one_le hp_top
  have hlam : 0 ≤ sobolevEigenvalue p := (sobolevEigenvalue_pos hp_top).le
  rw [sobolevConst_def, ← Real.rpow_mul hlam, neg_mul, one_div, inv_mul_cancel₀ hp_pos.ne',
    Real.rpow_neg_one]

/-- Identity `sobolevEigenvalue p = (sobolevConst p) ^ (-p.toReal)`. -/
theorem sobolevEigenvalue_eq_rpow_neg_sobolevConst {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) :
    sobolevEigenvalue p = sobolevConst p ^ (-p.toReal) := by
  have hcp := sobolevConst_pos hp_top
  rw [Real.rpow_neg hcp.le, sobolevConst_rpow_eq_inv_sobolevEigenvalue hp_top, inv_inv]

/-- Optimal 1D `L^p` Sobolev inequality: `‖d1p0ValueL p u‖ ≤ sobolevConst p * ‖u‖`
for all `u ∈ D_0^{1,p}(0, 1)` (`1 ≤ p < ∞`), under standard Lean axioms. -/
theorem norm_d1p0ValueL_le_sobolevConst_mul_norm {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    ‖d1p0ValueL p u‖ ≤ sobolevConst p * ‖u‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos p_ne_zero_of_one_le hp_top
    have hlam_pos : 0 < sobolevEigenvalue p := sobolevEigenvalue_pos hp_top
    have hval_ne : d1p0ValueL p u ≠ 0 := fun h0 ↦
      hu ((d1p0ValueL_injective p) (h0.trans (map_zero _).symm))
    have hval_pos : 0 < ‖d1p0ValueL p u‖ := norm_pos_iff.mpr hval_ne
    have hval_rpow_pos : 0 < ‖d1p0ValueL p u‖ ^ p.toReal := Real.rpow_pos_of_pos hval_pos _
    have hbdd : BddBelow {q : ℝ | ∃ v : TauCeti.D1p0 volume unitIntervalOpen p,
        v ≠ 0 ∧ q = ‖v‖ ^ p.toReal / ‖d1p0ValueL p v‖ ^ p.toReal} :=
      ⟨0, by rintro _ ⟨v, _, rfl⟩; positivity⟩
    have hle : sobolevEigenvalue p ≤ ‖u‖ ^ p.toReal / ‖d1p0ValueL p u‖ ^ p.toReal :=
      csInf_le hbdd ⟨u, hu, rfl⟩
    have hmul : sobolevEigenvalue p * ‖d1p0ValueL p u‖ ^ p.toReal ≤ ‖u‖ ^ p.toReal :=
      (le_div_iff₀ hval_rpow_pos).mp hle
    have hdiv : ‖d1p0ValueL p u‖ ^ p.toReal ≤ (sobolevEigenvalue p)⁻¹ * ‖u‖ ^ p.toReal := by
      rw [inv_mul_eq_div, le_div_iff₀ hlam_pos]
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hdiv (by positivity : 0 ≤ 1 / p.toReal)
    have hlhs : (‖d1p0ValueL p u‖ ^ p.toReal) ^ (1 / p.toReal) = ‖d1p0ValueL p u‖ := by
      rw [one_div, Real.rpow_rpow_inv hval_pos.le hp_pos.ne']
    have hrhs : ((sobolevEigenvalue p)⁻¹ * ‖u‖ ^ p.toReal) ^ (1 / p.toReal) =
        sobolevConst p * ‖u‖ := by
      rw [Real.mul_rpow (inv_nonneg.mpr hlam_pos.le) (by positivity),
        Real.inv_rpow hlam_pos.le, ← Real.rpow_neg hlam_pos.le, ← sobolevConst_def,
        one_div, Real.rpow_rpow_inv (norm_nonneg u) hp_pos.ne']
    rwa [hlhs, hrhs] at hpow

/-- Sharpness (optimality) of `sobolevConst p`: `c_p` is the smallest constant `C ≥ 0` such that
`‖d1p0ValueL p u‖ ≤ C * ‖u‖` holds for all `u ∈ D_0^{1,p}(0, 1)`. -/
theorem sobolevConst_le_of_forall {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : TauCeti.D1p0 volume unitIntervalOpen p, ‖d1p0ValueL p u‖ ≤ C * ‖u‖) :
    sobolevConst p ≤ C := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos p_ne_zero_of_one_le hp_top
  obtain ⟨u₀, _, hu₀_val⟩ := exists_d1p0ValueL_ne_zero p
  have hC_pos : 0 < C := by
    have h0 := h u₀
    have hval0 : 0 < ‖d1p0ValueL p u₀‖ := norm_pos_iff.mpr hu₀_val
    rcases eq_or_lt_of_le hC with rfl | hpos
    · linarith
    · exact hpos
  have hlam_lower : C ^ (-p.toReal) ≤ sobolevEigenvalue p := by
    refine le_csInf (sobolevRatio_nonempty p) ?_
    rintro q ⟨u, hu, rfl⟩
    have hval_ne : d1p0ValueL p u ≠ 0 := fun h0 ↦
      hu ((d1p0ValueL_injective p) (h0.trans (map_zero _).symm))
    have hval_pos : 0 < ‖d1p0ValueL p u‖ := norm_pos_iff.mpr hval_ne
    have hC_rpow_pos : 0 < C ^ p.toReal := Real.rpow_pos_of_pos hC_pos _
    have hval_rpow_pos : 0 < ‖d1p0ValueL p u‖ ^ p.toReal := Real.rpow_pos_of_pos hval_pos _
    have hrpow : ‖d1p0ValueL p u‖ ^ p.toReal ≤ (C * ‖u‖) ^ p.toReal :=
      Real.rpow_le_rpow hval_pos.le (h u) hp_pos.le
    rw [Real.mul_rpow hC (norm_nonneg u), mul_comm] at hrpow
    rw [Real.rpow_neg hC_pos.le, inv_eq_one_div, div_le_div_iff₀ hC_rpow_pos hval_rpow_pos,
      one_mul]
    exact hrpow
  have hexp_neg : -(1 / p.toReal) ≤ 0 := by
    rw [neg_nonpos]
    positivity
  have hCp_pos : 0 < C ^ (-p.toReal) := Real.rpow_pos_of_pos hC_pos _
  have hmono := Real.rpow_le_rpow_of_nonpos hCp_pos hlam_lower hexp_neg
  have hC_back : (C ^ (-p.toReal)) ^ (-(1 / p.toReal)) = C := by
    rw [← Real.rpow_mul hC_pos.le]
    have hexp : (-p.toReal) * (-(1 / p.toReal)) = 1 := by
      field_simp [hp_pos.ne']
    rw [hexp, Real.rpow_one]
  rwa [← sobolevConst_def, hC_back] at hmono

end SobolevConstant

/-! ### Continuous dual embeddings `L^q(0, 1) →L (D_0^{1,p})^*` and `C[0, 1] →L (D_0^{1,p})^*` -/

section DualEmbeddings

local instance instIsFiniteMeasureUnitIntervalDual :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  isFiniteMeasure_unitIntervalOpen

private lemma integrable_lp_mul_d1p0RepL {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (w : Lp ℝ q (volume.restrict (unitIntervalOpen : Set ℝ)))
    (v : TauCeti.D1p0 volume unitIntervalOpen p) :
    Integrable (fun t ↦ w t * d1p0RepL p v (Set.projIcc 0 1 zero_le_one t))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hw_int : Integrable (fun t ↦ w t) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (MeasureTheory.Lp.memLp w).integrable Fact.out
  have hcont : AEStronglyMeasurable
      (fun t ↦ d1p0RepL p v (Set.projIcc 0 1 zero_le_one t))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ((d1p0RepL p v).continuous.comp continuous_projIcc).aestronglyMeasurable
  have hbdd : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      ‖d1p0RepL p v (Set.projIcc 0 1 zero_le_one t)‖ ≤ ‖v‖ :=
    Filter.Eventually.of_forall fun t ↦
      (Real.norm_eq_abs _).trans_le (abs_d1p0RepL_le_norm v (Set.projIcc 0 1 zero_le_one t))
  simpa [mul_comm] using hw_int.bdd_mul hcont hbdd

private lemma abs_integral_lp_mul_d1p0RepL_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (w : Lp ℝ q (volume.restrict (unitIntervalOpen : Set ℝ)))
    (v : TauCeti.D1p0 volume unitIntervalOpen p) :
    ‖∫ t in Set.Ioo (0 : ℝ) 1,
        w t * d1p0RepL p v (Set.projIcc 0 1 zero_le_one t)‖ ≤ ‖w‖ * ‖v‖ := by
  have hint_w : Integrable (fun t ↦ ‖w t‖) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ((MeasureTheory.Lp.memLp w).integrable Fact.out).norm
  have hw_lp : ∫ t in Set.Ioo (0 : ℝ) 1, ‖w t‖ ≤ ‖w‖ := by
    have h := MeasureTheory.Lp.integral_norm_le_mul_norm w
    simp only [Measure.restrict_apply_univ, coe_unitIntervalOpen, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one, ENNReal.one_rpow, ENNReal.toReal_one, one_mul] at h
    exact h
  calc
    ‖∫ t in Set.Ioo (0 : ℝ) 1,
        w t * d1p0RepL p v (Set.projIcc 0 1 zero_le_one t)‖
        ≤ ∫ t in Set.Ioo (0 : ℝ) 1,
            ‖w t * d1p0RepL p v (Set.projIcc 0 1 zero_le_one t)‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioo (0 : ℝ) 1, ‖w t‖ * ‖v‖ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hint_w.mul_const ‖v‖) (Filter.Eventually.of_forall fun t ↦ ?_)
          dsimp only
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            ((Real.norm_eq_abs _).trans_le
              (abs_d1p0RepL_le_norm v (Set.projIcc 0 1 zero_le_one t)))
            (norm_nonneg _)
    _ = (∫ t in Set.Ioo (0 : ℝ) 1, ‖w t‖) * ‖v‖ := integral_mul_const ‖v‖ _
    _ ≤ ‖w‖ * ‖v‖ := mul_le_mul_of_nonneg_right hw_lp (norm_nonneg v)

private def lpPairingCLM {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (w : Lp ℝ q (volume.restrict (unitIntervalOpen : Set ℝ))) :
    StrongDual ℝ (TauCeti.D1p0 volume unitIntervalOpen p) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ∫ t in Set.Ioo (0 : ℝ) 1, w t * d1p0RepL p v (Set.projIcc 0 1 zero_le_one t)
      map_add' := fun v₁ v₂ ↦ by
        have h1 := integrable_lp_mul_d1p0RepL w v₁
        have h2 := integrable_lp_mul_d1p0RepL w v₂
        simp_rw [map_add, ContinuousMap.add_apply, mul_add]
        exact integral_add h1 h2
      map_smul' := fun c v ↦ by
        simp_rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm (w _),
          RingHom.id_apply]
        exact integral_const_mul c _ }
    ‖w‖ (abs_integral_lp_mul_d1p0RepL_le w)

private lemma lpPairingCLM_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (w : Lp ℝ q (volume.restrict (unitIntervalOpen : Set ℝ)))
    (v : TauCeti.D1p0 volume unitIntervalOpen p) :
    lpPairingCLM w v =
      ∫ t in Set.Ioo (0 : ℝ) 1, w t * d1p0RepL p v (Set.projIcc 0 1 zero_le_one t) :=
  rfl

private lemma norm_lpPairingCLM_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (w : Lp ℝ q (volume.restrict (unitIntervalOpen : Set ℝ))) :
    ‖lpPairingCLM (p := p) w‖ ≤ ‖w‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg w) _

/-- Continuous embedding `L^q(0, 1) →L[ℝ] StrongDual ℝ (D_0^{1,p}(0, 1))` (`1 ≤ p, q ≤ ∞`)
representing `w ∈ L^q(0, 1)` by `v ↦ ∫_0^1 w(t) v(t) dt`. -/
def lpToDualD1p0 (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    Lp ℝ q (volume.restrict (unitIntervalOpen : Set ℝ)) →L[ℝ]
      StrongDual ℝ (TauCeti.D1p0 volume unitIntervalOpen p) :=
  LinearMap.mkContinuous
    { toFun := lpPairingCLM
      map_add' := fun w₁ w₂ ↦ by
        ext v
        have h1 := integrable_lp_mul_d1p0RepL w₁ v
        have h2 := integrable_lp_mul_d1p0RepL w₂ v
        have hadd : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
            (w₁ + w₂) t * d1p0RepL p v (Set.projIcc 0 1 zero_le_one t) =
              w₁ t * d1p0RepL p v (Set.projIcc 0 1 zero_le_one t) +
                w₂ t * d1p0RepL p v (Set.projIcc 0 1 zero_le_one t) := by
          filter_upwards [MeasureTheory.Lp.coeFn_add w₁ w₂] with t ht
          rw [ht, Pi.add_apply, add_mul]
        simp only [FunLike.coe_add, Pi.add_apply, lpPairingCLM_apply]
        rw [integral_congr_ae hadd, integral_add h1 h2]
      map_smul' := fun c w ↦ by
        ext v
        have hsmul : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
            (c • w) t * d1p0RepL p v (Set.projIcc 0 1 zero_le_one t) =
              c * (w t * d1p0RepL p v (Set.projIcc 0 1 zero_le_one t)) := by
          filter_upwards [MeasureTheory.Lp.coeFn_smul c w] with t ht
          rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc]
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, lpPairingCLM_apply]
        rw [integral_congr_ae hsmul, integral_const_mul] }
    1 (fun w ↦ (norm_lpPairingCLM_le w).trans_eq (one_mul ‖w‖).symm)

/-- Definitional evaluation formula for `lpToDualD1p0`. -/
theorem lpToDualD1p0_def (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (w : Lp ℝ q (volume.restrict (unitIntervalOpen : Set ℝ))) :
    (lpToDualD1p0 p q w : TauCeti.D1p0 volume unitIntervalOpen p → ℝ) = fun v ↦
      ∫ t in Set.Ioo (0 : ℝ) 1, w t * d1p0RepL p v (Set.projIcc 0 1 zero_le_one t) := by
  rfl

/-- Evaluation formula for `lpToDualD1p0`. -/
theorem lpToDualD1p0_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (w : Lp ℝ q (volume.restrict (unitIntervalOpen : Set ℝ)))
    (v : TauCeti.D1p0 volume unitIntervalOpen p) :
    lpToDualD1p0 p q w v =
      ∫ t in Set.Ioo (0 : ℝ) 1, w t * d1p0RepL p v (Set.projIcc 0 1 zero_le_one t) := by
  rfl

/-- Evaluation of `lpToDualD1p0` using `d1p0ValueL`. -/
theorem lpToDualD1p0_apply_eq_integral_d1p0ValueL {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (w : Lp ℝ q (volume.restrict (unitIntervalOpen : Set ℝ)))
    (v : TauCeti.D1p0 volume unitIntervalOpen p) :
    lpToDualD1p0 p q w v =
      ∫ t in Set.Ioo (0 : ℝ) 1, w t * d1p0ValueL p v t := by
  rw [lpToDualD1p0_apply]
  refine integral_congr_ae ?_
  filter_upwards [d1p0ValueL_ae_eq_d1p0RepL v] with t ht
  rw [ht]

/-- Evaluation of `lpToDualD1p0` as an interval integral on `[0, 1]`. -/
theorem lpToDualD1p0_apply_eq_intervalIntegral {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (w : Lp ℝ q (volume.restrict (unitIntervalOpen : Set ℝ)))
    (v : TauCeti.D1p0 volume unitIntervalOpen p) :
    lpToDualD1p0 p q w v =
      ∫ t in (0 : ℝ)..1, w t * d1p0RepL p v (Set.projIcc 0 1 zero_le_one t) := by
  rw [lpToDualD1p0_apply, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Operator-norm bound `‖lpToDualD1p0 p q w‖ ≤ ‖w‖`. -/
theorem norm_lpToDualD1p0_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (w : Lp ℝ q (volume.restrict (unitIntervalOpen : Set ℝ))) :
    ‖lpToDualD1p0 p q w‖ ≤ ‖w‖ :=
  norm_lpPairingCLM_le w

private lemma integrable_cIcc_mul_d1p0RepL {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (v : TauCeti.D1p0 volume unitIntervalOpen p) :
    Integrable (fun t ↦ g (Set.projIcc 0 1 zero_le_one t) *
        d1p0RepL p v (Set.projIcc 0 1 zero_le_one t))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hcont : Continuous (fun t ↦ g (Set.projIcc 0 1 zero_le_one t) *
      d1p0RepL p v (Set.projIcc 0 1 zero_le_one t)) :=
    (g.continuous.comp continuous_projIcc).mul ((d1p0RepL p v).continuous.comp continuous_projIcc)
  exact (hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self

private lemma abs_integral_cIcc_mul_d1p0RepL_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (v : TauCeti.D1p0 volume unitIntervalOpen p) :
    ‖∫ t in Set.Ioo (0 : ℝ) 1, g (Set.projIcc 0 1 zero_le_one t) *
        d1p0RepL p v (Set.projIcc 0 1 zero_le_one t)‖ ≤ ‖g‖ * ‖v‖ := by
  calc
    ‖∫ t in Set.Ioo (0 : ℝ) 1, g (Set.projIcc 0 1 zero_le_one t) *
        d1p0RepL p v (Set.projIcc 0 1 zero_le_one t)‖
        ≤ ∫ t in Set.Ioo (0 : ℝ) 1, ‖g (Set.projIcc 0 1 zero_le_one t) *
            d1p0RepL p v (Set.projIcc 0 1 zero_le_one t)‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Set.Ioo (0 : ℝ) 1, ‖g‖ * ‖v‖ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun t ↦ ?_)
          dsimp only
          rw [norm_mul]
          exact mul_le_mul (g.norm_coe_le_norm _)
            ((Real.norm_eq_abs _).trans_le
              (abs_d1p0RepL_le_norm v (Set.projIcc 0 1 zero_le_one t)))
            (norm_nonneg _) (norm_nonneg g)
    _ = ‖g‖ * ‖v‖ := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo]
          simp

private def cIccPairingCLM {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    StrongDual ℝ (TauCeti.D1p0 volume unitIntervalOpen p) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
        g (Set.projIcc 0 1 zero_le_one t) * d1p0RepL p v (Set.projIcc 0 1 zero_le_one t)
      map_add' := fun v₁ v₂ ↦ by
        have h1 := integrable_cIcc_mul_d1p0RepL g v₁
        have h2 := integrable_cIcc_mul_d1p0RepL g v₂
        simp_rw [map_add, ContinuousMap.add_apply, mul_add]
        exact integral_add h1 h2
      map_smul' := fun c v ↦ by
        simp_rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm (g _),
          RingHom.id_apply]
        exact integral_const_mul c _ }
    ‖g‖ (abs_integral_cIcc_mul_d1p0RepL_le g)

private lemma cIccPairingCLM_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (v : TauCeti.D1p0 volume unitIntervalOpen p) :
    cIccPairingCLM g v = ∫ t in Set.Ioo (0 : ℝ) 1,
      g (Set.projIcc 0 1 zero_le_one t) * d1p0RepL p v (Set.projIcc 0 1 zero_le_one t) :=
  rfl

private lemma norm_cIccPairingCLM_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ‖cIccPairingCLM (p := p) g‖ ≤ ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg g) _

/-- Continuous embedding `C[0, 1] →L[ℝ] StrongDual ℝ (D_0^{1,p}(0, 1))` representing `g ∈ C[0, 1]`
by `v ↦ ∫_0^1 g(t) v(t) dt`. -/
def cIccToDualD1p0 (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ]
      StrongDual ℝ (TauCeti.D1p0 volume unitIntervalOpen p) :=
  LinearMap.mkContinuous
    { toFun := cIccPairingCLM
      map_add' := fun g₁ g₂ ↦ by
        ext v
        have h1 := integrable_cIcc_mul_d1p0RepL g₁ v
        have h2 := integrable_cIcc_mul_d1p0RepL g₂ v
        simp only [FunLike.coe_add, Pi.add_apply, cIccPairingCLM_apply,
          ContinuousMap.add_apply, add_mul]
        exact integral_add h1 h2
      map_smul' := fun c g ↦ by
        ext v
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, cIccPairingCLM_apply, ContinuousMap.smul_apply, mul_assoc]
        exact integral_const_mul c _ }
    1 (fun g ↦ (norm_cIccPairingCLM_le g).trans_eq (one_mul ‖g‖).symm)

/-- Definitional evaluation formula for `cIccToDualD1p0`. -/
theorem cIccToDualD1p0_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    (cIccToDualD1p0 p g : TauCeti.D1p0 volume unitIntervalOpen p → ℝ) = fun v ↦
      ∫ t in Set.Ioo (0 : ℝ) 1,
        g (Set.projIcc 0 1 zero_le_one t) * d1p0RepL p v (Set.projIcc 0 1 zero_le_one t) := by
  rfl

/-- Evaluation formula for `cIccToDualD1p0`. -/
theorem cIccToDualD1p0_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (v : TauCeti.D1p0 volume unitIntervalOpen p) :
    cIccToDualD1p0 p g v = ∫ t in Set.Ioo (0 : ℝ) 1,
      g (Set.projIcc 0 1 zero_le_one t) * d1p0RepL p v (Set.projIcc 0 1 zero_le_one t) := by
  rfl

/-- Evaluation of `cIccToDualD1p0` using `d1p0ValueL`. -/
theorem cIccToDualD1p0_apply_eq_integral_d1p0ValueL {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (v : TauCeti.D1p0 volume unitIntervalOpen p) :
    cIccToDualD1p0 p g v =
      ∫ t in Set.Ioo (0 : ℝ) 1, g (Set.projIcc 0 1 zero_le_one t) * d1p0ValueL p v t := by
  rw [cIccToDualD1p0_apply]
  refine integral_congr_ae ?_
  filter_upwards [d1p0ValueL_ae_eq_d1p0RepL v] with t ht
  rw [ht]

/-- Interval-integral evaluation formula for `cIccToDualD1p0`:
`cIccToDualD1p0 p g v = ∫_0^1 g(t) v(t) dt`. -/
theorem cIccToDualD1p0_apply_eq_intervalIntegral {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (v : TauCeti.D1p0 volume unitIntervalOpen p) :
    cIccToDualD1p0 p g v = ∫ t in (0 : ℝ)..1,
      g (Set.projIcc 0 1 zero_le_one t) * d1p0RepL p v (Set.projIcc 0 1 zero_le_one t) := by
  rw [cIccToDualD1p0_apply, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Operator-norm bound `‖cIccToDualD1p0 p g‖ ≤ ‖g‖`. -/
theorem norm_cIccToDualD1p0_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ‖cIccToDualD1p0 p g‖ ≤ ‖g‖ :=
  norm_cIccPairingCLM_le g

/-- Refined operator-norm bound `‖cIccToDualD1p0 p g‖ ≤ sobolevConst p * ‖g‖` for `1 ≤ p < ∞`. -/
theorem norm_cIccToDualD1p0_le_sobolevConst {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ‖cIccToDualD1p0 p g‖ ≤ sobolevConst p * ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (sobolevConst_pos hp_top).le (norm_nonneg g)) fun v ↦ ?_
  rw [cIccToDualD1p0_apply_eq_integral_d1p0ValueL]
  have hint_val : Integrable (fun t ↦ ‖d1p0ValueL p v t‖)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ((MeasureTheory.Lp.memLp (d1p0ValueL p v)).integrable Fact.out).norm
  have hval_lp : ∫ t in Set.Ioo (0 : ℝ) 1, ‖d1p0ValueL p v t‖ ≤ ‖d1p0ValueL p v‖ := by
    have h := MeasureTheory.Lp.integral_norm_le_mul_norm (d1p0ValueL p v)
    simp only [Measure.restrict_apply_univ, coe_unitIntervalOpen, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one, ENNReal.one_rpow, ENNReal.toReal_one, one_mul] at h
    exact h
  calc
    ‖∫ t in Set.Ioo (0 : ℝ) 1, g (Set.projIcc 0 1 zero_le_one t) * d1p0ValueL p v t‖
        ≤ ∫ t in Set.Ioo (0 : ℝ) 1,
            ‖g (Set.projIcc 0 1 zero_le_one t) * d1p0ValueL p v t‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioo (0 : ℝ) 1, ‖g‖ * ‖d1p0ValueL p v t‖ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hint_val.const_mul ‖g‖) (Filter.Eventually.of_forall fun t ↦ ?_)
          dsimp only
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm _) (norm_nonneg _)
    _ = ‖g‖ * ∫ t in Set.Ioo (0 : ℝ) 1, ‖d1p0ValueL p v t‖ := integral_const_mul ‖g‖ _
    _ ≤ ‖g‖ * ‖d1p0ValueL p v‖ := mul_le_mul_of_nonneg_left hval_lp (norm_nonneg g)
    _ ≤ ‖g‖ * (sobolevConst p * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_d1p0ValueL_le_sobolevConst_mul_norm hp_top v)
          (norm_nonneg g)
    _ = sobolevConst p * ‖g‖ * ‖v‖ := by ring

end DualEmbeddings

/-! ### Non-vacuity witness -/

section NonVacuity

/-- Joint non-vacuity witness at `p = 2`: exhibits uniform convexity, reflexivity, compact
embedding `IsCompactOperator (d1p0RepL 2)`, positive optimal Sobolev constant
`0 < sobolevConst 2 ≤ 1 / 2`, a nonzero element `u ∈ D_0^{1,2}(0, 1)`, and evaluation of
`cIccToDualD1p0`. -/
theorem nonvacuity_oneDimSobolev :
    UniformConvexSpace (TauCeti.D1p0 volume unitIntervalOpen 2) ∧
      Function.Surjective
        (NormedSpace.inclusionInDoubleDual ℝ (TauCeti.D1p0 volume unitIntervalOpen 2)) ∧
      IsCompactOperator (d1p0RepL 2) ∧
      0 < sobolevConst 2 ∧ sobolevConst 2 ≤ 1 / 2 ∧
      ∃ u : TauCeti.D1p0 volume unitIntervalOpen 2,
        u ≠ 0 ∧ d1p0ValueL 2 u ≠ 0 ∧
          cIccToDualD1p0 2 (ContinuousMap.const (Set.Icc (0 : ℝ) 1) 1) u =
            ∫ t in (0 : ℝ)..1, d1p0RepL 2 u (Set.projIcc 0 1 zero_le_one t) := by
  have h12 : (1 : ℝ≥0∞) < 2 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  obtain ⟨u, hu, hval⟩ := exists_d1p0ValueL_ne_zero 2
  refine ⟨uniformConvexSpace_d1p0 h12 h2top, surjective_inclusionInDoubleDual_d1p0 h12 h2top,
    isCompactOperator_d1p0RepL h12, sobolevConst_pos h2top, sobolevConst_le_half h2top,
    u, hu, hval, ?_⟩
  rw [cIccToDualD1p0_apply_eq_intervalIntegral]
  simp

end NonVacuity

end Papers.arxiv_2505_08678
