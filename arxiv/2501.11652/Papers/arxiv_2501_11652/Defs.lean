module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alberto Cabada and Paula Cambeses-Franco, "Reflection equation with piecewise constant
   arguments", arXiv:2501.11652 (v2), https://arxiv.org/abs/2501.11652. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Preliminaries, Spaces, and Axiomatic Green's Functions

This module formalizes the basic mathematical objects and function spaces for differential
equations with reflection and piecewise constant arguments on `[-T, T]` and `[a, b]`.

## Main declarations

- `Papers.arxiv_2501_11652.truncZero`: truncation-toward-zero piecewise constant argument `[t]`.
- `Papers.arxiv_2501_11652.PieceIndex`, `pieceIndexNeg`, `zeroPieceIndex`, `pieceInterval`:
  the finite index type `[-⌊T⌋, ⌊T⌋]` and measurable partition of `[-T, T]`.
- `Papers.arxiv_2501_11652.IsInvolutionOn`, `IsStrongInvolution`: involutions on subsets of `ℝ`.
- `Papers.arxiv_2501_11652.InSobolevW1`, `LinearDiffOp`, `TwoPointBC`, `IsLinearBVPSolution`:
  Sobolev space `W^{n, 1}([a, b])`, `n`-th order linear differential operator `L_n` on `[a, b]`,
  two-point boundary conditions `V_i`, and Carathéodory boundary value problem solutions.
- `Papers.arxiv_2501_11652.IsPiecewiseRightCont`, `InOmega`, `IsReflPieceBVPSolution`:
  piecewise right-continuous space `Λ`, classical-piecewise solution space `Ω^r`, and `n`-th order
  reflection-piecewise boundary value problem solutions.
- `Papers.arxiv_2501_11652.IsGreenFunctionOn`, `IsGreenKernelFor`: axiomatic Green's function on
  `[a, b]` and Green's integral-operator representation.

## Source correspondence

Formalized from `arXiv:2501.11652v2` (`Artigo-reflection-piecewise-periodico-v2.tex`), Section 2
(compiled lines 132–246, including equations `\label{a1}`,
Definition 2.1 / `\label{d1}`, Definition 2.2, and Remark 2.3) and Section 3 equation `\label{b1}`
(lines 253–258).

## Formalization Notes

None in Section 2.
-/

open MeasureTheory Set Filter Topology

namespace Papers.arxiv_2501_11652

public section

/-! ### Section 2.1: Truncation-toward-zero piecewise constant argument `[t]` -/

/-- Truncation toward zero `[t]`: equals `⌊t⌋` for `t ≥ 0` and `⌈t⌉` for `t < 0`. -/
@[expose] noncomputable def truncZero (t : ℝ) : ℤ := if 0 ≤ t then ⌊t⌋ else ⌈t⌉

/-- Definitional unfolding of `truncZero`. -/
theorem truncZero_def (t : ℝ) : truncZero t = if 0 ≤ t then ⌊t⌋ else ⌈t⌉ := rfl

/-- On `[0, ∞)`, `truncZero` agrees with `⌊·⌋`. -/
theorem truncZero_of_nonneg {t : ℝ} (ht : 0 ≤ t) : truncZero t = ⌊t⌋ :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- On `(-∞, 0)`, `truncZero` agrees with `⌈·⌉`. -/
theorem truncZero_of_neg {t : ℝ} (ht : t < 0) : truncZero t = ⌈t⌉ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)

@[simp] theorem truncZero_zero : truncZero 0 = 0 := by simp [truncZero_def]

@[simp] theorem truncZero_intCast (k : ℤ) : truncZero (k : ℝ) = k := by
  by_cases hk : (0 : ℝ) ≤ k
  · simp [truncZero_of_nonneg hk]
  · simp [truncZero_of_neg (lt_of_not_ge hk)]

@[simp] theorem truncZero_neg (t : ℝ) : truncZero (-t) = -truncZero t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [truncZero_of_nonneg (by linarith), truncZero_of_neg ht, Int.floor_neg]
  · simp
  · rw [truncZero_of_neg (by linarith), truncZero_of_nonneg ht.le, Int.ceil_neg]

/-- `truncZero t = 0` for `|t| < 1`. -/
theorem truncZero_eq_zero_of_abs_lt_one {t : ℝ} (ht : |t| < 1) : truncZero t = 0 := by
  rw [abs_lt] at ht; by_cases h0 : 0 ≤ t
  · rw [truncZero_of_nonneg h0, Int.floor_eq_iff]; exact ⟨by simp [h0], by simp; linarith⟩
  · push Not at h0
    rw [truncZero_of_neg h0, Int.ceil_eq_iff]; exact ⟨by simp; linarith, by simp; linarith⟩

/-- Exact characterization of the level sets of `truncZero`, matching `[n, n+1)` for `n ≥ 0`
and `(-n-1, -n]` for `-n ≤ 0` (with `(-1, 1)` for `k = 0`). -/
theorem truncZero_eq_iff {t : ℝ} {k : ℤ} :
    truncZero t = k ↔ (k = 0 ∧ -1 < t ∧ t < 1) ∨
      (0 < k ∧ (k : ℝ) ≤ t ∧ t < (k : ℝ) + 1) ∨ (k < 0 ∧ (k : ℝ) - 1 < t ∧ t ≤ (k : ℝ)) := by
  constructor
  · intro h; by_cases h0 : 0 ≤ t
    · rw [truncZero_of_nonneg h0] at h
      have hfl := Int.floor_eq_iff.mp h
      have hk_nonneg : 0 ≤ k := h.symm ▸ Int.floor_nonneg.mpr h0
      rcases eq_or_lt_of_le hk_nonneg with rfl | hk_pos
      · exact Or.inl ⟨rfl, by linarith, by simpa using hfl.2⟩
      · exact Or.inr (Or.inl ⟨hk_pos, hfl.1, hfl.2⟩)
    · push Not at h0; rw [truncZero_of_neg h0] at h
      have hcl := Int.ceil_eq_iff.mp h
      have hk_nonpos : k ≤ 0 := h.symm ▸ Int.ceil_le.mpr (by simpa using h0.le)
      rcases eq_or_lt_of_le hk_nonpos with rfl | hk_neg
      · exact Or.inl ⟨rfl, by simpa using hcl.1, by linarith⟩
      · exact Or.inr (Or.inr ⟨hk_neg, hcl.1, hcl.2⟩)
  · rintro (⟨rfl, h1, h2⟩ | ⟨hk, h1, h2⟩ | ⟨hk, h1, h2⟩)
    · exact truncZero_eq_zero_of_abs_lt_one (abs_lt.mpr ⟨h1, h2⟩)
    · have hk_pos : (0 : ℝ) < k := Int.cast_pos.mpr hk
      rw [truncZero_of_nonneg (by linarith), Int.floor_eq_iff]; exact ⟨h1, h2⟩
    · have hk_neg : (k : ℝ) < 0 := Int.cast_lt_zero.mpr hk
      rw [truncZero_of_neg (by linarith), Int.ceil_eq_iff]; exact ⟨h1, h2⟩

/-- `truncZero t ∈ [-⌊T⌋, ⌊T⌋]` whenever `t ∈ [-T, T]`. -/
theorem truncZero_mem_Icc {T t : ℝ} (ht : t ∈ Icc (-T) T) : truncZero t ∈ Icc (-⌊T⌋) ⌊T⌋ := by
  have hf_nonneg : 0 ≤ ⌊T⌋ := Int.floor_nonneg.mpr (by linarith [ht.1, ht.2])
  by_cases h0 : 0 ≤ t
  · rw [truncZero_of_nonneg h0]
    exact ⟨by have : (0 : ℤ) ≤ ⌊t⌋ := Int.floor_nonneg.mpr h0; omega, Int.floor_mono ht.2⟩
  · push Not at h0; rw [truncZero_of_neg h0]
    refine ⟨?_, by have : ⌈t⌉ ≤ 0 := Int.ceil_le.mpr (by simpa using h0.le); omega⟩
    rw [Int.le_ceil_iff]
    have hlt : T < (⌊T⌋ : ℝ) + 1 := Int.lt_floor_add_one T
    have hcast : ((-⌊T⌋ : ℤ) : ℝ) - 1 = -((⌊T⌋ : ℝ) + 1) := by push_cast; ring
    linarith [ht.1]

/-- `(truncZero t : ℝ) ∈ (-T, T)` whenever `t ∈ (-T, T)`. -/
theorem truncZero_mem_Ioo {T t : ℝ} (ht : t ∈ Ioo (-T) T) : (truncZero t : ℝ) ∈ Ioo (-T) T := by
  by_cases h0 : 0 ≤ t
  · rw [truncZero_of_nonneg h0]
    have hfl : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
    have hfl0 : (0 : ℝ) ≤ (⌊t⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr h0
    exact ⟨by linarith [ht.1, ht.2], lt_of_le_of_lt hfl ht.2⟩
  · push Not at h0; rw [truncZero_of_neg h0]
    have hcl : t ≤ ⌈t⌉ := Int.le_ceil t
    have hcl0 : (⌈t⌉ : ℝ) ≤ 0 := by exact_mod_cast Int.ceil_le.mpr (by simpa using h0.le)
    exact ⟨lt_of_lt_of_le ht.1 hcl, by linarith [ht.1, ht.2]⟩

/-- Measurability of `truncZero : ℝ → ℤ`. -/
theorem measurable_truncZero : Measurable truncZero := by
  have h : truncZero = fun t ↦ if t ∈ Ici (0 : ℝ) then ⌊t⌋ else ⌈t⌉ := by
    ext t; simp [truncZero_def]
  rw [h]; exact Measurable.ite measurableSet_Ici Int.measurable_floor Int.measurable_ceil

/-- A.e. strong measurability of `fun t ↦ (truncZero t : ℝ)`. -/
theorem aestronglyMeasurable_truncZero {μ : Measure ℝ} :
    AEStronglyMeasurable (fun t ↦ (truncZero t : ℝ)) μ :=
  (measurable_from_top.comp measurable_truncZero).aestronglyMeasurable

/-- `truncZero` is locally constant in a neighborhood of any point that is not a nonzero integer. -/
theorem truncZero_eventuallyEq_const {t : ℝ} (ht : ∀ k : ℤ, k ≠ 0 → t ≠ k) :
    truncZero =ᶠ[𝓝 t] fun _ ↦ truncZero t := by
  rcases truncZero_eq_iff.mp (rfl : truncZero t = truncZero t) with
    ⟨h0, hlt1, hlt2⟩ | ⟨hpos, hle, hlt⟩ | ⟨hneg, hlt, hle⟩
  · filter_upwards [Ioo_mem_nhds hlt1 hlt2] with x hx
    rw [h0]; exact truncZero_eq_iff.mpr (Or.inl ⟨rfl, hx.1, hx.2⟩)
  · have hstrict : (truncZero t : ℝ) < t := lt_of_le_of_ne hle (Ne.symm (ht (truncZero t) hpos.ne'))
    filter_upwards [Ioo_mem_nhds hstrict hlt] with x hx
    exact truncZero_eq_iff.mpr (Or.inr (Or.inl ⟨hpos, hx.1.le, hx.2⟩))
  · have hstrict : t < (truncZero t : ℝ) := lt_of_le_of_ne hle (ht (truncZero t) hneg.ne)
    filter_upwards [Ioo_mem_nhds hlt hstrict] with x hx
    exact truncZero_eq_iff.mpr (Or.inr (Or.inr ⟨hneg, hx.1, hx.2.le⟩))

/-! ### Finite index type `PieceIndex T` and partition intervals `pieceInterval T k` -/

/-- The finite index set `{-⌊T⌋, ..., 0, ..., ⌊T⌋}` of integer values attained by `truncZero`
on `[-T, T]`. -/
noncomputable abbrev PieceIndex (T : ℝ) := Set.Icc (-⌊T⌋) ⌊T⌋

/-- Negation involution `k ↦ -k` on `PieceIndex T`. -/
@[expose] noncomputable def pieceIndexNeg (T : ℝ) : PieceIndex T ≃ PieceIndex T where
  toFun k := ⟨-k.1, by rcases k.2 with ⟨h1, h2⟩; exact ⟨by omega, by omega⟩⟩
  invFun k := ⟨-k.1, by rcases k.2 with ⟨h1, h2⟩; exact ⟨by omega, by omega⟩⟩
  left_inv k := Subtype.ext (neg_neg k.1)
  right_inv k := Subtype.ext (neg_neg k.1)

/-- Definitional unfolding of `pieceIndexNeg`. -/
theorem pieceIndexNeg_def (T : ℝ) (k : PieceIndex T) : (pieceIndexNeg T k).1 = -k.1 := by
  simp [pieceIndexNeg]

@[simp] theorem pieceIndexNeg_apply_val (T : ℝ) (k : PieceIndex T) :
    (pieceIndexNeg T k).1 = -k.1 := pieceIndexNeg_def T k

@[simp] theorem pieceIndexNeg_symm (T : ℝ) : (pieceIndexNeg T).symm = pieceIndexNeg T := by
  ext k; rfl

/-- The index `0` in `PieceIndex T` for `0 ≤ T`. -/
@[expose] noncomputable def zeroPieceIndex {T : ℝ} (hT : 0 ≤ T) : PieceIndex T :=
  ⟨0, ⟨by have := Int.floor_nonneg.mpr hT; omega, Int.floor_nonneg.mpr hT⟩⟩

/-- Definitional unfolding of `zeroPieceIndex`. -/
theorem zeroPieceIndex_def {T : ℝ} (hT : 0 ≤ T) : (zeroPieceIndex hT).1 = 0 := rfl

@[simp] theorem zeroPieceIndex_val {T : ℝ} (hT : 0 ≤ T) : (zeroPieceIndex hT).1 = 0 := rfl

/-- Any index `k : PieceIndex T` satisfies `(k : ℝ) ∈ [-T, T]`. -/
theorem pieceIndex_coe_mem_Icc {T : ℝ} (k : PieceIndex T) : (k.1 : ℝ) ∈ Icc (-T) T := by
  have hfl : (⌊T⌋ : ℝ) ≤ T := Int.floor_le T
  have hk1 : (-⌊T⌋ : ℝ) ≤ k.1 := by exact_mod_cast k.2.1
  have hk2 : (k.1 : ℝ) ≤ ⌊T⌋ := by exact_mod_cast k.2.2
  exact ⟨by linarith, by linarith⟩

/-- Partition piece `{s ∈ [-T, T] | [s] = k}` of `[-T, T]` for `k : ℤ`. -/
@[expose] def pieceInterval (T : ℝ) (k : ℤ) : Set ℝ :=
  {s ∈ Icc (-T) T | truncZero s = k}

/-- Definitional unfolding of `pieceInterval`. -/
theorem pieceInterval_def (T : ℝ) (k : ℤ) :
    pieceInterval T k = {s ∈ Icc (-T) T | truncZero s = k} := rfl

@[simp] theorem mem_pieceInterval {T s : ℝ} {k : ℤ} :
    s ∈ pieceInterval T k ↔ s ∈ Icc (-T) T ∧ truncZero s = k := Iff.rfl

/-- Measurability of `pieceInterval T k`. -/
theorem measurableSet_pieceInterval (T : ℝ) (k : ℤ) : MeasurableSet (pieceInterval T k) :=
  measurableSet_Icc.inter (measurable_truncZero (MeasurableSet.singleton k))

/-- Each `pieceInterval T k` is contained in `[-T, T]`. -/
theorem pieceInterval_subset_Icc (T : ℝ) (k : ℤ) : pieceInterval T k ⊆ Icc (-T) T :=
  fun _ hs ↦ hs.1

/-- The intervals `pieceInterval T k` are pairwise disjoint across `k : ℤ`. -/
theorem pieceInterval_pairwiseDisjoint (T : ℝ) :
    Pairwise (Function.onFun Disjoint (pieceInterval T)) := by
  intro i j hij; rw [Function.onFun, Set.disjoint_left]
  intro s hsi hsj; exact hij (hsi.2.symm.trans hsj.2)

/-- The `PieceIndex T`-indexed partition pieces cover `[-T, T]`. -/
theorem iUnion_pieceInterval_eq_Icc (T : ℝ) :
    (⋃ k : PieceIndex T, pieceInterval T k.1) = Icc (-T) T := by
  ext s; simp only [mem_iUnion, mem_pieceInterval]
  exact ⟨fun ⟨_, hs, _⟩ ↦ hs, fun hs ↦ ⟨⟨truncZero s, truncZero_mem_Icc hs⟩, hs, rfl⟩⟩

/-- Explicit interval form of `pieceInterval T 0`. -/
theorem pieceInterval_zero_eq (T : ℝ) : pieceInterval T 0 = Ioo (-1) 1 ∩ Icc (-T) T := by
  ext s; simp only [mem_pieceInterval, mem_inter_iff, mem_Ioo, truncZero_eq_iff]
  constructor
  · rintro ⟨hs, ⟨_, h1, h2⟩ | ⟨_, _⟩ | ⟨_, _⟩⟩; exacts [⟨⟨h1, h2⟩, hs⟩, by omega, by omega]
  · rintro ⟨⟨h1, h2⟩, hs⟩; simp [hs, h1, h2]

/-- Explicit interval form of `pieceInterval T k` for `0 < k`. -/
theorem pieceInterval_pos_eq (T : ℝ) {k : ℤ} (hk : 0 < k) :
    pieceInterval T k = Ico (k : ℝ) ((k : ℝ) + 1) ∩ Icc (-T) T := by
  ext s; simp only [mem_pieceInterval, mem_inter_iff, mem_Ico, truncZero_eq_iff]
  constructor
  · rintro ⟨hs, ⟨_, _⟩ | ⟨_, h1, h2⟩ | ⟨_, _⟩⟩; exacts [by omega, ⟨⟨h1, h2⟩, hs⟩, by omega]
  · rintro ⟨⟨h1, h2⟩, hs⟩; exact ⟨hs, Or.inr (Or.inl ⟨hk, h1, h2⟩)⟩

/-- Explicit interval form of `pieceInterval T k` for `k < 0`. -/
theorem pieceInterval_neg_eq (T : ℝ) {k : ℤ} (hk : k < 0) :
    pieceInterval T k = Ioc ((k : ℝ) - 1) (k : ℝ) ∩ Icc (-T) T := by
  ext s; simp only [mem_pieceInterval, mem_inter_iff, mem_Ioc, truncZero_eq_iff]
  constructor
  · rintro ⟨hs, ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, h1, h2⟩⟩; exacts [by omega, by omega, ⟨⟨h1, h2⟩, hs⟩]
  · rintro ⟨⟨h1, h2⟩, hs⟩; exact ⟨hs, Or.inr (Or.inr ⟨hk, h1, h2⟩)⟩

/-- Negation maps `pieceInterval T k` to `pieceInterval T (-k)`. -/
theorem pieceInterval_neg (T : ℝ) (k : ℤ) :
    (fun s ↦ -s) ⁻¹' pieceInterval T k = pieceInterval T (-k) := by
  ext s; simp only [mem_preimage, mem_pieceInterval, mem_Icc, truncZero_neg]
  exact ⟨fun ⟨⟨h1, h2⟩, hk⟩ ↦ ⟨⟨by linarith, by linarith⟩, by omega⟩,
    fun ⟨⟨h1, h2⟩, hk⟩ ↦ ⟨⟨by linarith, by linarith⟩, by omega⟩⟩

/-- For `T ≤ 1`, nonzero partition pieces `pieceInterval T k` have Lebesgue measure zero. -/
theorem volume_pieceInterval_eq_zero_of_le_one {T : ℝ} (hT1 : T ≤ 1) {k : ℤ} (hk : k ≠ 0) :
    volume (pieceInterval T k) = 0 := by
  rcases lt_or_gt_of_ne hk with hk_neg | hk_pos
  · have hsub : pieceInterval T k ⊆ {-1} := fun s hs ↦ by
      rw [pieceInterval_neg_eq T hk_neg] at hs
      have hk1r : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      exact mem_singleton_iff.mpr (by linarith [hs.1.2, hs.2.1])
    exact measure_mono_null hsub (measure_singleton _)
  · have hsub : pieceInterval T k ⊆ {1} := fun s hs ↦ by
      rw [pieceInterval_pos_eq T hk_pos] at hs
      have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      exact mem_singleton_iff.mpr (by linarith [hs.1.1, hs.2.2])
    exact measure_mono_null hsub (measure_singleton _)

/-- For `T ≤ 1`, `pieceInterval T 0` agrees a.e. with `[-T, T]`. -/
theorem pieceInterval_zero_ae_eq_Icc {T : ℝ} (hT1 : T ≤ 1) :
    pieceInterval T 0 =ᵐ[volume] Icc (-T) T := by
  rw [pieceInterval_zero_eq]
  have hsub : Ioo (-T) T ⊆ Ioo (-1) 1 ∩ Icc (-T) T := fun s hs ↦
    ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, Ioo_subset_Icc_self hs⟩
  have h1 : volume ((Ioo (-1 : ℝ) 1 ∩ Icc (-T) T) \ Icc (-T) T) = 0 := by
    have : (Ioo (-1 : ℝ) 1 ∩ Icc (-T) T) \ Icc (-T) T = ∅ := by ext s; simp
    simp [this]
  have h2 : volume (Icc (-T) T \ (Ioo (-1 : ℝ) 1 ∩ Icc (-T) T)) = 0 := by
    have hdiff : Icc (-T) T \ (Ioo (-1 : ℝ) 1 ∩ Icc (-T) T) ⊆ Icc (-T) T \ Ioo (-T) T :=
      sdiff_subset_sdiff_right hsub
    have hnull : volume (Icc (-T) T \ Ioo (-T) T) = 0 :=
      (ae_eq_set.mp (Ioo_ae_eq_Icc (a := -T) (b := T)).symm).1
    exact measure_mono_null hdiff hnull
  exact ae_eq_set.mpr ⟨h1, h2⟩

/-- For integer `T = N`, the upper endpoint piece `pieceInterval N N` has measure zero. -/
theorem volume_pieceInterval_natCast (N : ℕ) : volume (pieceInterval (N : ℝ) (N : ℤ)) = 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · have hsub : pieceInterval ((0 : ℕ) : ℝ) ((0 : ℕ) : ℤ) ⊆ {(0 : ℝ)} := fun s hs ↦ by
      simp only [Nat.cast_zero, mem_pieceInterval, mem_Icc, neg_zero] at hs
      exact mem_singleton_iff.mpr (by linarith [hs.1.1, hs.1.2])
    exact measure_mono_null hsub (measure_singleton _)
  · have hpos : (0 : ℤ) < N := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hsub : pieceInterval (N : ℝ) (N : ℤ) ⊆ {(N : ℝ)} := fun s hs ↦ by
      rw [pieceInterval_pos_eq (N : ℝ) hpos] at hs
      exact mem_singleton_iff.mpr (le_antisymm hs.2.2 (by simpa using hs.1.1))
    exact measure_mono_null hsub (measure_singleton _)

/-- For integer `T = N`, the lower endpoint piece `pieceInterval N (-N)` has measure zero. -/
theorem volume_pieceInterval_neg_natCast (N : ℕ) :
    volume (pieceInterval (N : ℝ) (-(N : ℤ))) = 0 := by
  have h := volume_pieceInterval_natCast N
  rw [← pieceInterval_neg (N : ℝ) (N : ℤ)]
  have hmap : (volume : Measure ℝ) ((fun x : ℝ ↦ -x) ⁻¹' pieceInterval (N : ℝ) (N : ℤ)) =
      (Measure.map (fun x : ℝ ↦ -x) volume) (pieceInterval (N : ℝ) (N : ℤ)) :=
    (Measure.map_apply measurable_neg (measurableSet_pieceInterval _ _)).symm
  rwa [hmap, Measure.map_neg_eq_self]

/-- Decomposition of an interval integral over `[-T, T]` into the finite sum of set integrals
over the `truncZero` partition pieces. -/
theorem intervalIntegral_eq_sum_pieceInterval {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-T) T)) :
    ∫ s in (-T)..T, f s = ∑ k : PieceIndex T, ∫ s in pieceInterval T k.1, f s := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    ← iUnion_pieceInterval_eq_Icc T]
  exact integral_iUnion_fintype (fun k ↦ measurableSet_pieceInterval T k.1)
    (fun i j hij ↦ pieceInterval_pairwiseDisjoint T (Subtype.coe_ne_coe.mpr hij))
    (fun k ↦ hf.mono_set (pieceInterval_subset_Icc T k.1))

/-- Factoring a piecewise-constant factor `v ([s])` out of an interval integral over `[-T, T]`. -/
theorem intervalIntegral_mul_truncZero {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ} {v : ℤ → ℝ}
    (hg : IntegrableOn g (Icc (-T) T)) :
    ∫ s in (-T)..T, g s * v (truncZero s) =
      ∑ k : PieceIndex T, v k.1 * ∫ s in pieceInterval T k.1, g s := by
  have h_int_piece : ∀ k : PieceIndex T,
      IntegrableOn (fun s ↦ g s * v (truncZero s)) (pieceInterval T k.1) := fun k ↦
    IntegrableOn.congr_fun ((hg.mono_set (pieceInterval_subset_Icc T k.1)).mul_const (v k.1))
      (fun s hs ↦ by simp [hs.2]) (measurableSet_pieceInterval T k.1)
  have h_int : IntegrableOn (fun s ↦ g s * v (truncZero s)) (Icc (-T) T) := by
    rw [← iUnion_pieceInterval_eq_Icc T, integrableOn_finite_iUnion]; exact h_int_piece
  rw [intervalIntegral_eq_sum_pieceInterval hT h_int]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr : Set.EqOn (fun s ↦ g s * v (truncZero s)) (fun s ↦ v k.1 * g s)
      (pieceInterval T k.1) := fun s hs ↦ by simp [hs.2, mul_comm]
  rw [setIntegral_congr_fun (measurableSet_pieceInterval T k.1) hcongr, integral_const_mul]

/-! ### Section 2.2: Involutions, Sobolev spaces, differential operators, and Green's functions -/

/-- An involution on a subset `A ⊆ ℝ`: `A` has more than one point, `f` maps `A` into `A`, `f` is
not the identity on `A`, and `f (f x) = x` for all `x ∈ A`. -/
@[expose] def IsInvolutionOn (A : Set ℝ) (f : ℝ → ℝ) : Prop :=
  A.Nontrivial ∧ MapsTo f A A ∧ (∃ x ∈ A, f x ≠ x) ∧ ∀ x ∈ A, f (f x) = x

/-- Definitional unfolding of `IsInvolutionOn`. -/
theorem isInvolutionOn_def (A : Set ℝ) (f : ℝ → ℝ) :
    IsInvolutionOn A f ↔
      A.Nontrivial ∧ MapsTo f A A ∧ (∃ x ∈ A, f x ≠ x) ∧ ∀ x ∈ A, f (f x) = x := Iff.rfl

/-- Equivalence of the involution condition `f ∘ f = id` on `A` with `Set.InvOn f f A A`. -/
theorem isInvolutionOn_iff_invOn (A : Set ℝ) (f : ℝ → ℝ) :
    IsInvolutionOn A f ↔
      A.Nontrivial ∧ MapsTo f A A ∧ (∃ x ∈ A, f x ≠ x) ∧ Set.InvOn f f A A := by
  simp only [isInvolutionOn_def, Set.InvOn, Set.LeftInvOn, Set.RightInvOn, and_self]

/-- A strong involution on `ℝ`: an involution on `Set.univ`. -/
@[expose] def IsStrongInvolution (f : ℝ → ℝ) : Prop := IsInvolutionOn univ f

/-- Definitional unfolding of `IsStrongInvolution`. -/
theorem isStrongInvolution_def (f : ℝ → ℝ) :
    IsStrongInvolution f ↔ IsInvolutionOn univ f := Iff.rfl

/-- Negation `x ↦ -x` is an involution on `[-T, T]` for every `T > 0`. -/
theorem isInvolutionOn_neg {T : ℝ} (hT : 0 < T) :
    IsInvolutionOn (Icc (-T) T) (fun x ↦ -x) := by
  refine ⟨⟨-T, ⟨le_rfl, by linarith⟩, T, ⟨by linarith, le_rfl⟩, by linarith⟩,
    fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩,
    ⟨T, ⟨by linarith, le_rfl⟩, by linarith⟩, fun x _ ↦ neg_neg x⟩

/-- Negation `x ↦ -x` is a strong involution on `ℝ`. -/
theorem isStrongInvolution_neg : IsStrongInvolution (fun x ↦ -x) :=
  ⟨⟨0, mem_univ _, 1, mem_univ _, zero_ne_one⟩, fun _ _ ↦ mem_univ _,
    ⟨1, mem_univ _, by norm_num⟩, fun x _ ↦ neg_neg x⟩

/-- The Sobolev space `W^{n, 1}([a, b])` for `n ≥ 1` (`a < b` when `n ≥ 2`): functions in
`C^{n-1}([a, b])` whose `(n - 1)`-st within-interval derivative on `[a, b]` is absolutely
continuous on `[a, b]`. -/
@[expose] def InSobolevW1 (n : ℕ) (a b : ℝ) (v : ℝ → ℝ) : Prop :=
  1 ≤ n ∧ (2 ≤ n → a < b) ∧ ContDiffOn ℝ (n - 1 : ℕ) v (Icc a b) ∧
    AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) v (Icc a b)) a b

/-- Definitional unfolding of `InSobolevW1`. -/
theorem inSobolevW1_def (n : ℕ) (a b : ℝ) (v : ℝ → ℝ) :
    InSobolevW1 n a b v ↔ 1 ≤ n ∧ (2 ≤ n → a < b) ∧ ContDiffOn ℝ (n - 1 : ℕ) v (Icc a b) ∧
      AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) v (Icc a b)) a b := Iff.rfl

/-- For `n = 1` and `a ≤ b`, membership in `W^{1, 1}([a, b])` is equivalent to absolute continuity
on `[a, b]`. -/
theorem inSobolevW1_one_iff {a b : ℝ} (hab : a ≤ b) {v : ℝ → ℝ} :
    InSobolevW1 1 a b v ↔ AbsolutelyContinuousOnInterval v a b := by
  simp only [inSobolevW1_def, le_refl, Nat.sub_self, Nat.cast_zero, contDiffOn_zero,
    iteratedDerivWithin_zero, true_and]
  exact ⟨fun h ↦ h.2.2, fun hv ↦
    ⟨fun h2 ↦ absurd h2 (by decide), by have := hv.continuousOn; rwa [Set.uIcc_of_le hab] at this,
      hv⟩⟩

/-- The `n`-th order linear differential operator on `[a, b]`:
`L_n v(t) = v^{(n)}(t) + ∑_{k=0}^{n-1} a_k(t) v^{(n - 1 - k)}(t)`, evaluated via
within-interval derivatives on `[a, b]`. -/
@[expose] noncomputable def LinearDiffOp (n : ℕ) (a_coeff : Fin n → ℝ → ℝ) (a b : ℝ)
    (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDerivWithin n v (Icc a b) t +
    ∑ k : Fin n, a_coeff k t * iteratedDerivWithin (n - 1 - k.1) v (Icc a b) t

/-- Definitional unfolding of `LinearDiffOp`. -/
theorem linearDiffOp_def (n : ℕ) (a_coeff : Fin n → ℝ → ℝ) (a b : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    LinearDiffOp n a_coeff a b v t =
      iteratedDerivWithin n v (Icc a b) t +
        ∑ k : Fin n, a_coeff k t * iteratedDerivWithin (n - 1 - k.1) v (Icc a b) t := rfl

/-- The `i`-th two-point linear boundary functional on `[a, b]`:
`V_i(v) = ∑_{j=0}^{n-1} (α_i^j v^{(j)}(a) + β_i^j v^{(j)}(b))`, evaluated via within-interval
derivatives on `[a, b]`. -/
@[expose] noncomputable def TwoPointBC (n : ℕ) (α β : Fin n → Fin n → ℝ) (a b : ℝ)
    (v : ℝ → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n,
    (α i j * iteratedDerivWithin j.1 v (Icc a b) a +
      β i j * iteratedDerivWithin j.1 v (Icc a b) b)

/-- Definitional unfolding of `TwoPointBC`. -/
theorem twoPointBC_def (n : ℕ) (α β : Fin n → Fin n → ℝ) (a b : ℝ) (v : ℝ → ℝ) (i : Fin n) :
    TwoPointBC n α β a b v i =
      ∑ j : Fin n,
        (α i j * iteratedDerivWithin j.1 v (Icc a b) a +
          β i j * iteratedDerivWithin j.1 v (Icc a b) b) := rfl

/-- Carathéodory `W^{n, 1}([a, b])` solution of the `n`-th order linear two-point boundary value
problem `L_n v(t) = σ(t)` a.e. on `[a, b]`, `V_i(v) = h_i` for `i = 0, ..., n - 1`. -/
@[expose] def IsLinearBVPSolution (n : ℕ) (a_coeff : Fin n → ℝ → ℝ)
    (α β : Fin n → Fin n → ℝ) (a b : ℝ) (σ : ℝ → ℝ) (h_bc : Fin n → ℝ) (v : ℝ → ℝ) : Prop :=
  InSobolevW1 n a b v ∧
    (∀ᵐ t ∂volume.restrict (Icc a b), LinearDiffOp n a_coeff a b v t = σ t) ∧
    ∀ i : Fin n, TwoPointBC n α β a b v i = h_bc i

/-- Definitional unfolding of `IsLinearBVPSolution`. -/
theorem isLinearBVPSolution_def (n : ℕ) (a_coeff : Fin n → ℝ → ℝ)
    (α β : Fin n → Fin n → ℝ) (a b : ℝ) (σ : ℝ → ℝ) (h_bc : Fin n → ℝ) (v : ℝ → ℝ) :
    IsLinearBVPSolution n a_coeff α β a b σ h_bc v ↔
      InSobolevW1 n a b v ∧
        (∀ᵐ t ∂volume.restrict (Icc a b), LinearDiffOp n a_coeff a b v t = σ t) ∧
        ∀ i : Fin n, TwoPointBC n α β a b v i = h_bc i := Iff.rfl

/-- The space `Λ` of piecewise right-continuous functions on `[-T, T]`: continuous on `[-T, T]`
away from nonzero integers in `(-T, T)`, admitting a finite left limit at each nonzero integer
`k ∈ (-T, T]`, and right-continuous at each nonzero integer `k ∈ [-T, T)`. -/
@[expose] def IsPiecewiseRightCont (T : ℝ) (v : ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc (-T) T, (∀ k : ℤ, k ≠ 0 → -T < (k : ℝ) → (k : ℝ) < T → t ≠ k) →
    ContinuousWithinAt v (Icc (-T) T) t) ∧
  (∀ k : ℤ, k ≠ 0 → -T < (k : ℝ) → (k : ℝ) ≤ T → ∃ L : ℝ, Tendsto v (𝓝[<] (k : ℝ)) (𝓝 L)) ∧
  (∀ k : ℤ, k ≠ 0 → -T ≤ (k : ℝ) → (k : ℝ) < T → ContinuousWithinAt v (Ici (k : ℝ)) (k : ℝ))

/-- Definitional unfolding of `IsPiecewiseRightCont`. -/
theorem isPiecewiseRightCont_def (T : ℝ) (v : ℝ → ℝ) :
    IsPiecewiseRightCont T v ↔
      (∀ t ∈ Icc (-T) T, (∀ k : ℤ, k ≠ 0 → -T < (k : ℝ) → (k : ℝ) < T → t ≠ k) →
        ContinuousWithinAt v (Icc (-T) T) t) ∧
      (∀ k : ℤ, k ≠ 0 → -T < (k : ℝ) → (k : ℝ) ≤ T → ∃ L : ℝ, Tendsto v (𝓝[<] (k : ℝ)) (𝓝 L)) ∧
      (∀ k : ℤ, k ≠ 0 → -T ≤ (k : ℝ) → (k : ℝ) < T →
        ContinuousWithinAt v (Ici (k : ℝ)) (k : ℝ)) := Iff.rfl

/-- Any function continuous on `[-T, T]` belongs to `Λ`. -/
theorem IsPiecewiseRightCont.of_continuousOn {T : ℝ} {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc (-T) T)) : IsPiecewiseRightCont T v := by
  refine ⟨fun t ht _ ↦ hv t ht, fun k _ hk1 hk2 ↦ ⟨v k, ?_⟩, fun k _ hk1 hk2 ↦ ?_⟩
  · have hmem : Icc (-T) T ∈ 𝓝[<] (k : ℝ) := by
      filter_upwards [inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hk1))] with x hx
      exact ⟨hx.2.le, hx.1.le.trans hk2⟩
    exact (hv (k : ℝ) ⟨hk1.le, hk2⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr hmem)
  · have hmem : Icc (-T) T ∈ 𝓝[Ici (k : ℝ)] (k : ℝ) := by
      filter_upwards [inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hk2))] with x hx
      exact ⟨hk1.trans hx.1, hx.2.le⟩
    exact (hv (k : ℝ) ⟨hk1, hk2.le⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr hmem)

/-- Sum closure of `IsPiecewiseRightCont`. -/
theorem IsPiecewiseRightCont.add {T : ℝ} {u v : ℝ → ℝ}
    (hu : IsPiecewiseRightCont T u) (hv : IsPiecewiseRightCont T v) :
    IsPiecewiseRightCont T (fun t ↦ u t + v t) :=
  ⟨fun t ht hno ↦ (hu.1 t ht hno).add (hv.1 t ht hno),
    fun k hk h1 h2 ↦ let ⟨Lu, hLu⟩ := hu.2.1 k hk h1 h2; let ⟨Lv, hLv⟩ := hv.2.1 k hk h1 h2
      ⟨Lu + Lv, hLu.add hLv⟩,
    fun k hk h1 h2 ↦ (hu.2.2 k hk h1 h2).add (hv.2.2 k hk h1 h2)⟩

/-- Difference closure of `IsPiecewiseRightCont`. -/
theorem IsPiecewiseRightCont.sub {T : ℝ} {u v : ℝ → ℝ}
    (hu : IsPiecewiseRightCont T u) (hv : IsPiecewiseRightCont T v) :
    IsPiecewiseRightCont T (fun t ↦ u t - v t) :=
  ⟨fun t ht hno ↦ (hu.1 t ht hno).sub (hv.1 t ht hno),
    fun k hk h1 h2 ↦ let ⟨Lu, hLu⟩ := hu.2.1 k hk h1 h2; let ⟨Lv, hLv⟩ := hv.2.1 k hk h1 h2
      ⟨Lu - Lv, hLu.sub hLv⟩,
    fun k hk h1 h2 ↦ (hu.2.2 k hk h1 h2).sub (hv.2.2 k hk h1 h2)⟩

/-- Constant scalar multiplication closure of `IsPiecewiseRightCont`. -/
theorem IsPiecewiseRightCont.const_mul {T : ℝ} (c : ℝ) {v : ℝ → ℝ}
    (hv : IsPiecewiseRightCont T v) : IsPiecewiseRightCont T (fun t ↦ c * v t) :=
  ⟨fun t ht hno ↦ continuousWithinAt_const.mul (hv.1 t ht hno),
    fun k hk h1 h2 ↦ let ⟨L, hL⟩ := hv.2.1 k hk h1 h2; ⟨c * L, tendsto_const_nhds.mul hL⟩,
    fun k hk h1 h2 ↦ continuousWithinAt_const.mul (hv.2.2 k hk h1 h2)⟩

/-- When `T = N` is a positive natural number (`1 ≤ N`), any `v ∈ Λ` is continuous on the boundary
half-open interval `[-N, -N + 1)` and closed interval `[N - 1, N]`. -/
theorem continuousOn_boundary_of_isPiecewiseRightCont {N : ℕ} (hN : 1 ≤ N) {v : ℝ → ℝ}
    (hv : IsPiecewiseRightCont (N : ℝ) v) :
    ContinuousOn v (Ico (-(N : ℝ)) (-(N : ℝ) + 1)) ∧
      ContinuousOn v (Icc ((N : ℝ) - 1) (N : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht_Icc : t ∈ Icc (-(N : ℝ)) (N : ℝ) := ⟨ht.1, by linarith [ht.2, hN1]⟩
    have hno_int : ∀ k : ℤ, k ≠ 0 → -(N : ℝ) < (k : ℝ) → (k : ℝ) < (N : ℝ) → t ≠ k := by
      intro k _ hk1 _ htk; subst htk
      have hgt : -(N : ℤ) < k := by exact_mod_cast hk1
      have hlt : k < -(N : ℤ) + 1 := by exact_mod_cast ht.2
      omega
    exact (hv.1 t ht_Icc hno_int).mono fun x hx ↦ ⟨hx.1, by linarith [hx.2, hN1]⟩
  · rcases eq_or_lt_of_le ht.1 with hteq | hlt
    · rcases eq_or_lt_of_le hN with rfl | hN2
      · rw [← hteq]
        simp only [Nat.cast_one, sub_self] at hv ⊢
        have h0 : (0 : ℝ) ∈ Icc (-1) 1 := by norm_num
        have hno0 : ∀ k : ℤ, k ≠ 0 → (-1 : ℝ) < k → (k : ℝ) < 1 → (0 : ℝ) ≠ k := by
          intro k hk hk1 hk2 h0k
          exact hk (Int.cast_eq_zero.mp h0k.symm)
        exact (hv.1 0 h0 hno0).mono fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · let k0 : ℤ := (N : ℤ) - 1
        have hk_ne : k0 ≠ 0 := by omega
        have hk_ge : -(N : ℝ) ≤ (k0 : ℝ) := by push_cast [k0]; linarith
        have hk_lt : (k0 : ℝ) < (N : ℝ) := by push_cast [k0]; linarith
        have hc := hv.2.2 k0 hk_ne hk_ge hk_lt
        push_cast [k0] at hc
        rw [← hteq]
        exact hc.mono fun _ hx ↦ hx.1
    · have ht_Icc : t ∈ Icc (-(N : ℝ)) (N : ℝ) := ⟨by linarith [ht.1, hN1], ht.2⟩
      have hno_int : ∀ k : ℤ, k ≠ 0 → -(N : ℝ) < (k : ℝ) → (k : ℝ) < (N : ℝ) → t ≠ k := by
        intro k _ _ hk2 htk; subst htk
        have hgt : (N : ℤ) - 1 < k := by exact_mod_cast hlt
        have hlt2 : k < (N : ℤ) := by exact_mod_cast hk2
        omega
      exact (hv.1 t ht_Icc hno_int).mono fun x hx ↦ ⟨by linarith [hx.1, hN1], hx.2⟩

/-- For `N = 1`, any `v ∈ Λ` on `[-1, 1]` is continuous on all of `[-1, 1]`. -/
theorem continuousOn_Icc_one_of_isPiecewiseRightCont {v : ℝ → ℝ}
    (hv : IsPiecewiseRightCont 1 v) : ContinuousOn v (Icc (-1) 1) := by
  intro t ht
  refine hv.1 t ht ?_
  intro k hk hk1 hk2 _
  have h1 : (-1 : ℤ) < k := by exact_mod_cast hk1
  have h2 : k < (1 : ℤ) := by exact_mod_cast hk2
  omega

/-- The solution space `Ω^r` on `[-T, T]`: functions `v ∈ W^{r, 1}([-T, T])` admitting a
representative `w ∈ Λ` that agrees with the `r`-th within-interval derivative `v^{(r)}` a.e. on
`[-T, T]` and everywhere off the nonzero integer points of `(-T, T)`. -/
@[expose] def InOmega (r : ℕ) (T : ℝ) (v : ℝ → ℝ) : Prop :=
  InSobolevW1 r (-T) T v ∧
    ∃ w : ℝ → ℝ, IsPiecewiseRightCont T w ∧
      (∀ t ∈ Icc (-T) T, (∀ k : ℤ, k ≠ 0 → -T < (k : ℝ) → (k : ℝ) < T → t ≠ k) →
        HasDerivWithinAt (iteratedDerivWithin (r - 1) v (Icc (-T) T)) (w t) (Icc (-T) T) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc (-T) T), iteratedDerivWithin r v (Icc (-T) T) t = w t)

/-- Definitional unfolding of `InOmega`. -/
theorem inOmega_def (r : ℕ) (T : ℝ) (v : ℝ → ℝ) :
    InOmega r T v ↔
      InSobolevW1 r (-T) T v ∧
        ∃ w : ℝ → ℝ, IsPiecewiseRightCont T w ∧
          (∀ t ∈ Icc (-T) T, (∀ k : ℤ, k ≠ 0 → -T < (k : ℝ) → (k : ℝ) < T → t ≠ k) →
            HasDerivWithinAt (iteratedDerivWithin (r - 1) v (Icc (-T) T)) (w t) (Icc (-T) T) t) ∧
          (∀ᵐ t ∂volume.restrict (Icc (-T) T),
            iteratedDerivWithin r v (Icc (-T) T) t = w t) := Iff.rfl

/-- When `T = N` is a positive natural number (`1 ≤ N`), any `v ∈ Ω^r` satisfies the boundary
continuity condition `v ∈ C([-N, -N + 1]) ∩ C([N - 1, N])`. -/
theorem continuousOn_boundary_of_inOmega {N r : ℕ} (hN : 1 ≤ N) {v : ℝ → ℝ}
    (hv : InOmega r (N : ℝ) v) :
    ContinuousOn v (Icc (-(N : ℝ)) (-(N : ℝ) + 1)) ∧
      ContinuousOn v (Icc ((N : ℝ) - 1) (N : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hc : ContinuousOn v (Icc (-(N : ℝ)) (N : ℝ)) := hv.1.2.2.1.continuousOn
  exact ⟨hc.mono fun _ ht ↦ ⟨ht.1, by linarith [ht.2, hN1]⟩,
    hc.mono fun _ ht ↦ ⟨by linarith [ht.1, hN1], ht.2⟩⟩

private lemma integrableOn_Ioo_of_continuousOn_tendsto {a b La Lb : ℝ} (hab : a < b)
    {v : ℝ → ℝ} (hcont : ContinuousOn v (Ioo a b))
    (ha : Tendsto v (𝓝[>] a) (𝓝 La)) (hb : Tendsto v (𝓝[<] b) (𝓝 Lb)) :
    IntegrableOn v (Ioo a b) := by
  let g : ℝ → ℝ := fun x ↦ if x ≤ a then La else if b ≤ x then Lb else v x
  have hg_cont : ContinuousOn g (Icc a b) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with hax_eq | hax
    · rw [← hax_eq]
      have hsub : Icc a b ⊆ {a} ∪ Ioi a := fun y hy ↦ by
        rcases eq_or_lt_of_le hy.1 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr hlt
      refine ContinuousWithinAt.mono ?_ hsub
      simp only [ContinuousWithinAt, nhdsWithin_union, nhdsWithin_singleton, tendsto_sup]
      have hga : g a = La := by simp [g]
      refine ⟨tendsto_pure_nhds g a, ?_⟩
      rw [hga]
      refine ha.congr' ?_
      filter_upwards [inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hab))] with y hy
      have hna : ¬ y ≤ a := not_le.mpr hy.1
      have hnb : ¬ b ≤ y := not_le.mpr hy.2
      simp [g, hna, hnb]
    · rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
      · rw [hxb_eq]
        have hsub : Icc a b ⊆ Iio b ∪ {b} := fun y hy ↦ by
          rcases eq_or_lt_of_le hy.2 with rfl | hlt
          · exact Or.inr rfl
          · exact Or.inl hlt
        refine ContinuousWithinAt.mono ?_ hsub
        simp only [ContinuousWithinAt, nhdsWithin_union, nhdsWithin_singleton, tendsto_sup]
        have hgb : g b = Lb := by simp [g, not_le.mpr hab]
        refine ⟨?_, tendsto_pure_nhds g b⟩
        rw [hgb]
        refine hb.congr' ?_
        filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hab))
          self_mem_nhdsWithin] with y hy
        have hna : ¬ y ≤ a := not_le.mpr hy.1
        have hnb : ¬ b ≤ y := not_le.mpr hy.2
        simp [g, hna, hnb]
      · have heq : g =ᶠ[𝓝 x] v := by
          filter_upwards [Ioo_mem_nhds hax hxb] with y hy
          simp [g, not_le.mpr hy.1, not_le.mpr hy.2]
        exact ((hcont.continuousAt (Ioo_mem_nhds hax hxb)).congr heq.symm).continuousWithinAt
  have hg_int : IntegrableOn g (Ioo a b) := hg_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine hg_int.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
  simp [g, not_le.mpr hx.1, not_le.mpr hx.2]

private lemma integrableOn_finite_pair (a b : ℝ) (v : ℝ → ℝ) : IntegrableOn v {a, b} := by
  have h0 : volume ({a, b} : Set ℝ) = 0 :=
    (Set.Finite.insert a (Set.finite_singleton b)).measure_zero _
  rw [IntegrableOn, Measure.restrict_eq_zero.mpr h0]
  exact integrable_zero_measure

/-- Every function in `Λ` on `[-T, T]` (`0 ≤ T`) is Lebesgue integrable on `[-T, T]`. -/
theorem integrableOn_of_isPiecewiseRightCont {T : ℝ} (hT : 0 ≤ T) {v : ℝ → ℝ}
    (hv : IsPiecewiseRightCont T v) : IntegrableOn v (Icc (-T) T) := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · have h0 : volume (Icc (-(0 : ℝ)) 0) = 0 := by simp
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr h0]; exact integrable_zero_measure
  · rw [← iUnion_pieceInterval_eq_Icc T, integrableOn_finite_iUnion]
    intro k
    have hk_Icc := pieceIndex_coe_mem_Icc k
    rcases lt_trichotomy k.1 0 with hk_neg | hk_zero | hk_pos
    · have hk0 : (k.1 : ℝ) < 0 := by exact_mod_cast hk_neg
      by_cases hle : (k.1 : ℝ) ≤ -T
      · have hsub : pieceInterval T k.1 ⊆ {(k.1 : ℝ)} := fun s hs ↦ by
          rw [pieceInterval_neg_eq T hk_neg] at hs
          exact mem_singleton_iff.mpr (le_antisymm hs.1.2 (hle.trans hs.2.1))
        have h0 : volume (pieceInterval T k.1) = 0 :=
          measure_mono_null hsub (measure_singleton _)
        rw [IntegrableOn, Measure.restrict_eq_zero.mpr h0]; exact integrable_zero_measure
      · push Not at hle
        let a : ℝ := max (-T) ((k.1 : ℝ) - 1)
        let b : ℝ := (k.1 : ℝ)
        have hab : a < b := max_lt hle (by linarith)
        have hsub : pieceInterval T k.1 ⊆ Ioo a b ∪ {a, b} := fun s hs ↦ by
          rw [pieceInterval_neg_eq T hk_neg] at hs
          rcases eq_or_lt_of_le hs.1.2 with rfl | hsb
          · exact Or.inr (Or.inr rfl)
          · have hsa : a ≤ s := max_le hs.2.1 hs.1.1.le
            rcases eq_or_lt_of_le hsa with rfl | hlt
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl ⟨hlt, hsb⟩
        have hc : ContinuousOn v (Ioo a b) := fun s hs ↦ by
          have hs_Icc : s ∈ Icc (-T) T := ⟨(le_max_left _ _).trans hs.1.le,
            hs.2.le.trans hk_Icc.2⟩
          have hno : ∀ j : ℤ, j ≠ 0 → -T < (j : ℝ) → (j : ℝ) < T → s ≠ j := by
            intro j _ _ _ hsj; subst hsj
            have h1 : (k.1 : ℤ) - 1 < j := by
              exact_mod_cast (le_max_right (-T) ((k.1 : ℝ) - 1)).trans_lt hs.1
            have hj_lt : (j : ℝ) < (k.1 : ℝ) := hs.2
            have h2 : j < k.1 := by exact_mod_cast hj_lt
            omega
          exact (hv.1 s hs_Icc hno).mono fun x hx ↦
            ⟨(le_max_left _ _).trans hx.1.le, hx.2.le.trans hk_Icc.2⟩
        have ha : ∃ La, Tendsto v (𝓝[>] a) (𝓝 La) := by
          rcases le_or_gt (-T) ((k.1 : ℝ) - 1) with hkm | hkm
          · have ha_eq : a = (k.1 : ℝ) - 1 := max_eq_right hkm
            rw [ha_eq]
            refine ⟨v ((k.1 : ℝ) - 1), ?_⟩
            have hc1 := hv.2.2 (k.1 - 1) (by omega)
              (by push_cast; exact hkm) (by push_cast; linarith)
            push_cast at hc1
            exact hc1.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
          · have ha_eq : a = -T := max_eq_left hkm.le
            rw [ha_eq]
            refine ⟨v (-T), ?_⟩
            have hno : ∀ j : ℤ, j ≠ 0 → -T < (j : ℝ) → (j : ℝ) < T → -T ≠ j := by
              intro j _ h1 _ h2; linarith
            have hc1 := hv.1 (-T) (left_mem_Icc.mpr (by linarith)) hno
            have hmem : Icc (-T) T ∈ 𝓝[>] (-T) := by
              filter_upwards [inter_mem self_mem_nhdsWithin
                (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : -T < T)))] with x hx
              exact ⟨hx.1.le, hx.2.le⟩
            exact hc1.tendsto.mono_left (nhdsWithin_le_iff.mpr hmem)
        obtain ⟨La, hLa⟩ := ha
        obtain ⟨Lb, hLb⟩ := hv.2.1 k.1 hk_neg.ne hle hk_Icc.2
        exact ((integrableOn_Ioo_of_continuousOn_tendsto hab hc hLa hLb).union
          (integrableOn_finite_pair a b v)).mono_set hsub
    · rw [hk_zero]
      let a : ℝ := max (-T) (-1)
      let b : ℝ := min T 1
      have hab : a < b := lt_min (max_lt (by linarith) (by linarith))
        (max_lt (by linarith) (by norm_num))
      have hsub : pieceInterval T 0 ⊆ Ioo a b ∪ {a, b} := fun s hs ↦ by
        rw [pieceInterval_zero_eq] at hs
        have hsa : a ≤ s := max_le hs.2.1 hs.1.1.le
        have hsb : s ≤ b := le_min hs.2.2 hs.1.2.le
        rcases eq_or_lt_of_le hsa with rfl | hlt
        · exact Or.inr (Or.inl rfl)
        · rcases eq_or_lt_of_le hsb with rfl | hrt
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl ⟨hlt, hrt⟩
      have hc : ContinuousOn v (Ioo a b) := fun s hs ↦ by
        have hs_Icc : s ∈ Icc (-T) T :=
          ⟨(le_max_left _ _).trans hs.1.le, hs.2.le.trans (min_le_left _ _)⟩
        have hno : ∀ j : ℤ, j ≠ 0 → -T < (j : ℝ) → (j : ℝ) < T → s ≠ j := by
          intro j hj _ _ hsj; subst hsj
          have h1 : (-1 : ℤ) < j := by exact_mod_cast (le_max_right (-T) (-1)).trans_lt hs.1
          have h2 : j < (1 : ℤ) := by exact_mod_cast hs.2.trans_le (min_le_right T 1)
          omega
        exact (hv.1 s hs_Icc hno).mono fun x hx ↦
          ⟨(le_max_left _ _).trans hx.1.le, hx.2.le.trans (min_le_left _ _)⟩
      have ha : ∃ La, Tendsto v (𝓝[>] a) (𝓝 La) := by
        rcases le_or_gt (-T) (-1 : ℝ) with hT1 | hT1
        · have ha_eq : a = -1 := max_eq_right hT1
          rw [ha_eq]
          refine ⟨v (-1), ?_⟩
          have hc1 := hv.2.2 (-1) (by omega) (by norm_num; linarith) (by norm_num; linarith)
          push_cast at hc1
          exact hc1.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
        · have ha_eq : a = -T := max_eq_left hT1.le
          rw [ha_eq]
          refine ⟨v (-T), ?_⟩
          have hno : ∀ j : ℤ, j ≠ 0 → -T < (j : ℝ) → (j : ℝ) < T → -T ≠ j := by
            intro j _ h1 _ h2; linarith
          have hc1 := hv.1 (-T) (left_mem_Icc.mpr (by linarith)) hno
          have hmem : Icc (-T) T ∈ 𝓝[>] (-T) := by
            filter_upwards [inter_mem self_mem_nhdsWithin
              (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : -T < T)))] with x hx
            exact ⟨hx.1.le, hx.2.le⟩
          exact hc1.tendsto.mono_left (nhdsWithin_le_iff.mpr hmem)
      have hb : ∃ Lb, Tendsto v (𝓝[<] b) (𝓝 Lb) := by
        rcases le_or_gt (1 : ℝ) T with hT1 | hT1
        · have hb_eq : b = 1 := min_eq_right hT1
          rw [hb_eq]
          have hlim := hv.2.1 1 (by omega) (by norm_num; linarith) (by norm_num; exact hT1)
          norm_num at hlim; exact hlim
        · have hb_eq : b = T := min_eq_left hT1.le
          rw [hb_eq]
          refine ⟨v T, ?_⟩
          have hno : ∀ j : ℤ, j ≠ 0 → -T < (j : ℝ) → (j : ℝ) < T → T ≠ j := by
            intro j _ _ h1 h2; linarith
          have hc1 := hv.1 T (right_mem_Icc.mpr (by linarith)) hno
          have hmem : Icc (-T) T ∈ 𝓝[<] T := by
            filter_upwards [inter_mem self_mem_nhdsWithin
              (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith : -T < T)))] with x hx
            exact ⟨hx.2.le, hx.1.le⟩
          exact hc1.tendsto.mono_left (nhdsWithin_le_iff.mpr hmem)
      obtain ⟨La, hLa⟩ := ha
      obtain ⟨Lb, hLb⟩ := hb
      exact ((integrableOn_Ioo_of_continuousOn_tendsto hab hc hLa hLb).union
        (integrableOn_finite_pair a b v)).mono_set hsub
    · have hk0 : (0 : ℝ) < k.1 := by exact_mod_cast hk_pos
      by_cases hge : T ≤ (k.1 : ℝ)
      · have hsub : pieceInterval T k.1 ⊆ {(k.1 : ℝ)} := fun s hs ↦ by
          rw [pieceInterval_pos_eq T hk_pos] at hs
          exact mem_singleton_iff.mpr (le_antisymm (hs.2.2.trans hge) hs.1.1)
        have h0 : volume (pieceInterval T k.1) = 0 :=
          measure_mono_null hsub (measure_singleton _)
        rw [IntegrableOn, Measure.restrict_eq_zero.mpr h0]; exact integrable_zero_measure
      · push Not at hge
        let a : ℝ := (k.1 : ℝ)
        let b : ℝ := min T ((k.1 : ℝ) + 1)
        have hab : a < b := lt_min hge (by linarith)
        have hsub : pieceInterval T k.1 ⊆ Ioo a b ∪ {a, b} := fun s hs ↦ by
          rw [pieceInterval_pos_eq T hk_pos] at hs
          rcases eq_or_lt_of_le hs.1.1 with rfl | has
          · exact Or.inr (Or.inl rfl)
          · have hsb : s ≤ b := le_min hs.2.2 hs.1.2.le
            rcases eq_or_lt_of_le hsb with rfl | hlt
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl ⟨has, hlt⟩
        have hc : ContinuousOn v (Ioo a b) := fun s hs ↦ by
          have hs_Icc : s ∈ Icc (-T) T := ⟨by linarith [hs.1], hs.2.le.trans (min_le_left _ _)⟩
          have hno : ∀ j : ℤ, j ≠ 0 → -T < (j : ℝ) → (j : ℝ) < T → s ≠ j := by
            intro j _ _ _ hsj; subst hsj
            have h1_r : (k.1 : ℝ) < j := hs.1
            have h1 : k.1 < j := by exact_mod_cast h1_r
            have h2_r : (j : ℝ) < (k.1 : ℝ) + 1 := hs.2.trans_le (min_le_right T ((k.1 : ℝ) + 1))
            have h2 : j < k.1 + 1 := by exact_mod_cast h2_r
            omega
          exact (hv.1 s hs_Icc hno).mono fun x hx ↦
            ⟨by linarith [hx.1], hx.2.le.trans (min_le_left _ _)⟩
        have ha : ∃ La, Tendsto v (𝓝[>] a) (𝓝 La) := by
          refine ⟨v a, ?_⟩
          have hc1 := hv.2.2 k.1 hk_pos.ne' (by linarith) hge
          exact hc1.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
        have hb : ∃ Lb, Tendsto v (𝓝[<] b) (𝓝 Lb) := by
          rcases le_or_gt ((k.1 : ℝ) + 1) T with hkT | hkT
          · have hb_eq : b = (k.1 : ℝ) + 1 := min_eq_right hkT
            rw [hb_eq]
            have hc1 := hv.2.1 (k.1 + 1) (by omega)
              (by push_cast; linarith) (by push_cast; exact hkT)
            push_cast at hc1; exact hc1
          · have hb_eq : b = T := min_eq_left hkT.le
            rw [hb_eq]
            refine ⟨v T, ?_⟩
            have hno : ∀ j : ℤ, j ≠ 0 → -T < (j : ℝ) → (j : ℝ) < T → T ≠ j := by
              intro j _ _ h1 h2; linarith
            have hc1 := hv.1 T (right_mem_Icc.mpr (by linarith)) hno
            have hmem : Icc (-T) T ∈ 𝓝[<] T := by
              filter_upwards [inter_mem self_mem_nhdsWithin
                (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith : -T < T)))] with x hx
              exact ⟨hx.2.le, hx.1.le⟩
            exact hc1.tendsto.mono_left (nhdsWithin_le_iff.mpr hmem)
        obtain ⟨La, hLa⟩ := ha
        obtain ⟨Lb, hLb⟩ := hb
        exact ((integrableOn_Ioo_of_continuousOn_tendsto hab hc hLa hLb).union
          (integrableOn_finite_pair a b v)).mono_set hsub

/-- Deduces membership in `Ω^1([-T, T])` for an absolutely continuous function `v` whose
a.e. derivative agrees with a piecewise right-continuous representative `w ∈ Λ`. -/
theorem inOmega_one_of_absolutelyContinuous_ae_hasDerivAt {T : ℝ} (hT : 0 < T)
    {v w : ℝ → ℝ} (hv_ac : AbsolutelyContinuousOnInterval v (-T) T)
    (hw_lam : IsPiecewiseRightCont T w)
    (hv_deriv : ∀ᵐ t ∂volume.restrict (Icc (-T) T), HasDerivAt v (w t) t) :
    InOmega 1 T v := by
  have hw_int : IntegrableOn w (Icc (-T) T) := integrableOn_of_isPiecewiseRightCont hT.le hw_lam
  have hv_eq : ∀ t ∈ Icc (-T) T, v t = v (-T) + ∫ s in (-T)..t, w s :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (by linarith : -T ≤ T) hw_int).mp ⟨hv_ac, hv_deriv⟩
  refine ⟨(inSobolevW1_one_iff (by linarith : -T ≤ T)).mpr hv_ac, w, hw_lam,
    fun t ht hno ↦ ?_, ?_⟩
  · simp only [Nat.sub_self, iteratedDerivWithin_zero]
    have h_int : IntervalIntegrable w volume (-T) t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hw_int.mono_set (Icc_subset_Icc_right ht.2))
    have hs : StronglyMeasurableAtFilter w (𝓝[Icc (-T) T] t) :=
      AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hw_int.1 self_mem_nhdsWithin
    have hc : ContinuousWithinAt w (Icc (-T) T) t := hw_lam.1 t ht hno
    have hd := @intervalIntegral.integral_hasDerivWithinAt_right ℝ _ _ _ w (-T) t h_int
      (Icc (-T) T) (Icc (-T) T) (@intervalIntegral.FTCFilter.nhdsIcc t (-T) T ⟨ht⟩) hs hc
    exact ((hd.const_add (v (-T))).congr (fun x hx ↦ hv_eq x hx) (hv_eq t ht))
  · rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hv_deriv] with t hdt ht
    rw [iteratedDerivWithin_one]
    exact (hdt ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by linarith : -T < T) t ht)

/-- Classical-piecewise `Ω^n` solution of the `n`-th order reflection-piecewise boundary value
problem `L_n v(t) + m v(-t) + M v([t]) = σ(t)` a.e. on `[-T, T]`, `V_i(v) = h_i`. -/
@[expose] def IsReflPieceBVPSolution (n : ℕ) (a_coeff : Fin n → ℝ → ℝ)
    (α β : Fin n → Fin n → ℝ) (T m M : ℝ) (σ : ℝ → ℝ) (h_bc : Fin n → ℝ) (v : ℝ → ℝ) : Prop :=
  InOmega n T v ∧
    (∀ᵐ t ∂volume.restrict (Icc (-T) T),
      LinearDiffOp n a_coeff (-T) T v t + m * v (-t) + M * v (truncZero t) = σ t) ∧
    ∀ i : Fin n, TwoPointBC n α β (-T) T v i = h_bc i

/-- Definitional unfolding of `IsReflPieceBVPSolution`. -/
theorem isReflPieceBVPSolution_def (n : ℕ) (a_coeff : Fin n → ℝ → ℝ)
    (α β : Fin n → Fin n → ℝ) (T m M : ℝ) (σ : ℝ → ℝ) (h_bc : Fin n → ℝ) (v : ℝ → ℝ) :
    IsReflPieceBVPSolution n a_coeff α β T m M σ h_bc v ↔
      InOmega n T v ∧
        (∀ᵐ t ∂volume.restrict (Icc (-T) T),
          LinearDiffOp n a_coeff (-T) T v t + m * v (-t) + M * v (truncZero t) = σ t) ∧
        ∀ i : Fin n, TwoPointBC n α β (-T) T v i = h_bc i := Iff.rfl

/-- Axiomatic Green's function `G` for the `n`-th order linear boundary value problem `(L_n, V_i)`
on `J = [a, b]`, using within-set derivatives on `J \ {s}` for off-diagonal partial derivatives and
boundary functionals, and one-sided open intervals `(a, t)`, `(t, b)` for diagonal jump limits. -/
@[expose] def IsGreenFunctionOn (n : ℕ) (a_coeff : Fin n → ℝ → ℝ)
    (α β : Fin n → Fin n → ℝ) (a b : ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  let J := Icc a b
  let diag : Set (ℝ × ℝ) := {p | p.1 = p.2}
  1 ≤ n ∧
  (2 ≤ n → ContDiffOn ℝ (n - 2 : ℕ) (Function.uncurry G) (J ×ˢ J)) ∧
  ContDiffOn ℝ (n : ℕ) (Function.uncurry G) ((J ×ˢ J) \ diag) ∧
  (∀ s ∈ Ioo a b,
    (∀ t ∈ J \ {s},
      iteratedDerivWithin n (fun τ ↦ G τ s) (J \ {s}) t +
        ∑ k : Fin n, a_coeff k t *
          iteratedDerivWithin (n - 1 - k.1) (fun τ ↦ G τ s) (J \ {s}) t = 0) ∧
    ∀ i : Fin n,
      ∑ j : Fin n,
        (α i j * iteratedDerivWithin j.1 (fun τ ↦ G τ s) (J \ {s}) a +
          β i j * iteratedDerivWithin j.1 (fun τ ↦ G τ s) (J \ {s}) b) = 0) ∧
  (∀ t ∈ Ioo a b, ∃ Lminus Lplus : ℝ,
    Tendsto (fun τ ↦ iteratedDerivWithin (n - 1) (fun u ↦ G u t) (Ioo a t) τ)
      (𝓝[<] t) (𝓝 Lminus) ∧
    Tendsto (fun τ ↦ iteratedDerivWithin (n - 1) (fun u ↦ G u t) (Ioo t b) τ)
      (𝓝[>] t) (𝓝 Lplus) ∧
    Tendsto (fun s ↦ iteratedDerivWithin (n - 1) (fun u ↦ G u s) (Ioo a s) t)
      (𝓝[>] t) (𝓝 Lminus) ∧
    Tendsto (fun s ↦ iteratedDerivWithin (n - 1) (fun u ↦ G u s) (Ioo s b) t)
      (𝓝[<] t) (𝓝 Lplus) ∧
    Lplus - Lminus = 1)

/-- Definitional unfolding of `IsGreenFunctionOn`. -/
theorem isGreenFunctionOn_def (n : ℕ) (a_coeff : Fin n → ℝ → ℝ)
    (α β : Fin n → Fin n → ℝ) (a b : ℝ) (G : ℝ → ℝ → ℝ) :
    IsGreenFunctionOn n a_coeff α β a b G ↔
      1 ≤ n ∧
      (2 ≤ n → ContDiffOn ℝ (n - 2 : ℕ) (Function.uncurry G) (Icc a b ×ˢ Icc a b)) ∧
      ContDiffOn ℝ (n : ℕ) (Function.uncurry G) ((Icc a b ×ˢ Icc a b) \ {p | p.1 = p.2}) ∧
      (∀ s ∈ Ioo a b,
        (∀ t ∈ Icc a b \ {s},
          iteratedDerivWithin n (fun τ ↦ G τ s) (Icc a b \ {s}) t +
            ∑ k : Fin n, a_coeff k t *
              iteratedDerivWithin (n - 1 - k.1) (fun τ ↦ G τ s) (Icc a b \ {s}) t = 0) ∧
        ∀ i : Fin n,
          ∑ j : Fin n,
            (α i j * iteratedDerivWithin j.1 (fun τ ↦ G τ s) (Icc a b \ {s}) a +
              β i j * iteratedDerivWithin j.1 (fun τ ↦ G τ s) (Icc a b \ {s}) b) = 0) ∧
      (∀ t ∈ Ioo a b, ∃ Lminus Lplus : ℝ,
        Tendsto (fun τ ↦ iteratedDerivWithin (n - 1) (fun u ↦ G u t) (Ioo a t) τ)
          (𝓝[<] t) (𝓝 Lminus) ∧
        Tendsto (fun τ ↦ iteratedDerivWithin (n - 1) (fun u ↦ G u t) (Ioo t b) τ)
          (𝓝[>] t) (𝓝 Lplus) ∧
        Tendsto (fun s ↦ iteratedDerivWithin (n - 1) (fun u ↦ G u s) (Ioo a s) t)
          (𝓝[>] t) (𝓝 Lminus) ∧
        Tendsto (fun s ↦ iteratedDerivWithin (n - 1) (fun u ↦ G u s) (Ioo s b) t)
          (𝓝[<] t) (𝓝 Lplus) ∧
        Lplus - Lminus = 1) := Iff.rfl

/-- Integral-operator Green's kernel predicate on `[a, b]`: for every `σ ∈ L¹([a, b])`,
`t ↦ ∫_a^b G(t, s) σ(s) ds` solves the homogeneous boundary value problem `(L_n, V_i = 0)` on
`[a, b]`, and any solution of that problem equals `∫_a^b G(t, s) σ(s) ds` everywhere on `[a, b]`. -/
@[expose] def IsGreenKernelFor (n : ℕ) (a_coeff : Fin n → ℝ → ℝ)
    (α β : Fin n → Fin n → ℝ) (a b : ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ σ : ℝ → ℝ, IntegrableOn σ (Icc a b) →
    IsLinearBVPSolution n a_coeff α β a b σ 0 (fun t ↦ ∫ s in a..b, G t s * σ s) ∧
    ∀ v : ℝ → ℝ, IsLinearBVPSolution n a_coeff α β a b σ 0 v →
      ∀ t ∈ Icc a b, v t = ∫ s in a..b, G t s * σ s

/-- Definitional unfolding of `IsGreenKernelFor`. -/
theorem isGreenKernelFor_def (n : ℕ) (a_coeff : Fin n → ℝ → ℝ)
    (α β : Fin n → Fin n → ℝ) (a b : ℝ) (G : ℝ → ℝ → ℝ) :
    IsGreenKernelFor n a_coeff α β a b G ↔
      ∀ σ : ℝ → ℝ, IntegrableOn σ (Icc a b) →
        IsLinearBVPSolution n a_coeff α β a b σ 0 (fun t ↦ ∫ s in a..b, G t s * σ s) ∧
        ∀ v : ℝ → ℝ, IsLinearBVPSolution n a_coeff α β a b σ 0 v →
          ∀ t ∈ Icc a b, v t = ∫ s in a..b, G t s * σ s := Iff.rfl

private lemma ae_ne_Defs (c : ℝ) : ∀ᵐ x : ℝ, x ≠ c := by simp [ae_iff, measure_singleton]

private lemma integrableOn_mul_cont_Defs {a b : ℝ} (hab : a ≤ b) {g f : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hf : IntegrableOn f (Icc a b)) :
    IntervalIntegrable (fun s ↦ g s * f s) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (hf.norm.mul_const (max B 0)).mono'
    ((hg.aestronglyMeasurable measurableSet_Icc).mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left ((hB s hs).trans (le_max_left B 0)) (norm_nonneg _)

private lemma firstOrder_greenFunction_jump_aux {a b lval uval : ℝ} {G L U : ℝ → ℝ → ℝ}
    (hL_cont : ContinuousOn (Function.uncurry L) (Icc a b ×ˢ Icc a b))
    (hU_cont : ContinuousOn (Function.uncurry U) (Icc a b ×ˢ Icc a b))
    (hG_eq : ∀ t s, G t s = if s < t then L t s else U t s)
    (hL_diag : ∀ t, L t t = lval) (hU_diag : ∀ t, U t t = uval) (hdiff : lval - uval = 1)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    ∃ Lminus Lplus : ℝ,
      Tendsto (fun τ ↦ iteratedDerivWithin (1 - 1) (fun u ↦ G u t) (Ioo a t) τ)
        (𝓝[<] t) (𝓝 Lminus) ∧
      Tendsto (fun τ ↦ iteratedDerivWithin (1 - 1) (fun u ↦ G u t) (Ioo t b) τ)
        (𝓝[>] t) (𝓝 Lplus) ∧
      Tendsto (fun s ↦ iteratedDerivWithin (1 - 1) (fun u ↦ G u s) (Ioo a s) t)
        (𝓝[>] t) (𝓝 Lminus) ∧
      Tendsto (fun s ↦ iteratedDerivWithin (1 - 1) (fun u ↦ G u s) (Ioo s b) t)
        (𝓝[<] t) (𝓝 Lplus) ∧
      Lplus - Lminus = 1 := by
  have ht_Icc : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have h1_nhds : 𝓝[<] t ≤ 𝓝[Icc a b] t := nhdsWithin_le_iff.mpr (Filter.mem_of_superset
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1)))
    fun _ h ↦ ⟨h.2.le, h.1.le.trans ht.2.le⟩)
  have h2_nhds : 𝓝[>] t ≤ 𝓝[Icc a b] t := nhdsWithin_le_iff.mpr (Filter.mem_of_superset
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)))
    fun _ h ↦ ⟨ht.1.le.trans h.1.le, h.2.le⟩)
  refine ⟨uval, lval, ?_, ?_, ?_, ?_, hdiff⟩
  · have hcont : ContinuousOn (fun τ ↦ U τ t) (Icc a b) :=
      hU_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hy ↦ ⟨hy, ht_Icc⟩
    have hlim : Tendsto (fun τ ↦ U τ t) (𝓝[<] t) (𝓝 uval) := by
      have h0 := (hcont.continuousWithinAt ht_Icc).tendsto.mono_left h1_nhds
      simpa only [hU_diag t] using h0
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ < t)
    simp only [Nat.sub_self, iteratedDerivWithin_zero, hG_eq]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hτ.le)).symm
  · have hcont : ContinuousOn (fun τ ↦ L τ t) (Icc a b) :=
      hL_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hy ↦ ⟨hy, ht_Icc⟩
    have hlim : Tendsto (fun τ ↦ L τ t) (𝓝[>] t) (𝓝 lval) := by
      have h0 := (hcont.continuousWithinAt ht_Icc).tendsto.mono_left h2_nhds
      simpa only [hL_diag t] using h0
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : t < τ)
    simp only [Nat.sub_self, iteratedDerivWithin_zero, hG_eq]
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hτ h).symm
  · have hcont : ContinuousOn (fun s ↦ U t s) (Icc a b) :=
      hU_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hy ↦ ⟨ht_Icc, hy⟩
    have hlim : Tendsto (fun s ↦ U t s) (𝓝[>] t) (𝓝 uval) := by
      have h0 := (hcont.continuousWithinAt ht_Icc).tendsto.mono_left h2_nhds
      simpa only [hU_diag t] using h0
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    simp only [Nat.sub_self, iteratedDerivWithin_zero, hG_eq]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.le)).symm
  · have hcont : ContinuousOn (fun s ↦ L t s) (Icc a b) :=
      hL_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hy ↦ ⟨ht_Icc, hy⟩
    have hlim : Tendsto (fun s ↦ L t s) (𝓝[<] t) (𝓝 lval) := by
      have h0 := (hcont.continuousWithinAt ht_Icc).tendsto.mono_left h1_nhds
      simpa only [hL_diag t] using h0
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
    simp only [Nat.sub_self, iteratedDerivWithin_zero, hG_eq]
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hs h).symm

/-- Existence and uniqueness of the Green's kernel (and axiomatic Green's function for continuous
`a₀`) for a general first-order linear two-point boundary value problem on `[a, b]`: if the
homogeneous problem has only the trivial solution on `[a, b]`, then there is a unique Green's
kernel `G` solving `(L_1, V_0 = 0)` for all `σ ∈ L¹([a, b])` (and satisfying `IsGreenFunctionOn`
when `a₀` is continuous on `[a, b]`). -/
theorem exists_unique_greenKernel_firstOrder {a₀ : ℝ → ℝ} {α₀ β₀ a b : ℝ} (hab : a < b)
    (ha₀ : IntegrableOn a₀ (Icc a b))
    (huniq : ∀ v : ℝ → ℝ,
      IsLinearBVPSolution 1 (fun _ ↦ a₀) (fun _ _ ↦ α₀) (fun _ _ ↦ β₀) a b 0 0 v →
      EqOn v 0 (Icc a b)) :
    ∃ G : ℝ → ℝ → ℝ,
      IsGreenKernelFor 1 (fun _ ↦ a₀) (fun _ _ ↦ α₀) (fun _ _ ↦ β₀) a b G ∧
      (ContinuousOn a₀ (Icc a b) →
        IsGreenFunctionOn 1 (fun _ ↦ a₀) (fun _ _ ↦ α₀) (fun _ _ ↦ β₀) a b G) ∧
      (∀ G' : ℝ → ℝ → ℝ,
        IsGreenKernelFor 1 (fun _ ↦ a₀) (fun _ _ ↦ α₀) (fun _ _ ↦ β₀) a b G' →
        ∀ t ∈ Icc a b, IntegrableOn (G' t) (Icc a b) →
          G' t =ᵐ[volume.restrict (Icc a b)] G t) := by
  let A : ℝ → ℝ := fun t ↦ ∫ s in a..t, a₀ s
  have ha₀_ii : IntervalIntegrable a₀ volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr ha₀
  have hA_ac : AbsolutelyContinuousOnInterval A a b :=
    ha₀_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hA_cont : ContinuousOn A (Icc a b) := by
    have h1 := hA_ac.continuousOn; rwa [Set.uIcc_of_le hab.le] at h1
  have hA_a : A a = 0 := intervalIntegral.integral_same
  have hEp_cont : ContinuousOn (fun t ↦ Real.exp (A t)) (Icc a b) :=
    Real.continuous_exp.comp_continuousOn hA_cont
  have hexp_ac : ∀ {f : ℝ → ℝ}, AbsolutelyContinuousOnInterval f a b →
      AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (f t)) a b := fun hf ↦
    hf.comp_of_contDiffAt (φ := Real.exp) (fun _ _ ↦ Real.contDiff_exp.contDiffAt)
  have hE_sol : IsLinearBVPSolution 1 (fun _ ↦ a₀) (fun _ _ ↦ α₀) (fun _ _ ↦ β₀) a b 0
      (fun i ↦ TwoPointBC 1 (fun _ _ ↦ α₀) (fun _ _ ↦ β₀) a b (fun t ↦ Real.exp (-A t)) i)
      (fun t ↦ Real.exp (-A t)) := by
    refine ⟨(inSobolevW1_one_iff hab.le).mpr (hexp_ac hA_ac.neg), ?_, fun _ ↦ rfl⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ha₀_ii.ae_hasDerivAt_integral, ae_ne_Defs a, ae_ne_Defs b] with
        t hdJ _ _ ht
    have htu : t ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact ht
    have dA : HasDerivAt A (a₀ t) t := hdJ htu a left_mem_uIcc
    have dE : HasDerivAt (fun x ↦ Real.exp (-A x)) (-a₀ t * Real.exp (-A t)) t := by
      simpa only [Pi.neg_apply, mul_neg, neg_mul, mul_comm (Real.exp (-A t)) (a₀ t)] using
        dA.neg.exp
    rw [linearDiffOp_def, Fin.sum_univ_one]
    simp only [Fin.isValue, Fin.val_zero, Nat.sub_self, iteratedDerivWithin_one, Pi.zero_apply]
    rw [iteratedDerivWithin_zero, dE.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)]
    ring
  have hD_ne : α₀ + β₀ * Real.exp (-A b) ≠ 0 := by
    intro h0
    have hbc_zero : ∀ i : Fin 1,
        TwoPointBC 1 (fun _ _ ↦ α₀) (fun _ _ ↦ β₀) a b (fun t ↦ Real.exp (-A t)) i = 0 := by
      intro i
      rw [twoPointBC_def, Fin.sum_univ_one]
      simp only [Fin.isValue, Fin.val_zero, iteratedDerivWithin_zero, hA_a, neg_zero,
        Real.exp_zero, mul_one]
      exact h0
    have h0sol : IsLinearBVPSolution 1 (fun _ ↦ a₀) (fun _ _ ↦ α₀) (fun _ _ ↦ β₀) a b 0 0
        (fun t ↦ Real.exp (-A t)) :=
      ⟨hE_sol.1, hE_sol.2.1, fun i ↦ (hE_sol.2.2 i).trans (hbc_zero i)⟩
    have heq := huniq _ h0sol (left_mem_Icc.mpr hab.le)
    simp only [Pi.zero_apply, hA_a, neg_zero, Real.exp_zero] at heq
    exact one_ne_zero heq
  let D : ℝ := α₀ + β₀ * Real.exp (-A b)
  let G : ℝ → ℝ → ℝ := fun t s ↦
    if s < t then (α₀ / D) * Real.exp (A s - A t)
    else -(β₀ * Real.exp (-A b) / D) * Real.exp (A s - A t)
  have hG_int_of_t : ∀ t ∈ Icc a b, IntegrableOn (G t) (Icc a b) := fun t _ ↦ by
    let μ := volume.restrict (Icc a b)
    obtain ⟨Be, hBe⟩ := isCompact_Icc.exists_bound_of_continuousOn hEp_cont
    have hc1 : ContinuousOn (fun s ↦ (α₀ / D) * Real.exp (-A t) * Real.exp (A s)) (Icc a b) :=
      continuousOn_const.mul hEp_cont
    have hc2 : ContinuousOn
        (fun s ↦ (-(β₀ * Real.exp (-A b) / D)) * Real.exp (-A t) * Real.exp (A s)) (Icc a b) :=
      continuousOn_const.mul hEp_cont
    have hm1 : AEStronglyMeasurable (fun s ↦ (α₀ / D) * Real.exp (-A t) * Real.exp (A s))
        (μ.restrict (Iio t)) :=
      (hc1.aestronglyMeasurable measurableSet_Icc).mono_measure Measure.restrict_le_self
    have hm2 : AEStronglyMeasurable
        (fun s ↦ (-(β₀ * Real.exp (-A b) / D)) * Real.exp (-A t) * Real.exp (A s))
        (μ.restrict (Iio t)ᶜ) :=
      (hc2.aestronglyMeasurable measurableSet_Icc).mono_measure Measure.restrict_le_self
    have hcongr_piece : (fun s ↦ G t s) = (Iio t).piecewise
        (fun s ↦ (α₀ / D) * Real.exp (-A t) * Real.exp (A s))
        (fun s ↦ (-(β₀ * Real.exp (-A b) / D)) * Real.exp (-A t) * Real.exp (A s)) := by
      ext s; by_cases hs : s < t
      · rw [Set.piecewise_eq_of_mem _ _ _ (mem_Iio.mpr hs)]
        dsimp only [G]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]
        simp only [Real.exp_sub, Real.exp_neg]; ring
      · rw [Set.piecewise_eq_of_notMem _ _ _ (mem_Iio.not.mpr hs)]
        dsimp only [G]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
        simp only [Real.exp_sub, Real.exp_neg]; ring
    have hmG : AEStronglyMeasurable (fun s ↦ G t s) μ := by
      rw [hcongr_piece]; exact hm1.piecewise measurableSet_Iio.nullMeasurableSet hm2
    let C₀ : ℝ := max (|α₀ / D| * Real.exp (-A t) * max Be 0)
      (|β₀ * Real.exp (-A b) / D| * Real.exp (-A t) * max Be 0)
    refine (integrableOn_const (C := C₀) measure_Icc_lt_top.ne).mono' hmG ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs]; dsimp only [G]
    split_ifs
    · have h1 : (α₀ / D) * Real.exp (A s - A t) =
          (α₀ / D) * Real.exp (-A t) * Real.exp (A s) := by
        simp only [Real.exp_sub, Real.exp_neg]; ring
      rw [h1, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hBe s hs) |>.trans
        (le_max_left _ _)) (by positivity)).trans (le_max_left _ _)
    · have h2 : (-(β₀ * Real.exp (-A b) / D)) * Real.exp (A s - A t) =
          (-(β₀ * Real.exp (-A b) / D)) * Real.exp (-A t) * Real.exp (A s) := by
        simp only [Real.exp_sub, Real.exp_neg]; ring
      rw [h2, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hBe s hs) |>.trans
        (le_max_left _ _)) (by positivity)).trans (le_max_right _ _)
  have hG_ker : IsGreenKernelFor 1 (fun _ ↦ a₀) (fun _ _ ↦ α₀) (fun _ _ ↦ β₀) a b G := by
    intro σ hσ
    have hExp_σ_ii : IntervalIntegrable (fun s ↦ Real.exp (A s) * σ s) volume a b :=
      integrableOn_mul_cont_Defs hab.le hEp_cont hσ
    let I : ℝ → ℝ := fun t ↦ ∫ s in a..t, Real.exp (A s) * σ s
    let C : ℝ := ∫ s in a..b, Real.exp (A s) * σ s
    let W : ℝ → ℝ := fun t ↦
      Real.exp (-A t) * (I t - (β₀ * Real.exp (-A b) / D) * C)
    have hW_eq : ∀ t ∈ Icc a b, (∫ s in a..b, G t s * σ s) = W t := fun t ht ↦ by
      have hsub1 : IntervalIntegrable (fun s ↦ Real.exp (A s) * σ s) volume a t :=
        hExp_σ_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab.le ▸ ht))
      have hsub2 : IntervalIntegrable (fun s ↦ Real.exp (A s) * σ s) volume t b :=
        hExp_σ_ii.mono_set (uIcc_subset_uIcc (uIcc_of_le hab.le ▸ ht) right_mem_uIcc)
      have hG_ii : IntervalIntegrable (fun s ↦ G t s * σ s) volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
        obtain ⟨Be, hBe⟩ := isCompact_Icc.exists_bound_of_continuousOn hEp_cont
        let C₀ : ℝ := max (|α₀ / D| * Real.exp (-A t) * max Be 0)
          (|β₀ * Real.exp (-A b) / D| * Real.exp (-A t) * max Be 0)
        refine (hσ.norm.mul_const C₀).mono'
          ((hG_int_of_t t ht).aestronglyMeasurable.mul hσ.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [norm_mul, mul_comm]; simp only [Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        dsimp only [G]
        split_ifs
        · have h1 : (α₀ / D) * Real.exp (A s - A t) =
              (α₀ / D) * Real.exp (-A t) * Real.exp (A s) := by
            simp only [Real.exp_sub, Real.exp_neg]; ring
          rw [h1, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
          exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hBe s hs) |>.trans
            (le_max_left _ _)) (by positivity)).trans (le_max_left _ _)
        · have h2 : (-(β₀ * Real.exp (-A b) / D)) * Real.exp (A s - A t) =
              (-(β₀ * Real.exp (-A b) / D)) * Real.exp (-A t) * Real.exp (A s) := by
            simp only [Real.exp_sub, Real.exp_neg]; ring
          rw [h2, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
            abs_of_pos (Real.exp_pos _)]
          exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hBe s hs) |>.trans
            (le_max_left _ _)) (by positivity)).trans (le_max_right _ _)
      have hi1 := hG_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab.le ▸ ht))
      have hi2 := hG_ii.mono_set (uIcc_subset_uIcc (uIcc_of_le hab.le ▸ ht) right_mem_uIcc)
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hleft : (∫ s in a..t, G t s * σ s) =
          ((α₀ / D) * Real.exp (-A t)) * I t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_ne_Defs t] with s hne hs
        rw [uIoc_of_le ht.1] at hs
        have hlt : s < t := lt_of_le_of_ne hs.2 hne
        simp only [G, hlt, ↓reduceIte, Real.exp_sub, Real.exp_neg]; ring
      have hright : (∫ s in t..b, G t s * σ s) =
          (-(β₀ * Real.exp (-A b) / D) * Real.exp (-A t)) * (C - I t) := by
        rw [show C - I t = ∫ s in t..b, Real.exp (A s) * σ s by
          dsimp only [C, I]
          linarith [intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2],
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le ht.2] at hs
        have hle : t ≤ s := hs.1.le
        simp only [G, not_lt.mpr hle, ↓reduceIte, Real.exp_sub, Real.exp_neg]; ring
      rw [hleft, hright]; dsimp only [W]
      have hsum : (α₀ / D) + (β₀ * Real.exp (-A b) / D) = 1 := by
        dsimp only [D]; field_simp [hD_ne]
      linear_combination (Real.exp (-A t) * I t) * hsum
    have hW_ac : AbsolutelyContinuousOnInterval W a b :=
      (hexp_ac hA_ac.neg).mul ((hExp_σ_ii.absolutelyContinuousOnInterval_intervalIntegral'
        left_mem_uIcc).sub (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval)
    have hW_sol : IsLinearBVPSolution 1 (fun _ ↦ a₀) (fun _ _ ↦ α₀) (fun _ _ ↦ β₀) a b σ 0
        (fun t ↦ ∫ s in a..b, G t s * σ s) := by
      refine ⟨(inSobolevW1_one_iff hab.le).mpr (hW_ac.congr fun t ht ↦ ?_), ?_, fun i ↦ ?_⟩
      · rw [uIcc_of_le hab.le] at ht; exact (hW_eq t ht).symm
      · rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [ha₀_ii.ae_hasDerivAt_integral, hExp_σ_ii.ae_hasDerivAt_integral,
          ae_ne_Defs a, ae_ne_Defs b] with t hdA hdI hta htb ht
        have htu : t ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact ht
        have dA : HasDerivAt A (a₀ t) t := hdA htu a left_mem_uIcc
        have dI : HasDerivAt I (Real.exp (A t) * σ t) t := hdI htu a left_mem_uIcc
        have dW : HasDerivAt W (σ t - a₀ t * W t) t := by
          refine ((dA.neg.exp).mul (dI.sub_const _)).congr_deriv ?_
          have h1 : Real.exp (-A t) * Real.exp (A t) = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          dsimp only [W]; linear_combination (σ t) * h1
        have dG : HasDerivAt (fun x ↦ ∫ s in a..b, G x s * σ s)
            (σ t - a₀ t * ∫ s in a..b, G t s * σ s) t :=
          (dW.congr_of_eventuallyEq (Eventually.mono
            (Ioo_mem_nhds (ht.1.lt_of_ne' hta) (ht.2.lt_of_ne htb))
            fun _ hx ↦ hW_eq _ (Ioo_subset_Icc_self hx))).congr_deriv (by rw [hW_eq t ht])
        rw [linearDiffOp_def, Fin.sum_univ_one]
        simp only [Fin.isValue, Fin.val_zero, Nat.sub_self, iteratedDerivWithin_one]
        rw [iteratedDerivWithin_zero, dG.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)]
        ring
      · rw [twoPointBC_def, Fin.sum_univ_one]
        simp only [Fin.isValue, Fin.val_zero, Pi.zero_apply, iteratedDerivWithin_zero]
        rw [hW_eq a (left_mem_Icc.mpr hab.le), hW_eq b (right_mem_Icc.mpr hab.le)]
        dsimp only [W, I, C]; rw [intervalIntegral.integral_same, hA_a, neg_zero, Real.exp_zero]
        have h_eq : α₀ * (1 * (0 - β₀ * Real.exp (-A b) / D * C)) +
            β₀ * (Real.exp (-A b) * (C - β₀ * Real.exp (-A b) / D * C)) =
            C * β₀ * Real.exp (-A b) * (1 - (α₀ / D + β₀ * Real.exp (-A b) / D)) := by ring
        rw [h_eq, show α₀ / D + β₀ * Real.exp (-A b) / D = 1 by dsimp only [D]; field_simp [hD_ne],
          sub_self, mul_zero]
    refine ⟨hW_sol, fun v hv t ht ↦ ?_⟩
    let u : ℝ → ℝ := fun x ↦ v x - ∫ s in a..b, G x s * σ s
    have hu_ac : AbsolutelyContinuousOnInterval u a b :=
      ((inSobolevW1_one_iff hab.le).mp hv.1).sub
        ((inSobolevW1_one_iff hab.le).mp hW_sol.1)
    have hu_sol : IsLinearBVPSolution 1 (fun _ ↦ a₀) (fun _ _ ↦ α₀) (fun _ _ ↦ β₀) a b 0 0 u := by
      refine ⟨(inSobolevW1_one_iff hab.le).mpr hu_ac, ?_, fun i ↦ ?_⟩
      · have hv_diff := ((inSobolevW1_one_iff hab.le).mp hv.1).ae_differentiableAt
        have hw_diff := ((inSobolevW1_one_iff hab.le).mp hW_sol.1).ae_differentiableAt
        rw [uIcc_of_le hab.le] at hv_diff hw_diff
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hv.2.1,
          (ae_restrict_iff' measurableSet_Icc).mp hW_sol.2.1,
          hv_diff, hw_diff, ae_ne_Defs a, ae_ne_Defs b] with x hx1 hx2 hdv hdw hxa hxb hx
        have h1 := hx1 hx; have h2 := hx2 hx
        have hdv1 := hdv (Ioo_subset_Icc_self ⟨hx.1.lt_of_ne' hxa, hx.2.lt_of_ne hxb⟩)
        have hdw1 := hdw (Ioo_subset_Icc_self ⟨hx.1.lt_of_ne' hxa, hx.2.lt_of_ne hxb⟩)
        have hd_sub : HasDerivAt u (deriv v x - deriv (fun y ↦ ∫ s in a..b, G y s * σ s) x) x :=
          (hdv1.hasDerivAt).sub (hdw1.hasDerivAt)
        have hud : derivWithin u (Icc a b) x =
            derivWithin v (Icc a b) x -
              derivWithin (fun y ↦ ∫ s in a..b, G y s * σ s) (Icc a b) x := by
          rw [hd_sub.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx),
            hdv1.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx),
            hdw1.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)]
        rw [linearDiffOp_def, Fin.sum_univ_one] at h1 h2 ⊢
        simp only [Fin.isValue, Fin.val_zero, Nat.sub_self, iteratedDerivWithin_one,
          iteratedDerivWithin_zero, Pi.zero_apply] at h1 h2 ⊢
        rw [hud]; dsimp only [u]; linarith [h1, h2]
      · have hbc1 := hv.2.2 i; have hbc2 := hW_sol.2.2 i
        rw [twoPointBC_def, Fin.sum_univ_one] at hbc1 hbc2 ⊢
        simp only [Fin.isValue, Fin.val_zero, Pi.zero_apply, iteratedDerivWithin_zero]
          at hbc1 hbc2 ⊢
        dsimp only [u]; linarith [hbc1, hbc2]
    have hu0 := huniq u hu_sol ht
    exact sub_eq_zero.mp hu0
  refine ⟨G, hG_ker, fun ha₀_cont ↦ ?_, fun G' hG' t ht hG'_int ↦ ?_⟩
  · have hA_d : ∀ t ∈ Icc a b, HasDerivWithinAt A (a₀ t) (Icc a b) t := fun t ht ↦ by
      have ht_u : t ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact ht
      have h_int : IntervalIntegrable a₀ volume a t :=
        ha₀_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc ht_u)
      have hs : StronglyMeasurableAtFilter a₀ (𝓝[Icc a b] t) :=
        ha₀_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
      have hc : ContinuousWithinAt a₀ (Icc a b) t := ha₀_cont t ht
      exact @intervalIntegral.integral_hasDerivWithinAt_right ℝ _ _ _ a₀ a t h_int
        (Icc a b) (Icc a b) (@intervalIntegral.FTCFilter.nhdsIcc t a b ⟨ht⟩) hs hc
    have hA_cd : ContDiffOn ℝ 1 A (Icc a b) := by
      rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)]
      refine ⟨fun t ht ↦ (hA_d t ht).differentiableWithinAt,
        ContinuousOn.congr ha₀_cont fun t ht ↦ ?_⟩
      exact (hA_d t ht).derivWithin (uniqueDiffOn_Icc hab t ht)
    let L : ℝ → ℝ → ℝ := fun t s ↦ (α₀ / D) * Real.exp (A s - A t)
    let U : ℝ → ℝ → ℝ := fun t s ↦ -(β₀ * Real.exp (-A b) / D) * Real.exp (A s - A t)
    have hL_cd : ContDiffOn ℝ 1 (Function.uncurry L) (Icc a b ×ˢ Icc a b) := by
      have hsub : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ A p.2 - A p.1) (Icc a b ×ˢ Icc a b) :=
        (hA_cd.comp (contDiff_snd.contDiffOn (s := Icc a b ×ˢ Icc a b)) fun _ h ↦ h.2).sub
          (hA_cd.comp (contDiff_fst.contDiffOn (s := Icc a b ×ˢ Icc a b)) fun _ h ↦ h.1)
      exact contDiffOn_const.mul hsub.exp
    have hU_cd : ContDiffOn ℝ 1 (Function.uncurry U) (Icc a b ×ˢ Icc a b) := by
      have hsub : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ A p.2 - A p.1) (Icc a b ×ˢ Icc a b) :=
        (hA_cd.comp (contDiff_snd.contDiffOn (s := Icc a b ×ˢ Icc a b)) fun _ h ↦ h.2).sub
          (hA_cd.comp (contDiff_fst.contDiffOn (s := Icc a b ×ˢ Icc a b)) fun _ h ↦ h.1)
      exact contDiffOn_const.mul hsub.exp
    refine ⟨le_rfl, fun h2 ↦ absurd h2 (by decide), ?_, fun s hs ↦ ?_, fun t ht ↦ ?_⟩
    · rintro ⟨t, s⟩ ⟨hts, hne⟩
      rcases lt_or_gt_of_ne hne with hts' | hst'
      · have hev : Function.uncurry G =ᶠ[𝓝[(Icc a b ×ˢ Icc a b) \ {p | p.1 = p.2}] (t, s)]
            Function.uncurry U := mem_nhdsWithin.mpr
          ⟨{q : ℝ × ℝ | q.1 < q.2}, isOpen_lt continuous_fst continuous_snd, hts', by
            rintro ⟨q1, q2⟩ hq
            have hq1 : q1 < q2 := hq.1
            exact ite_eq_right_iff.mpr fun h ↦ absurd (hq1.trans h) (lt_irrefl _)⟩
        have heq0 : Function.uncurry G (t, s) = Function.uncurry U (t, s) :=
          ite_eq_right_iff.mpr fun h ↦ absurd (hts'.trans h) (lt_irrefl _)
        exact ((hU_cd ⟨t, s⟩ hts).mono Set.sdiff_subset).congr_of_eventuallyEq hev heq0
      · have hev : Function.uncurry G =ᶠ[𝓝[(Icc a b ×ˢ Icc a b) \ {p | p.1 = p.2}] (t, s)]
            Function.uncurry L := mem_nhdsWithin.mpr
          ⟨{q : ℝ × ℝ | q.2 < q.1}, isOpen_lt continuous_snd continuous_fst, hst', by
            rintro ⟨q1, q2⟩ hq
            have hq1 : q2 < q1 := hq.1
            exact ite_eq_left_iff.mpr fun h ↦ absurd hq1 h⟩
        have heq0 : Function.uncurry G (t, s) = Function.uncurry L (t, s) :=
          ite_eq_left_iff.mpr fun h ↦ absurd hst' h
        exact ((hL_cd ⟨t, s⟩ hts).mono Set.sdiff_subset).congr_of_eventuallyEq hev heq0
    · have ud_sdiff : ∀ t ∈ Icc a b \ {s}, UniqueDiffWithinAt ℝ (Icc a b \ {s}) t := fun t ht ↦
        (uniqueDiffOn_Icc hab t ht.1).mono_nhds (by
          rw [nhdsWithin_le_iff]
          exact Filter.mem_of_superset (inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds ht.2))) fun z hz ↦ ⟨hz.1, hz.2⟩)
      have hder_L : ∀ t ∈ Icc a b, HasDerivWithinAt (fun τ ↦ L τ s) (-a₀ t * L t s) (Icc a b) t :=
        fun t ht ↦ by
          have hd := ((hA_d t ht).const_sub (A s)).exp.const_mul (α₀ / D)
          refine hd.congr_deriv ?_; dsimp only [L]; ring
      have hder_U : ∀ t ∈ Icc a b, HasDerivWithinAt (fun τ ↦ U τ s) (-a₀ t * U t s) (Icc a b) t :=
        fun t ht ↦ by
          have hd := ((hA_d t ht).const_sub (A s)).exp.const_mul (-(β₀ * Real.exp (-A b) / D))
          refine hd.congr_deriv ?_; dsimp only [U]; ring
      have hder_G : ∀ t ∈ Icc a b \ {s},
          HasDerivWithinAt (fun τ ↦ G τ s) (-a₀ t * G t s) (Icc a b \ {s}) t := fun t ht ↦ by
        rcases lt_or_gt_of_ne ht.2 with hts' | hst'
        · have hev : (fun τ ↦ G τ s) =ᶠ[𝓝[Icc a b \ {s}] t] fun τ ↦ U τ s := mem_nhdsWithin.mpr
            ⟨Iio s, isOpen_Iio, hts', fun τ hτ ↦
              ite_eq_right_iff.mpr fun h ↦ absurd (lt_trans h hτ.1) (lt_irrefl _)⟩
          have heq0 : G t s = U t s :=
            ite_eq_right_iff.mpr fun h ↦ absurd (lt_trans h hts') (lt_irrefl _)
          rw [heq0]
          exact ((hder_U t ht.1).mono Set.sdiff_subset).congr_of_eventuallyEq hev heq0
        · have hev : (fun τ ↦ G τ s) =ᶠ[𝓝[Icc a b \ {s}] t] fun τ ↦ L τ s := mem_nhdsWithin.mpr
            ⟨Ioi s, isOpen_Ioi, hst', fun τ hτ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hτ.1 h⟩
          have heq0 : G t s = L t s := ite_eq_left_iff.mpr fun h ↦ absurd hst' h
          rw [heq0]
          exact ((hder_L t ht.1).mono Set.sdiff_subset).congr_of_eventuallyEq hev heq0
      refine ⟨fun t ht ↦ ?_, fun i ↦ ?_⟩
      · rw [Fin.sum_univ_one]
        simp only [Fin.isValue, Fin.val_zero, Nat.sub_self, iteratedDerivWithin_one,
          iteratedDerivWithin_zero]
        rw [(hder_G t ht).derivWithin (ud_sdiff t ht)]; ring
      · rw [Fin.sum_univ_one]
        simp only [Fin.isValue, Fin.val_zero, iteratedDerivWithin_zero]
        dsimp only [G]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd hs.1.le (not_le.mpr h)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hs.2 h), hA_a, sub_zero,
          Real.exp_sub, Real.exp_neg]
        ring
    · exact @firstOrder_greenFunction_jump_aux a b (α₀ / D) (-(β₀ * Real.exp (-A b) / D)) G L U
        hL_cd.continuousOn hU_cd.continuousOn (fun _ _ ↦ rfl)
        (fun τ ↦ by simp only [L, sub_self, Real.exp_zero, mul_one])
        (fun τ ↦ by simp only [U, sub_self, Real.exp_zero, mul_one])
        (by dsimp only [D]; field_simp [hD_ne]; ring) t ht
  · let μ := volume.restrict (Icc a b)
    have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ ↦ hG'_int.integrableOn) (fun _ _ _ ↦ (hG_int_of_t t ht).integrableOn)
      fun E hE _ ↦ ?_
    let σ : ℝ → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
    have hσ : IntegrableOn σ (Icc a b) := (integrableOn_const measure_Icc_lt_top.ne).indicator hE
    have h1 := (hG_ker σ hσ).2 _ (hG' σ hσ).1 t ht
    have hInd : ∀ f : ℝ → ℝ, Set.EqOn (fun s ↦ f s * σ s) (E.indicator f) (Icc a b) :=
      fun f s _ ↦ by
        by_cases hs : s ∈ E
        · simp [σ, hs]
        · simp [σ, hs]
    have hL_eq : (∫ s in a..b, G' t s * σ s) = ∫ s in Icc a b ∩ E, G' t s := by
      rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
        setIntegral_congr_fun measurableSet_Icc (hInd (G' t)), setIntegral_indicator hE]
    have hR_eq : (∫ s in a..b, G t s * σ s) = ∫ s in Icc a b ∩ E, G t s := by
      rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
        setIntegral_congr_fun measurableSet_Icc (hInd (G t)), setIntegral_indicator hE]
    have hL2 : (∫ s in E, G' t s ∂μ) = ∫ s in Icc a b ∩ E, G' t s := by
      rw [Measure.restrict_restrict hE, Set.inter_comm]
    have hR2 : (∫ s in E, G t s ∂μ) = ∫ s in Icc a b ∩ E, G t s := by
      rw [Measure.restrict_restrict hE, Set.inter_comm]
    rw [hL2, hR2, ← hL_eq, ← hR_eq, h1]

end

end Papers.arxiv_2501_11652
