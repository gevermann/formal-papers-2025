module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaranjan Pradhan and Madan Mohan Soren,
   "Weighted approximation By Max-product Kantrovich type Exponential Sampling Series",
   arXiv:2504.19668 (2025-04-28), https://arxiv.org/abs/2504.19668.
   Original paper copyright (c) 2025 Satyaranjan Pradhan and Madan Mohan Soren, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.UniformSpace.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic Weighted Function Spaces and Modulus of Continuity

This module formalizes the logarithmic weight `w(z) = 1 / (1 + log^2 z)`, the weighted spaces
`𝓑^w(ℝ₊)`, `𝓥^w(ℝ₊)`, and `𝓥^w_+(ℝ₊)` of functions on `(0, ∞)`, the weighted logarithmic
modulus of continuity `ϒ(h, ρ)` (Definition 2.1), and its five fundamental properties (Lemma 2.2)
from Section 2 of Satyaranjan Pradhan and Madan Mohan Soren, *"Weighted approximation By
Max-product Kantrovich type Exponential Sampling Series"* (`arXiv:2504.19668v1`).

## Main declarations

- `logWeight`, `logWeight_def`, `logWeight_apply`, `logWeight_pos`, `logWeight_le_one`,
  `logWeight_exp`, `inv_logWeight`: logarithmic weight `w(z) = 1 / (1 + Real.log z ^ 2)`.
- `IsLogUniformContinuous`, `isLogUniformContinuous_iff_uniformContinuous_comp_exp`,
  `IsBoundedOnPos`, `IsLogUnifContBounded`, `IsLogUnifContBoundedNonneg`: unweighted spaces
  on `(0, ∞)`.
- `IsWeightedBounded`, `weightedNorm`, `weightedNorm_nonneg`, `logWeight_mul_abs_le_weightedNorm`,
  `weightedNorm_le`, `weightedNorm_add_le`, `weightedNorm_smul`: the weighted space `𝓑^w(ℝ₊)`
  and norm `‖h‖_w`.
- `IsWeightedLogUnifCont`, `IsWeightedLogUnifContNonneg`,
  `isWeightedBounded_of_isWeightedLogUnifCont`, `continuousOn_of_isWeightedLogUnifCont`:
  the weighted spaces `𝓥^w(ℝ₊)` and `𝓥^w_+(ℝ₊)`.
- `weightedLogModulus`, `weightedLogModulus_nonneg`, `weightedLogModulus_mono`,
  `weightedLogModulus_le_three_mul_weightedNorm`, `weightedLogModulus_mul_le`,
  `abs_sub_le_weightedLogModulus`, `tendsto_weightedLogModulus_zero`: Definition 2.1 and
  Lemma 2.2 (1)--(5).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.19668v1`, Section 2):
- Function spaces `𝓑(ℝ₊)`, `𝓥(ℝ₊)`, `𝓥_+(ℝ₊)`, `𝓑^w(ℝ₊)`, `𝓥^w(ℝ₊)`, `𝓥^w_+(ℝ₊)` and norm
  `‖h‖_w` (`main.tex` lines 154--168).
- Definition 2.1 (`main.tex` lines 170--175): `weightedLogModulus`.
- Lemma 2.2 (`main.tex` lines 177--188): `weightedLogModulus_mono`,
  `weightedLogModulus_le_three_mul_weightedNorm`, `weightedLogModulus_mul_le`,
  `abs_sub_le_weightedLogModulus`, `tendsto_weightedLogModulus_zero`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2504_19668

/-! ### Logarithmic weight `w(z) = 1 / (1 + Real.log z ^ 2)` -/

/-- The logarithmic weight `w(z) = 1 / (1 + Real.log z ^ 2)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def logWeight (z : ℝ) : ℝ := 1 / (1 + Real.log z ^ 2)

/-- Function-level unfolding equation for `logWeight`. -/
theorem logWeight_def : logWeight = fun z ↦ 1 / (1 + Real.log z ^ 2) := by rfl

@[simp, grind =]
theorem logWeight_apply (z : ℝ) : logWeight z = 1 / (1 + Real.log z ^ 2) := by rfl

/-- `logWeight z` is strictly positive for every `z : ℝ`. -/
theorem logWeight_pos (z : ℝ) : 0 < logWeight z := by
  rw [logWeight_apply]; positivity

/-- `logWeight z ≤ 1` for every `z : ℝ`. -/
theorem logWeight_le_one (z : ℝ) : logWeight z ≤ 1 := by
  rw [logWeight_apply]
  exact div_le_one_of_le₀ (by linarith [sq_nonneg (Real.log z)]) (by positivity)

/-- Evaluation of `logWeight` at `1`. -/
theorem logWeight_one : logWeight 1 = 1 := by simp [logWeight_apply]

/-- Evaluation of `logWeight` along `Real.exp x`. -/
theorem logWeight_exp (x : ℝ) : logWeight (Real.exp x) = 1 / (1 + x ^ 2) := by
  simp [logWeight_apply]

/-- Reciprocal identity `(logWeight z)⁻¹ = 1 + Real.log z ^ 2`. -/
theorem inv_logWeight (z : ℝ) : (logWeight z)⁻¹ = 1 + Real.log z ^ 2 := by
  rw [logWeight_apply, one_div, inv_inv]

/-- `logWeight` is continuous on `(0, ∞)`. -/
theorem continuousOn_logWeight : ContinuousOn logWeight (Ioi 0) := by
  rw [logWeight_def]
  exact continuousOn_const.div
    (continuousOn_const.add
      ((Real.continuousOn_log.mono fun _ hz ↦ (mem_Ioi.mp hz).ne').pow 2))
    fun z _ ↦ by dsimp; positivity

/-! ### Log-uniformly continuous and bounded spaces on `(0, ∞)` -/

/-- A function `h : ℝ → ℝ` is log-uniformly continuous on `(0, ∞)` if for every `ε > 0` there is
`ρ > 0` such that `|Real.log z₁ - Real.log z₂| ≤ ρ` implies `|h z₁ - h z₂| < ε` for `z₁, z₂ > 0`. -/
@[expose, nolint defsWithUnderscore]
def IsLogUniformContinuous (h : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ ρ > 0, ∀ z₁ > 0, ∀ z₂ > 0,
    |Real.log z₁ - Real.log z₂| ≤ ρ → |h z₁ - h z₂| < ε

/-- Log-uniform continuity of `h` on `(0, ∞)` is equivalent to uniform continuity of
`x ↦ h (Real.exp x)` on `ℝ`. -/
theorem isLogUniformContinuous_iff_uniformContinuous_comp_exp (h : ℝ → ℝ) :
    IsLogUniformContinuous h ↔ UniformContinuous (fun x : ℝ ↦ h (Real.exp x)) := by
  rw [Metric.uniformContinuous_iff]
  constructor
  · intro hh ε hε
    obtain ⟨ρ, hρ, hbound⟩ := hh ε hε
    refine ⟨ρ, hρ, fun {x₁ x₂} hx ↦ ?_⟩
    rw [Real.dist_eq] at hx ⊢
    have hlog : |Real.log (Real.exp x₁) - Real.log (Real.exp x₂)| ≤ ρ := by
      simpa only [Real.log_exp] using hx.le
    exact hbound (Real.exp x₁) (Real.exp_pos x₁) (Real.exp x₂) (Real.exp_pos x₂) hlog
  · intro hh ε hε
    obtain ⟨δ, hδ, hbound⟩ := hh ε hε
    refine ⟨δ / 2, half_pos hδ, fun z₁ hz₁ z₂ hz₂ hlog ↦ ?_⟩
    have hlt : dist (Real.log z₁) (Real.log z₂) < δ := by
      rw [Real.dist_eq]; linarith
    have hres := hbound hlt
    rwa [Real.dist_eq, Real.exp_log hz₁, Real.exp_log hz₂] at hres

/-- Bounded functions `𝓑(ℝ₊)` on `(0, ∞)`. -/
@[expose, nolint defsWithUnderscore]
def IsBoundedOnPos (h : ℝ → ℝ) : Prop :=
  ∃ K > 0, ∀ z > 0, |h z| ≤ K

/-- Log-uniformly continuous and bounded functions `𝓥(ℝ₊)` on `(0, ∞)`. -/
@[expose, nolint defsWithUnderscore]
def IsLogUnifContBounded (h : ℝ → ℝ) : Prop :=
  IsLogUniformContinuous h ∧ IsBoundedOnPos h

/-- Nonnegative log-uniformly continuous and bounded functions `𝓥_+(ℝ₊)` on `(0, ∞)`. -/
@[expose, nolint defsWithUnderscore]
def IsLogUnifContBoundedNonneg (h : ℝ → ℝ) : Prop :=
  IsLogUnifContBounded h ∧ ∀ z > 0, 0 ≤ h z

/-! ### Weighted spaces `𝓑^w(ℝ₊)`, `𝓥^w(ℝ₊)`, `𝓥^w_+(ℝ₊)` and weighted norm `‖h‖_w` -/

/-- Weighted boundedness `h ∈ 𝓑^w(ℝ₊)`: there exists `K > 0` with `logWeight z * |h z| ≤ K` for
all `z > 0`. -/
@[expose, nolint defsWithUnderscore]
def IsWeightedBounded (h : ℝ → ℝ) : Prop :=
  ∃ K > 0, ∀ z > 0, logWeight z * |h z| ≤ K

/-- Every bounded function on `(0, ∞)` belongs to `𝓑^w(ℝ₊)`. -/
theorem isWeightedBounded_of_isBoundedOnPos {h : ℝ → ℝ} (hh : IsBoundedOnPos h) :
    IsWeightedBounded h := by
  obtain ⟨K, hK, hb⟩ := hh
  refine ⟨K, hK, fun z hz ↦ ?_⟩
  calc
    logWeight z * |h z| ≤ 1 * |h z| :=
      mul_le_mul_of_nonneg_right (logWeight_le_one z) (abs_nonneg _)
    _ = |h z| := one_mul _
    _ ≤ K := hb z hz

/-- Weighted supremum norm `‖h‖_w = sup_{z > 0} w(z) |h(z)|`. -/
@[nolint defsWithUnderscore]
noncomputable def weightedNorm (h : ℝ → ℝ) : ℝ :=
  sSup ((fun z : ℝ ↦ logWeight z * |h z|) '' Ioi 0)

/-- Definitional unfolding lemma for `weightedNorm`. -/
theorem weightedNorm_def (h : ℝ → ℝ) :
    weightedNorm h = sSup ((fun z : ℝ ↦ logWeight z * |h z|) '' Ioi 0) := by rfl

private lemma weightedNorm_image_nonempty (h : ℝ → ℝ) :
    ((fun z : ℝ ↦ logWeight z * |h z|) '' Ioi 0).Nonempty :=
  ⟨logWeight 1 * |h 1|, 1, zero_lt_one, rfl⟩

private lemma weightedNorm_image_bddAbove {h : ℝ → ℝ} (hh : IsWeightedBounded h) :
    BddAbove ((fun z : ℝ ↦ logWeight z * |h z|) '' Ioi 0) := by
  obtain ⟨K, _, hK⟩ := hh
  exact ⟨K, forall_mem_image.mpr fun z hz ↦ hK z hz⟩

/-- Nonnegativity of `weightedNorm h`. -/
theorem weightedNorm_nonneg (h : ℝ → ℝ) : 0 ≤ weightedNorm h := by
  have h1 : 0 ≤ logWeight 1 * |h 1| := by positivity [logWeight_pos 1]
  by_cases hbdd : BddAbove ((fun z : ℝ ↦ logWeight z * |h z|) '' Ioi 0)
  · exact h1.trans (le_csSup hbdd ⟨1, zero_lt_one, rfl⟩)
  · rw [weightedNorm, Real.sSup_of_not_bddAbove hbdd]

/-- Pointwise weighted bound `logWeight z * |h z| ≤ weightedNorm h` for `h ∈ 𝓑^w(ℝ₊)`
and `z > 0`. -/
theorem logWeight_mul_abs_le_weightedNorm {h : ℝ → ℝ} (hh : IsWeightedBounded h)
    {z : ℝ} (hz : 0 < z) : logWeight z * |h z| ≤ weightedNorm h :=
  le_csSup (weightedNorm_image_bddAbove hh) ⟨z, hz, rfl⟩

/-- Unweighted pointwise growth bound `|h z| ≤ weightedNorm h * (1 + Real.log z ^ 2)` for
`h ∈ 𝓑^w(ℝ₊)` and `z > 0`. -/
theorem abs_le_weightedNorm_mul {h : ℝ → ℝ} (hh : IsWeightedBounded h) {z : ℝ} (hz : 0 < z) :
    |h z| ≤ weightedNorm h * (1 + Real.log z ^ 2) := by
  have hw := logWeight_mul_abs_le_weightedNorm hh hz
  have hpos : 0 < 1 + Real.log z ^ 2 := by positivity
  rw [logWeight_apply, one_div, inv_mul_eq_div, div_le_iff₀ hpos] at hw
  exact hw

/-- Upper bound `weightedNorm h ≤ C` whenever `logWeight z * |h z| ≤ C` for all `z > 0`. -/
theorem weightedNorm_le {h : ℝ → ℝ} {C : ℝ}
    (hb : ∀ z > 0, logWeight z * |h z| ≤ C) : weightedNorm h ≤ C :=
  csSup_le (weightedNorm_image_nonempty h) (forall_mem_image.mpr fun z hz ↦ hb z hz)

/-- `weightedNorm` of the zero function is `0`. -/
@[simp]
theorem weightedNorm_zero : weightedNorm 0 = 0 :=
  le_antisymm (weightedNorm_le fun _ _ ↦ by simp) (weightedNorm_nonneg 0)

/-- `weightedNorm` of the constant function `1` is `1`. -/
@[simp]
theorem weightedNorm_const_one : weightedNorm (fun _ : ℝ ↦ 1) = 1 := by
  refine le_antisymm (weightedNorm_le fun z _ ↦ ?_) ?_
  · rw [abs_one, mul_one]; exact logWeight_le_one z
  · have h1 := logWeight_mul_abs_le_weightedNorm
      ⟨1, zero_lt_one, fun z _ ↦ by rw [abs_one, mul_one]; exact logWeight_le_one z⟩ zero_lt_one
    simpa using h1

/-- Triangle inequality for `weightedNorm` on `𝓑^w(ℝ₊)`. -/
theorem weightedNorm_add_le {h₁ h₂ : ℝ → ℝ} (hh₁ : IsWeightedBounded h₁)
    (hh₂ : IsWeightedBounded h₂) :
    weightedNorm (h₁ + h₂) ≤ weightedNorm h₁ + weightedNorm h₂ := by
  refine weightedNorm_le fun z hz ↦ ?_
  calc
    logWeight z * |(h₁ + h₂) z| ≤ logWeight z * (|h₁ z| + |h₂ z|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (logWeight_pos z).le
    _ = logWeight z * |h₁ z| + logWeight z * |h₂ z| := by ring
    _ ≤ weightedNorm h₁ + weightedNorm h₂ :=
      add_le_add (logWeight_mul_abs_le_weightedNorm hh₁ hz)
        (logWeight_mul_abs_le_weightedNorm hh₂ hz)

/-- Scalar homogeneity of `weightedNorm`. -/
theorem weightedNorm_smul (c : ℝ) (h : ℝ → ℝ) : weightedNorm (c • h) = |c| * weightedNorm h := by
  have himg : ((fun z : ℝ ↦ logWeight z * |(c • h) z|) '' Ioi 0) =
      ((fun y : ℝ ↦ |c| * y) '' ((fun z : ℝ ↦ logWeight z * |h z|) '' Ioi 0)) := by
    ext y
    simp only [mem_image, Pi.smul_apply, smul_eq_mul, abs_mul]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨logWeight z * |h z|, ⟨z, hz, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, by ring⟩
  rw [weightedNorm, weightedNorm, himg]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    by_cases hbdd : BddAbove ((fun z : ℝ ↦ logWeight z * |h z|) '' Ioi 0)
    · exact (Monotone.map_csSup_of_continuousAt
        (f := fun y : ℝ ↦ |c| * y)
        ((continuous_const.mul continuous_id).continuousAt)
        (fun _ _ hle ↦ mul_le_mul_of_nonneg_left hle hc_pos.le)
        (weightedNorm_image_nonempty h)
        hbdd).symm
    · have hbdd' : ¬ BddAbove ((fun y : ℝ ↦ |c| * y) ''
          ((fun z : ℝ ↦ logWeight z * |h z|) '' Ioi 0)) := by
        rintro ⟨M, hM⟩
        apply hbdd
        refine ⟨M / |c|, ?_⟩
        rintro y ⟨z, hz, rfl⟩
        exact (le_div_iff₀' hc_pos).mpr (hM ⟨logWeight z * |h z|, ⟨z, hz, rfl⟩, rfl⟩)
      rw [Real.sSup_of_not_bddAbove hbdd', Real.sSup_of_not_bddAbove hbdd, mul_zero]

/-- The weighted space `𝓥^w(ℝ₊) = { h : ℝ → ℝ | w · h ∈ 𝓥(ℝ₊) }`. -/
@[expose, nolint defsWithUnderscore]
def IsWeightedLogUnifCont (h : ℝ → ℝ) : Prop :=
  IsLogUnifContBounded (fun z : ℝ ↦ logWeight z * h z)

/-- The nonnegative weighted space `𝓥^w_+(ℝ₊) = { h ∈ 𝓥^w(ℝ₊) | ∀ z > 0, 0 ≤ h z }`. -/
@[expose, nolint defsWithUnderscore]
def IsWeightedLogUnifContNonneg (h : ℝ → ℝ) : Prop :=
  IsWeightedLogUnifCont h ∧ ∀ z > 0, 0 ≤ h z

/-- Every function in `𝓥^w(ℝ₊)` belongs to `𝓑^w(ℝ₊)`. -/
theorem isWeightedBounded_of_isWeightedLogUnifCont {h : ℝ → ℝ} (hh : IsWeightedLogUnifCont h) :
    IsWeightedBounded h := by
  obtain ⟨K, hK, hb⟩ := hh.2
  refine ⟨K, hK, fun z hz ↦ ?_⟩
  have h1 := hb z hz
  rwa [abs_mul, abs_of_pos (logWeight_pos z)] at h1

/-- Every function in `𝓥^w(ℝ₊)` is continuous on `(0, ∞)`. -/
theorem continuousOn_of_isWeightedLogUnifCont {h : ℝ → ℝ} (hh : IsWeightedLogUnifCont h) :
    ContinuousOn h (Ioi 0) := by
  have huc : UniformContinuous (fun x : ℝ ↦ logWeight (Real.exp x) * h (Real.exp x)) :=
    (isLogUniformContinuous_iff_uniformContinuous_comp_exp _).mp hh.1
  have hcont_exp : Continuous (fun x : ℝ ↦ h (Real.exp x)) := by
    have heq : (fun x : ℝ ↦ h (Real.exp x)) =
        fun x : ℝ ↦ (1 + x ^ 2) * (logWeight (Real.exp x) * h (Real.exp x)) := by
      ext x; rw [logWeight_exp]; field_simp
    rw [heq]
    exact (continuous_const.add (continuous_pow 2)).mul huc.continuous
  have hcomp : ContinuousOn (fun z : ℝ ↦ h (Real.exp (Real.log z))) (Ioi 0) :=
    hcont_exp.comp_continuousOn (Real.continuousOn_log.mono fun _ hz ↦ (mem_Ioi.mp hz).ne')
  exact hcomp.congr fun z hz ↦ by dsimp only; rw [Real.exp_log hz]

/-! ### Definition 2.1 and Lemma 2.2: Weighted logarithmic modulus of continuity `ϒ(h, ρ)` -/

private def modulusSet (h : ℝ → ℝ) (ρ : ℝ) : Set ℝ :=
  { y : ℝ | ∃ z u : ℝ, 0 < z ∧ 0 < u ∧ |Real.log u| ≤ ρ ∧
    y = |h (u * z) - h z| / ((1 + Real.log z ^ 2) * (1 + Real.log u ^ 2)) }

/-- Weighted logarithmic modulus of continuity `ϒ(h, ρ)` (Definition 2.1):
`sup { |h(u * z) - h(z)| / ((1 + log^2 z)(1 + log^2 u)) | z > 0, u > 0, |log u| ≤ ρ }`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def weightedLogModulus (h : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  sSup { y : ℝ | ∃ z u : ℝ, 0 < z ∧ 0 < u ∧ |Real.log u| ≤ ρ ∧
    y = |h (u * z) - h z| / ((1 + Real.log z ^ 2) * (1 + Real.log u ^ 2)) }

private lemma modulusSet_nonempty (h : ℝ → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (modulusSet h ρ).Nonempty :=
  ⟨0, 1, 1, zero_lt_one, zero_lt_one, by simpa using hρ, by simp⟩

private lemma weightedLogModulus_quotient_le {h : ℝ → ℝ} (hh : IsWeightedBounded h)
    {z u : ℝ} (hz : 0 < z) (hu : 0 < u) :
    |h (u * z) - h z| / ((1 + Real.log z ^ 2) * (1 + Real.log u ^ 2)) ≤ 3 * weightedNorm h := by
  have huz : 0 < u * z := mul_pos hu hz
  have h1 := abs_le_weightedNorm_mul hh huz
  have h2 := abs_le_weightedNorm_mul hh hz
  have hlog : Real.log (u * z) = Real.log u + Real.log z := Real.log_mul hu.ne' hz.ne'
  rw [hlog] at h1
  have hsq : (Real.log u + Real.log z) ^ 2 ≤ 2 * Real.log u ^ 2 + 2 * Real.log z ^ 2 := by
    nlinarith [sq_nonneg (Real.log u - Real.log z)]
  have hnn : 0 ≤ weightedNorm h := weightedNorm_nonneg h
  have hnum : |h (u * z) - h z| ≤
      3 * weightedNorm h * ((1 + Real.log z ^ 2) * (1 + Real.log u ^ 2)) := by
    calc
      |h (u * z) - h z| ≤ |h (u * z)| + |h z| := abs_sub _ _
      _ ≤ weightedNorm h * (1 + (Real.log u + Real.log z) ^ 2) +
            weightedNorm h * (1 + Real.log z ^ 2) := add_le_add h1 h2
      _ ≤ weightedNorm h * (2 + 2 * Real.log u ^ 2 + 3 * Real.log z ^ 2) := by
          nlinarith [sq_nonneg (Real.log u), sq_nonneg (Real.log z)]
      _ ≤ 3 * weightedNorm h * ((1 + Real.log z ^ 2) * (1 + Real.log u ^ 2)) := by
          nlinarith [sq_nonneg (Real.log u), sq_nonneg (Real.log z),
            mul_nonneg (sq_nonneg (Real.log z)) (sq_nonneg (Real.log u))]
  exact (div_le_iff₀ (by positivity)).mpr hnum

private lemma weightedLogModulus_bddAbove {h : ℝ → ℝ} (hh : IsWeightedBounded h) (ρ : ℝ) :
    BddAbove (modulusSet h ρ) := by
  refine ⟨3 * weightedNorm h, ?_⟩
  rintro y ⟨z, u, hz, hu, _, rfl⟩
  exact weightedLogModulus_quotient_le hh hz hu

/-- **Lemma 2.2 (2)**: For every `h ∈ 𝓑^w(ℝ₊)` (and hence every `h ∈ 𝓥^w(ℝ₊)`), `ϒ(h, ρ)` is
finite and satisfies `ϒ(h, ρ) ≤ 3 * ‖h‖_w` (`0 ≤ ρ`). -/
theorem weightedLogModulus_le_three_mul_weightedNorm {h : ℝ → ℝ} (hh : IsWeightedBounded h)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : weightedLogModulus h ρ ≤ 3 * weightedNorm h :=
  csSup_le (modulusSet_nonempty h hρ) fun _ ⟨_, _, hz, hu, _, hy⟩ ↦
    hy ▸ weightedLogModulus_quotient_le hh hz hu

/-- Nonnegativity of `weightedLogModulus h ρ` for `0 ≤ ρ`. -/
theorem weightedLogModulus_nonneg (h : ℝ → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ weightedLogModulus h ρ := by
  rw [weightedLogModulus]
  by_cases hbdd : BddAbove (modulusSet h ρ)
  · exact le_csSup hbdd ⟨1, 1, zero_lt_one, zero_lt_one, by simpa using hρ, by simp⟩
  · exact (Real.sSup_of_not_bddAbove hbdd).ge

/-- Pointwise evaluation bound from `weightedLogModulus`: for `h ∈ 𝓑^w(ℝ₊)`, `z > 0`, `u > 0`,
and `|Real.log u| ≤ ρ`,
`|h (u * z) - h z| ≤ weightedLogModulus h ρ * (1 + Real.log z ^ 2) * (1 + Real.log u ^ 2)`. -/
theorem abs_sub_le_weightedLogModulus_of_abs_log_le {h : ℝ → ℝ} (hh : IsWeightedBounded h)
    {z u ρ : ℝ} (hz : 0 < z) (hu : 0 < u) (hlog : |Real.log u| ≤ ρ) :
    |h (u * z) - h z| ≤
      weightedLogModulus h ρ * (1 + Real.log z ^ 2) * (1 + Real.log u ^ 2) := by
  have hmem : |h (u * z) - h z| / ((1 + Real.log z ^ 2) * (1 + Real.log u ^ 2)) ∈
      modulusSet h ρ := ⟨z, u, hz, hu, hlog, rfl⟩
  have hle : |h (u * z) - h z| / ((1 + Real.log z ^ 2) * (1 + Real.log u ^ 2)) ≤
      weightedLogModulus h ρ := le_csSup (weightedLogModulus_bddAbove hh ρ) hmem
  calc
    |h (u * z) - h z| ≤ weightedLogModulus h ρ * ((1 + Real.log z ^ 2) * (1 + Real.log u ^ 2)) :=
      (div_le_iff₀ (by positivity)).mp hle
    _ = weightedLogModulus h ρ * (1 + Real.log z ^ 2) * (1 + Real.log u ^ 2) := by ring

/-- **Lemma 2.2 (1)**: `ϒ(h, ρ)` is monotonically increasing in `ρ` for `h ∈ 𝓑^w(ℝ₊)`. -/
theorem weightedLogModulus_mono {h : ℝ → ℝ} (hh : IsWeightedBounded h) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (h12 : ρ₁ ≤ ρ₂) :
    weightedLogModulus h ρ₁ ≤ weightedLogModulus h ρ₂ := by
  refine csSup_le (modulusSet_nonempty h hρ₁) fun y ⟨z, u, hz, hu, hlog, hy⟩ ↦ ?_
  exact le_csSup (weightedLogModulus_bddAbove hh ρ₂) ⟨z, u, hz, hu, hlog.trans h12, hy⟩

/-- **Lemma 2.2 (3)**: Submultiplicative dilation inequality for `ϒ(h, λ * ρ)`: for
`h ∈ 𝓑^w(ℝ₊)`, `0 < λ`, and `0 < ρ`,
`ϒ(h, λ * ρ) ≤ 2 * (1 + λ) ^ 3 * (1 + ρ ^ 2) * ϒ(h, ρ)`. -/
theorem weightedLogModulus_mul_le {h : ℝ → ℝ} (hh : IsWeightedBounded h) {lam ρ : ℝ}
    (hlam : 0 < lam) (hρ : 0 < ρ) :
    weightedLogModulus h (lam * ρ) ≤
      2 * (1 + lam) ^ 3 * (1 + ρ ^ 2) * weightedLogModulus h ρ := by
  let N : ℕ := ⌊lam⌋₊ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlam_lt_N : lam < (N : ℝ) := by
    dsimp only [N]; push_cast; exact Nat.lt_floor_add_one lam
  have hN_le : (N : ℝ) ≤ 1 + lam := by
    have hfl : (⌊lam⌋₊ : ℝ) ≤ lam := Nat.floor_le hlam.le
    dsimp only [N]; push_cast; linarith
  refine csSup_le (modulusSet_nonempty h (mul_nonneg hlam.le hρ.le)) ?_
  rintro y ⟨z, u, hz, hu, hlogu, rfl⟩
  let v : ℝ := Real.exp (Real.log u / (N : ℝ))
  have hv_pos : 0 < v := Real.exp_pos _
  have hlogv : Real.log v = Real.log u / (N : ℝ) := Real.log_exp _
  have hv_pow : v ^ N = u := by
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hN_pos.ne', Real.exp_log hu]
  have habs_logv : |Real.log v| ≤ ρ := by
    rw [hlogv, abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
    calc
      |Real.log u| ≤ lam * ρ := hlogu
      _ ≤ (N : ℝ) * ρ := mul_le_mul_of_nonneg_right hlam_lt_N.le hρ.le
      _ = ρ * (N : ℝ) := mul_comm _ _
  have htele : h (u * z) - h z = ∑ k ∈ Finset.range N, (h (v * (v ^ k * z)) - h (v ^ k * z)) := by
    have hsum := Finset.sum_range_sub (fun k : ℕ ↦ h (v ^ k * z)) N
    simp only [pow_zero, one_mul, hv_pow] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ', mul_assoc]
  have hstep : ∀ k ∈ Finset.range N,
      |h (v * (v ^ k * z)) - h (v ^ k * z)| ≤
        2 * (1 + ρ ^ 2) * weightedLogModulus h ρ *
          (1 + Real.log z ^ 2) * (1 + Real.log u ^ 2) := fun k hk ↦ by
    have hvkz_pos : 0 < v ^ k * z := mul_pos (pow_pos hv_pos k) hz
    have hb1 := abs_sub_le_weightedLogModulus_of_abs_log_le hh hvkz_pos hv_pos habs_logv
    have hlog_vkz : Real.log (v ^ k * z) = (k : ℝ) * Real.log v + Real.log z := by
      rw [Real.log_mul (pow_pos hv_pos k).ne' hz.ne', Real.log_pow]
    have hsq1 : 1 + Real.log (v ^ k * z) ^ 2 ≤
        2 * (1 + Real.log z ^ 2) * (1 + Real.log u ^ 2) := by
      rw [hlog_vkz]
      have hk_lt : (k : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Finset.mem_range.mp hk).le
      have hklogv : ((k : ℝ) * Real.log v) ^ 2 ≤ Real.log u ^ 2 := by
        have h1 : |(k : ℝ) * Real.log v| ≤ |Real.log u| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k), hlogv, abs_div, abs_of_pos hN_pos]
          calc
            (k : ℝ) * (|Real.log u| / (N : ℝ)) ≤ (N : ℝ) * (|Real.log u| / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right hk_lt (by positivity)
            _ = |Real.log u| := mul_div_cancel₀ _ hN_pos.ne'
        rw [← sq_abs ((k : ℝ) * Real.log v), ← sq_abs (Real.log u)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hquad : 1 + ((k : ℝ) * Real.log v + Real.log z) ^ 2 ≤
          1 + 2 * Real.log u ^ 2 + 2 * Real.log z ^ 2 := by
        nlinarith [sq_nonneg ((k : ℝ) * Real.log v - Real.log z)]
      nlinarith [sq_nonneg (Real.log u), sq_nonneg (Real.log z),
        mul_nonneg (sq_nonneg (Real.log z)) (sq_nonneg (Real.log u))]
    have hsq2 : 1 + Real.log v ^ 2 ≤ 1 + ρ ^ 2 := by
      have : Real.log v ^ 2 ≤ ρ ^ 2 := by
        rw [← sq_abs (Real.log v)]; exact pow_le_pow_left₀ (abs_nonneg _) habs_logv 2
      linarith
    have hmod_nn : 0 ≤ weightedLogModulus h ρ := weightedLogModulus_nonneg h hρ.le
    calc
      |h (v * (v ^ k * z)) - h (v ^ k * z)|
          ≤ weightedLogModulus h ρ * (1 + Real.log (v ^ k * z) ^ 2) * (1 + Real.log v ^ 2) := hb1
      _ ≤ weightedLogModulus h ρ * (2 * (1 + Real.log z ^ 2) * (1 + Real.log u ^ 2)) *
            (1 + ρ ^ 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hsq1 hmod_nn) hsq2 (by positivity) ?_
          positivity
      _ = 2 * (1 + ρ ^ 2) * weightedLogModulus h ρ *
            (1 + Real.log z ^ 2) * (1 + Real.log u ^ 2) := by ring
  have hsum_bound : |h (u * z) - h z| ≤
      2 * (1 + lam) ^ 3 * (1 + ρ ^ 2) * weightedLogModulus h ρ *
        ((1 + Real.log z ^ 2) * (1 + Real.log u ^ 2)) := by
    calc
      |h (u * z) - h z|
          = |∑ k ∈ Finset.range N, (h (v * (v ^ k * z)) - h (v ^ k * z))| := by rw [htele]
      _ ≤ ∑ k ∈ Finset.range N, |h (v * (v ^ k * z)) - h (v ^ k * z)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range N,
            2 * (1 + ρ ^ 2) * weightedLogModulus h ρ *
              (1 + Real.log z ^ 2) * (1 + Real.log u ^ 2) := Finset.sum_le_sum hstep
      _ = (N : ℝ) * (2 * (1 + ρ ^ 2) * weightedLogModulus h ρ *
            (1 + Real.log z ^ 2) * (1 + Real.log u ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 + lam) ^ 3 * (2 * (1 + ρ ^ 2) * weightedLogModulus h ρ *
            (1 + Real.log z ^ 2) * (1 + Real.log u ^ 2)) := by
          have hN3 : (N : ℝ) ≤ (1 + lam) ^ 3 := by
            have h1 : 1 ≤ 1 + lam := by linarith
            nlinarith [sq_nonneg (1 + lam)]
          refine mul_le_mul_of_nonneg_right hN3 ?_
          positivity [weightedLogModulus_nonneg h hρ.le]
      _ = 2 * (1 + lam) ^ 3 * (1 + ρ ^ 2) * weightedLogModulus h ρ *
            ((1 + Real.log z ^ 2) * (1 + Real.log u ^ 2)) := by ring
  exact (div_le_iff₀ (by positivity)).mpr hsum_bound

/-- **Lemma 2.2 (4)**: Pointwise modulus bound for all `h ∈ 𝓑^w(ℝ₊)`, `s > 0`, `z > 0`, and
`ρ > 0`:
`|h s - h z| ≤ 16 * (1 + ρ ^ 2) ^ 2 * (1 + Real.log z ^ 2) *
  (1 + |Real.log s - Real.log z| ^ 5 / ρ ^ 5) * ϒ(h, ρ)`. -/
theorem abs_sub_le_weightedLogModulus {h : ℝ → ℝ} (hh : IsWeightedBounded h)
    {s z ρ : ℝ} (hs : 0 < s) (hz : 0 < z) (hρ : 0 < ρ) :
    |h s - h z| ≤ 16 * (1 + ρ ^ 2) ^ 2 * (1 + Real.log z ^ 2) *
      (1 + |Real.log s - Real.log z| ^ 5 / ρ ^ 5) * weightedLogModulus h ρ := by
  let u : ℝ := s / z
  have hu : 0 < u := div_pos hs hz
  have hus : u * z = s := div_mul_cancel₀ s hz.ne'
  have hlogu : Real.log u = Real.log s - Real.log z := Real.log_div hs.ne' hz.ne'
  have hmod_nn : 0 ≤ weightedLogModulus h ρ := weightedLogModulus_nonneg h hρ.le
  have h_eq : |h s - h z| = |h (u * z) - h z| := by rw [hus]
  rw [h_eq]
  rcases le_or_gt |Real.log u| ρ with hle | hgt
  · have hb := abs_sub_le_weightedLogModulus_of_abs_log_le hh hz hu hle
    have hsq_u : 1 + Real.log u ^ 2 ≤ 1 + ρ ^ 2 := by
      have : Real.log u ^ 2 ≤ ρ ^ 2 := by
        rw [← sq_abs (Real.log u)]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      linarith
    have hfac1 : 1 ≤ 16 * (1 + ρ ^ 2) := by nlinarith [sq_nonneg ρ]
    have hfac2 : 1 ≤ 1 + |Real.log s - Real.log z| ^ 5 / ρ ^ 5 := by
      linarith [show 0 ≤ |Real.log s - Real.log z| ^ 5 / ρ ^ 5 by positivity]
    calc
      |h (u * z) - h z| ≤ weightedLogModulus h ρ * (1 + Real.log z ^ 2) * (1 + Real.log u ^ 2) := hb
      _ ≤ weightedLogModulus h ρ * (1 + Real.log z ^ 2) * (1 + ρ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_u (by positivity)
      _ = (1 * (1 + ρ ^ 2)) * (1 + Real.log z ^ 2) * 1 * weightedLogModulus h ρ := by ring
      _ ≤ ((16 * (1 + ρ ^ 2)) * (1 + ρ ^ 2)) * (1 + Real.log z ^ 2) *
            (1 + |Real.log s - Real.log z| ^ 5 / ρ ^ 5) * weightedLogModulus h ρ := by
          gcongr
      _ = 16 * (1 + ρ ^ 2) ^ 2 * (1 + Real.log z ^ 2) *
            (1 + |Real.log s - Real.log z| ^ 5 / ρ ^ 5) * weightedLogModulus h ρ := by ring
  · let lam : ℝ := |Real.log u| / ρ
    have hlam_gt1 : 1 < lam := (one_lt_div hρ).mpr hgt
    have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt1
    have hlam_rho : lam * ρ = |Real.log u| := div_mul_cancel₀ _ hρ.ne'
    have hb1 := abs_sub_le_weightedLogModulus_of_abs_log_le hh hz hu hlam_rho.ge
    have hb2 := weightedLogModulus_mul_le hh hlam_pos hρ
    have hsq_u : 1 + Real.log u ^ 2 ≤ (1 + ρ ^ 2) * lam ^ 2 := by
      have heq : Real.log u ^ 2 = lam ^ 2 * ρ ^ 2 := by
        rw [← sq_abs (Real.log u), ← hlam_rho]; ring
      rw [heq]; nlinarith [sq_nonneg ρ]
    have hlam3 : (1 + lam) ^ 3 ≤ 8 * lam ^ 3 := by nlinarith [sq_nonneg lam]
    calc
      |h (u * z) - h z|
          ≤ weightedLogModulus h (lam * ρ) * (1 + Real.log z ^ 2) * (1 + Real.log u ^ 2) := hb1
      _ ≤ (2 * (1 + lam) ^ 3 * (1 + ρ ^ 2) * weightedLogModulus h ρ) *
            (1 + Real.log z ^ 2) * ((1 + ρ ^ 2) * lam ^ 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hb2 (by positivity)) hsq_u
            (by positivity) (by positivity)
      _ = 2 * (1 + lam) ^ 3 * (1 + ρ ^ 2) ^ 2 * (1 + Real.log z ^ 2) * lam ^ 2 *
            weightedLogModulus h ρ := by ring
      _ ≤ 2 * (8 * lam ^ 3) * (1 + ρ ^ 2) ^ 2 * (1 + Real.log z ^ 2) * lam ^ 2 *
            weightedLogModulus h ρ := by gcongr
      _ = 16 * (1 + ρ ^ 2) ^ 2 * (1 + Real.log z ^ 2) *
            (|Real.log s - Real.log z| ^ 5 / ρ ^ 5) * weightedLogModulus h ρ := by
          dsimp only [lam]; rw [hlogu, div_pow]; ring
      _ ≤ 16 * (1 + ρ ^ 2) ^ 2 * (1 + Real.log z ^ 2) *
            (1 + |Real.log s - Real.log z| ^ 5 / ρ ^ 5) * weightedLogModulus h ρ := by
          gcongr; linarith

/-- **Lemma 2.2 (5)**: For every `h ∈ 𝓥^w(ℝ₊)`, `lim_{ρ → 0⁺} ϒ(h, ρ) = 0`. -/
theorem tendsto_weightedLogModulus_zero {h : ℝ → ℝ} (hh : IsWeightedLogUnifCont h) :
    Tendsto (weightedLogModulus h) (𝓝[>] 0) (𝓝 0) := by
  have hwb := isWeightedBounded_of_isWeightedLogUnifCont hh
  let M : ℝ := weightedNorm h
  have hM : 0 ≤ M := weightedNorm_nonneg h
  let g : ℝ → ℝ := fun x : ℝ ↦ logWeight (Real.exp x) * h (Real.exp x)
  have hg_uc : UniformContinuous g :=
    (isLogUniformContinuous_iff_uniformContinuous_comp_exp _).mp hh.1
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuous_iff.mp hg_uc (ε / 4) (by linarith)
  let δ₂ : ℝ := min 1 (ε / (16 * (M + 1)))
  have hδ₂ : 0 < δ₂ := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {ρ} hρ_pos hρ_lt ↦ ?_⟩
  rw [mem_Ioi] at hρ_pos
  rw [Real.dist_eq, sub_zero] at hρ_lt ⊢
  rw [abs_of_pos hρ_pos] at hρ_lt
  have hρ_lt₁ : ρ < δ₁ := hρ_lt.trans_le (min_le_left _ _)
  have hρ_lt₂ : ρ < δ₂ := hρ_lt.trans_le (min_le_right _ _)
  have hbound : weightedLogModulus h ρ ≤ ε / 2 := by
    refine csSup_le (modulusSet_nonempty h hρ_pos.le) ?_
    rintro y ⟨z, u, hz, hu, hlogu, rfl⟩
    let x : ℝ := Real.log z
    let t : ℝ := Real.log u
    have ht_le : |t| ≤ ρ := hlogu
    have ht_lt₁ : |t| < δ₁ := ht_le.trans_lt hρ_lt₁
    have ht_lt₂ : |t| < δ₂ := ht_le.trans_lt hρ_lt₂
    have ht_le1 : |t| ≤ 1 := ht_lt₂.le.trans (min_le_left _ _)
    have hexp_x : Real.exp x = z := Real.exp_log hz
    have hexp_xt : Real.exp (x + t) = u * z := by
      rw [Real.exp_add, hexp_x, Real.exp_log hu, mul_comm]
    have hg_xt : |g (x + t)| ≤ M := by
      dsimp only [g, M]; rw [abs_mul, abs_of_pos (logWeight_pos _)]
      exact logWeight_mul_abs_le_weightedNorm hwb (Real.exp_pos _)
    have hsplit : h (u * z) - h z =
        (1 + x ^ 2) * (g (x + t) - g x) + (2 * x * t + t ^ 2) * g (x + t) := by
      have h1 : (1 + x ^ 2) * g x = h z := by
        dsimp only [g]; rw [logWeight_exp, hexp_x]; field_simp
      have h2 : (1 + (x + t) ^ 2) * g (x + t) = h (u * z) := by
        dsimp only [g]; rw [logWeight_exp, hexp_xt]; field_simp
      linarith [show (1 + (x + t) ^ 2) * g (x + t) =
        (1 + x ^ 2) * g (x + t) + (2 * x * t + t ^ 2) * g (x + t) by ring]
    have hdiff_g : |g (x + t) - g x| < ε / 4 := by
      have hd : dist (x + t) x < δ₁ := by
        rw [Real.dist_eq, add_sub_cancel_left]; exact ht_lt₁
      simpa only [Real.dist_eq] using huc hd
    have hquad : |2 * x * t + t ^ 2| ≤ 2 * (1 + x ^ 2) * |t| := by
      have h2x : 2 * |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
      have ht2 : t ^ 2 ≤ |t| := by
        rw [← sq_abs]; nlinarith [abs_nonneg t]
      calc
        |2 * x * t + t ^ 2| ≤ |2 * x * t| + |t ^ 2| := abs_add_le _ _
        _ = (2 * |x|) * |t| + t ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_pow, sq_abs]
        _ ≤ (1 + x ^ 2) * |t| + 1 * |t| :=
            add_le_add (mul_le_mul_of_nonneg_right h2x (abs_nonneg t)) (by linarith)
        _ ≤ 2 * (1 + x ^ 2) * |t| := by nlinarith [sq_nonneg x, abs_nonneg t]
    have hterm1 : |(1 + x ^ 2) * (g (x + t) - g x)| / ((1 + x ^ 2) * (1 + t ^ 2)) ≤ ε / 4 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + x ^ 2)]
      calc
        (1 + x ^ 2) * |g (x + t) - g x| / ((1 + x ^ 2) * (1 + t ^ 2))
            = |g (x + t) - g x| / (1 + t ^ 2) :=
              mul_div_mul_left _ _ (by positivity)
        _ ≤ |g (x + t) - g x| / 1 :=
            div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one (by linarith [sq_nonneg t])
        _ ≤ ε / 4 := by linarith
    have hterm2 : |(2 * x * t + t ^ 2) * g (x + t)| / ((1 + x ^ 2) * (1 + t ^ 2)) ≤ ε / 4 := by
      rw [abs_mul]
      have hnum2 : |2 * x * t + t ^ 2| * |g (x + t)| ≤ (2 * (1 + x ^ 2) * |t|) * M :=
        mul_le_mul hquad hg_xt (abs_nonneg _) (by positivity)
      have hM_bound : 2 * M * |t| ≤ ε / 4 := by
        have hlt_eps : |t| < ε / (16 * (M + 1)) := ht_lt₂.trans_le (min_le_right _ _)
        have h1 : |t| * (16 * (M + 1)) ≤ ε := ((lt_div_iff₀ (by positivity)).mp hlt_eps).le
        have h2M : 2 * M ≤ 4 * (M + 1) := by linarith
        have h3 := mul_le_mul_of_nonneg_right h2M (abs_nonneg t)
        linarith [mul_comm (16 * (M + 1)) |t|]
      calc
        |2 * x * t + t ^ 2| * |g (x + t)| / ((1 + x ^ 2) * (1 + t ^ 2))
            ≤ (2 * (1 + x ^ 2) * |t| * M) / ((1 + x ^ 2) * 1) := by
              refine div_le_div₀ (by positivity) hnum2 (by positivity) ?_
              nlinarith [sq_nonneg x, sq_nonneg t]
        _ = 2 * M * |t| := by field_simp [show (1 + x ^ 2 : ℝ) ≠ 0 by positivity]
        _ ≤ ε / 4 := hM_bound
    calc
      |h (u * z) - h z| / ((1 + x ^ 2) * (1 + t ^ 2))
          ≤ (|(1 + x ^ 2) * (g (x + t) - g x)| + |(2 * x * t + t ^ 2) * g (x + t)|) /
              ((1 + x ^ 2) * (1 + t ^ 2)) := by
            rw [hsplit]
            exact div_le_div_of_nonneg_right (abs_add_le _ _) (by positivity)
      _ = |(1 + x ^ 2) * (g (x + t) - g x)| / ((1 + x ^ 2) * (1 + t ^ 2)) +
            |(2 * x * t + t ^ 2) * g (x + t)| / ((1 + x ^ 2) * (1 + t ^ 2)) := add_div _ _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add hterm1 hterm2
      _ = ε / 2 := by ring
  rw [abs_of_nonneg (weightedLogModulus_nonneg h hρ_pos.le)]
  linarith

end Papers.arxiv_2504_19668
