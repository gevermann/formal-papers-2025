module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamanth Sreekanth, "Contraction Mapping:
   Case Studies", arXiv:2512.01050 (v1), https://arxiv.org/abs/2512.01050v1. Dedicated to the
   public domain (2025) under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see Section 4(b) of
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Picard Successive Approximations and Inductive Factorial Bounds

This module formalizes the setup, integral formulation, successive approximations, well-definedness,
and inductive factorial error bounds from Section 1 ("The Picard-Lindelof Theorem") of Shamanth
Sreekanth, *"Contraction Mapping: Case Studies"* (`arXiv:2512.01050v1`, lines 38–314), on the
canonical Euclidean plane `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.arxiv_2512_01050.euclid2`, `Papers.arxiv_2512_01050.dist_euclid2`: 2D Euclidean
  point constructor and `√((x - x₀)² + (y - y₀)²)`.
* `Papers.arxiv_2512_01050.IsContinuousAtEuclid2`,
  `Papers.arxiv_2512_01050.isContinuousAtEuclid2_iff_continuousWithinAt`,
  `Papers.arxiv_2512_01050.forall_isContinuousAtEuclid2_iff_continuousOn`: epsilon-delta
  continuity on `D ⊆ ℝ²`.
* `Papers.arxiv_2512_01050.IsYLipschitzOnWith`, `Papers.arxiv_2512_01050.IsYLipschitzOn`,
  `Papers.arxiv_2512_01050.isYLipschitzOn_iff_exists_nonneg`,
  `Papers.arxiv_2512_01050.isYLipschitzOnWith_iff_forall_lipschitzOnWith`: Lipschitz continuity
  in `y`.
* `Papers.arxiv_2512_01050.picardRect`, `Papers.arxiv_2512_01050.picardMaxAbs`,
  `Papers.arxiv_2512_01050.picardStep`: closed rectangle `R`, supremum of `|f|` on `R`
  (`Papers.arxiv_2512_01050.exists_mem_picardRect_abs_eq_picardMaxAbs`), and guarded step
  size `h`.
* `Papers.arxiv_2512_01050.IsPicardSolutionOn`,
  `Papers.arxiv_2512_01050.isPicardSolutionOn_iff_integral`,
  `Papers.arxiv_2512_01050.isPicardSolutionOn_Icc_right_iff_integral`: IVP solution predicate
  and integral equivalence.
* `Papers.arxiv_2512_01050.picardIterate`,
  `Papers.arxiv_2512_01050.intervalIntegrable_comp_picardIterate`,
  `Papers.arxiv_2512_01050.abs_picardIterate_succ_sub_le`,
  `Papers.arxiv_2512_01050.abs_picardIterate_succ_sub_le_div_mul`,
  `Papers.arxiv_2512_01050.abs_picardIterate_one_sub_zero_le`,
  `Papers.arxiv_2512_01050.abs_picardIterate_two_sub_one_le`,
  `Papers.arxiv_2512_01050.abs_picardIterate_three_sub_two_le`: Picard iterates, well-definedness,
  and inductive factorial bounds.

## Source correspondence

* Section 1, Definition 1 (lines 59–65): `Papers.arxiv_2512_01050.IsContinuousAtEuclid2`,
  `Papers.arxiv_2512_01050.isContinuousAtEuclid2_iff_continuousWithinAt`,
  `Papers.arxiv_2512_01050.isContinuousAtEuclid2_iff_continuousAt`,
  `Papers.arxiv_2512_01050.forall_isContinuousAtEuclid2_iff_continuousOn`.
* Section 1, Definition 2 (lines 66–71, 136): `Papers.arxiv_2512_01050.IsYLipschitzOnWith`,
  `Papers.arxiv_2512_01050.IsYLipschitzOn`,
  `Papers.arxiv_2512_01050.isYLipschitzOn_iff_exists_nonneg`,
  `Papers.arxiv_2512_01050.isYLipschitzOnWith_iff_forall_lipschitzOnWith`.
* Section 1, `R`, `M`, `h`, and integral form (lines 140–195):
  `Papers.arxiv_2512_01050.picardRect`, `Papers.arxiv_2512_01050.picardMaxAbs`,
  `Papers.arxiv_2512_01050.picardStep`, `Papers.arxiv_2512_01050.IsPicardSolutionOn`,
  `Papers.arxiv_2512_01050.isPicardSolutionOn_iff_integral`.
* Section 1, Equation `(1)`, Definition 3, Equations `(2)`–`(4)`
  (`\label{0iterate}`, lines 198–314):
  `Papers.arxiv_2512_01050.picardIterate`,
  `Papers.arxiv_2512_01050.intervalIntegrable_comp_picardIterate`,
  `Papers.arxiv_2512_01050.abs_picardIterate_one_sub_zero_le`,
  `Papers.arxiv_2512_01050.abs_picardIterate_two_sub_one_le`,
  `Papers.arxiv_2512_01050.abs_picardIterate_three_sub_two_le`,
  `Papers.arxiv_2512_01050.abs_picardIterate_succ_sub_le`,
  `Papers.arxiv_2512_01050.picardIterate_step_bound_eq_div_mul`.

## Formalization Notes

In `arXiv:2512.01050v1` Section 1, three statement discrepancies and minor slips are repaired:
1. **Rectangle bound `M` and zero guard (line 146)**: Line 146 writes `M = \max_{(x, y) \in R} f`
   rather than `\max_R |f|`; if `f < 0` on `R`, `b / M < 0`, whereas lines 225, 245, and 263 bound
   `|f(t, φₙ(t))| ≤ M`. `Papers.arxiv_2512_01050.picardMaxAbs` takes `sSup` of `|f|` on `R`, and
   `Papers.arxiv_2512_01050.picardStep` returns `a` when `M ≤ 0` to guard against division by
   zero when `M = 0`.
2. **Index shift and `L = 0` division in `\label{finalform}` (lines 302–312)**: Lines 302–312
   write `|φ_{n+1} - φ_n| ≤ L^{n-1} M (x - x₀)^n / n! = (M/L) (Lh)^n / n!`. For `|φ_{n+1} - φ_n|`
   and `L ≥ 0` (line 136), the sharp bound is
   `L^n M |x - x₀|^{n+1} / (n + 1)! ≤ L^n M h^{n+1} / (n + 1)! = (M / L) ((L h)^{n+1} / (n + 1)!)`
   (the latter when `0 < L`).
3. **Symmetric interval `[x₀ - h, x₀ + h]` and minor intermediate slips (lines 155, 188, 225)**:
   Line 155 states `|x - x₀| ≤ h` while proof integrals are written on `[x₀, x₀ + h]` (with `y(t)`
   for `y'(t)` on line 188 and `φ_{n-1}` for `φ_n` on line 225). Core theorems are proved on
   `Icc (x₀ - h) (x₀ + h)` alongside `[x₀, x₀ + h]` specializations.
-/

@[expose] public section

namespace Papers.arxiv_2512_01050

open Filter intervalIntegral MeasureTheory Metric Set
open scoped Topology NNReal

/-! ### Two-dimensional Euclidean point helpers -/

/-- Canonical point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
def euclid2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
lemma euclid2_def (x y : ℝ) : euclid2 x y = WithLp.toLp 2 ![x, y] := rfl
@[simp, grind =] lemma euclid2_ofLp_zero (x y : ℝ) : (euclid2 x y).ofLp 0 = x := rfl
@[simp, grind =] lemma euclid2_ofLp_one (x y : ℝ) : (euclid2 x y).ofLp 1 = y := rfl

@[simp] lemma euclid2_ofLp (p : EuclideanSpace ℝ (Fin 2)) : euclid2 (p.ofLp 0) (p.ofLp 1) = p := by
  ext i; fin_cases i <;> simp

@[simp, grind =] lemma euclid2_inj {x₁ y₁ x₂ y₂ : ℝ} :
    euclid2 x₁ y₁ = euclid2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (fun p ↦ p.ofLp 0) h,
    by simpa using congrArg (fun p ↦ p.ofLp 1) h⟩, fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ rfl⟩

/-- `euclid2` is injective in both coordinates simultaneously. -/
lemma euclid2_injective : Function.Injective2 euclid2 := fun _ _ _ _ h ↦ euclid2_inj.mp h

/-- The map `(x, y) ↦ euclid2 x y` from `ℝ × ℝ` to `EuclideanSpace ℝ (Fin 2)` is continuous. -/
@[continuity, fun_prop]
lemma continuous_euclid2 : Continuous (fun p : ℝ × ℝ ↦ euclid2 p.1 p.2) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_fst, continuous_snd])

/-- If `g : ℝ → ℝ` is continuous on `s`, then `x ↦ euclid2 x (g x)` is continuous on `s`. -/
lemma continuousOn_euclid2_graph {s : Set ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ euclid2 x (g x)) s :=
  continuous_euclid2.comp_continuousOn (continuousOn_id.prodMk hg)

/-- Euclidean distance formula `dist (euclid2 x y) (euclid2 x₀ y₀) = √((x - x₀)² + (y - y₀)²)`. -/
theorem dist_euclid2 (x y x₀ y₀ : ℝ) :
    dist (euclid2 x y) (euclid2 x₀ y₀) = √((x - x₀) ^ 2 + (y - y₀) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [euclid2_ofLp_zero, euclid2_ofLp_one, Real.dist_eq, sq_abs]

/-! ### Continuity and vertical Lipschitz continuity on subsets of `ℝ²` -/

section ContinuityAndLipschitz

variable {f : EuclideanSpace ℝ (Fin 2) → ℝ} {D D₁ D₂ : Set (EuclideanSpace ℝ (Fin 2))}
  {x₀ y₀ L L₁ L₂ : ℝ}

/-- Epsilon-delta continuity of `f` on `D ⊆ ℝ²` at `(x₀, y₀)` via `√((x - x₀)² + (y - y₀)²)`. -/
def IsContinuousAtEuclid2 (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (x₀ y₀ : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : ℝ, euclid2 x y ∈ D →
    √((x - x₀) ^ 2 + (y - y₀) ^ 2) < δ → |f (euclid2 x y) - f (euclid2 x₀ y₀)| < ε

lemma isContinuousAtEuclid2_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (x₀ y₀ : ℝ) :
    IsContinuousAtEuclid2 f D x₀ y₀ = (∀ ε > 0, ∃ δ > 0, ∀ x y : ℝ, euclid2 x y ∈ D →
      √((x - x₀) ^ 2 + (y - y₀) ^ 2) < δ → |f (euclid2 x y) - f (euclid2 x₀ y₀)| < ε) := rfl

@[simp, grind =] lemma isContinuousAtEuclid2_iff :
    IsContinuousAtEuclid2 f D x₀ y₀ ↔ ∀ ε > 0, ∃ δ > 0, ∀ x y : ℝ, euclid2 x y ∈ D →
      √((x - x₀) ^ 2 + (y - y₀) ^ 2) < δ → |f (euclid2 x y) - f (euclid2 x₀ y₀)| < ε := Iff.rfl

/-- `IsContinuousAtEuclid2 f D x₀ y₀` is equivalent to `ContinuousWithinAt f D (euclid2 x₀ y₀)`. -/
theorem isContinuousAtEuclid2_iff_continuousWithinAt :
    IsContinuousAtEuclid2 f D x₀ y₀ ↔ ContinuousWithinAt f D (euclid2 x₀ y₀) := by
  rw [isContinuousAtEuclid2_iff, Metric.continuousWithinAt_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, h⟩ := h ε hε
    refine ⟨δ, hδ, fun p hp hdist ↦ ?_⟩
    rw [Real.dist_eq, ← euclid2_ofLp p]
    exact h (p.ofLp 0) (p.ofLp 1) (by simpa only [euclid2_ofLp] using hp)
      (by rwa [← dist_euclid2, euclid2_ofLp])
  · obtain ⟨δ, hδ, h⟩ := h ε hε
    exact ⟨δ, hδ, fun x y hxy hdist ↦ Real.dist_eq _ _ ▸ h hxy (by rwa [dist_euclid2])⟩

/-- At an interior point `(x₀, y₀)` of `D`, `IsContinuousAtEuclid2` is equivalent to
`ContinuousAt f (euclid2 x₀ y₀)`. -/
theorem isContinuousAtEuclid2_iff_continuousAt (h₀ : euclid2 x₀ y₀ ∈ interior D) :
    IsContinuousAtEuclid2 f D x₀ y₀ ↔ ContinuousAt f (euclid2 x₀ y₀) := by
  rw [isContinuousAtEuclid2_iff_continuousWithinAt,
    continuousWithinAt_iff_continuousAt (mem_interior_iff_mem_nhds.mp h₀)]

/-- Pointwise `IsContinuousAtEuclid2` across `D` is equivalent to `ContinuousOn f D`. -/
theorem forall_isContinuousAtEuclid2_iff_continuousOn :
    (∀ p ∈ D, IsContinuousAtEuclid2 f D (p.ofLp 0) (p.ofLp 1)) ↔ ContinuousOn f D :=
  ⟨fun h p hp ↦ euclid2_ofLp p ▸ isContinuousAtEuclid2_iff_continuousWithinAt.mp (h p hp),
    fun h p hp ↦ isContinuousAtEuclid2_iff_continuousWithinAt.mpr (by simpa using h p hp)⟩

/-- `f` is Lipschitz continuous in `y` on `D` with real constant `L` if
`|f(x, y₁) - f(x, y₂)| ≤ L * |y₁ - y₂|` whenever `(x, y₁), (x, y₂) ∈ D`. -/
def IsYLipschitzOnWith (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (L : ℝ) : Prop :=
  ∀ x y₁ y₂ : ℝ, euclid2 x y₁ ∈ D → euclid2 x y₂ ∈ D →
    |f (euclid2 x y₁) - f (euclid2 x y₂)| ≤ L * |y₁ - y₂|

lemma isYLipschitzOnWith_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (L : ℝ) :
    IsYLipschitzOnWith f D L = (∀ x y₁ y₂ : ℝ, euclid2 x y₁ ∈ D → euclid2 x y₂ ∈ D →
      |f (euclid2 x y₁) - f (euclid2 x y₂)| ≤ L * |y₁ - y₂|) := rfl

@[grind =] lemma isYLipschitzOnWith_iff :
    IsYLipschitzOnWith f D L ↔ ∀ x y₁ y₂ : ℝ, euclid2 x y₁ ∈ D → euclid2 x y₂ ∈ D →
      |f (euclid2 x y₁) - f (euclid2 x y₂)| ≤ L * |y₁ - y₂| := Iff.rfl

/-- `f` is Lipschitz continuous in `y` on `D` if `IsYLipschitzOnWith f D L` holds for some
`L > 0`. -/
def IsYLipschitzOn (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 2))) : Prop := ∃ L > 0, IsYLipschitzOnWith f D L

lemma isYLipschitzOn_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 2))) :
    IsYLipschitzOn f D = (∃ L > 0, IsYLipschitzOnWith f D L) := rfl

@[grind =] lemma isYLipschitzOn_iff :
    IsYLipschitzOn f D ↔ ∃ L > 0, IsYLipschitzOnWith f D L := Iff.rfl

/-- Enlarging the Lipschitz constant preserves `IsYLipschitzOnWith`. -/
theorem IsYLipschitzOnWith.mono_const (h : IsYLipschitzOnWith f D L₁) (hL : L₁ ≤ L₂) :
    IsYLipschitzOnWith f D L₂ :=
  fun x y₁ y₂ h₁ h₂ ↦ (h x y₁ y₂ h₁ h₂).trans (mul_le_mul_of_nonneg_right hL (abs_nonneg _))

/-- Restricting to a subset of `D` preserves `IsYLipschitzOnWith`. -/
theorem IsYLipschitzOnWith.mono_set (h : IsYLipschitzOnWith f D₂ L) (hD : D₁ ⊆ D₂) :
    IsYLipschitzOnWith f D₁ L := fun x y₁ y₂ h₁ h₂ ↦ h x y₁ y₂ (hD h₁) (hD h₂)

/-- Existence of `L > 0` with `IsYLipschitzOnWith f D L` is equivalent to existence of `L ≥ 0`. -/
theorem isYLipschitzOn_iff_exists_nonneg :
    IsYLipschitzOn f D ↔ ∃ L ≥ 0, IsYLipschitzOnWith f D L :=
  ⟨fun ⟨L, hL, h⟩ ↦ ⟨L, hL.le, h⟩, fun ⟨L, _, h⟩ ↦ ⟨L + 1, by linarith, h.mono_const (by linarith)⟩⟩

/-- For `0 ≤ L`, `IsYLipschitzOnWith f D L` is equivalent to `LipschitzOnWith (Real.toNNReal L)`
on every vertical slice `{y | euclid2 x y ∈ D}`. -/
theorem isYLipschitzOnWith_iff_forall_lipschitzOnWith (hL : 0 ≤ L) :
    IsYLipschitzOnWith f D L ↔ ∀ x : ℝ,
      LipschitzOnWith (Real.toNNReal L) (fun y ↦ f (euclid2 x y)) {y | euclid2 x y ∈ D} := by
  refine ⟨fun h x ↦ lipschitzOnWith_iff_dist_le_mul.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_,
    fun h x y₁ y₂ hy₁ hy₂ ↦ ?_⟩
  · simpa only [Real.dist_eq, Real.coe_toNNReal L hL] using h x y₁ y₂ hy₁ hy₂
  · simpa only [Real.dist_eq, Real.coe_toNNReal L hL] using
      lipschitzOnWith_iff_dist_le_mul.mp (h x) y₁ hy₁ y₂ hy₂

end ContinuityAndLipschitz

/-! ### Closed workspace rectangle, maximum modulus `M`, and guarded step size `h` -/

/-- Closed axis-aligned rectangle `R = {p ∈ ℝ² | |p₀ - x₀| ≤ a ∧ |p₁ - y₀| ≤ b}`. -/
def picardRect (x₀ y₀ a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | |p.ofLp 0 - x₀| ≤ a ∧ |p.ofLp 1 - y₀| ≤ b}
lemma picardRect_def (x₀ y₀ a b : ℝ) :
    picardRect x₀ y₀ a b = {p | |p.ofLp 0 - x₀| ≤ a ∧ |p.ofLp 1 - y₀| ≤ b} := rfl
@[simp, grind =] lemma mem_picardRect_iff {x₀ y₀ a b : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ picardRect x₀ y₀ a b ↔ |p.ofLp 0 - x₀| ≤ a ∧ |p.ofLp 1 - y₀| ≤ b := Iff.rfl
@[grind =] lemma euclid2_mem_picardRect_iff {x₀ y₀ a b x y : ℝ} :
    euclid2 x y ∈ picardRect x₀ y₀ a b ↔ |x - x₀| ≤ a ∧ |y - y₀| ≤ b := Iff.rfl

/-- The center `euclid2 x₀ y₀` belongs to `picardRect x₀ y₀ a b` whenever `0 ≤ a` and `0 ≤ b`. -/
theorem euclid2_self_mem_picardRect {x₀ y₀ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    euclid2 x₀ y₀ ∈ picardRect x₀ y₀ a b := by simp [ha, hb]

/-- `picardRect x₀ y₀ a b` is nonempty whenever `0 ≤ a` and `0 ≤ b`. -/
theorem nonempty_picardRect {x₀ y₀ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (picardRect x₀ y₀ a b).Nonempty := ⟨euclid2 x₀ y₀, euclid2_self_mem_picardRect ha hb⟩

/-- `picardRect x₀ y₀ a b` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_picardRect (x₀ y₀ a b : ℝ) : IsClosed (picardRect x₀ y₀ a b) :=
  (isClosed_le (((PiLp.continuous_apply 2 _ 0).sub continuous_const).abs) continuous_const).inter
    (isClosed_le (((PiLp.continuous_apply 2 _ 1).sub continuous_const).abs) continuous_const)

/-- `picardRect x₀ y₀ a b` is metrically bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_picardRect (x₀ y₀ a b : ℝ) : Bornology.IsBounded (picardRect x₀ y₀ a b) := by
  refine (isBounded_closedBall (x := euclid2 x₀ y₀) (r := max 0 a + max 0 b)).subset fun p hp ↦ ?_
  rw [mem_closedBall, ← euclid2_ofLp p, dist_euclid2, Real.sqrt_le_iff]
  have hsq0 : (p.ofLp 0 - x₀) ^ 2 ≤ (max 0 a) ^ 2 :=
    sq_abs (p.ofLp 0 - x₀) ▸ pow_le_pow_left₀ (abs_nonneg _) (hp.1.trans (le_max_right 0 a)) 2
  have hsq1 : (p.ofLp 1 - y₀) ^ 2 ≤ (max 0 b) ^ 2 :=
    sq_abs (p.ofLp 1 - y₀) ▸ pow_le_pow_left₀ (abs_nonneg _) (hp.2.trans (le_max_right 0 b)) 2
  have hmul : 0 ≤ max 0 a * max 0 b := by positivity
  exact ⟨by positivity, by nlinarith⟩

/-- `picardRect x₀ y₀ a b` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_picardRect (x₀ y₀ a b : ℝ) : IsCompact (picardRect x₀ y₀ a b) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_picardRect x₀ y₀ a b)
    (isBounded_picardRect x₀ y₀ a b)

/-- Supremum `M = sup_{p ∈ R} |f(p)|` of `|f|` over `picardRect x₀ y₀ a b`. -/
noncomputable def picardMaxAbs (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ y₀ a b : ℝ) : ℝ :=
  sSup ((fun p ↦ |f p|) '' picardRect x₀ y₀ a b)
lemma picardMaxAbs_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ y₀ a b : ℝ) :
    picardMaxAbs f x₀ y₀ a b = sSup ((fun p ↦ |f p|) '' picardRect x₀ y₀ a b) := rfl

/-- `picardMaxAbs f x₀ y₀ a b` is nonnegative whenever `0 ≤ a` and `0 ≤ b`. -/
theorem picardMaxAbs_nonneg {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x₀ y₀ a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ picardMaxAbs f x₀ y₀ a b := by
  by_cases hbdd : BddAbove ((fun p ↦ |f p|) '' picardRect x₀ y₀ a b)
  · exact (abs_nonneg (f (euclid2 x₀ y₀))).trans
      (le_csSup hbdd (mem_image_of_mem _ (euclid2_self_mem_picardRect ha hb)))
  · rw [picardMaxAbs, Real.sSup_of_not_bddAbove hbdd]

/-- Pointwise bound `|f p| ≤ picardMaxAbs f x₀ y₀ a b` on `picardRect x₀ y₀ a b`. -/
theorem abs_apply_le_picardMaxAbs {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x₀ y₀ a b : ℝ}
    (hf : ContinuousOn f (picardRect x₀ y₀ a b)) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ picardRect x₀ y₀ a b) : |f p| ≤ picardMaxAbs f x₀ y₀ a b :=
  le_csSup (((isCompact_picardRect x₀ y₀ a b).image_of_continuousOn
    (continuous_abs.comp_continuousOn hf)).bddAbove) (mem_image_of_mem _ hp)

/-- Extreme-value attainment of `picardMaxAbs` on a nonempty `picardRect x₀ y₀ a b`. -/
theorem exists_mem_picardRect_abs_eq_picardMaxAbs {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ y₀ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : ContinuousOn f (picardRect x₀ y₀ a b)) :
    ∃ p ∈ picardRect x₀ y₀ a b, |f p| = picardMaxAbs f x₀ y₀ a b := by
  have hcomp : IsCompact ((fun p ↦ |f p|) '' picardRect x₀ y₀ a b) :=
    (isCompact_picardRect x₀ y₀ a b).image_of_continuousOn hf.abs
  obtain ⟨p, hp, hval⟩ := hcomp.sSup_mem ((nonempty_picardRect ha hb).image (fun p ↦ |f p|))
  exact ⟨p, hp, hval⟩

/-- Guarded Picard step size `h`: equals `min a (b / M)` when `0 < M`, and `a` when `M ≤ 0`. -/
noncomputable def picardStep (a b M : ℝ) : ℝ := if M ≤ 0 then a else min a (b / M)
lemma picardStep_def (a b M : ℝ) : picardStep a b M = if M ≤ 0 then a else min a (b / M) := rfl

/-- When `M ≤ 0`, `picardStep a b M` equals `a`. -/
theorem picardStep_of_nonpos {a b M : ℝ} (hM : M ≤ 0) : picardStep a b M = a := by
  simp [picardStep, hM]

/-- When `0 < M`, `picardStep a b M` equals `min a (b / M)`. -/
theorem picardStep_of_pos {a b M : ℝ} (hM : 0 < M) : picardStep a b M = min a (b / M) := by
  simp [picardStep, not_le.mpr hM]

/-- `picardStep a b M` is strictly positive whenever `0 < a` and `0 < b`. -/
theorem picardStep_pos {a b : ℝ} (M : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < picardStep a b M := by
  rw [picardStep]; split_ifs with hM; exacts [ha, lt_min ha (div_pos hb (not_le.mp hM))]

/-- `picardStep a b M` never exceeds the horizontal half-width `a`. -/
theorem picardStep_le_left (a b M : ℝ) : picardStep a b M ≤ a := by
  rw [picardStep]; split_ifs; exacts [le_rfl, min_le_left a (b / M)]

/-- Vertical containment bound `M * picardStep a b M ≤ b` for `0 ≤ M` and `0 ≤ b`. -/
theorem mul_picardStep_le {a b M : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b) : M * picardStep a b M ≤ b := by
  rw [picardStep]; split_ifs with hM₀
  · simp [le_antisymm hM₀ hM, hb]
  · exact (mul_le_mul_of_nonneg_left (min_le_right a (b / M)) hM).trans_eq
      (mul_div_cancel₀ b (not_le.mp hM₀).ne')

private lemma abs_sub_le_of_mem_Icc_symm {x₀ h x : ℝ} (hx : x ∈ Icc (x₀ - h) (x₀ + h)) :
    |x - x₀| ≤ h := abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- For `0 < a` and `0 < b`, the symmetric Picard interval satisfies `x₀ - h ≤ x₀ + h`. -/
lemma sub_picardStep_le_add {x₀ a b : ℝ} (M : ℝ) (ha : 0 < a) (hb : 0 < b) :
    x₀ - picardStep a b M ≤ x₀ + picardStep a b M := by
  have hh := picardStep_pos M ha hb; linarith

/-! ### Initial value problem solutions and equivalence with the integral equation -/

/-- `y : ℝ → ℝ` solves `dy/dx = f(x, y), y(x₀) = y₀` on `I ⊆ ℝ` with values in `D ⊆ ℝ²`. -/
def IsPicardSolutionOn (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (x₀ y₀ : ℝ) (I : Set ℝ) (y : ℝ → ℝ) : Prop :=
  y x₀ = y₀ ∧ (∀ x ∈ I, euclid2 x (y x) ∈ D) ∧
    ∀ x ∈ I, HasDerivWithinAt y (f (euclid2 x (y x))) I x
lemma isPicardSolutionOn_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (x₀ y₀ : ℝ) (I : Set ℝ) (y : ℝ → ℝ) :
    IsPicardSolutionOn f D x₀ y₀ I y = (y x₀ = y₀ ∧ (∀ x ∈ I, euclid2 x (y x) ∈ D) ∧
      ∀ x ∈ I, HasDerivWithinAt y (f (euclid2 x (y x))) I x) := rfl
@[simp, grind =] lemma isPicardSolutionOn_iff {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 2))} {x₀ y₀ : ℝ} {I : Set ℝ} {y : ℝ → ℝ} :
    IsPicardSolutionOn f D x₀ y₀ I y ↔ y x₀ = y₀ ∧ (∀ x ∈ I, euclid2 x (y x) ∈ D) ∧
      ∀ x ∈ I, HasDerivWithinAt y (f (euclid2 x (y x))) I x := Iff.rfl

/-- Any `IsPicardSolutionOn` solution on `I` is continuous on `I`. -/
theorem IsPicardSolutionOn.continuousOn {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 2))} {x₀ y₀ : ℝ} {I : Set ℝ} {y : ℝ → ℝ}
    (hy : IsPicardSolutionOn f D x₀ y₀ I y) : ContinuousOn y I :=
  HasDerivWithinAt.continuousOn hy.2.2

private lemma hasDerivWithinAt_const_add_integral_Icc {u v x₀ y₀ : ℝ} {g : ℝ → ℝ}
    (hx₀ : x₀ ∈ Icc u v) (hg : ContinuousOn g (Icc u v)) {x : ℝ} (hx : x ∈ Icc u v) :
    HasDerivWithinAt (fun s ↦ y₀ + ∫ t in x₀..s, g t) (g x) (Icc u v) x := by
  have hFact : Fact (x ∈ Icc u v) := ⟨hx⟩
  exact (intervalIntegral.integral_hasDerivWithinAt_right
    (hg.mono (uIcc_subset_Icc hx₀ hx)).intervalIntegrable
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hg x hx)).const_add y₀

private lemma isPicardSolutionOn_Icc_iff_integral_aux {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 2))} {x₀ y₀ u v : ℝ} (hx₀ : x₀ ∈ Icc u v)
    (hf : ContinuousOn f D) {y : ℝ → ℝ} :
    IsPicardSolutionOn f D x₀ y₀ (Icc u v) y ↔ ContinuousOn y (Icc u v) ∧
      (∀ x ∈ Icc u v, euclid2 x (y x) ∈ D) ∧
      ∀ x ∈ Icc u v, y x = y₀ + ∫ t in x₀..x, f (euclid2 t (y t)) := by
  refine ⟨fun ⟨hy₀, hmem, hderiv⟩ ↦ ?_, fun ⟨hy_cont, hmem, hint_eq⟩ ↦ ?_⟩
  · have hy_cont : ContinuousOn y (Icc u v) := HasDerivWithinAt.continuousOn hderiv
    have hg_cont := hf.comp (continuousOn_euclid2_graph hy_cont) hmem
    refine ⟨hy_cont, hmem, fun x hx ↦ ?_⟩
    have hsub : uIcc x₀ x ⊆ Icc u v := uIcc_subset_Icc hx₀ hx
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right (hy_cont.mono hsub)
      (fun t ht ↦ ((hderiv t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt (le_min hx₀.1 hx.1) ht.1)
          (lt_of_lt_of_le ht.2 (max_le hx₀.2 hx.2)))).hasDerivWithinAt)
      (hg_cont.mono hsub).intervalIntegrable
    linarith
  · have hg_cont := hf.comp (continuousOn_euclid2_graph hy_cont) hmem
    exact ⟨by simpa using hint_eq x₀ hx₀, hmem, fun x hx ↦
      (hasDerivWithinAt_const_add_integral_Icc hx₀ hg_cont hx).congr
        (fun s hs ↦ hint_eq s hs) (hint_eq x hx)⟩

/-- On `Icc (x₀ - h) (x₀ + h)` (`0 < h`), `IsPicardSolutionOn` is equivalent to continuity of `y`,
graph containment in `D`, and `y x = y₀ + ∫ t in x₀..x, f(t, y t)`. -/
theorem isPicardSolutionOn_iff_integral {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 2))} {x₀ y₀ h : ℝ} (hh : 0 < h)
    (hf : ContinuousOn f D) {y : ℝ → ℝ} :
    IsPicardSolutionOn f D x₀ y₀ (Icc (x₀ - h) (x₀ + h)) y ↔
      ContinuousOn y (Icc (x₀ - h) (x₀ + h)) ∧
        (∀ x ∈ Icc (x₀ - h) (x₀ + h), euclid2 x (y x) ∈ D) ∧
        ∀ x ∈ Icc (x₀ - h) (x₀ + h), y x = y₀ + ∫ t in x₀..x, f (euclid2 t (y t)) :=
  isPicardSolutionOn_Icc_iff_integral_aux ⟨by linarith, by linarith⟩ hf

/-- On `Icc x₀ (x₀ + h)` (`0 < h`), `IsPicardSolutionOn` is equivalent to continuity of `y`, graph
containment in `D`, and `y x = y₀ + ∫ t in x₀..x, f(t, y t)`. -/
theorem isPicardSolutionOn_Icc_right_iff_integral {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 2))} {x₀ y₀ h : ℝ} (hh : 0 < h)
    (hf : ContinuousOn f D) {y : ℝ → ℝ} :
    IsPicardSolutionOn f D x₀ y₀ (Icc x₀ (x₀ + h)) y ↔
      ContinuousOn y (Icc x₀ (x₀ + h)) ∧ (∀ x ∈ Icc x₀ (x₀ + h), euclid2 x (y x) ∈ D) ∧
        ∀ x ∈ Icc x₀ (x₀ + h), y x = y₀ + ∫ t in x₀..x, f (euclid2 t (y t)) :=
  isPicardSolutionOn_Icc_iff_integral_aux ⟨le_rfl, by linarith⟩ hf

/-! ### Picard's successive approximations, well-definedness, and factorial bounds -/

/-- Picard's successive approximations `φ₀(x) = y₀`,
`φ_{n+1}(x) = y₀ + ∫_{x₀}^x f(t, φₙ(t)) dt`. -/
noncomputable def picardIterate (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ y₀ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ y₀
  | n + 1 => fun x ↦ y₀ + ∫ t in x₀..x, f (euclid2 t (picardIterate f x₀ y₀ n t))
lemma picardIterate_zero_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ y₀ : ℝ) :
    picardIterate f x₀ y₀ 0 = fun _ ↦ y₀ := rfl
@[simp, grind =] lemma picardIterate_zero (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ y₀ x : ℝ) :
    picardIterate f x₀ y₀ 0 x = y₀ := rfl
@[simp, grind =]
lemma picardIterate_succ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ y₀ : ℝ) (n : ℕ) (x : ℝ) :
    picardIterate f x₀ y₀ (n + 1) x =
      y₀ + ∫ t in x₀..x, f (euclid2 t (picardIterate f x₀ y₀ n t)) := rfl

/-- Every Picard iterate satisfies the initial condition `φₙ(x₀) = y₀`. -/
@[simp, grind =]
theorem picardIterate_eval_center (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ y₀ : ℝ) (n : ℕ) :
    picardIterate f x₀ y₀ n x₀ = y₀ := by cases n <;> simp

section PicardIterates

variable {f : EuclideanSpace ℝ (Fin 2) → ℝ} {D : Set (EuclideanSpace ℝ (Fin 2))}
  {x₀ y₀ a b L : ℝ}

private lemma picardIterate_induction (ha : 0 < a) (hb : 0 < b)
    (hR : picardRect x₀ y₀ a b ⊆ D) (hf : ContinuousOn f D) (n : ℕ) :
    let M := picardMaxAbs f x₀ y₀ a b; let h := picardStep a b M
    ContinuousOn (picardIterate f x₀ y₀ n) (Icc (x₀ - h) (x₀ + h)) ∧
      ∀ x ∈ Icc (x₀ - h) (x₀ + h), |picardIterate f x₀ y₀ n x - y₀| ≤ M * |x - x₀| := by
  have hfR : ContinuousOn f (picardRect x₀ y₀ a b) := hf.mono hR
  have hM0 : 0 ≤ picardMaxAbs f x₀ y₀ a b := picardMaxAbs_nonneg ha.le hb.le
  have hh_pos := picardStep_pos (picardMaxAbs f x₀ y₀ a b) ha hb
  have hh_le_a := picardStep_le_left a b (picardMaxAbs f x₀ y₀ a b)
  have hMh := mul_picardStep_le (a := a) hM0 hb.le
  induction n with
  | zero =>
    refine ⟨continuousOn_const, fun x _ ↦ ?_⟩
    simp only [picardIterate_zero, sub_self, abs_zero]; positivity
  | succ n ih =>
    obtain ⟨hcont_n, hbound_n⟩ := ih
    set M := picardMaxAbs f x₀ y₀ a b; set h := picardStep a b M
    have hmem_R : ∀ t ∈ Icc (x₀ - h) (x₀ + h),
        euclid2 t (picardIterate f x₀ y₀ n t) ∈ picardRect x₀ y₀ a b := fun t ht ↦
      have htx := abs_sub_le_of_mem_Icc_symm ht
      ⟨htx.trans hh_le_a, (hbound_n t ht).trans ((mul_le_mul_of_nonneg_left htx hM0).trans hMh)⟩
    have hg_cont := hfR.comp (continuousOn_euclid2_graph hcont_n) hmem_R
    have hderiv_succ : ∀ x ∈ Icc (x₀ - h) (x₀ + h),
        HasDerivWithinAt (picardIterate f x₀ y₀ (n + 1))
          (f (euclid2 x (picardIterate f x₀ y₀ n x))) (Icc (x₀ - h) (x₀ + h)) x :=
      fun x hx ↦ hasDerivWithinAt_const_add_integral_Icc ⟨by linarith, by linarith⟩ hg_cont hx
    refine ⟨HasDerivWithinAt.continuousOn hderiv_succ, fun x hx ↦ ?_⟩
    simp only [picardIterate_succ, add_sub_cancel_left, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    have htI := uIcc_subset_Icc ⟨by linarith, by linarith⟩ hx (uIoc_subset_uIcc ht)
    simpa only [Real.norm_eq_abs] using abs_apply_le_picardMaxAbs hfR (hmem_R t htI)

/-- Every Picard iterate `φₙ` is continuous on `Icc (x₀ - h) (x₀ + h)`. -/
theorem continuousOn_picardIterate (ha : 0 < a) (hb : 0 < b) (hR : picardRect x₀ y₀ a b ⊆ D)
    (hf : ContinuousOn f D) (n : ℕ) :
    ContinuousOn (picardIterate f x₀ y₀ n)
      (Icc (x₀ - picardStep a b (picardMaxAbs f x₀ y₀ a b))
        (x₀ + picardStep a b (picardMaxAbs f x₀ y₀ a b))) :=
  (picardIterate_induction ha hb hR hf n).1

/-- Pointwise growth bound `|φₙ(x) - y₀| ≤ M * |x - x₀|` and `≤ b` on `Icc (x₀ - h) (x₀ + h)`. -/
theorem abs_picardIterate_sub_le (ha : 0 < a) (hb : 0 < b) (hR : picardRect x₀ y₀ a b ⊆ D)
    (hf : ContinuousOn f D) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (x₀ - picardStep a b (picardMaxAbs f x₀ y₀ a b))
      (x₀ + picardStep a b (picardMaxAbs f x₀ y₀ a b))) :
    |picardIterate f x₀ y₀ n x - y₀| ≤ picardMaxAbs f x₀ y₀ a b * |x - x₀| ∧
      |picardIterate f x₀ y₀ n x - y₀| ≤ b := by
  have h1 := (picardIterate_induction ha hb hR hf n).2 x hx
  have hM0 : 0 ≤ picardMaxAbs f x₀ y₀ a b := picardMaxAbs_nonneg ha.le hb.le
  exact ⟨h1, h1.trans ((mul_le_mul_of_nonneg_left (abs_sub_le_of_mem_Icc_symm hx) hM0).trans
    (mul_picardStep_le hM0 hb.le))⟩

/-- Every Picard iterate graph point `(x, φₙ(x))` lies in `picardRect x₀ y₀ a b`. -/
theorem euclid2_picardIterate_mem_picardRect (ha : 0 < a) (hb : 0 < b)
    (hR : picardRect x₀ y₀ a b ⊆ D) (hf : ContinuousOn f D) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (x₀ - picardStep a b (picardMaxAbs f x₀ y₀ a b))
      (x₀ + picardStep a b (picardMaxAbs f x₀ y₀ a b))) :
    euclid2 x (picardIterate f x₀ y₀ n x) ∈ picardRect x₀ y₀ a b :=
  ⟨(abs_sub_le_of_mem_Icc_symm hx).trans (picardStep_le_left a b _),
    (abs_picardIterate_sub_le ha hb hR hf n hx).2⟩

private lemma continuousOn_comp_picardIterate (ha : 0 < a) (hb : 0 < b)
    (hR : picardRect x₀ y₀ a b ⊆ D) (hf : ContinuousOn f D) (n : ℕ) :
    ContinuousOn (fun t ↦ f (euclid2 t (picardIterate f x₀ y₀ n t)))
      (Icc (x₀ - picardStep a b (picardMaxAbs f x₀ y₀ a b))
        (x₀ + picardStep a b (picardMaxAbs f x₀ y₀ a b))) :=
  (hf.mono hR).comp (continuousOn_euclid2_graph (continuousOn_picardIterate ha hb hR hf n))
    fun _ ht ↦ euclid2_picardIterate_mem_picardRect ha hb hR hf n ht

/-- Well-definedness: `t ↦ f(t, φₙ(t))` is interval-integrable from `x₀` to `x`. -/
theorem intervalIntegrable_comp_picardIterate (ha : 0 < a) (hb : 0 < b)
    (hR : picardRect x₀ y₀ a b ⊆ D) (hf : ContinuousOn f D) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (x₀ - picardStep a b (picardMaxAbs f x₀ y₀ a b))
      (x₀ + picardStep a b (picardMaxAbs f x₀ y₀ a b))) :
    IntervalIntegrable (fun t ↦ f (euclid2 t (picardIterate f x₀ y₀ n t)))
      MeasureTheory.volume x₀ x := by
  have hh_pos := picardStep_pos (picardMaxAbs f x₀ y₀ a b) ha hb
  exact ((continuousOn_comp_picardIterate ha hb hR hf n).mono
    (uIcc_subset_Icc ⟨by linarith, by linarith⟩ hx)).intervalIntegrable

/-- `φ_{n+1}` has derivative `f(x, φₙ(x))` within `Icc (x₀ - h) (x₀ + h)` at every `x` in it. -/
theorem hasDerivWithinAt_picardIterate_succ (ha : 0 < a) (hb : 0 < b)
    (hR : picardRect x₀ y₀ a b ⊆ D) (hf : ContinuousOn f D) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (x₀ - picardStep a b (picardMaxAbs f x₀ y₀ a b))
      (x₀ + picardStep a b (picardMaxAbs f x₀ y₀ a b))) :
    HasDerivWithinAt (picardIterate f x₀ y₀ (n + 1)) (f (euclid2 x (picardIterate f x₀ y₀ n x)))
      (Icc (x₀ - picardStep a b (picardMaxAbs f x₀ y₀ a b))
        (x₀ + picardStep a b (picardMaxAbs f x₀ y₀ a b))) x := by
  have hh_pos := picardStep_pos (picardMaxAbs f x₀ y₀ a b) ha hb
  exact hasDerivWithinAt_const_add_integral_Icc ⟨by linarith, by linarith⟩
    (continuousOn_comp_picardIterate ha hb hR hf n) hx

private lemma abs_intervalIntegral_le_of_le_pow_sub_of_nonneg {g : ℝ → ℝ} {u C : ℝ} {k : ℕ}
    (hu : 0 ≤ u) (hbound : ∀ t ∈ Icc 0 u, |g t| ≤ C * t ^ k) :
    |∫ t in (0 : ℝ)..u, g t| ≤ C * u ^ (k + 1) / (k + 1) := by
  have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hmaj_int : IntervalIntegrable (fun t ↦ C * t ^ k) volume 0 u :=
    (continuous_const.mul (continuous_id.pow k)).intervalIntegrable 0 u
  have h1 : ‖∫ t in (0 : ℝ)..u, g t‖ ≤ ∫ t in (0 : ℝ)..u, C * t ^ k := by
    refine intervalIntegral.norm_integral_le_of_norm_le hu ?_ hmaj_int
    filter_upwards with t ht
    rw [Real.norm_eq_abs]; exact hbound t (Ioc_subset_Icc_self ht)
  have hd : ∀ t ∈ uIcc 0 u, HasDerivAt (fun s ↦ C * s ^ (k + 1) / (k + 1)) (C * t ^ k) t :=
    fun t _ ↦ ((((hasDerivAt_id t).fun_pow (k + 1)).const_mul C).div_const
      ((k : ℝ) + 1)).congr_deriv (by dsimp; push_cast; field_simp)
  rw [← Real.norm_eq_abs]; refine h1.trans_eq ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hmaj_int]; simp

private lemma abs_intervalIntegral_le_of_le_pow_abs_sub {g : ℝ → ℝ} {x C : ℝ} {k : ℕ}
    (hbound : ∀ t ∈ uIcc x₀ x, |g t| ≤ C * |t - x₀| ^ k) :
    |∫ t in x₀..x, g t| ≤ C * |x - x₀| ^ (k + 1) / (k + 1) := by
  rcases le_total x₀ x with hle | hle
  · have hchg : ∫ t in (0 : ℝ)..(x - x₀), g (t + x₀) = ∫ t in x₀..x, g t := by simp
    rw [← hchg, abs_of_nonneg (sub_nonneg.mpr hle)]
    refine abs_intervalIntegral_le_of_le_pow_sub_of_nonneg (sub_nonneg.mpr hle) fun t ht ↦ ?_
    have hmem : t + x₀ ∈ uIcc x₀ x := uIcc_of_le hle ▸ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa [abs_of_nonneg ht.1] using hbound (t + x₀) hmem
  · have hchg : ∫ t in (0 : ℝ)..(x₀ - x), g (x₀ - t) = ∫ t in x..x₀, g t := by simp
    rw [intervalIntegral.integral_symm, abs_neg, ← hchg, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hle)]
    refine abs_intervalIntegral_le_of_le_pow_sub_of_nonneg (sub_nonneg.mpr hle) fun t ht ↦ ?_
    have hmem : x₀ - t ∈ uIcc x₀ x := uIcc_of_ge hle ▸ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa [abs_of_nonneg ht.1] using hbound (x₀ - t) hmem

/-- Inductive factorial bound `|φ_{n+1}(x) - φₙ(x)| ≤ L^n * M * |x - x₀|^{n+1} / (n + 1)!` on
`Icc (x₀ - h) (x₀ + h)` for all `L ≥ 0`. -/
theorem abs_picardIterate_succ_sub_le (ha : 0 < a) (hb : 0 < b) (hR : picardRect x₀ y₀ a b ⊆ D)
    (hf : ContinuousOn f D) (hLip : IsYLipschitzOnWith f D L) (hL : 0 ≤ L) (n : ℕ) :
    ∀ x ∈ Icc (x₀ - picardStep a b (picardMaxAbs f x₀ y₀ a b))
      (x₀ + picardStep a b (picardMaxAbs f x₀ y₀ a b)),
      |picardIterate f x₀ y₀ (n + 1) x - picardIterate f x₀ y₀ n x| ≤
        L ^ n * picardMaxAbs f x₀ y₀ a b * |x - x₀| ^ (n + 1) / (n + 1).factorial := by
  have hh_pos := picardStep_pos (picardMaxAbs f x₀ y₀ a b) ha hb
  induction n with
  | zero => intro x hx; simpa [Nat.factorial] using (abs_picardIterate_sub_le ha hb hR hf 1 hx).1
  | succ n ih =>
    intro x hx
    set M := picardMaxAbs f x₀ y₀ a b; set h := picardStep a b M
    rw [picardIterate_succ f x₀ y₀ (n + 1) x, picardIterate_succ f x₀ y₀ n x,
      add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        (intervalIntegrable_comp_picardIterate ha hb hR hf (n + 1) hx)
        (intervalIntegrable_comp_picardIterate ha hb hR hf n hx)]
    have hstep := abs_intervalIntegral_le_of_le_pow_abs_sub (x₀ := x₀) (x := x)
      (C := L ^ (n + 1) * M / (n + 1).factorial) (k := n + 1) fun t ht ↦ by
        have htI := uIcc_subset_Icc ⟨by linarith, by linarith⟩ hx ht
        calc
          |f (euclid2 t (picardIterate f x₀ y₀ (n + 1) t)) -
              f (euclid2 t (picardIterate f x₀ y₀ n t))|
            ≤ L * |picardIterate f x₀ y₀ (n + 1) t - picardIterate f x₀ y₀ n t| :=
              hLip t _ _ (hR (euclid2_picardIterate_mem_picardRect ha hb hR hf (n + 1) htI))
                (hR (euclid2_picardIterate_mem_picardRect ha hb hR hf n htI))
          _ ≤ L * (L ^ n * M * |t - x₀| ^ (n + 1) / (n + 1).factorial) :=
              mul_le_mul_of_nonneg_left (ih t htI) hL
          _ = (L ^ (n + 1) * M / (n + 1).factorial) * |t - x₀| ^ (n + 1) := by rw [pow_succ']; ring
    refine hstep.trans_eq ?_
    rw [div_mul_eq_mul_div, div_div, Nat.factorial_succ (n + 1)]; congr 1; push_cast; ring

/-- Uniform step bound `|φ_{n+1}(x) - φₙ(x)| ≤ L^n * M * h^{n+1} / (n + 1)!`. -/
theorem abs_picardIterate_succ_sub_le_step (ha : 0 < a) (hb : 0 < b)
    (hR : picardRect x₀ y₀ a b ⊆ D) (hf : ContinuousOn f D)
    (hLip : IsYLipschitzOnWith f D L) (hL : 0 ≤ L) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (x₀ - picardStep a b (picardMaxAbs f x₀ y₀ a b))
      (x₀ + picardStep a b (picardMaxAbs f x₀ y₀ a b))) :
    |picardIterate f x₀ y₀ (n + 1) x - picardIterate f x₀ y₀ n x| ≤
      L ^ n * picardMaxAbs f x₀ y₀ a b *
        picardStep a b (picardMaxAbs f x₀ y₀ a b) ^ (n + 1) / (n + 1).factorial := by
  have hM0 : 0 ≤ picardMaxAbs f x₀ y₀ a b := picardMaxAbs_nonneg ha.le hb.le
  have htx := abs_sub_le_of_mem_Icc_symm hx
  refine (abs_picardIterate_succ_sub_le ha hb hR hf hLip hL n x hx).trans ?_; gcongr

/-- When `0 < L`, the uniform factorial bound rearranges to
`(M / L) * ((L * h)^{n+1} / (n + 1)!)`. -/
theorem picardIterate_step_bound_eq_div_mul {M h : ℝ} (hL : 0 < L) (n : ℕ) :
    L ^ n * M * h ^ (n + 1) / (n + 1).factorial =
      (M / L) * ((L * h) ^ (n + 1) / (n + 1).factorial) := by
  have hLne : L ≠ 0 := hL.ne'; rw [mul_pow, pow_succ]; field_simp; ring

/-- Combined uniform step bound in `(M / L) * ((L * h)^{n+1} / (n + 1)!)` form when `0 < L`. -/
theorem abs_picardIterate_succ_sub_le_div_mul (ha : 0 < a) (hb : 0 < b)
    (hR : picardRect x₀ y₀ a b ⊆ D) (hf : ContinuousOn f D)
    (hLip : IsYLipschitzOnWith f D L) (hL : 0 < L) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (x₀ - picardStep a b (picardMaxAbs f x₀ y₀ a b))
      (x₀ + picardStep a b (picardMaxAbs f x₀ y₀ a b))) :
    |picardIterate f x₀ y₀ (n + 1) x - picardIterate f x₀ y₀ n x| ≤
      (picardMaxAbs f x₀ y₀ a b / L) *
        ((L * picardStep a b (picardMaxAbs f x₀ y₀ a b)) ^ (n + 1) / (n + 1).factorial) :=
  (abs_picardIterate_succ_sub_le_step ha hb hR hf hLip hL.le n hx).trans_eq
    (picardIterate_step_bound_eq_div_mul hL n)

/-- Zeroth-iterate comparison `|φ₁(x) - φ₀(x)| ≤ M * (x - x₀)` on `Icc x₀ (x₀ + h)`. -/
theorem abs_picardIterate_one_sub_zero_le (ha : 0 < a) (hb : 0 < b)
    (hR : picardRect x₀ y₀ a b ⊆ D) (hf : ContinuousOn f D) {x : ℝ}
    (hx : x ∈ Icc x₀ (x₀ + picardStep a b (picardMaxAbs f x₀ y₀ a b))) :
    |picardIterate f x₀ y₀ 1 x - picardIterate f x₀ y₀ 0 x| ≤
      picardMaxAbs f x₀ y₀ a b * (x - x₀) := by
  have hh_pos := picardStep_pos (picardMaxAbs f x₀ y₀ a b) ha hb
  simpa only [picardIterate_zero, abs_of_nonneg (sub_nonneg.mpr hx.1)] using
    (abs_picardIterate_sub_le ha hb hR hf 1 ⟨by linarith [hx.1], hx.2⟩).1

/-- First-iterate comparison `|φ₂(x) - φ₁(x)| ≤ L * M * (x - x₀)² / 2` on `Icc x₀ (x₀ + h)`. -/
theorem abs_picardIterate_two_sub_one_le (ha : 0 < a) (hb : 0 < b)
    (hR : picardRect x₀ y₀ a b ⊆ D) (hf : ContinuousOn f D)
    (hLip : IsYLipschitzOnWith f D L) (hL : 0 ≤ L) {x : ℝ}
    (hx : x ∈ Icc x₀ (x₀ + picardStep a b (picardMaxAbs f x₀ y₀ a b))) :
    |picardIterate f x₀ y₀ 2 x - picardIterate f x₀ y₀ 1 x| ≤
      L * picardMaxAbs f x₀ y₀ a b * (x - x₀) ^ 2 / 2 := by
  have hh_pos := picardStep_pos (picardMaxAbs f x₀ y₀ a b) ha hb
  have h1 := abs_picardIterate_succ_sub_le ha hb hR hf hLip hL 1 x ⟨by linarith [hx.1], hx.2⟩
  have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  change |picardIterate f x₀ y₀ 2 x - picardIterate f x₀ y₀ 1 x| ≤
    L ^ 1 * picardMaxAbs f x₀ y₀ a b * |x - x₀| ^ 2 / (Nat.factorial 2 : ℝ) at h1
  rwa [pow_one, abs_of_nonneg (sub_nonneg.mpr hx.1), hfac] at h1

/-- Second-iterate comparison `|φ₃(x) - φ₂(x)| ≤ L² * M * (x - x₀)³ / 6` on `Icc x₀ (x₀ + h)`. -/
theorem abs_picardIterate_three_sub_two_le (ha : 0 < a) (hb : 0 < b)
    (hR : picardRect x₀ y₀ a b ⊆ D) (hf : ContinuousOn f D)
    (hLip : IsYLipschitzOnWith f D L) (hL : 0 ≤ L) {x : ℝ}
    (hx : x ∈ Icc x₀ (x₀ + picardStep a b (picardMaxAbs f x₀ y₀ a b))) :
    |picardIterate f x₀ y₀ 3 x - picardIterate f x₀ y₀ 2 x| ≤
      L ^ 2 * picardMaxAbs f x₀ y₀ a b * (x - x₀) ^ 3 / 6 := by
  have hh_pos := picardStep_pos (picardMaxAbs f x₀ y₀ a b) ha hb
  have h2 := abs_picardIterate_succ_sub_le ha hb hR hf hLip hL 2 x ⟨by linarith [hx.1], hx.2⟩
  have hfac : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  change |picardIterate f x₀ y₀ 3 x - picardIterate f x₀ y₀ 2 x| ≤
    L ^ 2 * picardMaxAbs f x₀ y₀ a b * |x - x₀| ^ 3 / (Nat.factorial 3 : ℝ) at h2
  rwa [abs_of_nonneg (sub_nonneg.mpr hx.1), hfac] at h2

end PicardIterates

end Papers.arxiv_2512_01050
