module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Gryshchuk, S. A. Plaksa, "A
   hypercomplex method for solving piecewise continuous biharmonic problem in domains with
   corner points", arXiv:2504.17351, https://arxiv.org/abs/2504.17351. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Singular Integrals on the Unit Circle with Corner Points: Foundations

This module provides the foundational corner-distance geometry, Cauchy principal value definitions,
circle arc-chord integral bounds, and Dini modulus convergence lemmas needed for Section 3.1 of
S. V. Gryshchuk and S. A. Plaksa, "A hypercomplex method for solving piecewise continuous
biharmonic problem in domains with corner points" (`arXiv:2504.17351`).

## Main declarations

* `cornerSet`, `mathcalR0`, `mathcalR`, `closedDiskAt`, `cornerNbhd`, `nearestCirclePt`: corner
  geometry and metric helpers on `Metric.closedBall (0 : ℂ) 1`.
* `truncCauchyIntegral`, `HasCauchyPV`, `cauchyPV`, `hasCauchyPV_of_mem_ball`,
  `hasCauchyPV_of_circleIntegrable`: Cauchy principal value integrals on the unit circle.
* `integral_indicator_closedDiskAt_le`, `circleIntegrable_norm_sub_rpow_neg`,
  `integral_indicator_closedDiskAt_norm_sub_rpow_neg_le`,
  `integral_indicator_compl_closedDiskAt_norm_sub_rpow_neg_le`,
  `circleIntegrable_modulus_div_norm`,
  `integral_indicator_closedDiskAt_modulus_div_norm_le`,
  `integral_indicator_closedDiskAt_modulus_div_norm_le_exact`,
  `integral_indicator_compl_closedDiskAt_modulus_div_norm_sq_le`: circle comparison bounds.
* `tendsto_nhdsWithin_zero_of_intervalIntegrable_div`, `tendsto_mul_integral_div_sq`: Dini modulus
  convergence lemmas.

## Source correspondence

Supports the proofs of Section 3.1 of `main.tex`
(`arXiv:2504.17351`), preparing for the boundary limit, oscillation, and corner-weight estimates.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_17351

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval Real

/-! ### Section 1: Corner Geometry -/

section CornerGeometry

/-- The finite set of corner preimages on the unit circle. -/
def cornerSet {m : ℕ} (X : Fin m → ℂ) : Set ℂ := Set.range X

/-- Definitional unfolding for `cornerSet`. -/
theorem cornerSet_def {m : ℕ} (X : Fin m → ℂ) : cornerSet X = Set.range X := rfl

@[simp, grind =]
theorem mem_cornerSet_iff {m : ℕ} (X : Fin m → ℂ) (Z : ℂ) :
    Z ∈ cornerSet X ↔ ∃ j : Fin m, X j = Z := Iff.rfl

/-- Minimum pairwise distance among distinct corner points (`1` when `m ≤ 1`). -/
noncomputable def mathcalR0 {m : ℕ} (X : Fin m → ℂ) : ℝ :=
  if hm : m ≤ 1 then 1 else
    (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2).inf'
      (by
        have hm1 : 1 < m := lt_of_not_ge hm
        exact ⟨(⟨0, by omega⟩, ⟨1, hm1⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩⟩)
      fun p ↦ ‖X p.1 - X p.2‖

/-- `mathcalR0` equals `1` when `m ≤ 1`. -/
theorem mathcalR0_of_le_one {m : ℕ} (X : Fin m → ℂ) (hm : m ≤ 1) : mathcalR0 X = 1 :=
  dite_eq_left hm

/-- `mathcalR0` is strictly positive when the corner family is injective. -/
theorem mathcalR0_pos {m : ℕ} {X : Fin m → ℂ} (hX : Function.Injective X) : 0 < mathcalR0 X := by
  by_cases hm : m ≤ 1
  · rw [mathcalR0_of_le_one X hm]; exact one_pos
  · rw [mathcalR0, dite_eq_right hm, Finset.lt_inf'_iff]
    exact fun p hp ↦ norm_pos_iff.2 (sub_ne_zero.2 (hX.ne (Finset.mem_filter.1 hp).2))

/-- `mathcalR0` is bounded above by `2` when all corner points lie on the unit circle. -/
theorem mathcalR0_le_two {m : ℕ} {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) :
    mathcalR0 X ≤ 2 := by
  by_cases hm : m ≤ 1
  · rw [mathcalR0_of_le_one X hm]; norm_num
  · have hm1 : 1 < m := lt_of_not_ge hm
    let j₀ : Fin m := ⟨0, by omega⟩
    let j₁ : Fin m := ⟨1, hm1⟩
    have hinf : mathcalR0 X ≤ ‖X j₀ - X j₁‖ := by
      rw [mathcalR0, dite_eq_right hm]
      exact Finset.inf'_le (fun p : Fin m × Fin m ↦ ‖X p.1 - X p.2‖)
        (Finset.mem_filter.2 ⟨Finset.mem_univ (j₀, j₁), by simp [j₀, j₁]⟩)
    calc
      mathcalR0 X ≤ ‖X j₀ - X j₁‖ := hinf
      _ ≤ ‖X j₀‖ + ‖X j₁‖ := norm_sub_le _ _
      _ = 2 := by
        rw [mem_sphere_zero_iff_norm.1 (hX j₀), mem_sphere_zero_iff_norm.1 (hX j₁)]
        norm_num

/-- `mathcalR0 X` bounds the distance between any two distinct corner points from below. -/
theorem mathcalR0_le_dist {m : ℕ} (X : Fin m → ℂ) {j k : Fin m} (hjk : j ≠ k) :
    mathcalR0 X ≤ ‖X j - X k‖ := by
  have hm : ¬ m ≤ 1 := fun hm1 ↦ hjk (Fin.ext (by omega))
  rw [mathcalR0, dite_eq_right hm]
  exact Finset.inf'_le (fun p : Fin m × Fin m ↦ ‖X p.1 - X p.2‖)
    (Finset.mem_filter.2 ⟨Finset.mem_univ (j, k), hjk⟩)

/-- Distance from `Z` to the nearest corner point (`0` when `m = 0`). -/
noncomputable def mathcalR {m : ℕ} (X : Fin m → ℂ) (Z : ℂ) : ℝ :=
  if hm : 0 < m then Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun j ↦ ‖Z - X j‖
  else 0

/-- `mathcalR` is always nonnegative. -/
theorem mathcalR_nonneg {m : ℕ} (X : Fin m → ℂ) (Z : ℂ) : 0 ≤ mathcalR X Z := by
  by_cases hm : 0 < m
  · rw [mathcalR, dite_eq_left hm, Finset.le_inf'_iff]; exact fun _ _ ↦ norm_nonneg _
  · rw [mathcalR, dite_eq_right hm]

/-- `mathcalR X Z` is bounded above by the distance to any corner point `X j`. -/
theorem mathcalR_le_norm_sub {m : ℕ} (X : Fin m → ℂ) (Z : ℂ) (j : Fin m) :
    mathcalR X Z ≤ ‖Z - X j‖ := by
  rw [mathcalR, dite_eq_left j.pos]
  exact Finset.inf'_le (fun k : Fin m ↦ ‖Z - X k‖) (Finset.mem_univ j)

/-- For `0 < m`, `0 < mathcalR X Z` holds if and only if `Z ∉ cornerSet X`. -/
theorem mathcalR_pos_iff {m : ℕ} {X : Fin m → ℂ} (hm : 0 < m) (Z : ℂ) :
    0 < mathcalR X Z ↔ Z ∉ cornerSet X := by
  rw [mathcalR, dite_eq_left hm, Finset.lt_inf'_iff, mem_cornerSet_iff, not_exists]
  refine ⟨fun h j hj ↦ ?_, fun h j _ ↦ norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm (h j)))⟩
  have hlt := h j (Finset.mem_univ j)
  rw [hj, sub_self, norm_zero] at hlt
  exact lt_irrefl 0 hlt

/-- `mathcalR X` is `1`-Lipschitz in `Z`. -/
theorem norm_sub_le_mathcalR {m : ℕ} (X : Fin m → ℂ) (Z₁ Z₂ : ℂ) :
    |mathcalR X Z₁ - mathcalR X Z₂| ≤ ‖Z₁ - Z₂‖ := by
  by_cases hm : 0 < m
  · have hle : ∀ W₁ W₂ : ℂ, mathcalR X W₁ ≤ mathcalR X W₂ + ‖W₁ - W₂‖ := by
      intro W₁ W₂
      rw [← sub_le_iff_le_add]
      nth_rw 2 [mathcalR]
      rw [dite_eq_left hm, Finset.le_inf'_iff]
      intro j _
      have hj := mathcalR_le_norm_sub X W₁ j
      have htri : ‖W₁ - X j‖ ≤ ‖W₂ - X j‖ + ‖W₁ - W₂‖ := by
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
          norm_add_le (W₂ - X j) (W₁ - W₂)
      linarith
    refine abs_sub_le_iff.2 ⟨by linarith [hle Z₁ Z₂], ?_⟩
    rw [norm_sub_rev]; linarith [hle Z₂ Z₁]
  · simp only [mathcalR, dite_eq_right hm, sub_self, abs_zero, norm_nonneg]

/-- Near a corner point `X j` at distance `≤ mathcalR0 X / 2`, `mathcalR X Z = ‖Z - X j‖`. -/
theorem mathcalR_eq_norm_sub_of_le {m : ℕ} {X : Fin m → ℂ} {Z : ℂ} {j : Fin m}
    (h : ‖Z - X j‖ ≤ mathcalR0 X / 2) :
    mathcalR X Z = ‖Z - X j‖ ∧ ∀ k ≠ j, mathcalR0 X / 2 ≤ ‖Z - X k‖ := by
  have hother : ∀ k ≠ j, mathcalR0 X / 2 ≤ ‖Z - X k‖ := fun k hkj ↦ by
    have h0 := mathcalR0_le_dist X hkj.symm
    have htri : ‖X j - X k‖ ≤ ‖Z - X j‖ + ‖Z - X k‖ := by
      rw [show X j - X k = (Z - X k) - (Z - X j) by ring, add_comm]; exact norm_sub_le _ _
    linarith
  refine ⟨le_antisymm (mathcalR_le_norm_sub X Z j) ?_, hother⟩
  rw [mathcalR, dite_eq_left j.pos, Finset.le_inf'_iff]
  intro k _
  by_cases hkj : k = j
  · subst hkj; exact le_rfl
  · exact h.trans (hother k hkj)

/-- Strictly inside the half-separation disk around `X j`, `mathcalR X Z = ‖Z - X j‖`. -/
theorem mathcalR_eq_norm_sub_of_lt {m : ℕ} {X : Fin m → ℂ} {Z : ℂ} {j : Fin m}
    (h : ‖Z - X j‖ < mathcalR0 X / 2) :
    mathcalR X Z = ‖Z - X j‖ ∧ ∀ k ≠ j, mathcalR0 X / 2 ≤ ‖Z - X k‖ :=
  mathcalR_eq_norm_sub_of_le h.le

/-- Subset of `E` within closed Euclidean radius `r` of `T₀`, denoted `E_r(T₀)`. -/
def closedDiskAt (E : Set ℂ) (r : ℝ) (T₀ : ℂ) : Set ℂ := {T ∈ E | ‖T - T₀‖ ≤ r}

/-- Definitional unfolding for `closedDiskAt`. -/
theorem closedDiskAt_def (E : Set ℂ) (r : ℝ) (T₀ : ℂ) :
    closedDiskAt E r T₀ = {T ∈ E | ‖T - T₀‖ ≤ r} := rfl

@[simp, grind =]
theorem mem_closedDiskAt_iff {E : Set ℂ} {r : ℝ} {T₀ T : ℂ} :
    T ∈ closedDiskAt E r T₀ ↔ T ∈ E ∧ ‖T - T₀‖ ≤ r := Iff.rfl

/-- Union of `closedDiskAt E r (X j)` over all corner points, denoted `E_r⟨X⟩`. -/
def cornerNbhd {m : ℕ} (E : Set ℂ) (r : ℝ) (X : Fin m → ℂ) : Set ℂ :=
  ⋃ j : Fin m, closedDiskAt E r (X j)

/-- Definitional unfolding for `cornerNbhd`. -/
theorem cornerNbhd_def {m : ℕ} (E : Set ℂ) (r : ℝ) (X : Fin m → ℂ) :
    cornerNbhd E r X = ⋃ j : Fin m, closedDiskAt E r (X j) := rfl

@[simp, grind =]
theorem mem_cornerNbhd_iff {m : ℕ} {E : Set ℂ} {r : ℝ} {X : Fin m → ℂ} {T : ℂ} :
    T ∈ cornerNbhd E r X ↔ ∃ j : Fin m, T ∈ closedDiskAt E r (X j) := Set.mem_iUnion

/-- Points of `E` outside `cornerNbhd E r X` have `r < mathcalR X T` when `0 < m`. -/
theorem lt_mathcalR_of_mem_sdiff_cornerNbhd {m : ℕ} (hm : 0 < m) {E : Set ℂ} {r : ℝ}
    {X : Fin m → ℂ} {T : ℂ} (hT : T ∈ E \ cornerNbhd E r X) : r < mathcalR X T := by
  rw [mathcalR, dite_eq_left hm, Finset.lt_inf'_iff]
  intro j _
  by_contra hle
  push Not at hle
  exact hT.2 (mem_cornerNbhd_iff.2 ⟨j, hT.1, hle⟩)

/-- Radial projection onto the unit circle (`1` at the origin), denoted `Z_*`. -/
noncomputable def nearestCirclePt (Z : ℂ) : ℂ := if Z = 0 then 1 else Z / (‖Z‖ : ℂ)

/-- Definitional unfolding for `nearestCirclePt`. -/
theorem nearestCirclePt_def (Z : ℂ) :
    nearestCirclePt Z = if Z = 0 then 1 else Z / (‖Z‖ : ℂ) := rfl

/-- `nearestCirclePt Z` always lies on the unit circle `sphere (0 : ℂ) 1`. -/
theorem nearestCirclePt_mem_sphere (Z : ℂ) : nearestCirclePt Z ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, nearestCirclePt_def]
  split_ifs with hZ
  · exact norm_one
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg Z),
      div_self (norm_ne_zero_iff.2 hZ)]

/-- Exact distance from `Z ∈ closedBall (0 : ℂ) 1` to `nearestCirclePt Z`. -/
theorem norm_sub_nearestCirclePt {Z : ℂ} (hZ : Z ∈ closedBall (0 : ℂ) 1) :
    ‖Z - nearestCirclePt Z‖ = 1 - ‖Z‖ := by
  rw [mem_closedBall_zero_iff] at hZ
  rw [nearestCirclePt_def]
  split_ifs with h0
  · simp [h0]
  · have hn : (‖Z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
    have hfact : Z - Z / (‖Z‖ : ℂ) = (Z / (‖Z‖ : ℂ)) * (((‖Z‖ - 1 : ℝ) : ℂ)) := by
      push_cast; field_simp [hn]
    have hunit : ‖Z / (‖Z‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg Z),
        div_self (norm_ne_zero_iff.2 h0)]
    rw [hfact, norm_mul, hunit, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.2 hZ), neg_sub]

/-- `nearestCirclePt Z` minimizes distance from `Z ∈ closedBall (0 : ℂ) 1` to `sphere (0 : ℂ) 1`,
and satisfies `‖S - nearestCirclePt Z‖ ≤ 2 * ‖S - Z‖`. -/
theorem norm_sub_nearestCirclePt_le {Z S : ℂ} (hZ : Z ∈ closedBall (0 : ℂ) 1)
    (hS : S ∈ sphere (0 : ℂ) 1) :
    ‖Z - nearestCirclePt Z‖ ≤ ‖S - Z‖ ∧ ‖S - nearestCirclePt Z‖ ≤ 2 * ‖S - Z‖ := by
  have h1 : ‖Z - nearestCirclePt Z‖ ≤ ‖S - Z‖ := by
    rw [norm_sub_nearestCirclePt hZ, ← mem_sphere_zero_iff_norm.1 hS]
    exact norm_sub_norm_le S Z
  refine ⟨h1, ?_⟩
  have htri : ‖S - nearestCirclePt Z‖ ≤ ‖S - Z‖ + ‖Z - nearestCirclePt Z‖ := by
    rw [show S - nearestCirclePt Z = (S - Z) + (Z - nearestCirclePt Z) by ring]
    exact norm_add_le _ _
  linarith

end CornerGeometry

/-! ### Section 2: Circle Arc-Chord Bounds and Cauchy Principal Value -/

section CauchyPVAndCircleBounds

/-- Truncated Cauchy integral on the unit circle removing the `δ`-neighborhood of `T`. -/
noncomputable def truncCauchyIntegral (f : ℂ → ℂ) (T : ℂ) (δ : ℝ) : ℂ :=
  ∮ S in C(0, 1), if δ < ‖S - T‖ then f S / (S - T) else 0

/-- Definitional unfolding for `truncCauchyIntegral`. -/
theorem truncCauchyIntegral_def (f : ℂ → ℂ) (T : ℂ) (δ : ℝ) :
    truncCauchyIntegral f T δ =
      ∮ S in C(0, 1), if δ < ‖S - T‖ then f S / (S - T) else 0 := rfl

/-- Predicate stating that `I` is the Cauchy principal value of `f S / (S - T)` on `C(0, 1)`. -/
def HasCauchyPV (f : ℂ → ℂ) (T : ℂ) (I : ℂ) : Prop :=
  Tendsto (truncCauchyIntegral f T) (𝓝[>] 0) (𝓝 I)

/-- Definitional unfolding for `HasCauchyPV`. -/
theorem hasCauchyPV_def (f : ℂ → ℂ) (T : ℂ) (I : ℂ) :
    HasCauchyPV f T I ↔ Tendsto (truncCauchyIntegral f T) (𝓝[>] 0) (𝓝 I) := Iff.rfl

/-- Cauchy principal value of `f S / (S - T)` on `C(0, 1)`. -/
noncomputable def cauchyPV (f : ℂ → ℂ) (T : ℂ) : ℂ :=
  limUnder (𝓝[>] 0) (truncCauchyIntegral f T)

/-- Definitional unfolding for `cauchyPV`. -/
theorem cauchyPV_def (f : ℂ → ℂ) (T : ℂ) :
    cauchyPV f T = limUnder (𝓝[>] 0) (truncCauchyIntegral f T) := rfl

/-- If `HasCauchyPV f T I`, then `cauchyPV f T = I`. -/
theorem HasCauchyPV.cauchyPV_eq {f : ℂ → ℂ} {T I : ℂ} (h : HasCauchyPV f T I) :
    cauchyPV f T = I := h.limUnder_eq

/-- Uniqueness of the Cauchy principal value limit. -/
theorem HasCauchyPV.unique {f : ℂ → ℂ} {T I₁ I₂ : ℂ} (h₁ : HasCauchyPV f T I₁)
    (h₂ : HasCauchyPV f T I₂) : I₁ = I₂ := tendsto_nhds_unique h₁ h₂

/-- Inside the open unit disk, the Cauchy principal value exists and equals the circle integral. -/
theorem hasCauchyPV_of_mem_ball {f : ℂ → ℂ} {Z : ℂ} (hZ : Z ∈ ball (0 : ℂ) 1) :
    HasCauchyPV f Z (∮ S in C(0, 1), f S / (S - Z)) := by
  have hpos : 0 < 1 - ‖Z‖ := sub_pos.2 (mem_ball_zero_iff.1 hZ)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
  refine (circleIntegral.integral_congr zero_le_one fun S hS ↦ ?_).symm
  have h1 : 1 - ‖Z‖ ≤ ‖S - Z‖ := by
    rw [← mem_sphere_zero_iff_norm.1 hS]
    exact norm_sub_norm_le S Z
  exact ite_eq_left (hδ.2.trans_le h1)

/-- Inside the open unit disk, `cauchyPV f Z` equals the circle integral. -/
theorem cauchyPV_eq_circleIntegral_of_mem_ball {f : ℂ → ℂ} {Z : ℂ} (hZ : Z ∈ ball (0 : ℂ) 1) :
    cauchyPV f Z = ∮ S in C(0, 1), f S / (S - Z) :=
  (hasCauchyPV_of_mem_ball hZ).cauchyPV_eq

/-- Whenever `S ↦ f S / (S - T)` is circle integrable on `C(0, 1)`, its Cauchy principal value
exists and equals the ordinary circle integral. -/
theorem hasCauchyPV_of_circleIntegrable {f : ℂ → ℂ} {T : ℂ}
    (hf : CircleIntegrable (fun S ↦ f S / (S - T)) 0 1) :
    HasCauchyPV f T (∮ S in C(0, 1), f S / (S - T)) := by
  let g₀ : ℝ → ℂ := fun θ ↦ deriv (circleMap 0 1) θ • (f (circleMap 0 1 θ) / (circleMap 0 1 θ - T))
  let g : ℝ → ℝ → ℂ := fun δ θ ↦ Set.indicator {θ | δ < ‖circleMap 0 1 θ - T‖} g₀ θ
  have hmeas : ∀ δ, AEStronglyMeasurable (g δ) (volume.restrict (Ι 0 (2 * π))) := fun δ ↦ by
    rw [uIoc_of_le Real.two_pi_pos.le]
    exact hf.out.aestronglyMeasurable.indicator
      (isOpen_lt continuous_const
        ((continuous_circleMap 0 1).sub continuous_const).norm).measurableSet
  have hbound : ∀ δ : ℝ, ∀ᵐ θ ∂volume, θ ∈ Ι 0 (2 * π) → ‖g δ θ‖ ≤ ‖g₀ θ‖ := fun δ ↦
    ae_of_all _ fun θ _ ↦ norm_indicator_le_norm_self _ _
  have hcnt : (circleMap 0 1 ⁻¹' {T}).Countable :=
    (Set.countable_singleton T).preimage_circleMap 0 one_ne_zero
  have hlim : ∀ᵐ θ ∂volume, θ ∈ Ι 0 (2 * π) →
      Tendsto (fun δ ↦ g δ θ) (𝓝[>] 0) (𝓝 (g₀ θ)) := by
    filter_upwards [hcnt.ae_notMem volume] with θ hθ _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.2 (sub_ne_zero.2 hθ))] with δ hδ
    simp [g, hδ.2]
  have hterm : Tendsto (fun δ ↦ ∫ θ in (0 : ℝ)..(2 * π), g δ θ) (𝓝[>] 0)
      (𝓝 (∫ θ in (0 : ℝ)..(2 * π), g₀ θ)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun θ ↦ ‖g₀ θ‖) (.of_forall hmeas) (.of_forall hbound) hf.out.norm hlim
  refine hterm.congr fun δ ↦ ?_
  rw [truncCauchyIntegral_def, circleIntegral]
  exact intervalIntegral.integral_congr fun θ _ ↦ by
    simp [g, g₀, Set.indicator]

/-- Whenever `S ↦ f S / (S - T)` is circle integrable on `C(0, 1)`, `cauchyPV f T` equals the
ordinary circle integral. -/
theorem cauchyPV_eq_circleIntegral {f : ℂ → ℂ} {T : ℂ}
    (hf : CircleIntegrable (fun S ↦ f S / (S - T)) 0 1) :
    cauchyPV f T = ∮ S in C(0, 1), f S / (S - T) :=
  (hasCauchyPV_of_circleIntegrable hf).cauchyPV_eq

private lemma norm_circleMap_sub_one (t : ℝ) :
    ‖circleMap 0 1 t - 1‖ = 2 * |Real.sin (t / 2)| := by
  rw [circleMap_zero, Complex.ofReal_one, one_mul, Complex.norm_eq_sqrt_sq_add_sq]
  rw [sub_re, Complex.exp_ofReal_mul_I_re, one_re, sub_im, Complex.exp_ofReal_mul_I_im,
    one_im, sub_zero]
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h2
    linarith [Real.cos_sq_add_sin_sq (t / 2)]
  have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    have h2 := Real.sin_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h2; exact h2
  have hsq : (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
    rw [hcos, hsin]; simp only [mul_pow, sq_abs]; nlinarith [Real.cos_sq_add_sin_sq (t / 2)]
  rw [hsq, Real.sqrt_sq (by positivity)]

private lemma two_div_pi_mul_le_norm_circleMap_sub_one {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ π) :
    (2 / π) * t ≤ ‖circleMap 0 1 t - 1‖ := by
  rw [norm_circleMap_sub_one, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [Real.pi_pos]))]
  linarith [Real.mul_le_sin (by linarith : 0 ≤ t / 2) (by linarith : t / 2 ≤ π / 2)]

private lemma le_pi_div_two_mul_of_le {t r : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ π)
    (hrt : ‖circleMap 0 1 t - 1‖ ≤ r) : t ≤ (π / 2) * r := by
  have hlow := (two_div_pi_mul_le_norm_circleMap_sub_one ht0 ht).trans hrt
  calc
    t = (π / 2) * ((2 / π) * t) := by field_simp [Real.pi_ne_zero]
    _ ≤ (π / 2) * r := by gcongr

private lemma norm_circleMap_sub_one_rpow_neg_le {t p : ℝ} (ht0 : 0 < t) (ht : t ≤ π)
    (hp : 0 ≤ p) : ‖circleMap 0 1 t - 1‖ ^ (-p) ≤ (π / 2) ^ p * t ^ (-p) := by
  have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (2 / π) * t)
    (two_div_pi_mul_le_norm_circleMap_sub_one ht0.le ht) (neg_nonpos.2 hp)
  rw [Real.mul_rpow (by positivity) ht0.le] at h1
  have h2 : (2 / π) ^ (-p) = (π / 2) ^ p := by
    rw [← inv_div π 2, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
  rwa [h2] at h1

private lemma norm_circleMap_sub_one_le_of_nonneg {t : ℝ} (ht0 : 0 ≤ t) :
    ‖circleMap 0 1 t - 1‖ ≤ t := by
  have h := (by simpa using lipschitzWith_circleMap 0 1 :
    LipschitzWith 1 (circleMap 0 1)).dist_le_mul t 0
  simpa [dist_eq_norm, Real.dist_eq, circleMap_zero, abs_of_nonneg ht0] using h

private lemma norm_circleMap_sub_one_pos {t : ℝ} (ht0 : 0 < t) (ht : t ≤ π) :
    0 < ‖circleMap 0 1 t - 1‖ :=
  lt_of_lt_of_le (by positivity) (two_div_pi_mul_le_norm_circleMap_sub_one ht0.le ht)

private lemma intervalIntegrable_and_integral_indicator_Iic {f : ℝ → ℝ} {s b : ℝ}
    (hs0 : 0 ≤ s) (hsb : s ≤ b) (hf : IntervalIntegrable f volume 0 s) :
    IntervalIntegrable (Set.indicator (Iic s) f) volume 0 b ∧
      ∫ t in (0 : ℝ)..b, Set.indicator (Iic s) f t = ∫ t in (0 : ℝ)..s, f t := by
  have h1 : IntervalIntegrable (Set.indicator (Iic s) f) volume 0 s :=
    hf.congr fun t ht ↦ by rw [uIoc_of_le hs0] at ht; simp [ht.2]
  have h2 : IntervalIntegrable (Set.indicator (Iic s) f) volume s b :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht ↦ by
      rw [uIoc_of_le hsb] at ht; simp [not_le.2 ht.1]
  refine ⟨h1.trans h2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hi1 : ∫ t in (0 : ℝ)..s, Set.indicator (Iic s) f t = ∫ t in (0 : ℝ)..s, f t := by
    rw [intervalIntegral.integral_of_le hs0, intervalIntegral.integral_of_le hs0]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [ht.2]
  have hi2 : ∫ t in s..b, Set.indicator (Iic s) f t = 0 := by
    rw [intervalIntegral.integral_of_le hsb]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [not_le.2 ht.1]
  rw [hi1, hi2, add_zero]

private lemma intervalIntegrable_and_integral_indicator_Ioc {f : ℝ → ℝ} {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (Set.indicator (Ioc a b) f) volume 0 b ∧
      ∫ t in (0 : ℝ)..b, Set.indicator (Ioc a b) f t = ∫ t in a..b, f t := by
  have h1 : IntervalIntegrable (Set.indicator (Ioc a b) f) volume 0 a :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht ↦ by
      rw [uIoc_of_le ha0] at ht; simp [not_lt.2 ht.2]
  have h2 : IntervalIntegrable (Set.indicator (Ioc a b) f) volume a b :=
    hf.congr fun t ht ↦ by rw [uIoc_of_le hab] at ht; simp [ht.1, ht.2]
  refine ⟨h1.trans h2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hi1 : ∫ t in (0 : ℝ)..a, Set.indicator (Ioc a b) f t = 0 := by
    rw [intervalIntegral.integral_of_le ha0]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [not_lt.2 ht.2]
  have hi2 : ∫ t in a..b, Set.indicator (Ioc a b) f t = ∫ t in a..b, f t := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [ht.1, ht.2]
  rw [hi1, hi2, zero_add]

private lemma radial_circleBound {T₀ : ℂ} (hT₀ : T₀ ∈ sphere (0 : ℂ) 1) {F g : ℝ → ℝ}
    (hF_meas : Measurable fun r ↦ if 0 < r then F r else 0) (hF_nn : ∀ r > 0, 0 ≤ F r)
    (hg_int : IntervalIntegrable g volume 0 π)
    (hFg : ∀ t ∈ Ioc 0 π, F ‖circleMap 0 1 t - 1‖ ≤ g t) :
    CircleIntegrable (fun S ↦ F ‖S - T₀‖) 0 1 ∧
      ∫ θ in (0 : ℝ)..(2 * π), F ‖circleMap 0 1 θ - T₀‖ ≤ 2 * ∫ t in (0 : ℝ)..π, g t := by
  obtain ⟨θ₀, rfl⟩ := (range_circleMap 0 1).symm ▸ (by simpa using hT₀ : T₀ ∈ sphere (0 : ℂ) |1|)
  let rmap : ℝ → ℝ := fun θ ↦ ‖circleMap 0 1 θ - circleMap 0 1 θ₀‖
  let F' : ℝ → ℝ := fun r ↦ if 0 < r then F r else 0
  have hF'_nn : ∀ r : ℝ, 0 ≤ F' r := fun r ↦ by
    dsimp [F']
    split_ifs with hr
    · exact hF_nn r hr
    · exact le_rfl
  have hcnt : (circleMap 0 1 ⁻¹' {circleMap 0 1 θ₀}).Countable :=
    (Set.countable_singleton _).preimage_circleMap 0 one_ne_zero
  have h0_meas : AEStronglyMeasurable (fun t : ℝ ↦ F' ‖circleMap 0 1 t - 1‖) volume := by
    refine (hF_meas.comp ?_).aestronglyMeasurable
    exact ((continuous_circleMap 0 1).sub continuous_const).norm.measurable
  have hshift_eq : ∀ t : ℝ, rmap (θ₀ + t) = ‖circleMap 0 1 t - 1‖ := fun t ↦ by
    have hfac : circleMap 0 1 (θ₀ + t) - circleMap 0 1 θ₀ =
        circleMap 0 1 θ₀ * (circleMap 0 1 t - 1) := by
      simp only [circleMap_zero, Complex.ofReal_one, one_mul, Complex.ofReal_add, add_mul,
        Complex.exp_add]
      ring
    simp [rmap, hfac, norm_circleMap_zero]
  have hsub_eq : ∀ t : ℝ, rmap (θ₀ - t) = ‖circleMap 0 1 t - 1‖ := fun t ↦ by
    rw [sub_eq_add_neg, hshift_eq (-t), norm_circleMap_sub_one, norm_circleMap_sub_one, neg_div,
      Real.sin_neg, abs_neg]
  have hper : Function.Periodic (fun θ ↦ F' (rmap θ)) (2 * π) := fun θ ↦ by
    simp [rmap, periodic_circleMap 0 1 θ]
  have hint_piece : ∀ f : ℝ → ℝ, AEStronglyMeasurable f volume →
      (∀ t ∈ Ioc 0 π, 0 ≤ f t ∧ f t ≤ g t) →
      IntervalIntegrable f volume 0 π ∧ ∫ t in (0 : ℝ)..π, f t ≤ ∫ t in (0 : ℝ)..π, g t := by
    intro f hfmeas hfb
    have hfae : (fun x ↦ ‖f x‖) ≤ᵐ[volume.restrict (Ι 0 π)] g := by
      rw [uIoc_of_le Real.pi_pos.le]
      change ∀ᵐ t ∂volume.restrict (Ioc 0 π), ‖f t‖ ≤ g t
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun t ht ↦ ?_
      rw [Real.norm_of_nonneg (hfb t ht).1]; exact (hfb t ht).2
    have hintf := hg_int.mono_fun' hfmeas.restrict hfae
    refine ⟨hintf, ?_⟩
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le]
    exact setIntegral_mono_on hintf.1 hg_int.1 measurableSet_Ioc fun t ht ↦ (hfb t ht).2
  have h0 := hint_piece (fun t ↦ F' ‖circleMap 0 1 t - 1‖) h0_meas fun t ht ↦
    ⟨hF'_nn _, by
      have hp := norm_circleMap_sub_one_pos ht.1 ht.2
      dsimp [F']; rw [ite_eq_left hp]; exact hFg t ht⟩
  have hpos : IntervalIntegrable (fun t ↦ F' (rmap (θ₀ + t))) volume 0 π ∧
      ∫ t in (0 : ℝ)..π, F' (rmap (θ₀ + t)) ≤ ∫ t in (0 : ℝ)..π, g t := by
    simpa only [hshift_eq] using h0
  have hneg : IntervalIntegrable (fun t ↦ F' (rmap (θ₀ - t))) volume 0 π ∧
      ∫ t in (0 : ℝ)..π, F' (rmap (θ₀ - t)) ≤ ∫ t in (0 : ℝ)..π, g t := by
    simpa only [hsub_eq] using h0
  have hint_neg : IntervalIntegrable (fun t ↦ F' (rmap (θ₀ + t))) volume (-π) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg (f := fun t ↦ F' (rmap (θ₀ + t))) (a := 0)
      (b := -π)).2 (by simpa [sub_eq_add_neg] using hneg.1)
    exact h.symm
  have hint_circ' : IntervalIntegrable (fun θ ↦ F' (rmap θ)) volume 0 (2 * π) := by
    rw [← zero_add (2 * π), hper.intervalIntegrable_iff (t₁ := 0) (t₂ := θ₀ - π),
      show θ₀ - π + 2 * π = π + θ₀ by ring, show θ₀ - π = -π + θ₀ by ring]
    simpa [rmap, sub_neg_eq_add, add_assoc] using (hint_neg.trans hpos.1).comp_add_left (-θ₀)
  have hae_eq : (fun θ ↦ F' (rmap θ)) =ᵐ[volume] fun θ ↦ F (rmap θ) := by
    filter_upwards [hcnt.ae_notMem volume] with θ hθ
    simp [F', rmap, norm_pos_iff.2 (sub_ne_zero.2 hθ)]
  have hint_circ : CircleIntegrable (fun S ↦ F ‖S - circleMap 0 1 θ₀‖) 0 1 :=
    hint_circ'.congr_ae (ae_restrict_of_ae hae_eq)
  have hcongr : ∫ θ in (0 : ℝ)..(2 * π), F (rmap θ) = ∫ θ in (0 : ℝ)..(2 * π), F' (rmap θ) :=
    intervalIntegral.integral_congr_ae (by filter_upwards [hae_eq] with θ hθ _; exact hθ.symm)
  have heq : ∫ θ in (0 : ℝ)..(2 * π), F (rmap θ) =
      (∫ t in (0 : ℝ)..π, F' (rmap (θ₀ - t))) + ∫ t in (0 : ℝ)..π, F' (rmap (θ₀ + t)) := by
    conv_lhs =>
      rw [hcongr, ← zero_add (2 * π), ← hper.intervalIntegral_add_eq (θ₀ - π) 0,
        show θ₀ - π + 2 * π = θ₀ + π by ring, sub_eq_add_neg θ₀ π,
        ← intervalIntegral.integral_comp_add_left (fun θ ↦ F' (rmap θ)) θ₀,
        ← intervalIntegral.integral_add_adjacent_intervals hint_neg hpos.1]
    congr 1
    simpa [sub_eq_add_neg] using
      (intervalIntegral.integral_comp_neg (fun t ↦ F' (rmap (θ₀ + t))) (a := 0) (b := π)).symm
  refine ⟨hint_circ, ?_⟩
  change ∫ θ in (0 : ℝ)..(2 * π), F (rmap θ) ≤ 2 * ∫ t in (0 : ℝ)..π, g t
  rw [heq]; linarith [hneg.2, hpos.2]

/-- A complex-valued circle function bounded a.e. by a circle integrable real function is circle
integrable. -/
theorem circleIntegrable_of_norm_bound {f : ℂ → ℂ} {h : ℂ → ℝ}
    (hf : AEStronglyMeasurable (fun θ ↦ f (circleMap 0 1 θ)) volume)
    (hh : CircleIntegrable h 0 1)
    (hle : ∀ᵐ θ ∂volume, ‖f (circleMap 0 1 θ)‖ ≤ h (circleMap 0 1 θ)) :
    CircleIntegrable f 0 1 := hh.mono_fun' hf.restrict (ae_restrict_of_ae hle)

/-- The norm of a circle integral over `C(0, 1)` is bounded by the integral of its norm. -/
theorem norm_circleIntegral_le_integral_norm {f : ℂ → ℂ} :
    ‖∮ S in C(0, 1), f S‖ ≤ ∫ θ in (0 : ℝ)..(2 * π), ‖f (circleMap 0 1 θ)‖ := by
  calc
    ‖∮ S in C(0, 1), f S‖
        ≤ ∫ θ in (0 : ℝ)..(2 * π), ‖deriv (circleMap 0 1) θ • f (circleMap 0 1 θ)‖ :=
      intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le
    _ = ∫ θ in (0 : ℝ)..(2 * π), ‖f (circleMap 0 1 θ)‖ :=
      intervalIntegral.integral_congr fun θ _ ↦ by simp

/-- Arc measure bound on `closedDiskAt (sphere 0 1) r T₀`. -/
theorem integral_indicator_closedDiskAt_le {T₀ : ℂ} (hT₀ : T₀ ∈ sphere (0 : ℂ) 1)
    {r : ℝ} (hr : 0 ≤ r) :
    CircleIntegrable (fun S ↦ if ‖S - T₀‖ ≤ r then (1 : ℝ) else 0) 0 1 ∧
      ∫ θ in (0 : ℝ)..(2 * π), (if ‖circleMap 0 1 θ - T₀‖ ≤ r then (1 : ℝ) else 0) ≤ π * r := by
  let s : ℝ := min π ((π / 2) * r)
  obtain ⟨hg_int, hg_eq⟩ := intervalIntegrable_and_integral_indicator_Iic (s := s) (b := π)
    (le_min Real.pi_pos.le (by positivity)) (min_le_left _ _) (intervalIntegrable_const (c := 1))
  have hF_meas : Measurable fun x : ℝ ↦ if 0 < x then (if x ≤ r then (1 : ℝ) else 0) else 0 :=
    (measurable_const.ite measurableSet_Iic measurable_const).ite measurableSet_Ioi
      measurable_const
  obtain ⟨hc, hint⟩ := radial_circleBound hT₀ hF_meas (fun _ _ ↦ by split_ifs <;> norm_num)
    hg_int fun t ht ↦ by
      dsimp only [Set.indicator, mem_Iic]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (le_min ht.2 (le_pi_div_two_mul_of_le ht.1.le ht.2 h1))
      · exact zero_le_one
      · exact le_rfl
  refine ⟨hc, hint.trans ?_⟩
  rw [hg_eq, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  calc
    2 * s ≤ 2 * ((π / 2) * r) := by gcongr; exact min_le_right _ _
    _ = π * r := by ring

/-- Local negative power `‖S - T₀‖ ^ (-β)` is circle integrable on `closedDiskAt _ r T₀` for
`0 ≤ β < 1`, with integral at most `(π / (1 - β)) * r ^ (1 - β)`. -/
theorem integral_indicator_closedDiskAt_norm_sub_rpow_neg_le {T₀ : ℂ}
    (hT₀ : T₀ ∈ sphere (0 : ℂ) 1) {β r : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hr : 0 ≤ r) :
    CircleIntegrable (fun S ↦ if ‖S - T₀‖ ≤ r then ‖S - T₀‖ ^ (-β) else 0) 0 1 ∧
      ∫ θ in (0 : ℝ)..(2 * π),
        (if ‖circleMap 0 1 θ - T₀‖ ≤ r then ‖circleMap 0 1 θ - T₀‖ ^ (-β) else 0) ≤
        (π / (1 - β)) * r ^ (1 - β) := by
  let s : ℝ := min π ((π / 2) * r)
  let f : ℝ → ℝ := fun t ↦ (π / 2) ^ β * t ^ (-β)
  obtain ⟨hg_int, hg_eq⟩ := intervalIntegrable_and_integral_indicator_Iic (s := s) (b := π)
    (le_min Real.pi_pos.le (by positivity)) (min_le_left _ _)
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -β)).const_mul _)
  have hF_meas : Measurable fun x : ℝ ↦ if 0 < x then (if x ≤ r then x ^ (-β) else 0) else 0 :=
    ((measurable_id.pow_const (-β)).ite measurableSet_Iic measurable_const).ite measurableSet_Ioi
      measurable_const
  obtain ⟨hc, hint⟩ := radial_circleBound hT₀ hF_meas
    (fun x hx ↦ by split_ifs <;> [exact Real.rpow_nonneg hx.le _; exact le_rfl])
    hg_int fun t ht ↦ by
      dsimp only [Set.indicator, mem_Iic, f]
      split_ifs with h1 h2
      · exact norm_circleMap_sub_one_rpow_neg_le ht.1 ht.2 hβ₀
      · exfalso; exact h2 (le_min ht.2 (le_pi_div_two_mul_of_le ht.1.le ht.2 h1))
      · exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg ht.1.le _)
      · exact le_rfl
  refine ⟨hc, hint.trans ?_⟩
  rw [hg_eq, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < -β)),
    Real.zero_rpow (by linarith : -β + 1 ≠ 0), sub_zero, show -β + 1 = 1 - β by ring]
  have hs_le : s ≤ (π / 2) * r := min_le_right _ _
  have h1β : 0 < 1 - β := sub_pos.2 hβ₁
  calc
    2 * ((π / 2) ^ β * (s ^ (1 - β) / (1 - β)))
        ≤ 2 * ((π / 2) ^ β * (((π / 2) * r) ^ (1 - β) / (1 - β))) := by gcongr
    _ = 2 * (((π / 2) ^ β * (π / 2) ^ (1 - β)) * r ^ (1 - β) / (1 - β)) := by
      rw [Real.mul_rpow (by positivity) hr]; ring
    _ = (π / (1 - β)) * r ^ (1 - β) := by
      rw [← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]; ring

/-- Global negative power `‖S - T₀‖ ^ (-β)` is circle integrable for `0 ≤ β < 1`. -/
theorem circleIntegrable_norm_sub_rpow_neg {T₀ : ℂ} (hT₀ : T₀ ∈ sphere (0 : ℂ) 1)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    CircleIntegrable (fun S ↦ ‖S - T₀‖ ^ (-β)) 0 1 := by
  refine (integral_indicator_closedDiskAt_norm_sub_rpow_neg_le hT₀ hβ₀ hβ₁ (r := 2)
    (by norm_num)).1.congr fun θ _ ↦ ?_
  have h1 := norm_sub_le (circleMap 0 1 θ) T₀
  rw [norm_circleMap_zero, abs_one, mem_sphere_zero_iff_norm.1 hT₀] at h1
  exact ite_eq_left (by linarith : ‖circleMap 0 1 θ - T₀‖ ≤ 2)

/-- Exterior negative power `‖S - T₀‖ ^ (-p)` (`1 < p`) on `sphere 0 1 \ closedDiskAt _ r T₀` is
bounded by `(2 * (π / 2) ^ p / (p - 1)) * r ^ (1 - p)`. -/
theorem integral_indicator_compl_closedDiskAt_norm_sub_rpow_neg_le {T₀ : ℂ}
    (hT₀ : T₀ ∈ sphere (0 : ℂ) 1) {p r : ℝ} (hp : 1 < p) (hr : 0 < r) :
    CircleIntegrable (fun S ↦ if r < ‖S - T₀‖ then ‖S - T₀‖ ^ (-p) else 0) 0 1 ∧
      ∫ θ in (0 : ℝ)..(2 * π),
        (if r < ‖circleMap 0 1 θ - T₀‖ then ‖circleMap 0 1 θ - T₀‖ ^ (-p) else 0) ≤
        (2 * (π / 2) ^ p / (p - 1)) * r ^ (1 - p) := by
  let a : ℝ := min r π
  have ha0 : 0 < a := lt_min hr Real.pi_pos
  have haπ : a ≤ π := min_le_right _ _
  let f : ℝ → ℝ := fun t ↦ (π / 2) ^ p * t ^ (-p)
  have hf_int : IntervalIntegrable f volume a π := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le haπ]
    exact continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦
      Or.inl (ha0.trans_le ht.1).ne')
  obtain ⟨hg_int, hg_eq⟩ := intervalIntegrable_and_integral_indicator_Ioc ha0.le haπ hf_int
  have hF_meas : Measurable fun x : ℝ ↦ if 0 < x then (if r < x then x ^ (-p) else 0) else 0 :=
    ((measurable_id.pow_const (-p)).ite measurableSet_Ioi measurable_const).ite measurableSet_Ioi
      measurable_const
  obtain ⟨hc, hint⟩ := radial_circleBound hT₀ hF_meas
    (fun x hx ↦ by split_ifs <;> [exact Real.rpow_nonneg hx.le _; exact le_rfl])
    hg_int fun t ht ↦ by
      dsimp only [Set.indicator, mem_Ioc, f]
      split_ifs with h1 h2
      · exact norm_circleMap_sub_one_rpow_neg_le ht.1 ht.2 (by linarith)
      · exfalso
        exact h2 ⟨(min_le_left _ _).trans_lt (h1.trans_le (norm_circleMap_sub_one_le_of_nonneg
          ht.1.le)), ht.2⟩
      · exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg ht.1.le _)
      · exact le_rfl
  refine ⟨hc, hint.trans ?_⟩
  have h0_not : (0 : ℝ) ∉ uIcc a π := by
    rw [uIcc_of_le haπ]; exact fun h0 ↦ ha0.not_ge h0.1
  rw [hg_eq, intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, h0_not⟩),
    show -p + 1 = 1 - p by ring]
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hle_a : (π ^ (1 - p) - a ^ (1 - p)) / (1 - p) ≤ r ^ (1 - p) / (p - 1) := by
    rw [show (π ^ (1 - p) - a ^ (1 - p)) / (1 - p) = (a ^ (1 - p) - π ^ (1 - p)) / (p - 1) by
      rw [← neg_div_neg_eq, neg_sub, neg_sub] ]
    rcases le_or_gt r π with hrπ | hπr
    · rw [show a = r from min_eq_left hrπ]
      exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg Real.pi_pos.le _)) hp1.le
    · rw [show a = π from min_eq_right hπr.le, sub_self, zero_div]
      positivity
  calc
    2 * ((π / 2) ^ p * ((π ^ (1 - p) - a ^ (1 - p)) / (1 - p)))
        ≤ 2 * ((π / 2) ^ p * (r ^ (1 - p) / (p - 1))) := by gcongr
    _ = (2 * (π / 2) ^ p / (p - 1)) * r ^ (1 - p) := by ring

private lemma monotone_posExt {ω : ℝ → ℝ} (hω_nn : ∀ η > 0, 0 ≤ ω η)
    (hω_mono : MonotoneOn ω (Ioi 0)) :
    Monotone fun η ↦ if 0 < η then ω η else 0 := fun x y hxy ↦ by
  by_cases hx : 0 < x <;> by_cases hy : 0 < y
  · simp [hx, hy, hω_mono hx hy hxy]
  · exfalso; exact hy (hx.trans_le hxy)
  · simp [hx, hy, hω_nn y hy]
  · simp [hx, hy]

/-- Arc-chord Dini modulus bound over `closedDiskAt (sphere 0 1) R T₀` when `(π / 2) * R ≤ 2`. -/
theorem integral_indicator_closedDiskAt_modulus_div_norm_le {ω : ℝ → ℝ}
    (hω_pos : ∀ η > 0, 0 < ω η) (hω_mono : MonotoneOn ω (Ioi 0))
    (hω_int : IntervalIntegrable (fun η ↦ ω η / η) volume 0 2)
    {T₀ : ℂ} (hT₀ : T₀ ∈ sphere (0 : ℂ) 1) {R : ℝ} (hR₀ : 0 ≤ R)
    (hRπ : (π / 2) * R ≤ 2) :
    CircleIntegrable (fun S ↦ if ‖S - T₀‖ ≤ R then ω ‖S - T₀‖ / ‖S - T₀‖ else 0) 0 1 ∧
      ∫ θ in (0 : ℝ)..(2 * π),
        (if ‖circleMap 0 1 θ - T₀‖ ≤ R then
          ω ‖circleMap 0 1 θ - T₀‖ / ‖circleMap 0 1 θ - T₀‖ else 0) ≤
        π * ∫ η in (0 : ℝ)..((π / 2) * R), ω η / η := by
  let s : ℝ := (π / 2) * R
  have hs0 : 0 ≤ s := by positivity
  have hsπ : s ≤ π := hRπ.trans Real.two_le_pi
  have hf_int : IntervalIntegrable (fun t ↦ (π / 2) * (ω t / t)) volume 0 s :=
    (hω_int.mono_set (by
      rw [uIcc_of_le hs0, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      exact Icc_subset_Icc le_rfl hRπ)).const_mul (π / 2)
  obtain ⟨hg_int, hg_eq⟩ := intervalIntegrable_and_integral_indicator_Iic (s := s) (b := π)
    hs0 hsπ hf_int
  have hF_meas : Measurable fun x : ℝ ↦
      if 0 < x then (if x ≤ R then ω x / x else 0) else 0 := by
    have hm := (monotone_posExt (fun η h ↦ (hω_pos η h).le) hω_mono).measurable.div measurable_id
    have heq : (fun x : ℝ ↦ if 0 < x then (if x ≤ R then ω x / x else 0) else 0) =
        fun x : ℝ ↦ if 0 < x then (if x ≤ R then (if 0 < x then ω x else 0) / x else 0) else 0 := by
      ext x; by_cases hx : 0 < x <;> simp [hx]
    rw [heq]
    exact ((hm.ite measurableSet_Iic measurable_const).ite measurableSet_Ioi measurable_const)
  obtain ⟨hc, hint⟩ := radial_circleBound hT₀ hF_meas
    (fun x hx ↦ by
      split_ifs
      · exact div_nonneg (hω_pos x hx).le hx.le
      · exact le_rfl)
    hg_int fun t ht ↦ by
      dsimp only [Set.indicator, mem_Iic]
      have hpi0 : 0 < π := Real.pi_pos
      have hc_pos := norm_circleMap_sub_one_pos ht.1 ht.2
      have hup := norm_circleMap_sub_one_le_of_nonneg ht.1.le
      have hdiv_le : ω ‖circleMap 0 1 t - 1‖ / ‖circleMap 0 1 t - 1‖ ≤ (π / 2) * (ω t / t) := by
        calc
          ω ‖circleMap 0 1 t - 1‖ / ‖circleMap 0 1 t - 1‖
              ≤ ω t / ((2 / π) * t) :=
            div_le_div₀ (hω_pos t ht.1).le (hω_mono hc_pos ht.1 hup)
              (mul_pos (div_pos zero_lt_two hpi0) ht.1)
              (two_div_pi_mul_le_norm_circleMap_sub_one ht.1.le ht.2)
          _ = (π / 2) * (ω t / t) := by have hpi := Real.pi_ne_zero; field_simp [hpi]
      split_ifs with h1 h2
      · exact hdiv_le
      · exfalso; exact h2 (le_pi_div_two_mul_of_le ht.1.le ht.2 h1)
      · exact mul_nonneg (by positivity) (div_nonneg (hω_pos t ht.1).le ht.1.le)
      · exact le_rfl
  refine ⟨hc, hint.trans ?_⟩
  rw [hg_eq, intervalIntegral.integral_const_mul]; linarith

/-- Dini modulus quotient `ω ‖S - T₀‖ / ‖S - T₀‖` is circle integrable when `ω` is positive,
nondecreasing on `(0, ∞)`, and `η ↦ ω η / η` is integrable on `0..2`. -/
theorem circleIntegrable_modulus_div_norm {ω : ℝ → ℝ}
    (hω_pos : ∀ η > 0, 0 < ω η) (hω_mono : MonotoneOn ω (Ioi 0))
    (hω_int : IntervalIntegrable (fun η ↦ ω η / η) volume 0 2)
    {T₀ : ℂ} (hT₀ : T₀ ∈ sphere (0 : ℂ) 1) :
    CircleIntegrable (fun S ↦ ω ‖S - T₀‖ / ‖S - T₀‖) 0 1 := by
  have h1 := (integral_indicator_closedDiskAt_modulus_div_norm_le hω_pos hω_mono hω_int hT₀
    (R := 1) zero_le_one (by linarith [Real.pi_lt_four])).1
  have h2 : CircleIntegrable (fun S ↦ if 1 < ‖S - T₀‖ then ω ‖S - T₀‖ / ‖S - T₀‖ else 0) 0 1 := by
    have hmeas : AEStronglyMeasurable (fun θ ↦ if 1 < ‖circleMap 0 1 θ - T₀‖ then
        ω ‖circleMap 0 1 θ - T₀‖ / ‖circleMap 0 1 θ - T₀‖ else 0) volume := by
      let r : ℝ → ℝ := fun θ ↦ ‖circleMap 0 1 θ - T₀‖
      have hcont : Continuous r := ((continuous_circleMap 0 1).sub continuous_const).norm
      have hm := (monotone_posExt (fun η h ↦ (hω_pos η h).le) hω_mono).measurable.comp
        hcont.measurable
      have hset : MeasurableSet {θ | 1 < r θ} :=
        (isOpen_lt continuous_const hcont).measurableSet
      have hm2 := (hm.div hcont.measurable).indicator hset
      refine hm2.aestronglyMeasurable.congr (ae_of_all _ fun θ ↦ ?_)
      by_cases h : 1 < r θ
      · simp [r, h, zero_lt_one.trans h]
      · simp [r, h]
    refine (circleIntegrable_const (ω 2) 0 1).mono_fun' hmeas.restrict ?_
    refine ae_restrict_of_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    split_ifs with h
    · have hle2 : ‖circleMap 0 1 θ - T₀‖ ≤ 2 := by
        have htri := norm_sub_le (circleMap 0 1 θ) T₀
        rw [norm_circleMap_zero, abs_one, mem_sphere_zero_iff_norm.1 hT₀] at htri; linarith
      have hω_le : ω ‖circleMap 0 1 θ - T₀‖ ≤ ω 2 :=
        hω_mono (zero_lt_one.trans h) (by norm_num) hle2
      have hdiv : ω ‖circleMap 0 1 θ - T₀‖ / ‖circleMap 0 1 θ - T₀‖ ≤ ω 2 :=
        div_le_of_le_mul₀ (by positivity) (hω_pos 2 (by norm_num)).le
          (hω_le.trans (le_mul_of_one_le_right (hω_pos 2 (by norm_num)).le h.le))
      rwa [Real.norm_of_nonneg (div_nonneg (hω_pos _ (zero_lt_one.trans h)).le (by linarith))]
    · simpa using (hω_pos 2 (by norm_num)).le
  refine (h1.add h2).congr fun θ _ ↦ ?_
  dsimp only [Pi.add_apply]
  by_cases h : ‖circleMap 0 1 θ - T₀‖ ≤ 1
  · simp [h, not_lt.2 h]
  · simp [h, lt_of_not_ge h]

/-- Exact u-substitution Dini bound over `closedDiskAt (sphere 0 1) R T₀` for `0 < R ≤ 1`,
avoiding any `(π / 2)` enlargement of the upper integration limit `R`. -/
theorem integral_indicator_closedDiskAt_modulus_div_norm_le_exact {ω : ℝ → ℝ}
    (hω_pos : ∀ η > 0, 0 < ω η) (hω_mono : MonotoneOn ω (Ioi 0))
    {T₀ : ℂ} (hT₀ : T₀ ∈ sphere (0 : ℂ) 1) {R : ℝ} (hR₀ : 0 < R) (hR₁ : R ≤ 1)
    (hω_int : IntervalIntegrable (fun η ↦ ω η / η) volume 0 R) :
    CircleIntegrable (fun S ↦ if ‖S - T₀‖ ≤ R then ω ‖S - T₀‖ / ‖S - T₀‖ else 0) 0 1 ∧
      ∫ θ in (0 : ℝ)..(2 * π),
        (if ‖circleMap 0 1 θ - T₀‖ ≤ R then
          ω ‖circleMap 0 1 θ - T₀‖ / ‖circleMap 0 1 θ - T₀‖ else 0) ≤
        4 * ∫ η in (0 : ℝ)..R, ω η / η := by
  let f : ℝ → ℝ := fun t ↦ 2 * Real.sin (t / 2)
  let f' : ℝ → ℝ := fun t ↦ Real.cos (t / 2)
  let tR : ℝ := 2 * Real.arcsin (R / 2)
  have harc_le : Real.arcsin (R / 2) ≤ π / 6 := by
    have hsin6 : Real.arcsin (1 / 2) = π / 6 := by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])]
    rw [← hsin6]; exact Real.monotone_arcsin (by linarith)
  have htR₀ : 0 < tR := by dsimp [tR]; linarith [Real.arcsin_pos.2 (by positivity : 0 < R / 2)]
  have htR_le : tR ≤ π / 3 := by dsimp [tR]; linarith
  have htR_π : tR ≤ π := htR_le.trans (by linarith [Real.pi_pos])
  have hf_cont : ContinuousOn f (uIcc 0 tR) :=
    (continuous_const.mul (Real.continuous_sin.comp (continuous_id.div_const 2))).continuousOn
  have hf_deriv : ∀ t ∈ Ioo (min 0 tR) (max 0 tR), HasDerivAt f (f' t) t := fun t _ ↦ by
    have hd := ((Real.hasDerivAt_sin (t / 2)).comp t ((hasDerivAt_id t).div_const 2)).const_mul 2
    exact hd.congr_deriv (by dsimp [f']; ring)
  have hcos_lb : ∀ t ∈ uIcc 0 tR, 1 / 2 ≤ f' t := fun t ht ↦ by
    rw [uIcc_of_le htR₀.le] at ht
    simpa [f', Real.cos_pi_div_three] using Real.cos_le_cos_of_nonneg_of_le_pi (x := t / 2)
      (y := π / 3) (by linarith [ht.1]) (by linarith [Real.pi_pos]) (by linarith [ht.2, htR_le])
  have hf'_nn : ∀ t ∈ Ioo (min 0 tR) (max 0 tR), 0 ≤ f' t := fun t ht ↦
    by linarith [hcos_lb t (Ioo_subset_Icc_self ht)]
  have hf0 : f 0 = 0 := by simp [f]
  have hfR : f tR = R := by
    dsimp [f, tR]
    rw [show 2 * Real.arcsin (R / 2) / 2 = Real.arcsin (R / 2) by ring,
      Real.sin_arcsin (by linarith) (by linarith)]; ring
  let q : ℝ → ℝ := fun η ↦ ω η / η
  have hcomp_int : IntervalIntegrable (fun t ↦ f' t * q (f t)) volume 0 tR := by
    simpa [smul_eq_mul, hf0, hfR] using
      (intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg (g := q) hf_cont hf_deriv
        hf'_nn).2 (by simpa [hf0, hfR] using hω_int)
  have hsub_eq : ∫ t in (0 : ℝ)..tR, f' t * q (f t) = ∫ η in (0 : ℝ)..R, q η := by
    simpa [smul_eq_mul, hf0, hfR] using
      intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := q) hf_cont hf_deriv hf'_nn
  have hcomp_plain_int : IntervalIntegrable (fun t ↦ q (f t)) volume 0 tR := by
    have hcont_inv : ContinuousOn (fun t ↦ (f' t)⁻¹) (uIcc 0 tR) :=
      ContinuousOn.inv₀ (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousOn
        fun t ht ↦ by linarith [hcos_lb t ht]
    refine (hcomp_int.continuousOn_mul hcont_inv).congr fun t ht ↦ ?_
    rw [uIoc_of_le htR₀.le] at ht
    have hf'ne : f' t ≠ 0 := by
      linarith [hcos_lb t (by rw [uIcc_of_le htR₀.le]; exact ⟨ht.1.le, ht.2⟩)]
    simp [hf'ne]
  obtain ⟨hg_int, hg_eq⟩ :=
    intervalIntegrable_and_integral_indicator_Iic (s := tR) (b := π) htR₀.le htR_π hcomp_plain_int
  have hF_meas : Measurable fun x : ℝ ↦ if 0 < x then (if x ≤ R then ω x / x else 0) else 0 := by
    have hm := (monotone_posExt (fun η h ↦ (hω_pos η h).le) hω_mono).measurable.div measurable_id
    have heq : (fun x : ℝ ↦ if 0 < x then (if x ≤ R then ω x / x else 0) else 0) =
        fun x : ℝ ↦ if 0 < x then (if x ≤ R then (if 0 < x then ω x else 0) / x else 0) else 0 := by
      ext x; by_cases hx : 0 < x <;> simp [hx]
    rw [heq]
    exact ((hm.ite measurableSet_Iic measurable_const).ite measurableSet_Ioi measurable_const)
  obtain ⟨hc, hint⟩ := radial_circleBound hT₀ hF_meas
    (fun x hx ↦ by split_ifs <;> [exact div_nonneg (hω_pos x hx).le hx.le; exact le_rfl])
    hg_int fun t ht ↦ by
      dsimp only [Set.indicator, mem_Iic, q]
      have heq_f : ‖circleMap 0 1 t - 1‖ = f t := by
        rw [norm_circleMap_sub_one, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos]))]
      have hf_pos : 0 < f t := heq_f ▸ norm_circleMap_sub_one_pos ht.1 ht.2
      rw [heq_f]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        have hsin_le : Real.sin (t / 2) ≤ R / 2 := by dsimp [f] at h1; linarith
        have h1' : t / 2 ≤ Real.arcsin (R / 2) := by
          rw [← Real.arcsin_sin (by linarith [ht.1, Real.pi_pos] : -(π / 2) ≤ t / 2)
            (by linarith [ht.2])]
          exact Real.monotone_arcsin hsin_le
        exact h2 (show t ≤ tR by dsimp [tR]; linarith)
      · exact div_nonneg (hω_pos _ hf_pos).le hf_pos.le
      · exact le_rfl
  refine ⟨hc, hint.trans ?_⟩
  have hmono_int : ∫ t in (0 : ℝ)..tR, q (f t) ≤ 2 * ∫ t in (0 : ℝ)..tR, f' t * q (f t) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le htR₀.le,
      intervalIntegral.integral_of_le htR₀.le]
    refine setIntegral_mono_on hcomp_plain_int.1 (hcomp_int.const_mul 2).1 measurableSet_Ioc
      fun t ht ↦ ?_
    have heq_f : ‖circleMap 0 1 t - 1‖ = f t := by
      rw [norm_circleMap_sub_one, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith [ht.1]) (by linarith [ht.2, htR_π, Real.pi_pos]))]
    have hpos : 0 < f t := heq_f ▸ norm_circleMap_sub_one_pos ht.1 (ht.2.trans htR_π)
    have hq_nn : 0 ≤ q (f t) := div_nonneg (hω_pos _ hpos).le hpos.le
    calc
      q (f t) = 1 * q (f t) := (one_mul _).symm
      _ ≤ (2 * f' t) * q (f t) := by
        gcongr; linarith [hcos_lb t (by rw [uIcc_of_le htR₀.le]; exact ⟨ht.1.le, ht.2⟩)]
      _ = 2 * (f' t * q (f t)) := by ring
  rw [hg_eq]; linarith [hmono_int, hsub_eq]

private lemma intervalIntegrable_modulus_div_sq {ω : ℝ → ℝ}
    (hω_nn : ∀ η > 0, 0 ≤ ω η) (hω_mono : MonotoneOn ω (Ioi 0))
    {M a b : ℝ} (hω_bdd : ∀ η > 0, ω η ≤ M) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun η ↦ ω η / η ^ 2) volume a b := by
  let ω' : ℝ → ℝ := fun η ↦ if 0 < η then ω η else 0
  have hm : AEStronglyMeasurable (fun η ↦ ω' η / η ^ 2) (volume.restrict (Ι a b)) :=
    ((monotone_posExt hω_nn hω_mono).measurable.div
      (measurable_id.pow_const 2)).aestronglyMeasurable
  have hcont : IntervalIntegrable (fun η : ℝ ↦ M * η ^ (-2 : ℝ)) volume a b := by
    refine ContinuousOn.intervalIntegrable (continuousOn_const.mul
      (continuousOn_id.rpow_const fun η hη ↦ Or.inl ?_))
    rw [uIcc_of_le hab] at hη; dsimp only [id_eq]; exact (ha.trans_le hη.1).ne'
  have hae : ∀ᵐ η ∂volume.restrict (Ι a b), ‖ω' η / η ^ 2‖ ≤ M * η ^ (-2 : ℝ) := by
    rw [uIoc_of_le hab, ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun η hη ↦ ?_
    have hη0 : 0 < η := ha.trans hη.1
    rw [Real.norm_of_nonneg (div_nonneg (by simp [ω', hη0, hω_nn η hη0]) (sq_nonneg η))]
    simp only [ω', ite_eq_left hη0]
    rw [Real.rpow_neg hη0.le, ← div_eq_mul_inv, Real.rpow_two]
    exact div_le_div_of_nonneg_right (hω_bdd η hη0) (sq_nonneg η)
  refine (hcont.mono_fun' hm hae).congr fun η hη ↦ ?_
  rw [uIoc_of_le hab] at hη; simp [ω', ha.trans hη.1]

/-- Exterior Dini bound over `sphere 0 1 \ closedDiskAt (sphere 0 1) r T₀` for `0 < r ≤ 1`:
splitting `[r, π]` at `2` yields a constant independent of `r` and `T₀`. -/
theorem integral_indicator_compl_closedDiskAt_modulus_div_norm_sq_le {ω : ℝ → ℝ}
    (hω_pos : ∀ η > 0, 0 < ω η) (hω_mono : MonotoneOn ω (Ioi 0))
    {M : ℝ} (hω_bdd : ∀ η > 0, ω η ≤ M) {T₀ : ℂ} (hT₀ : T₀ ∈ sphere (0 : ℂ) 1)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    CircleIntegrable (fun S ↦ if r < ‖S - T₀‖ then ω ‖S - T₀‖ / ‖S - T₀‖ ^ 2 else 0) 0 1 ∧
      ∫ θ in (0 : ℝ)..(2 * π),
        (if r < ‖circleMap 0 1 θ - T₀‖ then
          ω ‖circleMap 0 1 θ - T₀‖ / ‖circleMap 0 1 θ - T₀‖ ^ 2 else 0) ≤
        (π ^ 2 / 2 + (π - 2) * π ^ 2 * M / (4 * ω 1)) * ∫ η in r..2, ω η / η ^ 2 := by
  have hpi0 : 0 < π := Real.pi_pos
  have hint_r2 := intervalIntegrable_modulus_div_sq (fun η h ↦ (hω_pos η h).le) hω_mono hω_bdd
    hr₀ (by linarith : r ≤ 2)
  let g₁ : ℝ → ℝ := Set.indicator (Ioc r 2) (fun t ↦ (π / 2) ^ 2 * (ω t / t ^ 2))
  let g₂ : ℝ → ℝ := Set.indicator (Ioc 2 π) (fun _ ↦ (π / 2) ^ 2 * (M / 4))
  obtain ⟨hg₁_int_2, hg₁_eq⟩ := intervalIntegrable_and_integral_indicator_Ioc hr₀.le
    (by linarith : r ≤ 2) (hint_r2.const_mul ((π / 2) ^ 2))
  have hg₁_int : IntervalIntegrable g₁ volume 0 π :=
    hg₁_int_2.trans ((intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht ↦ by
      rw [uIoc_of_le Real.two_le_pi] at ht
      exact (Set.indicator_of_notMem (s := Ioc r 2) (fun h ↦ ht.1.not_ge h.2) _).symm)
  obtain ⟨hg₂_int, hg₂_eq⟩ :=
    intervalIntegrable_and_integral_indicator_Ioc (by norm_num : (0 : ℝ) ≤ 2)
      Real.two_le_pi (intervalIntegrable_const (c := (π / 2) ^ 2 * (M / 4)))
  have hF_meas : Measurable fun x : ℝ ↦
      if 0 < x then (if r < x then ω x / x ^ 2 else 0) else 0 := by
    have hm := (monotone_posExt (fun η h ↦ (hω_pos η h).le) hω_mono).measurable.div
      (measurable_id.pow_const 2)
    have heq : (fun x : ℝ ↦ if 0 < x then (if r < x then ω x / x ^ 2 else 0) else 0) =
        fun x : ℝ ↦ if 0 < x then (if r < x then (if 0 < x then ω x else 0) / x ^ 2 else 0)
          else 0 := by ext x; by_cases hx : 0 < x <;> simp [hx]
    rw [heq]; exact ((hm.ite measurableSet_Ioi measurable_const).ite measurableSet_Ioi
      measurable_const)
  have hg₁_nn : ∀ t : ℝ, 0 ≤ g₁ t := fun t ↦ Set.indicator_nonneg (fun s hs ↦ by
    have hs0 : 0 < s := hr₀.trans hs.1
    exact mul_nonneg (by positivity) (div_nonneg (hω_pos s hs0).le (sq_nonneg s))) t
  have hg₂_nn : ∀ t : ℝ, 0 ≤ g₂ t := fun t ↦ Set.indicator_nonneg (fun _ _ ↦ by
    have hM_nn : 0 ≤ M := (hω_pos 1 one_pos).le.trans (hω_bdd 1 one_pos)
    positivity) t
  obtain ⟨hc, hint⟩ := radial_circleBound hT₀ hF_meas
    (fun x hx ↦ by split_ifs <;> [exact div_nonneg (hω_pos x hx).le (sq_nonneg x); exact le_rfl])
    (hg₁_int.add hg₂_int) fun t ht ↦ by
      by_cases h1 : r < ‖circleMap 0 1 t - 1‖
      · rw [ite_eq_left h1]
        have hc_pos := norm_circleMap_sub_one_pos ht.1 ht.2
        have hlow := two_div_pi_mul_le_norm_circleMap_sub_one ht.1.le ht.2
        have hup := norm_circleMap_sub_one_le_of_nonneg ht.1.le
        by_cases ht2 : t ≤ 2
        · have hmem : t ∈ Ioc r 2 := ⟨h1.trans_le hup, ht2⟩
          have hsq_low : ((2 / π) * t) ^ 2 ≤ ‖circleMap 0 1 t - 1‖ ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (div_nonneg zero_le_two hpi0.le) ht.1.le) hlow 2
          have hle1 : ω ‖circleMap 0 1 t - 1‖ / ‖circleMap 0 1 t - 1‖ ^ 2 ≤ g₁ t := by
            rw [show g₁ t = (π / 2) ^ 2 * (ω t / t ^ 2) from Set.indicator_of_mem hmem _]
            calc
              ω ‖circleMap 0 1 t - 1‖ / ‖circleMap 0 1 t - 1‖ ^ 2
                  ≤ ω t / (((2 / π) * t) ^ 2) :=
                div_le_div₀ (hω_pos t ht.1).le (hω_mono hc_pos ht.1 hup)
                  (pow_pos (mul_pos (div_pos zero_lt_two hpi0) ht.1) 2) hsq_low
              _ = (π / 2) ^ 2 * (ω t / t ^ 2) := by
                have hpi := Real.pi_ne_zero; field_simp [hpi]
          exact le_add_of_le_of_nonneg hle1 (hg₂_nn t)
        · have hmem : t ∈ Ioc 2 π := ⟨lt_of_not_ge ht2, ht.2⟩
          have hsq_4 : ((2 / π) * 2) ^ 2 ≤ ‖circleMap 0 1 t - 1‖ ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (div_nonneg zero_le_two hpi0.le) zero_le_two)
              (le_trans (by gcongr; exact (lt_of_not_ge ht2).le) hlow) 2
          have hle2 : ω ‖circleMap 0 1 t - 1‖ / ‖circleMap 0 1 t - 1‖ ^ 2 ≤ g₂ t := by
            rw [show g₂ t = (π / 2) ^ 2 * (M / 4) from Set.indicator_of_mem hmem _]
            calc
              ω ‖circleMap 0 1 t - 1‖ / ‖circleMap 0 1 t - 1‖ ^ 2
                  ≤ M / (((2 / π) * 2) ^ 2) :=
                div_le_div₀ ((hω_pos 1 one_pos).le.trans (hω_bdd 1 one_pos)) (hω_bdd _ hc_pos)
                  (pow_pos (mul_pos (div_pos zero_lt_two hpi0) zero_lt_two) 2) hsq_4
              _ = (π / 2) ^ 2 * (M / 4) := by
                have hpi := Real.pi_ne_zero; field_simp [hpi]; norm_num
          exact le_add_of_nonneg_of_le (hg₁_nn t) hle2
      · rw [ite_eq_right h1]; exact add_nonneg (hg₁_nn t) (hg₂_nn t)
  refine ⟨hc, hint.trans ?_⟩
  let J : ℝ := ∫ η in r..2, ω η / η ^ 2
  have hg₁_tot : ∫ t in (0 : ℝ)..π, g₁ t = (π / 2) ^ 2 * J := by
    have h2 : ∫ t in (2 : ℝ)..π, g₁ t = 0 := by
      rw [intervalIntegral.integral_of_le Real.two_le_pi]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        Set.indicator_of_notMem (s := Ioc r 2) (fun h ↦ ht.1.not_ge h.2) _
    rw [← intervalIntegral.integral_add_adjacent_intervals hg₁_int_2
      ((intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht ↦ by
        rw [uIoc_of_le Real.two_le_pi] at ht
        exact (Set.indicator_of_notMem (s := Ioc r 2) (fun h ↦ ht.1.not_ge h.2) _).symm), hg₁_eq,
      intervalIntegral.integral_const_mul, h2, add_zero]
  have hadd : ∫ t in (0 : ℝ)..π, (g₁ t + g₂ t) =
      (π / 2) ^ 2 * J + (π - 2) * ((π / 2) ^ 2 * (M / 4)) := by
    rw [intervalIntegral.integral_add hg₁_int hg₂_int, hg₁_tot, hg₂_eq,
      intervalIntegral.integral_const, smul_eq_mul]
  have hlow_int : ω 1 / 2 ≤ J := by
    have h12_int := hint_r2.mono_set (by
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2), uIcc_of_le (by linarith : r ≤ 2)]
      exact Icc_subset_Icc hr₁ le_rfl)
    have hconst_int : IntervalIntegrable (fun η : ℝ ↦ ω 1 * η ^ (-2 : ℝ)) volume 1 2 :=
      ContinuousOn.intervalIntegrable (continuousOn_const.mul (continuousOn_id.rpow_const fun η hη ↦
        Or.inl (by rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hη; dsimp only [id_eq];
                    linarith [hη.1])))
    have hmono1 : ω 1 / 2 ≤ ∫ η in (1 : ℝ)..2, ω η / η ^ 2 := by
      have hm : ∫ η in (1 : ℝ)..2, ω 1 * η ^ (-2 : ℝ) ≤ ∫ η in (1 : ℝ)..2, ω η / η ^ 2 := by
        rw [intervalIntegral.integral_of_le (by norm_num),
          intervalIntegral.integral_of_le (by norm_num)]
        refine setIntegral_mono_on hconst_int.1 h12_int.1 measurableSet_Ioc fun η hη ↦ ?_
        rw [Real.rpow_neg (by linarith [hη.1]), ← div_eq_mul_inv, Real.rpow_two]
        exact div_le_div_of_nonneg_right (hω_mono one_pos (zero_lt_one.trans hη.1) hη.1.le)
          (sq_nonneg η)
      have hval : ∫ η in (1 : ℝ)..2, ω 1 * η ^ (-2 : ℝ) = ω 1 / 2 := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, fun h ↦ by
          rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at h; linarith [h.1]⟩)]
        norm_num; ring
      linarith
    have hr1_int := hint_r2.mono_set (by
      rw [uIcc_of_le hr₁, uIcc_of_le (by linarith : r ≤ 2)]
      exact Icc_subset_Icc le_rfl (by norm_num))
    have hr1_nn : 0 ≤ ∫ η in r..1, ω η / η ^ 2 :=
      intervalIntegral.integral_nonneg hr₁ fun η hη ↦
        div_nonneg (hω_pos η (hr₀.trans_le hη.1)).le (sq_nonneg η)
    change ω 1 / 2 ≤ ∫ η in r..2, ω η / η ^ 2
    rw [← intervalIntegral.integral_add_adjacent_intervals hr1_int h12_int]; linarith
  have hω1_pos : 0 < ω 1 := hω_pos 1 one_pos
  have h1_le : 1 ≤ (2 / ω 1) * J := by
    calc
      1 = (2 / ω 1) * (ω 1 / 2) := by field_simp [hω1_pos.ne']
      _ ≤ (2 / ω 1) * J := by gcongr
  have hconst_nn : 0 ≤ (π - 2) * ((π / 2) ^ 2 * (M / 4)) := by
    have := Real.two_le_pi
    have hM_nn : 0 ≤ M := (hω_pos 1 one_pos).le.trans (hω_bdd 1 one_pos)
    positivity
  have hmul_le := mul_le_mul_of_nonneg_left h1_le hconst_nn
  rw [mul_one] at hmul_le
  rw [hadd]
  calc
    2 * ((π / 2) ^ 2 * J + (π - 2) * ((π / 2) ^ 2 * (M / 4)))
        ≤ 2 * ((π / 2) ^ 2 * J +
            (π - 2) * ((π / 2) ^ 2 * (M / 4)) * ((2 / ω 1) * J)) := by
      gcongr
    _ = (π ^ 2 / 2 + (π - 2) * π ^ 2 * M / (4 * ω 1)) * J := by
      field_simp [hω1_pos.ne']

end CauchyPVAndCircleBounds

/-! ### Section 3: Dini Convergence Lemmas -/

section DiniConvergence

/-- A positive nondecreasing function on `(0, ∞)` satisfying the Dini integrability condition
`IntervalIntegrable (fun η ↦ ω η / η) volume 0 2` tends to `0` from the right at `0`. -/
theorem tendsto_nhdsWithin_zero_of_intervalIntegrable_div {ω : ℝ → ℝ}
    (hω_pos : ∀ η > 0, 0 < ω η) (hω_mono : MonotoneOn ω (Ioi 0))
    (hω_int : IntervalIntegrable (fun η ↦ ω η / η) volume 0 2) :
    Tendsto ω (𝓝[>] 0) (𝓝 0) := by
  let L : ℝ := sInf (ω '' Ioo 0 2)
  have hne : (ω '' Ioo (0 : ℝ) 2).Nonempty := ⟨ω 1, ⟨1, ⟨zero_lt_one, one_lt_two⟩, rfl⟩⟩
  have hbdd : BddBelow (ω '' Ioo (0 : ℝ) 2) := ⟨0, fun _ ⟨η, hη, hy⟩ ↦ hy ▸ (hω_pos η hη.1).le⟩
  have hL_nn : 0 ≤ L := le_csInf hne fun _ ⟨η, hη, hy⟩ ↦ hy ▸ (hω_pos η hη.1).le
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨_, ⟨η₀, hη₀, rfl⟩, hωη₀⟩ := (csInf_lt_iff hbdd hne).1 (hL0.symm ▸ hε)
    refine ⟨η₀, hη₀.1, fun {η} hη hdist ↦ ?_⟩
    have hη_lt : η < η₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη] at hdist; exact hdist
    rw [Real.dist_eq, sub_zero, abs_of_pos (hω_pos η hη)]
    exact (hω_mono hη hη₀.1 hη_lt.le).trans_lt hωη₀
  · exfalso
    have hnot : ¬ IntervalIntegrable (fun η : ℝ ↦ η⁻¹) volume 0 2 := by
      rw [intervalIntegrable_inv_iff]; simp
    apply hnot
    have hinv_int : IntervalIntegrable (fun η : ℝ ↦ L * η⁻¹) volume 0 2 := by
      refine hω_int.mono_fun' (measurable_const.mul measurable_inv).aestronglyMeasurable ?_
      rw [uIoc_of_le (by norm_num)]
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun η hη ↦ ?_)
      have hL_le : L ≤ ω η := by
        rcases eq_or_lt_of_le hη.2 with rfl | hη2
        · exact (csInf_le hbdd ⟨1, ⟨zero_lt_one, one_lt_two⟩, rfl⟩).trans
            (hω_mono one_pos (by norm_num) one_le_two)
        · exact csInf_le hbdd ⟨η, ⟨hη.1, hη2⟩, rfl⟩
      dsimp only
      rw [Real.norm_of_nonneg (mul_nonneg hL_pos.le (inv_nonneg.2 hη.1.le)), ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hL_le hη.1.le
    simpa [hL_pos.ne'] using hinv_int.const_mul L⁻¹

/-- If `ω` is nonnegative, bounded on `(0, 2]`, and vanishes at `0⁺`, then
`ε * ∫ η in (2 * ε)..2, ω η / η ^ 2` tends to `0` as `ε → 0⁺`. -/
theorem tendsto_mul_integral_div_sq {ω : ℝ → ℝ}
    (hω_nn : ∀ η ∈ Ioc (0 : ℝ) 2, 0 ≤ ω η) (hω_bdd : BddAbove (ω '' Ioc (0 : ℝ) 2))
    (hω_lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ ε * ∫ η in (2 * ε)..2, ω η / η ^ 2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M₀, hM₀⟩ := hω_bdd
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hω_le_M : ∀ η ∈ Ioc (0 : ℝ) 2, ω η ≤ M := fun η hη ↦
    (hM₀ ⟨η, hη, rfl⟩).trans ((le_max_left M₀ 0).trans (by linarith))
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro τ hτ
  obtain ⟨δ₁, hδ₁, hω_small⟩ := Metric.tendsto_nhdsWithin_nhds.1 hω_lim (τ / 4) (by positivity)
  let δ : ℝ := min (δ₁ / 2) 1
  have hδ0 : 0 < δ := lt_min (by positivity) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hsmall_δ : ∀ η ∈ Ioc 0 δ, ω η ≤ τ / 4 := fun η hη ↦ by
    have hlt := hω_small hη.1 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη.1]
      exact hη.2.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hω_nn η ⟨hη.1, hη.2.trans (hδ1.trans one_le_two)⟩)]
      at hlt
    exact hlt.le
  let ε₀ : ℝ := min (δ / 2) (τ * δ / (4 * M))
  refine ⟨ε₀, lt_min (by positivity) (by positivity), fun {ε} hε0 hε_dist ↦ ?_⟩
  have hεpos : 0 < ε := hε0
  have hε_lt : ε < ε₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hεpos] at hε_dist; exact hε_dist
  have h2ε_lt : 2 * ε < δ := by linarith [hε_lt.trans_le (min_le_left _ _)]
  rw [Real.dist_eq, sub_zero]
  by_cases hint : IntervalIntegrable (fun η ↦ ω η / η ^ 2) volume (2 * ε) 2
  · have h2ε_le2 : 2 * ε ≤ 2 := by linarith
    have hint1 := hint.mono_set (by
      rw [uIcc_of_le h2ε_lt.le, uIcc_of_le h2ε_le2]
      exact Icc_subset_Icc le_rfl (hδ1.trans one_le_two))
    have hint2 := hint.mono_set (by
      rw [uIcc_of_le (hδ1.trans one_le_two), uIcc_of_le h2ε_le2]
      exact Icc_subset_Icc h2ε_lt.le le_rfl)
    have h_split : ∫ η in (2 * ε)..2, ω η / η ^ 2 =
        (∫ η in (2 * ε)..δ, ω η / η ^ 2) + ∫ η in δ..2, ω η / η ^ 2 :=
      (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have hpow_int : ∀ a b : ℝ, 0 < a → a ≤ b →
        IntervalIntegrable (fun η : ℝ ↦ η ^ (-2 : ℝ)) volume a b ∧
          ∫ η in a..b, η ^ (-2 : ℝ) = 1 / a - 1 / b := fun a b ha0 hab ↦
      ⟨ContinuousOn.intervalIntegrable (continuousOn_id.rpow_const fun x hx ↦
        Or.inl (by rw [uIcc_of_le hab] at hx; exact (ha0.trans_le hx.1).ne')),
        by rw [integral_rpow (Or.inr ⟨by norm_num, fun h ↦ by
            rw [uIcc_of_le hab] at h; exact ha0.not_ge h.1⟩)]
           norm_num; rw [Real.rpow_neg_one, Real.rpow_neg_one]; ring⟩
    have hp1 := hpow_int (2 * ε) δ (by positivity) h2ε_lt.le
    have hp2 := hpow_int δ 2 hδ0 (hδ1.trans one_le_two)
    have hb1 : ∫ η in (2 * ε)..δ, ω η / η ^ 2 ≤ (τ / 4) * (1 / (2 * ε) - 1 / δ) := by
      rw [← hp1.2, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le h2ε_lt.le,
        intervalIntegral.integral_of_le h2ε_lt.le]
      refine setIntegral_mono_on hint1.1 (hp1.1.const_mul _).1 measurableSet_Ioc fun η hη ↦ ?_
      have hη0 : 0 < η := lt_trans (by positivity) hη.1
      rw [Real.rpow_neg hη0.le, ← div_eq_mul_inv, Real.rpow_two]
      exact div_le_div_of_nonneg_right (hsmall_δ η ⟨hη0, hη.2⟩) (sq_nonneg η)
    have hb2 : ∫ η in δ..2, ω η / η ^ 2 ≤ M * (1 / δ - 1 / 2) := by
      rw [← hp2.2, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le (hδ1.trans one_le_two),
        intervalIntegral.integral_of_le (hδ1.trans one_le_two)]
      refine setIntegral_mono_on hint2.1 (hp2.1.const_mul _).1 measurableSet_Ioc fun η hη ↦ ?_
      have hη0 : 0 < η := hδ0.trans hη.1
      rw [Real.rpow_neg hη0.le, ← div_eq_mul_inv, Real.rpow_two]
      exact div_le_div_of_nonneg_right (hω_le_M η ⟨hη0, hη.2⟩) (sq_nonneg η)
    have hnn : 0 ≤ ∫ η in (2 * ε)..2, ω η / η ^ 2 :=
      intervalIntegral.integral_nonneg h2ε_le2 fun η hη ↦
        div_nonneg (hω_nn η ⟨lt_of_lt_of_le (by positivity) hη.1, hη.2⟩) (sq_nonneg η)
    rw [abs_of_nonneg (mul_nonneg hεpos.le hnn), h_split]
    have h1_le : (τ / 4) * (1 / (2 * ε) - 1 / δ) ≤ τ / (8 * ε) := by
      have : 0 < τ / 4 := by positivity
      have : 0 < 1 / δ := by positivity
      nlinarith [show (τ / 4) * (1 / (2 * ε)) = τ / (8 * ε) by field_simp; ring]
    have h2_le : M * (1 / δ - 1 / 2) ≤ M / δ := by
      nlinarith [show M * (1 / δ) = M / δ by ring]
    have hε_M : ε * (M / δ) ≤ τ / 4 := by
      have hε_b : ε ≤ τ * δ / (4 * M) := hε_lt.le.trans (min_le_right _ _)
      calc
        ε * (M / δ) ≤ (τ * δ / (4 * M)) * (M / δ) := by gcongr
        _ = τ / 4 := by field_simp [hM_pos.ne', hδ0.ne']
    calc
      ε * ((∫ η in (2 * ε)..δ, ω η / η ^ 2) + ∫ η in δ..2, ω η / η ^ 2)
          ≤ ε * (τ / (8 * ε) + M / δ) :=
        mul_le_mul_of_nonneg_left (add_le_add (hb1.trans h1_le) (hb2.trans h2_le)) hεpos.le
      _ = τ / 8 + ε * (M / δ) := by field_simp [hεpos.ne']
      _ ≤ τ / 8 + τ / 4 := by linarith
      _ < τ := by linarith
  · rw [intervalIntegral.integral_undef hint, mul_zero, abs_zero]; exact hτ

end DiniConvergence

end Papers.arxiv_2504_17351
