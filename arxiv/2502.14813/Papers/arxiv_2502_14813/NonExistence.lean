module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Tent, "On universal-homogeneous
   hyperbolic graphs and spaces and their isometry groups", arXiv:2502.14813,
   https://arxiv.org/abs/2502.14813, DOI: https://doi.org/10.1112/blms.70307. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14813.MetricAmalgamation
import Mathlib.NumberTheory.Real.Irrational

/-!
# Non-Existence of Universal-Homogeneous $\delta$-Hyperbolic Metric Spaces

Formalizes Theorem 1.3 of Katrin Tent, *On
universal-homogeneous hyperbolic graphs and spaces and their isometry groups* (`arXiv:2502.14813`),
constructing the 6-parameter 4-point Gromov $\delta$-hyperbolic extensions over a 3-point base
from `deltadiagram.pdf`, proving non-amalgamability in any $\delta$-hyperbolic space, and
deducing failure of `(AP)` and non-existence of a universal-homogeneous $\delta$-hyperbolic
metric space for every $\delta > 0$ (both with and without rational distances).

## Main declarations

- `baseDist`, `ext1Dist`, `ext2Dist`, `baseSpace`, `ext1Space`, `ext2Space`,
  `baseToExt1`, `baseToExt2`, `isDeltaHyperbolic_ext1Space`, `isDeltaHyperbolic_ext2Space`
- `not_exists_deltaHyperbolic_amalgam`, `exists_nonAmalgamable_ratDist_deltaHyperbolic_span`
- `not_hasMetricAP_finite_ratDist_deltaHyperbolic`, `not_hasMetricAP_finite_deltaHyperbolic`
- `not_exists_universal_homogeneous_ratDist_deltaHyperbolic`,
  `not_exists_universal_homogeneous_deltaHyperbolic`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  `\label{thm: no universal-homogeneous dh}` and `deltadiagram.pdf`.

## Formalization Notes

None (minor calculation sign typo `+ 2\delta` for `- 2\delta` on line 206 does not affect the
inequality; rational `q \in (\delta, 2\delta]` handles irrational `\delta > 0` uniformly).
-/

@[expose] public section

open CategoryTheory Set
open scoped Papers.arxiv_2502_14813

namespace Papers.arxiv_2502_14813

universe u v

/-! ### Non-Amalgamable 4-Point $\delta$-Hyperbolic Spaces -/

section CounterexampleSpaces

/-- Explicit distance function on the 3-point base `Fin 3` (`0 = c`, `1 = d`, `2 = e`) with
`d(c, d) = x₀ + x₁`, `d(e, c) = z + x₀`, `d(e, d) = z + x₁`. -/
def baseDist (x₀ x₁ z : ℝ) : Fin 3 → Fin 3 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨2, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => x₀ + x₁
  | ⟨0, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩ => z + x₀
  | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => z + x₁

/-- Explicit distance function on the first 4-point extension `Fin 4`
(`0 = c`, `1 = d`, `2 = e`, `3 = a`) extending `baseDist` by `d(a, e) = z₀`,
`d(a, d) = z₀ + z + x₁`, and `d(a, c) = z₀ + z + x₀ - q`. -/
def ext1Dist (x₀ x₁ z₀ z q : ℝ) : Fin 4 → Fin 4 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨2, _⟩ => 0
  | ⟨3, _⟩, ⟨3, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => x₀ + x₁
  | ⟨0, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩ => z + x₀
  | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => z + x₁
  | ⟨2, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨2, _⟩ => z₀
  | ⟨1, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨1, _⟩ => z₀ + z + x₁
  | ⟨0, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨0, _⟩ => z₀ + z + x₀ - q

/-- Explicit distance function on the second 4-point extension `Fin 4`
(`0 = c`, `1 = d`, `2 = e`, `3 = b`) extending `baseDist` by `d(b, e) = z₁`,
`d(b, d) = z₁ + z + x₁ - q`, and `d(b, c) = z₁ + z + x₀`. -/
def ext2Dist (x₀ x₁ z₁ z q : ℝ) : Fin 4 → Fin 4 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨2, _⟩ => 0
  | ⟨3, _⟩, ⟨3, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => x₀ + x₁
  | ⟨0, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩ => z + x₀
  | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => z + x₁
  | ⟨2, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨2, _⟩ => z₁
  | ⟨1, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨1, _⟩ => z₁ + z + x₁ - q
  | ⟨0, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨0, _⟩ => z₁ + z + x₀

/-- Involution on `Fin 4` swapping `0` and `1` while fixing `2` and `3`, relating `ext2Dist` to
`ext1Dist` with swapped parameters `(x₁, x₀)`. -/
private def swap01 : Fin 4 → Fin 4
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3

private lemma swap01_injective : Function.Injective swap01 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [swap01] at h ⊢

private lemma ext2Dist_eq_ext1Dist_swap (x₀ x₁ z₁ z q : ℝ) (i j : Fin 4) :
    ext2Dist x₀ x₁ z₁ z q i j = ext1Dist x₁ x₀ z₁ z q (swap01 i) (swap01 j) := by
  fin_cases i <;> fin_cases j <;> simp [ext2Dist, ext1Dist, swap01, add_comm]

lemma ext1Dist_castSucc (x₀ x₁ z₀ z q : ℝ) (i j : Fin 3) :
    ext1Dist x₀ x₁ z₀ z q i.castSucc j.castSucc = baseDist x₀ x₁ z i j := by
  fin_cases i <;> fin_cases j <;> rfl

lemma ext2Dist_castSucc (x₀ x₁ z₁ z q : ℝ) (i j : Fin 3) :
    ext2Dist x₀ x₁ z₁ z q i.castSucc j.castSucc = baseDist x₀ x₁ z i j := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma ext1Dist_self (x₀ x₁ z₀ z q : ℝ) (i : Fin 4) :
    ext1Dist x₀ x₁ z₀ z q i i = 0 := by
  fin_cases i <;> rfl

private lemma ext1Dist_comm (x₀ x₁ z₀ z q : ℝ) (i j : Fin 4) :
    ext1Dist x₀ x₁ z₀ z q i j = ext1Dist x₀ x₁ z₀ z q j i := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma ext1Dist_pos_of_ne {x₀ x₁ z₀ z q : ℝ}
    (hq : 0 < q) (hx₀ : q ≤ 2 * x₀) (hx₁ : q ≤ 2 * x₁) (hz₀ : q ≤ 2 * z₀) (hz : 0 < z)
    {i j : Fin 4} (hij : i ≠ j) :
    0 < ext1Dist x₀ x₁ z₀ z q i j := by
  fin_cases i <;> fin_cases j <;> simp [ext1Dist] at hij ⊢ <;> linarith

private lemma ext1Dist_nonneg {x₀ x₁ z₀ z q : ℝ}
    (hq : 0 < q) (hx₀ : q ≤ 2 * x₀) (hx₁ : q ≤ 2 * x₁) (hz₀ : q ≤ 2 * z₀) (hz : 0 < z)
    (i j : Fin 4) :
    0 ≤ ext1Dist x₀ x₁ z₀ z q i j := by
  by_cases h : i = j
  · subst h
    rw [ext1Dist_self]
  · exact (ext1Dist_pos_of_ne hq hx₀ hx₁ hz₀ hz h).le

private lemma ext1Dist_triangle {x₀ x₁ z₀ z q : ℝ}
    (hq : 0 < q) (hx₀ : q ≤ 2 * x₀) (hx₁ : q ≤ 2 * x₁) (hz₀ : q ≤ 2 * z₀) (hz : 0 < z)
    (i j k : Fin 4) :
    ext1Dist x₀ x₁ z₀ z q i k ≤ ext1Dist x₀ x₁ z₀ z q i j + ext1Dist x₀ x₁ z₀ z q j k := by
  by_cases hij : i = j
  · subst hij
    rw [ext1Dist_self, zero_add]
  by_cases hjk : j = k
  · subst hjk
    rw [ext1Dist_self, add_zero]
  by_cases hik : i = k
  · subst hik
    rw [ext1Dist_self, ext1Dist_comm x₀ x₁ z₀ z q j i]
    linarith [ext1Dist_nonneg hq hx₀ hx₁ hz₀ hz i j]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [not_true_eq_false] at hij hjk hik <;>
    simp only [ext1Dist] <;> linarith

/-- Explicit `MetricSpace` structure on `Fin 4` with distance `ext1Dist`. -/
@[instance_reducible]
noncomputable def ext1MetricSpace (x₀ x₁ z₀ z q : ℝ)
    (hq : 0 < q) (hx₀ : q ≤ 2 * x₀) (hx₁ : q ≤ 2 * x₁) (hz₀ : q ≤ 2 * z₀) (hz : 0 < z) :
    MetricSpace (Fin 4) where
  dist := ext1Dist x₀ x₁ z₀ z q
  dist_self i := by exact ext1Dist_self x₀ x₁ z₀ z q i
  dist_comm i j := by exact ext1Dist_comm x₀ x₁ z₀ z q i j
  dist_triangle i j k := by exact ext1Dist_triangle hq hx₀ hx₁ hz₀ hz i j k
  eq_of_dist_eq_zero {i j} h := by
    by_contra hij
    linarith [ext1Dist_pos_of_ne hq hx₀ hx₁ hz₀ hz hij]

/-- Explicit `MetricSpace` structure on `Fin 4` with distance `ext2Dist`, obtained by pullback of
`ext1MetricSpace` along `swap01`. -/
@[instance_reducible]
noncomputable def ext2MetricSpace (x₀ x₁ z₁ z q : ℝ)
    (hq : 0 < q) (hx₀ : q ≤ 2 * x₀) (hx₁ : q ≤ 2 * x₁) (hz₁ : q ≤ 2 * z₁) (hz : 0 < z) :
    MetricSpace (Fin 4) :=
  let m := ext1MetricSpace x₁ x₀ z₁ z q hq hx₁ hx₀ hz₁ hz
  { dist := ext2Dist x₀ x₁ z₁ z q
    dist_self := fun i ↦ by
      rw [ext2Dist_eq_ext1Dist_swap]
      exact m.dist_self (swap01 i)
    dist_comm := fun i j ↦ by
      rw [ext2Dist_eq_ext1Dist_swap, ext2Dist_eq_ext1Dist_swap]
      exact m.dist_comm (swap01 i) (swap01 j)
    dist_triangle := fun i j k ↦ by
      rw [ext2Dist_eq_ext1Dist_swap, ext2Dist_eq_ext1Dist_swap, ext2Dist_eq_ext1Dist_swap]
      exact m.dist_triangle (swap01 i) (swap01 j) (swap01 k)
    eq_of_dist_eq_zero := fun {i j} h ↦ by
      rw [ext2Dist_eq_ext1Dist_swap] at h
      exact swap01_injective (m.eq_of_dist_eq_zero h) }

/-- Explicit `MetricSpace` structure on `Fin 3` with distance `baseDist`. -/
@[instance_reducible]
noncomputable def baseMetricSpace (x₀ x₁ z : ℝ)
    (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) (hz : 0 < z) :
    MetricSpace (Fin 3) :=
  let q := min x₀ x₁
  have hq : 0 < q := lt_min hx₀ hx₁
  have hqx₀ : q ≤ 2 * x₀ := (min_le_left x₀ x₁).trans (by linarith)
  have hqx₁ : q ≤ 2 * x₁ := (min_le_right x₀ x₁).trans (by linarith)
  have hqz₀ : q ≤ 2 * q := by linarith
  let m := ext1MetricSpace x₀ x₁ q z q hq hqx₀ hqx₁ hqz₀ hz
  { dist := baseDist x₀ x₁ z
    dist_self := fun i ↦ by
      rw [← ext1Dist_castSucc x₀ x₁ q z q]
      exact m.dist_self i.castSucc
    dist_comm := fun i j ↦ by
      rw [← ext1Dist_castSucc x₀ x₁ q z q, ← ext1Dist_castSucc x₀ x₁ q z q]
      exact m.dist_comm i.castSucc j.castSucc
    dist_triangle := fun i j k ↦ by
      rw [← ext1Dist_castSucc x₀ x₁ q z q, ← ext1Dist_castSucc x₀ x₁ q z q,
        ← ext1Dist_castSucc x₀ x₁ q z q]
      exact m.dist_triangle i.castSucc j.castSucc k.castSucc
    eq_of_dist_eq_zero := fun {i j} h ↦ by
      rw [← ext1Dist_castSucc x₀ x₁ q z q] at h
      exact Fin.castSucc_injective 3 (m.eq_of_dist_eq_zero h) }

/-- The 3-point base metric space `A = {c, d, e}` lifted to universe `u` as a bundled metric space.
-/
noncomputable def baseSpace (x₀ x₁ z : ℝ)
    (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) (hz : 0 < z) : Bundled.{u} MetricSpace :=
  let _ := baseMetricSpace x₀ x₁ z hx₀ hx₁ hz
  Bundled.of (c := MetricSpace) (ULift.{u} (Fin 3))

/-- The first 4-point extension `B₁ = {c, d, e, a}` lifted to universe `u` as a bundled metric
space. -/
noncomputable def ext1Space (x₀ x₁ z₀ z q : ℝ)
    (hq : 0 < q) (hx₀ : q ≤ 2 * x₀) (hx₁ : q ≤ 2 * x₁) (hz₀ : q ≤ 2 * z₀) (hz : 0 < z) :
    Bundled.{u} MetricSpace :=
  let _ := ext1MetricSpace x₀ x₁ z₀ z q hq hx₀ hx₁ hz₀ hz
  Bundled.of (c := MetricSpace) (ULift.{u} (Fin 4))

/-- The second 4-point extension `B₂ = {c, d, e, b}` lifted to universe `u` as a bundled metric
space. -/
noncomputable def ext2Space (x₀ x₁ z₁ z q : ℝ)
    (hq : 0 < q) (hx₀ : q ≤ 2 * x₀) (hx₁ : q ≤ 2 * x₁) (hz₁ : q ≤ 2 * z₁) (hz : 0 < z) :
    Bundled.{u} MetricSpace :=
  let _ := ext2MetricSpace x₀ x₁ z₁ z q hq hx₀ hx₁ hz₁ hz
  Bundled.of (c := MetricSpace) (ULift.{u} (Fin 4))

@[simp]
lemma dist_baseSpace {x₀ x₁ z : ℝ} (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) (hz : 0 < z)
    (p r : baseSpace.{u} x₀ x₁ z hx₀ hx₁ hz) :
    dist p r = baseDist x₀ x₁ z p.down r.down :=
  rfl

@[simp]
lemma dist_ext1Space {x₀ x₁ z₀ z q : ℝ}
    (hq : 0 < q) (hx₀ : q ≤ 2 * x₀) (hx₁ : q ≤ 2 * x₁) (hz₀ : q ≤ 2 * z₀) (hz : 0 < z)
    (p r : ext1Space.{u} x₀ x₁ z₀ z q hq hx₀ hx₁ hz₀ hz) :
    dist p r = ext1Dist x₀ x₁ z₀ z q p.down r.down :=
  rfl

@[simp]
lemma dist_ext2Space {x₀ x₁ z₁ z q : ℝ}
    (hq : 0 < q) (hx₀ : q ≤ 2 * x₀) (hx₁ : q ≤ 2 * x₁) (hz₁ : q ≤ 2 * z₁) (hz : 0 < z)
    (p r : ext2Space.{u} x₀ x₁ z₁ z q hq hx₀ hx₁ hz₁ hz) :
    dist p r = ext2Dist x₀ x₁ z₁ z q p.down r.down :=
  rfl

/-- Canonical embedding of the 3-point base `baseSpace` into the first 4-point extension
`ext1Space`. -/
def baseToExt1 {x₀ x₁ z₀ z q : ℝ}
    (hq : 0 < q) (hx₀ : q ≤ 2 * x₀) (hx₁ : q ≤ 2 * x₁) (hz₀ : q ≤ 2 * z₀) (hz : 0 < z) :
    baseSpace.{u} x₀ x₁ z (by linarith) (by linarith) hz →
      ext1Space.{u} x₀ x₁ z₀ z q hq hx₀ hx₁ hz₀ hz :=
  ULift.map Fin.castSucc

/-- Canonical embedding of the 3-point base `baseSpace` into the second 4-point extension
`ext2Space`. -/
def baseToExt2 {x₀ x₁ z₁ z q : ℝ}
    (hq : 0 < q) (hx₀ : q ≤ 2 * x₀) (hx₁ : q ≤ 2 * x₁) (hz₁ : q ≤ 2 * z₁) (hz : 0 < z) :
    baseSpace.{u} x₀ x₁ z (by linarith) (by linarith) hz →
      ext2Space.{u} x₀ x₁ z₁ z q hq hx₀ hx₁ hz₁ hz :=
  ULift.map Fin.castSucc

@[simp]
lemma baseToExt1_apply {x₀ x₁ z₀ z q : ℝ}
    (hq : 0 < q) (hx₀ : q ≤ 2 * x₀) (hx₁ : q ≤ 2 * x₁) (hz₀ : q ≤ 2 * z₀) (hz : 0 < z)
    (i : Fin 3) :
    baseToExt1.{u} hq hx₀ hx₁ hz₀ hz (ULift.up i) = ULift.up i.castSucc :=
  rfl

@[simp]
lemma baseToExt2_apply {x₀ x₁ z₁ z q : ℝ}
    (hq : 0 < q) (hx₀ : q ≤ 2 * x₀) (hx₁ : q ≤ 2 * x₁) (hz₁ : q ≤ 2 * z₁) (hz : 0 < z)
    (i : Fin 3) :
    baseToExt2.{u} hq hx₀ hx₁ hz₁ hz (ULift.up i) = ULift.up i.castSucc :=
  rfl

/-- The canonical inclusion `baseToExt1` is an isometry. -/
theorem isometry_baseToExt1 {x₀ x₁ z₀ z q : ℝ}
    (hq : 0 < q) (hx₀ : q ≤ 2 * x₀) (hx₁ : q ≤ 2 * x₁) (hz₀ : q ≤ 2 * z₀) (hz : 0 < z) :
    Isometry (baseToExt1.{u} hq hx₀ hx₁ hz₀ hz) :=
  Isometry.of_dist_eq fun p r ↦ ext1Dist_castSucc x₀ x₁ z₀ z q p.down r.down

/-- The canonical inclusion `baseToExt2` is an isometry. -/
theorem isometry_baseToExt2 {x₀ x₁ z₁ z q : ℝ}
    (hq : 0 < q) (hx₀ : q ≤ 2 * x₀) (hx₁ : q ≤ 2 * x₁) (hz₁ : q ≤ 2 * z₁) (hz : 0 < z) :
    Isometry (baseToExt2.{u} hq hx₀ hx₁ hz₁ hz) :=
  Isometry.of_dist_eq fun p r ↦ ext2Dist_castSucc x₀ x₁ z₁ z q p.down r.down

/-- In any pseudometric space, the four-point inequality holds automatically for every
$\delta \ge 0$ whenever at least two of the four points coincide. -/
private lemma four_point_of_pair_eq {X : Type*} [PseudoMetricSpace X] {δ : ℝ} (hδ : 0 ≤ δ)
    {x₁ x₂ x₃ x₄ : X}
    (heq : x₁ = x₂ ∨ x₁ = x₃ ∨ x₁ = x₄ ∨ x₂ = x₃ ∨ x₂ = x₄ ∨ x₃ = x₄) :
    dist x₁ x₃ + dist x₂ x₄ ≤
      max (dist x₁ x₂ + dist x₃ x₄) (dist x₁ x₄ + dist x₂ x₃) + 2 * δ := by
  have hL := le_max_left (dist x₁ x₂ + dist x₃ x₄) (dist x₁ x₄ + dist x₂ x₃)
  have hR := le_max_right (dist x₁ x₂ + dist x₃ x₄) (dist x₁ x₄ + dist x₂ x₃)
  rcases heq with rfl | rfl | rfl | rfl | rfl | rfl
  · linarith
  · linarith [dist_self x₁, dist_triangle x₂ x₁ x₄, dist_comm x₁ x₂]
  · linarith [dist_comm x₂ x₁, dist_comm x₁ x₃]
  · linarith [dist_comm x₁ x₂]
  · linarith [dist_self x₂, dist_triangle x₁ x₂ x₃]
  · linarith [dist_comm x₂ x₃]

/-- Criterion for Gromov $\delta$-hyperbolicity on a 4-point pseudometric space `Fin 4`: it
suffices to check the three four-point pairing inequalities on `{0, 1, 2, 3}`. -/
private lemma isDeltaHyperbolic_fin4_of_three_sums
    (m : PseudoMetricSpace (Fin 4)) {δ : ℝ} (hδ : 0 ≤ δ)
    (h1 : m.dist 3 2 + m.dist 0 1 ≤
      max (m.dist 3 0 + m.dist 2 1) (m.dist 3 1 + m.dist 2 0) + 2 * δ)
    (h2 : m.dist 3 0 + m.dist 2 1 ≤
      max (m.dist 3 2 + m.dist 0 1) (m.dist 3 1 + m.dist 2 0) + 2 * δ)
    (h3 : m.dist 3 1 + m.dist 2 0 ≤
      max (m.dist 3 2 + m.dist 0 1) (m.dist 3 0 + m.dist 2 1) + 2 * δ) :
    let _ := m
    Metric.IsDeltaHyperbolic (Fin 4) δ := by
  let _ := m
  rw [Metric.isDeltaHyperbolic_iff_four_point]
  refine ⟨hδ, fun a b c d ↦ ?_⟩
  by_cases hdup : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d
  · exact four_point_of_pair_eq hδ hdup
  push Not at hdup
  rcases hdup with ⟨hab, hac, had, hbc, hbd, hcd⟩
  have h3_first : ∀ b' c' d' : Fin 4,
      (3 : Fin 4) ≠ b' → (3 : Fin 4) ≠ c' → (3 : Fin 4) ≠ d' →
      b' ≠ c' → b' ≠ d' → c' ≠ d' →
      dist (3 : Fin 4) c' + dist b' d' ≤
        max (dist 3 b' + dist c' d') (dist 3 d' + dist b' c') + 2 * δ := by
    intro b' c' d' h3b h3c h3d hbc' hbd' hcd'
    fin_cases b' <;> fin_cases c' <;> fin_cases d'
    all_goals try first
      | exact False.elim (h3b rfl)
      | exact False.elim (h3c rfl)
      | exact False.elim (h3d rfl)
      | exact False.elim (hbc' rfl)
      | exact False.elim (hbd' rfl)
      | exact False.elim (hcd' rfl)
    · -- (b', c', d') = (0, 1, 2)
      change dist 3 1 + dist 0 2 ≤ max (dist 3 0 + dist 1 2) (dist 3 2 + dist 0 1) + 2 * δ
      rw [dist_comm 0 2, dist_comm 1 2, max_comm]
      exact h3
    · -- (b', c', d') = (0, 2, 1)
      change dist 3 2 + dist 0 1 ≤ max (dist 3 0 + dist 2 1) (dist 3 1 + dist 0 2) + 2 * δ
      rw [dist_comm 0 2]
      exact h1
    · -- (b', c', d') = (1, 0, 2)
      change dist 3 0 + dist 1 2 ≤ max (dist 3 1 + dist 0 2) (dist 3 2 + dist 1 0) + 2 * δ
      rw [dist_comm 1 2, dist_comm 0 2, dist_comm 1 0, max_comm]
      exact h2
    · -- (b', c', d') = (1, 2, 0)
      change dist 3 2 + dist 1 0 ≤ max (dist 3 1 + dist 2 0) (dist 3 0 + dist 1 2) + 2 * δ
      rw [dist_comm 1 0, dist_comm 1 2, max_comm]
      exact h1
    · -- (b', c', d') = (2, 0, 1)
      exact h2
    · -- (b', c', d') = (2, 1, 0)
      change dist 3 1 + dist 2 0 ≤ max (dist 3 2 + dist 1 0) (dist 3 0 + dist 2 1) + 2 * δ
      rw [dist_comm 1 0]
      exact h3
  have h3_in : a = 3 ∨ b = 3 ∨ c = 3 ∨ d = 3 := by omega
  rcases h3_in with rfl | rfl | rfl | rfl
  · exact h3_first b c d hab hac had hbc hbd hcd
  · have h := h3_first a d c hab.symm hbd hbc had hac hcd.symm
    have hL : dist 3 a + dist d c = dist a 3 + dist c d := by
      rw [dist_comm 3 a, dist_comm d c]
    have hR : dist 3 c + dist a d = dist a d + dist 3 c := add_comm _ _
    have hG : dist 3 d + dist a c = dist a c + dist 3 d := add_comm _ _
    rw [hG, hL, hR] at h
    exact h
  · have h := h3_first b a d hbc.symm hac.symm hcd hab.symm hbd had
    have hL : dist 3 b + dist a d = dist a d + dist b 3 := by
      rw [dist_comm 3 b, add_comm]
    have hR : dist 3 d + dist b a = dist a b + dist 3 d := by
      rw [dist_comm b a, add_comm]
    have hG : dist 3 a + dist b d = dist a 3 + dist b d := by
      rw [dist_comm 3 a]
    rw [hG, hL, hR, max_comm] at h
    exact h
  · have h := h3_first c b a hcd.symm hbd.symm had.symm hbc.symm hac.symm hab.symm
    have hL : dist 3 c + dist b a = dist a b + dist c 3 := by
      rw [dist_comm 3 c, dist_comm b a, add_comm]
    have hR : dist 3 a + dist c b = dist a 3 + dist b c := by
      rw [dist_comm 3 a, dist_comm c b]
    have hG : dist 3 b + dist c a = dist a c + dist b 3 := by
      rw [dist_comm 3 b, dist_comm c a, add_comm]
    rw [hG, hL, hR] at h
    exact h

/-- The 4-point extension `ext1Space` is Gromov $\delta$-hyperbolic whenever `q ≤ 2 * δ`. -/
theorem isDeltaHyperbolic_ext1Space {x₀ x₁ z₀ z q δ : ℝ}
    (hq : 0 < q) (hqδ : q ≤ 2 * δ)
    (hx₀ : q ≤ 2 * x₀) (hx₁ : q ≤ 2 * x₁) (hz₀ : q ≤ 2 * z₀) (hz : 0 < z) :
    Metric.IsDeltaHyperbolic (ext1Space.{u} x₀ x₁ z₀ z q hq hx₀ hx₁ hz₀ hz) δ := by
  let m := ext1MetricSpace x₀ x₁ z₀ z q hq hx₀ hx₁ hz₀ hz
  have hfin4 : @Metric.IsDeltaHyperbolic (Fin 4) m.toPseudoMetricSpace δ := by
    apply isDeltaHyperbolic_fin4_of_three_sums m.toPseudoMetricSpace (by linarith)
    · change ext1Dist x₀ x₁ z₀ z q 3 2 + ext1Dist x₀ x₁ z₀ z q 0 1 ≤
        max (ext1Dist x₀ x₁ z₀ z q 3 0 + ext1Dist x₀ x₁ z₀ z q 2 1)
            (ext1Dist x₀ x₁ z₀ z q 3 1 + ext1Dist x₀ x₁ z₀ z q 2 0) + 2 * δ
      simp only [ext1Dist]
      linarith [le_max_right (z₀ + z + x₀ - q + (z + x₁)) (z₀ + z + x₁ + (z + x₀))]
    · change ext1Dist x₀ x₁ z₀ z q 3 0 + ext1Dist x₀ x₁ z₀ z q 2 1 ≤
        max (ext1Dist x₀ x₁ z₀ z q 3 2 + ext1Dist x₀ x₁ z₀ z q 0 1)
            (ext1Dist x₀ x₁ z₀ z q 3 1 + ext1Dist x₀ x₁ z₀ z q 2 0) + 2 * δ
      simp only [ext1Dist]
      linarith [le_max_right (z₀ + (x₀ + x₁)) (z₀ + z + x₁ + (z + x₀))]
    · change ext1Dist x₀ x₁ z₀ z q 3 1 + ext1Dist x₀ x₁ z₀ z q 2 0 ≤
        max (ext1Dist x₀ x₁ z₀ z q 3 2 + ext1Dist x₀ x₁ z₀ z q 0 1)
            (ext1Dist x₀ x₁ z₀ z q 3 0 + ext1Dist x₀ x₁ z₀ z q 2 1) + 2 * δ
      simp only [ext1Dist]
      linarith [le_max_right (z₀ + (x₀ + x₁)) (z₀ + z + x₀ - q + (z + x₁))]
  let _ := m
  let down : ext1Space.{u} x₀ x₁ z₀ z q hq hx₀ hx₁ hz₀ hz → Fin 4 := ULift.down
  exact (Isometry.of_dist_eq (f := down) fun _ _ ↦ rfl).isDeltaHyperbolic hfin4

/-- The 4-point extension `ext2Space` is Gromov $\delta$-hyperbolic whenever `q ≤ 2 * δ`. -/
theorem isDeltaHyperbolic_ext2Space {x₀ x₁ z₁ z q δ : ℝ}
    (hq : 0 < q) (hqδ : q ≤ 2 * δ)
    (hx₀ : q ≤ 2 * x₀) (hx₁ : q ≤ 2 * x₁) (hz₁ : q ≤ 2 * z₁) (hz : 0 < z) :
    Metric.IsDeltaHyperbolic (ext2Space.{u} x₀ x₁ z₁ z q hq hx₀ hx₁ hz₁ hz) δ := by
  have h1 := isDeltaHyperbolic_ext1Space.{u} hq hqδ hx₁ hx₀ hz₁ hz
  let f : ext2Space.{u} x₀ x₁ z₁ z q hq hx₀ hx₁ hz₁ hz →
      ext1Space.{u} x₁ x₀ z₁ z q hq hx₁ hx₀ hz₁ hz := ULift.map swap01
  have hswap : Isometry f :=
    Isometry.of_dist_eq fun p r ↦ (ext2Dist_eq_ext1Dist_swap x₀ x₁ z₁ z q p.down r.down).symm
  exact hswap.isDeltaHyperbolic h1

/-- The 3-point base space `baseSpace` is Gromov $\delta$-hyperbolic for every $\delta \ge 0$. -/
theorem isDeltaHyperbolic_baseSpace {x₀ x₁ z δ : ℝ}
    (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) (hz : 0 < z) (hδ : 0 ≤ δ) :
    Metric.IsDeltaHyperbolic (baseSpace.{u} x₀ x₁ z hx₀ hx₁ hz) δ := by
  rw [Metric.isDeltaHyperbolic_iff_four_point]
  refine ⟨hδ, fun a b c d ↦ four_point_of_pair_eq hδ ?_⟩
  have hdown : a.down = b.down ∨ a.down = c.down ∨ a.down = d.down ∨
      b.down = c.down ∨ b.down = d.down ∨ c.down = d.down := by omega
  rcases hdown with h | h | h | h | h | h
  · exact Or.inl (ULift.ext h)
  · exact Or.inr (Or.inl (ULift.ext h))
  · exact Or.inr (Or.inr (Or.inl (ULift.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (ULift.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ULift.ext h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ULift.ext h)))))

/-- When the parameters are rational, `baseSpace` has rational distances. -/
theorem hasRatDist_baseSpace {x₀ x₁ z : ℚ}
    (hx₀ : 0 < (x₀ : ℝ)) (hx₁ : 0 < (x₁ : ℝ)) (hz : 0 < (z : ℝ)) :
    HasRatDist (baseSpace.{u} x₀ x₁ z hx₀ hx₁ hz) := by
  rintro ⟨i⟩ ⟨j⟩
  change ∃ r : ℚ, baseDist x₀ x₁ z i j = (r : ℝ)
  fin_cases i <;> fin_cases j <;> dsimp only [baseDist]
  · exact ⟨0, by norm_num⟩
  · exact ⟨x₀ + x₁, by push_cast; rfl⟩
  · exact ⟨z + x₀, by push_cast; rfl⟩
  · exact ⟨x₀ + x₁, by push_cast; rfl⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨z + x₁, by push_cast; rfl⟩
  · exact ⟨z + x₀, by push_cast; rfl⟩
  · exact ⟨z + x₁, by push_cast; rfl⟩
  · exact ⟨0, by norm_num⟩

/-- When the parameters are rational, `ext1Space` has rational distances. -/
theorem hasRatDist_ext1Space {x₀ x₁ z₀ z q : ℚ}
    (hq : 0 < (q : ℝ)) (hx₀ : (q : ℝ) ≤ 2 * x₀) (hx₁ : (q : ℝ) ≤ 2 * x₁)
    (hz₀ : (q : ℝ) ≤ 2 * z₀) (hz : 0 < (z : ℝ)) :
    HasRatDist (ext1Space.{u} x₀ x₁ z₀ z q hq hx₀ hx₁ hz₀ hz) := by
  rintro ⟨i⟩ ⟨j⟩
  change ∃ r : ℚ, ext1Dist x₀ x₁ z₀ z q i j = (r : ℝ)
  fin_cases i <;> fin_cases j <;> dsimp only [ext1Dist]
  · exact ⟨0, by norm_num⟩
  · exact ⟨x₀ + x₁, by push_cast; rfl⟩
  · exact ⟨z + x₀, by push_cast; rfl⟩
  · exact ⟨z₀ + z + x₀ - q, by push_cast; rfl⟩
  · exact ⟨x₀ + x₁, by push_cast; rfl⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨z + x₁, by push_cast; rfl⟩
  · exact ⟨z₀ + z + x₁, by push_cast; rfl⟩
  · exact ⟨z + x₀, by push_cast; rfl⟩
  · exact ⟨z + x₁, by push_cast; rfl⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨z₀, rfl⟩
  · exact ⟨z₀ + z + x₀ - q, by push_cast; rfl⟩
  · exact ⟨z₀ + z + x₁, by push_cast; rfl⟩
  · exact ⟨z₀, rfl⟩
  · exact ⟨0, by norm_num⟩

/-- When the parameters are rational, `ext2Space` has rational distances. -/
theorem hasRatDist_ext2Space {x₀ x₁ z₁ z q : ℚ}
    (hq : 0 < (q : ℝ)) (hx₀ : (q : ℝ) ≤ 2 * x₀) (hx₁ : (q : ℝ) ≤ 2 * x₁)
    (hz₁ : (q : ℝ) ≤ 2 * z₁) (hz : 0 < (z : ℝ)) :
    HasRatDist (ext2Space.{u} x₀ x₁ z₁ z q hq hx₀ hx₁ hz₁ hz) := by
  have h1 := hasRatDist_ext1Space.{u} hq hx₁ hx₀ hz₁ hz
  let f : ext2Space.{u} x₀ x₁ z₁ z q hq hx₀ hx₁ hz₁ hz →
      ext1Space.{u} x₁ x₀ z₁ z q hq hx₁ hx₀ hz₁ hz := ULift.map swap01
  have hswap : Isometry f :=
    Isometry.of_dist_eq fun p r ↦ (ext2Dist_eq_ext1Dist_swap x₀ x₁ z₁ z q p.down r.down).symm
  exact hasRatDist_of_isometry hswap h1

/-- Core non-amalgamability theorem: whenever `δ < q` and `δ < z`, there is no Gromov
$\delta$-hyperbolic metric space `D` (in any universe `v`) receiving isometries from `ext1Space`
and `ext2Space` that agree on the common 3-point base `baseSpace`. -/
theorem not_exists_deltaHyperbolic_amalgam {x₀ x₁ z₀ z₁ z q δ : ℝ}
    (hq : 0 < q) (hx₀ : q ≤ 2 * x₀) (hx₁ : q ≤ 2 * x₁)
    (hz₀ : q ≤ 2 * z₀) (hz₁ : q ≤ 2 * z₁) (hz : 0 < z)
    (hδq : δ < q) (hδz : δ < z)
    (D : Type v) [MetricSpace D] (hD : Metric.IsDeltaHyperbolic D δ) :
    ¬ ∃ (k₁ : ext1Space.{u} x₀ x₁ z₀ z q hq hx₀ hx₁ hz₀ hz → D)
        (k₂ : ext2Space.{u} x₀ x₁ z₁ z q hq hx₀ hx₁ hz₁ hz → D),
        Isometry k₁ ∧ Isometry k₂ ∧
          k₁ ∘ baseToExt1.{u} hq hx₀ hx₁ hz₀ hz = k₂ ∘ baseToExt2.{u} hq hx₀ hx₁ hz₁ hz := by
  rintro ⟨k₁, k₂, hk₁, hk₂, hcomm⟩
  have h0 : k₁ (ULift.up 0) = k₂ (ULift.up 0) := congrFun hcomm (ULift.up 0)
  have h1 : k₁ (ULift.up 1) = k₂ (ULift.up 1) := congrFun hcomm (ULift.up 1)
  have h2 : k₁ (ULift.up 2) = k₂ (ULift.up 2) := congrFun hcomm (ULift.up 2)
  set P : D := k₁ (ULift.up 3)
  set Q : D := k₂ (ULift.up 3)
  set C : D := k₁ (ULift.up 0)
  set E : D := k₁ (ULift.up 2)
  set F : D := k₁ (ULift.up 1)
  have hd_PE : dist P E = z₀ := hk₁.dist_eq (ULift.up 3) (ULift.up 2)
  have hd_EQ : dist E Q = z₁ := by
    rw [show E = k₂ (ULift.up 2) from h2]
    exact hk₂.dist_eq (ULift.up 2) (ULift.up 3)
  have hd_PQ : dist P Q ≤ z₀ + z₁ := by
    linarith [dist_triangle P E Q]
  have hd_FC : dist F C = x₀ + x₁ := hk₁.dist_eq (ULift.up 1) (ULift.up 0)
  have hd_PF : dist P F = z₀ + z + x₁ := hk₁.dist_eq (ULift.up 3) (ULift.up 1)
  have hd_QC : dist Q C = z₁ + z + x₀ := by
    rw [show C = k₂ (ULift.up 0) from h0]
    exact hk₂.dist_eq (ULift.up 3) (ULift.up 0)
  have hd_PC : dist P C = z₀ + z + x₀ - q := hk₁.dist_eq (ULift.up 3) (ULift.up 0)
  have hd_QF : dist Q F = z₁ + z + x₁ - q := by
    rw [show F = k₂ (ULift.up 1) from h1]
    exact hk₂.dist_eq (ULift.up 3) (ULift.up 1)
  have hfp := hD.four_point P Q F C
  rw [hd_PF, hd_QC, hd_FC, hd_PC, hd_QF] at hfp
  rcases max_choice (dist P Q + (x₀ + x₁)) (z₀ + z + x₀ - q + (z₁ + z + x₁ - q)) with hm | hm
  · rw [hm] at hfp
    linarith
  · rw [hm] at hfp
    linarith

/-- Specialization of `not_exists_deltaHyperbolic_amalgam` to the paper's exact parameter `q = 2δ`
for any `δ > 0`. -/
theorem not_exists_deltaHyperbolic_amalgam_two_mul {x₀ x₁ z₀ z₁ z δ : ℝ}
    (hδ : 0 < δ) (hx₀ : δ ≤ x₀) (hx₁ : δ ≤ x₁) (hz₀ : δ ≤ z₀) (hz₁ : δ ≤ z₁) (hδz : δ < z)
    (D : Type v) [MetricSpace D] (hD : Metric.IsDeltaHyperbolic D δ) :
    ¬ ∃ (k₁ : ext1Space.{u} x₀ x₁ z₀ z (2 * δ) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) → D)
        (k₂ : ext2Space.{u} x₀ x₁ z₁ z (2 * δ) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) → D),
        Isometry k₁ ∧ Isometry k₂ ∧
          k₁ ∘ baseToExt1.{u} (by linarith) (by linarith) (by linarith) (by linarith)
            (by linarith) =
          k₂ ∘ baseToExt2.{u} (by linarith) (by linarith) (by linarith) (by linarith)
            (by linarith) :=
  not_exists_deltaHyperbolic_amalgam (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) hδz D hD

end CounterexampleSpaces

/-! ### Failure of `(AP)` and Non-Existence of Universal-Homogeneous $\delta$-Hyperbolic Spaces -/

section NonExistence

/-- For every real $\delta > 0$, there exists a rational number $q$ with $\delta < q < 2\delta$. -/
private lemma exists_rat_between_delta_two_delta {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ, δ < (q : ℝ) ∧ (q : ℝ) < 2 * δ :=
  exists_rat_btwn (by linarith : δ < 2 * δ)

/-- For every real $\delta > 0$, there exist finite Gromov $\delta$-hyperbolic metric spaces
`A, B₁, B₂` with rational distances (in any universe `u`) and isometries `i₁ : A → B₁`,
`i₂ : A → B₂` that cannot be amalgamated in any $\delta$-hyperbolic metric space `D` (in any
universe `v`). -/
theorem exists_nonAmalgamable_ratDist_deltaHyperbolic_span {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A B₁ B₂ : Bundled.{u} MetricSpace) (i₁ : A → B₁) (i₂ : A → B₂),
      A ∈ finiteRatDistDeltaHyperbolicClass.{u} δ ∧
      B₁ ∈ finiteRatDistDeltaHyperbolicClass.{u} δ ∧
      B₂ ∈ finiteRatDistDeltaHyperbolicClass.{u} δ ∧
      Isometry i₁ ∧ Isometry i₂ ∧
      ∀ (D : Type v) [MetricSpace D], Metric.IsDeltaHyperbolic D δ →
        ¬ ∃ (k₁ : B₁ → D) (k₂ : B₂ → D),
            Isometry k₁ ∧ Isometry k₂ ∧ k₁ ∘ i₁ = k₂ ∘ i₂ := by
  obtain ⟨q, hδq, hq2δ⟩ := exists_rat_between_delta_two_delta hδ
  have hq : 0 < (q : ℝ) := hδ.trans hδq
  have hq2 : (q : ℝ) ≤ 2 * (q : ℝ) := by linarith
  refine ⟨baseSpace.{u} q q q hq hq hq,
    ext1Space.{u} q q q q q hq hq2 hq2 hq2 hq,
    ext2Space.{u} q q q q q hq hq2 hq2 hq2 hq,
    baseToExt1.{u} hq hq2 hq2 hq2 hq,
    baseToExt2.{u} hq hq2 hq2 hq2 hq,
    ⟨inferInstanceAs (Finite (ULift.{u} (Fin 3))),
      hasRatDist_baseSpace hq hq hq,
      isDeltaHyperbolic_baseSpace hq hq hq hδ.le⟩,
    ⟨inferInstanceAs (Finite (ULift.{u} (Fin 4))),
      hasRatDist_ext1Space hq hq2 hq2 hq2 hq,
      isDeltaHyperbolic_ext1Space hq hq2δ.le hq2 hq2 hq2 hq⟩,
    ⟨inferInstanceAs (Finite (ULift.{u} (Fin 4))),
      hasRatDist_ext2Space hq hq2 hq2 hq2 hq,
      isDeltaHyperbolic_ext2Space hq hq2δ.le hq2 hq2 hq2 hq⟩,
    isometry_baseToExt1 hq hq2 hq2 hq2 hq,
    isometry_baseToExt2 hq hq2 hq2 hq2 hq,
    fun D _ hD ↦ not_exists_deltaHyperbolic_amalgam hq hq2 hq2 hq2 hq2 hq hδq hδq D hD⟩

/-- For every $\delta > 0$, the class of finite $\delta$-hyperbolic metric spaces with rational
distances fails the amalgamation property `(AP)`. -/
theorem not_hasMetricAP_finite_ratDist_deltaHyperbolic {δ : ℝ} (hδ : 0 < δ) :
    ¬ HasMetricAP (finiteRatDistDeltaHyperbolicClass.{u} δ) := by
  intro hap
  obtain ⟨A, B₁, B₂, i₁, i₂, hA, hB₁, hB₂, hi₁, hi₂, hno⟩ :=
    exists_nonAmalgamable_ratDist_deltaHyperbolic_span.{u, u} hδ
  obtain ⟨D, k₁, k₂, hD, hk₁, hk₂, hcomm⟩ := hap hA hB₁ hB₂ hi₁ hi₂
  exact hno D hD.2.2 ⟨k₁, k₂, hk₁, hk₂, hcomm⟩

/-- For every $\delta > 0$, the class of all finite $\delta$-hyperbolic metric spaces fails the
amalgamation property `(AP)`. -/
theorem not_hasMetricAP_finite_deltaHyperbolic {δ : ℝ} (hδ : 0 < δ) :
    ¬ HasMetricAP (finiteDeltaHyperbolicClass.{u} δ) := by
  intro hap
  obtain ⟨A, B₁, B₂, i₁, i₂, hA, hB₁, hB₂, hi₁, hi₂, hno⟩ :=
    exists_nonAmalgamable_ratDist_deltaHyperbolic_span.{u, u} hδ
  have hsub := finiteRatDistDeltaHyperbolicClass_subset.{u} δ
  obtain ⟨D, k₁, k₂, hD, hk₁, hk₂, hcomm⟩ := hap (hsub hA) (hsub hB₁) (hsub hB₂) hi₁ hi₂
  exact hno D hD.2 ⟨k₁, k₂, hk₁, hk₂, hcomm⟩

/-- For every $\delta > 0$, there does not exist a Gromov $\delta$-hyperbolic metric space `M`
(in any universe `u`) that is universal and homogeneous for the class of finite $\delta$-hyperbolic
metric spaces with rational distances. -/
theorem not_exists_universal_homogeneous_ratDist_deltaHyperbolic {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ (M : Type u) (_ : MetricSpace M),
        Metric.IsDeltaHyperbolic M δ ∧
        IsMetricUniversal M (finiteRatDistDeltaHyperbolicClass.{u} δ) ∧
        IsMetricHomogeneous M (finiteRatDistDeltaHyperbolicClass.{u} δ) := by
  rintro ⟨M, _, hM, huniv, hhom⟩
  obtain ⟨A, B₁, B₂, i₁, i₂, hA, hB₁, hB₂, hi₁, hi₂, hno⟩ :=
    exists_nonAmalgamable_ratDist_deltaHyperbolic_span.{u, u} hδ
  obtain ⟨k₁, k₂, hk₁, hk₂, hcomm⟩ :=
    exists_amalgam_in_ambient_of_universal_homogeneous
      (isMetricIsoClosed_finiteRatDistDeltaHyperbolicClass δ) huniv hhom hA hB₁ hB₂ hi₁ hi₂
  exact hno M hM ⟨k₁, k₂, hk₁, hk₂, hcomm⟩

/-- For every $\delta > 0$, there does not exist a Gromov $\delta$-hyperbolic metric space `M`
(in any universe `u`) that is universal and homogeneous for the class of finite $\delta$-hyperbolic
metric spaces. -/
theorem not_exists_universal_homogeneous_deltaHyperbolic {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ (M : Type u) (_ : MetricSpace M),
        Metric.IsDeltaHyperbolic M δ ∧
        IsMetricUniversal M (finiteDeltaHyperbolicClass.{u} δ) ∧
        IsMetricHomogeneous M (finiteDeltaHyperbolicClass.{u} δ) := by
  rintro ⟨M, _, hM, huniv, hhom⟩
  have hap : HasMetricAP (finiteDeltaHyperbolicClass.{u} δ) :=
    hasMetricAP_of_universal_homogeneous_finite
      (isMetricIsoClosed_finiteDeltaHyperbolicClass δ) huniv hhom
      (fun _ hX ↦ hX.1)
      (fun S hS ↦ ⟨S, subset_rfl, Set.finite_coe_iff.mpr hS, hM.subtype S⟩)
  exact not_hasMetricAP_finite_deltaHyperbolic hδ hap

end NonExistence

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The class of finite metric spaces admitting an isometry into `ℝ`. -/
def finiteRealEmbeddableClass : Set (Bundled.{0} MetricSpace) :=
  {X : Bundled.{0} MetricSpace | Finite X ∧ ∃ f : X → ℝ, Isometry f}

/-- Explicit equational unfolding of `finiteRealEmbeddableClass`. -/
lemma finiteRealEmbeddableClass_def :
    finiteRealEmbeddableClass =
      {X : Bundled.{0} MetricSpace | Finite X ∧ ∃ f : X → ℝ, Isometry f} :=
  rfl

@[simp, grind =]
lemma mem_finiteRealEmbeddableClass_iff {X : Bundled.{0} MetricSpace} :
    X ∈ finiteRealEmbeddableClass ↔ Finite X ∧ ∃ f : X → ℝ, Isometry f :=
  Iff.rfl

/-- `finiteRealEmbeddableClass` has `(HP)` (hence is closed under isometries). -/
lemma hasMetricHP_finiteRealEmbeddableClass : HasMetricHP finiteRealEmbeddableClass := by
  rintro A B ⟨hfin, g, hg⟩ ⟨f, hf⟩
  have := hfin
  exact ⟨Finite.of_injective f hf.injective, g ∘ f, hg.comp hf⟩

/-- `ℝ` is universal for `finiteRealEmbeddableClass`. -/
lemma isMetricUniversal_real_finiteRealEmbeddableClass :
    IsMetricUniversal ℝ finiteRealEmbeddableClass :=
  fun _ hA ↦ hA.2

/-- Every isometric equivalence between two subsets of `ℝ` extends to a global isometry of `ℝ`
(an affine map `x ↦ c ± x`). -/
lemma isMetricHomogeneous_real_finiteRealEmbeddableClass :
    IsMetricHomogeneous ℝ finiteRealEmbeddableClass := by
  intro S T _ _ φ
  by_cases hS : S.Nonempty
  · obtain ⟨a, ha⟩ := hS
    by_cases hother : ∃ b ∈ S, b ≠ a
    · obtain ⟨b, hb, hba⟩ := hother
      have hd : |(φ ⟨b, hb⟩).1 - (φ ⟨a, ha⟩).1| = |b - a| := by
        simpa only [Real.dist_eq, Subtype.dist_eq] using φ.dist_eq ⟨b, hb⟩ ⟨a, ha⟩
      rcases abs_eq_abs.mp hd with hpos | hneg
      · refine ⟨IsometryEquiv.addRight ((φ ⟨a, ha⟩).1 - a), fun ⟨x, hx⟩ ↦ ?_⟩
        have hxa : |(φ ⟨x, hx⟩).1 - (φ ⟨a, ha⟩).1| = |x - a| := by
          simpa only [Real.dist_eq, Subtype.dist_eq] using φ.dist_eq ⟨x, hx⟩ ⟨a, ha⟩
        have hxb : |(φ ⟨x, hx⟩).1 - (φ ⟨b, hb⟩).1| = |x - b| := by
          simpa only [Real.dist_eq, Subtype.dist_eq] using φ.dist_eq ⟨x, hx⟩ ⟨b, hb⟩
        simp only [IsometryEquiv.addRight_apply]
        rcases abs_eq_abs.mp hxa with h1 | h1
        · linarith
        · rcases abs_eq_abs.mp hxb with h2 | h2
          · linarith
          · exact False.elim (hba (by linarith))
      · refine ⟨(IsometryEquiv.neg ℝ).trans (IsometryEquiv.addRight ((φ ⟨a, ha⟩).1 + a)),
          fun ⟨x, hx⟩ ↦ ?_⟩
        have hxa : |(φ ⟨x, hx⟩).1 - (φ ⟨a, ha⟩).1| = |x - a| := by
          simpa only [Real.dist_eq, Subtype.dist_eq] using φ.dist_eq ⟨x, hx⟩ ⟨a, ha⟩
        have hxb : |(φ ⟨x, hx⟩).1 - (φ ⟨b, hb⟩).1| = |x - b| := by
          simpa only [Real.dist_eq, Subtype.dist_eq] using φ.dist_eq ⟨x, hx⟩ ⟨b, hb⟩
        simp only [IsometryEquiv.trans_apply, IsometryEquiv.neg_apply, IsometryEquiv.addRight_apply]
        rcases abs_eq_abs.mp hxa with h1 | h1
        · rcases abs_eq_abs.mp hxb with h2 | h2
          · exact False.elim (hba (by linarith))
          · linarith
        · linarith
    · push Not at hother
      refine ⟨IsometryEquiv.addRight ((φ ⟨a, ha⟩).1 - a), fun ⟨x, hx⟩ ↦ ?_⟩
      have hxa : x = a := hother x hx
      subst hxa
      simp
  · refine ⟨IsometryEquiv.refl ℝ, fun ⟨x, hx⟩ ↦ ?_⟩
    exact False.elim (hS ⟨x, hx⟩)

/-- Active non-vacuity witness for `hasMetricAP_of_universal_homogeneous_finite` on the nontrivial
$0$-hyperbolic space `ℝ`: `finiteRealEmbeddableClass` satisfies `(AP)` and `(JEP)`. -/
theorem hasMetricAP_finiteRealEmbeddableClass :
    HasMetricAP finiteRealEmbeddableClass :=
  hasMetricAP_of_universal_homogeneous_finite
    hasMetricHP_finiteRealEmbeddableClass.isMetricIsoClosed
    isMetricUniversal_real_finiteRealEmbeddableClass
    isMetricHomogeneous_real_finiteRealEmbeddableClass
    (fun _ hX ↦ hX.1)
    (fun S hS ↦ ⟨S, subset_rfl, Set.finite_coe_iff.mpr hS, Subtype.val, isometry_subtype_coe⟩)

/-- `finiteRealEmbeddableClass` satisfies the joint embedding property `(JEP)`. -/
theorem hasMetricJEP_finiteRealEmbeddableClass :
    HasMetricJEP finiteRealEmbeddableClass := by
  rintro B₁ B₂ ⟨hfin₁, f₁, hf₁⟩ ⟨hfin₂, f₂, hf₂⟩
  have := hfin₁
  have := hfin₂
  let U : Set ℝ := Set.range f₁ ∪ Set.range f₂
  have hUfin : U.Finite := (Set.finite_range f₁).union (Set.finite_range f₂)
  refine ⟨Bundled.of (c := MetricSpace) (↥U),
    fun x ↦ ⟨f₁ x, Or.inl ⟨x, rfl⟩⟩,
    fun x ↦ ⟨f₂ x, Or.inr ⟨x, rfl⟩⟩,
    ⟨Set.finite_coe_iff.mpr hUfin, Subtype.val, isometry_subtype_coe⟩,
    Isometry.of_dist_eq fun x y ↦ hf₁.dist_eq x y,
    Isometry.of_dist_eq fun x y ↦ hf₂.dist_eq x y⟩

/-- The rational line `ℚ` is a nontrivial witness to `HasRatDist`. -/
lemma hasRatDist_rat : HasRatDist ℚ :=
  fun x y ↦ ⟨|x - y|, by simp [Rat.dist_eq]⟩

/-- The real line `ℝ` does not have rational distances, witnessed by `dist 0 √2 = √2 ∉ ℚ`. -/
lemma not_hasRatDist_real : ¬ HasRatDist ℝ := by
  intro h
  obtain ⟨q, hq⟩ := h 0 (Real.sqrt 2)
  have hsq : (q : ℝ) = Real.sqrt 2 := by
    rw [← hq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact irrational_sqrt_two ⟨q, hsq⟩

/-- The closed interval `[0, 2] ⊆ ℝ` is a nontrivial metric space that is not homogeneous for
`finiteRealEmbeddableClass`, because `{0}` and `{1}` are isometric but no isometry of `[0, 2]`
sends `0` to `1`. -/
lemma not_isMetricHomogeneous_Icc_zero_two :
    ¬ IsMetricHomogeneous (↥(Set.Icc (0 : ℝ) 2)) finiteRealEmbeddableClass := by
  intro hhom
  let p0 : ↥(Set.Icc (0 : ℝ) 2) := ⟨0, by norm_num, by norm_num⟩
  let p1 : ↥(Set.Icc (0 : ℝ) 2) := ⟨1, by norm_num, by norm_num⟩
  let p2 : ↥(Set.Icc (0 : ℝ) 2) := ⟨2, by norm_num, by norm_num⟩
  let S : Set ↥(Set.Icc (0 : ℝ) 2) := {p0}
  let T : Set ↥(Set.Icc (0 : ℝ) 2) := {p1}
  have hS : Bundled.of (c := MetricSpace) (↥S) ∈ finiteRealEmbeddableClass :=
    ⟨Set.finite_coe_iff.mpr (Set.finite_singleton p0), fun x ↦ x.1.1,
      Isometry.of_dist_eq fun _ _ ↦ rfl⟩
  have hT : Bundled.of (c := MetricSpace) (↥T) ∈ finiteRealEmbeddableClass :=
    ⟨Set.finite_coe_iff.mpr (Set.finite_singleton p1), fun x ↦ x.1.1,
      Isometry.of_dist_eq fun _ _ ↦ rfl⟩
  let φ : (↥S) ≃ᵢ (↥T) :=
    { toFun := fun _ ↦ ⟨p1, rfl⟩
      invFun := fun _ ↦ ⟨p0, rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hx).symm
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hy).symm
      isometry_toFun := Isometry.of_dist_eq fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
        cases Set.mem_singleton_iff.mp hx
        cases Set.mem_singleton_iff.mp hy
        simp }
  obtain ⟨α, hα⟩ := hhom hS hT φ
  have hα0 : α p0 = p1 := hα ⟨p0, rfl⟩
  have hd : dist (α p0) (α p2) = 2 := by
    rw [α.dist_eq, Subtype.dist_eq, Real.dist_eq]
    norm_num [p0, p2]
  rw [hα0] at hd
  have hmem := (α p2).2
  have hle : dist p1 (α p2) ≤ 1 := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [hmem.1, hmem.2]
  linarith

end Witnesses

end Papers.arxiv_2502_14813
