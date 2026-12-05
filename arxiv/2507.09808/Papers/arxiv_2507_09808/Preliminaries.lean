module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Yu, Shane G. Henderson, Raghu Pasupathy,
   "Frank-Wolfe Recursions for the Emergency Response Problem on Measure Spaces",
   arXiv:2507.09808 (v1), https://arxiv.org/abs/2507.09808. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Sub
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Preliminaries on Measure Spaces, Influence Functions, and Euclidean Projection

Formalization of Section 3.1 (Definitions 1–5) and Appendix B (path derivative along convex
measure segments and general smooth functional upper bound) of Di Yu, Shane G. Henderson, and
Raghu Pasupathy, "Frank-Wolfe Recursions for the Emergency Response Problem on Measure Spaces"
(`arXiv:2507.09808v1`, `CC BY 4.0`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Plane2`, `fixedMassMeasures`, `scaledDirac`, `convexCombMeasure`, `measureConvexHull`:
  ambient Borel measures on `ℝ²` supported on `X` with fixed mass `b`, scaled Dirac masses,
  convex combinations, and finite convex hulls of measure sets.
- `ballSupport`, `ballSupport_eq_support`: open-ball measure support and equivalence with
  `MeasureTheory.Measure.support` for Borel measures supported on closed subsets.
- `HasDirectionalDeriv`, `vonMisesDeriv`, `influenceFunction`, `HasVonMisesDeriv`,
  `vonMisesDeriv_eq_inv_mul_integral_influenceFunction`: Gâteaux directional derivative,
  influence function, linear von Mises derivative, and influence representation.
- `tvDist`, `tvDiam`, `IsLSmooth`, `IsConvexOnMeasures`, `IsSmoothFunctional`,
  `smoothFunctional_le_of_isLSmooth`: total variation distance/diameter, `L`-smoothness,
  and the general quadratic upper bound under `tvDist`.
- `euclidProj`, `euclidProjPreimage`: Euclidean projection onto nonempty closed convex subsets of
  `ℝ²`, 1-Lipschitz continuity, measurability, and boundary landing outside `C`.

## Source correspondence

- Section 3.1 (Definitions 1–5): `fixedMassMeasures`, `ballSupport`,
  `influenceFunction`, `vonMisesDeriv`, `HasVonMisesDeriv`, `tvDist`, `IsLSmooth`, `euclidProj`,
  `euclidProjPreimage`.
- Appendix B: `hasDerivWithinAt_convexCombMeasure`,
  `abs_integral_sub_integral_le_tvDist`, `smoothFunctional_le_of_isLSmooth`.

## Formalization Notes

- For arbitrary `L`-smooth functionals under the single-set supremum distance `tvDist`, the
  quadratic upper bound holds with constant `L / b` (`smoothFunctional_le_of_isLSmooth`), whereas
  the concrete OHCA objective satisfies `IsSmoothFunctional` with `L / (2 * b)` directly; see
  `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2507_09808

/-! ### Section 3.1: Measure Spaces, Support, Influence Function, L-Smoothness, Projection -/

/-- The ambient two-dimensional Euclidean plane `ℝ²` equipped with its standard `L₂` norm and
inner product structure. -/
abbrev Plane2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The set `ℳ⁺(X, b)` of finite Borel measures on `ℝ²` supported on `X` (`μ Xᶜ = 0`) with
real total mass `μ.real univ = b`. -/
@[expose] def fixedMassMeasures (X : Set Plane2) (b : ℝ) : Set (Measure Plane2) :=
  {μ : Measure Plane2 | IsFiniteMeasure μ ∧ μ Xᶜ = 0 ∧ μ.real univ = b}

@[simp, grind =]
theorem mem_fixedMassMeasures_iff {X : Set Plane2} {b : ℝ} {μ : Measure Plane2} :
    μ ∈ fixedMassMeasures X b ↔ IsFiniteMeasure μ ∧ μ Xᶜ = 0 ∧ μ.real univ = b := Iff.rfl

theorem isFiniteMeasure_of_mem_fixedMassMeasures {X : Set Plane2} {b : ℝ} {μ : Measure Plane2}
    (hμ : μ ∈ fixedMassMeasures X b) : IsFiniteMeasure μ :=
  (mem_fixedMassMeasures_iff.mp hμ).1

theorem compl_eq_zero_of_mem_fixedMassMeasures {X : Set Plane2} {b : ℝ} {μ : Measure Plane2}
    (hμ : μ ∈ fixedMassMeasures X b) : μ Xᶜ = 0 :=
  (mem_fixedMassMeasures_iff.mp hμ).2.1

theorem real_univ_of_mem_fixedMassMeasures {X : Set Plane2} {b : ℝ} {μ : Measure Plane2}
    (hμ : μ ∈ fixedMassMeasures X b) : μ.real univ = b :=
  (mem_fixedMassMeasures_iff.mp hμ).2.2

/-- Characterization of `fixedMassMeasures X b` in terms of `ENNReal.ofReal b` when `0 ≤ b`. -/
theorem mem_fixedMassMeasures_iff_univ_eq {X : Set Plane2} {b : ℝ} (hb : 0 ≤ b)
    {μ : Measure Plane2} :
    μ ∈ fixedMassMeasures X b ↔ μ Xᶜ = 0 ∧ μ univ = ENNReal.ofReal b := by
  constructor
  · rintro ⟨_, hcompl, hreal⟩
    refine ⟨hcompl, ?_⟩
    rw [← hreal]
    exact (ofReal_measureReal (measure_ne_top μ univ)).symm
  · rintro ⟨hcompl, huniv⟩
    have hfin : IsFiniteMeasure μ := ⟨by rw [huniv]; exact ENNReal.ofReal_lt_top⟩
    refine ⟨hfin, hcompl, ?_⟩
    rw [Measure.real, huniv, ENNReal.toReal_ofReal hb]

/-- Equivalence between `fixedMassMeasures X 1` and probability measures on `ℝ²` supported
on `X`. -/
theorem mem_fixedMassMeasures_one_iff {X : Set Plane2} {μ : Measure Plane2} :
    μ ∈ fixedMassMeasures X 1 ↔ IsProbabilityMeasure μ ∧ μ Xᶜ = 0 := by
  rw [mem_fixedMassMeasures_iff_univ_eq zero_le_one, ENNReal.ofReal_one]
  exact ⟨fun ⟨hc, hu⟩ ↦ ⟨⟨hu⟩, hc⟩, fun ⟨hp, hc⟩ ↦ ⟨hc, hp.measure_univ⟩⟩

/-- If `μ ∈ fixedMassMeasures X b`, then `μ.real X = b`. -/
theorem measureReal_eq_of_mem_fixedMassMeasures {X : Set Plane2} {b : ℝ} {μ : Measure Plane2}
    (hμ : μ ∈ fixedMassMeasures X b) : μ.real X = b := by
  have : IsFiniteMeasure μ := hμ.1
  have huniv : μ Xᶜ = 0 := hμ.2.1
  have heq : μ X = μ univ := by
    have hmono := measure_mono (μ := μ) (subset_univ X)
    have hadd : μ univ ≤ μ X + μ Xᶜ := by
      calc μ univ = μ (X ∪ Xᶜ) := by rw [union_compl_self]
        _ ≤ μ X + μ Xᶜ := measure_union_le X Xᶜ
    rw [huniv, add_zero] at hadd
    exact le_antisymm hmono hadd
  rw [Measure.real, heq, ← Measure.real, hμ.2.2]

/-- Total mass in `fixedMassMeasures X b` forces `0 ≤ b`. -/
theorem nonneg_of_mem_fixedMassMeasures {X : Set Plane2} {b : ℝ} {μ : Measure Plane2}
    (hμ : μ ∈ fixedMassMeasures X b) : 0 ≤ b := by
  rw [← hμ.2.2]
  exact ENNReal.toReal_nonneg

/-- Scaled Dirac measure `b • δ_x` on `ℝ²`. -/
noncomputable def scaledDirac (b : ℝ) (x : Plane2) : Measure Plane2 :=
  ENNReal.ofReal b • Measure.dirac x

theorem scaledDirac_def (b : ℝ) (x : Plane2) :
    scaledDirac b x = ENNReal.ofReal b • Measure.dirac x := by rfl

@[simp]
theorem scaledDirac_apply (b : ℝ) (x : Plane2) (s : Set Plane2) :
    scaledDirac b x s = ENNReal.ofReal b * Measure.dirac x s := by
  simp [scaledDirac]

@[simp]
theorem scaledDirac_real_apply (b : ℝ) (hb : 0 ≤ b) (x : Plane2) (s : Set Plane2)
    [Decidable (x ∈ s)] :
    (scaledDirac b x).real s = if x ∈ s then b else 0 := by
  rw [Measure.real, scaledDirac_apply, Measure.dirac_apply]
  by_cases hxs : x ∈ s
  · simp [hxs, ENNReal.toReal_ofReal hb]
  · simp [hxs]

/-- The scaled Dirac measure `b • δ_x` lies in `fixedMassMeasures X b` when `0 ≤ b` and `x ∈ X`. -/
theorem scaledDirac_mem_fixedMassMeasures {X : Set Plane2} {b : ℝ} (hb : 0 ≤ b) {x : Plane2}
    (hx : x ∈ X) : scaledDirac b x ∈ fixedMassMeasures X b := by
  rw [mem_fixedMassMeasures_iff_univ_eq hb]
  refine ⟨?_, ?_⟩
  · simp [scaledDirac_apply, Measure.dirac_apply, notMem_compl_iff.mpr hx]
  · simp [scaledDirac_apply]

/-- Convex combination `(1 - t) • μ + t • ν` of Borel measures on `ℝ²`. -/
noncomputable def convexCombMeasure (t : ℝ) (μ ν : Measure Plane2) : Measure Plane2 :=
  ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν

theorem convexCombMeasure_def (t : ℝ) (μ ν : Measure Plane2) :
    convexCombMeasure t μ ν = ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν := by rfl

@[simp]
theorem convexCombMeasure_zero (μ ν : Measure Plane2) :
    convexCombMeasure 0 μ ν = μ := by
  simp [convexCombMeasure]

@[simp]
theorem convexCombMeasure_one (μ ν : Measure Plane2) :
    convexCombMeasure 1 μ ν = ν := by
  simp [convexCombMeasure]

@[simp]
theorem convexCombMeasure_self (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (μ : Measure Plane2) :
    convexCombMeasure t μ μ = μ := by
  simp only [convexCombMeasure, ← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1]
  simp

@[simp]
theorem convexCombMeasure_apply (t : ℝ) (μ ν : Measure Plane2) (s : Set Plane2) :
    convexCombMeasure t μ ν s = ENNReal.ofReal (1 - t) * μ s + ENNReal.ofReal t * ν s := by
  simp [convexCombMeasure]

theorem convexCombMeasure_real_apply {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {μ ν : Measure Plane2}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s : Set Plane2) :
    (convexCombMeasure t μ ν).real s = (1 - t) * μ.real s + t * ν.real s := by
  rw [Measure.real, convexCombMeasure_apply, ENNReal.toReal_add, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), ENNReal.toReal_ofReal ht.1]
  · rfl
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ s)
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν s)

/-- Convexity of `fixedMassMeasures X b` under `convexCombMeasure` for `t ∈ [0, 1]`. -/
theorem convexCombMeasure_mem_fixedMassMeasures {X : Set Plane2} {b : ℝ}
    {μ ν : Measure Plane2} (hμ : μ ∈ fixedMassMeasures X b) (hν : ν ∈ fixedMassMeasures X b)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    convexCombMeasure t μ ν ∈ fixedMassMeasures X b := by
  have : IsFiniteMeasure μ := hμ.1
  have : IsFiniteMeasure ν := hν.1
  refine ⟨?_, ?_, ?_⟩
  · constructor
    rw [convexCombMeasure_apply]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν univ)⟩
  · simp [convexCombMeasure_apply, hμ.2.1, hν.2.1]
  · rw [convexCombMeasure_real_apply ht, hμ.2.2, hν.2.2]
    ring

/-- Reparameterization of `(1 - s) • ((1 - u) • μ + u • ν) + s • ν` along the segment from `μ`
to `ν` when `u ∈ [0, 1]` and `s ∈ [0, 1]`. -/
theorem convexCombMeasure_convexCombMeasure_right {u s : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (μ ν : Measure Plane2) :
    convexCombMeasure s (convexCombMeasure u μ ν) ν =
      convexCombMeasure (u + s * (1 - u)) μ ν := by
  have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  ext A _
  simp only [convexCombMeasure_apply]
  have hcoef1 : ENNReal.ofReal (1 - s) * ENNReal.ofReal (1 - u) =
      ENNReal.ofReal (1 - (u + s * (1 - u))) := by
    rw [← ENNReal.ofReal_mul hs1]
    congr 1
    ring
  have hcoef2 : ENNReal.ofReal (1 - s) * ENNReal.ofReal u + ENNReal.ofReal s =
      ENNReal.ofReal (u + s * (1 - u)) := by
    rw [← ENNReal.ofReal_mul hs1, ← ENNReal.ofReal_add (mul_nonneg hs1 hu.1) hs.1]
    congr 1
    ring
  rw [mul_add, ← mul_assoc, ← mul_assoc, add_assoc, ← add_mul, hcoef1, hcoef2]

/-- Reparameterization of `(1 - s) • ((1 - u) • μ + u • ν) + s • μ` back toward `μ` when
`u ∈ [0, 1]` and `s ∈ [0, 1]`. -/
theorem convexCombMeasure_convexCombMeasure_left {u s : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (μ ν : Measure Plane2) :
    convexCombMeasure s (convexCombMeasure u μ ν) μ =
      convexCombMeasure ((1 - s) * u) μ ν := by
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  ext A _
  simp only [convexCombMeasure_apply]
  have hcoef1 : ENNReal.ofReal (1 - s) * ENNReal.ofReal (1 - u) + ENNReal.ofReal s =
      ENNReal.ofReal (1 - (1 - s) * u) := by
    rw [← ENNReal.ofReal_mul hs1, ← ENNReal.ofReal_add (mul_nonneg hs1 (sub_nonneg.mpr hu.2)) hs.1]
    congr 1
    ring
  have hcoef2 : ENNReal.ofReal (1 - s) * ENNReal.ofReal u = ENNReal.ofReal ((1 - s) * u) :=
    (ENNReal.ofReal_mul hs1).symm
  rw [mul_add, ← mul_assoc, ← mul_assoc, add_right_comm, ← add_mul, hcoef1, hcoef2]

/-- Bochner integral of a function integrable under both `μ` and `ν` with respect to
`convexCombMeasure t μ ν` for `t ∈ [0, 1]`. -/
theorem integral_convexCombMeasure {f : Plane2 → ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {μ ν : Measure Plane2} (hμ : Integrable f μ) (hν : Integrable f ν) :
    ∫ x, f x ∂(convexCombMeasure t μ ν) =
      (1 - t) * (∫ x, f x ∂μ) + t * (∫ x, f x ∂ν) := by
  have h1 : Integrable f (ENNReal.ofReal (1 - t) • μ) :=
    hμ.smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal t • ν) :=
    hν.smul_measure ENNReal.ofReal_ne_top
  rw [convexCombMeasure, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), ENNReal.toReal_ofReal ht.1]

/-- Finite convex hull of a set `S` of Borel measures on `ℝ²`, consisting of finite convex
combinations `∑ i, w i • ν i` with `0 ≤ w i`, `∑ i, w i = 1`, and `ν i ∈ S`. -/
@[expose] def measureConvexHull (S : Set (Measure Plane2)) : Set (Measure Plane2) :=
  {μ : Measure Plane2 | ∃ (n : ℕ) (w : Fin n → ℝ) (ν : Fin n → Measure Plane2),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, ν i ∈ S) ∧
      μ = ∑ i, ENNReal.ofReal (w i) • ν i}

@[simp]
theorem measureConvexHull_empty : measureConvexHull (∅ : Set (Measure Plane2)) = ∅ := by
  ext μ
  simp only [measureConvexHull, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro n w ν hw0 hsum hmem _
  rcases n with _ | n
  · simp at hsum
  · exact hmem ⟨0, Nat.succ_pos n⟩

theorem subset_measureConvexHull (S : Set (Measure Plane2)) : S ⊆ measureConvexHull S := by
  intro μ hμ
  refine ⟨1, fun _ ↦ 1, fun _ ↦ μ, fun _ ↦ zero_le_one, by simp, fun _ ↦ hμ, ?_⟩
  simp

theorem measureConvexHull_mono {S T : Set (Measure Plane2)} (hST : S ⊆ T) :
    measureConvexHull S ⊆ measureConvexHull T := by
  rintro μ ⟨n, w, ν, hw0, hsum, hmem, rfl⟩
  exact ⟨n, w, ν, hw0, hsum, fun i ↦ hST (hmem i), rfl⟩

/-- Any measure in `measureConvexHull S` stays in `fixedMassMeasures X b` when `S` does. -/
theorem mem_fixedMassMeasures_of_mem_measureConvexHull {X : Set Plane2} {b : ℝ}
    {S : Set (Measure Plane2)} (hS : S ⊆ fixedMassMeasures X b) {μ : Measure Plane2}
    (hμ : μ ∈ measureConvexHull S) : μ ∈ fixedMassMeasures X b := by
  rcases hμ with ⟨n, w, ν, hw0, hsum, hmem, rfl⟩
  have hfin : ∀ i, IsFiniteMeasure (ν i) := fun i ↦ (hS (hmem i)).1
  have hsum_apply : ∀ (s : Set Plane2),
      (∑ i : Fin n, ENNReal.ofReal (w i) • ν i) s = ∑ i : Fin n, ENNReal.ofReal (w i) * ν i s := by
    intro s
    have hcoe : ∀ (t : Finset (Fin n)),
        (∑ i ∈ t, ENNReal.ofReal (w i) • ν i) s = ∑ i ∈ t, ENNReal.ofReal (w i) * ν i s := by
      intro t
      induction t using Finset.induction with
      | empty => simp
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]; rfl
    exact hcoe Finset.univ
  have hfin_sum : IsFiniteMeasure (∑ i : Fin n, ENNReal.ofReal (w i) • ν i) := by
    constructor
    rw [hsum_apply]
    exact ENNReal.sum_lt_top.mpr fun i _ ↦
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (ν i) univ)
  refine ⟨hfin_sum, ?_, ?_⟩
  · rw [hsum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [(hS (hmem i)).2.1, mul_zero]
  · rw [Measure.real, hsum_apply]
    rw [ENNReal.toReal_sum (fun i _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (ν i) univ))]
    have hterm : ∀ i : Fin n, (ENNReal.ofReal (w i) * ν i univ).toReal = w i * b := by
      intro i
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw0 i), ← Measure.real, (hS (hmem i)).2.2]
    simp_rw [hterm, ← Finset.sum_mul, hsum, one_mul]

/-- Closedness of `measureConvexHull S` under `convexCombMeasure` for `t ∈ [0, 1]`. -/
theorem convexCombMeasure_mem_measureConvexHull {S : Set (Measure Plane2)}
    {μ ν : Measure Plane2} (hμ : μ ∈ measureConvexHull S) (hν : ν ∈ measureConvexHull S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    convexCombMeasure t μ ν ∈ measureConvexHull S := by
  rcases hμ with ⟨n, w₁, ν₁, hw₁, hs₁, hm₁, rfl⟩
  rcases hν with ⟨m, w₂, ν₂, hw₂, hs₂, hm₂, rfl⟩
  let w : Fin (n + m) → ℝ := Fin.addCases (fun i ↦ (1 - t) * w₁ i) (fun j ↦ t * w₂ j)
  let σ : Fin (n + m) → Measure Plane2 := Fin.addCases ν₁ ν₂
  refine ⟨n + m, w, σ, ?_, ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left j => simpa [w] using mul_nonneg (sub_nonneg.mpr ht.2) (hw₁ j)
    | right j => simpa [w] using mul_nonneg ht.1 (hw₂ j)
  · simp only [w, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum,
      hs₁, hs₂, mul_one]
    ring
  · intro i
    induction i using Fin.addCases with
    | left j => simpa [σ] using hm₁ j
    | right j => simpa [σ] using hm₂ j
  · rw [Fin.sum_univ_add]
    simp only [w, σ, Fin.addCases_left, Fin.addCases_right, convexCombMeasure]
    have hleft : ENNReal.ofReal (1 - t) • ∑ i : Fin n, ENNReal.ofReal (w₁ i) • ν₁ i =
        ∑ i : Fin n, ENNReal.ofReal ((1 - t) * w₁ i) • ν₁ i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← smul_assoc, smul_eq_mul, ← ENNReal.ofReal_mul (sub_nonneg.mpr ht.2)]
    have hright : ENNReal.ofReal t • ∑ j : Fin m, ENNReal.ofReal (w₂ j) • ν₂ j =
        ∑ j : Fin m, ENNReal.ofReal (t * w₂ j) • ν₂ j := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← smul_assoc, smul_eq_mul, ← ENNReal.ofReal_mul ht.1]
    rw [hleft, hright]

/-- Simplex parameterization of `measureConvexHull` generated by `f : Fin k → Measure Plane2`. -/
theorem mem_measureConvexHull_range_iff {k : ℕ} (f : Fin k → Measure Plane2)
    {μ : Measure Plane2} :
    μ ∈ measureConvexHull (Set.range f) ↔
      ∃ p : Fin k → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
        μ = ∑ i, ENNReal.ofReal (p i) • f i := by
  classical
  constructor
  · rintro ⟨n, w, ν, hw0, hsum, hmem, rfl⟩
    choose idx hidx using hmem
    let p : Fin k → ℝ := fun i ↦ ∑ j : Fin n with idx j = i, w j
    refine ⟨p, fun i ↦ Finset.sum_nonneg fun j _ ↦ hw0 j, ?_, ?_⟩
    · have hpart := Finset.sum_fiberwise (Finset.univ : Finset (Fin n)) idx w
      simpa [p] using hpart.trans hsum
    · have hrew : ∑ j : Fin n, ENNReal.ofReal (w j) • ν j =
          ∑ j : Fin n, ENNReal.ofReal (w j) • f (idx j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hidx j]
      rw [hrew]
      have hfib : ∑ j : Fin n, ENNReal.ofReal (w j) • f (idx j) =
          ∑ i : Fin k, ∑ j : Fin n with idx j = i, ENNReal.ofReal (w j) • f (idx j) :=
        (Finset.sum_fiberwise (Finset.univ : Finset (Fin n)) idx _).symm
      rw [hfib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hconst : ∑ j : Fin n with idx j = i, ENNReal.ofReal (w j) • f (idx j) =
          ∑ j : Fin n with idx j = i, ENNReal.ofReal (w j) • f i := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [(Finset.mem_filter.mp hj).2]
      rw [hconst, ← Finset.sum_smul]
      congr 1
      dsimp only [p]
      have hsum_ofReal : ∀ (s : Finset (Fin n)),
          ∑ j ∈ s, ENNReal.ofReal (w j) = ENNReal.ofReal (∑ j ∈ s, w j) := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ih,
            ENNReal.ofReal_add (hw0 a) (Finset.sum_nonneg fun j _ ↦ hw0 j)]
      exact hsum_ofReal (Finset.univ.filter fun j : Fin n ↦ idx j = i)
  · rintro ⟨p, hp0, hsum, rfl⟩
    exact ⟨k, p, f, hp0, hsum, fun i ↦ Set.mem_range_self i, rfl⟩

/-- The open-ball support `{x ∈ X | ∀ ε > 0, 0 < μ (Metric.ball x ε)}` of `μ` relative to `X`. -/
def ballSupport (X : Set Plane2) (μ : Measure Plane2) : Set Plane2 :=
  {x ∈ X | ∀ ε > 0, 0 < μ (Metric.ball x ε)}

@[simp]
theorem mem_ballSupport_iff {X : Set Plane2} {μ : Measure Plane2} {x : Plane2} :
    x ∈ ballSupport X μ ↔ x ∈ X ∧ ∀ ε > 0, 0 < μ (Metric.ball x ε) := Iff.rfl

/-- For a Borel measure on `ℝ²` with `μ Xᶜ = 0` and closed `X`, `ballSupport X μ` equals
Mathlib's `μ.support`. -/
theorem ballSupport_eq_support {X : Set Plane2} (hXcl : IsClosed X) {μ : Measure Plane2}
    (hcompl : μ Xᶜ = 0) : ballSupport X μ = μ.support := by
  ext x
  rw [mem_ballSupport_iff, Metric.nhds_basis_ball.mem_measureSupport]
  constructor
  · exact fun ⟨_, h⟩ ↦ h
  · intro h
    refine ⟨?_, h⟩
    by_contra hxX
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hXcl.isOpen_compl x hxX
    have hzero : μ (Metric.ball x ε) = 0 := measure_mono_null hball hcompl
    exact (h ε hε).ne' hzero

/-- A measure supported on closed `X` assigns full measure to `ballSupport X μ`. -/
theorem measure_compl_ballSupport_eq_zero {X : Set Plane2} (hXcl : IsClosed X)
    {μ : Measure Plane2} (hcompl : μ Xᶜ = 0) : μ (ballSupport X μ)ᶜ = 0 := by
  rw [ballSupport_eq_support hXcl hcompl]
  exact Measure.measure_compl_support

/-- Gâteaux directional derivative of `J : Measure Plane2 → ℝ` at `μ` toward `ν` along
`convexCombMeasure t μ ν` as `t → 0⁺`. -/
@[expose] def HasDirectionalDeriv (J : Measure Plane2 → ℝ) (μ ν : Measure Plane2) (d : ℝ) : Prop :=
  Tendsto (fun t : ℝ ↦ (J (convexCombMeasure t μ ν) - J μ) / t) (𝓝[>] 0) (𝓝 d)

/-- The von Mises directional derivative of `J` at `μ` in direction `ν - μ`, defined as the
limit along `𝓝[>] 0` of `t⁻¹ (J ((1 - t) μ + t ν) - J μ)`. -/
noncomputable def vonMisesDeriv (J : Measure Plane2 → ℝ) (μ ν : Measure Plane2) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ (J (convexCombMeasure t μ ν) - J μ) / t)

theorem HasDirectionalDeriv.vonMisesDeriv_eq {J : Measure Plane2 → ℝ} {μ ν : Measure Plane2}
    {d : ℝ} (h : HasDirectionalDeriv J μ ν d) : vonMisesDeriv J μ ν = d :=
  h.limUnder_eq

/-- The influence function `h_μ(x)` of `J` at `μ ∈ fixedMassMeasures X b`, defined as the
directional derivative toward the scaled Dirac measure `b • δ_x`. -/
noncomputable def influenceFunction (J : Measure Plane2 → ℝ) (b : ℝ) (μ : Measure Plane2)
    (x : Plane2) : ℝ :=
  vonMisesDeriv J μ (scaledDirac b x)

theorem influenceFunction_def (J : Measure Plane2 → ℝ) (b : ℝ) (μ : Measure Plane2)
    (x : Plane2) :
    influenceFunction J b μ x = vonMisesDeriv J μ (scaledDirac b x) := by rfl

/-- At `μ = b • δ_x`, the influence function evaluated at `x` vanishes identically. -/
@[simp]
theorem influenceFunction_scaledDirac_self (J : Measure Plane2 → ℝ) (b : ℝ) (x : Plane2) :
    influenceFunction J b (scaledDirac b x) x = 0 := by
  have hconst : (fun t : ℝ ↦ (J (convexCombMeasure t (scaledDirac b x) (scaledDirac b x)) -
      J (scaledDirac b x)) / t) =ᶠ[𝓝[>] 0] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [convexCombMeasure_self t ⟨ht.1.le, ht.2.le⟩, sub_self, zero_div]
  have hlim : HasDirectionalDeriv J (scaledDirac b x) (scaledDirac b x) 0 :=
    tendsto_const_nhds.congr' hconst.symm
  exact hlim.vonMisesDeriv_eq

/-- Linear von Mises differentiability of `J` on `fixedMassMeasures X b`: at every
`μ ∈ fixedMassMeasures X b`, there is a Borel-measurable kernel `φ` integrable under all
`ν ∈ fixedMassMeasures X b` representing `vonMisesDeriv J μ ν = ∫ φ dν - ∫ φ dμ`. -/
@[expose] def HasVonMisesDeriv (X : Set Plane2) (b : ℝ) (J : Measure Plane2 → ℝ) : Prop :=
  ∀ μ ∈ fixedMassMeasures X b, ∃ φ : Plane2 → ℝ,
    Measurable φ ∧ (∀ ν ∈ fixedMassMeasures X b, Integrable φ ν) ∧
      ∀ ν ∈ fixedMassMeasures X b,
        HasDirectionalDeriv J μ ν (∫ x, φ x ∂ν - ∫ x, φ x ∂μ)

/-- Representation of `influenceFunction` and `vonMisesDeriv` via a von Mises kernel `φ`. -/
theorem influenceFunction_eq_of_kernel {X : Set Plane2} {b : ℝ} (hb : 0 ≤ b)
    {J : Measure Plane2 → ℝ} {μ : Measure Plane2} {φ : Plane2 → ℝ}
    (hφ_meas : Measurable φ)
    (hdir : ∀ ν ∈ fixedMassMeasures X b,
      HasDirectionalDeriv J μ ν (∫ z, φ z ∂ν - ∫ z, φ z ∂μ))
    {x : Plane2} (hx : x ∈ X) :
    influenceFunction J b μ x = b * φ x - ∫ z, φ z ∂μ := by
  have hν := scaledDirac_mem_fixedMassMeasures hb hx
  have hd := (hdir (scaledDirac b x) hν).vonMisesDeriv_eq
  rw [influenceFunction, hd]
  have hdirac : ∫ z, φ z ∂(scaledDirac b x) = b * φ x := by
    rw [scaledDirac, integral_smul_measure, integral_dirac' φ x hφ_meas.stronglyMeasurable,
      smul_eq_mul, ENNReal.toReal_ofReal hb]
  rw [hdirac]

/-- Integral of `influenceFunction J b μ` against `μ` is `0`. -/
theorem integral_influenceFunction_self {X : Set Plane2} {b : ℝ} (hb : 0 ≤ b)
    {J : Measure Plane2 → ℝ} (hJ : HasVonMisesDeriv X b J)
    {μ : Measure Plane2} (hμ : μ ∈ fixedMassMeasures X b) :
    ∫ x, influenceFunction J b μ x ∂μ = 0 := by
  have : IsFiniteMeasure μ := hμ.1
  obtain ⟨φ, hφ_meas, hφ_int, hdir⟩ := hJ μ hμ
  have h_ae : ∀ᵐ x ∂μ, influenceFunction J b μ x = b * φ x - ∫ z, φ z ∂μ := by
    have hXae : ∀ᵐ x ∂μ, x ∈ X := ae_iff.mpr hμ.2.1
    filter_upwards [hXae] with x hx
    exact influenceFunction_eq_of_kernel hb hφ_meas hdir hx
  rw [integral_congr_ae h_ae]
  have hconst_int : Integrable (fun _ : Plane2 ↦ ∫ z, φ z ∂μ) μ := integrable_const _
  rw [integral_sub ((hφ_int μ hμ).const_mul b) hconst_int, integral_const_mul,
    integral_const, smul_eq_mul, hμ.2.2]
  ring

/-- Expression for `vonMisesDeriv J μ ν` in terms of `influenceFunction` (`J'_μ(ν - μ) =
b⁻¹ ∫ h_μ dν`, and also `b⁻¹ (∫ h_μ dν - ∫ h_μ dμ)`). -/
theorem vonMisesDeriv_eq_inv_mul_integral_influenceFunction {X : Set Plane2} {b : ℝ}
    (hb : 0 < b) {J : Measure Plane2 → ℝ} (hJ : HasVonMisesDeriv X b J)
    {μ ν : Measure Plane2} (hμ : μ ∈ fixedMassMeasures X b) (hν : ν ∈ fixedMassMeasures X b) :
    vonMisesDeriv J μ ν = b⁻¹ * ∫ x, influenceFunction J b μ x ∂ν := by
  have : IsFiniteMeasure μ := hμ.1
  have : IsFiniteMeasure ν := hν.1
  obtain ⟨φ, hφ_meas, hφ_int, hdir⟩ := hJ μ hμ
  have hd := (hdir ν hν).vonMisesDeriv_eq
  have h_ae : ∀ᵐ x ∂ν, influenceFunction J b μ x = b * φ x - ∫ z, φ z ∂μ := by
    have hXae : ∀ᵐ x ∂ν, x ∈ X := ae_iff.mpr hν.2.1
    filter_upwards [hXae] with x hx
    exact influenceFunction_eq_of_kernel hb.le hφ_meas hdir hx
  rw [hd, integral_congr_ae h_ae, integral_sub ((hφ_int ν hν).const_mul b) (integrable_const _),
    integral_const_mul, integral_const, smul_eq_mul, hν.2.2]
  have hbne : b ≠ 0 := hb.ne'
  field_simp

/-- Integrability of `influenceFunction J b μ` against any `ν ∈ fixedMassMeasures X b`. -/
theorem integrable_influenceFunction {X : Set Plane2} {b : ℝ} (hb : 0 ≤ b)
    {J : Measure Plane2 → ℝ} (hJ : HasVonMisesDeriv X b J)
    {μ ν : Measure Plane2} (hμ : μ ∈ fixedMassMeasures X b) (hν : ν ∈ fixedMassMeasures X b) :
    Integrable (influenceFunction J b μ) ν := by
  have : IsFiniteMeasure ν := hν.1
  obtain ⟨φ, hφ_meas, hφ_int, hdir⟩ := hJ μ hμ
  have h_ae : (fun x ↦ b * φ x - ∫ z, φ z ∂μ) =ᵐ[ν] influenceFunction J b μ := by
    have hXae : ∀ᵐ x ∂ν, x ∈ X := ae_iff.mpr hν.2.1
    filter_upwards [hXae] with x hx
    exact (influenceFunction_eq_of_kernel hb hφ_meas hdir hx).symm
  exact (((hφ_int ν hν).const_mul b).sub (integrable_const _)).congr h_ae

/-- Total variation distance `‖μ₁ - μ₂‖ := sup { |μ₁(A) - μ₂(A)| : A ∈ ℬ(X) }` on `ℝ²`. -/
noncomputable def tvDist (X : Set Plane2) (μ₁ μ₂ : Measure Plane2) : ℝ :=
  sSup ((fun A : Set Plane2 ↦ |μ₁.real A - μ₂.real A|) '' {A | MeasurableSet A ∧ A ⊆ X})

theorem tvDist_nonempty (X : Set Plane2) (μ₁ μ₂ : Measure Plane2) :
    ((fun A : Set Plane2 ↦ |μ₁.real A - μ₂.real A|) ''
      {A | MeasurableSet A ∧ A ⊆ X}).Nonempty :=
  ⟨0, ⟨∅, ⟨MeasurableSet.empty, empty_subset X⟩, by simp⟩⟩

theorem tvDist_bddAbove (X : Set Plane2) (μ₁ μ₂ : Measure Plane2)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    BddAbove ((fun A : Set Plane2 ↦ |μ₁.real A - μ₂.real A|) ''
      {A | MeasurableSet A ∧ A ⊆ X}) := by
  refine ⟨max (μ₁.real univ) (μ₂.real univ), ?_⟩
  rintro _ ⟨A, _, rfl⟩
  have h1 : 0 ≤ μ₁.real A := measureReal_nonneg
  have h2 : 0 ≤ μ₂.real A := measureReal_nonneg
  have h1u : μ₁.real A ≤ μ₁.real univ := measureReal_mono (subset_univ A)
  have h2u : μ₂.real A ≤ μ₂.real univ := measureReal_mono (subset_univ A)
  rw [abs_le]
  constructor
  · linarith [le_max_right (μ₁.real univ) (μ₂.real univ)]
  · linarith [le_max_left (μ₁.real univ) (μ₂.real univ)]

theorem tvDist_nonneg (X : Set Plane2) (μ₁ μ₂ : Measure Plane2)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    0 ≤ tvDist X μ₁ μ₂ := by
  have h0 : (0 : ℝ) ∈ (fun A : Set Plane2 ↦ |μ₁.real A - μ₂.real A|) ''
      {A | MeasurableSet A ∧ A ⊆ X} :=
    ⟨∅, ⟨MeasurableSet.empty, empty_subset X⟩, by simp⟩
  exact le_csSup (tvDist_bddAbove X μ₁ μ₂) h0

theorem abs_measureReal_sub_le_tvDist {X : Set Plane2} {μ₁ μ₂ : Measure Plane2}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {A : Set Plane2}
    (hAm : MeasurableSet A) (hAX : A ⊆ X) :
    |μ₁.real A - μ₂.real A| ≤ tvDist X μ₁ μ₂ :=
  le_csSup (tvDist_bddAbove X μ₁ μ₂) ⟨A, ⟨hAm, hAX⟩, rfl⟩

/-- When `μ₁` and `μ₂` are supported on `X` (`μᵢ Xᶜ = 0`), `|μ₁.real A - μ₂.real A| ≤ tvDist`
holds for every measurable subset `A` of `ℝ²` (even if `A` is not contained in `X`). -/
theorem abs_measureReal_sub_le_tvDist_of_compl_zero {X : Set Plane2} {μ₁ μ₂ : Measure Plane2}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (h₁ : μ₁ Xᶜ = 0) (h₂ : μ₂ Xᶜ = 0)
    {A : Set Plane2} (hAm : MeasurableSet A) :
    |μ₁.real A - μ₂.real A| ≤ tvDist X μ₁ μ₂ := by
  by_cases hX : MeasurableSet X
  · have hAX : μ₁.real A = μ₁.real (A ∩ X) := by
      rw [← measureReal_inter_add_sdiff (s := A) hX]
      have hdiff : μ₁.real (A \ X) = 0 := by
        rw [measureReal_def, measure_mono_null (s := A \ X) (t := Xᶜ) (fun _ hz ↦ hz.2) h₁,
          ENNReal.toReal_zero]
      linarith
    have hAX2 : μ₂.real A = μ₂.real (A ∩ X) := by
      rw [← measureReal_inter_add_sdiff (s := A) hX]
      have hdiff : μ₂.real (A \ X) = 0 := by
        rw [measureReal_def, measure_mono_null (s := A \ X) (t := Xᶜ) (fun _ hz ↦ hz.2) h₂,
          ENNReal.toReal_zero]
      linarith
    rw [hAX, hAX2]
    exact abs_measureReal_sub_le_tvDist (hAm.inter hX) inter_subset_right
  · let Y := toMeasurable (μ₁ + μ₂) Xᶜ
    have hYm : MeasurableSet Y := measurableSet_toMeasurable (μ₁ + μ₂) Xᶜ
    have hXY : Xᶜ ⊆ Y := subset_toMeasurable (μ₁ + μ₂) Xᶜ
    have hY0 : (μ₁ + μ₂) Y = 0 := by
      rw [measure_toMeasurable, add_apply, h₁, h₂, add_zero]
    have hY1 : μ₁ Y = 0 := by
      have := hY0
      simp only [add_apply, add_eq_zero] at this
      exact this.1
    have hY2 : μ₂ Y = 0 := by
      have := hY0
      simp only [add_apply, add_eq_zero] at this
      exact this.2
    have hYc_sub : Yᶜ ⊆ X := compl_subset_comm.mp hXY
    have h1eq : μ₁.real A = μ₁.real (A ∩ Yᶜ) := by
      rw [← measureReal_inter_add_sdiff (s := A) hYm.compl]
      have hd : A \ Yᶜ ⊆ Y := fun z hz ↦ by simpa using hz.2
      have hdiff : μ₁.real (A \ Yᶜ) = 0 :=
        measureReal_mono_null hd (by simp [Measure.real, hY1])
      linarith
    have h2eq : μ₂.real A = μ₂.real (A ∩ Yᶜ) := by
      rw [← measureReal_inter_add_sdiff (s := A) hYm.compl]
      have hd : A \ Yᶜ ⊆ Y := fun z hz ↦ by simpa using hz.2
      have hdiff : μ₂.real (A \ Yᶜ) = 0 :=
        measureReal_mono_null hd (by simp [Measure.real, hY2])
      linarith
    rw [h1eq, h2eq]
    exact abs_measureReal_sub_le_tvDist (hAm.inter hYm.compl) (inter_subset_right.trans hYc_sub)

theorem tvDist_comm (X : Set Plane2) (μ₁ μ₂ : Measure Plane2) :
    tvDist X μ₁ μ₂ = tvDist X μ₂ μ₁ := by
  simp only [tvDist, abs_sub_comm]

@[simp]
theorem tvDist_self (X : Set Plane2) (μ : Measure Plane2) :
    tvDist X μ μ = 0 := by
  simp only [tvDist]
  have him : (fun A : Set Plane2 ↦ |μ.real A - μ.real A|) ''
      {A | MeasurableSet A ∧ A ⊆ X} = {0} := by
    ext r
    simp only [mem_image, mem_ofPred_eq, sub_self, abs_zero, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨∅, ⟨MeasurableSet.empty, empty_subset X⟩, hr.symm⟩⟩
  rw [him, csSup_singleton]

theorem tvDist_le_of_mem_fixedMassMeasures {X : Set Plane2} {b : ℝ} {μ₁ μ₂ : Measure Plane2}
    (h₁ : μ₁ ∈ fixedMassMeasures X b) (h₂ : μ₂ ∈ fixedMassMeasures X b) :
    tvDist X μ₁ μ₂ ≤ b := by
  have : IsFiniteMeasure μ₁ := h₁.1
  have : IsFiniteMeasure μ₂ := h₂.1
  refine csSup_le (tvDist_nonempty X μ₁ μ₂) ?_
  rintro _ ⟨A, _, rfl⟩
  have hA1 : μ₁.real A ≤ b := h₁.2.2 ▸ measureReal_mono (subset_univ A)
  have hA2 : μ₂.real A ≤ b := h₂.2.2 ▸ measureReal_mono (subset_univ A)
  rw [abs_le]
  constructor <;> linarith [measureReal_nonneg (μ := μ₁) (s := A),
    measureReal_nonneg (μ := μ₂) (s := A)]

/-- Bridge between the single-set supremum total variation distance `tvDist X μ₁ μ₂` and Mathlib's
signed-measure total variation distance `MeasureTheory.tvDist μ₁ μ₂`: for equal-mass Borel measures
supported on `X` (`0 ≤ b`), `tvDist X μ₁ μ₂ = (1 / 2) * MeasureTheory.tvDist μ₁ μ₂`. -/
theorem tvDist_eq_half_measureTheory_tvDist {X : Set Plane2} {b : ℝ} (hb : 0 ≤ b)
    {μ₁ μ₂ : Measure Plane2} (h₁ : μ₁ ∈ fixedMassMeasures X b) (h₂ : μ₂ ∈ fixedMassMeasures X b) :
    tvDist X μ₁ μ₂ = (1 / 2 : ℝ) * MeasureTheory.tvDist μ₁ μ₂ := by
  have : IsFiniteMeasure μ₁ := h₁.1
  have : IsFiniteMeasure μ₂ := h₂.1
  have huniv1 : μ₁ univ = ENNReal.ofReal b := ((mem_fixedMassMeasures_iff_univ_eq hb).mp h₁).2
  have huniv2 : μ₂ univ = ENNReal.ofReal b := ((mem_fixedMassMeasures_iff_univ_eq hb).mp h₂).2
  have huniv : μ₁ univ = μ₂ univ := huniv1.trans huniv2.symm
  have hle : tvDist X μ₁ μ₂ ≤ (1 / 2 : ℝ) * MeasureTheory.tvDist μ₁ μ₂ := by
    refine csSup_le (tvDist_nonempty X μ₁ μ₂) ?_
    rintro _ ⟨A, ⟨hAm, -⟩, rfl⟩
    have h12 : μ₁.real A - μ₂.real A ≤ (1 / 2 : ℝ) * MeasureTheory.tvDist μ₁ μ₂ := by
      have he : μ₁ A - μ₂ A ≤ (1 / 2 : ℝ≥0∞) * MeasureTheory.etvDist μ₁ μ₂ := by
        rw [MeasureTheory.etvDist_eq_two_mul_iSup_sub huniv, ← mul_assoc]
        have hmul : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
          rw [one_div]; exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
        rw [hmul, one_mul]
        exact le_iSup₂ (f := fun (B : Set Plane2) (_ : MeasurableSet B) ↦ μ₁ B - μ₂ B) A hAm
      rcases le_or_gt (μ₁ A) (μ₂ A) with hleA | hgtA
      · have hleR : μ₁.real A ≤ μ₂.real A :=
          (ENNReal.toReal_le_toReal (measure_ne_top μ₁ A) (measure_ne_top μ₂ A)).mpr hleA
        linarith [MeasureTheory.tvDist_nonneg (μ := μ₁) (ν := μ₂)]
      · have hsub : μ₁.real A - μ₂.real A = (μ₁ A - μ₂ A).toReal := by
          rw [Measure.real, Measure.real,
            ENNReal.toReal_sub_of_le hgtA.le (measure_ne_top μ₁ A)]
        have hto : (μ₁ A - μ₂ A).toReal ≤
            ((1 / 2 : ℝ≥0∞) * MeasureTheory.etvDist μ₁ μ₂).toReal :=
          ENNReal.toReal_mono
            (ENNReal.mul_ne_top (by simp) (MeasureTheory.etvDist_ne_top μ₁ μ₂)) he
        rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
          ← MeasureTheory.tvDist] at hto
        exact hsub ▸ hto
    have h21 : μ₂.real A - μ₁.real A ≤ (1 / 2 : ℝ) * MeasureTheory.tvDist μ₁ μ₂ := by
      have he : μ₂ A - μ₁ A ≤ (1 / 2 : ℝ≥0∞) * MeasureTheory.etvDist μ₂ μ₁ := by
        rw [MeasureTheory.etvDist_eq_two_mul_iSup_sub huniv.symm, ← mul_assoc]
        have hmul : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
          rw [one_div]; exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
        rw [hmul, one_mul]
        exact le_iSup₂ (f := fun (B : Set Plane2) (_ : MeasurableSet B) ↦ μ₂ B - μ₁ B) A hAm
      rcases le_or_gt (μ₂ A) (μ₁ A) with hleA | hgtA
      · have hleR : μ₂.real A ≤ μ₁.real A :=
          (ENNReal.toReal_le_toReal (measure_ne_top μ₂ A) (measure_ne_top μ₁ A)).mpr hleA
        linarith [MeasureTheory.tvDist_nonneg (μ := μ₁) (ν := μ₂)]
      · have hsub : μ₂.real A - μ₁.real A = (μ₂ A - μ₁ A).toReal := by
          rw [Measure.real, Measure.real,
            ENNReal.toReal_sub_of_le hgtA.le (measure_ne_top μ₂ A)]
        have hto : (μ₂ A - μ₁ A).toReal ≤
            ((1 / 2 : ℝ≥0∞) * MeasureTheory.etvDist μ₂ μ₁).toReal :=
          ENNReal.toReal_mono
            (ENNReal.mul_ne_top (by simp) (MeasureTheory.etvDist_ne_top μ₂ μ₁)) he
        rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
          ← MeasureTheory.tvDist, MeasureTheory.tvDist_comm] at hto
        exact hsub ▸ hto
    exact abs_sub_le_iff.mpr ⟨h12, h21⟩
  have hge : MeasureTheory.tvDist μ₁ μ₂ ≤ 2 * tvDist X μ₁ μ₂ := by
    have hnn : 0 ≤ tvDist X μ₁ μ₂ := tvDist_nonneg X μ₁ μ₂
    have he2 : MeasureTheory.etvDist μ₁ μ₂ ≤ 2 * ENNReal.ofReal (tvDist X μ₁ μ₂) := by
      refine (MeasureTheory.etvDist_le_two_mul_iff huniv).mpr fun A hAm ↦ ?_
      have hsub := (abs_le.mp (abs_measureReal_sub_le_tvDist_of_compl_zero h₁.2.1 h₂.2.1 hAm)).2
      have hreal : μ₁.real A ≤ μ₂.real A + tvDist X μ₁ μ₂ := by linarith
      have hof : ENNReal.ofReal (μ₁.real A) ≤ ENNReal.ofReal (μ₂.real A + tvDist X μ₁ μ₂) :=
        ENNReal.ofReal_le_ofReal hreal
      rwa [ofReal_measureReal (measure_ne_top μ₁ A),
        ENNReal.ofReal_add measureReal_nonneg hnn,
        ofReal_measureReal (measure_ne_top μ₂ A)] at hof
    have he2' :
        ENNReal.ofReal (MeasureTheory.tvDist μ₁ μ₂) ≤ ENNReal.ofReal (2 * tvDist X μ₁ μ₂) := by
      rw [MeasureTheory.ofReal_tvDist μ₁ μ₂, ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_ofNat]
      exact he2
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two hnn)).mp he2'
  linarith

/-- Total variation along a segment: `tvDist X (convexCombMeasure t μ ν) μ = t * tvDist X μ ν`
for `t ∈ [0, 1]`. -/
theorem tvDist_convexCombMeasure_left {X : Set Plane2} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {μ ν : Measure Plane2} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist X (convexCombMeasure t μ ν) μ = t * tvDist X μ ν := by
  have : IsFiniteMeasure (convexCombMeasure t μ ν) := ⟨by
    rw [convexCombMeasure_apply]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν univ)⟩⟩
  have him : ∀ A : Set Plane2,
      |(convexCombMeasure t μ ν).real A - μ.real A| = t * |μ.real A - ν.real A| := by
    intro A
    rw [convexCombMeasure_real_apply ht]
    have heq : (1 - t) * μ.real A + t * ν.real A - μ.real A = -(t * (μ.real A - ν.real A)) := by
      ring
    rw [heq, abs_neg, abs_mul, abs_of_nonneg ht.1]
  simp only [tvDist]
  have hset : (fun A : Set Plane2 ↦ |(convexCombMeasure t μ ν).real A - μ.real A|) ''
      {A | MeasurableSet A ∧ A ⊆ X} =
      (fun r ↦ t * r) '' ((fun A : Set Plane2 ↦ |μ.real A - ν.real A|) ''
        {A | MeasurableSet A ∧ A ⊆ X}) := by
    ext y
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact ⟨|μ.real A - ν.real A|, ⟨A, hA, rfl⟩, (him A).symm⟩
    · rintro ⟨r, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨A, hA, him A⟩
  rw [hset]
  exact (Monotone.map_csSup_of_continuousAt (f := fun r : ℝ ↦ t * r)
    (continuous_const.mul continuous_id).continuousAt
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h ht.1)
    (tvDist_nonempty X μ ν) (tvDist_bddAbove X μ ν)).symm

/-- Total variation between `convexCombMeasure s μ ν` and `convexCombMeasure t μ ν` for
`s, t ∈ [0, 1]`. -/
theorem tvDist_convexCombMeasure_convexCombMeasure {X : Set Plane2} {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    {μ ν : Measure Plane2} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist X (convexCombMeasure s μ ν) (convexCombMeasure t μ ν) = |s - t| * tvDist X μ ν := by
  have : IsFiniteMeasure (convexCombMeasure s μ ν) := ⟨by
    rw [convexCombMeasure_apply]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν univ)⟩⟩
  have : IsFiniteMeasure (convexCombMeasure t μ ν) := ⟨by
    rw [convexCombMeasure_apply]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν univ)⟩⟩
  have him : ∀ A : Set Plane2,
      |(convexCombMeasure s μ ν).real A - (convexCombMeasure t μ ν).real A| =
        |s - t| * |μ.real A - ν.real A| := by
    intro A
    rw [convexCombMeasure_real_apply hs, convexCombMeasure_real_apply ht]
    have heq : ((1 - s) * μ.real A + s * ν.real A) - ((1 - t) * μ.real A + t * ν.real A) =
        -((s - t) * (μ.real A - ν.real A)) := by ring
    rw [heq, abs_neg, abs_mul]
  simp only [tvDist]
  have hset : (fun A : Set Plane2 ↦
        |(convexCombMeasure s μ ν).real A - (convexCombMeasure t μ ν).real A|) ''
      {A | MeasurableSet A ∧ A ⊆ X} =
      (fun r ↦ |s - t| * r) '' ((fun A : Set Plane2 ↦ |μ.real A - ν.real A|) ''
        {A | MeasurableSet A ∧ A ⊆ X}) := by
    ext y
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact ⟨|μ.real A - ν.real A|, ⟨A, hA, rfl⟩, (him A).symm⟩
    · rintro ⟨r, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨A, hA, him A⟩
  rw [hset]
  exact (Monotone.map_csSup_of_continuousAt (f := fun r : ℝ ↦ |s - t| * r)
    (continuous_const.mul continuous_id).continuousAt
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (abs_nonneg _))
    (tvDist_nonempty X μ ν) (tvDist_bddAbove X μ ν)).symm

/-- Total variation diameter `R := sup { ‖μ₁ - μ₂‖ : μ₁, μ₂ ∈ ℳ⁺(X, b) }`. -/
noncomputable def tvDiam (X : Set Plane2) (b : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ μ₁ ∈ fixedMassMeasures X b, ∃ μ₂ ∈ fixedMassMeasures X b,
    r = tvDist X μ₁ μ₂}

theorem tvDiam_le_self {X : Set Plane2} {b : ℝ} (hb : 0 ≤ b) :
    tvDiam X b ≤ b := by
  by_cases hne : ({r : ℝ | ∃ μ₁ ∈ fixedMassMeasures X b, ∃ μ₂ ∈ fixedMassMeasures X b,
      r = tvDist X μ₁ μ₂}).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨μ₁, h₁, μ₂, h₂, rfl⟩
    exact tvDist_le_of_mem_fixedMassMeasures h₁ h₂
  · rw [tvDiam, not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hb

theorem tvDist_le_tvDiam {X : Set Plane2} {b : ℝ} {μ₁ μ₂ : Measure Plane2}
    (h₁ : μ₁ ∈ fixedMassMeasures X b) (h₂ : μ₂ ∈ fixedMassMeasures X b) :
    tvDist X μ₁ μ₂ ≤ tvDiam X b := by
  refine le_csSup ?_ ⟨μ₁, h₁, μ₂, h₂, rfl⟩
  refine ⟨b, ?_⟩
  rintro _ ⟨ν₁, hn₁, ν₂, hn₂, rfl⟩
  exact tvDist_le_of_mem_fixedMassMeasures hn₁ hn₂

theorem tvDiam_nonneg {X : Set Plane2} {b : ℝ} (hX : X.Nonempty) (hb : 0 ≤ b) :
    0 ≤ tvDiam X b := by
  obtain ⟨x, hx⟩ := hX
  have hμ := scaledDirac_mem_fixedMassMeasures hb hx
  simpa only [tvDist_self] using tvDist_le_tvDiam hμ hμ

/-- When `X` contains at least two distinct points and `0 ≤ b`, `tvDiam X b = b`. -/
theorem tvDiam_eq_of_nontrivial {X : Set Plane2} {b : ℝ} (hb : 0 ≤ b)
    {x y : Plane2} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) :
    tvDiam X b = b := by
  refine le_antisymm (tvDiam_le_self hb) ?_
  have hμ₁ := scaledDirac_mem_fixedMassMeasures hb hx
  have hμ₂ := scaledDirac_mem_fixedMassMeasures hb hy
  have : IsFiniteMeasure (scaledDirac b x) := hμ₁.1
  have : IsFiniteMeasure (scaledDirac b y) := hμ₂.1
  have hsub : {x} ⊆ X := singleton_subset_iff.mpr hx
  have htv : b ≤ tvDist X (scaledDirac b x) (scaledDirac b y) := by
    have hle := abs_measureReal_sub_le_tvDist (μ₁ := scaledDirac b x) (μ₂ := scaledDirac b y)
      (measurableSet_singleton x) hsub
    have h1 : (scaledDirac b x).real {x} = b := by
      rw [scaledDirac_real_apply b hb]
      simp
    have h2 : (scaledDirac b y).real {x} = 0 := by
      rw [scaledDirac_real_apply b hb]
      simp [hxy.symm]
    rw [h1, h2, sub_zero, abs_of_nonneg hb] at hle
    exact hle
  exact htv.trans (tvDist_le_tvDiam hμ₁ hμ₂)

/-- On any subset `X ⊆ ℝ²` with `0 ≤ b` and `0 < tvDiam X b`, `X` has at least two distinct
points and `tvDiam X b = b`. -/
theorem tvDiam_eq_of_pos {X : Set Plane2} {b : ℝ} (hb : 0 ≤ b) (hR : 0 < tvDiam X b) :
    tvDiam X b = b := by
  by_contra hne
  have hnt : ∃ x ∈ X, ∃ y ∈ X, x ≠ y := by
    by_contra hsing
    push Not at hsing
    have hle : tvDiam X b ≤ 0 := by
      by_cases hem : ({r : ℝ | ∃ μ₁ ∈ fixedMassMeasures X b, ∃ μ₂ ∈ fixedMassMeasures X b,
          r = tvDist X μ₁ μ₂}).Nonempty
      · refine csSup_le hem ?_
        rintro _ ⟨μ₁, h₁, μ₂, h₂, rfl⟩
        have : IsFiniteMeasure μ₁ := h₁.1
        have : IsFiniteMeasure μ₂ := h₂.1
        have heq : μ₁ = μ₂ := by
          ext A hAm
          by_cases hAX : (A ∩ X).Nonempty
          · obtain ⟨x, hxA, hx⟩ := hAX
            have hXeq : X = {x} := by
              ext z
              exact ⟨fun hz ↦ hsing z hz x hx, fun hz ↦ by
                rw [mem_singleton_iff] at hz; rwa [hz]⟩
            have hA_sub : ∀ (μ : Measure Plane2), μ ∈ fixedMassMeasures X b → μ A = μ univ := by
              intro μ hμ
              have hcompl : μ {x}ᶜ = 0 := hXeq ▸ hμ.2.1
              have hdiff : μ (A \ {x}) = 0 :=
                measure_mono_null (fun z hz ↦ hz.2) hcompl
              have hun : μ A ≤ μ {x} := by
                calc μ A = μ ((A ∩ {x}) ∪ (A \ {x})) := by rw [inter_union_sdiff]
                  _ ≤ μ (A ∩ {x}) + μ (A \ {x}) := measure_union_le _ _
                  _ = μ (A ∩ {x}) := by rw [hdiff, add_zero]
                  _ ≤ μ {x} := measure_mono inter_subset_right
              have hAx : μ {x} ≤ μ A := measure_mono (singleton_subset_iff.mpr hxA)
              have hu : μ univ ≤ μ {x} := by
                calc μ univ = μ ({x} ∪ {x}ᶜ) := by rw [union_compl_self]
                  _ ≤ μ {x} + μ {x}ᶜ := measure_union_le _ _
                  _ = μ {x} := by rw [hcompl, add_zero]
              have hAeq : μ A = μ {x} := le_antisymm hun hAx
              have hueq : μ univ = μ {x} := le_antisymm hu (measure_mono (subset_univ _))
              exact hAeq.trans hueq.symm
            rw [hA_sub μ₁ h₁, hA_sub μ₂ h₂]
            exact (measureReal_eq_measureReal_iff (measure_ne_top μ₁ univ)
              (measure_ne_top μ₂ univ)).mp (by rw [h₁.2.2, h₂.2.2])
          · rw [not_nonempty_iff_eq_empty] at hAX
            have hAXc : A ⊆ Xᶜ := subset_compl_iff_disjoint_right.mpr
              (disjoint_iff_inter_eq_empty.mpr hAX)
            rw [measure_mono_null hAXc h₁.2.1, measure_mono_null hAXc h₂.2.1]
        rw [heq, tvDist_self]
      · rw [tvDiam, not_nonempty_iff_eq_empty.mp hem, Real.sSup_empty]
    linarith
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  exact hne (tvDiam_eq_of_nontrivial hb hx hy hxy)

/-- Pointwise `L`-smoothness of `J`: `0 ≤ L`, `J` has linear von Mises derivative on
`fixedMassMeasures X b`, and `|h_{μ₁}(x) - h_{μ₂}(x)| ≤ L ‖μ₁ - μ₂‖` for all `x ∈ X` and
`μ₁, μ₂ ∈ fixedMassMeasures X b`. -/
@[expose] def IsLSmooth (X : Set Plane2) (b L : ℝ) (J : Measure Plane2 → ℝ) : Prop :=
  0 ≤ L ∧ HasVonMisesDeriv X b J ∧
    ∀ μ₁ ∈ fixedMassMeasures X b, ∀ μ₂ ∈ fixedMassMeasures X b, ∀ x ∈ X,
      |influenceFunction J b μ₁ x - influenceFunction J b μ₂ x| ≤ L * tvDist X μ₁ μ₂

/-- Equivalence between pointwise `IsLSmooth` and the `sSup` formulation when `X` is nonempty and
the influence difference is bounded above on `X`. -/
theorem isLSmooth_iff_sSup {X : Set Plane2} (hX : X.Nonempty) {b L : ℝ}
    {J : Measure Plane2 → ℝ}
    (hbdd : ∀ μ₁ ∈ fixedMassMeasures X b, ∀ μ₂ ∈ fixedMassMeasures X b,
      BddAbove ((fun x ↦ |influenceFunction J b μ₁ x - influenceFunction J b μ₂ x|) '' X)) :
    IsLSmooth X b L J ↔ 0 ≤ L ∧ HasVonMisesDeriv X b J ∧
      ∀ μ₁ ∈ fixedMassMeasures X b, ∀ μ₂ ∈ fixedMassMeasures X b,
        sSup ((fun x ↦ |influenceFunction J b μ₁ x - influenceFunction J b μ₂ x|) '' X) ≤
          L * tvDist X μ₁ μ₂ := by
  constructor
  · rintro ⟨hL, hvm, hpt⟩
    refine ⟨hL, hvm, fun μ₁ h₁ μ₂ h₂ ↦ csSup_le (hX.image _) ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hpt μ₁ h₁ μ₂ h₂ x hx
  · rintro ⟨hL, hvm, hsup⟩
    refine ⟨hL, hvm, fun μ₁ h₁ μ₂ h₂ x hx ↦ ?_⟩
    exact (le_csSup (hbdd μ₁ h₁ μ₂ h₂) ⟨x, hx, rfl⟩).trans (hsup μ₁ h₁ μ₂ h₂)

/-- Convexity of a functional `J : Measure Plane2 → ℝ` on `fixedMassMeasures X b`. -/
@[expose] def IsConvexOnMeasures (X : Set Plane2) (b : ℝ) (J : Measure Plane2 → ℝ) : Prop :=
  ∀ μ₁ ∈ fixedMassMeasures X b, ∀ μ₂ ∈ fixedMassMeasures X b, ∀ t ∈ Icc (0 : ℝ) 1,
    J (convexCombMeasure t μ₁ μ₂) ≤ (1 - t) * J μ₁ + t * J μ₂

/-- Quadratic upper bound property along von Mises linearizations:
`J ν - J μ - vonMisesDeriv J μ ν ≤ (L / (2 * b)) * (tvDist X μ ν) ^ 2`.
This holds for the OHCA objective with `L = 2 * b + 1`, whereas arbitrary `L`-smooth functionals
under the `sup_A` normalization of `tvDist` satisfy `(L / b) * (tvDist X μ ν) ^ 2`. -/
@[expose] def IsSmoothFunctional (X : Set Plane2) (b L : ℝ) (J : Measure Plane2 → ℝ) : Prop :=
  ∀ μ ∈ fixedMassMeasures X b, ∀ ν ∈ fixedMassMeasures X b,
    J ν - J μ - vonMisesDeriv J μ ν ≤ (L / (2 * b)) * (tvDist X μ ν) ^ 2

/-! #### Path Derivative along Convex Measure Segments and General Smoothness Bound -/

/-- Along any segment `u ↦ convexCombMeasure u μ ν` (`u ∈ [0, 1]`), a functional with linear
von Mises derivative has within-`[0, 1]` derivative
`b⁻¹ * (∫ h_{μ_u} ∂ν - ∫ h_{μ_u} ∂μ)` at every `u ∈ [0, 1]`. -/
theorem hasDerivWithinAt_convexCombMeasure {X : Set Plane2} {b : ℝ} (hb : 0 < b)
    {J : Measure Plane2 → ℝ} (hJ : HasVonMisesDeriv X b J)
    {μ ν : Measure Plane2} (hμ : μ ∈ fixedMassMeasures X b) (hν : ν ∈ fixedMassMeasures X b)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t : ℝ ↦ J (convexCombMeasure t μ ν))
      (b⁻¹ * (∫ x, influenceFunction J b (convexCombMeasure u μ ν) x ∂ν -
        ∫ x, influenceFunction J b (convexCombMeasure u μ ν) x ∂μ))
      (Icc (0 : ℝ) 1) u := by
  let μu := convexCombMeasure u μ ν
  have hμu : μu ∈ fixedMassMeasures X b := convexCombMeasure_mem_fixedMassMeasures hμ hν hu
  let derivVal : ℝ := b⁻¹ * (∫ x, influenceFunction J b μu x ∂ν -
    ∫ x, influenceFunction J b μu x ∂μ)
  have hint_μ : Integrable (influenceFunction J b μu) μ :=
    integrable_influenceFunction hb.le hJ hμu hμ
  have hint_ν : Integrable (influenceFunction J b μu) ν :=
    integrable_influenceFunction hb.le hJ hμu hν
  have hself : ∫ x, influenceFunction J b μu x ∂μu = 0 :=
    integral_influenceFunction_self hb.le hJ hμu
  have hconv_int : (1 - u) * (∫ x, influenceFunction J b μu x ∂μ) +
      u * (∫ x, influenceFunction J b μu x ∂ν) = 0 := by
    rw [← integral_convexCombMeasure hu hint_μ hint_ν]
    exact hself
  have hright_val : (1 - u) * derivVal = vonMisesDeriv J μu ν := by
    rw [vonMisesDeriv_eq_inv_mul_integral_influenceFunction hb hJ hμu hν]
    dsimp only [derivVal]
    have hmul : (1 - u) * (∫ x, influenceFunction J b μu x ∂ν -
        ∫ x, influenceFunction J b μu x ∂μ) = ∫ x, influenceFunction J b μu x ∂ν := by
      linarith
    rw [← mul_assoc, mul_comm (1 - u) b⁻¹, mul_assoc, hmul]
  have hleft_val : -(u * derivVal) = vonMisesDeriv J μu μ := by
    rw [vonMisesDeriv_eq_inv_mul_integral_influenceFunction hb hJ hμu hμ]
    dsimp only [derivVal]
    have hmul : -(u * (∫ x, influenceFunction J b μu x ∂ν -
        ∫ x, influenceFunction J b μu x ∂μ)) = ∫ x, influenceFunction J b μu x ∂μ := by
      linarith
    calc -(u * (b⁻¹ * (∫ x, influenceFunction J b μu x ∂ν -
          ∫ x, influenceFunction J b μu x ∂μ)))
        = b⁻¹ * (-(u * (∫ x, influenceFunction J b μu x ∂ν -
          ∫ x, influenceFunction J b μu x ∂μ))) := by ring
      _ = b⁻¹ * ∫ x, influenceFunction J b μu x ∂μ := by rw [hmul]
  have hright : HasDerivWithinAt (fun t : ℝ ↦ J (convexCombMeasure t μ ν)) derivVal
      (Icc u 1) u := by
    by_cases hu1 : u = 1
    · subst hu1
      rw [Icc_self, hasDerivWithinAt_iff_tendsto_slope]
      simp
    · have hu_lt : u < 1 := lt_of_le_of_ne hu.2 hu1
      have h1mu : 0 < 1 - u := sub_pos.mpr hu_lt
      rw [hasDerivWithinAt_iff_tendsto_slope]
      obtain ⟨φ, _hφ_meas, _hφ_int, hdir⟩ := hJ μu hμu
      have hdir_ν := hdir ν hν
      have hquot : Tendsto
          (slope (fun t : ℝ ↦ J (convexCombMeasure t μ ν)) u)
          (𝓝[>] u) (𝓝 derivVal) := by
        have hmap : Tendsto (fun t : ℝ ↦ (t - u) / (1 - u)) (𝓝[>] u) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hlim : Tendsto (fun t : ℝ ↦ (t - u) / (1 - u)) (𝓝 u)
                (𝓝 ((u - u) / (1 - u))) :=
              ((continuous_id.sub continuous_const).div_const (1 - u)).tendsto u
            simpa using hlim.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht
            exact div_pos (sub_pos.mpr ht) h1mu
        have hcomp := (hdir_ν.comp hmap).const_mul (1 - u)⁻¹
        have hlim_eq : (1 - u)⁻¹ * (∫ x, φ x ∂ν - ∫ x, φ x ∂μu) = derivVal := by
          rw [← hdir_ν.vonMisesDeriv_eq, ← hright_val]
          field_simp [h1mu.ne']
        rw [hlim_eq] at hcomp
        refine hcomp.congr' ?_
        filter_upwards [Ioc_mem_nhdsGT hu_lt] with t ht
        have hs0 : 0 ≤ (t - u) / (1 - u) := div_nonneg (sub_nonneg.mpr ht.1.le) h1mu.le
        have hs1 : (t - u) / (1 - u) ≤ 1 := (div_le_one h1mu).mpr (by linarith [ht.2])
        have hcomb : convexCombMeasure ((t - u) / (1 - u)) μu ν = convexCombMeasure t μ ν := by
          rw [convexCombMeasure_convexCombMeasure_right hu ⟨hs0, hs1⟩]
          congr 1
          field_simp [h1mu.ne']
          ring
        change (1 - u)⁻¹ * ((J (convexCombMeasure ((t - u) / (1 - u)) μu ν) - J μu) /
            ((t - u) / (1 - u))) =
          (t - u)⁻¹ * (J (convexCombMeasure t μ ν) - J (convexCombMeasure u μ ν))
        rw [hcomb]
        change (1 - u)⁻¹ * ((J (convexCombMeasure t μ ν) - J (convexCombMeasure u μ ν)) /
            ((t - u) / (1 - u))) =
          (t - u)⁻¹ * (J (convexCombMeasure t μ ν) - J (convexCombMeasure u μ ν))
        field_simp [h1mu.ne', (sub_pos.mpr ht.1).ne']
      exact hquot.mono_left (nhdsWithin_mono u fun t ht ↦ lt_of_le_of_ne ht.1.1 (Ne.symm ht.2))
  have hleft : HasDerivWithinAt (fun t : ℝ ↦ J (convexCombMeasure t μ ν)) derivVal
      (Icc 0 u) u := by
    by_cases hu0 : u = 0
    · subst hu0
      rw [Icc_self, hasDerivWithinAt_iff_tendsto_slope]
      simp
    · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      rw [hasDerivWithinAt_iff_tendsto_slope]
      obtain ⟨φ, _hφ_meas, _hφ_int, hdir⟩ := hJ μu hμu
      have hdir_μ := hdir μ hμ
      have hquot : Tendsto
          (slope (fun t : ℝ ↦ J (convexCombMeasure t μ ν)) u)
          (𝓝[<] u) (𝓝 derivVal) := by
        have hmap : Tendsto (fun t : ℝ ↦ (u - t) / u) (𝓝[<] u) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hlim : Tendsto (fun t : ℝ ↦ (u - t) / u) (𝓝 u) (𝓝 ((u - u) / u)) :=
              ((continuous_const.sub continuous_id).div_const u).tendsto u
            simpa using hlim.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht
            exact div_pos (sub_pos.mpr ht) hu_pos
        have hcomp := (hdir_μ.comp hmap).const_mul (-u⁻¹)
        have hlim_eq : (-u⁻¹) * (∫ x, φ x ∂μ - ∫ x, φ x ∂μu) = derivVal := by
          rw [← hdir_μ.vonMisesDeriv_eq, ← hleft_val]
          field_simp [hu_pos.ne']
        rw [hlim_eq] at hcomp
        refine hcomp.congr' ?_
        filter_upwards [Ico_mem_nhdsLT hu_pos] with t ht
        have hs0 : 0 ≤ (u - t) / u := div_nonneg (sub_nonneg.mpr ht.2.le) hu_pos.le
        have hs1 : (u - t) / u ≤ 1 := (div_le_one hu_pos).mpr (by linarith [ht.1])
        have hcomb : convexCombMeasure ((u - t) / u) μu μ = convexCombMeasure t μ ν := by
          rw [convexCombMeasure_convexCombMeasure_left hu ⟨hs0, hs1⟩]
          congr 1
          field_simp [hu_pos.ne']
          ring
        change -u⁻¹ * ((J (convexCombMeasure ((u - t) / u) μu μ) - J μu) /
            ((u - t) / u)) =
          (t - u)⁻¹ * (J (convexCombMeasure t μ ν) - J (convexCombMeasure u μ ν))
        rw [hcomb]
        change -u⁻¹ * ((J (convexCombMeasure t μ ν) - J (convexCombMeasure u μ ν)) /
            ((u - t) / u)) =
          (t - u)⁻¹ * (J (convexCombMeasure t μ ν) - J (convexCombMeasure u μ ν))
        have htu : t - u ≠ 0 := sub_ne_zero.mpr ht.2.ne
        have hut : u - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
        field_simp [hu_pos.ne', htu, hut]
        have hneg : u - t = -(t - u) := by ring
        rw [hneg]
        ring
      exact hquot.mono_left (nhdsWithin_mono u fun t ht ↦ lt_of_le_of_ne ht.1.2 ht.2)
  have hunion : Icc (0 : ℝ) 1 = Icc 0 u ∪ Icc u 1 := (Icc_union_Icc_eq_Icc hu.1 hu.2).symm
  rw [hunion]
  exact hleft.union hright

/-- Using Hahn decomposition, `|∫ f dν - ∫ f dμ| ≤ (M - m) * tvDist X μ ν` whenever
`m ≤ f x ≤ M` for all `x ∈ X` and `μ, ν ∈ fixedMassMeasures X b`. -/
theorem abs_integral_sub_integral_le_tvDist {X : Set Plane2} {b : ℝ}
    {μ ν : Measure Plane2} (hμ : μ ∈ fixedMassMeasures X b) (hν : ν ∈ fixedMassMeasures X b)
    {f : Plane2 → ℝ} (hf_int_μ : Integrable f μ) (hf_int_ν : Integrable f ν)
    {m M : ℝ} (hbd : ∀ x ∈ X, m ≤ f x ∧ f x ≤ M) :
    |∫ x, f x ∂ν - ∫ x, f x ∂μ| ≤ (M - m) * tvDist X μ ν := by
  by_cases hXne : X.Nonempty
  · have : IsFiniteMeasure μ := hμ.1
    have : IsFiniteMeasure ν := hν.1
    obtain ⟨P, hPm, hP_ge, hP_le⟩ := hahn_decomposition ν μ
    let c : ℝ := (m + M) / 2
    have hshift_μ : ∫ x, (f x - c) ∂μ = ∫ x, f x ∂μ - c * b := by
      rw [integral_sub hf_int_μ (integrable_const c), integral_const, smul_eq_mul, hμ.2.2]
      ring
    have hshift_ν : ∫ x, (f x - c) ∂ν = ∫ x, f x ∂ν - c * b := by
      rw [integral_sub hf_int_ν (integrable_const c), integral_const, smul_eq_mul, hν.2.2]
      ring
    have hsub_eq : ∫ x, f x ∂ν - ∫ x, f x ∂μ = ∫ x, (f x - c) ∂ν - ∫ x, (f x - c) ∂μ := by
      rw [hshift_μ, hshift_ν]
      ring
    rw [hsub_eq]
    have hf_μ : Integrable (fun x ↦ f x - c) μ := hf_int_μ.sub (integrable_const c)
    have hf_ν : Integrable (fun x ↦ f x - c) ν := hf_int_ν.sub (integrable_const c)
    have hsplit_ν : ∫ x, (f x - c) ∂ν =
        (∫ x in P, (f x - c) ∂ν) + (∫ x in Pᶜ, (f x - c) ∂ν) := by
      rw [← integral_add_compl hPm hf_ν]
    have hsplit_μ : ∫ x, (f x - c) ∂μ =
        (∫ x in P, (f x - c) ∂μ) + (∫ x in Pᶜ, (f x - c) ∂μ) := by
      rw [← integral_add_compl hPm hf_μ]
    have hle_restr_P : μ.restrict P ≤ ν.restrict P := by
      rw [Measure.le_iff]
      intro A hAm
      rw [Measure.restrict_apply hAm, Measure.restrict_apply hAm]
      exact hP_ge (A ∩ P) (hAm.inter hPm) inter_subset_right
    have hle_restr_Pc : ν.restrict Pᶜ ≤ μ.restrict Pᶜ := by
      rw [Measure.le_iff]
      intro A hAm
      rw [Measure.restrict_apply hAm, Measure.restrict_apply hAm]
      exact hP_le (A ∩ Pᶜ) (hAm.inter hPm.compl) inter_subset_right
    have hP_diff : ∫ x in P, (f x - c) ∂ν - ∫ x in P, (f x - c) ∂μ =
        ∫ x, (f x - c) ∂(ν.restrict P - μ.restrict P) := by
      have hadd_m : (ν.restrict P - μ.restrict P) + μ.restrict P = ν.restrict P :=
        Measure.sub_add_cancel_of_le hle_restr_P
      have hf_sub : Integrable (fun x ↦ f x - c) (ν.restrict P - μ.restrict P) :=
        hf_ν.restrict.mono_measure Measure.sub_le
      have hadd_int : ∫ x, (f x - c) ∂ν.restrict P =
          ∫ x, (f x - c) ∂(ν.restrict P - μ.restrict P) + ∫ x, (f x - c) ∂μ.restrict P := by
        conv_lhs => rw [← hadd_m]
        exact integral_add_measure hf_sub hf_μ.restrict
      linarith
    have hPc_diff : ∫ x in Pᶜ, (f x - c) ∂μ - ∫ x in Pᶜ, (f x - c) ∂ν =
        ∫ x, (f x - c) ∂(μ.restrict Pᶜ - ν.restrict Pᶜ) := by
      have hadd_m : (μ.restrict Pᶜ - ν.restrict Pᶜ) + ν.restrict Pᶜ = μ.restrict Pᶜ :=
        Measure.sub_add_cancel_of_le hle_restr_Pc
      have hf_sub : Integrable (fun x ↦ f x - c) (μ.restrict Pᶜ - ν.restrict Pᶜ) :=
        hf_μ.restrict.mono_measure Measure.sub_le
      have hadd_int : ∫ x, (f x - c) ∂μ.restrict Pᶜ =
          ∫ x, (f x - c) ∂(μ.restrict Pᶜ - ν.restrict Pᶜ) + ∫ x, (f x - c) ∂ν.restrict Pᶜ := by
        conv_lhs => rw [← hadd_m]
        exact integral_add_measure hf_sub hf_ν.restrict
      linarith
    have hcomb_eq : ∫ x, (f x - c) ∂ν - ∫ x, (f x - c) ∂μ =
        ∫ x, (f x - c) ∂(ν.restrict P - μ.restrict P) -
          ∫ x, (f x - c) ∂(μ.restrict Pᶜ - ν.restrict Pᶜ) := by
      rw [hsplit_ν, hsplit_μ]
      linarith
    rw [hcomb_eq]
    have hR_nonneg : 0 ≤ (M - m) / 2 := by
      obtain ⟨x₀, hx₀⟩ := hXne
      have hx := hbd x₀ hx₀
      linarith
    have hnorm_fc : ∀ᵐ x ∂(ν.restrict P - μ.restrict P), ‖f x - c‖ ≤ (M - m) / 2 := by
      have hν0 : (ν.restrict P - μ.restrict P) Xᶜ = 0 := by
        have hle1 : (ν.restrict P - μ.restrict P) Xᶜ ≤ ν.restrict P Xᶜ := Measure.sub_le _
        have hle2 : ν.restrict P Xᶜ ≤ ν Xᶜ := Measure.restrict_le_self _
        rw [hν.2.1] at hle2
        exact le_antisymm (hle1.trans hle2) (bot_le)
      filter_upwards [ae_iff.mpr hν0] with x hx
      obtain ⟨hm, hM⟩ := hbd x hx
      rw [Real.norm_eq_abs, abs_le]
      dsimp only [c]
      constructor <;> linarith
    have hnorm_fc2 : ∀ᵐ x ∂(μ.restrict Pᶜ - ν.restrict Pᶜ), ‖f x - c‖ ≤ (M - m) / 2 := by
      have hμ0 : (μ.restrict Pᶜ - ν.restrict Pᶜ) Xᶜ = 0 := by
        have hle1 : (μ.restrict Pᶜ - ν.restrict Pᶜ) Xᶜ ≤ μ.restrict Pᶜ Xᶜ := Measure.sub_le _
        have hle2 : μ.restrict Pᶜ Xᶜ ≤ μ Xᶜ := Measure.restrict_le_self _
        rw [hμ.2.1] at hle2
        exact le_antisymm (hle1.trans hle2) (bot_le)
      filter_upwards [ae_iff.mpr hμ0] with x hx
      obtain ⟨hm, hM⟩ := hbd x hx
      rw [Real.norm_eq_abs, abs_le]
      dsimp only [c]
      constructor <;> linarith
    have hP_mass : (ν.restrict P - μ.restrict P).real univ ≤ tvDist X μ ν := by
      rw [Measure.real, Measure.sub_apply MeasurableSet.univ hle_restr_P,
        Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply MeasurableSet.univ,
        univ_inter]
      have hle_P : μ P ≤ ν P := by
        simpa [Measure.restrict_apply MeasurableSet.univ] using hle_restr_P univ
      rw [ENNReal.toReal_sub_of_le hle_P (measure_ne_top _ _)]
      have hle_tv := abs_measureReal_sub_le_tvDist_of_compl_zero hμ.2.1 hν.2.1 hPm
      rw [Measure.real, Measure.real] at hle_tv
      exact le_trans (le_abs_self _) (abs_sub_comm (μ P).toReal (ν P).toReal ▸ hle_tv)
    have hPc_mass : (μ.restrict Pᶜ - ν.restrict Pᶜ).real univ ≤ tvDist X μ ν := by
      rw [Measure.real, Measure.sub_apply MeasurableSet.univ hle_restr_Pc,
        Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply MeasurableSet.univ,
        univ_inter]
      have hle_Pc : ν Pᶜ ≤ μ Pᶜ := by
        simpa [Measure.restrict_apply MeasurableSet.univ] using hle_restr_Pc univ
      rw [ENNReal.toReal_sub_of_le hle_Pc (measure_ne_top _ _)]
      have hle_tv := abs_measureReal_sub_le_tvDist_of_compl_zero hμ.2.1 hν.2.1 hPm.compl
      rw [Measure.real, Measure.real] at hle_tv
      exact le_trans (le_abs_self _) hle_tv
    have hfin1 : IsFiniteMeasure (ν.restrict P - μ.restrict P) :=
      ⟨lt_of_le_of_lt (Measure.sub_le _) (measure_lt_top (ν.restrict P) univ)⟩
    have hfin2 : IsFiniteMeasure (μ.restrict Pᶜ - ν.restrict Pᶜ) :=
      ⟨lt_of_le_of_lt (Measure.sub_le _) (measure_lt_top (μ.restrict Pᶜ) univ)⟩
    have hb1 : ‖∫ x, (f x - c) ∂(ν.restrict P - μ.restrict P)‖ ≤
        ((M - m) / 2) * (ν.restrict P - μ.restrict P).real univ := by
      simpa [mul_comm] using norm_integral_le_of_norm_le_const hnorm_fc
    have hb2 : ‖∫ x, (f x - c) ∂(μ.restrict Pᶜ - ν.restrict Pᶜ)‖ ≤
        ((M - m) / 2) * (μ.restrict Pᶜ - ν.restrict Pᶜ).real univ := by
      simpa [mul_comm] using norm_integral_le_of_norm_le_const hnorm_fc2
    rw [← Real.norm_eq_abs]
    calc ‖∫ x, (f x - c) ∂(ν.restrict P - μ.restrict P) -
          ∫ x, (f x - c) ∂(μ.restrict Pᶜ - ν.restrict Pᶜ)‖
        ≤ ‖∫ x, (f x - c) ∂(ν.restrict P - μ.restrict P)‖ +
          ‖∫ x, (f x - c) ∂(μ.restrict Pᶜ - ν.restrict Pᶜ)‖ := norm_sub_le _ _
      _ ≤ ((M - m) / 2) * (ν.restrict P - μ.restrict P).real univ +
          ((M - m) / 2) * (μ.restrict Pᶜ - ν.restrict Pᶜ).real univ := add_le_add hb1 hb2
      _ ≤ ((M - m) / 2) * tvDist X μ ν + ((M - m) / 2) * tvDist X μ ν :=
          add_le_add (mul_le_mul_of_nonneg_left hP_mass hR_nonneg)
            (mul_le_mul_of_nonneg_left hPc_mass hR_nonneg)
      _ = (M - m) * tvDist X μ ν := by ring
  · rw [not_nonempty_iff_eq_empty] at hXne
    have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp (by
      rw [← compl_empty, ← hXne]; exact hμ.2.1)
    have hν0 : ν = 0 := Measure.measure_univ_eq_zero.mp (by
      rw [← compl_empty, ← hXne]; exact hν.2.1)
    simp [hμ0, hν0]

/-- General quadratic upper bound for any `L`-smooth functional under the `sup_A` total variation
normalization: `J ν - J μ - vonMisesDeriv J μ ν ≤ (L / b) * (tvDist X μ ν) ^ 2`. -/
theorem smoothFunctional_le_of_isLSmooth {X : Set Plane2} {b L : ℝ} (hb : 0 < b)
    {J : Measure Plane2 → ℝ} (hsm : IsLSmooth X b L J)
    {μ ν : Measure Plane2} (hμ : μ ∈ fixedMassMeasures X b) (hν : ν ∈ fixedMassMeasures X b) :
    J ν - J μ - vonMisesDeriv J μ ν ≤ (L / b) * (tvDist X μ ν) ^ 2 := by
  have : IsFiniteMeasure μ := hμ.1
  have : IsFiniteMeasure ν := hν.1
  let g : ℝ → ℝ := fun t ↦ J (convexCombMeasure t μ ν)
  let g' : ℝ → ℝ := fun t ↦ b⁻¹ * (∫ x, influenceFunction J b (convexCombMeasure t μ ν) x ∂ν -
    ∫ x, influenceFunction J b (convexCombMeasure t μ ν) x ∂μ)
  have hg_deriv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' u) (Icc (0 : ℝ) 1) u :=
    fun u hu ↦ hasDerivWithinAt_convexCombMeasure hb hsm.2.1 hμ hν hu
  have hg0 : g' 0 = vonMisesDeriv J μ ν := by
    have h0 : convexCombMeasure 0 μ ν = μ := convexCombMeasure_zero μ ν
    dsimp only [g']
    rw [h0, integral_influenceFunction_self hb.le hsm.2.1 hμ, sub_zero,
      vonMisesDeriv_eq_inv_mul_integral_influenceFunction hb hsm.2.1 hμ hν]
  let f : ℝ → ℝ := fun t ↦ g t - g 0 - g' 0 * t
  have hf_deriv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (g' u - g' 0) (Icc (0 : ℝ) 1) u := by
    intro u hu
    exact ((hg_deriv u hu).sub_const (g 0)).sub
      (((hasDerivWithinAt_id u (Icc (0 : ℝ) 1)).const_mul (g' 0)).congr_deriv (mul_one _))
  have hderiv_bound : ∀ u ∈ Icc (0 : ℝ) 1, |g' u - g' 0| ≤
      2 * (L / b) * (tvDist X μ ν) ^ 2 * u := by
    intro u hu
    let μu := convexCombMeasure u μ ν
    have hμu : μu ∈ fixedMassMeasures X b := convexCombMeasure_mem_fixedMassMeasures hμ hν hu
    have hdiff_eq : g' u - g' 0 =
        b⁻¹ * (∫ x, (influenceFunction J b μu x - influenceFunction J b μ x) ∂ν -
          ∫ x, (influenceFunction J b μu x - influenceFunction J b μ x) ∂μ) := by
      have hi1 := integrable_influenceFunction hb.le hsm.2.1 hμu hν
      have hi2 := integrable_influenceFunction hb.le hsm.2.1 hμ hν
      have hi3 := integrable_influenceFunction hb.le hsm.2.1 hμu hμ
      have hi4 := integrable_influenceFunction hb.le hsm.2.1 hμ hμ
      dsimp only [g']
      rw [convexCombMeasure_zero, integral_sub hi1 hi2, integral_sub hi3 hi4]
      ring
    rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hb)]
    have hint1 : Integrable (fun x ↦ influenceFunction J b μu x - influenceFunction J b μ x) μ :=
      (integrable_influenceFunction hb.le hsm.2.1 hμu hμ).sub
        (integrable_influenceFunction hb.le hsm.2.1 hμ hμ)
    have hint2 : Integrable (fun x ↦ influenceFunction J b μu x - influenceFunction J b μ x) ν :=
      (integrable_influenceFunction hb.le hsm.2.1 hμu hν).sub
        (integrable_influenceFunction hb.le hsm.2.1 hμ hν)
    have htv_u : tvDist X μu μ = u * tvDist X μ ν := tvDist_convexCombMeasure_left hu
    have hbd : ∀ x ∈ X, -(L * tvDist X μu μ) ≤
        influenceFunction J b μu x - influenceFunction J b μ x ∧
        influenceFunction J b μu x - influenceFunction J b μ x ≤ L * tvDist X μu μ := by
      intro x hx
      exact abs_le.mp (hsm.2.2 μu hμu μ hμ x hx)
    have hint_le := abs_integral_sub_integral_le_tvDist hμ hν hint1 hint2 hbd
    rw [htv_u] at hint_le
    have hcalc : b⁻¹ * ((L * (u * tvDist X μ ν) - -(L * (u * tvDist X μ ν))) * tvDist X μ ν) =
        2 * (L / b) * (tvDist X μ ν) ^ 2 * u := by
      field_simp [hb.ne']
      ring
    exact (mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hb).le).trans_eq hcalc
  let B : ℝ → ℝ := fun t ↦ (L / b) * (tvDist X μ ν) ^ 2 * t ^ 2
  have hB : ∀ t, HasDerivAt B (2 * (L / b) * (tvDist X μ ν) ^ 2 * t) t := by
    intro t
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    convert hd.const_mul ((L / b) * (tvDist X μ ν) ^ 2) using 1
    ring
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) := fun u hu ↦ (hf_deriv u hu).continuousWithinAt
  have hf_right : ∀ u ∈ Ico (0 : ℝ) 1, HasDerivWithinAt f (g' u - g' 0) (Ici u) u := fun u hu ↦
    (hf_deriv u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu)
  have hf_0 : ‖f 0‖ ≤ B 0 := by simp [f, B]
  have hf_bound := image_norm_le_of_norm_deriv_right_le_deriv_boundary hf_cont hf_right hf_0 hB
    (fun u hu ↦ by simpa [Real.norm_eq_abs] using hderiv_bound u (Ico_subset_Icc_self hu))
  have hf1 := hf_bound (right_mem_Icc.mpr zero_le_one)
  have hf1_le := (le_abs_self (f 1)).trans hf1
  simpa [f, g, B, hg0] using hf1_le

/-! #### Definition 5: Euclidean Projection onto Nonempty Closed Convex Sets -/

/-- Euclidean projection `Π_C(x)` onto a nonempty closed convex set `C ⊆ ℝ²`, defined via
`Optimization.metricProj`. -/
noncomputable def euclidProj (C : Set Plane2) (x : Plane2) : Plane2 :=
  Optimization.metricProj C x

theorem euclidProj_def (C : Set Plane2) (x : Plane2) :
    euclidProj C x = Optimization.metricProj C x := by rfl

theorem euclidProj_mem {C : Set Plane2} (hne : C.Nonempty) (hcl : IsClosed C)
    (hcvx : Convex ℝ C) (x : Plane2) : euclidProj C x ∈ C :=
  Optimization.metricProj_mem hne hcl hcvx x

theorem dist_euclidProj_eq_iInf {C : Set Plane2} (hne : C.Nonempty) (hcl : IsClosed C)
    (hcvx : Convex ℝ C) (x : Plane2) :
    ‖x - euclidProj C x‖ = ⨅ w : C, ‖x - w‖ := by
  rw [euclidProj, Optimization.metricProj_eq_hilbertProjection hne hcl hcvx]
  exact GameTheory.norm_sub_hilbertProjection_eq_iInf C hne hcl.isComplete hcvx x

theorem euclidProj_inner_le_zero {C : Set Plane2} (hne : C.Nonempty) (hcl : IsClosed C)
    (hcvx : Convex ℝ C) (x : Plane2) {w : Plane2} (hw : w ∈ C) :
    ⟪x - euclidProj C x, w - euclidProj C x⟫_ℝ ≤ 0 :=
  Optimization.inner_sub_metricProj_le_zero hne hcl hcvx x hw

theorem euclidProj_eq_self {C : Set Plane2} (_hne : C.Nonempty) (_hcl : IsClosed C)
    (_hcvx : Convex ℝ C) {x : Plane2} (hx : x ∈ C) : euclidProj C x = x :=
  Optimization.metricProj_eq_self hx

/-- Euclidean projection onto a closed convex set is 1-Lipschitz (nonexpansive). -/
theorem norm_euclidProj_sub_le {C : Set Plane2} (_hne : C.Nonempty) (_hcl : IsClosed C)
    (_hcvx : Convex ℝ C) (x y : Plane2) :
    ‖euclidProj C x - euclidProj C y‖ ≤ ‖x - y‖ := by
  simpa [euclidProj, dist_eq_norm] using
    (Optimization.lipschitzWith_one_metricProj C).dist_le_mul x y

theorem continuous_euclidProj {C : Set Plane2} (_hne : C.Nonempty) (_hcl : IsClosed C)
    (_hcvx : Convex ℝ C) : Continuous (euclidProj C) :=
  Optimization.continuous_metricProj C

theorem measurable_euclidProj {C : Set Plane2} (_hne : C.Nonempty) (_hcl : IsClosed C)
    (_hcvx : Convex ℝ C) : Measurable (euclidProj C) :=
  Optimization.continuous_metricProj C |>.measurable

/-- Projection of any point outside `C` lies on `frontier C`. -/
theorem euclidProj_mem_frontier_of_notMem {C : Set Plane2} (hne : C.Nonempty)
    (hcl : IsClosed C) (hcvx : Convex ℝ C) {x : Plane2} (hx : x ∉ C) :
    euclidProj C x ∈ frontier C := by
  rw [hcl.frontier_eq, Set.mem_sdiff]
  refine ⟨euclidProj_mem hne hcl hcvx x, ?_⟩
  intro hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (euclidProj C x) hint
  have hne_pt : x - euclidProj C x ≠ 0 := by
    intro heq
    have hxeq : x = euclidProj C x := sub_eq_zero.mp heq
    exact hx (hxeq ▸ euclidProj_mem hne hcl hcvx x)
  have hnorm_pos : 0 < ‖x - euclidProj C x‖ := norm_pos_iff.mpr hne_pt
  let t : ℝ := (r / 2) / ‖x - euclidProj C x‖
  let w : Plane2 := euclidProj C x + t • (x - euclidProj C x)
  have hw_dist : dist w (euclidProj C x) < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (div_nonneg (half_pos hr).le hnorm_pos.le)]
    rw [div_mul_cancel₀ _ hnorm_pos.ne']
    linarith
  have hwC : w ∈ C := interior_subset (hball hw_dist)
  have hinner := euclidProj_inner_le_zero hne hcl hcvx x hwC
  have hwsub : w - euclidProj C x = t • (x - euclidProj C x) := add_sub_cancel_left _ _
  rw [hwsub, inner_smul_right, real_inner_self_eq_norm_sq] at hinner
  have htpos : 0 < t := div_pos (half_pos hr) hnorm_pos
  have hprod : 0 < t * ‖x - euclidProj C x‖ ^ 2 := mul_pos htpos (sq_pos_of_pos hnorm_pos)
  linarith

/-- Preimage of `A ⊆ Plane2` under Euclidean projection onto `C`. -/
noncomputable def euclidProjPreimage (C A : Set Plane2) : Set Plane2 :=
  euclidProj C ⁻¹' A

theorem measurableSet_euclidProjPreimage {C A : Set Plane2} (hne : C.Nonempty)
    (hcl : IsClosed C) (hcvx : Convex ℝ C) (hA : MeasurableSet A) :
    MeasurableSet (euclidProjPreimage C A) :=
  hA.preimage (measurable_euclidProj hne hcl hcvx)

theorem subset_euclidProjPreimage_frontier {C A : Set Plane2} (hne : C.Nonempty)
    (hcl : IsClosed C) (hcvx : Convex ℝ C) :
    A ∩ frontier C ⊆ euclidProjPreimage C (A ∩ frontier C) := by
  intro x ⟨hxA, hxf⟩
  have hxC : x ∈ C := (hcl.frontier_eq ▸ hxf).1
  simp only [euclidProjPreimage, mem_preimage, euclidProj_eq_self hne hcl hcvx hxC]
  exact ⟨hxA, hxf⟩

end Papers.arxiv_2507_09808

