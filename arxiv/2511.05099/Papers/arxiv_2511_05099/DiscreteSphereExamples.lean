module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Roychowdhury, "Optimal
   Quantization on Spherical Surfaces: Continuous and Discrete Models -- A Beginner-Friendly
   Expository Study", arXiv:2511.05099, https://arxiv.org/abs/2511.05099. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05099.SphericalCurves
public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spherical Fréchet Means and Discrete Spherical Quantization Examples (Examples 1.8.2 & 8.5–8.10)

Formalization of Example 1.8.2 and Examples 8.5–8.10 from Mrinal Kanti Roychowdhury, *Optimal
Quantization on Spherical Surfaces: Continuous and Discrete Models -- A Beginner-Friendly
Expository Study* (`arXiv:2511.05099`, staged TeX dated 2025-12-24), together with the
counterexample refuting the `V_2(P) = 4 * π ^ 2 / 27` formula stated in Example 8.6, verified
with standard Lean axioms.

## Main declarations

* **Example 1.8.2 (Spherical Fréchet functional & geodesic arc midpoint)**:
  `frechetSqFun_geodesicUnitSphere`, `example_spherical_frechet_functional`.
* **Example 8.5 (Antipodal pair: intrinsic vs. extrinsic centroids)**:
  `example_antipodal_pair`.
* **Example 8.6 (Three equally spaced equatorial points & erratum)**:
  `example_three_equatorial_points`, `erratum_example_three_equatorial_V2`.
* **Example 8.7 (Two-point nonuniform distribution)**:
  `example_two_point_nonuniform`.
* **Example 8.8 (Regular tetrahedron)**:
  `tetrahedronVertices`, `tetrahedronVertices_toVec`, `example_regular_tetrahedron`.
* **Example 8.9 (Uniform discrete set on a small circle)**:
  `example_discrete_smallCircle_scaling`.
* **Example 8.10 (Spherical triangle)**:
  `example_spherical_triangle`.

## Source correspondence

* **Example 1.8.2** (`\eqref{eq:frechet}`): `frechetSqFun_geodesicUnitSphere`,
  `example_spherical_frechet_functional`.
* **Example 8.5**: `example_antipodal_pair`.
* **Example 8.6**: `example_three_equatorial_points`, `erratum_example_three_equatorial_V2`.
* **Example 8.7**: `example_two_point_nonuniform`.
* **Example 8.8**: `tetrahedronVertices`, `tetrahedronVertices_toVec`,
  `example_regular_tetrahedron`.
* **Example 8.9**: `example_discrete_smallCircle_scaling`.
* **Example 8.10**: `example_spherical_triangle`.

## Formalization Notes

* **Example 8.6 (`erratum_example_three_equatorial_V2`)**: For three equally spaced points on the
  equator with equal weights `1 / 3`, the optimal `2`-codebook `{x 0, -x 0}` places one point at
  distance `0` and two points at distance `π / 3`, yielding
  `ProbabilityTheory.quantizationError 2 P = (1 / 3) * (0 ^ 2 + (π / 3) ^ 2 + (π / 3) ^ 2) =`
  `2 * π ^ 2 / 27`, whereas Example 8.6 states `V_2(P) = 4 * π ^ 2 / 27`.
-/

public section
noncomputable section

namespace Papers.arxiv_2511_05099

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace Real Papers.arxiv_2511_05099

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma quantizationError_one_eq_of_ge_and_eq
    {P : Measure (GeodesicUnitSphere E3)} {a₀ : GeodesicUnitSphere E3} {c : ℝ}
    (hge : ∀ a : GeodesicUnitSphere E3, c ≤ ProbabilityTheory.frechetSqFun P a)
    (heq : ProbabilityTheory.frechetSqFun P a₀ = c) :
    ProbabilityTheory.quantizationError 1 P = c := by
  have : Nonempty (GeodesicUnitSphere E3) := ⟨a₀⟩
  have hsing_val : ∀ a : GeodesicUnitSphere E3,
      ProbabilityTheory.distortionError P {a} = ProbabilityTheory.frechetSqFun P a := fun a ↦ by
    rw [← distortionOrder_two_eq_distortionError _ {a} (Finset.singleton_nonempty a),
      distortionOrder_def]
    simp [pointSetDist_def, frechetSqFun_eq_integral_dist_sq]
  refine le_antisymm ?_ ?_
  · exact (ProbabilityTheory.quantizationError_le_distortionError (Finset.singleton_nonempty a₀)
      (by simp)).trans_eq ((hsing_val a₀).trans heq)
  · rw [← quantErrorOrder_two_eq_quantizationError]
    refine (le_quantErrorOrder_iff le_rfl).2 fun α hα hcard ↦ ?_
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (le_antisymm hcard (Finset.one_le_card.2 hα))
    rw [distortionOrder_two_eq_distortionError]
    exact (hge a).trans_eq (hsing_val a).symm

/-! ### 1. Calculus Bounds on `u ↦ Real.arccos u ^ 2` -/

private def arccosSq (u : ℝ) : ℝ := Real.arccos u ^ 2

private def arccosSqDeriv1 (u : ℝ) : ℝ := -2 * Real.arccos u / √(1 - u ^ 2)

private def arccosSqDeriv2 (u : ℝ) : ℝ :=
  2 * (√(1 - u ^ 2) - u * Real.arccos u) / ((1 - u ^ 2) * √(1 - u ^ 2))

private lemma one_sub_sq_pos_of_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - u ^ 2 := by
  nlinarith [hu.1, hu.2]

private lemma hasDerivAt_arccosSq {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt arccosSq (arccosSqDeriv1 u) u := by
  convert ((Real.hasDerivAt_arccos (x := u) hu.1.ne' hu.2.ne).pow 2) using 1
  · ext x; rfl
  · simp only [arccosSqDeriv1]; ring

private lemma hasDerivAt_arccosSqDeriv1 {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt arccosSqDeriv1 (arccosSqDeriv2 u) u := by
  have hpos : 0 < 1 - u ^ 2 := one_sub_sq_pos_of_mem_Ioo hu
  have hsqrt_pos : 0 < √(1 - u ^ 2) := Real.sqrt_pos.2 hpos
  have hsqrt_ne : √(1 - u ^ 2) ≠ 0 := hsqrt_pos.ne'
  have hsq : √(1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt hpos.le
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * u) u := by
    convert ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).pow 2)) using 1
    · ext x; simp
    · simp
  have hsqrt : HasDerivAt (fun x : ℝ ↦ √(1 - x ^ 2)) (-u / √(1 - u ^ 2)) u := by
    convert hsub.sqrt hpos.ne' using 1; field_simp
  have hnum : HasDerivAt (fun x : ℝ ↦ -2 * Real.arccos x) (2 / √(1 - u ^ 2)) u := by
    convert ((Real.hasDerivAt_arccos (x := u) hu.1.ne' hu.2.ne).const_mul (-2)) using 1; ring
  convert hnum.div hsqrt hsqrt_ne using 1
  · ext x; simp [arccosSqDeriv1]
  · simp only [arccosSqDeriv2]
    field_simp
    rw [hsq]

private lemma arccosSq_num_pos {u : ℝ} (hu : u ∈ Ico (-1 : ℝ) 1) :
    0 < √(1 - u ^ 2) - u * Real.arccos u := by
  let N : ℝ → ℝ := fun x ↦ √(1 - x ^ 2) - x * Real.arccos x
  have hcont : ContinuousOn N (Icc (-1 : ℝ) 1) :=
    ((continuous_const.sub (continuous_id.pow 2)).sqrt.sub
      (continuous_id.mul Real.continuous_arccos)).continuousOn
  have hanti : StrictAntiOn N (Icc (-1 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (-1) 1) hcont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hpos : 0 < 1 - x ^ 2 := one_sub_sq_pos_of_mem_Ioo hx
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
      convert ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)) using 1
      · ext t; simp
      · simp
    have hsqrt : HasDerivAt (fun t : ℝ ↦ √(1 - t ^ 2)) (-x / √(1 - x ^ 2)) x := by
      convert hsub.sqrt hpos.ne' using 1; field_simp
    have hprod : HasDerivAt (fun t : ℝ ↦ t * Real.arccos t)
        (1 * Real.arccos x + x * (-(1 / √(1 - x ^ 2)))) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_arccos (x := x) hx.1.ne' hx.2.ne)
    have hd : HasDerivAt N (-Real.arccos x) x := by
      convert hsqrt.sub hprod using 1; field_simp; ring
    rw [hd.deriv]
    have hpos_arc : 0 < Real.arccos x := Real.arccos_pos.2 hx.2
    linarith
  have hlt := hanti ⟨hu.1, hu.2.le⟩ ⟨by norm_num, le_rfl⟩ hu.2
  have h1 : N 1 = 0 := by simp [N]
  linarith

private lemma arccosSqDeriv2_pos {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) : 0 < arccosSqDeriv2 u := by
  simp only [arccosSqDeriv2]
  have hpos : 0 < 1 - u ^ 2 := one_sub_sq_pos_of_mem_Ioo hu
  have hsqrt : 0 < √(1 - u ^ 2) := Real.sqrt_pos.2 hpos
  have hnum := arccosSq_num_pos ⟨hu.1.le, hu.2⟩
  positivity

private lemma arccosSqDeriv1_strictMono : StrictMonoOn arccosSqDeriv1 (Ioo (-1 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (-1) 1) ?_ fun x hx ↦ ?_
  · refine ContinuousOn.div (Real.continuous_arccos.continuousOn.const_mul (-2))
      (continuous_const.sub (continuous_id.pow 2)).sqrt.continuousOn fun t ht ↦ ?_
    exact (Real.sqrt_pos.2 (one_sub_sq_pos_of_mem_Ioo ht)).ne'
  · rw [interior_Ioo] at hx
    rw [(hasDerivAt_arccosSqDeriv1 hx).deriv]
    exact arccosSqDeriv2_pos hx

private lemma arccosSq_tangent_bound {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo (-1 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1) :
    arccosSq u₀ + arccosSqDeriv1 u₀ * (u - u₀) ≤ arccosSq u ∧
      (arccosSq u = arccosSq u₀ + arccosSqDeriv1 u₀ * (u - u₀) → u = u₀) := by
  let g : ℝ → ℝ := fun x ↦ arccosSq u₀ + arccosSqDeriv1 u₀ * (x - u₀) - arccosSq x
  have hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1) :=
    ((continuous_const.add (continuous_const.mul
      (continuous_id.sub continuous_const))).sub (Real.continuous_arccos.pow 2)).continuousOn
  have hg_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt g (arccosSqDeriv1 u₀ - arccosSqDeriv1 x) x := fun x hx ↦ by
    convert (((hasDerivAt_const x (arccosSq u₀)).add
      (((hasDerivAt_id x).sub_const u₀).const_mul (arccosSqDeriv1 u₀))).sub
      (hasDerivAt_arccosSq hx)) using 1
    · ext t; simp [g]
    · simp
  rcases lt_trichotomy u u₀ with hlt | rfl | hgt
  · have hmono : StrictMonoOn g (Icc u u₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc u u₀)
        (hg_cont.mono (Icc_subset_Icc hu.1 hu₀.2.le)) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hxIoo : x ∈ Ioo (-1 : ℝ) 1 := ⟨hu.1.trans_lt hx.1, hx.2.trans hu₀.2⟩
      rw [(hg_deriv x hxIoo).deriv]
      exact sub_pos.2 (arccosSqDeriv1_strictMono hxIoo hu₀ hx.2)
    have hlt_g : g u < g u₀ := hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    have hg0 : g u₀ = 0 := by simp [g]
    refine ⟨by dsimp [g] at hlt_g hg0; linarith,
      fun heq ↦ absurd (by dsimp [g]; linarith) hlt_g.ne⟩
  · exact ⟨by simp, fun _ ↦ rfl⟩
  · have hanti : StrictAntiOn g (Icc u₀ u) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc u₀ u)
        (hg_cont.mono (Icc_subset_Icc hu₀.1.le hu.2)) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hxIoo : x ∈ Ioo (-1 : ℝ) 1 := ⟨hu₀.1.trans hx.1, lt_of_lt_of_le hx.2 hu.2⟩
      rw [(hg_deriv x hxIoo).deriv]
      exact sub_neg.2 (arccosSqDeriv1_strictMono hu₀ hxIoo hx.1)
    have hlt_g : g u < g u₀ := hanti ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
    have hg0 : g u₀ = 0 := by simp [g]
    refine ⟨by dsimp [g] at hlt_g hg0; linarith,
      fun heq ↦ absurd (by dsimp [g]; linarith) hlt_g.ne⟩

private lemma arccosSq_three_jensen {a₀ a₁ a₂ : ℝ}
    (ha₀ : a₀ ∈ Icc (-1 : ℝ) 1) (ha₁ : a₁ ∈ Icc (-1 : ℝ) 1) (ha₂ : a₂ ∈ Icc (-1 : ℝ) 1) :
    arccosSq ((a₀ + a₁ + a₂) / 3) ≤ (1 / 3 : ℝ) * (arccosSq a₀ + arccosSq a₁ + arccosSq a₂) ∧
      ((1 / 3 : ℝ) * (arccosSq a₀ + arccosSq a₁ + arccosSq a₂) = arccosSq ((a₀ + a₁ + a₂) / 3) →
        a₀ = a₁ ∧ a₁ = a₂) := by
  let s : ℝ := (a₀ + a₁ + a₂) / 3
  have hs_lo : -1 ≤ s := by dsimp [s]; linarith [ha₀.1, ha₁.1, ha₂.1]
  have hs_hi : s ≤ 1 := by dsimp [s]; linarith [ha₀.2, ha₁.2, ha₂.2]
  rcases hs_lo.eq_or_lt with hsm1 | hsm1_lt
  · have h0 : a₀ = -1 := by dsimp [s] at hsm1; linarith [ha₀.1, ha₁.1, ha₂.1]
    have h1 : a₁ = -1 := by dsimp [s] at hsm1; linarith [ha₀.1, ha₁.1, ha₂.1]
    have h2 : a₂ = -1 := by dsimp [s] at hsm1; linarith [ha₀.1, ha₁.1, ha₂.1]
    subst h0; subst h1; subst h2
    refine ⟨le_of_eq ?_, fun _ ↦ ⟨rfl, rfl⟩⟩
    rw [show ((-1 + -1 + -1) / 3 : ℝ) = -1 by ring]; ring
  · rcases hs_hi.eq_or_lt with hs1 | hs1_lt
    · have h0 : a₀ = 1 := by dsimp [s] at hs1; linarith [ha₀.2, ha₁.2, ha₂.2]
      have h1 : a₁ = 1 := by dsimp [s] at hs1; linarith [ha₀.2, ha₁.2, ha₂.2]
      have h2 : a₂ = 1 := by dsimp [s] at hs1; linarith [ha₀.2, ha₁.2, ha₂.2]
      subst h0; subst h1; subst h2
      refine ⟨le_of_eq ?_, fun _ ↦ ⟨rfl, rfl⟩⟩
      rw [show ((1 + 1 + 1) / 3 : ℝ) = 1 by ring]; ring
    · have hsIoo : s ∈ Ioo (-1 : ℝ) 1 := ⟨hsm1_lt, hs1_lt⟩
      have hb₀ := arccosSq_tangent_bound hsIoo ha₀
      have hb₁ := arccosSq_tangent_bound hsIoo ha₁
      have hb₂ := arccosSq_tangent_bound hsIoo ha₂
      have hsum_lin : (a₀ - s) + (a₁ - s) + (a₂ - s) = 0 := by dsimp [s]; ring
      have hsum_tan :
          (arccosSq s + arccosSqDeriv1 s * (a₀ - s)) +
          (arccosSq s + arccosSqDeriv1 s * (a₁ - s)) +
          (arccosSq s + arccosSqDeriv1 s * (a₂ - s)) = 3 * arccosSq s := by
        calc _ = 3 * arccosSq s + arccosSqDeriv1 s * ((a₀ - s) + (a₁ - s) + (a₂ - s)) := by ring
          _ = 3 * arccosSq s := by rw [hsum_lin]; ring
      refine ⟨by linarith [hb₀.1, hb₁.1, hb₂.1, hsum_tan], fun heq ↦ ?_⟩
      have he₀ : arccosSq a₀ = arccosSq s + arccosSqDeriv1 s * (a₀ - s) := by
        linarith [hb₀.1, hb₁.1, hb₂.1, hsum_tan]
      have he₁ : arccosSq a₁ = arccosSq s + arccosSqDeriv1 s * (a₁ - s) := by
        linarith [hb₀.1, hb₁.1, hb₂.1, hsum_tan]
      have he₂ : arccosSq a₂ = arccosSq s + arccosSqDeriv1 s * (a₂ - s) := by
        linarith [hb₀.1, hb₁.1, hb₂.1, hsum_tan]
      exact ⟨(hb₀.2 he₀).trans (hb₁.2 he₁).symm, (hb₁.2 he₁).trans (hb₂.2 he₂).symm⟩

private lemma arccosSqDeriv2_strictAntiOn : StrictAntiOn arccosSqDeriv2 (Ioo (-1 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo (-1) 1) ?_ fun x hx ↦ ?_
  · refine ContinuousOn.div ?_ ?_ fun x hx ↦ ?_
    · exact ((continuous_const.sub (continuous_id.pow 2)).sqrt.sub
        (continuous_id.mul Real.continuous_arccos)).continuousOn.const_mul 2
    · exact ((continuous_const.sub (continuous_id.pow 2)).mul
        (continuous_const.sub (continuous_id.pow 2)).sqrt).continuousOn
    · have hpos : 0 < 1 - x ^ 2 := one_sub_sq_pos_of_mem_Ioo hx
      exact mul_ne_zero hpos.ne' (Real.sqrt_pos.2 hpos).ne'
  · rw [interior_Ioo] at hx
    have hpos : 0 < 1 - x ^ 2 := one_sub_sq_pos_of_mem_Ioo hx
    have hsqrt_pos : 0 < √(1 - x ^ 2) := Real.sqrt_pos.2 hpos
    have hsqrt_ne : √(1 - x ^ 2) ≠ 0 := hsqrt_pos.ne'
    have hsq : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hpos.le
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
      convert ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)) using 1
      · ext t; simp
      · simp
    have hsqrt : HasDerivAt (fun t : ℝ ↦ √(1 - t ^ 2)) (-x / √(1 - x ^ 2)) x := by
      convert hsub.sqrt hpos.ne' using 1; field_simp
    have hprod : HasDerivAt (fun t : ℝ ↦ t * Real.arccos t)
        (1 * Real.arccos x + x * (-(1 / √(1 - x ^ 2)))) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_arccos (x := x) hx.1.ne' hx.2.ne)
    have hnum : HasDerivAt (fun t : ℝ ↦ 2 * (√(1 - t ^ 2) - t * Real.arccos t))
        (-2 * Real.arccos x) x := by
      convert ((hsqrt.sub hprod).const_mul 2) using 1; field_simp; ring
    have hden : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) * √(1 - t ^ 2))
        (-3 * x * √(1 - x ^ 2)) x := by
      convert hsub.mul hsqrt using 1; field_simp; rw [hsq]; ring
    have hd : HasDerivAt arccosSqDeriv2
        (2 * (3 * x * √(1 - x ^ 2) - (1 + 2 * x ^ 2) * Real.arccos x) /
          ((1 - x ^ 2) ^ 2 * √(1 - x ^ 2))) x := by
      convert hnum.div hden (mul_ne_zero hpos.ne' hsqrt_ne) using 1
      · ext t; simp [arccosSqDeriv2]
      · field_simp; ring
    rw [hd.deriv]
    let M : ℝ → ℝ := fun t ↦ 3 * t * √(1 - t ^ 2) - (1 + 2 * t ^ 2) * Real.arccos t
    have hM_cont : ContinuousOn M (Icc (-1 : ℝ) 1) :=
      (((continuous_const.mul continuous_id).mul
          (continuous_const.sub (continuous_id.pow 2)).sqrt).sub
        ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).mul
          Real.continuous_arccos)).continuousOn
    have hM_mono : StrictMonoOn M (Icc (-1 : ℝ) 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) hM_cont fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have ht_pos : 0 < 1 - t ^ 2 := one_sub_sq_pos_of_mem_Ioo ht
      have ht_sqrt : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt ht_pos.le
      have ht_sub : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
        convert ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2)) using 1
        · ext s; simp
        · simp
      have ht_s : HasDerivAt (fun s : ℝ ↦ √(1 - s ^ 2)) (-t / √(1 - t ^ 2)) t := by
        convert ht_sub.sqrt ht_pos.ne' using 1; field_simp
      have ht_p1 : HasDerivAt (fun s : ℝ ↦ 3 * s * √(1 - s ^ 2))
          ((3 * 1) * √(1 - t ^ 2) + (3 * t) * (-t / √(1 - t ^ 2))) t :=
        ((hasDerivAt_id t).const_mul 3).mul ht_s
      have ht_poly : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s ^ 2) (4 * t) t := by
        convert ((hasDerivAt_const t (1 : ℝ)).add (((hasDerivAt_id t).pow 2).const_mul 2)) using 1
        · ext s; simp
        · simp; ring
      have ht_p2 : HasDerivAt (fun s : ℝ ↦ (1 + 2 * s ^ 2) * Real.arccos s)
          (4 * t * Real.arccos t + (1 + 2 * t ^ 2) * (-(1 / √(1 - t ^ 2)))) t :=
        ht_poly.mul (Real.hasDerivAt_arccos (x := t) ht.1.ne' ht.2.ne)
      have ht_sqrt_ne : √(1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.2 ht_pos).ne'
      have hMd : HasDerivAt M (4 * (√(1 - t ^ 2) - t * Real.arccos t)) t := by
        refine (ht_p1.sub ht_p2).congr_deriv ?_
        field_simp
        linear_combination -ht_sqrt
      rw [hMd.deriv]
      exact mul_pos (by norm_num) (arccosSq_num_pos ⟨ht.1.le, ht.2⟩)
    have hM_lt : M x < 0 := by
      have hlt := hM_mono ⟨hx.1.le, hx.2.le⟩ ⟨by norm_num, le_rfl⟩ hx.2
      have hM1 : M 1 = 0 := by simp [M]
      linarith
    have hden_pos : 0 < (1 - x ^ 2) ^ 2 * √(1 - x ^ 2) := by positivity
    exact div_neg_of_neg_of_pos (by linarith) hden_pos

private lemma arccosSq_tet_bound {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    let θ₀ := Real.arccos (-1 / 3)
    let c₂ := (9 / 16 : ℝ) * (4 * θ₀ / √2 - θ₀ ^ 2)
    let c₁ := -3 * θ₀ / √2 + (2 / 3 : ℝ) * c₂
    let c₀ := θ₀ ^ 2 + (1 / 3 : ℝ) * c₁ - (1 / 9 : ℝ) * c₂
    c₀ + c₁ * u + c₂ * u ^ 2 ≤ Real.arccos u ^ 2 := by
  intro θ₀ c₂ c₁ c₀
  let P : ℝ → ℝ := fun x ↦ c₀ + c₁ * x + c₂ * x ^ 2
  let D : ℝ → ℝ := fun x ↦ arccosSq x - P x
  let D1 : ℝ → ℝ := fun x ↦ arccosSqDeriv1 x - (c₁ + 2 * c₂ * x)
  have hpi_lo : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hpi_hi : π < (3.15 : ℝ) := Real.pi_lt_d2
  have harc : θ₀ = π / 2 + Real.arcsin (1 / 3) := by
    rw [show θ₀ = Real.arccos (-1 / 3) from rfl, show (-1 / 3 : ℝ) = -(1 / 3) by ring,
      Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin]
    ring
  have hθ_lo : 19 / 10 < θ₀ := by
    have hsin : (1 / 3 : ℝ) ≤ Real.arcsin (1 / 3) := by
      rw [Real.le_arcsin_iff_sin_le
        ⟨by norm_num at hpi_lo; linarith, by norm_num at hpi_lo; linarith⟩
        ⟨by norm_num, by norm_num⟩]
      exact Real.sin_le (by norm_num)
    linarith
  have hθ_hi : θ₀ < 192 / 100 := by
    have hsin : Real.arcsin (1 / 3) ≤ 34 / 100 := by
      rw [Real.arcsin_le_iff_le_sin
        ⟨by norm_num, by norm_num⟩
        ⟨by norm_num at hpi_lo; linarith, by norm_num at hpi_lo; linarith⟩]
      have hgt := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 34 / 100)
      linarith
    linarith
  have hsqrt2_lo : (1414 / 1000 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hsqrt2_hi : √2 < (1415 / 1000 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h2c2_lo : 3 / 2 < 2 * c₂ := by
    dsimp [c₂]
    have hq_lo : 4 * θ₀ / (1415 / 1000 : ℝ) < 4 * θ₀ / √2 :=
      div_lt_div_of_pos_left (by linarith) (by positivity) hsqrt2_hi
    nlinarith
  have h2c2_hi : 2 * c₂ < 2 := by
    dsimp [c₂]
    have hq_hi : 4 * θ₀ / √2 < 4 * θ₀ / (1414 / 1000 : ℝ) :=
      div_lt_div_of_pos_left (by linarith) (by positivity) hsqrt2_lo
    nlinarith
  have hd2_0 : arccosSqDeriv2 0 = 2 := by simp [arccosSqDeriv2, Real.arccos_zero]
  have hd2_half : arccosSqDeriv2 (1 / 2) < 2 * c₂ := by
    have h12 : Real.arccos (1 / 2) = π / 3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    have hsq34 : √(1 - (1 / 2 : ℝ) ^ 2) = √3 / 2 := by
      rw [show (1 - (1 / 2 : ℝ) ^ 2 : ℝ) = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt3_hi : √3 < (174 / 100 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have hsqrt3_pos : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
    have hval : arccosSqDeriv2 (1 / 2) = 8 / 3 - 8 * π / (9 * √3) := by
      simp only [arccosSqDeriv2]; rw [h12, hsq34]; field_simp; ring
    have hquot : 8 * (314 / 100 : ℝ) / (9 * (174 / 100)) < 8 * π / (9 * √3) :=
      div_lt_div₀ (by linarith) (by linarith) (by positivity) (by linarith)
    linarith
  have hcont_d2 : ContinuousOn arccosSqDeriv2 (Icc (0 : ℝ) (1 / 2)) := by
    refine ContinuousOn.div ?_ ?_ fun x hx ↦ ?_
    · exact ((continuous_const.sub (continuous_id.pow 2)).sqrt.sub
        (continuous_id.mul Real.continuous_arccos)).continuousOn.const_mul 2
    · exact ((continuous_const.sub (continuous_id.pow 2)).mul
        (continuous_const.sub (continuous_id.pow 2)).sqrt).continuousOn
    · have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      exact mul_ne_zero hpos.ne' (Real.sqrt_pos.2 hpos).ne'
  obtain ⟨uStar, huStar_mem, huStar_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hcont_d2 ⟨hd2_half.le, hd2_0 ▸ h2c2_hi.le⟩
  have huStar_pos : 0 < uStar := by
    rcases huStar_mem.1.eq_or_lt with h0 | hpos
    · exfalso; rw [← h0, hd2_0] at huStar_eq; linarith
    · exact hpos
  have huStar_lt : uStar < 1 / 2 := by
    rcases huStar_mem.2.eq_or_lt with h12 | hlt
    · exfalso; rw [h12] at huStar_eq; linarith
    · exact hlt
  have huStar_Ioo : uStar ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hD_cont : ContinuousOn D (Icc (-1 : ℝ) 1) :=
    ((Real.continuous_arccos.pow 2).sub
      ((continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_const.mul (continuous_id.pow 2)))).continuousOn
  have hD1_cont : ContinuousOn D1 (Ioo (-1 : ℝ) 1) := by
    refine ContinuousOn.sub ?_
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn)
    refine ContinuousOn.div (Real.continuous_arccos.continuousOn.const_mul (-2))
      (continuous_const.sub (continuous_id.pow 2)).sqrt.continuousOn fun t ht ↦ ?_
    exact (Real.sqrt_pos.2 (one_sub_sq_pos_of_mem_Ioo ht)).ne'
  have hD_hasDeriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt D (D1 x) x := fun x hx ↦ by
    have hP : HasDerivAt P (c₁ + 2 * c₂ * x) x := by
      convert (((hasDerivAt_const x c₀).add ((hasDerivAt_id x).const_mul c₁)).add
        (((hasDerivAt_id x).pow 2).const_mul c₂)) using 1
      · ext t; simp [P]
      · simp; ring
    exact (hasDerivAt_arccosSq hx).sub hP
  have hD1_hasDeriv : ∀ x ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt D1 (arccosSqDeriv2 x - 2 * c₂) x := fun x hx ↦ by
    have hP1 : HasDerivAt (fun t : ℝ ↦ c₁ + 2 * c₂ * t) (2 * c₂) x := by
      convert ((hasDerivAt_const x c₁).add ((hasDerivAt_id x).const_mul (2 * c₂))) using 1
      · ext t; simp
      · simp
    exact (hasDerivAt_arccosSqDeriv1 hx).sub hP1
  have hD_neg13 : D (-1 / 3) = 0 := by dsimp [D, P, arccosSq, θ₀, c₀, c₁, c₂]; ring
  have hD_one : D 1 = 0 := by
    dsimp [D, P, arccosSq]; rw [Real.arccos_one]; dsimp [θ₀, c₀, c₁, c₂]; ring
  have hD1_neg13 : D1 (-1 / 3) = 0 := by
    have hsq89 : √(1 - (-1 / 3 : ℝ) ^ 2) = 2 * √2 / 3 := by
      rw [show (1 - (-1 / 3 : ℝ) ^ 2 : ℝ) = (2 / 3) ^ 2 * 2 by norm_num,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
      ring
    dsimp [D1, arccosSqDeriv1]; rw [hsq89]
    change -2 * θ₀ / (2 * √2 / 3) - (c₁ + 2 * c₂ * (-1 / 3)) = 0
    dsimp [c₁]; field_simp; ring
  have hD1_mono_left : StrictMonoOn D1 (Ioo (-1 : ℝ) uStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-1) uStar)
      (hD1_cont.mono (Ioo_subset_Ioo le_rfl huStar_Ioo.2.le)) fun x hx ↦ ?_
    rw [interior_Ioo] at hx
    have hxIoo : x ∈ Ioo (-1 : ℝ) 1 := ⟨hx.1, hx.2.trans huStar_Ioo.2⟩
    rw [(hD1_hasDeriv x hxIoo).deriv]
    have hgt := arccosSqDeriv2_strictAntiOn hxIoo huStar_Ioo hx.2
    linarith
  have hD_nonneg_left : ∀ x ∈ Icc (-1 : ℝ) uStar, 0 ≤ D x := by
    intro x hx
    rcases lt_trichotomy x (-1 / 3) with hlt | rfl | hgt
    · have hanti : AntitoneOn D (Icc x (-1 / 3)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x (-1 / 3))
          (hD_cont.mono (Icc_subset_Icc hx.1 (by norm_num)))
          (fun t ht ↦ by
            rw [interior_Icc] at ht
            exact (hD_hasDeriv t
              ⟨hx.1.trans_lt ht.1, by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt)
          fun t ht ↦ ?_
        rw [interior_Icc] at ht
        have htIoo : t ∈ Ioo (-1 : ℝ) 1 := ⟨hx.1.trans_lt ht.1, by linarith [ht.2]⟩
        rw [(hD_hasDeriv t htIoo).deriv]
        have hlt_d1 := hD1_mono_left ⟨htIoo.1, by linarith [ht.2, huStar_pos]⟩
          ⟨by norm_num, by linarith [huStar_pos]⟩ ht.2
        linarith
      have hle := hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
      linarith
    · exact hD_neg13.ge
    · have hmono : MonotoneOn D (Icc (-1 / 3) x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc (-1 / 3) x)
          (hD_cont.mono (Icc_subset_Icc (by norm_num) (hx.2.trans huStar_Ioo.2.le)))
          (fun t ht ↦ by
            rw [interior_Icc] at ht
            exact (hD_hasDeriv t ⟨by linarith [ht.1], lt_of_lt_of_le ht.2
              (hx.2.trans huStar_Ioo.2.le)⟩).differentiableAt.differentiableWithinAt)
          fun t ht ↦ ?_
        rw [interior_Icc] at ht
        have htIoo : t ∈ Ioo (-1 : ℝ) 1 :=
          ⟨by linarith [ht.1], lt_of_lt_of_le ht.2 (hx.2.trans huStar_Ioo.2.le)⟩
        rw [(hD_hasDeriv t htIoo).deriv]
        have hgt_d1 := hD1_mono_left ⟨by norm_num, by linarith [huStar_pos]⟩
          ⟨htIoo.1, lt_of_lt_of_le ht.2 hx.2⟩ ht.1
        linarith
      have hle := hmono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le
      linarith
  have hD_uStar : 0 ≤ D uStar := hD_nonneg_left uStar ⟨huStar_Ioo.1.le, le_rfl⟩
  have hD1_anti_right : StrictAntiOn D1 (Ioo uStar 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo uStar 1)
      (hD1_cont.mono (Ioo_subset_Ioo huStar_Ioo.1.le le_rfl)) fun x hx ↦ ?_
    rw [interior_Ioo] at hx
    have hxIoo : x ∈ Ioo (-1 : ℝ) 1 := ⟨huStar_Ioo.1.trans hx.1, hx.2⟩
    rw [(hD1_hasDeriv x hxIoo).deriv]
    have hlt := arccosSqDeriv2_strictAntiOn huStar_Ioo hxIoo hx.1
    linarith
  have hD_nonneg : 0 ≤ D u := by
    rcases le_or_gt u uStar with hle | hgt
    · exact hD_nonneg_left u ⟨hu.1, hle⟩
    · rcases eq_or_lt_of_le hu.2 with rfl | hlt1
      · exact hD_one.ge
      · have huIoo : u ∈ Ioo uStar 1 := ⟨hgt, hlt1⟩
        by_cases hd1 : 0 ≤ D1 u
        · have hmono : MonotoneOn D (Icc uStar u) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc uStar u)
              (hD_cont.mono (Icc_subset_Icc huStar_Ioo.1.le hu.2))
              (fun t ht ↦ by
                rw [interior_Icc] at ht
                exact (hD_hasDeriv t ⟨huStar_Ioo.1.trans ht.1,
                  ht.2.trans hlt1⟩).differentiableAt.differentiableWithinAt)
              fun t ht ↦ ?_
            rw [interior_Icc] at ht
            rw [(hD_hasDeriv t ⟨huStar_Ioo.1.trans ht.1, ht.2.trans hlt1⟩).deriv]
            have hgt_d1 := hD1_anti_right ⟨ht.1, ht.2.trans hlt1⟩ huIoo ht.2
            linarith
          have hle_u := hmono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le
          linarith
        · push Not at hd1
          have hanti : AntitoneOn D (Icc u 1) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc u 1)
              (hD_cont.mono (Icc_subset_Icc (huStar_Ioo.1.le.trans hgt.le) le_rfl))
              (fun t ht ↦ by
                rw [interior_Icc] at ht
                exact (hD_hasDeriv t ⟨huStar_Ioo.1.trans (hgt.trans ht.1),
                  ht.2⟩).differentiableAt.differentiableWithinAt)
              fun t ht ↦ ?_
            rw [interior_Icc] at ht
            rw [(hD_hasDeriv t ⟨huStar_Ioo.1.trans (hgt.trans ht.1), ht.2⟩).deriv]
            have hlt_d1 := hD1_anti_right huIoo ⟨hgt.trans ht.1, ht.2⟩ ht.1
            linarith
          have hle_u := hanti ⟨le_rfl, hlt1.le⟩ ⟨hlt1.le, le_rfl⟩ hlt1.le
          linarith
  dsimp [D, P, arccosSq] at hD_nonneg
  linarith

/-! ### 2. Example 1.8.2: Spherical Fréchet Functional and Geodesic Arc Midpoint -/

/-- **Example 1.8.2 (Spherical Fréchet functional)**: on `GeodesicUnitSphere E` for any real
inner product space `E`,
`ProbabilityTheory.frechetSqFun P q = ∫ x, Real.arccos ⟪x.toVec, q.toVec⟫_ℝ ^ 2 ∂P`. -/
theorem frechetSqFun_geodesicUnitSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : Measure (GeodesicUnitSphere E)) (q : GeodesicUnitSphere E) :
    ProbabilityTheory.frechetSqFun P q = ∫ x, Real.arccos ⟪x.toVec, q.toVec⟫_ℝ ^ 2 ∂P := by
  rw [frechetSqFun_eq_integral_dist_sq]
  simp only [dist_geodesicUnitSphere_eq_arccos]

private lemma continuous_geoS2_lon : Continuous (fun t : ℝ ↦ geoS2 0 t) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨min ε π, lt_min hε Real.pi_pos, fun y hy ↦ ?_⟩
  rw [Real.dist_eq, lt_min_iff] at hy
  rw [dist_geoS2]
  simp only [Real.sin_zero, zero_mul, Real.cos_zero, mul_one, one_mul, zero_add]
  rw [← Real.cos_abs (y - x), Real.arccos_cos (abs_nonneg _) hy.2.le]
  exact hy.1

/-- **Example 1.8.2 (Spherical geodesic arc Fréchet mean)**: for the uniform arc-length
probability measure `P_arc` on `t ↦ geoS2 0 t` over `[-L / 2, L / 2]` (`0 < L ≤ π`), the geodesic
midpoint `geoS2 0 0` is the **unique** global Fréchet mean on `GeodesicUnitSphere E3`, with
`frechetMeanSet P_arc = {geoS2 0 0}` and `frechetSqFun P_arc (geoS2 0 0) = L ^ 2 / 12`. -/
theorem example_spherical_frechet_functional {L : ℝ} (hL0 : 0 < L) (hLπ : L ≤ π) :
    let P_arc : Measure (GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3))) :=
      Measure.map (fun t : ℝ ↦ geoS2 0 t)
        ((ENNReal.ofReal L)⁻¹ • volume.restrict (Set.Icc (-L / 2) (L / 2)))
    IsProbabilityMeasure P_arc ∧
    ProbabilityTheory.IsFrechetMean P_arc (geoS2 0 0) ∧
    (∀ a : GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)),
      ProbabilityTheory.IsFrechetMean P_arc a → a = geoS2 0 0) ∧
    ProbabilityTheory.frechetMeanSet P_arc = {geoS2 0 0} ∧
    ProbabilityTheory.frechetSqFun P_arc (geoS2 0 0) = L ^ 2 / 12 := by
  intro P_arc
  have hprob : IsProbabilityMeasure P_arc := ⟨by
    dsimp only [P_arc]
    rw [Measure.map_apply continuous_geoS2_lon.measurable .univ, Set.preimage_univ,
      smul_apply, Measure.restrict_apply_univ, Real.volume_Icc,
      show L / 2 - -L / 2 = L by ring, smul_eq_mul,
      ENNReal.inv_mul_cancel (by simp [hL0]) ENNReal.ofReal_ne_top]⟩
  have hF_eq : ∀ z : GeodesicUnitSphere E3,
      ProbabilityTheory.frechetSqFun P_arc z =
        L⁻¹ * ∫ t in (-L / 2)..(L / 2), dist (geoS2 0 t) z ^ 2 :=
    fun z ↦ by
      dsimp only [P_arc]
      rw [frechetSqFun_eq_integral_dist_sq,
        integral_map (f := fun x ↦ dist x z ^ 2) continuous_geoS2_lon.measurable.aemeasurable
          (((continuous_id.dist continuous_const).pow 2).measurable.aestronglyMeasurable),
        integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hL0.le, smul_eq_mul,
        intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
        ← integral_Icc_eq_integral_Ioo]
  have hval0 : ProbabilityTheory.frechetSqFun P_arc (geoS2 0 0) = L ^ 2 / 12 := by
    rw [hF_eq (geoS2 0 0)]
    have hcongr : EqOn (fun t : ℝ ↦ dist (geoS2 0 t) (geoS2 0 0) ^ 2)
        (fun t : ℝ ↦ (t - (-L / 2 + L / 2) / 2) ^ 2 * 1) (uIcc (-L / 2) (L / 2)) := by
      intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      have hdist : dist (geoS2 0 t) (geoS2 0 0) ^ 2 = t ^ 2 := by
        rw [dist_geoS2]
        simp only [Real.sin_zero, zero_mul, Real.cos_zero, mul_one, one_mul, zero_add, sub_zero]
        rcases le_total 0 t with ht0 | ht0
        · rw [Real.arccos_cos ht0 (by linarith [ht.2])]
        · rw [← Real.cos_neg t, Real.arccos_cos (by linarith) (by linarith [ht.1])]
          ring
      dsimp only; rw [hdist]; ring
    rw [intervalIntegral.integral_congr hcongr,
      (intervalWeightedSq_const_midpoint (by linarith : -L / 2 < L / 2) zero_lt_one).1]
    have hLne : L ≠ 0 := hL0.ne'
    have hsub : L / 2 - -L / 2 = L := by ring
    rw [hsub]; field_simp
  have hcont_q' (q' : GeodesicUnitSphere E3) :
      Continuous (fun t : ℝ ↦ dist (geoS2 0 t) q' ^ 2) :=
    ((continuous_geoS2_lon.dist continuous_const).pow 2)
  have hcont_neg (q' : GeodesicUnitSphere E3) :
      Continuous (fun t : ℝ ↦ dist (geoS2 0 (-t)) q' ^ 2) :=
    ((continuous_geoS2_lon.comp continuous_neg).dist continuous_const).pow 2
  have hsum_int (q' : GeodesicUnitSphere E3) :
      ∫ t in (-L / 2)..(L / 2), dist (geoS2 0 t) q' ^ 2 =
        ∫ t in (0 : ℝ)..(L / 2), (dist (geoS2 0 (-t)) q' ^ 2 + dist (geoS2 0 t) q' ^ 2) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hcont_q' q').intervalIntegrable (-L / 2) 0) ((hcont_q' q').intervalIntegrable 0 (L / 2))
    have hrefl : ∫ t in (-L / 2)..0, dist (geoS2 0 t) q' ^ 2 =
        ∫ t in (0 : ℝ)..(L / 2), dist (geoS2 0 (-t)) q' ^ 2 := by
      simpa [neg_zero, neg_div, neg_neg] using
        intervalIntegral.integral_comp_neg (fun t : ℝ ↦ dist (geoS2 0 (-t)) q' ^ 2)
          (a := -L / 2) (b := 0)
    rw [← hsplit, hrefl, ← intervalIntegral.integral_add
      ((hcont_neg q').intervalIntegrable 0 (L / 2)) ((hcont_q' q').intervalIntegrable 0 (L / 2))]
  have hpt (q' : GeodesicUnitSphere E3) : ∀ t ∈ Icc (0 : ℝ) (L / 2),
      2 * t ^ 2 ≤ dist (geoS2 0 (-t)) q' ^ 2 + dist (geoS2 0 t) q' ^ 2 := fun t ht ↦ by
    have h2t : dist (geoS2 0 t) (geoS2 0 (-t)) = 2 * t := by
      rw [dist_geoS2]
      simp only [Real.sin_zero, zero_mul, Real.cos_zero, mul_one, one_mul, zero_add, sub_neg_eq_add]
      rw [show t + t = 2 * t by ring, Real.arccos_cos (by linarith [ht.1]) (by linarith [ht.2])]
    have htri : 2 * t ≤ dist (geoS2 0 (-t)) q' + dist (geoS2 0 t) q' := by
      have htr := dist_triangle (geoS2 0 t) q' (geoS2 0 (-t))
      rw [h2t, dist_comm q' (geoS2 0 (-t))] at htr
      linarith
    have hsq : (2 * t) ^ 2 ≤ (dist (geoS2 0 (-t)) q' + dist (geoS2 0 t) q') ^ 2 :=
      pow_le_pow_left₀ (by linarith [ht.1]) htri 2
    nlinarith [sq_nonneg (dist (geoS2 0 (-t)) q' - dist (geoS2 0 t) q'), hsq]
  have hmono_int (q' : GeodesicUnitSphere E3) :
      ∫ t in (0 : ℝ)..(L / 2), 2 * t ^ 2 ≤
        ∫ t in (0 : ℝ)..(L / 2), (dist (geoS2 0 (-t)) q' ^ 2 + dist (geoS2 0 t) q' ^ 2) :=
    intervalIntegral.integral_mono_on (μ := volume) (by linarith : (0 : ℝ) ≤ L / 2)
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 (L / 2))
      (((hcont_neg q').add (hcont_q' q')).intervalIntegrable 0 (L / 2)) (hpt q')
  have hquad : ∫ t in (0 : ℝ)..(L / 2), 2 * t ^ 2 = L ^ 3 / 12 := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) (L / 2),
        HasDerivAt (fun s : ℝ ↦ 2 * s ^ 3 / 3) (2 * t ^ 2) t := fun t _ ↦ by
      convert (((hasDerivAt_id t).pow 3).const_mul 2).div_const 3 using 1
      · ext s; simp
      · simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 (L / 2))]
    ring
  have hmean : ProbabilityTheory.IsFrechetMean P_arc (geoS2 0 0) :=
    ProbabilityTheory.isFrechetMean_iff.2 fun q' ↦ by
      rw [hval0, hF_eq q', hsum_int q']
      have hge_int : L ^ 3 / 12 ≤
          ∫ t in (0 : ℝ)..(L / 2), (dist (geoS2 0 (-t)) q' ^ 2 + dist (geoS2 0 t) q' ^ 2) := by
        rw [← hquad]; exact hmono_int q'
      have hmul := mul_le_mul_of_nonneg_left hge_int (inv_nonneg.2 hL0.le)
      have hLne : L ≠ 0 := hL0.ne'
      have hrhs : L⁻¹ * (L ^ 3 / 12) = L ^ 2 / 12 := by field_simp
      linarith
  have huniq : ∀ a : GeodesicUnitSphere E3,
      ProbabilityTheory.IsFrechetMean P_arc a → a = geoS2 0 0 := fun a ha ↦ by
    have hle_a := (ProbabilityTheory.isFrechetMean_iff.1 ha) (geoS2 0 0)
    rw [hval0, hF_eq a, hsum_int a] at hle_a
    have hle_int : ∫ t in (0 : ℝ)..(L / 2),
        (dist (geoS2 0 (-t)) a ^ 2 + dist (geoS2 0 t) a ^ 2) ≤ L ^ 3 / 12 := by
      have hm := mul_le_mul_of_nonneg_left hle_a hL0.le
      have hLne : L ≠ 0 := hL0.ne'
      have hlhs : L * (L⁻¹ * ∫ t in (0 : ℝ)..(L / 2),
          (dist (geoS2 0 (-t)) a ^ 2 + dist (geoS2 0 t) a ^ 2)) =
          ∫ t in (0 : ℝ)..(L / 2), (dist (geoS2 0 (-t)) a ^ 2 + dist (geoS2 0 t) a ^ 2) := by
        rw [← mul_assoc, mul_inv_cancel₀ hLne, one_mul]
      have hrhs : L * (L ^ 2 / 12) = L ^ 3 / 12 := by ring
      linarith
    let g : ℝ → ℝ := fun t ↦ dist (geoS2 0 (-t)) a ^ 2 + dist (geoS2 0 t) a ^ 2 - 2 * t ^ 2
    have hg_cont : Continuous g :=
      ((hcont_neg a).add (hcont_q' a)).sub (continuous_const.mul (continuous_id.pow 2))
    have hg_nn : ∀ t ∈ Icc (0 : ℝ) (L / 2), 0 ≤ g t := fun t ht ↦ sub_nonneg.2 (hpt a t ht)
    have hg_int0 : ∫ t in (0 : ℝ)..(L / 2), g t = 0 := by
      dsimp only [g]
      rw [intervalIntegral.integral_sub
        (f := fun t : ℝ ↦ dist (geoS2 0 (-t)) a ^ 2 + dist (geoS2 0 t) a ^ 2)
        (g := fun t : ℝ ↦ 2 * t ^ 2)
        (((hcont_neg a).add (hcont_q' a)).intervalIntegrable 0 (L / 2))
        ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 (L / 2)), hquad]
      exact le_antisymm (sub_nonpos.2 hle_int) (sub_nonneg.2 (hquad ▸ hmono_int a))
    have hg0 : g 0 = 0 := Measure.eqOn_Icc_of_ae_eq (μ := volume) (by linarith : (0 : ℝ) ≠ L / 2)
      ((Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := 0) (b := L / 2))).symm ▸
        (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (by linarith)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hg_nn t ⟨ht.1.le, ht.2⟩)
          (hg_cont.intervalIntegrable 0 (L / 2))).1 hg_int0)
      hg_cont.continuousOn continuousOn_const ⟨le_rfl, by linarith⟩
    have hd0 : dist (geoS2 0 0) a ^ 2 = 0 := by
      dsimp [g] at hg0
      simp only [neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero] at hg0
      linarith
    exact (dist_eq_zero.1 (sq_eq_zero_iff.1 hd0)).symm
  refine ⟨hprob, hmean, huniq, ?_, hval0⟩
  ext x
  rw [← ProbabilityTheory.isFrechetMean_iff_mem_frechetMeanSet, Set.mem_singleton_iff]
  exact ⟨huniq x, fun hx ↦ hx ▸ hmean⟩

/-! ### 3. Example 8.5: Antipodal Pair (Intrinsic vs. Extrinsic Centroids) -/

/-- **Example 8.5 (Antipodal pair: intrinsic vs. extrinsic centroids)**: for `x₁ = geoS2 0 0` and
`x₂ = -x₁` with equal weights `1 / 2`, every point on the orthogonal great circle
`⟪a.toVec, x₁.toVec⟫_ℝ = 0` is a Fréchet mean with `quantizationError 1 P = π ^ 2 / 4`, the
weighted Euclidean mean vanishes (so radial projection is undefined), and
`quantizationError 2 P = 0` is attained by `{x₁, x₂}`. -/
theorem example_antipodal_pair :
    let _ := Classical.decEq (GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)))
    let x₁ := geoS2 0 0
    let x₂ := -x₁
    let P : Measure (GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3))) :=
      ∑ i : Fin 2, ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (![x₁, x₂] i)
    (∀ a : GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)),
      dist x₁ a + dist x₂ a = π ∧
      ProbabilityTheory.frechetSqFun P a =
        (1 / 2) * dist x₁ a ^ 2 + (1 / 2) * (π - dist x₁ a) ^ 2 ∧
      π ^ 2 / 4 ≤ ProbabilityTheory.frechetSqFun P a ∧
      (ProbabilityTheory.IsFrechetMean P a ↔ ⟪a.toVec, x₁.toVec⟫_ℝ = 0)) ∧
    ProbabilityTheory.IsFrechetMean P (geoS2 0 (π / 2)) ∧
    ProbabilityTheory.IsFrechetMean P (geoS2 0 (-π / 2)) ∧
    geoS2 0 (π / 2) ≠ geoS2 0 (-π / 2) ∧
    (∀ q : GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)),
      ProbabilityTheory.frechetMeanSet P ≠ {q}) ∧
    ProbabilityTheory.quantizationError 1 P = π ^ 2 / 4 ∧
    (1 / 2 : ℝ) • x₁.toVec + (1 / 2 : ℝ) • x₂.toVec = 0 ∧
    ProbabilityTheory.IsOptimalNMeans 2 P {x₁, x₂} ∧
    ProbabilityTheory.quantizationError 2 P = 0 := by
  classical
  intro _ x₁ x₂ P
  have hF_form : ∀ a : GeodesicUnitSphere E3,
      ProbabilityTheory.frechetSqFun P a =
        (1 / 2) * dist x₁ a ^ 2 + (1 / 2) * (π - dist x₁ a) ^ 2 := fun a ↦ by
    dsimp [P]
    rw [frechetSqFun_finset_dirac _ _ (fun _ _ ↦ by norm_num), Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, x₂, dist_geodesicUnitSphere_neg_left]
  have hF_sq : ∀ a : GeodesicUnitSphere E3,
      ProbabilityTheory.frechetSqFun P a = π ^ 2 / 4 + (dist x₁ a - π / 2) ^ 2 := fun a ↦ by
    rw [hF_form a]; ring
  have hF_ge : ∀ a : GeodesicUnitSphere E3,
      π ^ 2 / 4 ≤ ProbabilityTheory.frechetSqFun P a := fun a ↦ by
    rw [hF_sq a]; linarith [sq_nonneg (dist x₁ a - π / 2)]
  have hmean_iff : ∀ a : GeodesicUnitSphere E3,
      ProbabilityTheory.IsFrechetMean P a ↔ ⟪a.toVec, x₁.toVec⟫_ℝ = 0 := by
    intro a
    rw [ProbabilityTheory.isFrechetMean_iff]
    constructor
    · intro hmin
      have hle := hmin (geoS2 0 (π / 2))
      have hval_pi2 : ProbabilityTheory.frechetSqFun P (geoS2 0 (π / 2)) = π ^ 2 / 4 := by
        rw [hF_sq]
        have hd : dist x₁ (geoS2 0 (π / 2)) = π / 2 := by
          dsimp [x₁]; rw [dist_geoS2]
          simp [Real.cos_neg, Real.arccos_zero]
        rw [hd]; ring
      rw [hF_sq, hval_pi2] at hle
      have hsq0 : (dist x₁ a - π / 2) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      have hd_eq : dist x₁ a = π / 2 := sub_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
      rw [dist_geodesicUnitSphere_eq_arccos, real_inner_comm] at hd_eq
      have hcos := congrArg Real.cos hd_eq
      have hin := inner_geodesicUnitSphere_mem_Icc a x₁
      rw [Real.cos_arccos hin.1 hin.2, Real.cos_pi_div_two] at hcos
      exact hcos
    · intro horth q'
      have hd_eq : dist x₁ a = π / 2 := by
        rw [dist_geodesicUnitSphere_eq_arccos, real_inner_comm, horth, Real.arccos_zero]
      rw [hF_sq a, hd_eq]
      linarith [hF_ge q', show π ^ 2 / 4 + (π / 2 - π / 2) ^ 2 = π ^ 2 / 4 by ring]
  have hm1 : ProbabilityTheory.IsFrechetMean P (geoS2 0 (π / 2)) := (hmean_iff _).2 <| by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [x₁]
  have hm2 : ProbabilityTheory.IsFrechetMean P (geoS2 0 (-π / 2)) := (hmean_iff _).2 <| by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [x₁, neg_div, Real.cos_neg, Real.cos_pi_div_two]
  have hne_pts : geoS2 0 (π / 2) ≠ geoS2 0 (-π / 2) := fun h ↦ by
    have h1 := congrArg (fun z : GeodesicUnitSphere E3 ↦ z.toVec 1) h
    simp only [geoS2_toVec, geographicalCoordVec_apply_one, Real.cos_zero, mul_one,
      neg_div, Real.sin_neg, Real.sin_pi_div_two] at h1
    linarith
  have hnot_sing : ∀ q : GeodesicUnitSphere E3, ProbabilityTheory.frechetMeanSet P ≠ {q} := by
    intro q heq
    have h1 : geoS2 0 (π / 2) ∈ ({q} : Set _) :=
      heq ▸ ProbabilityTheory.isFrechetMean_iff_mem_frechetMeanSet.1 hm1
    have h2 : geoS2 0 (-π / 2) ∈ ({q} : Set _) :=
      heq ▸ ProbabilityTheory.isFrechetMean_iff_mem_frechetMeanSet.1 hm2
    exact hne_pts ((mem_singleton_iff.1 h1).trans (mem_singleton_iff.1 h2).symm)
  have hval_pi2 : ProbabilityTheory.frechetSqFun P (geoS2 0 (π / 2)) = π ^ 2 / 4 := by
    rw [hF_sq]
    have hd : dist x₁ (geoS2 0 (π / 2)) = π / 2 := by
      dsimp [x₁]; rw [dist_geoS2]
      simp [Real.cos_neg, Real.arccos_zero]
    rw [hd]; ring
  have hq1 : ProbabilityTheory.quantizationError 1 P = π ^ 2 / 4 :=
    quantizationError_one_eq_of_ge_and_eq hF_ge hval_pi2
  have hextr : (1 / 2 : ℝ) • x₁.toVec + (1 / 2 : ℝ) • x₂.toVec = 0 := by
    dsimp [x₂]; rw [GeodesicUnitSphere.toVec_neg, smul_neg, add_neg_cancel]
  have hα2_ne : ({x₁, x₂} : Finset _).Nonempty := by simp
  have hα2_card : ({x₁, x₂} : Finset _).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have hα2_dist : ProbabilityTheory.distortionError P {x₁, x₂} = 0 := by
    dsimp [P]
    rw [distortionError_finset_dirac _ _ (fun _ _ ↦ by norm_num) _ _ hα2_ne, Fin.sum_univ_two]
    have hd1 : pointSetDist {x₁, x₂} hα2_ne x₁ = 0 :=
      le_antisymm ((pointSetDist_le hα2_ne (by simp) x₁).trans_eq (dist_self x₁))
        (pointSetDist_nonneg hα2_ne x₁)
    have hd2 : pointSetDist {x₁, x₂} hα2_ne x₂ = 0 :=
      le_antisymm ((pointSetDist_le hα2_ne (by simp) x₂).trans_eq (dist_self x₂))
        (pointSetDist_nonneg hα2_ne x₂)
    simp [hd1, hd2]
  have hq2 : ProbabilityTheory.quantizationError 2 P = 0 :=
    le_antisymm ((ProbabilityTheory.quantizationError_le_distortionError hα2_ne hα2_card).trans_eq
      hα2_dist) (ProbabilityTheory.quantizationError_nonneg 2 P)
  exact ⟨fun a ↦ ⟨dist_geodesicUnitSphere_add_neg_left x₁ a, hF_form a, hF_ge a, hmean_iff a⟩,
    hm1, hm2, hne_pts, hnot_sing, hq1, hextr,
    ProbabilityTheory.isOptimalNMeans_iff_distortionError_eq_quantizationError.2
      ⟨hα2_ne, hα2_card, hα2_dist.trans hq2.symm⟩, hq2⟩

/-! ### 4. Example 8.6: Three Equally Spaced Equatorial Points and Erratum -/

private lemma cos_two_pi_div_three : Real.cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring

private lemma sin_two_pi_div_three : Real.sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * π / 3) = -1 / 2 := by
  rw [show 4 * π / 3 = 2 * π - 2 * π / 3 by ring, Real.cos_two_pi_sub, cos_two_pi_div_three]

private lemma sin_four_pi_div_three : Real.sin (4 * π / 3) = -√3 / 2 := by
  rw [show 4 * π / 3 = 2 * π - 2 * π / 3 by ring, Real.sin_two_pi_sub, sin_two_pi_div_three]; ring

private lemma three_equatorial_inner_props (a : GeodesicUnitSphere E3) :
    let x : Fin 3 → GeodesicUnitSphere E3 := fun k ↦ geoS2 0 (2 * π * (k : ℝ) / 3)
    (∑ k : Fin 3, ⟪(x k).toVec, a.toVec⟫_ℝ = 0) ∧
    (∑ k : Fin 3, ⟪(x k).toVec, a.toVec⟫_ℝ ^ 2 ≤ 3 / 2) := by
  intro x
  have hnorm : a.toVec 0 ^ 2 + a.toVec 1 ^ 2 + a.toVec 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq a.toVec
    rw [GeodesicUnitSphere.norm_toVec, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    linarith
  have hu0 : ⟪(x 0).toVec, a.toVec⟫_ℝ = a.toVec 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [x]
  have hu1 : ⟪(x 1).toVec, a.toVec⟫_ℝ = (-1 / 2) * a.toVec 0 + (√3 / 2) * a.toVec 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [x, cos_two_pi_div_three, sin_two_pi_div_three]; ring
  have hu2 : ⟪(x 2).toVec, a.toVec⟫_ℝ = (-1 / 2) * a.toVec 0 - (√3 / 2) * a.toVec 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [x, Fin.val_two, Nat.cast_ofNat, geoS2_toVec, geographicalCoordVec_apply_zero,
      geographicalCoordVec_apply_one, geographicalCoordVec_apply_two, Real.cos_zero,
      Real.sin_zero, one_mul, RCLike.inner_apply, conj_trivial]
    rw [show 2 * π * 2 / 3 = 4 * π / 3 by ring, cos_four_pi_div_three, sin_four_pi_div_three]
    ring
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hu0, hu1, hu2]
  refine ⟨by ring, ?_⟩
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsum_sq : a.toVec 0 ^ 2 +
      ((-1 / 2) * a.toVec 0 + (√3 / 2) * a.toVec 1) ^ 2 +
      ((-1 / 2) * a.toVec 0 - (√3 / 2) * a.toVec 1) ^ 2 =
      (3 / 2) * (a.toVec 0 ^ 2 + a.toVec 1 ^ 2) := by
    calc a.toVec 0 ^ 2 +
          ((-1 / 2) * a.toVec 0 + (√3 / 2) * a.toVec 1) ^ 2 +
          ((-1 / 2) * a.toVec 0 - (√3 / 2) * a.toVec 1) ^ 2
        = (3 / 2) * a.toVec 0 ^ 2 + (√3 ^ 2 / 2) * a.toVec 1 ^ 2 := by ring
      _ = (3 / 2) * (a.toVec 0 ^ 2 + a.toVec 1 ^ 2) := by rw [hsq3]; ring
  rw [hsum_sq]
  nlinarith [sq_nonneg (a.toVec 2)]

private lemma dist_three_equatorial_pair {i j : Fin 3} (hij : i ≠ j) :
    dist (geoS2 0 (2 * π * (i : ℝ) / 3)) (geoS2 0 (2 * π * (j : ℝ) / 3)) = 2 * π / 3 := by
  rw [dist_geoS2]
  simp only [Real.sin_zero, zero_mul, Real.cos_zero, mul_one, one_mul, zero_add]
  have hcos : Real.cos (2 * π * (i : ℝ) / 3 - 2 * π * (j : ℝ) / 3) = -1 / 2 := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    · rw [show 2 * π * 0 / 3 - 2 * π * 1 / 3 = -(2 * π / 3) by ring,
        Real.cos_neg, cos_two_pi_div_three]
    · rw [show 2 * π * 0 / 3 - 2 * π * 2 / 3 = -(4 * π / 3) by ring,
        Real.cos_neg, cos_four_pi_div_three]
    · rw [show 2 * π * 1 / 3 - 2 * π * 0 / 3 = 2 * π / 3 by ring,
        cos_two_pi_div_three]
    · rw [show 2 * π * 1 / 3 - 2 * π * 2 / 3 = -(2 * π / 3) by ring,
        Real.cos_neg, cos_two_pi_div_three]
    · rw [show 2 * π * 2 / 3 - 2 * π * 0 / 3 = 4 * π / 3 by ring,
        cos_four_pi_div_three]
    · rw [show 2 * π * 2 / 3 - 2 * π * 1 / 3 = 2 * π / 3 by ring,
        cos_two_pi_div_three]
  rw [hcos, ← cos_two_pi_div_three,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- **Example 8.6 (Three equally spaced equatorial points)**: for `x k = geoS2 0 (2 * π * k / 3)`
(`k : Fin 3`) with equal weights `1 / 3`, `quantizationError 1 P = π ^ 2 / 4` (attained at the North
and South poles), `quantizationError 2 P = 2 * π ^ 2 / 27` (attained by `{x 0, -x 0}`), and
`quantizationError 3 P = 0` (attained by `{x 0, x 1, x 2}`). -/
theorem example_three_equatorial_points :
    let _ := Classical.decEq (GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)))
    let x : Fin 3 → GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)) :=
      fun k ↦ geoS2 0 (2 * π * (k : ℝ) / 3)
    let P : Measure (GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3))) :=
      ∑ k : Fin 3, ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac (x k)
    (∀ a : GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)),
      π ^ 2 / 4 ≤ ProbabilityTheory.frechetSqFun P a) ∧
    ProbabilityTheory.IsFrechetMean P (geoS2 (π / 2) 0) ∧
    ProbabilityTheory.IsFrechetMean P (geoS2 (-π / 2) 0) ∧
    ProbabilityTheory.quantizationError 1 P = π ^ 2 / 4 ∧
    ProbabilityTheory.IsOptimalNMeans 2 P {x 0, -x 0} ∧
    ProbabilityTheory.quantizationError 2 P = 2 * π ^ 2 / 27 ∧
    ProbabilityTheory.IsOptimalNMeans 3 P {x 0, x 1, x 2} ∧
    ProbabilityTheory.quantizationError 3 P = 0 := by
  classical
  intro _ x P
  have : Nonempty (GeodesicUnitSphere E3) := ⟨geoS2 0 0⟩
  have hF_ge : ∀ a : GeodesicUnitSphere E3, π ^ 2 / 4 ≤ ProbabilityTheory.frechetSqFun P a := by
    intro a
    dsimp [P]
    rw [frechetSqFun_finset_dirac _ _ (fun _ _ ↦ by norm_num), ← Finset.mul_sum]
    have h0Ioo : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have htan : ∀ k : Fin 3,
        π ^ 2 / 4 - π * ⟪(x k).toVec, a.toVec⟫_ℝ ≤ dist (x k) a ^ 2 := fun k ↦ by
      have hb := (arccosSq_tangent_bound h0Ioo (inner_geodesicUnitSphere_mem_Icc (x k) a)).1
      dsimp [arccosSq, arccosSqDeriv1] at hb
      rw [Real.arccos_zero] at hb
      norm_num at hb
      rw [dist_geodesicUnitSphere_eq_arccos]
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ htan k
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, (three_equatorial_inner_props a).1] at hsum
    linarith
  have hpole_val : ∀ sgn : ℝ, |sgn| = 1 →
      ProbabilityTheory.frechetSqFun P (geoS2 (sgn * (π / 2)) 0) = π ^ 2 / 4 := by
    intro sgn hsgn
    dsimp [P]
    rw [frechetSqFun_finset_dirac _ _ (fun _ _ ↦ by norm_num), Fin.sum_univ_three]
    have hd : ∀ k : Fin 3, dist (x k) (geoS2 (sgn * (π / 2)) 0) = π / 2 := fun k ↦ by
      rw [dist_geoS2]
      rcases abs_eq zero_le_one |>.1 hsgn with rfl | rfl <;> simp [Real.arccos_zero]
    rw [hd 0, hd 1, hd 2]; ring
  have hN : ProbabilityTheory.IsFrechetMean P (geoS2 (π / 2) 0) :=
    ProbabilityTheory.isFrechetMean_iff.2 fun q' ↦ by
      have hv := hpole_val 1 (by norm_num); simp only [one_mul] at hv; linarith [hF_ge q']
  have hS : ProbabilityTheory.IsFrechetMean P (geoS2 (-π / 2) 0) :=
    ProbabilityTheory.isFrechetMean_iff.2 fun q' ↦ by
      have hv := hpole_val (-1) (by norm_num)
      rw [show (-π / 2 : ℝ) = -1 * (π / 2) by ring, hv]
      exact hF_ge q'
  have hq1 : ProbabilityTheory.quantizationError 1 P = π ^ 2 / 4 :=
    quantizationError_one_eq_of_ge_and_eq hF_ge
      (by have hv := hpole_val 1 (by norm_num); simp only [one_mul] at hv; exact hv)
  have hα2_ne : ({x 0, -x 0} : Finset _).Nonempty := by simp
  have hα2_card : ({x 0, -x 0} : Finset _).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have hα2_dist : ProbabilityTheory.distortionError P {x 0, -x 0} = 2 * π ^ 2 / 27 := by
    dsimp [P]
    rw [distortionError_finset_dirac _ _ (fun _ _ ↦ by norm_num) _ _ hα2_ne, Fin.sum_univ_three]
    have hd0 : pointSetDist {x 0, -x 0} hα2_ne (x 0) = 0 :=
      le_antisymm ((pointSetDist_le hα2_ne (by simp) (x 0)).trans_eq (dist_self (x 0)))
        (pointSetDist_nonneg hα2_ne (x 0))
    have hdk : ∀ k : Fin 3, k ≠ 0 → pointSetDist {x 0, -x 0} hα2_ne (x k) = π / 3 := fun k hk ↦ by
      have hk0 : dist (x k) (x 0) = 2 * π / 3 := dist_three_equatorial_pair hk
      have hkn : dist (x k) (-x 0) = π / 3 := by
        rw [dist_comm, dist_geodesicUnitSphere_neg_left, dist_comm, hk0]; ring
      refine le_antisymm ((pointSetDist_le hα2_ne (by simp) (x k)).trans_eq hkn) ?_
      rw [pointSetDist_def]
      refine Finset.le_inf' hα2_ne _ fun b hb ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> linarith [Real.pi_pos]
    rw [hd0, hdk 1 (by decide), hdk 2 (by decide)]; ring
  have hq2 : ProbabilityTheory.quantizationError 2 P = 2 * π ^ 2 / 27 := by
    rw [← quantErrorOrder_two_eq_quantizationError]
    refine le_antisymm ?_ ((le_quantErrorOrder_iff (by norm_num)).2 fun α hα hcard ↦ ?_)
    · rw [quantErrorOrder_two_eq_quantizationError, ← hα2_dist]
      exact ProbabilityTheory.quantizationError_le_distortionError hα2_ne hα2_card
    · rw [distortionOrder_two_eq_distortionError]
      dsimp [P]
      rw [distortionError_finset_dirac _ _ (fun _ _ ↦ by norm_num) _ α hα, Fin.sum_univ_three]
      choose f hf_mem hf_eq using fun k : Fin 3 ↦ exists_mem_pointSetDist_eq hα (x k)
      have hpig : f 0 = f 1 ∨ f 0 = f 2 ∨ f 1 = f 2 := by
        by_contra hdistinct
        push Not at hdistinct
        have hsub : ({f 0, f 1, f 2} : Finset _) ⊆ α := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> exact hf_mem _
        have hcard3 : ({f 0, f 1, f 2} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hdistinct.2.2]
          · simp [hdistinct.1, hdistinct.2.1]
        have hle3 := Finset.card_le_card hsub
        omega
      have hpair_bound : ∀ {i j : Fin 3}, i ≠ j → f i = f j →
          2 * π ^ 2 / 9 ≤ dist (x i) (f i) ^ 2 + dist (x j) (f j) ^ 2 :=
        fun {i j} hij hfeq ↦ by
          have htri : 2 * π / 3 ≤ dist (x i) (f i) + dist (x j) (f j) := by
            have h1 : dist (x i) (x j) = 2 * π / 3 := dist_three_equatorial_pair hij
            have h2 := dist_triangle (x i) (f i) (x j)
            rw [hfeq, dist_comm (f j) (x j)] at h2
            rw [hfeq]
            linarith
          have hsq_tri : (2 * π / 3) ^ 2 ≤ (dist (x i) (f i) + dist (x j) (f j)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) htri 2
          nlinarith [sq_nonneg (dist (x i) (f i) - dist (x j) (f j)), hsq_tri]
      rw [hf_eq 0, hf_eq 1, hf_eq 2]
      rcases hpig with h01 | h02 | h12
      · linarith [hpair_bound (by decide : (0 : Fin 3) ≠ 1) h01, sq_nonneg (dist (x 2) (f 2))]
      · linarith [hpair_bound (by decide : (0 : Fin 3) ≠ 2) h02, sq_nonneg (dist (x 1) (f 1))]
      · linarith [hpair_bound (by decide : (1 : Fin 3) ≠ 2) h12, sq_nonneg (dist (x 0) (f 0))]
  have hα3_ne : ({x 0, x 1, x 2} : Finset _).Nonempty := by simp
  have hα3_card : ({x 0, x 1, x 2} : Finset _).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  have hα3_dist : ProbabilityTheory.distortionError P {x 0, x 1, x 2} = 0 := by
    dsimp [P]
    rw [distortionError_finset_dirac _ _ (fun _ _ ↦ by norm_num) _ _ hα3_ne, Fin.sum_univ_three]
    have hd : ∀ k : Fin 3, pointSetDist {x 0, x 1, x 2} hα3_ne (x k) = 0 := fun k ↦ by
      refine le_antisymm ((pointSetDist_le hα3_ne ?_ (x k)).trans_eq (dist_self (x k)))
        (pointSetDist_nonneg hα3_ne (x k))
      fin_cases k <;> simp
    simp [hd 0, hd 1, hd 2]
  have hq3 : ProbabilityTheory.quantizationError 3 P = 0 :=
    le_antisymm ((ProbabilityTheory.quantizationError_le_distortionError hα3_ne hα3_card).trans_eq
      hα3_dist) (ProbabilityTheory.quantizationError_nonneg 3 P)
  exact ⟨hF_ge, hN, hS, hq1,
    ProbabilityTheory.isOptimalNMeans_iff_distortionError_eq_quantizationError.2
      ⟨hα2_ne, hα2_card, hα2_dist.trans hq2.symm⟩, hq2,
    ProbabilityTheory.isOptimalNMeans_iff_distortionError_eq_quantizationError.2
      ⟨hα3_ne, hα3_card, hα3_dist.trans hq3.symm⟩, hq3⟩

/-- **Erratum counterexample for Example 8.6 (`line 1323`)**: for three equally spaced
equatorial points with equal weights `1 / 3`, `ProbabilityTheory.quantizationError 2 P =`
`2 * π ^ 2 / 27 ≠ 4 * π ^ 2 / 27`. -/
theorem erratum_example_three_equatorial_V2 :
    let x : Fin 3 → GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)) :=
      fun k ↦ geoS2 0 (2 * π * (k : ℝ) / 3)
    let P : Measure (GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3))) :=
      ∑ k : Fin 3, ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac (x k)
    ProbabilityTheory.quantizationError 2 P ≠ 4 * π ^ 2 / 27 ∧
      ProbabilityTheory.quantizationError 2 P = 2 * π ^ 2 / 27 := by
  intro x P
  have hq2 := example_three_equatorial_points.2.2.2.2.2.1
  dsimp only at hq2
  have hpi2 : 0 < π ^ 2 := sq_pos_of_pos Real.pi_pos
  exact ⟨by rw [hq2]; linarith, hq2⟩

/-! ### 5. Example 8.7: Two-Point Nonuniform Distribution -/

/-- **Example 8.7 (Two-point nonuniform distribution)**: for `x₁ = geoS2 0 0` and `x₂ = -x₁` with
weights `3 / 4` and `1 / 4`, `frechetSqFun P a = 3 * π ^ 2 / 16 + (dist x₁ a - π / 4) ^ 2`,
`IsFrechetMean P a ↔ dist x₁ a = π / 4` (attained at `geoS2 0 (π / 4)`), and
`quantizationError 1 P = 3 * π ^ 2 / 16`. -/
theorem example_two_point_nonuniform :
    let x₁ := geoS2 0 0
    let x₂ := -x₁
    let P : Measure (GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3))) :=
      ∑ i : Fin 2, ENNReal.ofReal (![3 / 4, 1 / 4] i) • Measure.dirac (![x₁, x₂] i)
    (∀ a : GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)),
      ProbabilityTheory.frechetSqFun P a = 3 * π ^ 2 / 16 + (dist x₁ a - π / 4) ^ 2 ∧
      (ProbabilityTheory.IsFrechetMean P a ↔ dist x₁ a = π / 4)) ∧
    ProbabilityTheory.IsFrechetMean P (geoS2 0 (π / 4)) ∧
    ProbabilityTheory.quantizationError 1 P = 3 * π ^ 2 / 16 := by
  intro x₁ x₂ P
  have hF_form : ∀ a : GeodesicUnitSphere E3,
      ProbabilityTheory.frechetSqFun P a =
        3 * π ^ 2 / 16 + (dist x₁ a - π / 4) ^ 2 := fun a ↦ by
    dsimp [P]
    rw [frechetSqFun_finset_dirac _ _ (fun i _ ↦ by fin_cases i <;> norm_num),
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, x₂, dist_geodesicUnitSphere_neg_left]
    ring
  have hF_ge : ∀ a : GeodesicUnitSphere E3,
      3 * π ^ 2 / 16 ≤ ProbabilityTheory.frechetSqFun P a := fun a ↦ by
    rw [hF_form a]; linarith [sq_nonneg (dist x₁ a - π / 4)]
  have hd_pi4 : dist x₁ (geoS2 0 (π / 4)) = π / 4 := by
    dsimp [x₁]; rw [dist_geoS2]
    simp only [Real.sin_zero, zero_mul, Real.cos_zero, mul_one, one_mul, zero_add, zero_sub,
      Real.cos_neg]
    rw [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hmean_iff : ∀ a : GeodesicUnitSphere E3,
      ProbabilityTheory.IsFrechetMean P a ↔ dist x₁ a = π / 4 := fun a ↦ by
    rw [ProbabilityTheory.isFrechetMean_iff]
    constructor
    · intro hmin
      have hle := hmin (geoS2 0 (π / 4))
      rw [hF_form a, hF_form (geoS2 0 (π / 4)), hd_pi4] at hle
      have hsq0 : (dist x₁ a - π / 4) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
    · intro hd q'
      rw [hF_form a, hd]
      linarith [hF_ge q', show 3 * π ^ 2 / 16 + (π / 4 - π / 4) ^ 2 = 3 * π ^ 2 / 16 by ring]
  have hm0 : ProbabilityTheory.IsFrechetMean P (geoS2 0 (π / 4)) := (hmean_iff _).2 hd_pi4
  have hq1 : ProbabilityTheory.quantizationError 1 P = 3 * π ^ 2 / 16 :=
    quantizationError_one_eq_of_ge_and_eq hF_ge (by rw [hF_form, hd_pi4]; ring)
  exact ⟨fun a ↦ ⟨hF_form a, hmean_iff a⟩, hm0, hq1⟩

/-! ### 6. Example 8.8: Regular Tetrahedron -/

/-- The four vertices `(1, 1, 1)/√3`, `(1, -1, -1)/√3`, `(-1, 1, -1)/√3`, `(-1, -1, 1)/√3`
of a regular tetrahedron on `GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3))`. -/
def tetrahedronVertices (i : Fin 4) : GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)) :=
  ⟨⟨match i with
      | 0 => (1 / √3) • WithLp.toLp 2 ![1, 1, 1]
      | 1 => (1 / √3) • WithLp.toLp 2 ![1, -1, -1]
      | 2 => (1 / √3) • WithLp.toLp 2 ![-1, 1, -1]
      | 3 => (1 / √3) • WithLp.toLp 2 ![-1, -1, 1],
    mem_sphere_zero_iff_norm.2 <| by
      have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      let v : E3 := match i with
        | 0 => (1 / √3) • WithLp.toLp 2 ![1, 1, 1]
        | 1 => (1 / √3) • WithLp.toLp 2 ![1, -1, -1]
        | 2 => (1 / √3) • WithLp.toLp 2 ![-1, 1, -1]
        | 3 => (1 / √3) • WithLp.toLp 2 ![-1, -1, 1]
      change ‖v‖ = 1
      have hnorm_sq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        fin_cases i <;>
          simp only [v, Real.norm_eq_abs, sq_abs, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
          calc _ = 3 / √3 ^ 2 := by ring
            _ = 1 := by rw [hsq3]; norm_num
      nlinarith [norm_nonneg v]⟩⟩

@[simp, grind =]
theorem tetrahedronVertices_toVec (i : Fin 4) :
    (tetrahedronVertices i).toVec =
      match i with
      | 0 => (1 / √3) • WithLp.toLp 2 ![1, 1, 1]
      | 1 => (1 / √3) • WithLp.toLp 2 ![1, -1, -1]
      | 2 => (1 / √3) • WithLp.toLp 2 ![-1, 1, -1]
      | 3 => (1 / √3) • WithLp.toLp 2 ![-1, -1, 1] := by
  rw [GeodesicUnitSphere.toVec_def]
  rfl

private lemma tetrahedron_inner_props (a : GeodesicUnitSphere E3) :
    (∑ i : Fin 4, ⟪(tetrahedronVertices i).toVec, a.toVec⟫_ℝ = 0) ∧
    (∑ i : Fin 4, ⟪(tetrahedronVertices i).toVec, a.toVec⟫_ℝ ^ 2 = 4 / 3) := by
  have hnorm : a.toVec 0 ^ 2 + a.toVec 1 ^ 2 + a.toVec 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq a.toVec
    rw [GeodesicUnitSphere.norm_toVec, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    linarith
  have hu0 : ⟪(tetrahedronVertices 0).toVec, a.toVec⟫_ℝ =
      (a.toVec 0 + a.toVec 1 + a.toVec 2) / √3 := by
    rw [tetrahedronVertices_toVec, PiLp.inner_apply, Fin.sum_univ_three]; simp; ring
  have hu1 : ⟪(tetrahedronVertices 1).toVec, a.toVec⟫_ℝ =
      (a.toVec 0 - a.toVec 1 - a.toVec 2) / √3 := by
    rw [tetrahedronVertices_toVec, PiLp.inner_apply, Fin.sum_univ_three]; simp; ring
  have hu2 : ⟪(tetrahedronVertices 2).toVec, a.toVec⟫_ℝ =
      (-a.toVec 0 + a.toVec 1 - a.toVec 2) / √3 := by
    rw [tetrahedronVertices_toVec, PiLp.inner_apply, Fin.sum_univ_three]; simp; ring
  have hu3 : ⟪(tetrahedronVertices 3).toVec, a.toVec⟫_ℝ =
      (-a.toVec 0 - a.toVec 1 + a.toVec 2) / √3 := by
    rw [tetrahedronVertices_toVec, PiLp.inner_apply, Fin.sum_univ_three]; simp; ring
  rw [Fin.sum_univ_four, Fin.sum_univ_four, hu0, hu1, hu2, hu3]
  refine ⟨by ring, ?_⟩
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc ((a.toVec 0 + a.toVec 1 + a.toVec 2) / √3) ^ 2 +
        ((a.toVec 0 - a.toVec 1 - a.toVec 2) / √3) ^ 2 +
        ((-a.toVec 0 + a.toVec 1 - a.toVec 2) / √3) ^ 2 +
        ((-a.toVec 0 - a.toVec 1 + a.toVec 2) / √3) ^ 2
      = 4 * (a.toVec 0 ^ 2 + a.toVec 1 ^ 2 + a.toVec 2 ^ 2) / √3 ^ 2 := by ring
    _ = 4 / 3 := by rw [hnorm, hsq3]; norm_num

/-- **Example 8.8 (Regular tetrahedron)**: for the uniform measure on the four regular tetrahedron
vertices `tetrahedronVertices`, pairwise inner products equal `-1 / 3`, pairwise geodesic distances
equal `Real.arccos (-1 / 3)`, every vertex is a global Fréchet mean, and
`quantizationError 1 P = (3 / 4) * Real.arccos (-1 / 3) ^ 2`. -/
theorem example_regular_tetrahedron :
    let v := tetrahedronVertices
    let P : Measure (GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3))) :=
      ∑ i : Fin 4, ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac (v i)
    (∀ i j : Fin 4, i ≠ j →
      ⟪(v i).toVec, (v j).toVec⟫_ℝ = -1 / 3 ∧ dist (v i) (v j) = Real.arccos (-1 / 3)) ∧
    (∀ i : Fin 4,
      ProbabilityTheory.frechetSqFun P (v i) = (3 / 4) * Real.arccos (-1 / 3) ^ 2 ∧
      ProbabilityTheory.IsFrechetMean P (v i)) ∧
    ProbabilityTheory.quantizationError 1 P = (3 / 4) * Real.arccos (-1 / 3) ^ 2 := by
  intro v P
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpair : ∀ i j : Fin 4, i ≠ j →
      ⟪(v i).toVec, (v j).toVec⟫_ℝ = -1 / 3 ∧ dist (v i) (v j) = Real.arccos (-1 / 3) := by
    intro i j hij
    have hin : ⟪(v i).toVec, (v j).toVec⟫_ℝ = -1 / 3 := by
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        (rw [tetrahedronVertices_toVec, tetrahedronVertices_toVec, PiLp.inner_apply,
          Fin.sum_univ_three];
         simp only [RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
         calc _ = -1 / √3 ^ 2 := by ring
           _ = -1 / 3 := by rw [hsq3])
    exact ⟨hin, by rw [dist_geodesicUnitSphere_eq_arccos, hin]⟩
  have hF_ge : ∀ a : GeodesicUnitSphere E3,
      (3 / 4) * Real.arccos (-1 / 3) ^ 2 ≤ ProbabilityTheory.frechetSqFun P a := by
    intro a
    dsimp [P]
    rw [frechetSqFun_finset_dirac _ _ (fun _ _ ↦ by norm_num), ← Finset.mul_sum]
    let θ₀ := Real.arccos (-1 / 3)
    let c₂ := (9 / 16 : ℝ) * (4 * θ₀ / √2 - θ₀ ^ 2)
    let c₁ := -3 * θ₀ / √2 + (2 / 3 : ℝ) * c₂
    let c₀ := θ₀ ^ 2 + (1 / 3 : ℝ) * c₁ - (1 / 9 : ℝ) * c₂
    have hpt : ∀ i : Fin 4,
        c₀ + c₁ * ⟪(v i).toVec, a.toVec⟫_ℝ + c₂ * ⟪(v i).toVec, a.toVec⟫_ℝ ^ 2 ≤
          dist (v i) a ^ 2 := fun i ↦ by
      rw [dist_geodesicUnitSphere_eq_arccos]
      exact arccosSq_tet_bound (inner_geodesicUnitSphere_mem_Icc (v i) a)
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpt i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
      (tetrahedron_inner_props a).1, (tetrahedron_inner_props a).2] at hsum
    have hid : (1 / 4 : ℝ) * (4 * c₀ + c₁ * 0 + c₂ * (4 / 3)) = (3 / 4) * θ₀ ^ 2 := by
      dsimp [c₀, c₁, c₂]; ring
    change (1 / 4 : ℝ) * ∑ i : Fin 4, dist (v i) a ^ 2 ≥ (3 / 4) * θ₀ ^ 2
    linarith
  have hF_vert : ∀ i : Fin 4,
      ProbabilityTheory.frechetSqFun P (v i) = (3 / 4) * Real.arccos (-1 / 3) ^ 2 := by
    intro i
    dsimp [P]
    rw [frechetSqFun_finset_dirac _ _ (fun _ _ ↦ by norm_num),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), dist_self]
    have hrest : ∑ j ∈ Finset.univ.erase i, (1 / 4 : ℝ) * dist (v j) (v i) ^ 2 =
        ∑ _j ∈ Finset.univ.erase i, (1 / 4 : ℝ) * Real.arccos (-1 / 3) ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [(hpair j i (Finset.ne_of_mem_erase hj)).2]
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  have hmean_vert : ∀ i : Fin 4, ProbabilityTheory.IsFrechetMean P (v i) := fun i ↦
    ProbabilityTheory.isFrechetMean_iff.2 fun q' ↦ by rw [hF_vert i]; exact hF_ge q'
  have hq1 : ProbabilityTheory.quantizationError 1 P = (3 / 4) * Real.arccos (-1 / 3) ^ 2 :=
    quantizationError_one_eq_of_ge_and_eq hF_ge (hF_vert 0)
  exact ⟨hpair, fun i ↦ ⟨hF_vert i, hmean_vert i⟩, hq1⟩

/-! ### 7. Example 8.9: Uniform Discrete Set on a Small Circle -/

/-- **Example 8.9 (Uniform discrete set on a small circle)**: for `lam ∈ (-π / 2, π / 2)` and
`m` equally spaced points at longitudes `2π k / m`, both on `AddCircle (2 * π)` vs
`AddCircle (2 * π * Real.cos lam)` (along `addCircleScaleEquiv`) and on the actual sphere carriers
`GeodesicEquator 1 one_pos` vs `SmallCircleArc one_pos hlam` (along the longitude-preserving
map `smallCircleToEquatorEquiv one_pos hlam`), optimal `n`-mean configurations preserve longitudes
and `quantizationError n P_lam = Real.cos lam ^ 2 * quantizationError n P_0`. -/
theorem example_discrete_smallCircle_scaling {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (-π / 2) (π / 2)) (m n : ℕ) :
    have hcos : Real.cos lam ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hlam.1], hlam.2⟩).ne'
    let e := addCircleScaleEquiv (L := 2 * π) hcos
    let P_0 : Measure (AddCircle (2 * π)) :=
      ∑ k : Fin m, ENNReal.ofReal (1 / (m : ℝ)) •
        Measure.dirac (((2 * π * (k : ℝ) / (m : ℝ) : ℝ) : AddCircle (2 * π)))
    let P_lam : Measure (AddCircle (2 * π * Real.cos lam)) :=
      ∑ k : Fin m, ENNReal.ofReal (1 / (m : ℝ)) •
        Measure.dirac
          (((2 * π * Real.cos lam * (k : ℝ) / (m : ℝ) : ℝ) :
            AddCircle (2 * π * Real.cos lam)))
    (P_0.map e = P_lam ∧
      (∀ α : Finset (AddCircle (2 * π)),
        ProbabilityTheory.IsOptimalNMeans n P_lam (α.map e.toEmbedding) ↔
          ProbabilityTheory.IsOptimalNMeans n P_0 α) ∧
      ProbabilityTheory.quantizationError n P_lam =
        Real.cos lam ^ 2 * ProbabilityTheory.quantizationError n P_0) ∧
    (let e_sph := smallCircleToEquatorEquiv one_pos hlam
    let x_0 : Fin m → GeodesicEquator 1 one_pos :=
      fun k ↦ equatorPoint one_pos (2 * π * (k : ℝ) / (m : ℝ))
    let x_lam : Fin m → SmallCircleArc one_pos hlam :=
      fun k ↦ smallCirclePoint one_pos hlam (2 * π * (k : ℝ) / (m : ℝ))
    let P_0_sph : Measure (GeodesicEquator 1 one_pos) :=
      ∑ k : Fin m, ENNReal.ofReal (1 / (m : ℝ)) • Measure.dirac (x_0 k)
    let P_lam_sph : Measure (SmallCircleArc one_pos hlam) :=
      ∑ k : Fin m, ENNReal.ofReal (1 / (m : ℝ)) • Measure.dirac (x_lam k)
    (∀ k : Fin m, ((x_lam k).val.1 : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2
        ![Real.cos lam * Real.cos (2 * π * (k : ℝ) / (m : ℝ)),
          Real.cos lam * Real.sin (2 * π * (k : ℝ) / (m : ℝ)), Real.sin lam]) ∧
      P_0_sph.map e_sph = P_lam_sph ∧
      (∀ α : Finset (GeodesicEquator 1 one_pos),
        ProbabilityTheory.IsOptimalNMeans n P_lam_sph (α.map e_sph.toEmbedding) ↔
          ProbabilityTheory.IsOptimalNMeans n P_0_sph α) ∧
      ProbabilityTheory.quantizationError n P_lam_sph =
        Real.cos lam ^ 2 * ProbabilityTheory.quantizationError n P_0_sph) := by
  have hcos : 0 < Real.cos lam := Real.cos_pos_of_mem_Ioo ⟨by linarith [hlam.1], hlam.2⟩
  intro _ e P_0 P_lam
  have he : ∀ x y : AddCircle (2 * π), dist (e x) (e y) = Real.cos lam * dist x y :=
    dist_addCircleScaleEquiv (by positivity) hcos
  have he_cont : Continuous e :=
    Metric.continuous_iff.2 fun x ε hε ↦
      ⟨ε / Real.cos lam, div_pos hε hcos, fun y hy ↦ by
        rw [he, mul_comm]; exact (lt_div_iff₀ hcos).1 hy⟩
  have hmap_sum : ∀ (s : Finset (Fin m)) (μ : Fin m → Measure (AddCircle (2 * π))),
      Measure.map e (∑ k ∈ s, μ k) = ∑ k ∈ s, Measure.map e (μ k) := by
    intro s μ
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Measure.map_add _ _ he_cont.measurable, ih,
        Finset.sum_insert ha]
  have hmap : P_0.map e = P_lam := by
    dsimp [P_0, P_lam]
    rw [hmap_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Measure.map_smul _ he_cont.aemeasurable, Measure.map_dirac, addCircleScaleEquiv_coe,
      show 2 * π * (k : ℝ) / (m : ℝ) * Real.cos lam =
        2 * π * Real.cos lam * (k : ℝ) / (m : ℝ) by ring]
  refine ⟨⟨hmap, fun α ↦ ?_, ?_⟩, example_smallCircle_discrete_sphere_scaling hlam m n⟩
  · rw [← hmap]; exact isOptimalNMeans_map_scaling e hcos he n P_0 α
  · rw [← hmap]; exact quantizationError_map_scaling e hcos he n P_0

/-! ### 8. Example 8.10: Spherical Triangle -/

/-- **Example 8.10 (Spherical triangle)**: for `x₀ = geoS2 0 0`, `x₁ = geoS2 0 (π / 2)`,
`x₂ = geoS2 (π / 2) 0` with equal weights `1 / 3`, the weighted Euclidean mean `m` is nonzero, its
radial projection `aStar` has coordinates `(1 / √3, 1 / √3, 1 / √3)`, `dist (x i) aStar =
Real.arccos (1 / √3)`, `aStar` is the unique global Fréchet mean on `GeodesicUnitSphere E3`, and
`quantizationError 1 P = Real.arccos (1 / √3) ^ 2`. -/
theorem example_spherical_triangle :
    let x : Fin 3 → GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)) :=
      ![geoS2 0 0, geoS2 0 (π / 2), geoS2 (π / 2) 0]
    let P : Measure (GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3))) :=
      ∑ i : Fin 3, ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac (x i)
    let m : EuclideanSpace ℝ (Fin 3) :=
      (1 / 3 : ℝ) • ((x 0).toVec + (x 1).toVec + (x 2).toVec)
    ∃ hm : m ≠ 0,
      let aStar := geodesicRadialProj hm
      aStar.toVec = WithLp.toLp 2 ![1 / √3, 1 / √3, 1 / √3] ∧
      (∀ i : Fin 3, dist (x i) aStar = Real.arccos (1 / √3)) ∧
      ProbabilityTheory.IsFrechetMean P aStar ∧
      (∀ a : GeodesicUnitSphere (EuclideanSpace ℝ (Fin 3)),
        ProbabilityTheory.IsFrechetMean P a → a = aStar) ∧
      ProbabilityTheory.quantizationError 1 P = Real.arccos (1 / √3) ^ 2 := by
  intro x P m
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hm_coords : m = WithLp.toLp 2 ![1 / 3, 1 / 3, 1 / 3] := by
    ext i; fin_cases i <;> simp [m, x]
  have hm_norm : ‖m‖ = 1 / √3 := by
    have hpos_m : 0 ≤ ‖m‖ := norm_nonneg m
    have hpos_r : 0 ≤ 1 / √3 := by positivity
    have hsq : ‖m‖ ^ 2 = (1 / √3) ^ 2 := by
      rw [hm_coords, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      calc (1 / 3 : ℝ) ^ 2 + (1 / 3) ^ 2 + (1 / 3) ^ 2 = 1 / 3 := by ring
        _ = 1 / √3 ^ 2 := by rw [hsq3]
        _ = (1 / √3) ^ 2 := by ring
    nlinarith
  have hm : m ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hm_norm
    have : 0 < 1 / √3 := by positivity
    linarith
  refine ⟨hm, ?_⟩
  intro aStar
  have haStar_vec : aStar.toVec = WithLp.toLp 2 ![1 / √3, 1 / √3, 1 / √3] := by
    rw [geodesicRadialProj_toVec, hm_norm, hm_coords]
    ext i
    have hsqrt3_ne : √3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    fin_cases i <;>
      (simp only [PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
       field_simp; rw [hsq3])
  have hinner_a : ∀ a : GeodesicUnitSphere E3,
      ⟪(x 0).toVec, a.toVec⟫_ℝ = a.toVec 0 ∧
      ⟪(x 1).toVec, a.toVec⟫_ℝ = a.toVec 1 ∧
      ⟪(x 2).toVec, a.toVec⟫_ℝ = a.toVec 2 := fun a ↦ by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [x])
  have hdist_star : ∀ i : Fin 3, dist (x i) aStar = Real.arccos (1 / √3) := fun i ↦ by
    rw [dist_geodesicUnitSphere_eq_arccos]
    fin_cases i
    · simp only [Fin.zero_eta]; rw [(hinner_a aStar).1, haStar_vec]; simp
    · simp only [Fin.mk_one]; rw [(hinner_a aStar).2.1, haStar_vec]; simp
    · simp only [Fin.reduceFinMk]; rw [(hinner_a aStar).2.2, haStar_vec]; simp
  have hF_star : ProbabilityTheory.frechetSqFun P aStar = Real.arccos (1 / √3) ^ 2 := by
    dsimp [P]
    rw [frechetSqFun_finset_dirac _ _ (fun _ _ ↦ by norm_num), Fin.sum_univ_three,
      hdist_star 0, hdist_star 1, hdist_star 2]
    ring
  have hinv_le_one : (1 / √3 : ℝ) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.2 (by norm_num))]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hlb_uniq : ∀ a : GeodesicUnitSphere E3,
      Real.arccos (1 / √3) ^ 2 ≤ ProbabilityTheory.frechetSqFun P a ∧
      (ProbabilityTheory.frechetSqFun P a ≤ Real.arccos (1 / √3) ^ 2 → a = aStar) := by
    intro a
    have hnorm : a.toVec 0 ^ 2 + a.toVec 1 ^ 2 + a.toVec 2 ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq a.toVec
      rw [GeodesicUnitSphere.norm_toVec, Fin.sum_univ_three] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      linarith
    have ha0 : a.toVec 0 ∈ Icc (-1 : ℝ) 1 :=
      (hinner_a a).1 ▸ inner_geodesicUnitSphere_mem_Icc (x 0) a
    have ha1 : a.toVec 1 ∈ Icc (-1 : ℝ) 1 :=
      (hinner_a a).2.1 ▸ inner_geodesicUnitSphere_mem_Icc (x 1) a
    have ha2 : a.toVec 2 ∈ Icc (-1 : ℝ) 1 :=
      (hinner_a a).2.2 ▸ inner_geodesicUnitSphere_mem_Icc (x 2) a
    have hF_a : ProbabilityTheory.frechetSqFun P a =
        (1 / 3 : ℝ) * (arccosSq (a.toVec 0) + arccosSq (a.toVec 1) + arccosSq (a.toVec 2)) := by
      dsimp [P]
      rw [frechetSqFun_finset_dirac _ _ (fun _ _ ↦ by norm_num), Fin.sum_univ_three]
      simp only [dist_geodesicUnitSphere_eq_arccos, (hinner_a a).1, (hinner_a a).2.1,
        (hinner_a a).2.2, arccosSq]
      ring
    let s := (a.toVec 0 + a.toVec 1 + a.toVec 2) / 3
    have hs_lo : -1 ≤ s := by dsimp [s]; linarith [ha0.1, ha1.1, ha2.1]
    have hs_hi : s ≤ 1 := by dsimp [s]; linarith [ha0.2, ha1.2, ha2.2]
    have hjen := arccosSq_three_jensen ha0 ha1 ha2
    have hs_le : s ≤ 1 / √3 := by
      have hsum_sq : (a.toVec 0 + a.toVec 1 + a.toVec 2) ^ 2 ≤ 3 := by
        nlinarith [sq_nonneg (a.toVec 0 - a.toVec 1), sq_nonneg (a.toVec 1 - a.toVec 2),
          sq_nonneg (a.toVec 2 - a.toVec 0)]
      have hsum_le : a.toVec 0 + a.toVec 1 + a.toVec 2 ≤ √3 := by
        rcases le_total 0 (a.toVec 0 + a.toVec 1 + a.toVec 2) with hpos | hneg
        · exact (Real.le_sqrt hpos (by norm_num)).2 hsum_sq
        · linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]
      dsimp [s]
      calc (a.toVec 0 + a.toVec 1 + a.toVec 2) / 3 ≤ √3 / 3 := by linarith
        _ = 1 / √3 := by field_simp; rw [hsq3]
    have harc_mono : Real.arccos (1 / √3) ≤ Real.arccos s :=
      Real.arccos_le_arccos hs_le
    have harc_sq_le : Real.arccos (1 / √3) ^ 2 ≤ arccosSq s :=
      pow_le_pow_left₀ (Real.arccos_nonneg _) harc_mono 2
    rw [hF_a]
    refine ⟨harc_sq_le.trans hjen.1, fun hle ↦ ?_⟩
    have hjen_le := hjen.1
    have heq_jen :
        (1 / 3 : ℝ) * (arccosSq (a.toVec 0) + arccosSq (a.toVec 1) + arccosSq (a.toVec 2)) =
          arccosSq s := le_antisymm (hle.trans harc_sq_le) hjen_le
    obtain ⟨h01, h12⟩ := hjen.2 heq_jen
    have heq_arc : Real.arccos s = Real.arccos (1 / √3) := by
      have hsq_eq : Real.arccos s ^ 2 = Real.arccos (1 / √3) ^ 2 :=
        le_antisymm (le_trans hjen_le hle) harc_sq_le
      nlinarith [Real.arccos_nonneg s, Real.arccos_nonneg (1 / √3)]
    have hs_eq : s = 1 / √3 :=
      (Real.arccos_inj hs_lo hs_hi (by linarith [div_nonneg zero_le_one (Real.sqrt_nonneg 3)])
        hinv_le_one).1 heq_arc
    have hc0 : a.toVec 0 = 1 / √3 := by dsimp [s] at hs_eq; linarith
    have hc1 : a.toVec 1 = 1 / √3 := by linarith
    have hc2 : a.toVec 2 = 1 / √3 := by linarith
    apply GeodesicUnitSphere.ext
    apply Subtype.ext
    change (a.val : E3) = (aStar.val : E3)
    rw [← GeodesicUnitSphere.toVec_def, ← GeodesicUnitSphere.toVec_def, haStar_vec]
    ext i; fin_cases i <;> simp [hc0, hc1, hc2]
  have hmStar : ProbabilityTheory.IsFrechetMean P aStar :=
    ProbabilityTheory.isFrechetMean_iff.2 fun q' ↦ by rw [hF_star]; exact (hlb_uniq q').1
  have huniq : ∀ a : GeodesicUnitSphere E3, ProbabilityTheory.IsFrechetMean P a → a = aStar :=
    fun a ha ↦ (hlb_uniq a).2
      (by rw [← hF_star]; exact (ProbabilityTheory.isFrechetMean_iff.1 ha) aStar)
  have hq1 : ProbabilityTheory.quantizationError 1 P = Real.arccos (1 / √3) ^ 2 :=
    quantizationError_one_eq_of_ge_and_eq (fun a ↦ (hlb_uniq a).1) hF_star
  exact ⟨haStar_vec, hdist_star, hmStar, huniq, hq1⟩

end Papers.arxiv_2511_05099
end
