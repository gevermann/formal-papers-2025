module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato,
"Hamilton-Jacobi equations involving a Caputo time-fractional derivative",
arXiv:2501.05804 (v1), https://arxiv.org/abs/2501.05804.
Original paper copyright (c) 2025 Daniela Di Donato, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2501.05804/README.md.
-/

public import Papers.arxiv_2501_05804.Subsolution

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Cube Clamping, Unit-Cube Caputo Subsolutions, and Non-Vacuity Witnesses (`Section 3`)

This module formalizes concrete Lipschitz stability bounds, closed-form interval Hopf–Lax
evaluations, unconditional `Theorem 3.2` instantiations on Euclidean cubes, and non-vacuity
witnesses for `shiftedInverseSubordinator_caputo_subsolution` and the unshifted
`intrinsicHopfLax` subsolution theory from `arXiv:2501.05804v1`:

1. **Cube clamping and spatial Lipschitz stability**: `cubeClamp`, `cubeClamp_ofLp`,
   `cubeClamp_of_mem`, `lipschitzWith_cubeClamp`, `fiberHopfLax_tentCube_lipschitzWith`,
   `intrinsicHopfLax_tentCube_lipschitzWith`, and
   `shiftedIntrinsicHopfLax_tentCube_lipschitzWith`.
2. **Interval closed forms and unit-cube `Theorem 3.2`**: `cube1IntervalPt`,
   `cube1IntervalPt_val_ofLp`, `fiberHopfLax_tentCube_interval_eq`, `cube1Pt`, `cube1Pt_val_ofLp`,
   `fiberHopfLax_tentCube_one_zero_one_eq`, `hasDerivAt_intrinsicHopfLax_tentCube_one_space`,
   `hasDerivAt_intrinsicHopfLax_tentCube_one_time`,
   `riemannLiouvilleIntegrable_deriv_intrinsicHopfLax_tentCube_one`,
   `intrinsicHopfLax_tentCube_one_caputo_subsolution`, and
   `intrinsicHopfLax_tentCube_caputo_subsolution_of_hasFDerivAt`.
3. **Non-vacuity Witness 1 (`euclideanCube 1 10 (101 / 10)`, `K = 1 / 10 < 1`)**:
   `mem_interior_euclideanCube_one` and
   `shiftedIntrinsicHopfLax_tentCube_interval_caputo_subsolution`, proving that the shifted
   value function `u_β^shift` satisfies all hypotheses and conclusions of
   `shiftedInverseSubordinator_caputo_subsolution` at `x = 201 / 20` for every `0 < β < 1` and
   `t > 0`, even on a small domain where `K < 1` and the unshifted `Theorem 3.2` fails.
4. **Non-vacuity Witness 2 (`euclideanCube 1 0 4`, `f = (1 / 2) • id`, `K = 2`)**:
   `halfScaleQuotient`, `halfScaleSection`, `isOpenQuotientMap_halfScaleQuotient`,
   `isIntrinsicallyLipschitzSection_halfScaleSection`, `intrinsicSectionBound_halfScaleQuotient`,
   `norm_halfScaleSection_lt` (`‖f q‖ < ‖q‖`), `fiberHopfLax_halfScaleQuotient_eq`,
   `shiftedIntrinsicHopfLax_halfScaleQuotient_caputo_subsolution`, and
   `intrinsicHopfLax_halfScaleQuotient_caputo_subsolution`.

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_05804

/-! ### Part 1: Cube clamping and spatial Lipschitz theorems -/

section CubeClampingAndLipschitz

/-- Coordinatewise clamping projection of `EuclideanSpace ℝ (Fin κ)` onto `euclideanCube κ a b`
for `a ≤ b`. -/
noncomputable def cubeClamp (κ : ℕ) (a b : ℝ) (hab : a ≤ b)
    (v : EuclideanSpace ℝ (Fin κ)) : euclideanCube κ a b :=
  ⟨WithLp.toLp 2 fun i : Fin κ ↦ max a (min b (v.ofLp i)),
    fun _ ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩⟩

/-- Unfolding identity for `cubeClamp`. -/
theorem cubeClamp_def (κ : ℕ) (a b : ℝ) (hab : a ≤ b)
    (v : EuclideanSpace ℝ (Fin κ)) :
    (cubeClamp κ a b hab v : EuclideanSpace ℝ (Fin κ)) =
      WithLp.toLp 2 fun i : Fin κ ↦ max a (min b (v.ofLp i)) := by
  rw [cubeClamp]

/-- Coordinate evaluation of `cubeClamp`. -/
@[simp]
theorem cubeClamp_ofLp (κ : ℕ) (a b : ℝ) (hab : a ≤ b)
    (v : EuclideanSpace ℝ (Fin κ)) (i : Fin κ) :
    (cubeClamp κ a b hab v : EuclideanSpace ℝ (Fin κ)).ofLp i = max a (min b (v.ofLp i)) := by
  rw [cubeClamp]

/-- On `euclideanCube κ a b`, `cubeClamp κ a b hab` acts as the identity. -/
theorem cubeClamp_of_mem {κ : ℕ} {a b : ℝ} (hab : a ≤ b) {v : EuclideanSpace ℝ (Fin κ)}
    (hv : v ∈ euclideanCube κ a b) :
    cubeClamp κ a b hab v = ⟨v, hv⟩ := by
  ext i
  rw [cubeClamp_ofLp]
  have hi := hv i
  rw [min_eq_right hi.2, max_eq_right hi.1]

private theorem sq_sub_clamp_le {a b x w : ℝ} (hx : x ∈ Icc a b) :
    (x - max a (min b w)) ^ 2 ≤ (x - w) ^ 2 := by
  have habs : |x - max a (min b w)| ≤ |x - w| := by
    rw [abs_le]
    rcases le_total w b with hwb | hbw
    · rw [min_eq_right hwb]
      rcases le_total a w with haw | hwa
      · rw [max_eq_right haw]; exact ⟨neg_abs_le _, le_abs_self _⟩
      · rw [max_eq_left hwa]
        have h3 : |x - w| = x - w := abs_of_nonneg (sub_nonneg.mpr (hwa.trans hx.1))
        rw [h3]; exact ⟨by linarith [hx.1], by linarith⟩
    · rw [min_eq_left hbw, max_eq_right (hx.1.trans hx.2)]
      have h3 : |x - w| = -(x - w) := abs_of_nonpos (sub_nonpos.mpr (hx.2.trans hbw))
      rw [h3]; exact ⟨by linarith, by linarith [hx.2]⟩
  exact sq_le_sq.mpr habs

/-- `cubeClamp κ a b hab` is `1`-Lipschitz in the Euclidean `L²` norm. -/
theorem lipschitzWith_cubeClamp (κ : ℕ) (a b : ℝ) (hab : a ≤ b) :
    LipschitzWith 1 (cubeClamp κ a b hab) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, cubeClamp_ofLp]
  have hmin : |min b (u.ofLp i) - min b (v.ofLp i)| ≤ |u.ofLp i - v.ofLp i| :=
    (abs_min_sub_min_le_max _ _ _ _).trans_eq (by simp)
  have hmax : |max a (min b (u.ofLp i)) - max a (min b (v.ofLp i))| ≤
      |min b (u.ofLp i) - min b (v.ofLp i)| :=
    (abs_max_sub_max_le_max _ _ _ _).trans_eq (by simp)
  exact sq_le_sq.mpr (hmax.trans hmin)

/-- `fiberHopfLax` with `quadraticLag` on `euclideanCube κ a b` (`tentCube κ a b hab`,
`f = val`) is globally `1`-Lipschitz in `x` for every `r > 0` and every `κ ≥ 1`. -/
theorem fiberHopfLax_tentCube_lipschitzWith {κ : ℕ} [NeZero κ] (a b : ℝ) (hab : a ≤ b)
    {r : ℝ} (hr : 0 < r) :
    LipschitzWith 1 (fun x : euclideanCube κ a b ↦
      fiberHopfLax (isSectionOf_val_tentCube κ a b hab) (continuous_tentCube κ a b hab)
        quadraticLag r x) := by
  have hsec := isSectionOf_val_tentCube κ a b hab
  have hπ := continuous_tentCube κ a b hab
  have hf : Continuous (Subtype.val : euclideanCube κ a b → EuclideanSpace ℝ (Fin κ)) :=
    continuous_subtype_val
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
  have hasym : ∀ u v : euclideanCube κ a b,
      fiberHopfLax hsec hπ quadraticLag r u - fiberHopfLax hsec hπ quadraticLag r v ≤
        ‖(u : EuclideanSpace ℝ (Fin κ)) - (v : EuclideanSpace ℝ (Fin κ))‖ := by
    intro u v
    have : Nonempty (euclideanCube κ a b) := ⟨u⟩
    rw [sub_le_comm]
    refine le_fiberHopfLax hsec hπ fun z ↦ ?_
    let z' : euclideanCube κ a b := cubeClamp κ a b hab (z.1 + (u.1 - v.1))
    have hle_u := fiberHopfLax_le hsec hπ hf bddBelow_range_quadraticLag hr.le u z'
    have hnorm1 :
        r * quadraticLag (r⁻¹ • (u.1 - closestFiberPoint hsec hπ u.1 z')) ≤
          r * quadraticLag (r⁻¹ • (v.1 - closestFiberPoint hsec hπ v.1 z)) := by
      have hrew : ∀ p q : euclideanCube κ a b,
          r * quadraticLag (r⁻¹ • (p.1 - closestFiberPoint hsec hπ p.1 q)) =
            ‖p.1 - q.1‖ ^ 2 / (2 * r) := by
        intro p q
        rw [quadraticLag_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
          norm_sub_closestFiberPoint, infDist_preimage_tentCube]
        field_simp [hr.ne']
      rw [hrew u z', hrew v z]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [PiLp.sub_apply]
      have hcube : (z'.1).ofLp i =
          max a (min b (z.1.ofLp i + (u.1.ofLp i - v.1.ofLp i))) := by
        simp [z', cubeClamp_ofLp]
      have hsq := sq_sub_clamp_le (x := u.1.ofLp i)
        (w := z.1.ofLp i + (u.1.ofLp i - v.1.ofLp i)) (u.2 i)
      have heq : u.1.ofLp i - (z.1.ofLp i + (u.1.ofLp i - v.1.ofLp i)) =
          v.1.ofLp i - z.1.ofLp i := by ring
      rw [hcube]
      simpa only [heq] using hsq
    have hnorm2 :
        sectionMaxCoord Subtype.val z' - sectionMaxCoord Subtype.val z ≤ ‖u.1 - v.1‖ := by
      have h1 := (abs_le.mp (abs_sectionMaxCoord_sub_le_norm
        (Subtype.val : euclideanCube κ a b → EuclideanSpace ℝ (Fin κ)) z' z)).2
      have hclip := (lipschitzWith_cubeClamp κ a b hab).dist_le_mul (z.1 + (u.1 - v.1)) z.1
      rw [cubeClamp_of_mem hab z.2, NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm,
        dist_eq_norm, add_sub_cancel_left] at hclip
      exact h1.trans hclip
    linarith [sub_le_comm.mpr (by linarith :
      fiberHopfLax hsec hπ quadraticLag r u - ‖u.1 - v.1‖ ≤
        r * quadraticLag (r⁻¹ • (v.1 - closestFiberPoint hsec hπ v.1 z)) +
          sectionMaxCoord Subtype.val z)]
  rw [abs_sub_le_iff]
  exact ⟨hasym x y, (hasym y x).trans_eq (norm_sub_rev _ _)⟩

private theorem tentCube_integral_lipschitzWith {κ : ℕ} [NeZero κ] (a b : ℝ) (hab : a ≤ b)
    {β : ℝ} {E : (ℚ → ℝ) → ℝ} (hE_pos : ∀ᵐ ω ∂(stableSubPathLaw (2 * β)), 0 < E ω)
    (hE_int : ∀ x : euclideanCube κ a b, Integrable (fun ω ↦
      fiberHopfLax (isSectionOf_val_tentCube κ a b hab) (continuous_tentCube κ a b hab)
        quadraticLag (E ω) x) (stableSubPathLaw (2 * β))) :
    LipschitzWith 1 (fun x : euclideanCube κ a b ↦ ∫ ω,
      fiberHopfLax (isSectionOf_val_tentCube κ a b hab) (continuous_tentCube κ a b hab)
        quadraticLag (E ω) x ∂(stableSubPathLaw (2 * β))) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
  have hasym : ∀ u v : euclideanCube κ a b,
      (∫ ω, fiberHopfLax (isSectionOf_val_tentCube κ a b hab) (continuous_tentCube κ a b hab)
          quadraticLag (E ω) u ∂(stableSubPathLaw (2 * β))) -
        (∫ ω, fiberHopfLax (isSectionOf_val_tentCube κ a b hab) (continuous_tentCube κ a b hab)
          quadraticLag (E ω) v ∂(stableSubPathLaw (2 * β))) ≤
        ‖(u : EuclideanSpace ℝ (Fin κ)) - (v : EuclideanSpace ℝ (Fin κ))‖ := by
    intro u v
    rw [← integral_sub (hE_int u) (hE_int v)]
    have hmono : (∫ ω, (fiberHopfLax (isSectionOf_val_tentCube κ a b hab)
            (continuous_tentCube κ a b hab) quadraticLag (E ω) u -
          fiberHopfLax (isSectionOf_val_tentCube κ a b hab) (continuous_tentCube κ a b hab)
            quadraticLag (E ω) v) ∂(stableSubPathLaw (2 * β))) ≤
        ∫ _, ‖(u : EuclideanSpace ℝ (Fin κ)) - (v : EuclideanSpace ℝ (Fin κ))‖
          ∂(stableSubPathLaw (2 * β)) := by
      refine integral_mono_ae ((hE_int u).sub (hE_int v)) (integrable_const _) ?_
      filter_upwards [hE_pos] with ω hω
      have hlip := (fiberHopfLax_tentCube_lipschitzWith a b hab hω).dist_le_mul u v
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, dist_eq_norm] at hlip
      exact (le_abs_self _).trans hlip
    simpa [integral_const] using hmono
  rw [abs_sub_le_iff]
  exact ⟨hasym x y, (hasym y x).trans_eq (norm_sub_rev _ _)⟩

/-- `intrinsicHopfLax` on `euclideanCube κ a b` is globally `1`-Lipschitz in `x` for all
`0 < β < 1` and `t > 0`. -/
theorem intrinsicHopfLax_tentCube_lipschitzWith {κ : ℕ} [NeZero κ] (a b : ℝ) (hab : a ≤ b)
    {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) :
    LipschitzWith 1 (fun x : euclideanCube κ a b ↦
      intrinsicHopfLax (isSectionOf_val_tentCube κ a b hab) (continuous_tentCube κ a b hab)
        quadraticLag β t x) := by
  simpa only [intrinsicHopfLax_def] using
    tentCube_integral_lipschitzWith a b hab (ae_pos_inverseStableSubordinator hβ0 hβ1 ht)
      (integrable_fiberHopfLax_comp_inverseStableSubordinator (isSectionOf_val_tentCube κ a b hab)
        (continuous_tentCube κ a b hab) continuous_subtype_val continuous_quadraticLag
        bddBelow_range_quadraticLag hβ0 hβ1 ht)

/-- `shiftedIntrinsicHopfLax` on `euclideanCube κ a b` is globally `1`-Lipschitz in `x` for all
`0 < β < 1` and `t > 0`. -/
theorem shiftedIntrinsicHopfLax_tentCube_lipschitzWith {κ : ℕ} [NeZero κ] (a b : ℝ) (hab : a ≤ b)
    {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) :
    LipschitzWith 1 (fun x : euclideanCube κ a b ↦
      shiftedIntrinsicHopfLax (isSectionOf_val_tentCube κ a b hab)
        (continuous_tentCube κ a b hab) quadraticLag β t x) := by
  simpa only [shiftedIntrinsicHopfLax_def] using
    tentCube_integral_lipschitzWith a b hab
      (Eventually.of_forall fun ω ↦
        lt_of_lt_of_le zero_lt_one (one_le_shiftedInverseSubordinator t ω))
      (integrable_fiberHopfLax_comp_shiftedInverseSubordinator
        (isSectionOf_val_tentCube κ a b hab) (continuous_tentCube κ a b hab)
        continuous_subtype_val continuous_quadraticLag bddBelow_range_quadraticLag hβ0 hβ1 ht)

end CubeClampingAndLipschitz

/-! ### Part 2: Interval closed-forms, `euclideanCube 1 0 1`, and unit-cube `Theorem 3.2` -/

section IntervalAndUnitCube

/-- Canonical point in `euclideanCube 1 a b` with coordinate `y ∈ [a, b]`. -/
noncomputable def cube1IntervalPt (a b y : ℝ) (hy : y ∈ Icc a b) : euclideanCube 1 a b :=
  ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ y), fun _ ↦ hy⟩

/-- Unfolding identity for `cube1IntervalPt`. -/
theorem cube1IntervalPt_def (a b y : ℝ) (hy : y ∈ Icc a b) :
    (cube1IntervalPt a b y hy : EuclideanSpace ℝ (Fin 1)) =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ y) := by
  rw [cube1IntervalPt]

/-- Coordinate evaluation of `cube1IntervalPt`. -/
@[simp]
theorem cube1IntervalPt_val_ofLp (a b y : ℝ) (hy : y ∈ Icc a b) (j : Fin 1) :
    (cube1IntervalPt a b y hy : EuclideanSpace ℝ (Fin 1)).ofLp j = y := by
  rw [cube1IntervalPt]

/-- Exact closed-form evaluation of `fiberHopfLax` with `quadraticLag` on any `1`-dimensional
interval cube `euclideanCube 1 a b` (`a ≤ b`): for `r > 0` and `x₀ ∈ [a, b]`,
`fiberHopfLax ... r ⟨x₀⟩ = a + if r ≤ x₀ - a then x₀ - a - r / 2 else (x₀ - a) ^ 2 / (2 * r)`. -/
theorem fiberHopfLax_tentCube_interval_eq {a b : ℝ} (hab : a ≤ b) {r x₀ : ℝ} (hr : 0 < r)
    (hx₀ : x₀ ∈ Icc a b) :
    fiberHopfLax (isSectionOf_val_tentCube 1 a b hab) (continuous_tentCube 1 a b hab)
        quadraticLag r (cube1IntervalPt a b x₀ hx₀) =
      a + if r ≤ x₀ - a then (x₀ - a) - r / 2 else (x₀ - a) ^ 2 / (2 * r) := by
  have hsec := isSectionOf_val_tentCube 1 a b hab
  have hπ := continuous_tentCube 1 a b hab
  have hf : Continuous (Subtype.val : euclideanCube 1 a b → EuclideanSpace ℝ (Fin 1)) :=
    continuous_subtype_val
  have : Nonempty (euclideanCube 1 a b) := ⟨cube1IntervalPt a b x₀ hx₀⟩
  have hterm : ∀ z : euclideanCube 1 a b,
      r * quadraticLag (r⁻¹ • ((cube1IntervalPt a b x₀ hx₀).1 -
          closestFiberPoint hsec hπ (cube1IntervalPt a b x₀ hx₀).1 z)) +
          sectionMaxCoord Subtype.val z =
        a + (((x₀ - a) - (z.1.ofLp 0 - a)) ^ 2 / (2 * r) + (z.1.ofLp 0 - a)) := by
    intro z
    rw [quadraticLag_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      norm_sub_closestFiberPoint, infDist_preimage_tentCube, mul_pow,
      EuclideanSpace.real_norm_sq_eq]
    have hsum :
        (∑ i : Fin 1, ((cube1IntervalPt a b x₀ hx₀).1 - z.1).ofLp i ^ 2) =
          (x₀ - z.1.ofLp 0) ^ 2 := by
      simp [cube1IntervalPt]
    have hg : sectionMaxCoord Subtype.val z = z.1.ofLp 0 := by
      simp [sectionMaxCoord, maxCoord_fin_one]
    rw [hsum, hg]; field_simp [hr.ne']; ring
  by_cases hrx : r ≤ x₀ - a
  · simp only [hrx, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · have hzmem : x₀ - r ∈ Icc a b := ⟨by linarith, by linarith [hx₀.2]⟩
      have hle := fiberHopfLax_le hsec hπ hf bddBelow_range_quadraticLag hr.le
        (cube1IntervalPt a b x₀ hx₀) (cube1IntervalPt a b (x₀ - r) hzmem)
      rw [hterm] at hle
      refine hle.trans_eq ?_
      simp [cube1IntervalPt]; field_simp [hr.ne']; ring
    · refine le_fiberHopfLax hsec hπ fun z ↦ ?_
      rw [hterm]
      have h2r : 0 < 2 * r := by positivity
      refine add_le_add_right (le_of_mul_le_mul_right ?_ h2r) a
      rw [sub_mul, add_mul, div_mul_cancel₀ _ h2r.ne']
      nlinarith [sq_nonneg ((x₀ - a) - (z.1.ofLp 0 - a) - r)]
  · simp only [hrx, ↓reduceIte]
    have hxr : x₀ - a < r := not_le.mp hrx
    refine le_antisymm ?_ ?_
    · have hle := fiberHopfLax_le hsec hπ hf bddBelow_range_quadraticLag hr.le
        (cube1IntervalPt a b x₀ hx₀) (cube1IntervalPt a b a ⟨le_rfl, hab⟩)
      rw [hterm] at hle
      refine hle.trans_eq ?_
      simp [cube1IntervalPt]
    · refine le_fiberHopfLax hsec hπ fun z ↦ ?_
      rw [hterm]
      have h2r : 0 < 2 * r := by positivity
      refine add_le_add_right (le_of_mul_le_mul_right ?_ h2r) a
      rw [div_mul_cancel₀ _ h2r.ne', add_mul, div_mul_cancel₀ _ h2r.ne']
      nlinarith [sq_nonneg (z.1.ofLp 0 - a), mul_nonneg (sub_nonneg.mpr hxr.le)
        (sub_nonneg.mpr (z.2 0).1)]

/-- Canonical point in the `1`-dimensional unit cube `euclideanCube 1 0 1` with coordinate `y`. -/
noncomputable def cube1Pt (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : euclideanCube 1 0 1 :=
  ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ y), fun _ ↦ hy⟩

/-- Unfolding identity for `cube1Pt`. -/
theorem cube1Pt_def (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    (cube1Pt y hy : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 (fun _ : Fin 1 ↦ y) := by
  rw [cube1Pt]

/-- Coordinate evaluation of `cube1Pt`. -/
@[simp]
theorem cube1Pt_val_ofLp (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) (j : Fin 1) :
    (cube1Pt y hy : EuclideanSpace ℝ (Fin 1)).ofLp j = y := by
  rw [cube1Pt]

/-- Closed-form evaluation of `fiberHopfLax` on the unit interval cube `euclideanCube 1 0 1`:
for `x₀ ∈ [0, 1]` and `r > 0`,
`fiberHopfLax ... quadraticLag r ⟨x₀⟩ = if r ≤ x₀ then x₀ - r / 2 else x₀ ^ 2 / (2 * r)`. -/
theorem fiberHopfLax_tentCube_one_zero_one_eq {r x₀ : ℝ} (hr : 0 < r) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    fiberHopfLax (isSectionOf_val_tentCube 1 0 1 zero_le_one)
        (continuous_tentCube 1 0 1 zero_le_one) quadraticLag r (cube1Pt x₀ hx₀) =
      if r ≤ x₀ then x₀ - r / 2 else x₀ ^ 2 / (2 * r) := by
  have h := fiberHopfLax_tentCube_interval_eq zero_le_one hr hx₀
  have hpt : cube1Pt x₀ hx₀ = cube1IntervalPt 0 1 x₀ hx₀ := rfl
  rw [hpt, h]
  simp

private theorem hasDerivAt_piecewise_space_shift {a r y₀ : ℝ} (hr : 0 < r) :
    HasDerivAt
      (fun y : ℝ ↦ a + if r ≤ y - a then (y - a) - r / 2 else (y - a) ^ 2 / (2 * r))
      (if r ≤ y₀ - a then 1 else (y₀ - a) / r) y₀ := by
  let g : ℝ → ℝ := fun u ↦ if r ≤ u then u - r / 2 else u ^ 2 / (2 * r)
  have hg : HasDerivAt g (if r ≤ y₀ - a then 1 else (y₀ - a) / r) (y₀ - a) := by
    rcases lt_trichotomy (y₀ - a) r with hur | heq_r | hru
    · simp only [hur.not_ge, ↓reduceIte]
      have hbase : HasDerivAt (fun u : ℝ ↦ u ^ 2 / (2 * r)) ((y₀ - a) / r) (y₀ - a) := by
        refine ((hasDerivAt_pow 2 (y₀ - a)).div_const (2 * r)).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hr.ne']
      refine hbase.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hur] with u hu; simp [g, (mem_Iio.mp hu).not_ge]
    · simp only [heq_r, le_rfl, ↓reduceIte, hasDerivAt_iff_tendsto]
      have hupper : ∀ u : ℝ, |u - r|⁻¹ * |g u - g r - (u - r) * 1| ≤ |u - r| / (2 * r) := by
        intro u; by_cases hu : r ≤ u
        · simp only [g, hu, ↓reduceIte, le_rfl]
          rw [show u - r / 2 - (r - r / 2) - (u - r) * 1 = 0 by ring, abs_zero, mul_zero]
          exact div_nonneg (abs_nonneg _) (by positivity)
        · have hne : |u - r| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (not_le.mp hu).ne)
          have hcalc : g u - g r - (u - r) * 1 = (u - r) ^ 2 / (2 * r) := by
            simp only [g, hu, ↓reduceIte, le_rfl]; field_simp [hr.ne']; ring
          rw [hcalc, abs_div, abs_pow, abs_of_pos (by positivity : 0 < 2 * r)]
          exact le_of_eq (by field_simp [hne])
      have hlim : Tendsto (fun u : ℝ ↦ |u - r|⁻¹ * |g u - g r - (u - r) * 1|) (𝓝 r) (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ by positivity) hupper ?_
        have h0 : Tendsto (fun u : ℝ ↦ |u - r| / (2 * r)) (𝓝 r) (𝓝 (|r - r| / (2 * r))) :=
          (((continuous_id.sub continuous_const).abs).div_const _).continuousAt.tendsto
        simpa using h0
      simpa [g, smul_eq_mul, Real.norm_eq_abs, heq_r] using hlim
    · simp only [hru.le, ↓reduceIte]
      refine ((hasDerivAt_id' (y₀ - a)).sub_const (r / 2)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hru] with u hu; simp [g, (mem_Ioi.mp hu).le]
  simpa [g] using (((hg.comp y₀ ((hasDerivAt_id' y₀).sub_const a)).const_add a).congr_deriv
    (mul_one _))

private theorem hasDerivAt_piecewise_time {x₀ r₀ : ℝ} (hx₀ : 0 < x₀) (hr₀ : 0 < r₀) :
    HasDerivAt (fun r : ℝ ↦ if r ≤ x₀ then x₀ - r / 2 else x₀ ^ 2 / (2 * r))
      (if r₀ ≤ x₀ then -(1 / 2) else -(x₀ ^ 2) / (2 * r₀ ^ 2)) r₀ := by
  let g : ℝ → ℝ := fun r ↦ if r ≤ x₀ then x₀ - r / 2 else x₀ ^ 2 / (2 * r)
  rcases lt_trichotomy r₀ x₀ with hrx | rfl | hxr
  · simp only [hrx.le, ↓reduceIte]
    refine ((((hasDerivAt_id' r₀).div_const 2).const_sub x₀).congr_deriv
      (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hrx] with r hr; simp [(mem_Iio.mp hr).le]
  · simp only [le_rfl, ↓reduceIte, hasDerivAt_iff_tendsto]
    have hev : ∀ᶠ r in 𝓝 r₀,
        |r - r₀|⁻¹ * |g r - g r₀ - (r - r₀) * (-(1 / 2))| ≤ |r - r₀| / (2 * (r₀ / 2)) := by
      filter_upwards [Ioi_mem_nhds (by linarith : r₀ / 2 < r₀)] with r hr2
      have hr2' : r₀ / 2 < r := mem_Ioi.mp hr2
      have hr_pos : 0 < r := lt_trans (by positivity) hr2'
      by_cases hr : r ≤ r₀
      · simp only [g, hr, ↓reduceIte, le_rfl]
        rw [show r₀ - r / 2 - (r₀ - r₀ / 2) - (r - r₀) * -(1 / 2) = 0 by ring, abs_zero, mul_zero]
        exact div_nonneg (abs_nonneg _) (by positivity)
      · have hne : |r - r₀| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (not_le.mp hr).ne')
        have hcalc : g r - g r₀ - (r - r₀) * (-(1 / 2)) = (r - r₀) ^ 2 / (2 * r) := by
          simp only [g, hr, ↓reduceIte, le_rfl]; field_simp [hr_pos.ne']; ring
        rw [hcalc, abs_div, abs_pow, abs_of_pos (by positivity : 0 < 2 * r),
          show |r - r₀|⁻¹ * (|r - r₀| ^ 2 / (2 * r)) = |r - r₀| / (2 * r) by field_simp [hne]]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
    have hlim : Tendsto (fun r : ℝ ↦ |r - r₀|⁻¹ * |g r - g r₀ - (r - r₀) * (-(1 / 2))|)
        (𝓝 r₀) (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hev ?_
      have h0 : Tendsto (fun r : ℝ ↦ |r - r₀| / (2 * (r₀ / 2))) (𝓝 r₀)
          (𝓝 (|r₀ - r₀| / (2 * (r₀ / 2)))) :=
        (((continuous_id.sub continuous_const).abs).div_const _).continuousAt.tendsto
      simpa using h0
    simpa [g, smul_eq_mul, Real.norm_eq_abs] using hlim
  · simp only [hxr.not_ge, ↓reduceIte]
    have hinv := (hasDerivAt_inv hr₀.ne').const_mul (x₀ ^ 2 / 2)
    have hbase : HasDerivAt (fun r : ℝ ↦ x₀ ^ 2 / (2 * r)) (-(x₀ ^ 2) / (2 * r₀ ^ 2)) r₀ :=
      (hinv.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by dsimp; ring)).congr_deriv
        (by ring)
    refine hbase.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hxr] with r hr; simp [(mem_Ioi.mp hr).not_ge]

private theorem norm_grad_le_of_lipschitzWith {κ : ℕ} {F : EuclideanSpace ℝ (Fin κ) → ℝ}
    {c : ℝ≥0} (hF_lip : LipschitzWith c F) {x₀ D : EuclideanSpace ℝ (Fin κ)}
    (hdiff : HasFDerivAt F (innerSL ℝ D : EuclideanSpace ℝ (Fin κ) →L[ℝ] ℝ) x₀) :
    ‖D‖ ≤ (c : ℝ) := by
  have hinner_bound : ∀ v : EuclideanSpace ℝ (Fin κ), |⟪D, v⟫| ≤ (c : ℝ) * ‖v‖ := by
    intro v
    have hline : HasDerivAt (fun s : ℝ ↦ F (x₀ + s • v)) ⟪D, v⟫ 0 := by
      have harg : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v (0 : ℝ) := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x₀
      have hdiff' : HasFDerivAt F (innerSL ℝ D : EuclideanSpace ℝ (Fin κ) →L[ℝ] ℝ)
          (x₀ + (0 : ℝ) • v) := by simpa using hdiff
      exact ((hdiff'.comp_hasDerivAt (0 : ℝ) harg).congr_deriv
        (innerSL_apply_apply (𝕜 := ℝ) D v)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hnorm : ∀ s : ℝ, s ≠ 0 → |s⁻¹ * (F (x₀ + s • v) - F x₀)| ≤ (c : ℝ) * ‖v‖ := fun s hs ↦ by
      have hdist := hF_lip.dist_le_mul (x₀ + s • v) x₀
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hdist
      rw [abs_mul, abs_inv]
      calc |s|⁻¹ * |F (x₀ + s • v) - F x₀| ≤ |s|⁻¹ * ((c : ℝ) * (|s| * ‖v‖)) :=
            mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = (c : ℝ) * ‖v‖ := by field_simp [abs_ne_zero.mpr hs]
    exact le_of_tendsto (by simpa only [zero_add, zero_smul, add_zero, smul_eq_mul] using
      (hline.tendsto_slope_zero).abs) (eventually_nhdsWithin_of_forall hnorm)
  by_cases hD0 : D = 0
  · simp [hD0]
  · have hself := hinner_bound D
    rw [real_inner_self_abs, real_inner_self_eq_norm_mul_norm] at hself
    exact le_of_mul_le_mul_right hself (norm_pos_iff.mpr hD0)

private theorem hasFDerivAt_of_hasDerivAt_fin_one {U : EuclideanSpace ℝ (Fin 1) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 1)} {d0 : ℝ}
    (hd : HasDerivAt (fun y : ℝ ↦ U (WithLp.toLp 2 fun _ : Fin 1 ↦ y)) d0 (x₀.ofLp 0)) :
    HasFDerivAt U
      (innerSL ℝ (WithLp.toLp 2 fun _ : Fin 1 ↦ d0) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
      x₀ := by
  let eval0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    { toFun := fun v ↦ v.ofLp 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0 }
  have heval0 : ∀ v : EuclideanSpace ℝ (Fin 1), eval0 v = v.ofLp 0 := fun _ ↦ rfl
  have hcomp := hd.comp_hasFDerivAt x₀ eval0.hasFDerivAt
  have hlin : d0 • eval0 =
      (innerSL ℝ (WithLp.toLp 2 fun _ : Fin 1 ↦ d0) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
    ext v; rw [smul_apply, smul_eq_mul, heval0, innerSL_apply_apply, PiLp.inner_apply]
    simp [RCLike.inner_apply, conj_trivial, mul_comm]
  have hfn : (fun v : EuclideanSpace ℝ (Fin 1) ↦
      U (WithLp.toLp 2 fun _ : Fin 1 ↦ eval0 v)) = U := by
    ext v; congr 1; ext j; fin_cases j; rfl
  rw [hlin] at hcomp; simpa only [Function.comp_def, hfn] using hcomp

private theorem hasDerivAt_tentCube_interval_integral {a b y₀ c β t : ℝ}
    (hy₀ : y₀ ∈ Ioo a b) (hc : 0 ≤ c) (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) :
    let Φ : ℝ → ℝ → ℝ := fun y r ↦
      a + if c + r ≤ y - a then (y - a) - (c + r) / 2 else (y - a) ^ 2 / (2 * (c + r))
    let Φ' : ℝ → ℝ → ℝ := fun y r ↦
      if c + r ≤ y - a then 1 else (y - a) / (c + r)
    let d0 : ℝ := ∫ r in Ioi (0 : ℝ), Φ' y₀ r * inverseStableDensity β r t
    0 ≤ d0 ∧ d0 ≤ 1 ∧
      HasDerivAt (fun y : ℝ ↦ ∫ r in Ioi (0 : ℝ), Φ y r * inverseStableDensity β r t) d0 y₀ := by
  intro Φ Φ' d0
  have hS : Ioo a b ∈ 𝓝 y₀ := Ioo_mem_nhds hy₀.1 hy₀.2
  have hset_meas : ∀ y : ℝ, MeasurableSet {r : ℝ | c + r ≤ y - a} := fun y ↦
    measurableSet_Iic.preimage (measurable_const.add measurable_id)
  have hΦ_meas : ∀ y ∈ Ioo a b, AEStronglyMeasurable (Φ y) (volume.restrict (Ioi 0)) := fun y _ ↦
    (measurable_const.add (Measurable.ite (hset_meas y)
      (measurable_const.sub ((measurable_const.add measurable_id).div_const 2))
      (measurable_const.div (measurable_const.mul (measurable_const.add measurable_id)))))
      |>.aestronglyMeasurable
  have hΦ'_meas : AEStronglyMeasurable (Φ' y₀) (volume.restrict (Ioi 0)) :=
    (Measurable.ite (hset_meas y₀) measurable_const
      (measurable_const.div (measurable_const.add measurable_id))).aestronglyMeasurable
  have hΦ_int :
      IntegrableOn (fun r : ℝ ↦ Φ y₀ r * inverseStableDensity β r t) (Ioi 0) volume := by
    refine ((integrableOn_inverseStableDensity hβ0 hβ1 ht).const_mul (|a| + (b - a))).mono'
      ((hΦ_meas y₀ hy₀).mul (measurable_inverseStableDensity β t).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hcr : 0 < c + r := by linarith [mem_Ioi.mp hr]
    have hval_bd : |if c + r ≤ y₀ - a then (y₀ - a) - (c + r) / 2
        else (y₀ - a) ^ 2 / (2 * (c + r))| ≤ b - a := by
      split_ifs with h
      · rw [abs_of_nonneg (by linarith)]; linarith [hy₀.2]
      · have hlt : y₀ - a < c + r := not_le.mp h
        have hya : 0 ≤ y₀ - a := sub_nonneg.mpr hy₀.1.le
        rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
        nlinarith [hy₀.2]
    have hΦ_abs : |Φ y₀ r| ≤ |a| + (b - a) := by
      dsimp only [Φ]
      linarith [abs_add_le a (if c + r ≤ y₀ - a then (y₀ - a) - (c + r) / 2
        else (y₀ - a) ^ 2 / (2 * (c + r)))]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inverseStableDensity_nonneg hβ0 r t)]
    exact mul_le_mul_of_nonneg_right hΦ_abs (inverseStableDensity_nonneg hβ0 r t)
  have hM : ∀ y ∈ Ioo a b, ∀ r ∈ Ioi (0 : ℝ), |Φ' y r| ≤ (1 : ℝ) := by
    intro y hy r hr
    have hcr : 0 < c + r := by linarith [mem_Ioi.mp hr]
    dsimp only [Φ']
    split_ifs with hry
    · norm_num
    · rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hy.1.le) hcr.le), div_le_one hcr]
      exact (not_le.mp hry).le
  have hderiv : ∀ y ∈ Ioo a b, ∀ r ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ Φ s r) (Φ' y r) y := fun y _ r hr ↦ by
    simpa [Φ, Φ'] using hasDerivAt_piecewise_space_shift (a := a)
      (by linarith [mem_Ioi.mp hr]) (y₀ := y)
  have hd_int := hasDerivAt_integral_mul_inverseStableDensity_of_bound hβ0 hβ1 ht hS hΦ_meas
    hΦ_int hΦ'_meas hM hderiv
  have hΦ'_int :
      IntegrableOn (fun r : ℝ ↦ Φ' y₀ r * inverseStableDensity β r t) (Ioi 0) volume := by
    refine (integrableOn_inverseStableDensity hβ0 hβ1 ht).mono'
      (hΦ'_meas.mul (measurable_inverseStableDensity β t).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inverseStableDensity_nonneg hβ0 r t)]
    exact mul_le_of_le_one_left (inverseStableDensity_nonneg hβ0 r t) (hM y₀ hy₀ r hr)
  have hD0 : 0 ≤ d0 := by
    refine setIntegral_nonneg measurableSet_Ioi fun r hr ↦ mul_nonneg ?_
      (inverseStableDensity_nonneg hβ0 r t)
    have hcr : 0 < c + r := by linarith [mem_Ioi.mp hr]
    have hya : 0 ≤ y₀ - a := sub_nonneg.mpr hy₀.1.le
    dsimp only [Φ']; split_ifs <;> positivity
  have hD1 : d0 ≤ 1 := by
    calc d0 ≤ ∫ r in Ioi (0 : ℝ), inverseStableDensity β r t := by
          refine setIntegral_mono_on hΦ'_int (integrableOn_inverseStableDensity hβ0 hβ1 ht)
            measurableSet_Ioi fun r hr ↦ ?_
          exact (mul_le_mul_of_nonneg_right (abs_le.mp (hM y₀ hy₀ r hr)).2
            (inverseStableDensity_nonneg hβ0 r t)).trans_eq (one_mul _)
      _ = 1 := setIntegral_inverseStableDensity_Ioi hβ0 hβ1 ht
  exact ⟨hD0, hD1, hd_int⟩

/-- Genuine spatial derivative of `u_β(·, t)` on the interior of `euclideanCube 1 0 1`:
for every `0 < β < 1`, `t > 0`, and `x₀ ∈ (0, 1)`, the map
`y ↦ u_β(⟨max 0 (min 1 y)⟩, t)` has derivative `D` at `x₀` with `0 ≤ D ≤ 1`. -/
theorem hasDerivAt_intrinsicHopfLax_tentCube_one_space {β t x₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ D : ℝ, 0 ≤ D ∧ D ≤ 1 ∧
      HasDerivAt (fun y : ℝ ↦
        intrinsicHopfLax (isSectionOf_val_tentCube 1 0 1 zero_le_one)
          (continuous_tentCube 1 0 1 zero_le_one) quadraticLag β t
          (cube1Pt (max 0 (min 1 y)) ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩))
        D x₀ := by
  have hsec := isSectionOf_val_tentCube 1 0 1 zero_le_one
  have hπ := continuous_tentCube 1 0 1 zero_le_one
  obtain ⟨hD0, hD1, hd_int⟩ := hasDerivAt_tentCube_interval_integral hx₀ le_rfl hβ0 hβ1 ht
  refine ⟨_, hD0, hD1, hd_int.congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds hx₀.1 hx₀.2] with y hy
  have hyIcc : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hclamp : max 0 (min 1 y) = y := by rw [min_eq_right hy.2.le, max_eq_right hy.1.le]
  have hpt : cube1Pt (max 0 (min 1 y)) ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ =
      cube1Pt y hyIcc := by ext j; simp [cube1Pt, hclamp]
  rw [hpt, intrinsicHopfLax_eq_integral_density hsec hπ continuous_subtype_val
    continuous_quadraticLag bddBelow_range_quadraticLag hβ0 hβ1 ht]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  simp only [zero_add, sub_zero]
  rw [fiberHopfLax_tentCube_one_zero_one_eq hr hyIcc]

/-- Genuine time derivative of `τ ↦ u_β(x, τ)` on `(0, ∞)` at any interior point `x₀ ∈ (0, 1)`
of `euclideanCube 1 0 1`, together with the explicit power-law bound
`|deriv (u_β x) t| ≤ (1 / (2 * Γ β)) * t ^ (β - 1)`. -/
theorem hasDerivAt_intrinsicHopfLax_tentCube_one_time {β t x₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun τ : ℝ ↦
        intrinsicHopfLax (isSectionOf_val_tentCube 1 0 1 zero_le_one)
          (continuous_tentCube 1 0 1 zero_le_one) quadraticLag β τ
          (cube1Pt x₀ ⟨hx₀.1.le, hx₀.2.le⟩))
      (∫ u in Ioi (0 : ℝ),
        (if t ^ β * u ^ (-β) ≤ x₀ then -(1 / 2) else -(x₀ ^ 2) / (2 * (t ^ β * u ^ (-β)) ^ 2)) *
          (β * t ^ (β - 1) * u ^ (-β)) * stableSubDensity (2 * β) 1 u) t ∧
      |deriv (fun τ : ℝ ↦
        intrinsicHopfLax (isSectionOf_val_tentCube 1 0 1 zero_le_one)
          (continuous_tentCube 1 0 1 zero_le_one) quadraticLag β τ
          (cube1Pt x₀ ⟨hx₀.1.le, hx₀.2.le⟩)) t| ≤
        (1 / (2 * Real.Gamma β)) * t ^ (β - 1) := by
  have hsec := isSectionOf_val_tentCube 1 0 1 zero_le_one
  have hπ := continuous_tentCube 1 0 1 zero_le_one
  have hα0 : 0 < 2 * β := by linarith
  have hα2 : 2 * β < 2 := by linarith
  let Φ₀ : ℝ → ℝ := fun r ↦ if r ≤ x₀ then x₀ - r / 2 else x₀ ^ 2 / (2 * r)
  let Φ₀' : ℝ → ℝ := fun r ↦ if r ≤ x₀ then -(1 / 2) else -(x₀ ^ 2) / (2 * r ^ 2)
  let F : ℝ → ℝ → ℝ := fun τ u ↦ Φ₀ (τ ^ β * u ^ (-β)) * stableSubDensity (2 * β) 1 u
  let F' : ℝ → ℝ → ℝ := fun τ u ↦
    Φ₀' (τ ^ β * u ^ (-β)) * (β * τ ^ (β - 1) * u ^ (-β)) * stableSubDensity (2 * β) 1 u
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hS : Ioo (t / 2) (2 * t) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ τ : ℝ, Measurable (F τ) := fun τ ↦
    ((Measurable.ite measurableSet_Iic (measurable_const.sub (measurable_id.div_const 2))
      (measurable_const.div (measurable_const.mul measurable_id))).comp
      (measurable_const.mul (measurable_id.pow_const (-β)))).mul
      (measurable_stableSubDensity (2 * β) 1)
  have hF'_meas : Measurable (F' t) :=
    (((Measurable.ite measurableSet_Iic measurable_const
        (measurable_const.div (measurable_const.mul (measurable_id.pow_const 2)))).comp
        (measurable_const.mul (measurable_id.pow_const (-β)))).mul
      (measurable_const.mul (measurable_id.pow_const (-β)))).mul
      (measurable_stableSubDensity (2 * β) 1)
  have hF_int : Integrable (F t) μ := by
    refine (integrableOn_stableSubDensity (2 * β) 1).mono' (hF_meas t).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hr_pos : 0 < t ^ β * u ^ (-β) :=
      mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos (mem_Ioi.mp hu) _)
    have hΦ_abs : |Φ₀ (t ^ β * u ^ (-β))| ≤ 1 := by
      dsimp only [Φ₀]; split_ifs with h
      · rw [abs_of_nonneg (by linarith [hx₀.1])]; linarith [hx₀.2, hr_pos]
      · rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
        have hlt : x₀ < t ^ β * u ^ (-β) := not_le.mp h
        nlinarith [hx₀.1, hx₀.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stableSubDensity_nonneg (2 * β) 1 u)]
    exact mul_le_of_le_one_left (stableSubDensity_nonneg (2 * β) 1 u) hΦ_abs
  have hΦ'_bound : ∀ {r : ℝ}, 0 < r → |Φ₀' r| ≤ 1 / 2 := by
    intro r hr; dsimp only [Φ₀']; split_ifs with h
    · norm_num
    · have hxr : x₀ < r := not_le.mp h
      rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hx₀.1),
        abs_of_pos (by positivity : 0 < 2 * r ^ 2), div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [hx₀.1, hxr]
  let B : ℝ → ℝ := fun u ↦ ((1 / 2 : ℝ) * β * (t / 2) ^ (β - 1)) *
    (u ^ (-β) * stableSubDensity (2 * β) 1 u)
  have hB_int : Integrable B μ :=
    (integrableOn_rpow_neg_mul_stableSubDensity hα0 hα2 one_pos hβ0).const_mul _
  have hbound : ∀ᵐ u ∂μ, ∀ τ ∈ Ioo (t / 2) (2 * t), ‖F' τ u‖ ≤ B u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu τ hτ
    have hu_pos : 0 < u := mem_Ioi.mp hu
    have hτ_pos : 0 < τ := lt_trans (by positivity) hτ.1
    have hr_pos : 0 < τ ^ β * u ^ (-β) :=
      mul_pos (Real.rpow_pos_of_pos hτ_pos _) (Real.rpow_pos_of_pos hu_pos _)
    have hpow_le : τ ^ (β - 1) ≤ (t / 2) ^ (β - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hτ.1.le (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (stableSubDensity_nonneg (2 * β) 1 u),
      abs_of_nonneg (mul_nonneg (mul_nonneg hβ0.le (Real.rpow_nonneg hτ_pos.le _))
        (Real.rpow_nonneg hu_pos.le _))]
    calc |Φ₀' (τ ^ β * u ^ (-β))| * (β * τ ^ (β - 1) * u ^ (-β)) * stableSubDensity (2 * β) 1 u ≤
          (1 / 2 : ℝ) * (β * (t / 2) ^ (β - 1) * u ^ (-β)) * stableSubDensity (2 * β) 1 u :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hΦ'_bound hr_pos)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hβ0.le)
            (Real.rpow_nonneg hu_pos.le _))
          (by positivity) (by norm_num)) (stableSubDensity_nonneg (2 * β) 1 u)
      _ = B u := by dsimp [B]; ring
  have hdiff : ∀ᵐ u ∂μ, ∀ τ ∈ Ioo (t / 2) (2 * t), HasDerivAt (F · u) (F' τ u) τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu τ hτ
    have hτ_pos : 0 < τ := lt_trans (by positivity) hτ.1
    have hr_pos : 0 < τ ^ β * u ^ (-β) :=
      mul_pos (Real.rpow_pos_of_pos hτ_pos _) (Real.rpow_pos_of_pos (mem_Ioi.mp hu) _)
    have hd_r : HasDerivAt (fun s : ℝ ↦ s ^ β * u ^ (-β)) (β * τ ^ (β - 1) * u ^ (-β)) τ :=
      ((Real.hasDerivAt_rpow_const (Or.inl hτ_pos.ne')).mul_const (u ^ (-β))).congr_deriv
        (by ring)
    exact ((hasDerivAt_piecewise_time hx₀.1 hr_pos).comp τ hd_r).mul_const
      (stableSubDensity (2 * β) 1 u)
  obtain ⟨hF'_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hS
    (Eventually.of_forall fun τ ↦ (hF_meas τ).aestronglyMeasurable) hF_int
    hF'_meas.aestronglyMeasurable hbound hB_int hdiff
  have hev_eq : (fun τ : ℝ ↦ ∫ u in Ioi (0 : ℝ), F τ u) =ᶠ[𝓝 t]
      fun τ : ℝ ↦
        intrinsicHopfLax hsec hπ quadraticLag β τ (cube1Pt x₀ ⟨hx₀.1.le, hx₀.2.le⟩) := by
    filter_upwards [hS] with τ hτ
    have hτ_pos : 0 < τ := lt_trans (by positivity) hτ.1
    rw [intrinsicHopfLax_eq_integral_stableSubDensity hsec hπ continuous_subtype_val
      continuous_quadraticLag bddBelow_range_quadraticLag hβ0 hβ1 hτ_pos]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    dsimp only [F, Φ₀]
    rw [fiberHopfLax_tentCube_one_zero_one_eq
      (mul_pos (Real.rpow_pos_of_pos hτ_pos _) (Real.rpow_pos_of_pos (mem_Ioi.mp hu) _))
      ⟨hx₀.1.le, hx₀.2.le⟩]
  have hderiv' := hderiv.congr_of_eventuallyEq hev_eq.symm
  refine ⟨hderiv', ?_⟩
  rw [hderiv'.deriv]
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  have hneg_mom : (∫ u in Ioi (0 : ℝ), u ^ (-β) * stableSubDensity (2 * β) 1 u) =
      1 / (β * Real.Gamma β) := by
    rw [integral_rpow_neg_mul_stableSubDensity_one hβ0 hβ1 hβ0, div_self hβ0.ne', Real.Gamma_one]
  calc |∫ u in Ioi (0 : ℝ), F' t u| ≤ ∫ u in Ioi (0 : ℝ), ‖F' t u‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi (0 : ℝ), ((1 / 2 : ℝ) * β * t ^ (β - 1)) *
          (u ^ (-β) * stableSubDensity (2 * β) 1 u) := by
        refine setIntegral_mono_on hF'_int.norm
          ((integrableOn_rpow_neg_mul_stableSubDensity hα0 hα2 one_pos hβ0).const_mul _)
          measurableSet_Ioi fun u hu ↦ ?_
        have hu_pos : 0 < u := mem_Ioi.mp hu
        have hr_pos : 0 < t ^ β * u ^ (-β) :=
          mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hu_pos _)
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (stableSubDensity_nonneg (2 * β) 1 u),
          abs_of_nonneg (mul_nonneg (mul_nonneg hβ0.le (Real.rpow_nonneg ht.le _))
            (Real.rpow_nonneg hu_pos.le _))]
        calc |Φ₀' (t ^ β * u ^ (-β))| * (β * t ^ (β - 1) * u ^ (-β)) *
                stableSubDensity (2 * β) 1 u ≤
              (1 / 2 : ℝ) * (β * t ^ (β - 1) * u ^ (-β)) * stableSubDensity (2 * β) 1 u :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hΦ'_bound hr_pos)
              (by positivity)) (stableSubDensity_nonneg (2 * β) 1 u)
          _ = ((1 / 2 : ℝ) * β * t ^ (β - 1)) * (u ^ (-β) * stableSubDensity (2 * β) 1 u) := by
            ring
    _ = ((1 / 2 : ℝ) * β * t ^ (β - 1)) *
          ∫ u in Ioi (0 : ℝ), u ^ (-β) * stableSubDensity (2 * β) 1 u := integral_const_mul _ _
    _ = (1 / (2 * Real.Gamma β)) * t ^ (β - 1) := by
        rw [hneg_mom]; field_simp [hβ0.ne', hGβ.ne']

/-- Genuine Riemann–Liouville integrability of the Caputo integral defining
`caputoDeriv β 0 (u_β x) t` at any interior point `x₀ ∈ (0, 1)` of `euclideanCube 1 0 1`
and any `t > 0`. -/
theorem riemannLiouvilleIntegrable_deriv_intrinsicHopfLax_tentCube_one {β t x₀ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    RiemannLiouvilleIntegrable (1 - β) 0 (fun τ : ℝ ↦ deriv (fun s : ℝ ↦
      intrinsicHopfLax (isSectionOf_val_tentCube 1 0 1 zero_le_one)
        (continuous_tentCube 1 0 1 zero_le_one) quadraticLag β s
        (cube1Pt x₀ ⟨hx₀.1.le, hx₀.2.le⟩)) τ) t :=
  riemannLiouvilleIntegrable_deriv_intrinsicHopfLax_quadraticLag
    (isIntrinsicallyLipschitzSection_val_tentCube 1 0 1 zero_le_one)
    (continuous_tentCube 1 0 1 zero_le_one) continuous_subtype_val hβ0 hβ1 ht
    (cube1Pt x₀ ⟨hx₀.1.le, hx₀.2.le⟩)

private theorem hamiltonian_tentCube_unit_le_zero {κ : ℕ} [NeZero κ]
    {D : EuclideanSpace ℝ (Fin κ)} (hD : ‖D‖ ≤ 1) (q : euclideanCube κ 0 1) :
    ⟪D, (q : EuclideanSpace ℝ (Fin κ))⟫ -
      (Real.sqrt 2 * intrinsicSectionBound (tentCube κ 0 1 zero_le_one)
        (Subtype.val : euclideanCube κ 0 1 → EuclideanSpace ℝ (Fin κ))) *
        Real.sqrt (quadraticLag (q : EuclideanSpace ℝ (Fin κ))) ≤ 0 := by
  have hK : 1 ≤ intrinsicSectionBound (tentCube κ 0 1 zero_le_one)
      (Subtype.val : euclideanCube κ 0 1 → EuclideanSpace ℝ (Fin κ)) := by
    rw [intrinsicSectionBound_tentCube, sub_zero, mul_one]
    have hκ : (1 : ℝ) ≤ κ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne κ)
    simpa using Real.sqrt_le_sqrt hκ
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [sqrt_quadraticLag, sub_nonpos]
  calc
    ⟪D, (q : EuclideanSpace ℝ (Fin κ))⟫ ≤
        ‖D‖ * ‖(q : EuclideanSpace ℝ (Fin κ))‖ := real_inner_le_norm _ _
    _ ≤ 1 * ‖(q : EuclideanSpace ℝ (Fin κ))‖ := mul_le_mul_of_nonneg_right hD (norm_nonneg _)
    _ = ‖(q : EuclideanSpace ℝ (Fin κ))‖ := one_mul _
    _ ≤ intrinsicSectionBound (tentCube κ 0 1 zero_le_one)
          (Subtype.val : euclideanCube κ 0 1 → EuclideanSpace ℝ (Fin κ)) *
        ‖(q : EuclideanSpace ℝ (Fin κ))‖ := le_mul_of_one_le_left (norm_nonneg _) hK
    _ = (Real.sqrt 2 * intrinsicSectionBound (tentCube κ 0 1 zero_le_one)
          (Subtype.val : euclideanCube κ 0 1 → EuclideanSpace ℝ (Fin κ))) *
        ((1 / Real.sqrt 2) * ‖(q : EuclideanSpace ℝ (Fin κ))‖) := by field_simp [hsq2]

/-- Unconditional **Theorem 3.2** (`\label{Teorema3.2}`) on the non-degenerate `1`-dimensional
tent-wave cube `euclideanCube 1 0 1`: for every `0 < β < 1`, `t > 0`, and interior point
`x₀ ∈ (0, 1)`, `u_β` has genuine spatial derivative `D`, genuine time derivative on `(0, ∞)`,
Riemann–Liouville integrable Caputo integrand, and satisfies
`∂^β_{(0, t]} u_β(x₀, t) + (D * q₀ - C * √(L (f q))) ≤ 0` for all `q : euclideanCube 1 0 1`. -/
theorem intrinsicHopfLax_tentCube_one_caputo_subsolution {β t x₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ D : ℝ,
      HasDerivAt (fun y : ℝ ↦
        intrinsicHopfLax (isSectionOf_val_tentCube 1 0 1 zero_le_one)
          (continuous_tentCube 1 0 1 zero_le_one) quadraticLag β t
          (cube1Pt (max 0 (min 1 y)) ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩))
        D x₀ ∧
      (∀ τ > 0, DifferentiableAt ℝ (fun s : ℝ ↦
        intrinsicHopfLax (isSectionOf_val_tentCube 1 0 1 zero_le_one)
          (continuous_tentCube 1 0 1 zero_le_one) quadraticLag β s
          (cube1Pt x₀ ⟨hx₀.1.le, hx₀.2.le⟩)) τ) ∧
      RiemannLiouvilleIntegrable (1 - β) 0 (deriv fun τ : ℝ ↦
        intrinsicHopfLax (isSectionOf_val_tentCube 1 0 1 zero_le_one)
          (continuous_tentCube 1 0 1 zero_le_one) quadraticLag β τ
          (cube1Pt x₀ ⟨hx₀.1.le, hx₀.2.le⟩)) t ∧
      ∀ q : euclideanCube 1 0 1,
        caputoDeriv β 0 (fun τ : ℝ ↦
          intrinsicHopfLax (isSectionOf_val_tentCube 1 0 1 zero_le_one)
            (continuous_tentCube 1 0 1 zero_le_one) quadraticLag β τ
            (cube1Pt x₀ ⟨hx₀.1.le, hx₀.2.le⟩)) t +
          (D * (q : EuclideanSpace ℝ (Fin 1)).ofLp 0 -
            (Real.sqrt 2 * intrinsicSectionBound (tentCube 1 0 1 zero_le_one)
              (Subtype.val : euclideanCube 1 0 1 → EuclideanSpace ℝ (Fin 1))) *
              Real.sqrt (quadraticLag (q : EuclideanSpace ℝ (Fin 1)))) ≤ 0 := by
  have hsec := isSectionOf_val_tentCube 1 0 1 zero_le_one
  have hπ := continuous_tentCube 1 0 1 zero_le_one
  obtain ⟨D, hD0, hD1, hderiv⟩ :=
    hasDerivAt_intrinsicHopfLax_tentCube_one_space hβ0 hβ1 ht hx₀
  have hrl := riemannLiouvilleIntegrable_deriv_intrinsicHopfLax_tentCube_one hβ0 hβ1 ht hx₀
  let x := cube1Pt x₀ ⟨hx₀.1.le, hx₀.2.le⟩
  have hanti : AntitoneOn (fun τ : ℝ ↦ intrinsicHopfLax hsec hπ quadraticLag β τ x) (Ioi 0) :=
    intrinsicHopfLax_antitoneOn hsec hπ continuous_subtype_val continuous_quadraticLag
      bddBelow_range_quadraticLag (quadraticLag_antitone_time hsec hπ) hβ0 hβ1 x
  have hcap : caputoDeriv β 0 (fun τ : ℝ ↦ intrinsicHopfLax hsec hπ quadraticLag β τ x) t ≤ 0 :=
    caputoDeriv_nonpos_of_antitoneOn hβ1 ht hanti hrl
  let Dvec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ D
  have hDnorm : ‖Dvec‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    simpa [Dvec, Real.norm_eq_abs, abs_of_nonneg hD0] using hD1
  refine ⟨D, hderiv, fun τ hτ ↦
      (hasDerivAt_intrinsicHopfLax_tentCube_one_time hβ0 hβ1 hτ hx₀).1.differentiableAt,
    hrl, fun q ↦ ?_⟩
  have hinner : ⟪Dvec, (q : EuclideanSpace ℝ (Fin 1))⟫ =
      D * (q : EuclideanSpace ℝ (Fin 1)).ofLp 0 := by
    rw [PiLp.inner_apply]; simp [Dvec, RCLike.inner_apply, conj_trivial, mul_comm]
  have hH := hamiltonian_tentCube_unit_le_zero hDnorm q
  rw [hinner] at hH
  linarith

/-- Upgraded **Theorem 3.2** (`\label{Teorema3.2}`) on `euclideanCube κ 0 1` for every `κ ≥ 1`
(`[NeZero κ]`), `0 < β < 1`, and `t > 0`: from genuine spatial Fréchet differentiability of
`v ↦ u_β(cubeClamp κ 0 1 zero_le_one v, t)` at `x` with gradient `D`, we obtain `‖D‖ ≤ 1`,
almost-everywhere time differentiability on every compact `[a, b] ⊂ (0, ∞)`, Riemann–Liouville
integrability of `deriv (u_β x)`, and the Caputo subsolution inequality for all
`q : euclideanCube κ 0 1`. -/
theorem intrinsicHopfLax_tentCube_caputo_subsolution_of_hasFDerivAt {κ : ℕ} [NeZero κ]
    {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t)
    (x : euclideanCube κ 0 1) {D : EuclideanSpace ℝ (Fin κ)}
    (hdiff : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin κ) ↦
      intrinsicHopfLax (isSectionOf_val_tentCube κ 0 1 zero_le_one)
        (continuous_tentCube κ 0 1 zero_le_one) quadraticLag β t
        (cubeClamp κ 0 1 zero_le_one v))
      (innerSL ℝ D : EuclideanSpace ℝ (Fin κ) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin κ))) :
    ‖D‖ ≤ 1 ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → ∀ᵐ τ : ℝ, τ ∈ Icc a b →
        DifferentiableAt ℝ (fun s : ℝ ↦
          intrinsicHopfLax (isSectionOf_val_tentCube κ 0 1 zero_le_one)
            (continuous_tentCube κ 0 1 zero_le_one) quadraticLag β s x) τ) ∧
      RiemannLiouvilleIntegrable (1 - β) 0 (deriv fun s : ℝ ↦
        intrinsicHopfLax (isSectionOf_val_tentCube κ 0 1 zero_le_one)
          (continuous_tentCube κ 0 1 zero_le_one) quadraticLag β s x) t ∧
      ∀ q : euclideanCube κ 0 1,
        caputoDeriv β 0 (fun s : ℝ ↦
          intrinsicHopfLax (isSectionOf_val_tentCube κ 0 1 zero_le_one)
            (continuous_tentCube κ 0 1 zero_le_one) quadraticLag β s x) t +
          (⟪D, (q : EuclideanSpace ℝ (Fin κ))⟫ -
            (Real.sqrt 2 * intrinsicSectionBound (tentCube κ 0 1 zero_le_one)
              (Subtype.val : euclideanCube κ 0 1 → EuclideanSpace ℝ (Fin κ))) *
              Real.sqrt (quadraticLag (q : EuclideanSpace ℝ (Fin κ)))) ≤ 0 := by
  have hsec := isSectionOf_val_tentCube κ 0 1 zero_le_one
  have hπ := continuous_tentCube κ 0 1 zero_le_one
  have hF_lip : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin κ) ↦
      intrinsicHopfLax hsec hπ quadraticLag β t (cubeClamp κ 0 1 zero_le_one v)) := by
    have hcomp := (intrinsicHopfLax_tentCube_lipschitzWith 0 1 zero_le_one hβ0 hβ1 ht).comp
      (lipschitzWith_cubeClamp κ 0 1 zero_le_one)
    simpa only [one_mul, Function.comp_def] using hcomp
  have hD : ‖D‖ ≤ 1 := norm_grad_le_of_lipschitzWith hF_lip hdiff
  have hae_diff : ∀ a b : ℝ, 0 < a → a ≤ b → ∀ᵐ τ : ℝ, τ ∈ Icc a b →
      DifferentiableAt ℝ (fun s : ℝ ↦
        intrinsicHopfLax hsec hπ quadraticLag β s x) τ :=
    fun a b ha hab ↦ intrinsicHopfLax_quadraticLag_ae_differentiableAt hsec hπ
      continuous_subtype_val hβ0 hβ1 ha hab x
  have hrl : RiemannLiouvilleIntegrable (1 - β) 0
      (deriv fun s : ℝ ↦ intrinsicHopfLax hsec hπ quadraticLag β s x) t :=
    riemannLiouvilleIntegrable_deriv_intrinsicHopfLax_quadraticLag
      (isIntrinsicallyLipschitzSection_val_tentCube κ 0 1 zero_le_one) hπ
      continuous_subtype_val hβ0 hβ1 ht x
  have hanti : AntitoneOn (fun s : ℝ ↦ intrinsicHopfLax hsec hπ quadraticLag β s x) (Ioi 0) :=
    intrinsicHopfLax_antitoneOn hsec hπ continuous_subtype_val continuous_quadraticLag
      bddBelow_range_quadraticLag (quadraticLag_antitone_time hsec hπ) hβ0 hβ1 x
  have hcap : caputoDeriv β 0 (fun s : ℝ ↦ intrinsicHopfLax hsec hπ quadraticLag β s x) t ≤ 0 :=
    caputoDeriv_nonpos_of_antitoneOn hβ1 ht hanti hrl
  exact ⟨hD, hae_diff, hrl, fun q ↦ by linarith [hamiltonian_tentCube_unit_le_zero hD q]⟩

end IntervalAndUnitCube

/-! ### Part 3: Non-vacuity Witness 1 on `euclideanCube 1 10 (101 / 10)` (`K = 1 / 10 < 1`) -/

section Witness1

/-- Any open-interval point `x₀ ∈ (a, b)` maps to an interior point of `euclideanCube 1 a b`. -/
theorem mem_interior_euclideanCube_one {a b x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b) :
    (cube1IntervalPt a b x₀ ⟨hx₀.1.le, hx₀.2.le⟩ : EuclideanSpace ℝ (Fin 1)) ∈
      interior (euclideanCube 1 a b) := by
  let x : euclideanCube 1 a b := cube1IntervalPt a b x₀ ⟨hx₀.1.le, hx₀.2.le⟩
  have hx0 : (x : EuclideanSpace ℝ (Fin 1)).ofLp 0 = x₀ := cube1IntervalPt_val_ofLp _ _ _ _ 0
  let δ : ℝ := min (x₀ - a) (b - x₀)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2)
  refine mem_interior.mpr ⟨Metric.ball (x : EuclideanSpace ℝ (Fin 1)) δ, ?_,
    Metric.isOpen_ball, Metric.mem_ball_self hδ⟩
  intro v hv i
  rw [Fin.eq_zero i]
  rw [Metric.mem_ball, dist_eq_norm] at hv
  have hcoord : |v.ofLp 0 - x₀| ≤ ‖v - (x : EuclideanSpace ℝ (Fin 1))‖ :=
    calc
      |v.ofLp 0 - x₀| = ‖(v - (x : EuclideanSpace ℝ (Fin 1))).ofLp 0‖ := by
        rw [Real.norm_eq_abs, PiLp.sub_apply, hx0]
      _ ≤ ‖v - (x : EuclideanSpace ℝ (Fin 1))‖ := PiLp.norm_apply_le _ 0
  have hlt : |v.ofLp 0 - x₀| < δ := hcoord.trans_lt hv
  have h1 : -(x₀ - a) < v.ofLp 0 - x₀ :=
    lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) (abs_lt.mp hlt).1
  have h2 : v.ofLp 0 - x₀ < b - x₀ :=
    lt_of_lt_of_le (abs_lt.mp hlt).2 (min_le_right _ _)
  exact ⟨by linarith, by linarith⟩

/-- Non-vacuity **Witness 1** for `shiftedInverseSubordinator_caputo_subsolution`: on the small
domain `euclideanCube 1 10 (101 / 10)` (where `K = 1 / 10 < 1` and the unshifted `Theorem 3.2`
fails for small `t`), the shifted value function `shiftedIntrinsicHopfLax` satisfies genuine
`HasFDerivWithinAt` differentiability on the `cubeClamp` extension and all four conclusions of
`shiftedInverseSubordinator_caputo_subsolution` at the interior point `x = 201 / 20`, for every
`0 < β < 1` and `t > 0`. -/
theorem shiftedIntrinsicHopfLax_tentCube_interval_caputo_subsolution {β t : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) :
    let a : ℝ := 10
    let b : ℝ := 101 / 10
    let hab : a ≤ b := by norm_num
    let hsec := isSectionOf_val_tentCube 1 a b hab
    let hπ := continuous_tentCube 1 a b hab
    let x := cube1IntervalPt a b (201 / 20) (by norm_num)
    ∃ D : EuclideanSpace ℝ (Fin 1),
      HasFDerivWithinAt (fun v : EuclideanSpace ℝ (Fin 1) ↦
        shiftedIntrinsicHopfLax hsec hπ quadraticLag β t (cubeClamp 1 a b hab v))
        (innerSL ℝ D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (euclideanCube 1 a b)
        (x : EuclideanSpace ℝ (Fin 1)) ∧
      AntitoneOn (fun τ : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ quadraticLag β τ x) (Ioi 0) ∧
      (∀ a' b' : ℝ, 0 < a' → a' ≤ b' → ∀ᵐ τ : ℝ, τ ∈ Icc a' b' →
        DifferentiableAt ℝ
          (fun s : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ quadraticLag β s x) τ) ∧
      RiemannLiouvilleIntegrable (1 - β) 0
        (deriv fun τ : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ quadraticLag β τ x) t ∧
      ∀ q : euclideanCube 1 a b,
        caputoDeriv β 0 (fun τ : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ quadraticLag β τ x) t +
          (⟪D, (q : EuclideanSpace ℝ (Fin 1))⟫ -
            (Real.sqrt 2 * intrinsicSectionBound (tentCube 1 a b hab) Subtype.val) *
              Real.sqrt (quadraticLag (q : EuclideanSpace ℝ (Fin 1)))) ≤ 0 := by
  intro a b hab hsec hπ x
  have hf : Continuous (Subtype.val : euclideanCube 1 a b → EuclideanSpace ℝ (Fin 1)) :=
    continuous_subtype_val
  have hx_mem : (201 / 20 : ℝ) ∈ Ioo a b := by norm_num [a, b]
  obtain ⟨_, _, hd_int⟩ := hasDerivAt_tentCube_interval_integral hx_mem zero_le_one hβ0 hβ1 ht
  let Φ : ℝ → ℝ → ℝ := fun y r ↦
    a + if 1 + r ≤ y - a then (y - a) - (1 + r) / 2 else (y - a) ^ 2 / (2 * (1 + r))
  let Φ' : ℝ → ℝ → ℝ := fun y r ↦ if 1 + r ≤ y - a then 1 else (y - a) / (1 + r)
  let U : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦
    shiftedIntrinsicHopfLax hsec hπ quadraticLag β t (cubeClamp 1 a b hab v)
  have hS : Ioo a b ∈ 𝓝 (201 / 20 : ℝ) := Ioo_mem_nhds hx_mem.1 hx_mem.2
  have hev_s :
      (fun y : ℝ ↦ ∫ r in Ioi (0 : ℝ), Φ y r * inverseStableDensity β r t) =ᶠ[𝓝 (201 / 20)]
      fun y : ℝ ↦ U (WithLp.toLp 2 fun _ : Fin 1 ↦ y) := by
    filter_upwards [hS] with y hy
    have hyIcc : y ∈ Icc a b := ⟨hy.1.le, hy.2.le⟩
    have hclamp : max a (min b y) = y := by rw [min_eq_right hy.2.le, max_eq_right hy.1.le]
    have hpt : cubeClamp 1 a b hab (WithLp.toLp 2 fun _ : Fin 1 ↦ y) =
        cube1IntervalPt a b y hyIcc := by
      ext j; simp [cubeClamp_ofLp, cube1IntervalPt, hclamp]
    dsimp only [U]
    rw [hpt, shiftedIntrinsicHopfLax_eq_integral_density hsec hπ hf continuous_quadraticLag
      bddBelow_range_quadraticLag hβ0 hβ1 ht]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr1 : 0 < 1 + r := by linarith [mem_Ioi.mp hr]
    rw [fiberHopfLax_tentCube_interval_eq hab hr1 hyIcc]
  let d0 : ℝ := ∫ r in Ioi (0 : ℝ), Φ' (201 / 20) r * inverseStableDensity β r t
  have hd_u : HasDerivAt (fun y : ℝ ↦ U (WithLp.toLp 2 fun _ : Fin 1 ↦ y)) d0 (201 / 20) :=
    hd_int.congr_of_eventuallyEq hev_s.symm
  let D : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ d0
  have hFDeriv : HasFDerivAt U (innerSL ℝ D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
      (x : EuclideanSpace ℝ (Fin 1)) := by
    have hx0 : (x : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 201 / 20 := by
      simp [x, cube1IntervalPt_val_ofLp]
    exact hasFDerivAt_of_hasDerivAt_fin_one (hx0 ▸ hd_u)
  have hU_eq : ∀ (v : EuclideanSpace ℝ (Fin 1)) (hv : v ∈ euclideanCube 1 a b),
      U v = shiftedIntrinsicHopfLax hsec hπ quadraticLag β t ⟨v, hv⟩ := fun v hv ↦ by
    dsimp only [U]; rw [cubeClamp_of_mem hab hv]
  have hsub := shiftedInverseSubordinator_caputo_subsolution_quadraticLag hsec hπ hf
    (isSublinearSection_val_tentCube 1 a b) hβ0 hβ1 ht x
    (mem_interior_euclideanCube_one hx_mem) hU_eq hFDeriv.hasFDerivWithinAt
  exact ⟨D, hFDeriv.hasFDerivWithinAt, hsub⟩

end Witness1

/-! ### Part 4: Non-vacuity Witness 2 (`euclideanCube 1 0 4`, `f = (1 / 2) • val`, `K = 2`) -/

section Witness2

/-- Double-rescaled tent-wave quotient map `EuclideanSpace ℝ (Fin 1) → euclideanCube 1 0 4`,
`v ↦ tentCube 1 0 4 (by norm_num) ((2 : ℝ) • v)`. -/
noncomputable def halfScaleQuotient (v : EuclideanSpace ℝ (Fin 1)) : euclideanCube 1 0 4 :=
  tentCube 1 0 4 (by norm_num) ((2 : ℝ) • v)

/-- Unfolding identity for `halfScaleQuotient`. -/
theorem halfScaleQuotient_def (v : EuclideanSpace ℝ (Fin 1)) :
    halfScaleQuotient v = tentCube 1 0 4 (by norm_num) ((2 : ℝ) • v) := by
  rw [halfScaleQuotient]

/-- Coordinatewise evaluation of `halfScaleQuotient`. -/
@[simp]
theorem halfScaleQuotient_val_ofLp (v : EuclideanSpace ℝ (Fin 1)) (j : Fin 1) :
    (halfScaleQuotient v : EuclideanSpace ℝ (Fin 1)).ofLp j =
      (tentInterval 0 4 (by norm_num) (2 * v.ofLp j) : ℝ) := by
  rw [halfScaleQuotient_def, ofLp_coe_tentCube, PiLp.smul_apply, smul_eq_mul]

/-- Half-scaling section `euclideanCube 1 0 4 → EuclideanSpace ℝ (Fin 1)` of `halfScaleQuotient`,
`y ↦ (1 / 2 : ℝ) • (y : EuclideanSpace ℝ (Fin 1))`. -/
noncomputable def halfScaleSection (y : euclideanCube 1 0 4) : EuclideanSpace ℝ (Fin 1) :=
  (1 / 2 : ℝ) • (y : EuclideanSpace ℝ (Fin 1))

/-- Unfolding identity for `halfScaleSection`. -/
theorem halfScaleSection_def (y : euclideanCube 1 0 4) :
    halfScaleSection y = (1 / 2 : ℝ) • (y : EuclideanSpace ℝ (Fin 1)) := by
  rw [halfScaleSection]

/-- Coordinate evaluation of `halfScaleSection`. -/
@[simp]
theorem halfScaleSection_ofLp (y : euclideanCube 1 0 4) (j : Fin 1) :
    (halfScaleSection y).ofLp j = 2⁻¹ * (y : EuclideanSpace ℝ (Fin 1)).ofLp j := by
  rw [halfScaleSection_def, PiLp.smul_apply, smul_eq_mul, one_div]

/-- Continuity of `halfScaleQuotient`. -/
@[continuity, fun_prop]
theorem continuous_halfScaleQuotient : Continuous halfScaleQuotient :=
  (continuous_tentCube 1 0 4 (by norm_num)).comp (continuous_const_smul (2 : ℝ))

/-- `halfScaleQuotient` is an open quotient map
`EuclideanSpace ℝ (Fin 1) → euclideanCube 1 0 4`. -/
theorem isOpenQuotientMap_halfScaleQuotient : IsOpenQuotientMap halfScaleQuotient := by
  let hsmul : EuclideanSpace ℝ (Fin 1) ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun v ↦ (2 : ℝ) • v
      invFun := fun v ↦ (1 / 2 : ℝ) • v
      left_inv := fun v ↦ by dsimp only; rw [smul_smul]; norm_num
      right_inv := fun v ↦ by dsimp only; rw [smul_smul]; norm_num
      continuous_toFun := continuous_const_smul (2 : ℝ)
      continuous_invFun := continuous_const_smul (1 / 2 : ℝ) }
  have hcomp : halfScaleQuotient = tentCube 1 0 4 (by norm_num) ∘ hsmul := rfl
  rw [hcomp]
  exact (isOpenQuotientMap_tentCube 1 0 4 (by norm_num)).comp
    ⟨hsmul.surjective, hsmul.continuous, hsmul.isOpenMap⟩

/-- `halfScaleSection` is a section of `halfScaleQuotient`. -/
theorem isSectionOf_halfScaleSection : IsSectionOf halfScaleQuotient halfScaleSection := by
  intro y
  rw [halfScaleQuotient_def, halfScaleSection_def, smul_smul,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul]
  exact isSectionOf_val_tentCube 1 0 4 (by norm_num) y

/-- Continuity of `halfScaleSection`. -/
@[continuity, fun_prop]
theorem continuous_halfScaleSection : Continuous halfScaleSection :=
  (continuous_const_smul (1 / 2 : ℝ)).comp continuous_subtype_val

/-- `halfScaleSection` satisfies `IsSublinearSection`. -/
theorem isSublinearSection_halfScaleSection : IsSublinearSection halfScaleSection := by
  intro x y q δ hδ hxy
  have heq : halfScaleSection x - halfScaleSection y = δ • halfScaleSection q := by
    rw [halfScaleSection_def, halfScaleSection_def, halfScaleSection_def, ← smul_sub, hxy,
      smul_comm]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]

/-- Exact fiber distance for `halfScaleQuotient`:
`Metric.infDist (halfScaleSection x) (halfScaleQuotient ⁻¹' {z}) = (1 / 2 : ℝ) * ‖x.1 - z.1‖`. -/
theorem infDist_preimage_halfScaleQuotient (x z : euclideanCube 1 0 4) :
    Metric.infDist (halfScaleSection x) (halfScaleQuotient ⁻¹' {z}) =
      (1 / 2 : ℝ) * ‖(x : EuclideanSpace ℝ (Fin 1)) - (z : EuclideanSpace ℝ (Fin 1))‖ := by
  refine le_antisymm ?_ ?_
  · have hmem : halfScaleSection z ∈ halfScaleQuotient ⁻¹' {z} :=
      isSectionOf_halfScaleSection.mem_preimage_self z
    refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
    rw [dist_eq_norm, halfScaleSection_def, halfScaleSection_def, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  · rw [Metric.le_infDist (isSectionOf_halfScaleSection.preimage_singleton_nonempty z)]
    intro w hw
    rw [mem_preimage, mem_singleton_iff, halfScaleQuotient_def] at hw
    have hw_mem : (2 : ℝ) • w ∈ tentCube 1 0 4 (by norm_num) ⁻¹' {z} := hw
    have hinf := Metric.infDist_le_dist_of_mem hw_mem (x := (x : EuclideanSpace ℝ (Fin 1)))
    rw [infDist_preimage_tentCube 1 0 4 (by norm_num) x z, dist_eq_norm] at hinf
    have h2 : (x : EuclideanSpace ℝ (Fin 1)) - (2 : ℝ) • w =
        (2 : ℝ) • (halfScaleSection x - w) := by
      rw [halfScaleSection_def, smul_sub, smul_smul]; norm_num
    rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two] at hinf
    rw [dist_eq_norm]; linarith

/-- `halfScaleSection` is an intrinsically `1`-Lipschitz section of `halfScaleQuotient`. -/
theorem isIntrinsicallyLipschitzSection_halfScaleSection :
    IsIntrinsicallyLipschitzSection halfScaleQuotient 1 halfScaleSection := by
  refine ⟨le_rfl, isSectionOf_halfScaleSection, fun x z ↦ ?_⟩
  rw [one_mul, infDist_preimage_halfScaleQuotient, dist_eq_norm, halfScaleSection_def,
    halfScaleSection_def, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]

/-- Exact universal fiber bound `intrinsicSectionBound halfScaleQuotient halfScaleSection = 2`. -/
theorem intrinsicSectionBound_halfScaleQuotient :
    intrinsicSectionBound halfScaleQuotient halfScaleSection = 2 := by
  have : Nonempty (euclideanCube 1 0 4) := ⟨cube1IntervalPt 0 4 0 (by norm_num)⟩
  refine le_antisymm ?_ ?_
  · rw [intrinsicSectionBound_le_iff isSectionOf_halfScaleSection continuous_halfScaleSection]
    intro x z
    rw [infDist_preimage_halfScaleQuotient]
    have hnorm : ‖(x : EuclideanSpace ℝ (Fin 1)) - (z : EuclideanSpace ℝ (Fin 1))‖ ≤ 4 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs,
        PiLp.sub_apply]
      exact abs_le.mpr ⟨by linarith [(x.2 0).1, (z.2 0).2], by linarith [(x.2 0).2, (z.2 0).1]⟩
    linarith
  · have h4 : (4 : ℝ) ∈ Icc 0 4 := by norm_num
    have h0 : (0 : ℝ) ∈ Icc 0 4 := by norm_num
    have hle := infDist_le_intrinsicSectionBound isSectionOf_halfScaleSection
      continuous_halfScaleSection (cube1IntervalPt 0 4 4 h4) (cube1IntervalPt 0 4 0 h0)
    rw [infDist_preimage_halfScaleQuotient] at hle
    have hnorm4 : ‖(cube1IntervalPt 0 4 4 h4 : EuclideanSpace ℝ (Fin 1)) -
        (cube1IntervalPt 0 4 0 h0 : EuclideanSpace ℝ (Fin 1))‖ = 4 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      simp [cube1IntervalPt_val_ofLp]
    rw [hnorm4] at hle; linarith

/-- Strictly sub-unit norm shrinkage `‖halfScaleSection q‖ < ‖q‖` for all nonzero
`q : euclideanCube 1 0 4`. -/
theorem norm_halfScaleSection_lt (q : euclideanCube 1 0 4)
    (hq : (q : EuclideanSpace ℝ (Fin 1)) ≠ 0) :
    ‖halfScaleSection q‖ < ‖(q : EuclideanSpace ℝ (Fin 1))‖ := by
  rw [halfScaleSection_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have hpos : 0 < ‖(q : EuclideanSpace ℝ (Fin 1))‖ := norm_pos_iff.mpr hq
  linarith

/-- Closed-form evaluation of `fiberHopfLax` for `(halfScaleQuotient, halfScaleSection)` on
`euclideanCube 1 0 4`: for `r > 0` and `x₀ ∈ [0, 4]`,
`fiberHopfLax ... r ⟨x₀⟩ = if 2 * r ≤ x₀ then (x₀ - r) / 2 else x₀ ^ 2 / (8 * r)`. -/
theorem fiberHopfLax_halfScaleQuotient_eq {r x₀ : ℝ} (hr : 0 < r) (hx₀ : x₀ ∈ Icc (0 : ℝ) 4) :
    fiberHopfLax isSectionOf_halfScaleSection continuous_halfScaleQuotient quadraticLag r
        (cube1IntervalPt 0 4 x₀ hx₀) =
      if 2 * r ≤ x₀ then (x₀ - r) / 2 else x₀ ^ 2 / (8 * r) := by
  have hsec := isSectionOf_halfScaleSection
  have hπ := continuous_halfScaleQuotient
  have hf := continuous_halfScaleSection
  have : Nonempty (euclideanCube 1 0 4) := ⟨cube1IntervalPt 0 4 x₀ hx₀⟩
  have hterm : ∀ z : euclideanCube 1 0 4,
      r * quadraticLag (r⁻¹ • (halfScaleSection (cube1IntervalPt 0 4 x₀ hx₀) -
          closestFiberPoint hsec hπ (halfScaleSection (cube1IntervalPt 0 4 x₀ hx₀)) z)) +
          sectionMaxCoord halfScaleSection z =
        (x₀ - z.1.ofLp 0) ^ 2 / (8 * r) + z.1.ofLp 0 / 2 := fun z ↦ by
    rw [quadraticLag_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      norm_sub_closestFiberPoint, infDist_preimage_halfScaleQuotient, mul_pow, mul_pow,
      EuclideanSpace.real_norm_sq_eq]
    have hsum : (∑ i : Fin 1, ((cube1IntervalPt 0 4 x₀ hx₀).1 - z.1).ofLp i ^ 2) =
        (x₀ - z.1.ofLp 0) ^ 2 := by simp [cube1IntervalPt]
    have hg : sectionMaxCoord halfScaleSection z = z.1.ofLp 0 / 2 := by
      simp [sectionMaxCoord, maxCoord_fin_one, halfScaleSection_ofLp]; ring
    rw [hsum, hg]; field_simp [hr.ne']; ring
  have h8r : 0 < 8 * r := by positivity
  by_cases hrx : 2 * r ≤ x₀
  · simp only [hrx, ↓reduceIte]; refine le_antisymm ?_ ?_
    · have hle := fiberHopfLax_le hsec hπ hf bddBelow_range_quadraticLag hr.le
        (cube1IntervalPt 0 4 x₀ hx₀) (cube1IntervalPt 0 4 (x₀ - 2 * r) ⟨by linarith,
          by linarith [hx₀.2]⟩)
      rw [hterm] at hle; refine hle.trans_eq ?_; simp [cube1IntervalPt]; field_simp [hr.ne']; ring
    · refine le_fiberHopfLax hsec hπ fun z ↦ ?_; rw [hterm]
      refine le_of_mul_le_mul_right ?_ h8r
      rw [add_mul, div_mul_cancel₀ _ h8r.ne']
      nlinarith [sq_nonneg ((x₀ - z.1.ofLp 0) - 2 * r)]
  · simp only [hrx, ↓reduceIte]; have hxr : x₀ < 2 * r := not_le.mp hrx
    refine le_antisymm ?_ ?_
    · have hle := fiberHopfLax_le hsec hπ hf bddBelow_range_quadraticLag hr.le
        (cube1IntervalPt 0 4 x₀ hx₀) (cube1IntervalPt 0 4 0 ⟨le_rfl, by norm_num⟩)
      rw [hterm] at hle; exact hle.trans_eq (by simp [cube1IntervalPt])
    · refine le_fiberHopfLax hsec hπ fun z ↦ ?_; rw [hterm]
      refine le_of_mul_le_mul_right ?_ h8r
      rw [div_mul_cancel₀ _ h8r.ne', add_mul, div_mul_cancel₀ _ h8r.ne']
      nlinarith [sq_nonneg (z.1.ofLp 0), mul_nonneg (sub_nonneg.mpr hxr.le) (z.2 0).1]

private theorem hasDerivAt_piecewise_halfScale {r y₀ : ℝ} (hr : 0 < r) :
    HasDerivAt (fun y : ℝ ↦ if 2 * r ≤ y then (y - r) / 2 else y ^ 2 / (8 * r))
      (if 2 * r ≤ y₀ then (1 / 2 : ℝ) else y₀ / (4 * r)) y₀ := by
  have hbase := (hasDerivAt_piecewise_space_shift (a := 0) (r := 2 * r) (by positivity)
    (y₀ := y₀)).const_mul (1 / 2 : ℝ)
  have heq : (fun y : ℝ ↦ (1 / 2 : ℝ) *
      (0 + if 2 * r ≤ y - 0 then (y - 0) - (2 * r) / 2 else (y - 0) ^ 2 / (2 * (2 * r)))) =
      fun y : ℝ ↦ if 2 * r ≤ y then (y - r) / 2 else y ^ 2 / (8 * r) := by
    ext y; simp only [sub_zero, zero_add]; split_ifs <;> ring
  have hder : (1 / 2 : ℝ) * (if 2 * r ≤ y₀ - 0 then (1 : ℝ) else (y₀ - 0) / (2 * r)) =
      if 2 * r ≤ y₀ then (1 / 2 : ℝ) else y₀ / (4 * r) := by
    simp only [sub_zero]; split_ifs <;> ring
  rw [heq, hder] at hbase; exact hbase

private theorem hasDerivAt_halfScale_integral {β t c : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) (hc : 0 ≤ c) :
    let Φ : ℝ → ℝ → ℝ := fun y r ↦
      if 2 * (c + r) ≤ y then (y - (c + r)) / 2 else y ^ 2 / (8 * (c + r))
    let Φ' : ℝ → ℝ → ℝ := fun y r ↦
      if 2 * (c + r) ≤ y then (1 / 2 : ℝ) else y / (4 * (c + r))
    let d0 : ℝ := ∫ r in Ioi (0 : ℝ), Φ' 2 r * inverseStableDensity β r t
    0 ≤ d0 ∧ d0 ≤ 1 / 2 ∧
      HasDerivAt (fun y : ℝ ↦ ∫ r in Ioi (0 : ℝ), Φ y r * inverseStableDensity β r t) d0 2 := by
  intro Φ Φ' d0
  have hS : Ioo (0 : ℝ) 4 ∈ 𝓝 (2 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hset_meas : ∀ y : ℝ, MeasurableSet {r : ℝ | 2 * (c + r) ≤ y} := fun y ↦
    measurableSet_Iic.preimage (measurable_const.mul (measurable_const.add measurable_id))
  have hΦ_meas : ∀ y ∈ Ioo (0 : ℝ) 4, AEStronglyMeasurable (Φ y) (volume.restrict (Ioi 0)) :=
    fun y _ ↦ (Measurable.ite (hset_meas y)
      ((measurable_const.sub (measurable_const.add measurable_id)).div_const 2)
      (measurable_const.div (measurable_const.mul (measurable_const.add measurable_id))))
      |>.aestronglyMeasurable
  have hΦ'_meas : AEStronglyMeasurable (Φ' 2) (volume.restrict (Ioi 0)) :=
    (Measurable.ite (hset_meas 2) measurable_const
      (measurable_const.div (measurable_const.mul (measurable_const.add measurable_id))))
      |>.aestronglyMeasurable
  have hΦ_int : IntegrableOn (fun r : ℝ ↦ Φ 2 r * inverseStableDensity β r t) (Ioi 0) volume := by
    refine (integrableOn_inverseStableDensity hβ0 hβ1 ht).mono' ((hΦ_meas 2 (by norm_num)).mul
      (measurable_inverseStableDensity β t).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hcr : 0 < c + r := by linarith [mem_Ioi.mp hr]
    have hΦ_abs : |Φ 2 r| ≤ 1 := by
      dsimp only [Φ]; split_ifs with h
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
        have hlt : 2 < 2 * (c + r) := not_le.mp h
        nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inverseStableDensity_nonneg hβ0 r t)]
    exact mul_le_of_le_one_left (inverseStableDensity_nonneg hβ0 r t) hΦ_abs
  have hM : ∀ y ∈ Ioo (0 : ℝ) 4, ∀ r ∈ Ioi (0 : ℝ), |Φ' y r| ≤ (1 / 2 : ℝ) := by
    intro y hy r hr; have hcr : 0 < c + r := by linarith [mem_Ioi.mp hr]
    dsimp only [Φ']; split_ifs with hry
    · norm_num
    · rw [abs_of_nonneg (div_nonneg hy.1.le (by positivity)), div_le_iff₀ (by positivity)]
      linarith [not_le.mp hry]
  have hderiv : ∀ y ∈ Ioo (0 : ℝ) 4, ∀ r ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ Φ s r) (Φ' y r) y := fun y _ r hr ↦ by
    simpa [Φ, Φ'] using hasDerivAt_piecewise_halfScale (by linarith [mem_Ioi.mp hr]) (y₀ := y)
  have hd_int := hasDerivAt_integral_mul_inverseStableDensity_of_bound hβ0 hβ1 ht hS hΦ_meas
    hΦ_int hΦ'_meas hM hderiv
  have hΦ'_int :
      IntegrableOn (fun r : ℝ ↦ Φ' 2 r * inverseStableDensity β r t) (Ioi 0) volume := by
    refine ((integrableOn_inverseStableDensity hβ0 hβ1 ht).const_mul (1 / 2 : ℝ)).mono'
      (hΦ'_meas.mul (measurable_inverseStableDensity β t).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inverseStableDensity_nonneg hβ0 r t)]
    exact mul_le_mul_of_nonneg_right (hM 2 (by norm_num) r hr)
      (inverseStableDensity_nonneg hβ0 r t)
  have hd0_nn : 0 ≤ d0 := by
    refine setIntegral_nonneg measurableSet_Ioi fun r hr ↦ mul_nonneg ?_
      (inverseStableDensity_nonneg hβ0 r t)
    have hcr : 0 < c + r := by linarith [mem_Ioi.mp hr]
    dsimp only [Φ']; split_ifs <;> positivity
  have hd0_le : d0 ≤ 1 / 2 := by
    calc d0 ≤ ∫ r in Ioi (0 : ℝ), (1 / 2 : ℝ) * inverseStableDensity β r t :=
          setIntegral_mono_on hΦ'_int
            ((integrableOn_inverseStableDensity hβ0 hβ1 ht).const_mul (1 / 2 : ℝ))
            measurableSet_Ioi fun r hr ↦
              mul_le_mul_of_nonneg_right (abs_le.mp (hM 2 (by norm_num) r hr)).2
                (inverseStableDensity_nonneg hβ0 r t)
      _ = 1 / 2 := by rw [integral_const_mul, setIntegral_inverseStableDensity_Ioi hβ0 hβ1 ht,
          mul_one]
  exact ⟨hd0_nn, hd0_le, hd_int⟩

private theorem hasFDerivAt_halfScale_clamp_of_eq {β t c : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) (hc : 0 ≤ c) (G : euclideanCube 1 0 4 → ℝ)
    (hG : ∀ (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 4), G (cube1IntervalPt 0 4 y hy) =
      ∫ r in Ioi (0 : ℝ),
        (if 2 * (c + r) ≤ y then (y - (c + r)) / 2 else y ^ 2 / (8 * (c + r))) *
          inverseStableDensity β r t) :
    ∃ D : EuclideanSpace ℝ (Fin 1), ‖D‖ ≤ 1 / 2 ∧
      HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ G (cubeClamp 1 0 4 (by norm_num) v))
        (innerSL ℝ D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        (cube1IntervalPt 0 4 2 (by norm_num) : EuclideanSpace ℝ (Fin 1)) := by
  obtain ⟨hd0_nn, hd0_le, hd_int⟩ := hasDerivAt_halfScale_integral hβ0 hβ1 ht hc
  let U : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ G (cubeClamp 1 0 4 (by norm_num) v)
  have hev : (fun y : ℝ ↦ ∫ r in Ioi (0 : ℝ),
      (if 2 * (c + r) ≤ y then (y - (c + r)) / 2 else y ^ 2 / (8 * (c + r))) *
        inverseStableDensity β r t) =ᶠ[𝓝 (2 : ℝ)]
      fun y : ℝ ↦ U (WithLp.toLp 2 fun _ : Fin 1 ↦ y) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 4)]
      with y hy
    have hyIcc : y ∈ Icc (0 : ℝ) 4 := ⟨hy.1.le, hy.2.le⟩
    have hclamp : max (0 : ℝ) (min 4 y) = y := by rw [min_eq_right hy.2.le, max_eq_right hy.1.le]
    have hpt : cubeClamp 1 0 4 (by norm_num) (WithLp.toLp 2 fun _ : Fin 1 ↦ y) =
        cube1IntervalPt 0 4 y hyIcc := by ext j; simp [cubeClamp_ofLp, cube1IntervalPt, hclamp]
    dsimp only [U]; rw [hpt, hG y hyIcc]
  have hd_u := hd_int.congr_of_eventuallyEq hev.symm
  let d0 : ℝ := ∫ r in Ioi (0 : ℝ),
    (if 2 * (c + r) ≤ 2 then (1 / 2 : ℝ) else (2 : ℝ) / (4 * (c + r))) *
      inverseStableDensity β r t
  change 0 ≤ d0 at hd0_nn; change d0 ≤ 1 / 2 at hd0_le
  change HasDerivAt (fun y : ℝ ↦ U (WithLp.toLp 2 fun _ : Fin 1 ↦ y)) d0 2 at hd_u
  let D : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ d0
  have hDnorm : ‖D‖ ≤ 1 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [D, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg hd0_nn]; exact hd0_le
  have hFDeriv : HasFDerivAt U (innerSL ℝ D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
      (cube1IntervalPt 0 4 2 (by norm_num) : EuclideanSpace ℝ (Fin 1)) := by
    refine hasFDerivAt_of_hasDerivAt_fin_one ?_; rw [cube1IntervalPt_val_ofLp]; exact hd_u
  exact ⟨D, hDnorm, hFDeriv⟩

/-- Non-vacuity **Witness 2 (shifted)** on `euclideanCube 1 0 4` with `f = (1 / 2 : ℝ) • val`
(`‖f q‖ < ‖q‖` for `q ≠ 0`) and `K = 2`: `shiftedIntrinsicHopfLax` satisfies genuine
`HasFDerivWithinAt` differentiability with `‖D‖ ≤ 1 / 2` and all four conclusions of
`shiftedInverseSubordinator_caputo_subsolution` at the interior point `x = 2`, for every
`0 < β < 1` and `t > 0`. -/
theorem shiftedIntrinsicHopfLax_halfScaleQuotient_caputo_subsolution {β t : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) :
    let x := cube1IntervalPt 0 4 2 (by norm_num)
    ∃ D : EuclideanSpace ℝ (Fin 1),
      ‖D‖ ≤ 1 / 2 ∧
      HasFDerivWithinAt (fun v : EuclideanSpace ℝ (Fin 1) ↦
        shiftedIntrinsicHopfLax isSectionOf_halfScaleSection continuous_halfScaleQuotient
          quadraticLag β t (cubeClamp 1 0 4 (by norm_num) v))
        (innerSL ℝ D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (euclideanCube 1 0 4)
        (x : EuclideanSpace ℝ (Fin 1)) ∧
      AntitoneOn (fun τ : ℝ ↦
        shiftedIntrinsicHopfLax isSectionOf_halfScaleSection continuous_halfScaleQuotient
          quadraticLag β τ x) (Ioi 0) ∧
      (∀ a' b' : ℝ, 0 < a' → a' ≤ b' → ∀ᵐ τ : ℝ, τ ∈ Icc a' b' →
        DifferentiableAt ℝ (fun s : ℝ ↦
          shiftedIntrinsicHopfLax isSectionOf_halfScaleSection continuous_halfScaleQuotient
            quadraticLag β s x) τ) ∧
      RiemannLiouvilleIntegrable (1 - β) 0 (deriv fun τ : ℝ ↦
        shiftedIntrinsicHopfLax isSectionOf_halfScaleSection continuous_halfScaleQuotient
          quadraticLag β τ x) t ∧
      ∀ q : euclideanCube 1 0 4,
        caputoDeriv β 0 (fun τ : ℝ ↦
          shiftedIntrinsicHopfLax isSectionOf_halfScaleSection continuous_halfScaleQuotient
            quadraticLag β τ x) t +
          (⟪D, (q : EuclideanSpace ℝ (Fin 1))⟫ -
            (Real.sqrt 2 * intrinsicSectionBound halfScaleQuotient halfScaleSection) *
              Real.sqrt (quadraticLag (halfScaleSection q))) ≤ 0 := by
  intro x
  obtain ⟨D, hDnorm, hFDeriv⟩ := hasFDerivAt_halfScale_clamp_of_eq hβ0 hβ1 ht zero_le_one
    (shiftedIntrinsicHopfLax isSectionOf_halfScaleSection continuous_halfScaleQuotient
      quadraticLag β t) fun y hyIcc ↦ by
    rw [shiftedIntrinsicHopfLax_eq_integral_density isSectionOf_halfScaleSection
      continuous_halfScaleQuotient continuous_halfScaleSection continuous_quadraticLag
      bddBelow_range_quadraticLag hβ0 hβ1 ht]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [fiberHopfLax_halfScaleQuotient_eq (by linarith [mem_Ioi.mp hr]) hyIcc]
  have hU_eq : ∀ (v : EuclideanSpace ℝ (Fin 1)) (hv : v ∈ euclideanCube 1 0 4),
      shiftedIntrinsicHopfLax isSectionOf_halfScaleSection continuous_halfScaleQuotient
          quadraticLag β t (cubeClamp 1 0 4 (by norm_num) v) =
        shiftedIntrinsicHopfLax isSectionOf_halfScaleSection continuous_halfScaleQuotient
          quadraticLag β t ⟨v, hv⟩ := fun v hv ↦ by rw [cubeClamp_of_mem (by norm_num) hv]
  exact ⟨D, hDnorm, hFDeriv.hasFDerivWithinAt,
    shiftedInverseSubordinator_caputo_subsolution_quadraticLag isSectionOf_halfScaleSection
      continuous_halfScaleQuotient continuous_halfScaleSection isSublinearSection_halfScaleSection
      hβ0 hβ1 ht x (mem_interior_euclideanCube_one (by norm_num : (2 : ℝ) ∈ Ioo 0 4))
      hU_eq hFDeriv.hasFDerivWithinAt⟩

/-- Non-vacuity **Witness 2 (unshifted)** on `euclideanCube 1 0 4` with `f = (1 / 2 : ℝ) • val`
(`‖f q‖ < ‖q‖` for `q ≠ 0`) and `K = 2 ≥ 1`: the unshifted `intrinsicHopfLax` satisfies genuine
`HasFDerivWithinAt` differentiability with `‖D‖ ≤ 1 / 2`, `AntitoneOn`, a.e. time
differentiability, `RiemannLiouvilleIntegrable`, and the Caputo subsolution inequality at `x = 2`,
for every `0 < β < 1` and `t > 0`. -/
theorem intrinsicHopfLax_halfScaleQuotient_caputo_subsolution {β t : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) :
    let x := cube1IntervalPt 0 4 2 (by norm_num)
    ∃ D : EuclideanSpace ℝ (Fin 1),
      ‖D‖ ≤ 1 / 2 ∧
      HasFDerivWithinAt (fun v : EuclideanSpace ℝ (Fin 1) ↦
        intrinsicHopfLax isSectionOf_halfScaleSection continuous_halfScaleQuotient
          quadraticLag β t (cubeClamp 1 0 4 (by norm_num) v))
        (innerSL ℝ D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (euclideanCube 1 0 4)
        (x : EuclideanSpace ℝ (Fin 1)) ∧
      AntitoneOn (fun τ : ℝ ↦
        intrinsicHopfLax isSectionOf_halfScaleSection continuous_halfScaleQuotient
          quadraticLag β τ x) (Ioi 0) ∧
      (∀ a' b' : ℝ, 0 < a' → a' ≤ b' → ∀ᵐ τ : ℝ, τ ∈ Icc a' b' →
        DifferentiableAt ℝ (fun s : ℝ ↦
          intrinsicHopfLax isSectionOf_halfScaleSection continuous_halfScaleQuotient
            quadraticLag β s x) τ) ∧
      RiemannLiouvilleIntegrable (1 - β) 0 (deriv fun τ : ℝ ↦
        intrinsicHopfLax isSectionOf_halfScaleSection continuous_halfScaleQuotient
          quadraticLag β τ x) t ∧
      ∀ q : euclideanCube 1 0 4,
        caputoDeriv β 0 (fun τ : ℝ ↦
          intrinsicHopfLax isSectionOf_halfScaleSection continuous_halfScaleQuotient
            quadraticLag β τ x) t +
          (⟪D, (q : EuclideanSpace ℝ (Fin 1))⟫ -
            (Real.sqrt 2 * intrinsicSectionBound halfScaleQuotient halfScaleSection) *
              Real.sqrt (quadraticLag (halfScaleSection q))) ≤ 0 := by
  intro x
  obtain ⟨D, hDnorm, hFDeriv⟩ := hasFDerivAt_halfScale_clamp_of_eq hβ0 hβ1 ht le_rfl
    (intrinsicHopfLax isSectionOf_halfScaleSection continuous_halfScaleQuotient
      quadraticLag β t) fun y hyIcc ↦ by
    rw [intrinsicHopfLax_eq_integral_density isSectionOf_halfScaleSection
      continuous_halfScaleQuotient continuous_halfScaleSection continuous_quadraticLag
      bddBelow_range_quadraticLag hβ0 hβ1 ht]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    simp only [zero_add]; rw [fiberHopfLax_halfScaleQuotient_eq (mem_Ioi.mp hr) hyIcc]
  have hanti : AntitoneOn (fun τ : ℝ ↦
      intrinsicHopfLax isSectionOf_halfScaleSection continuous_halfScaleQuotient
        quadraticLag β τ x) (Ioi 0) :=
    intrinsicHopfLax_antitoneOn isSectionOf_halfScaleSection continuous_halfScaleQuotient
      continuous_halfScaleSection continuous_quadraticLag bddBelow_range_quadraticLag
      (quadraticLag_antitone_time isSectionOf_halfScaleSection continuous_halfScaleQuotient)
      hβ0 hβ1 x
  have hae_diff : ∀ a' b' : ℝ, 0 < a' → a' ≤ b' → ∀ᵐ τ : ℝ, τ ∈ Icc a' b' →
      DifferentiableAt ℝ (fun s : ℝ ↦
        intrinsicHopfLax isSectionOf_halfScaleSection continuous_halfScaleQuotient
          quadraticLag β s x) τ := fun a' b' ha' hab' ↦
    intrinsicHopfLax_quadraticLag_ae_differentiableAt isSectionOf_halfScaleSection
      continuous_halfScaleQuotient continuous_halfScaleSection hβ0 hβ1 ha' hab' x
  have hrl : RiemannLiouvilleIntegrable (1 - β) 0 (deriv fun τ : ℝ ↦
      intrinsicHopfLax isSectionOf_halfScaleSection continuous_halfScaleQuotient
        quadraticLag β τ x) t :=
    riemannLiouvilleIntegrable_deriv_intrinsicHopfLax_quadraticLag
      isIntrinsicallyLipschitzSection_halfScaleSection continuous_halfScaleQuotient
      continuous_halfScaleSection hβ0 hβ1 ht x
  have hcap : caputoDeriv β 0 (fun τ : ℝ ↦
      intrinsicHopfLax isSectionOf_halfScaleSection continuous_halfScaleQuotient
        quadraticLag β τ x) t ≤ 0 :=
    caputoDeriv_nonpos_of_antitoneOn hβ1 ht hanti hrl
  refine ⟨D, hDnorm, hFDeriv.hasFDerivWithinAt, hanti, hae_diff, hrl, fun q ↦ ?_⟩
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hH_le : ⟪D, (q : EuclideanSpace ℝ (Fin 1))⟫ -
      (Real.sqrt 2 * intrinsicSectionBound halfScaleQuotient halfScaleSection) *
        Real.sqrt (quadraticLag (halfScaleSection q)) ≤ 0 := by
    rw [intrinsicSectionBound_halfScaleQuotient, sqrt_quadraticLag, halfScaleSection_def,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), sub_nonpos]
    have hrhs : (Real.sqrt 2 * 2) * ((1 / Real.sqrt 2) *
        ((1 / 2 : ℝ) * ‖(q : EuclideanSpace ℝ (Fin 1))‖)) =
        ‖(q : EuclideanSpace ℝ (Fin 1))‖ := by
      field_simp [hsq2]
    rw [hrhs]
    calc ⟪D, (q : EuclideanSpace ℝ (Fin 1))⟫ ≤ ‖D‖ * ‖(q : EuclideanSpace ℝ (Fin 1))‖ :=
          real_inner_le_norm _ _
      _ ≤ (1 / 2 : ℝ) * ‖(q : EuclideanSpace ℝ (Fin 1))‖ :=
          mul_le_mul_of_nonneg_right hDnorm (norm_nonneg _)
      _ ≤ ‖(q : EuclideanSpace ℝ (Fin 1))‖ := by
          linarith [norm_nonneg (q : EuclideanSpace ℝ (Fin 1))]
  linarith

end Witness2

end Papers.arxiv_2501_05804
