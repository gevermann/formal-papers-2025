module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Rafael López, "A Note on Helicoidal Singular Minimal
Surfaces", arXiv:2507.13669 (2025-07-18), https://arxiv.org/abs/2507.13669v1.
Original paper copyright (c) 2025 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
Papers/arxiv_2507_13669/README.md. -/

public import Papers.arxiv_2507_13669.Classification

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Non-Vacuity and Sharpness Witnesses for Helicoidal Singular Minimal Surfaces

Concrete intended-domain witnesses and hypothesis-sharpness counterexamples for the classification
results in `Papers.arxiv_2507_13669.Classification`:

1. **Right circular cylinders (`R > 0`, `h : ℝ`, `α = -1`, `v = (1, 0, 0)`)**:
   - `normalCross_cylinder_ne_zero`, `unitNormal_cylinder`, `sumMeanCurvature_cylinder`, and
     `isSingularMinimalOn_cylinder` prove that for every radius `R > 0` and pitch `h`, the
     helicoidal circular cylinder `Ψ(s, t) = (R cos t, R sin t, s + h t)` satisfies the
     `(-1)`-singular minimal surface equation with respect to `v = (1, 0, 0)` on its nonempty open
     intersection with `halfSpace v`.
   - `cylinder_joint_witness_theorem11` verifies joint non-vacuity of all hypotheses of Theorem 1.1
     (`helicoidal_classification_of_isSingularMinimalOn`) at `R = 1, h = 1`.
   - `not_isSingularMinimalOn_cylinder_of_ne_neg_one` proves sharpness of `α = -1`.
2. **Minimal helicoids (`h ≠ 0`, `α = 0`, `v = (0, 0, 1)`)**:
   - `sumMeanCurvature_helicoid` and `isSingularMinimalOn_helicoid_zero` construct the classical
     minimal helicoid `Ψ(s, t) = (s cos t, s sin t, h t)` (`H = 0`), establishing that the
     `α ≠ 0` hypothesis in both Proposition 2.1 and Theorem 1.1 is sharp.
3. **Rotational upper hemisphere / hyperbolic minimal plane (`h = 0`, `α = -2`, `v = (0, 0, 1)`)**:
   - `unitNormal_upperHemisphere`, `sumMeanCurvature_upperHemisphere`, and
     `isSingularMinimalOn_upperHemisphere_negTwo` verify the remark in Section 1 (`α = -2`,
     `v = (0, 0, 1)` gives minimal surfaces in the upper halfspace model of `ℍ³`) on the upper
     hemisphere `Ψ(s, t) = (cos s cos t, cos s sin t, sin s)` (`0 < s < π / 2`), simultaneously
     establishing joint non-vacuity of Proposition 2.1 (with `h = 0`) and sharpness of `h ≠ 0` in
     Theorem 1.1.

## Main declarations

- `Papers.arxiv_2507_13669.unitNormal_cylinder`,
  `Papers.arxiv_2507_13669.sumMeanCurvature_cylinder`,
  `Papers.arxiv_2507_13669.isSingularMinimalOn_cylinder`,
  `Papers.arxiv_2507_13669.cylinder_joint_witness_theorem11`,
  `Papers.arxiv_2507_13669.not_isSingularMinimalOn_cylinder_of_ne_neg_one`.
- `Papers.arxiv_2507_13669.sumMeanCurvature_helicoid`,
  `Papers.arxiv_2507_13669.isSingularMinimalOn_helicoid_zero`.
- `Papers.arxiv_2507_13669.unitNormal_upperHemisphere`,
  `Papers.arxiv_2507_13669.sumMeanCurvature_upperHemisphere`,
  `Papers.arxiv_2507_13669.isSingularMinimalOn_upperHemisphere_negTwo`,
  `Papers.arxiv_2507_13669.upperHemisphere_joint_witness_prop21`.

## Source correspondence

Corresponds to Section 1 (line 78, $\alpha = -2$ and $\alpha = 0$ remarks; lines 102–104,
circular cylinders in `\label{t1}`) and Section 2 of
`helicoidal-singular-for-arxiv.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_13669

open Function ParametricSurface Set WithLp
open scoped ContDiff RealInnerProductSpace

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Circular cylinders (`R > 0`, `α = -1`, `v = e₀`) -/

section CylinderWitnesses

/-- The helicoidal circular cylinder `(R cos t, R sin t, s + h t)` is regular everywhere when
`R > 0`. -/
theorem normalCross_cylinder_ne_zero {R : ℝ} (hR : 0 < R) (h : ℝ) (p : ℝ²) :
    normalCross (helicoidalParam (fun _ : ℝ ↦ R) id h) p ≠ 0 := by
  have hx : HasDerivAt (fun _ : ℝ ↦ R) 0 (p 0) := hasDerivAt_const (p 0) R
  have hz : HasDerivAt (id : ℝ → ℝ) 1 (p 0) := hasDerivAt_id (p 0)
  have hus : (0 : ℝ) ^ 2 + 1 ^ 2 = 1 := by ring
  refine (normalCross_helicoidalParam_ne_zero_iff hx hz hus).mpr ?_
  positivity

/-- Unit normal of the helicoidal circular cylinder `(R cos t, R sin t, s + h t)` (`R > 0`). -/
theorem unitNormal_cylinder {R : ℝ} (hR : 0 < R) (h : ℝ) (p : ℝ²) :
    unitNormal (helicoidalParam (fun _ : ℝ ↦ R) id h) p =
      toLp 2 ![-Real.cos (p 1), -Real.sin (p 1), 0] := by
  have hx : HasDerivAt (fun _ : ℝ ↦ R) 0 (p 0) := hasDerivAt_const (p 0) R
  have hz : HasDerivAt (id : ℝ → ℝ) 1 (p 0) := hasDerivAt_id (p 0)
  have hus : (0 : ℝ) ^ 2 + 1 ^ 2 = 1 := by ring
  rw [unitNormal_helicoidalParam hx hz hus]
  have hsq : √(R ^ 2 + h ^ 2 * 0 ^ 2) = R := by
    rw [zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_sq hR.le]
  rw [hsq]
  ext k
  fin_cases k
  · simp [hR.ne']
  · simp [hR.ne']
  · simp

/-- Sum of principal curvatures `H = κ₁ + κ₂ = 1 / R` of the helicoidal circular cylinder
`(R cos t, R sin t, s + h t)` (`R > 0`). -/
theorem sumMeanCurvature_cylinder {R : ℝ} (hR : 0 < R) (h : ℝ) (p : ℝ²) :
    sumMeanCurvature (helicoidalParam (fun _ : ℝ ↦ R) id h) p = 1 / R := by
  have hx : ContDiffAt ℝ 2 (fun _ : ℝ ↦ R) (p 0) := contDiffAt_const
  have hz : ContDiffAt ℝ 2 (id : ℝ → ℝ) (p 0) := contDiffAt_id
  have hus : deriv (fun _ : ℝ ↦ R) (p 0) ^ 2 + deriv (id : ℝ → ℝ) (p 0) ^ 2 = 1 := by
    simp [deriv_const', deriv_id]
  have hreg : 0 < R ^ 2 + h ^ 2 * deriv (fun _ : ℝ ↦ R) (p 0) ^ 2 := by positivity
  rw [sumMeanCurvature_helicoidalParam hx hz hus hreg]
  have hdx : deriv (fun _ : ℝ ↦ R) (p 0) = 0 := deriv_const (p 0) R
  have hdz : deriv (id : ℝ → ℝ) (p 0) = 1 := by simp
  have hddx : deriv (deriv (fun _ : ℝ ↦ R)) (p 0) = 0 := by simp [deriv_const']
  have hddz : deriv (deriv (id : ℝ → ℝ)) (p 0) = 0 := by simp [deriv_id', deriv_const']
  have hsq : √(R ^ 2 + h ^ 2 * 0 ^ 2) = R := by
    rw [zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_sq hR.le]
  rw [hdx, hdz, hddx, hddz, hsq]
  field_simp [hR.ne']
  ring

/-- **Non-vacuity witness for circular cylinders.** For every `R > 0` and every pitch `h`, the
helicoidal circular cylinder `helicoidalParam (fun _ ↦ R) id h` has nonempty open intersection
with `halfSpace (EuclideanSpace.single 0 1)` and satisfies the `(-1)`-singular minimal surface
equation there. -/
theorem isSingularMinimalOn_cylinder {R : ℝ} (hR : 0 < R) (h : ℝ) :
    let e₀ : ℝ³ := EuclideanSpace.single 0 1
    let U : Set ℝ² := {p : ℝ² | helicoidalParam (fun _ : ℝ ↦ R) id h p ∈ halfSpace e₀}
    U.Nonempty ∧ IsSingularMinimalOn (helicoidalParam (fun _ : ℝ ↦ R) id h) (-1) e₀ U := by
  intro e₀ U
  refine ⟨⟨0, ?_⟩, (isSingularMinimalOn_iff _ _ _ _).mpr fun p hp ↦ ?_⟩
  · dsimp only [U, e₀]
    rw [Set.mem_ofPred_eq, mem_halfSpace_iff, EuclideanSpace.inner_single_right]
    simp only [helicoidalParam_apply_zero, PiLp.zero_apply, Real.cos_zero, mul_one,
      conj_trivial, one_mul, hR]
  · have hpos : 0 < R * Real.cos (p 1) := by
      have hp' : 0 < ⟪helicoidalParam (fun _ : ℝ ↦ R) id h p, e₀⟫ := mem_halfSpace_iff.mp hp
      simpa [e₀, EuclideanSpace.inner_single_right, helicoidalParam_apply_zero] using hp'
    refine ⟨normalCross_cylinder_ne_zero hR h p, hp, ?_⟩
    rw [sumMeanCurvature_cylinder hR h p, unitNormal_cylinder hR h p]
    have hNv : ⟪toLp 2 ![-Real.cos (p 1), -Real.sin (p 1), 0], e₀⟫ = -Real.cos (p 1) := by
      simp [e₀, EuclideanSpace.inner_single_right]
    have hPv : ⟪helicoidalParam (fun _ : ℝ ↦ R) id h p, e₀⟫ = R * Real.cos (p 1) := by
      simp [e₀, EuclideanSpace.inner_single_right, helicoidalParam_apply_zero]
    rw [hNv, hPv]
    have hcos_ne : Real.cos (p 1) ≠ 0 := right_ne_zero_of_mul hpos.ne'
    field_simp [hR.ne', hcos_ne]

/-- **Joint intended-domain non-vacuity of the helicoidal classification.** All hypotheses of
`helicoidal_classification_of_isSingularMinimalOn` hold simultaneously on the unit-radius
helicoidal circular cylinder with `h = 1`, `α = -1`, and `v = (1, 0, 0)`. -/
theorem cylinder_joint_witness_theorem11 :
    let v : ℝ³ := EuclideanSpace.single 0 1
    let x : ℝ → ℝ := fun _ ↦ 1
    let z : ℝ → ℝ := id
    let U : Set ℝ² := {p : ℝ² | p 0 ∈ (univ : Set ℝ) ∧ helicoidalParam x z 1 p ∈ halfSpace v}
    U.Nonempty ∧ IsSingularMinimalOn (helicoidalParam x z 1) (-1) v U ∧
      (v 2 = 0 ∧ zAxis ⊆ {p : ℝ³ | ⟪p, v⟫ = 0} ∧
        ∃ x₀ ≠ 0,
          (∀ s ∈ (univ : Set ℝ), x s = x₀) ∧
          (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ z₀ : ℝ, ∀ s ∈ (univ : Set ℝ), z s = ε * s + z₀) ∧
          ∀ p : ℝ², p 0 ∈ (univ : Set ℝ) →
            helicoidalParam x z 1 p 0 ^ 2 + helicoidalParam x z 1 p 1 ^ 2 = x₀ ^ 2) := by
  intro v x z U
  obtain ⟨hUne0, hsm0⟩ := isSingularMinimalOn_cylinder (R := 1) one_pos 1
  have hUne : U.Nonempty := by
    obtain ⟨p, hp⟩ := hUne0
    exact ⟨p, mem_univ _, hp⟩
  have hsm : IsSingularMinimalOn (helicoidalParam x z 1) (-1) v U :=
    hsm0.mono fun _ hp ↦ hp.2
  obtain ⟨hv2, hzax, _, x₀, hx₀, hxall, hzall, hcyl⟩ :=
    helicoidal_classification_of_isSingularMinimalOn isOpen_univ isPreconnected_univ
      contDiff_const.contDiffOn contDiff_id.contDiffOn
      (fun s _ ↦ by simp [deriv_const', deriv_id]) one_ne_zero (by norm_num) hUne hsm
  exact ⟨hUne, hsm, hv2, hzax, x₀, hx₀, hxall, hzall, hcyl⟩

/-- **Sharpness of `α = -1` for circular cylinders.** For `R > 0`, the circular cylinder fails to
be `α`-singular minimal with respect to `e₀` whenever `α ≠ -1`. -/
theorem not_isSingularMinimalOn_cylinder_of_ne_neg_one {R : ℝ} (hR : 0 < R) (h α : ℝ)
    (hα : α ≠ -1) :
    ¬ IsSingularMinimalOn (helicoidalParam (fun _ : ℝ ↦ R) id h) α (EuclideanSpace.single 0 1)
      {p : ℝ² | helicoidalParam (fun _ : ℝ ↦ R) id h p ∈
        halfSpace (EuclideanSpace.single 0 1)} := by
  intro hsm
  have hp0 : (0 : ℝ²) ∈ {p : ℝ² | helicoidalParam (fun _ : ℝ ↦ R) id h p ∈
      halfSpace (EuclideanSpace.single 0 1)} := by
    rw [Set.mem_ofPred_eq, mem_halfSpace_iff, EuclideanSpace.inner_single_right]
    simp only [helicoidalParam_apply_zero, PiLp.zero_apply, Real.cos_zero, mul_one,
      conj_trivial, one_mul, hR]
  obtain ⟨_, _, hEq⟩ := (isSingularMinimalOn_iff _ _ _ _).mp hsm 0 hp0
  rw [sumMeanCurvature_cylinder hR h 0, unitNormal_cylinder hR h 0] at hEq
  simp only [PiLp.zero_apply, Real.cos_zero, Real.sin_zero, neg_zero,
    EuclideanSpace.inner_single_right, helicoidalParam_apply_zero, Matrix.cons_val_zero,
    conj_trivial, one_mul, mul_one] at hEq
  have hR_ne : R ≠ 0 := hR.ne'
  have hmul : (1 / R) * R = (α * (-1 / R)) * R := congrArg (· * R) hEq
  have h1 : (1 : ℝ) = -α := by
    calc
      (1 : ℝ) = (1 / R) * R := by field_simp [hR_ne]
      _ = (α * (-1 / R)) * R := hmul
      _ = -α := by field_simp [hR_ne]
  exact hα (by linarith)

end CylinderWitnesses

/-! ### Classical minimal helicoids (`h ≠ 0`, `α = 0`, `v = e₂`) -/

section MinimalHelicoidWitness

/-- **Mean curvature of the classical helicoid.** For `h ≠ 0`, `Ψ(s, t) = (s cos t, s sin t, h t)`
is regular everywhere and has identically vanishing mean curvature `sumMeanCurvature = 0`. -/
theorem sumMeanCurvature_helicoid {h : ℝ} (hh : h ≠ 0) (p : ℝ²) :
    normalCross (helicoidalParam id (fun _ : ℝ ↦ 0) h) p ≠ 0 ∧
      sumMeanCurvature (helicoidalParam id (fun _ : ℝ ↦ 0) h) p = 0 := by
  have hx : ContDiffAt ℝ 2 (id : ℝ → ℝ) (p 0) := contDiffAt_id
  have hz : ContDiffAt ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)) (p 0) := contDiffAt_const
  have hxd : HasDerivAt (id : ℝ → ℝ) 1 (p 0) := hasDerivAt_id (p 0)
  have hzd : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (p 0) := hasDerivAt_const (p 0) 0
  have husd : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by ring
  have hus : deriv (id : ℝ → ℝ) (p 0) ^ 2 + deriv (fun _ : ℝ ↦ (0 : ℝ)) (p 0) ^ 2 = 1 := by
    simp [deriv_id, deriv_const']
  have hreg : 0 < (id (p 0)) ^ 2 + h ^ 2 * deriv (id : ℝ → ℝ) (p 0) ^ 2 := by
    rw [id_eq, deriv_id, one_pow, mul_one]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hh)
  refine ⟨(normalCross_helicoidalParam_ne_zero_iff hxd hzd husd).mpr ?_, ?_⟩
  · simpa [id_eq, deriv_id] using hreg
  · rw [sumMeanCurvature_helicoidalParam hx hz hus hreg]
    have hdz : deriv (fun _ : ℝ ↦ (0 : ℝ)) (p 0) = 0 := deriv_const (p 0) 0
    have hddx : deriv (deriv (id : ℝ → ℝ)) (p 0) = 0 := by simp [deriv_id', deriv_const']
    have hddz : deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) (p 0) = 0 := by simp [deriv_const']
    rw [hdz, hddx, hddz]
    simp

/-- **Sharpness of `α ≠ 0` for rigidity and classification.** For any `h ≠ 0`, the classical
minimal helicoid satisfies `IsSingularMinimalOn ... 0 (EuclideanSpace.single 2 1)` on its nonempty
open intersection with `halfSpace (EuclideanSpace.single 2 1)`, even though `h ≠ 0`, `v 2 = 1 ≠ 0`,
and `x = id` is not constant. -/
theorem isSingularMinimalOn_helicoid_zero {h : ℝ} (hh : h ≠ 0) :
    let e₂ : ℝ³ := EuclideanSpace.single 2 1
    let U : Set ℝ² := {p : ℝ² | helicoidalParam id (fun _ : ℝ ↦ 0) h p ∈ halfSpace e₂}
    U.Nonempty ∧ IsSingularMinimalOn (helicoidalParam id (fun _ : ℝ ↦ 0) h) 0 e₂ U := by
  intro e₂ U
  refine ⟨⟨toLp 2 ![0, h], ?_⟩, (isSingularMinimalOn_iff _ _ _ _).mpr fun p hp ↦ ?_⟩
  · dsimp only [U, e₂]
    rw [Set.mem_ofPred_eq, mem_halfSpace_iff, EuclideanSpace.inner_single_right]
    simp only [helicoidalParam_apply_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add,
      conj_trivial, one_mul]
    exact mul_self_pos.mpr hh
  · obtain ⟨hnc, hH⟩ := sumMeanCurvature_helicoid hh p
    refine ⟨hnc, hp, ?_⟩
    rw [hH, zero_mul]

end MinimalHelicoidWitness

/-! ### Rotational upper hemisphere / hyperbolic minimal plane (`h = 0`, `α = -2`, `v = e₂`) -/

section UpperHemisphereWitness

/-- Unit normal of the upper unit hemisphere `Ψ(s, t) = (cos s cos t, cos s sin t, sin s)` for
`s ∈ (0, π / 2)`. -/
theorem unitNormal_upperHemisphere {p : ℝ²} (hp : p 0 ∈ Ioo 0 (Real.pi / 2)) :
    normalCross (helicoidalParam Real.cos Real.sin 0) p ≠ 0 ∧
      unitNormal (helicoidalParam Real.cos Real.sin 0) p =
        toLp 2 ![-Real.cos (p 0) * Real.cos (p 1), -Real.cos (p 0) * Real.sin (p 1),
          -Real.sin (p 0)] := by
  have hx : HasDerivAt Real.cos (-Real.sin (p 0)) (p 0) := Real.hasDerivAt_cos (p 0)
  have hz : HasDerivAt Real.sin (Real.cos (p 0)) (p 0) := Real.hasDerivAt_sin (p 0)
  have hus : (-Real.sin (p 0)) ^ 2 + Real.cos (p 0) ^ 2 = 1 := by
    linear_combination Real.cos_sq_add_sin_sq (p 0)
  have hcos_pos : 0 < Real.cos (p 0) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.1, Real.pi_pos], hp.2⟩
  have hreg : 0 < Real.cos (p 0) ^ 2 + 0 ^ 2 * (-Real.sin (p 0)) ^ 2 := by positivity
  refine ⟨(normalCross_helicoidalParam_ne_zero_iff hx hz hus).mpr hreg, ?_⟩
  rw [unitNormal_helicoidalParam hx hz hus]
  have hsq : √(Real.cos (p 0) ^ 2 + 0 ^ 2 * (-Real.sin (p 0)) ^ 2) = Real.cos (p 0) := by
    simp [hcos_pos.le]
  rw [hsq]
  ext k
  fin_cases k
  · change (Real.cos (p 0))⁻¹ * (0 * -Real.sin (p 0) * Real.sin (p 1) -
        Real.cos (p 0) * Real.cos (p 0) * Real.cos (p 1)) = -Real.cos (p 0) * Real.cos (p 1)
    field_simp [hcos_pos.ne']
    ring
  · change (Real.cos (p 0))⁻¹ * (-0 * -Real.sin (p 0) * Real.cos (p 1) -
        Real.cos (p 0) * Real.cos (p 0) * Real.sin (p 1)) = -Real.cos (p 0) * Real.sin (p 1)
    field_simp [hcos_pos.ne']
    ring
  · change (Real.cos (p 0))⁻¹ * (Real.cos (p 0) * -Real.sin (p 0)) = -Real.sin (p 0)
    field_simp [hcos_pos.ne']

/-- Sum of principal curvatures `H = 2` of the inward-oriented upper unit hemisphere
`Ψ(s, t) = (cos s cos t, cos s sin t, sin s)` for `s ∈ (0, π / 2)`. -/
theorem sumMeanCurvature_upperHemisphere {p : ℝ²} (hp : p 0 ∈ Ioo 0 (Real.pi / 2)) :
    sumMeanCurvature (helicoidalParam Real.cos Real.sin 0) p = 2 := by
  have hx : ContDiffAt ℝ 2 Real.cos (p 0) := Real.contDiff_cos.contDiffAt
  have hz : ContDiffAt ℝ 2 Real.sin (p 0) := Real.contDiff_sin.contDiffAt
  have hdx : deriv Real.cos (p 0) = -Real.sin (p 0) := Real.deriv_cos
  have hdz : deriv Real.sin (p 0) = Real.cos (p 0) := by rw [Real.deriv_sin]
  have hddx : deriv (deriv Real.cos) (p 0) = -Real.cos (p 0) := by
    rw [Real.deriv_cos']
    have hd : HasDerivAt (fun x ↦ -Real.sin x) (-Real.cos (p 0)) (p 0) :=
      (Real.hasDerivAt_sin (p 0)).neg
    exact hd.deriv
  have hddz : deriv (deriv Real.sin) (p 0) = -Real.sin (p 0) := by
    rw [Real.deriv_sin, Real.deriv_cos]
  have hus : deriv Real.cos (p 0) ^ 2 + deriv Real.sin (p 0) ^ 2 = 1 := by
    rw [hdx, hdz]
    linear_combination Real.cos_sq_add_sin_sq (p 0)
  have hcos_pos : 0 < Real.cos (p 0) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.1, Real.pi_pos], hp.2⟩
  have hreg : 0 < Real.cos (p 0) ^ 2 + 0 ^ 2 * deriv Real.cos (p 0) ^ 2 := by positivity
  rw [sumMeanCurvature_helicoidalParam hx hz hus hreg, hdx, hdz, hddx, hddz]
  have hsq : √(Real.cos (p 0) ^ 2 + 0 ^ 2 * (-Real.sin (p 0)) ^ 2) = Real.cos (p 0) := by
    simp [hcos_pos.le]
  rw [hsq]
  have htrig : (-Real.sin (p 0)) * (-Real.sin (p 0)) - Real.cos (p 0) * (-Real.cos (p 0)) = 1 := by
    linear_combination Real.cos_sq_add_sin_sq (p 0)
  have hcos_ne : Real.cos (p 0) ≠ 0 := hcos_pos.ne'
  calc
    (((-Real.sin (p 0)) * (-Real.sin (p 0)) - Real.cos (p 0) * (-Real.cos (p 0))) *
          (Real.cos (p 0) ^ 3 + 0 ^ 2 * Real.cos (p 0)) +
        Real.cos (p 0) * (2 * 0 ^ 2 * (-Real.sin (p 0)) ^ 2 + Real.cos (p 0) ^ 2)) /
        Real.cos (p 0) ^ 3
        = (2 * Real.cos (p 0) ^ 3) / Real.cos (p 0) ^ 3 := by
            rw [htrig]; ring
    _ = 2 := by field_simp [hcos_ne]

/-- **Hyperbolic minimal witness (`α = -2`, `h = 0`, `v = (0, 0, 1)`) and sharpness of `h ≠ 0`.**
The rotational upper hemisphere (`h = 0`, `s ∈ (0, π / 2)`) lies entirely inside
`halfSpace (EuclideanSpace.single 2 1)` and satisfies the `(-2)`-singular minimal surface equation
(corresponding to a totally geodesic minimal plane in the upper halfspace model of `ℍ³`). -/
theorem isSingularMinimalOn_upperHemisphere_negTwo :
    let e₂ : ℝ³ := EuclideanSpace.single 2 1
    let I : Set ℝ := Ioo 0 (Real.pi / 2)
    let U : Set ℝ² := {p : ℝ² | p 0 ∈ I ∧ helicoidalParam Real.cos Real.sin 0 p ∈ halfSpace e₂}
    U = {p : ℝ² | p 0 ∈ I} ∧ U.Nonempty ∧
      IsSingularMinimalOn (helicoidalParam Real.cos Real.sin 0) (-2) e₂ U := by
  intro e₂ I U
  have hU_eq : U = {p : ℝ² | p 0 ∈ I} := by
    ext p
    simp only [U, e₂, Set.mem_ofPred_eq, and_iff_left_iff_imp, mem_halfSpace_iff,
      EuclideanSpace.inner_single_right, helicoidalParam_apply_two, zero_mul, add_zero,
      conj_trivial, one_mul]
    intro hp
    exact Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [hp.2, Real.pi_pos])
  refine ⟨hU_eq, ⟨toLp 2 ![Real.pi / 4, 0], ?_⟩,
    (isSingularMinimalOn_iff _ _ _ _).mpr fun p hp ↦ ?_⟩
  · rw [hU_eq]
    simp only [I, Set.mem_ofPred_eq, Matrix.cons_val_zero, mem_Ioo]
    exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  · have hpI : p 0 ∈ I := hp.1
    obtain ⟨hnc, hN⟩ := unitNormal_upperHemisphere hpI
    have hH := sumMeanCurvature_upperHemisphere hpI
    have hsin_pos : 0 < Real.sin (p 0) :=
      Real.sin_pos_of_pos_of_lt_pi hpI.1 (by linarith [hpI.2, Real.pi_pos])
    refine ⟨hnc, hp.2, ?_⟩
    rw [hH, hN]
    have hNv : ⟪toLp 2 ![-Real.cos (p 0) * Real.cos (p 1), -Real.cos (p 0) * Real.sin (p 1),
        -Real.sin (p 0)], e₂⟫ = -Real.sin (p 0) := by
      simp [e₂, EuclideanSpace.inner_single_right]
    have hPv : ⟪helicoidalParam Real.cos Real.sin 0 p, e₂⟫ = Real.sin (p 0) := by
      simp [e₂, EuclideanSpace.inner_single_right, helicoidalParam_apply_two]
    rw [hNv, hPv]
    field_simp [hsin_pos.ne']

/-- **Joint intended-domain non-vacuity of Proposition 2.1.** All hypotheses of
`pitch_eq_zero_of_isSingularMinimalOn_zAxis` hold simultaneously on the rotational upper
hemisphere (`x = cos`, `z = sin`, `I = (0, π / 2)`, `h = 0`, `α = -2`, `v = (0, 0, 1)`). -/
theorem upperHemisphere_joint_witness_prop21 :
    let e₂ : ℝ³ := EuclideanSpace.single 2 1
    let I : Set ℝ := Ioo 0 (Real.pi / 2)
    let U : Set ℝ² := {p : ℝ² | p 0 ∈ I ∧ helicoidalParam Real.cos Real.sin 0 p ∈ halfSpace e₂}
    U.Nonempty ∧ IsSingularMinimalOn (helicoidalParam Real.cos Real.sin 0) (-2) e₂ U ∧
      (0 : ℝ) = 0 := by
  intro e₂ I U
  obtain ⟨_, hUne, hsm⟩ := isSingularMinimalOn_upperHemisphere_negTwo
  have hh0 : (0 : ℝ) = 0 :=
    pitch_eq_zero_of_isSingularMinimalOn_zAxis isOpen_Ioo
      ⟨Real.pi / 4, by positivity, by linarith [Real.pi_pos]⟩
      Real.contDiff_cos.contDiffOn Real.contDiff_sin.contDiffOn
      (fun s _ ↦ by
        rw [Real.deriv_cos, Real.deriv_sin]
        linear_combination Real.cos_sq_add_sin_sq s)
      (by norm_num) hsm
  exact ⟨hUne, hsm, hh0⟩

end UpperHemisphereWitness

end

end Papers.arxiv_2507_13669
