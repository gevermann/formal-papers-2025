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

public import Papers.arxiv_2501_05804.SubsolutionWitnesses

/-!
# Spatial Non-Differentiability Counterexample (`C^∞` Section, Section 2.3 Remark)

This module formalizes a full-dimensional compact counterexample refuting the Regularity Remark
claim in Section 2.3 (`main.tex` lines 318–319) of `arXiv:2501.05804v1` asserting that
differentiability of the section `f : Y → ℝ^κ` implies spatial differentiability of `u_β(·, t)`,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Domain and quotient map**: `Y = euclideanCube 2 (-1) 1 ⊆ EuclideanSpace ℝ (Fin 2)` (matching
  ambient dimension `κ = 2`, with `0 ∈ interior Y` verified in
  `zero_mem_interior_euclideanCube_two`) and `cuspQuotient = tentCube 2 (-1) 1 ∘ Φ⁻¹`, where
  `Φ(v₀, v₁) = (v₀ - 100, v₁ - 3 v₀²)` (`cuspAmbientMap`) is a `C^∞` ambient diffeomorphism.
* **Smooth intrinsically Lipschitz section**: `cuspSection y = Φ y` is `C^∞` on `ℝ²`
  (`contDiff_cuspAmbientMap`) and intrinsically `400`-Lipschitz
  (`isIntrinsicallyLipschitzSection_cuspSection`), with smooth datum `g(z₀, z₁) = z₁ - 3 z₀²`
  (`sectionMaxCoord_cuspSection`).
* **Non-differentiability at `0 ∈ interior Y`**: Both
  `not_differentiableAt_shiftedIntrinsicHopfLax_cusp` (every `0 < β < 1` and `t > 0`) and
  `exists_not_differentiableAt_intrinsicHopfLax_cusp` (every `0 < β < 1`, explicit `t > 0`) prove
  that `u_β(·, t)` is even in `x₀` with a strictly negative right-hand slope at `0`, hence is not
  differentiable at `0`.

## Main declarations

* `cuspAmbientMap`, `cuspAmbientInv`, `contDiff_cuspAmbientMap`, `cuspAmbientHomeomorph`.
* `cuspQuotient`, `isOpenQuotientMap_cuspQuotient`, `cuspSection`, `isSectionOf_cuspSection`,
  `isIntrinsicallyLipschitzSection_cuspSection`, `sectionMaxCoord_cuspSection`,
  `zero_mem_interior_euclideanCube_two`.
* `not_differentiableAt_shiftedIntrinsicHopfLax_cusp`,
  `exists_not_differentiableAt_intrinsicHopfLax_cusp`,
  `not_differentiableWithinAt_shiftedIntrinsicHopfLax_cusp`,
  `exists_not_differentiableWithinAt_intrinsicHopfLax_cusp`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_05804

section SmoothSectionNonDifferentiable

private lemma tentUnitVal_eq_abs_sub {t : ℝ} {k : ℤ} (hk : |t - 2 * (k : ℝ)| ≤ 1) :
    tentUnitVal t = |t - 2 * (k : ℝ)| := by
  rw [tentUnitVal_def]
  refine le_antisymm ?_ ?_
  · rw [← Real.dist_eq]
    exact Metric.infDist_le_dist_of_mem ⟨k, rfl⟩
  · have hne : (Set.range fun m : ℤ ↦ (2 * (m : ℝ))).Nonempty := ⟨0, 0, by simp⟩
    rw [Metric.le_infDist hne]
    rintro _ ⟨m, rfl⟩
    rw [Real.dist_eq]
    by_cases hmk : m = k
    · subst hmk; exact le_rfl
    · have h1 : (1 : ℤ) ≤ |m - k| := Int.one_le_abs (sub_ne_zero.mpr hmk)
      have hdiff : (1 : ℝ) ≤ |(m : ℝ) - (k : ℝ)| := by
        simpa [Int.cast_abs, Int.cast_sub] using (Int.cast_le.mpr h1 : ((1 : ℤ) : ℝ) ≤ _)
      have hdiff2 : 2 ≤ |2 * (m : ℝ) - 2 * (k : ℝ)| := by
        have heq : 2 * (m : ℝ) - 2 * (k : ℝ) = 2 * ((m : ℝ) - (k : ℝ)) := by ring
        rw [heq, abs_mul, abs_of_pos zero_lt_two]; linarith
      have htri : |2 * (m : ℝ) - 2 * (k : ℝ)| ≤ |t - 2 * (m : ℝ)| + |t - 2 * (k : ℝ)| := by
        have heq : 2 * (m : ℝ) - 2 * (k : ℝ) = (t - 2 * (k : ℝ)) - (t - 2 * (m : ℝ)) := by ring
        rw [heq]; exact (abs_sub _ _).trans_eq (add_comm _ _)
      linarith

private lemma tentUnitVal_one_sub (t : ℝ) : tentUnitVal (1 - t) = 1 - tentUnitVal t := by
  let k : ℤ := ⌊(t + 1) / 2⌋
  have hk_lo : (k : ℝ) ≤ (t + 1) / 2 := Int.floor_le _
  have hk_hi : (t + 1) / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hk_abs : |t - 2 * (k : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [tentUnitVal_eq_abs_sub hk_abs]
  rcases le_or_gt 0 (t - 2 * (k : ℝ)) with hpos | hneg
  · have hk1 : |1 - t - 2 * ((-k : ℤ) : ℝ)| ≤ 1 := by
      push_cast; rw [abs_le]; constructor <;> linarith [abs_of_nonneg hpos]
    rw [tentUnitVal_eq_abs_sub hk1, abs_of_nonneg hpos]
    push_cast
    rw [show 1 - t - 2 * -(k : ℝ) = 1 - (t - 2 * (k : ℝ)) by ring,
      abs_of_nonneg (by linarith [abs_of_nonneg hpos])]
  · have hpos' : 0 < 2 * (k : ℝ) - t := by linarith
    have hk1 : |1 - t - 2 * ((1 - k : ℤ) : ℝ)| ≤ 1 := by
      push_cast; rw [abs_le]; constructor <;> linarith [(abs_of_neg hneg)]
    rw [tentUnitVal_eq_abs_sub hk1, abs_of_neg hneg]
    push_cast
    rw [show 1 - t - 2 * ((1 : ℝ) - (k : ℝ)) = -(1 - (-(t - 2 * (k : ℝ)))) by ring, abs_neg,
      abs_of_nonneg (by linarith [abs_of_neg hneg])]

private lemma coe_tentInterval_neg_unit (x : ℝ) :
    (tentInterval (-1) 1 (by norm_num) (-x) : ℝ) =
      -(tentInterval (-1) 1 (by norm_num) x : ℝ) := by
  rw [coe_tentInterval, coe_tentInterval]
  have heq : (-x - -1) / (1 - -1) = 1 - (x - -1) / (1 - -1) := by ring
  rw [heq, tentUnitVal_one_sub]
  ring

private lemma coe_tentInterval_one_three {u : ℝ} (hu1 : 1 ≤ u) (hu3 : u ≤ 3) :
    (tentInterval (-1) 1 (by norm_num) u : ℝ) = 2 - u := by
  rw [coe_tentInterval]
  have hk : |(u - -1) / (1 - -1) - 2 * ((1 : ℤ) : ℝ)| ≤ 1 := by
    push_cast; rw [abs_le]; constructor <;> linarith
  rw [tentUnitVal_eq_abs_sub hk]
  push_cast
  have hneg : (u - -1) / (1 - -1) - 2 * (1 : ℝ) ≤ 0 := by linarith
  rw [abs_of_nonpos hneg]
  ring

private lemma coe_tentInterval_three_five {u : ℝ} (hu3 : 3 ≤ u) (hu5 : u ≤ 5) :
    (tentInterval (-1) 1 (by norm_num) u : ℝ) = u - 4 := by
  rw [coe_tentInterval]
  have hk : |(u - -1) / (1 - -1) - 2 * ((1 : ℤ) : ℝ)| ≤ 1 := by
    push_cast; rw [abs_le]; constructor <;> linarith
  rw [tentUnitVal_eq_abs_sub hk]
  push_cast
  have hnn : 0 ≤ (u - -1) / (1 - -1) - 2 * (1 : ℝ) := by linarith
  rw [abs_of_nonneg hnn]
  ring

/-- Smooth parabolic shear diffeomorphism `Φ(v₀, v₁) = (v₀ - 100, v₁ - 3 v₀²)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def cuspAmbientMap (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then v.ofLp 0 - 100 else v.ofLp 1 - 3 * v.ofLp 0 ^ 2)

/-- Unfolding identity for `cuspAmbientMap`. -/
theorem cuspAmbientMap_def (v : EuclideanSpace ℝ (Fin 2)) :
    cuspAmbientMap v =
      WithLp.toLp 2
        (fun i : Fin 2 ↦ if i = 0 then v.ofLp 0 - 100 else v.ofLp 1 - 3 * v.ofLp 0 ^ 2) := by
  rw [cuspAmbientMap]

/-- Coordinate `0` of `cuspAmbientMap`. -/
@[simp]
theorem cuspAmbientMap_ofLp_zero (v : EuclideanSpace ℝ (Fin 2)) :
    (cuspAmbientMap v).ofLp 0 = v.ofLp 0 - 100 := by
  simp [cuspAmbientMap]

/-- Coordinate `1` of `cuspAmbientMap`. -/
@[simp]
theorem cuspAmbientMap_ofLp_one (v : EuclideanSpace ℝ (Fin 2)) :
    (cuspAmbientMap v).ofLp 1 = v.ofLp 1 - 3 * v.ofLp 0 ^ 2 := by
  simp [cuspAmbientMap]

/-- Inverse smooth diffeomorphism `Φ⁻¹(w₀, w₁) = (w₀ + 100, w₁ + 3 (w₀ + 100)²)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def cuspAmbientInv (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    (fun i : Fin 2 ↦ if i = 0 then w.ofLp 0 + 100 else w.ofLp 1 + 3 * (w.ofLp 0 + 100) ^ 2)

/-- Coordinate `0` of `cuspAmbientInv`. -/
@[simp]
theorem cuspAmbientInv_ofLp_zero (w : EuclideanSpace ℝ (Fin 2)) :
    (cuspAmbientInv w).ofLp 0 = w.ofLp 0 + 100 := by
  simp [cuspAmbientInv]

/-- Coordinate `1` of `cuspAmbientInv`. -/
@[simp]
theorem cuspAmbientInv_ofLp_one (w : EuclideanSpace ℝ (Fin 2)) :
    (cuspAmbientInv w).ofLp 1 = w.ofLp 1 + 3 * (w.ofLp 0 + 100) ^ 2 := by
  simp [cuspAmbientInv]

private lemma cuspAmbientInv_cuspAmbientMap (v : EuclideanSpace ℝ (Fin 2)) :
    cuspAmbientInv (cuspAmbientMap v) = v := by
  ext i
  fin_cases i <;> simp

private lemma cuspAmbientMap_cuspAmbientInv (w : EuclideanSpace ℝ (Fin 2)) :
    cuspAmbientMap (cuspAmbientInv w) = w := by
  ext i
  fin_cases i <;> simp

private noncomputable def coordProjTwo (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ where
  toFun v := v.ofLp i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i

/-- Smoothness (`C^∞`) of `cuspAmbientMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_cuspAmbientMap : ContDiff ℝ (⊤ : ℕ∞) cuspAmbientMap := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hproj : ∀ i v, (coordProjTwo i) v = v.ofLp i := fun _ _ ↦ rfl
  have heq : cuspAmbientMap = fun v : EuclideanSpace ℝ (Fin 2) ↦
      (coordProjTwo 0 v - 100) • e0 + (coordProjTwo 1 v - 3 * (coordProjTwo 0 v) ^ 2) • e1 := by
    ext v i
    fin_cases i <;> simp [cuspAmbientMap, hproj, e0, e1]
  rw [heq]
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun v : EuclideanSpace ℝ (Fin 2) ↦
      (coordProjTwo 0 v - 100) • e0) :=
    ((coordProjTwo 0).contDiff.sub contDiff_const).smul contDiff_const
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun v : EuclideanSpace ℝ (Fin 2) ↦
      (coordProjTwo 1 v - 3 * (coordProjTwo 0 v) ^ 2) • e1) :=
    ((coordProjTwo 1).contDiff.sub (contDiff_const.mul ((coordProjTwo 0).contDiff.pow 2))).smul
      contDiff_const
  exact h0.add h1

/-- Continuity of `cuspAmbientInv`. -/
@[continuity, fun_prop]
theorem continuous_cuspAmbientInv : Continuous cuspAmbientInv := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have heq : cuspAmbientInv = fun w : EuclideanSpace ℝ (Fin 2) ↦
      (w.ofLp 0 + 100) • e0 + (w.ofLp 1 + 3 * (w.ofLp 0 + 100) ^ 2) • e1 := by
    ext w i
    fin_cases i <;> simp [cuspAmbientInv, e0, e1]
  rw [heq]
  have hp0 : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hp1 : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact ((hp0.add continuous_const).smul continuous_const).add
    (((hp1.add (continuous_const.mul ((hp0.add continuous_const).pow 2))).smul continuous_const))

/-- Ambient homeomorphism `Φ` used in `cuspQuotient`. -/
noncomputable def cuspAmbientHomeomorph :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun := cuspAmbientMap
  invFun := cuspAmbientInv
  left_inv := cuspAmbientInv_cuspAmbientMap
  right_inv := cuspAmbientMap_cuspAmbientInv
  continuous_toFun := contDiff_cuspAmbientMap.continuous
  continuous_invFun := continuous_cuspAmbientInv

/-- Full-dimensional open quotient map `π : ℝ² → euclideanCube 2 (-1) 1` defined by
`tentCube 2 (-1) 1 ∘ Φ⁻¹`. -/
noncomputable def cuspQuotient (v : EuclideanSpace ℝ (Fin 2)) : euclideanCube 2 (-1) 1 :=
  tentCube 2 (-1) 1 (by norm_num) (cuspAmbientInv v)

/-- Unfolding identity for `cuspQuotient`. -/
theorem cuspQuotient_def (v : EuclideanSpace ℝ (Fin 2)) :
    cuspQuotient v = tentCube 2 (-1) 1 (by norm_num) (cuspAmbientInv v) := by
  rw [cuspQuotient]

/-- `cuspQuotient : EuclideanSpace ℝ (Fin 2) → euclideanCube 2 (-1) 1` is an open quotient map. -/
theorem isOpenQuotientMap_cuspQuotient : _root_.IsOpenQuotientMap cuspQuotient := by
  have heq : cuspQuotient = tentCube 2 (-1) 1 (by norm_num) ∘ cuspAmbientHomeomorph.symm := rfl
  rw [heq]
  exact (isOpenQuotientMap_tentCube 2 (-1) 1 (by norm_num)).comp
    ⟨cuspAmbientHomeomorph.symm.surjective, cuspAmbientHomeomorph.symm.continuous,
      cuspAmbientHomeomorph.symm.isOpenMap⟩

/-- Continuity of `cuspQuotient`. -/
@[continuity, fun_prop]
theorem continuous_cuspQuotient : Continuous cuspQuotient :=
  isOpenQuotientMap_cuspQuotient.continuous

/-- Smooth (`C^∞`) section `f : euclideanCube 2 (-1) 1 → ℝ²` given by `y ↦ Φ y`. -/
noncomputable def cuspSection (y : euclideanCube 2 (-1) 1) : EuclideanSpace ℝ (Fin 2) :=
  cuspAmbientMap y.1

/-- Unfolding identity for `cuspSection`. -/
theorem cuspSection_def (y : euclideanCube 2 (-1) 1) :
    cuspSection y = cuspAmbientMap y.1 := by
  rw [cuspSection]

/-- `cuspSection` is a section of `cuspQuotient`. -/
theorem isSectionOf_cuspSection : IsSectionOf cuspQuotient cuspSection := by
  intro y
  rw [cuspQuotient_def, cuspSection_def, cuspAmbientInv_cuspAmbientMap]
  exact isSectionOf_val_tentCube 2 (-1) 1 (by norm_num) y

/-- Continuity of `cuspSection`. -/
@[continuity, fun_prop]
theorem continuous_cuspSection : Continuous cuspSection :=
  contDiff_cuspAmbientMap.continuous.comp continuous_subtype_val

/-- `cuspSection` is an intrinsically `400`-Lipschitz section of `cuspQuotient`. -/
theorem isIntrinsicallyLipschitzSection_cuspSection :
    IsIntrinsicallyLipschitzSection cuspQuotient 400 cuspSection := by
  refine ⟨by norm_num, isSectionOf_cuspSection, fun y z ↦ ?_⟩
  have hy0 : -1 ≤ y.1.ofLp 0 ∧ y.1.ofLp 0 ≤ 1 := y.2 0
  have hz0 : -1 ≤ z.1.ofLp 0 ∧ z.1.ofLp 0 ≤ 1 := z.2 0
  have hy1 : -1 ≤ y.1.ofLp 1 ∧ y.1.ofLp 1 ≤ 1 := y.2 1
  have hz1 : -1 ≤ z.1.ofLp 1 ∧ z.1.ofLp 1 ≤ 1 := z.2 1
  have hnum_sq : dist (cuspSection y) (cuspSection z) ^ 2 ≤ 73 * ‖y.1 - z.1‖ ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, cuspSection_def, cuspAmbientMap_ofLp_zero, cuspAmbientMap_ofLp_one]
    have hsum : (y.1.ofLp 0 + z.1.ofLp 0) ^ 2 ≤ 4 := by
      have habs : |y.1.ofLp 0 + z.1.ofLp 0| ≤ |(2 : ℝ)| := by
        simpa [abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] using abs_le.mpr ⟨by linarith, by linarith⟩
      exact (sq_le_sq.mpr habs).trans_eq (by norm_num)
    have hdiff : (y.1.ofLp 1 - 3 * y.1.ofLp 0 ^ 2 - (z.1.ofLp 1 - 3 * z.1.ofLp 0 ^ 2)) =
        (y.1.ofLp 1 - z.1.ofLp 1) - 3 * (y.1.ofLp 0 + z.1.ofLp 0) * (y.1.ofLp 0 - z.1.ofLp 0) := by
      ring
    rw [hdiff]
    nlinarith [sq_nonneg ((y.1.ofLp 1 - z.1.ofLp 1) +
      3 * (y.1.ofLp 0 + z.1.ofLp 0) * (y.1.ofLp 0 - z.1.ofLp 0)),
      sq_nonneg (y.1.ofLp 0 - z.1.ofLp 0)]
  rw [mul_comm (400 : ℝ), ← div_le_iff₀ (by positivity : (0 : ℝ) < 400)]
  rw [Metric.le_infDist (isSectionOf_cuspSection.preimage_singleton_nonempty z)]
  intro w hw
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 400), mul_comm (dist (cuspSection y) w)]
  rw [mem_preimage, mem_singleton_iff, cuspQuotient_def] at hw
  let u : EuclideanSpace ℝ (Fin 2) := cuspAmbientInv w
  have hw_eq : w = cuspAmbientMap u := (cuspAmbientMap_cuspAmbientInv w).symm
  have hcube_sq : ‖y.1 - z.1‖ ^ 2 ≤ 2180 * dist (cuspSection y) w ^ 2 := by
    by_cases hu0 : 10 ≤ |u.ofLp 0|
    · have hyu0 : 9 ≤ |y.1.ofLp 0 - u.ofLp 0| := by
        have htri := abs_sub_abs_le_abs_sub (u.ofLp 0) (y.1.ofLp 0)
        have habs_y : |y.1.ofLp 0| ≤ 1 := abs_le.mpr hy0
        rw [abs_sub_comm] at htri
        linarith
      have h81 : 81 ≤ dist (cuspSection y) w ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hw_eq]
        simp only [PiLp.sub_apply, cuspSection_def, cuspAmbientMap_ofLp_zero]
        have hsq81 : 81 ≤ (y.1.ofLp 0 - 100 - (u.ofLp 0 - 100)) ^ 2 := by
          rw [show y.1.ofLp 0 - 100 - (u.ofLp 0 - 100) = y.1.ofLp 0 - u.ofLp 0 by ring, ← sq_abs]
          nlinarith
        linarith [sq_nonneg ((cuspAmbientMap y.1).ofLp 1 - (cuspAmbientMap u).ofLp 1)]
      have hyz8 : ‖y.1 - z.1‖ ^ 2 ≤ 8 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply]
        have h0_sq : (y.1.ofLp 0 - z.1.ofLp 0) ^ 2 ≤ 4 := by nlinarith
        have h1_sq : (y.1.ofLp 1 - z.1.ofLp 1) ^ 2 ≤ 4 := by nlinarith
        linarith
      linarith
    · have hu_abs : |u.ofLp 0| < 10 := not_le.mp hu0
      have htent := (lipschitzWith_tentCube 2 (-1) 1 (by norm_num)).dist_le_mul y.1 u
      have hty : tentCube 2 (-1) 1 (by norm_num) y.1 = y :=
        isSectionOf_val_tentCube 2 (-1) 1 (by norm_num) y
      rw [hty, hw, NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm, dist_eq_norm] at htent
      have hsq_tent : ‖y.1 - z.1‖ ^ 2 ≤ ‖y.1 - u‖ ^ 2 :=
        sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr htent
      have hΔ : ‖y.1 - u‖ ^ 2 ≤ 2180 * dist (cuspSection y) w ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, dist_eq_norm,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hw_eq]
        simp only [PiLp.sub_apply, cuspSection_def, cuspAmbientMap_ofLp_zero,
          cuspAmbientMap_ofLp_one]
        let Δ₀ : ℝ := y.1.ofLp 0 - 100 - (u.ofLp 0 - 100)
        let Δ₁ : ℝ := y.1.ofLp 1 - 3 * y.1.ofLp 0 ^ 2 - (u.ofLp 1 - 3 * u.ofLp 0 ^ 2)
        have hyu0 : y.1.ofLp 0 - u.ofLp 0 = Δ₀ := by dsimp [Δ₀]; ring
        have hyu1 : y.1.ofLp 1 - u.ofLp 1 = Δ₁ + 3 * (y.1.ofLp 0 + u.ofLp 0) * Δ₀ := by
          dsimp [Δ₀, Δ₁]; ring
        have hsum11 : (y.1.ofLp 0 + u.ofLp 0) ^ 2 ≤ 121 := by
          have habs : |y.1.ofLp 0 + u.ofLp 0| ≤ 11 :=
            (abs_add_le _ _).trans (by linarith [abs_le.mpr hy0, hu_abs])
          nlinarith [(abs_le.mp habs).1, (abs_le.mp habs).2]
        rw [hyu0, hyu1]
        nlinarith [sq_nonneg (Δ₁ - 3 * (y.1.ofLp 0 + u.ofLp 0) * Δ₀), sq_nonneg Δ₀, sq_nonneg Δ₁]
      exact hsq_tent.trans hΔ
  have hsq_final : dist (cuspSection y) (cuspSection z) ^ 2 ≤
      (400 * dist (cuspSection y) w) ^ 2 := by
    calc
      dist (cuspSection y) (cuspSection z) ^ 2 ≤ 73 * ‖y.1 - z.1‖ ^ 2 := hnum_sq
      _ ≤ 73 * (2180 * dist (cuspSection y) w ^ 2) :=
        mul_le_mul_of_nonneg_left hcube_sq (by norm_num)
      _ ≤ (400 * dist (cuspSection y) w) ^ 2 := by nlinarith [sq_nonneg (dist (cuspSection y) w)]
  exact (sq_le_sq₀ dist_nonneg (mul_nonneg (by norm_num) dist_nonneg)).mp hsq_final

/-- Exact evaluation `sectionMaxCoord cuspSection z = z₁ - 3 * z₀ ^ 2` on `euclideanCube 2 (-1) 1`.
-/
theorem sectionMaxCoord_cuspSection (z : euclideanCube 2 (-1) 1) :
    sectionMaxCoord cuspSection z = z.1.ofLp 1 - 3 * z.1.ofLp 0 ^ 2 := by
  rw [sectionMaxCoord_apply]
  refine le_antisymm ?_ ?_
  · rw [maxCoord_le_iff]
    intro i
    have hz0 : z.1.ofLp 0 ^ 2 ≤ 1 := by nlinarith [(z.2 0).1, (z.2 0).2]
    fin_cases i
    · change z.1.ofLp 0 - 100 ≤ z.1.ofLp 1 - 3 * z.1.ofLp 0 ^ 2
      linarith [(z.2 0).2, (z.2 1).1]
    · exact le_rfl
  · simpa [cuspSection_def] using ofLp_le_maxCoord (cuspSection z) 1

private noncomputable def cuspPtAmbient (h : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then h else 0)

private lemma mem_euclideanCube_cuspPtAmbient {h : ℝ} (hh : |h| ≤ 1) :
    cuspPtAmbient h ∈ euclideanCube 2 (-1) 1 := by
  intro i
  rw [abs_le] at hh
  fin_cases i <;> simp [cuspPtAmbient, hh.1, hh.2]

/-- The origin `0 : EuclideanSpace ℝ (Fin 2)` lies in the interior of `euclideanCube 2 (-1) 1`. -/
theorem zero_mem_interior_euclideanCube_two :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (euclideanCube 2 (-1) 1) := by
  refine mem_interior.mpr
    ⟨Metric.ball 0 1, ?_, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
  intro v hv i
  rw [Metric.mem_ball, dist_zero_right] at hv
  have hle : |v.ofLp i| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt hv
  exact abs_le.mp hle.le

private lemma hasDerivAt_cuspPtAmbient :
    HasDerivAt cuspPtAmbient (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 := by
  have heq : cuspPtAmbient = fun h : ℝ ↦ h • (EuclideanSpace.single 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) := by
    ext h i
    fin_cases i <;> simp [cuspPtAmbient]
  rw [heq]
  simpa using (hasDerivAt_id' (0 : ℝ)).smul_const
    (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))

private theorem fiberHopfLax_cusp_neg (r : ℝ) {h : ℝ} (hh : |h| ≤ 1) :
    fiberHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag r
        ⟨cuspPtAmbient (-h), mem_euclideanCube_cuspPtAmbient (by simpa [abs_neg] using hh)⟩ =
      fiberHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag r
        ⟨cuspPtAmbient h, mem_euclideanCube_cuspPtAmbient hh⟩ := by
  let negZ : euclideanCube 2 (-1) 1 ≃ euclideanCube 2 (-1) 1 :=
    { toFun := fun z ↦ ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -z.1.ofLp 0 else z.1.ofLp 1),
        fun i ↦ by
          fin_cases i
          · simpa using (⟨by linarith [(z.2 0).2], by linarith [(z.2 0).1]⟩ :
              -z.1.ofLp 0 ∈ Icc (-1 : ℝ) 1)
          · simpa using z.2 1⟩
      invFun := fun z ↦ ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -z.1.ofLp 0 else z.1.ofLp 1),
        fun i ↦ by
          fin_cases i
          · simpa using (⟨by linarith [(z.2 0).2], by linarith [(z.2 0).1]⟩ :
              -z.1.ofLp 0 ∈ Icc (-1 : ℝ) 1)
          · simpa using z.2 1⟩
      left_inv := fun z ↦ by ext i; fin_cases i <;> simp
      right_inv := fun z ↦ by ext i; fin_cases i <;> simp }
  let refl : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v ↦
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -v.ofLp 0 - 200 else v.ofLp 1)
  have hrefl_iso : Isometry refl := by
    refine Isometry.of_dist_eq fun a b ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [PiLp.sub_apply, refl]
    simp; ring
  have hrefl_inv : ∀ w, refl (refl w) = w := fun w ↦ by
    ext i
    fin_cases i <;> simp [refl]
  have hrefl_pt : refl (cuspSection ⟨cuspPtAmbient h, mem_euclideanCube_cuspPtAmbient hh⟩) =
      cuspSection ⟨cuspPtAmbient (-h), mem_euclideanCube_cuspPtAmbient
        (by simpa [abs_neg] using hh)⟩ := by
    ext i
    fin_cases i
    · simp [refl, cuspSection_def, cuspPtAmbient]; ring
    · simp [refl, cuspSection_def, cuspPtAmbient]
  have hrefl_pre : ∀ z : euclideanCube 2 (-1) 1,
      refl '' (cuspQuotient ⁻¹' {z}) = cuspQuotient ⁻¹' {negZ z} := by
    intro z
    have hquot : ∀ v : EuclideanSpace ℝ (Fin 2), cuspQuotient (refl v) = negZ (cuspQuotient v) := by
      intro v
      rw [cuspQuotient_def, cuspQuotient_def]
      ext i
      fin_cases i
      · simp only [refl, negZ, Equiv.coe_fn_mk, ofLp_coe_tentCube,
          cuspAmbientInv_ofLp_zero, PiLp.toLp_apply, Fin.isValue, ↓reduceIte, Fin.zero_eta]
        rw [show -v.ofLp 0 - 200 + 100 = -(v.ofLp 0 + 100) by ring, coe_tentInterval_neg_unit]
      · simp only [refl, negZ, Equiv.coe_fn_mk, ofLp_coe_tentCube, Fin.mk_one,
          cuspAmbientInv_ofLp_one, PiLp.toLp_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
        congr 2; ring
    ext w
    simp only [mem_image, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨v, rfl, rfl⟩; exact hquot v
    · intro hw
      refine ⟨refl w, ?_, hrefl_inv w⟩
      have hinj : negZ (cuspQuotient (refl w)) = negZ z := by
        rw [← hquot, hrefl_inv]; exact hw
      exact negZ.injective hinj
  rw [fiberHopfLax_def, fiberHopfLax_def]
  refine Equiv.iInf_congr negZ fun z ↦ ?_
  have hneg_neg : negZ (negZ z) = z := negZ.right_inv z
  have hnorm_eq :
      ‖cuspSection ⟨cuspPtAmbient h, mem_euclideanCube_cuspPtAmbient hh⟩ -
          closestFiberPoint isSectionOf_cuspSection continuous_cuspQuotient
            (cuspSection ⟨cuspPtAmbient h, mem_euclideanCube_cuspPtAmbient hh⟩) (negZ z)‖ =
        ‖cuspSection ⟨cuspPtAmbient (-h), mem_euclideanCube_cuspPtAmbient
              (by simpa [abs_neg] using hh)⟩ -
            closestFiberPoint isSectionOf_cuspSection continuous_cuspQuotient
              (cuspSection ⟨cuspPtAmbient (-h), mem_euclideanCube_cuspPtAmbient
                (by simpa [abs_neg] using hh)⟩) z‖ := by
    rw [norm_sub_closestFiberPoint, norm_sub_closestFiberPoint, ← hrefl_pt]
    conv_rhs => rw [← hneg_neg, ← hrefl_pre (negZ z)]
    exact (Metric.infDist_image hrefl_iso).symm
  have hg_eq : sectionMaxCoord cuspSection (negZ z) = sectionMaxCoord cuspSection z := by
    rw [sectionMaxCoord_cuspSection, sectionMaxCoord_cuspSection]
    simp [negZ]
  rw [quadraticLag_def, quadraticLag_def, norm_smul, norm_smul, hnorm_eq, hg_eq]

private theorem fiberHopfLax_cusp_zero_eq {r : ℝ} (hr : 1 / 6 ≤ r) :
    fiberHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag r
        ⟨cuspPtAmbient 0, mem_euclideanCube_cuspPtAmbient (by norm_num)⟩ =
      1 / (2 * r) - 4 := by
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr
  let p0 : euclideanCube 2 (-1) 1 :=
    ⟨cuspPtAmbient 0, mem_euclideanCube_cuspPtAmbient (by norm_num)⟩
  have : Nonempty (euclideanCube 2 (-1) 1) := ⟨p0⟩
  let zBot : euclideanCube 2 (-1) 1 :=
    ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1),
      fun i ↦ by fin_cases i <;> simp⟩
  let wBot : EuclideanSpace ℝ (Fin 2) :=
    cuspAmbientMap (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 3))
  have hwBot_mem : wBot ∈ cuspQuotient ⁻¹' {zBot} := by
    rw [mem_preimage, mem_singleton_iff, cuspQuotient_def]
    dsimp only [wBot]
    rw [cuspAmbientInv_cuspAmbientMap]
    ext i
    rw [ofLp_coe_tentCube]
    fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte]
      rw [tentInterval_of_mem_Icc (-1) 1 (by norm_num) ⟨by norm_num, le_rfl⟩]; simp [zBot]
    · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte]
      rw [coe_tentInterval_one_three (by norm_num : (1 : ℝ) ≤ 3) le_rfl]; simp [zBot]; norm_num
  refine le_antisymm ?_ ?_
  · have hle := fiberHopfLax_le isSectionOf_cuspSection continuous_cuspQuotient
      continuous_cuspSection bddBelow_range_quadraticLag hr_pos.le p0 zBot
    have hinf : Metric.infDist (cuspSection p0) (cuspQuotient ⁻¹' {zBot}) ≤ 1 := by
      refine (Metric.infDist_le_dist_of_mem hwBot_mem).trans_eq ?_
      rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      simp [p0, cuspSection_def, cuspPtAmbient, wBot]
      norm_num
    have hnorm : ‖cuspSection p0 -
        closestFiberPoint isSectionOf_cuspSection continuous_cuspQuotient (cuspSection p0) zBot‖ =
        Metric.infDist (cuspSection p0) (cuspQuotient ⁻¹' {zBot}) :=
      norm_sub_closestFiberPoint isSectionOf_cuspSection continuous_cuspQuotient
        (cuspSection p0) zBot
    have hquad_le : r * quadraticLag (r⁻¹ • (cuspSection p0 -
        closestFiberPoint isSectionOf_cuspSection continuous_cuspQuotient
          (cuspSection p0) zBot)) ≤ 1 / (2 * r) := by
      rw [quadraticLag_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), hnorm]
      have hsq : Metric.infDist (cuspSection p0) (cuspQuotient ⁻¹' {zBot}) ^ 2 ≤ 1 := by
        nlinarith [Metric.infDist_nonneg (x := cuspSection p0) (s := cuspQuotient ⁻¹' {zBot})]
      calc
        r * ((1 / 2 : ℝ) * (r⁻¹ * Metric.infDist (cuspSection p0) (cuspQuotient ⁻¹' {zBot})) ^ 2) =
            Metric.infDist (cuspSection p0) (cuspQuotient ⁻¹' {zBot}) ^ 2 / (2 * r) := by
          field_simp [hr_pos.ne']
        _ ≤ 1 / (2 * r) := div_le_div_of_nonneg_right hsq (by positivity)
    have hgBot : sectionMaxCoord cuspSection zBot = -4 := by
      rw [sectionMaxCoord_cuspSection]; simp [zBot]; norm_num
    linarith
  · refine le_fiberHopfLax isSectionOf_cuspSection continuous_cuspQuotient fun z ↦ ?_
    let w := closestFiberPoint isSectionOf_cuspSection continuous_cuspQuotient (cuspSection p0) z
    have hw_mem : w ∈ cuspQuotient ⁻¹' {z} :=
      closestFiberPoint_mem isSectionOf_cuspSection continuous_cuspQuotient (cuspSection p0) z
    let u := cuspAmbientInv w
    have hw_eq : w = cuspAmbientMap u := (cuspAmbientMap_cuspAmbientInv w).symm
    have hz_eq : z = tentCube 2 (-1) 1 (by norm_num) u := by
      simpa [cuspQuotient_def, mem_preimage, mem_singleton_iff] using hw_mem.symm
    have hg_ge : -4 ≤ sectionMaxCoord cuspSection z := by
      rw [sectionMaxCoord_cuspSection]
      have hz0sq : z.1.ofLp 0 ^ 2 ≤ 1 := by nlinarith [(z.2 0).1, (z.2 0).2]
      linarith [(z.2 1).1]
    have hrew_q : r * quadraticLag (r⁻¹ • (cuspSection p0 - w)) =
        (u.ofLp 0 ^ 2 + (u.ofLp 1 - 3 * u.ofLp 0 ^ 2) ^ 2) / (2 * r) := by
      rw [quadraticLag_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), mul_pow,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hw_eq]
      simp only [p0, PiLp.sub_apply, cuspSection_def, cuspPtAmbient, cuspAmbientMap_ofLp_zero,
        cuspAmbientMap_ofLp_one, one_ne_zero, ↓reduceIte]
      have h0 : (0 : ℝ) - 100 - (u.ofLp 0 - 100) = -u.ofLp 0 := by ring
      have h1 : (0 : ℝ) - 3 * 0 ^ 2 - (u.ofLp 1 - 3 * u.ofLp 0 ^ 2) =
          -(u.ofLp 1 - 3 * u.ofLp 0 ^ 2) := by ring
      rw [h0, h1, neg_sq, neg_sq]
      field_simp [hr_pos.ne']
    rw [hrew_q]
    by_cases hu0 : 1 ≤ |u.ofLp 0|
    · have hu0_sq : 1 ≤ u.ofLp 0 ^ 2 := by
        rw [← sq_abs]; nlinarith
      have hdiv : 1 / (2 * r) ≤ (u.ofLp 0 ^ 2 + (u.ofLp 1 - 3 * u.ofLp 0 ^ 2) ^ 2) / (2 * r) :=
        div_le_div_of_nonneg_right (by linarith [sq_nonneg (u.ofLp 1 - 3 * u.ofLp 0 ^ 2)])
          (by positivity)
      linarith
    · have hu0_lt : |u.ofLp 0| < 1 := not_le.mp hu0
      have hu0_icc : u.ofLp 0 ∈ Icc (-1 : ℝ) 1 := (abs_lt.mp hu0_lt) |>.imp le_of_lt le_of_lt
      have hz0 : z.1.ofLp 0 = u.ofLp 0 := by
        rw [hz_eq, ofLp_coe_tentCube, tentInterval_of_mem_Icc (-1) 1 (by norm_num) hu0_icc]
      by_cases ht_ge : 1 ≤ |u.ofLp 1 - 3 * u.ofLp 0 ^ 2|
      · have ht_sq : 1 ≤ (u.ofLp 1 - 3 * u.ofLp 0 ^ 2) ^ 2 := by
          rw [← sq_abs]; nlinarith
        have hdiv : 1 / (2 * r) ≤
            (u.ofLp 0 ^ 2 + (u.ofLp 1 - 3 * u.ofLp 0 ^ 2) ^ 2) / (2 * r) :=
          div_le_div_of_nonneg_right (by linarith [sq_nonneg (u.ofLp 0)]) (by positivity)
        linarith
      · have ht_lt : |u.ofLp 1 - 3 * u.ofLp 0 ^ 2| < 1 := not_le.mp ht_ge
        obtain ⟨ht_lo, ht_hi⟩ := abs_lt.mp ht_lt
        have hu0_sq : u.ofLp 0 ^ 2 ≤ 1 := by nlinarith [hu0_icc.1, hu0_icc.2]
        have hu1_lo : -1 < u.ofLp 1 := by nlinarith [sq_nonneg (u.ofLp 0)]
        have hu1_hi : u.ofLp 1 < 4 := by nlinarith
        have h3r : 1 / (2 * r) ≤ 3 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        by_cases hu1_1 : u.ofLp 1 ≤ 1
        · have hz1 : z.1.ofLp 1 = u.ofLp 1 := by
            rw [hz_eq, ofLp_coe_tentCube,
              tentInterval_of_mem_Icc (-1) 1 (by norm_num) ⟨hu1_lo.le, hu1_1⟩]
          rw [sectionMaxCoord_cuspSection, hz0, hz1]
          have hpos1 : 0 ≤ (u.ofLp 1 - 3 * u.ofLp 0 ^ 2) ^ 2 / (2 * r) +
              (u.ofLp 1 - 3 * u.ofLp 0 ^ 2 + 4) - 1 / (2 * r) := by
            have hlow : -1 < u.ofLp 1 - 3 * u.ofLp 0 ^ 2 := ht_lo
            linarith [div_nonneg (sq_nonneg (u.ofLp 1 - 3 * u.ofLp 0 ^ 2))
              (by positivity : 0 ≤ 2 * r)]
          have hdiv : (u.ofLp 1 - 3 * u.ofLp 0 ^ 2) ^ 2 / (2 * r) ≤
              (u.ofLp 0 ^ 2 + (u.ofLp 1 - 3 * u.ofLp 0 ^ 2) ^ 2) / (2 * r) :=
            div_le_div_of_nonneg_right (by linarith [sq_nonneg (u.ofLp 0)]) (by positivity)
          linarith
        · have hu1_gt1 : 1 < u.ofLp 1 := not_le.mp hu1_1
          have hdiff_r : 0 ≤ (3 - 1 / (2 * r)) * (1 - u.ofLp 0 ^ 2) :=
            mul_nonneg (by linarith) (by linarith)
          have hsplit : (u.ofLp 0 ^ 2 + (u.ofLp 1 - 3 * u.ofLp 0 ^ 2) ^ 2) / (2 * r) -
              1 / (2 * r) =
              (u.ofLp 1 - 3 * u.ofLp 0 ^ 2) ^ 2 / (2 * r) -
                (1 / (2 * r)) * (1 - u.ofLp 0 ^ 2) := by ring
          by_cases hu1_3 : u.ofLp 1 ≤ 3
          · have hz1 : z.1.ofLp 1 = 2 - u.ofLp 1 := by
              rw [hz_eq, ofLp_coe_tentCube, coe_tentInterval_one_three hu1_gt1.le hu1_3]
            rw [sectionMaxCoord_cuspSection, hz0, hz1]
            have hident : ((u.ofLp 0 ^ 2 + (u.ofLp 1 - 3 * u.ofLp 0 ^ 2) ^ 2) / (2 * r) +
                (2 - u.ofLp 1 - 3 * u.ofLp 0 ^ 2)) - (1 / (2 * r) - 4) =
                (u.ofLp 1 - 3 * u.ofLp 0 ^ 2) ^ 2 / (2 * r) + (3 - u.ofLp 1) +
                  (3 - 1 / (2 * r)) * (1 - u.ofLp 0 ^ 2) := by ring
            linarith [div_nonneg (sq_nonneg (u.ofLp 1 - 3 * u.ofLp 0 ^ 2))
              (by positivity : 0 ≤ 2 * r)]
          · have hu1_gt3 : 3 < u.ofLp 1 := not_le.mp hu1_3
            have hz1 : z.1.ofLp 1 = u.ofLp 1 - 4 := by
              rw [hz_eq, ofLp_coe_tentCube,
                coe_tentInterval_three_five hu1_gt3.le (by linarith : u.ofLp 1 ≤ 5)]
            rw [sectionMaxCoord_cuspSection, hz0, hz1]
            have hident : ((u.ofLp 0 ^ 2 + (u.ofLp 1 - 3 * u.ofLp 0 ^ 2) ^ 2) / (2 * r) +
                (u.ofLp 1 - 4 - 3 * u.ofLp 0 ^ 2)) - (1 / (2 * r) - 4) =
                (u.ofLp 1 - 3 * u.ofLp 0 ^ 2) ^ 2 / (2 * r) + (u.ofLp 1 - 3) +
                  (3 - 1 / (2 * r)) * (1 - u.ofLp 0 ^ 2) := by ring
            linarith [div_nonneg (sq_nonneg (u.ofLp 1 - 3 * u.ofLp 0 ^ 2))
              (by positivity : 0 ≤ 2 * r)]

private theorem fiberHopfLax_cusp_sub_zero_le_of_ge {r h : ℝ} (hr : 1 / 6 ≤ r) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1 / 10) :
    fiberHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag r
        ⟨cuspPtAmbient h, mem_euclideanCube_cuspPtAmbient (abs_le.mpr ⟨by linarith, by linarith⟩)⟩ -
      fiberHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag r
        ⟨cuspPtAmbient 0, mem_euclideanCube_cuspPtAmbient (by norm_num)⟩ ≤ -(3 / (4 * r)) * h := by
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hh_mem : |h| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  let ph : euclideanCube 2 (-1) 1 := ⟨cuspPtAmbient h, mem_euclideanCube_cuspPtAmbient hh_mem⟩
  let zBot : euclideanCube 2 (-1) 1 :=
    ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1),
      fun i ↦ by fin_cases i <;> simp⟩
  let wBot : EuclideanSpace ℝ (Fin 2) :=
    cuspAmbientMap (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 3))
  have hwBot_mem : wBot ∈ cuspQuotient ⁻¹' {zBot} := by
    rw [mem_preimage, mem_singleton_iff, cuspQuotient_def]
    dsimp only [wBot]
    rw [cuspAmbientInv_cuspAmbientMap]
    ext i
    rw [ofLp_coe_tentCube]
    fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte]
      rw [tentInterval_of_mem_Icc (-1) 1 (by norm_num) ⟨by norm_num, le_rfl⟩]; simp [zBot]
    · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte]
      rw [coe_tentInterval_one_three (by norm_num : (1 : ℝ) ≤ 3) le_rfl]; simp [zBot]; norm_num
  have hle := fiberHopfLax_le isSectionOf_cuspSection continuous_cuspQuotient
    continuous_cuspSection bddBelow_range_quadraticLag hr_pos.le ph zBot
  have hinf_sq : Metric.infDist (cuspSection ph) (cuspQuotient ⁻¹' {zBot}) ^ 2 ≤
      (h - 1) ^ 2 + 9 * h ^ 4 := by
    have hd := Metric.infDist_le_dist_of_mem hwBot_mem (x := cuspSection ph)
    have hsq := sq_le_sq₀ (Metric.infDist_nonneg) dist_nonneg |>.mpr hd
    refine hsq.trans_eq ?_
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [ph, cuspSection_def, cuspPtAmbient, wBot]
    ring
  have hnorm : ‖cuspSection ph -
      closestFiberPoint isSectionOf_cuspSection continuous_cuspQuotient (cuspSection ph) zBot‖ =
      Metric.infDist (cuspSection ph) (cuspQuotient ⁻¹' {zBot}) :=
    norm_sub_closestFiberPoint isSectionOf_cuspSection continuous_cuspQuotient (cuspSection ph) zBot
  have hquad_le : r * quadraticLag (r⁻¹ • (cuspSection ph -
      closestFiberPoint isSectionOf_cuspSection continuous_cuspQuotient (cuspSection ph) zBot)) ≤
      (1 - (3 / 2 : ℝ) * h) / (2 * r) := by
    rw [quadraticLag_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), hnorm]
    have hpoly : (h - 1) ^ 2 + 9 * h ^ 4 ≤ 1 - (3 / 2 : ℝ) * h := by
      have h9 : h ^ 2 + 9 * h ^ 4 ≤ (1 / 2 : ℝ) * h := by
        nlinarith [sq_nonneg h, mul_nonneg hh0 (by linarith : 0 ≤ 1 / 10 - h)]
      linarith
    calc
      r * ((1 / 2 : ℝ) * (r⁻¹ * Metric.infDist (cuspSection ph) (cuspQuotient ⁻¹' {zBot})) ^ 2) =
          Metric.infDist (cuspSection ph) (cuspQuotient ⁻¹' {zBot}) ^ 2 / (2 * r) := by
        field_simp [hr_pos.ne']
      _ ≤ (1 - (3 / 2 : ℝ) * h) / (2 * r) :=
        div_le_div_of_nonneg_right (hinf_sq.trans hpoly) (by positivity)
  have hgBot : sectionMaxCoord cuspSection zBot = -4 := by
    rw [sectionMaxCoord_cuspSection]; simp [zBot]; norm_num
  rw [fiberHopfLax_cusp_zero_eq hr]
  have hid : (1 - (3 / 2 : ℝ) * h) / (2 * r) - 4 - (1 / (2 * r) - 4) = -(3 / (4 * r)) * h := by
    field_simp [hr_pos.ne']
    ring
  linarith

/-- **Main Remark Counterexample (Shifted)**: on
`Y = euclideanCube 2 (-1) 1 ⊆ EuclideanSpace ℝ (Fin 2)` with open quotient map `cuspQuotient` and
`C^∞` intrinsically `400`-Lipschitz section `cuspSection`, for **every** `0 < β < 1` and **every**
`t > 0`, `shiftedIntrinsicHopfLax ... β t` (extended via `cubeClamp 2 (-1) 1`) is not
differentiable at the interior point `0 ∈ interior (euclideanCube 2 (-1) 1)`. -/
theorem not_differentiableAt_shiftedIntrinsicHopfLax_cusp {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) :
    ¬ DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 2) ↦
      shiftedIntrinsicHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag β t
        (cubeClamp 2 (-1) 1 (by norm_num) v)) 0 := by
  let U : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦
    shiftedIntrinsicHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag β t
      (cubeClamp 2 (-1) 1 (by norm_num) v)
  intro hdiff
  let φ : ℝ → ℝ := fun h ↦ U (cuspPtAmbient h)
  have h0_pt : cuspPtAmbient 0 = 0 := by ext i; fin_cases i <;> simp [cuspPtAmbient]
  have hdiff_φ : DifferentiableAt ℝ φ 0 :=
    (h0_pt ▸ hdiff).comp (0 : ℝ) hasDerivAt_cuspPtAmbient.differentiableAt
  have hd : HasDerivAt φ (deriv φ 0) 0 := hdiff_φ.hasDerivAt
  let c : ℝ := ∫ r in Ioi (0 : ℝ), (3 / (4 * (1 + r))) * inverseStableDensity β r t
  have hint_oi := integrableOn_inverseStableDensity hβ0 hβ1 ht
  have hint_c :
      IntegrableOn (fun r : ℝ ↦ (3 / (4 * (1 + r))) * inverseStableDensity β r t)
        (Ioi 0) volume := by
    refine (hint_oi.const_mul (3 / 4 : ℝ)).mono' ?_ ?_
    · have hm : Measurable (fun r : ℝ ↦ (3 / (4 * (1 + r))) * inverseStableDensity β r t) :=
        (measurable_const.div (measurable_const.mul (measurable_const.add measurable_id))).mul
          (measurable_inverseStableDensity β t)
      exact hm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_pos : 0 < r := mem_Ioi.mp hr
      have hdn : 0 ≤ inverseStableDensity β r t := inverseStableDensity_nonneg hβ0 r t
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hdn)]
      have hfac : 3 / (4 * (1 + r)) ≤ 3 / 4 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_four]; linarith
      exact mul_le_mul_of_nonneg_right hfac hdn
  have hc_pos : 0 < c := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint_c]
    · have hsub : Ioi (0 : ℝ) ⊆ Function.support
          (fun r : ℝ ↦ (3 / (4 * (1 + r))) * inverseStableDensity β r t) ∩ Ioi 0 := by
        intro r hr
        have hr_pos : 0 < r := mem_Ioi.mp hr
        refine ⟨?_, hr⟩
        rw [Function.mem_support, inverseStableDensity_of_pos hr_pos ht]
        have hsd : 0 < stableSubDensity (2 * β) 1 (t * r ^ (-1 / β)) :=
          (stableSubDensity_pos_iff (by linarith) (by linarith) one_pos).mpr
            (mul_pos ht (Real.rpow_pos_of_pos hr_pos _))
        exact mul_ne_zero (by positivity)
          (mul_ne_zero (mul_ne_zero (div_pos ht hβ0).ne' (Real.rpow_pos_of_pos hr_pos _).ne')
            hsd.ne')
      exact lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < volume (Ioi (0 : ℝ))) (measure_mono hsub)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg (by positivity [mem_Ioi.mp hr]) (inverseStableDensity_nonneg hβ0 r t)
  have hjump : ∀ {h : ℝ}, 0 ≤ h → h ≤ 1 / 10 → φ h - φ 0 ≤ -c * h := by
    intro h hh0 hh1
    have hmem_h := mem_euclideanCube_cuspPtAmbient (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hmem_0 := mem_euclideanCube_cuspPtAmbient (by norm_num : |(0 : ℝ)| ≤ 1)
    have hφh : φ h = shiftedIntrinsicHopfLax isSectionOf_cuspSection continuous_cuspQuotient
        quadraticLag β t ⟨cuspPtAmbient h, hmem_h⟩ := by
      dsimp only [φ, U]; rw [cubeClamp_of_mem (by norm_num) hmem_h]
    have hφ0 : φ 0 = shiftedIntrinsicHopfLax isSectionOf_cuspSection continuous_cuspQuotient
        quadraticLag β t ⟨cuspPtAmbient 0, hmem_0⟩ := by
      dsimp only [φ, U]; rw [cubeClamp_of_mem (by norm_num) hmem_0]
    rw [hφh, hφ0,
      shiftedIntrinsicHopfLax_eq_integral_density isSectionOf_cuspSection continuous_cuspQuotient
        continuous_cuspSection continuous_quadraticLag bddBelow_range_quadraticLag hβ0 hβ1 ht,
      shiftedIntrinsicHopfLax_eq_integral_density isSectionOf_cuspSection continuous_cuspQuotient
        continuous_cuspSection continuous_quadraticLag bddBelow_range_quadraticLag hβ0 hβ1 ht]
    have hint_h := integrableOn_fiberHopfLax_one_add_mul_inverseStableDensity
      isSectionOf_cuspSection continuous_cuspQuotient continuous_cuspSection
      continuous_quadraticLag bddBelow_range_quadraticLag hβ0 hβ1 ht ⟨cuspPtAmbient h, hmem_h⟩
    have hint_0 := integrableOn_fiberHopfLax_one_add_mul_inverseStableDensity
      isSectionOf_cuspSection continuous_cuspQuotient continuous_cuspSection
      continuous_quadraticLag bddBelow_range_quadraticLag hβ0 hβ1 ht ⟨cuspPtAmbient 0, hmem_0⟩
    rw [← integral_sub hint_h hint_0]
    calc
      ∫ r in Ioi (0 : ℝ),
          (fiberHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag (1 + r)
              ⟨cuspPtAmbient h, hmem_h⟩ * inverseStableDensity β r t -
            fiberHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag (1 + r)
              ⟨cuspPtAmbient 0, hmem_0⟩ * inverseStableDensity β r t) ≤
          ∫ r in Ioi (0 : ℝ),
            (-h) * ((3 / (4 * (1 + r))) * inverseStableDensity β r t) := by
        refine setIntegral_mono_on (hint_h.sub hint_0) (hint_c.const_mul (-h)) measurableSet_Ioi
          fun r hr ↦ ?_
        have hr1 : 1 ≤ 1 + r := by linarith [mem_Ioi.mp hr]
        have hdn : 0 ≤ inverseStableDensity β r t := inverseStableDensity_nonneg hβ0 r t
        have hstep :=
          fiberHopfLax_cusp_sub_zero_le_of_ge (r := 1 + r) (by linarith) hh0 hh1
        rw [← sub_mul]
        refine (mul_le_mul_of_nonneg_right hstep hdn).trans_eq ?_
        ring
      _ = -c * h := by rw [integral_const_mul]; dsimp [c]; ring
  have heven : ∀ {h : ℝ}, 0 ≤ h → h ≤ 1 / 10 → φ (-h) = φ h := by
    intro h hh0 hh1
    have hp_abs : |h| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hn_abs : |-h| ≤ 1 := by simpa [abs_neg] using hp_abs
    have hp_mem := mem_euclideanCube_cuspPtAmbient hp_abs
    have hn_mem := mem_euclideanCube_cuspPtAmbient hn_abs
    have hneg_eq : φ (-h) = shiftedIntrinsicHopfLax isSectionOf_cuspSection continuous_cuspQuotient
        quadraticLag β t ⟨cuspPtAmbient (-h), hn_mem⟩ := by
      dsimp only [φ, U]; rw [cubeClamp_of_mem (by norm_num) hn_mem]
    have hpos_eq : φ h = shiftedIntrinsicHopfLax isSectionOf_cuspSection continuous_cuspQuotient
        quadraticLag β t ⟨cuspPtAmbient h, hp_mem⟩ := by
      dsimp only [φ, U]; rw [cubeClamp_of_mem (by norm_num) hp_mem]
    rw [hneg_eq, hpos_eq]
    simp only [shiftedIntrinsicHopfLax_def, fiberHopfLax_cusp_neg _ hp_abs]
  have hslope := hd.tendsto_slope_zero
  have hpos_seq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (10 * ((n : ℝ) + 1))) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ ne_of_gt (by positivity))
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 10 : ℝ)
    rw [mul_zero] at h0
    exact h0.congr fun n ↦ by field_simp
  have hneg_seq :
      Tendsto (fun n : ℕ ↦ -((1 : ℝ) / (10 * ((n : ℝ) + 1)))) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ neg_ne_zero.mpr (by positivity))
    have h0 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 10 : ℝ)).neg
    rw [mul_zero, neg_zero] at h0
    exact h0.congr fun n ↦ by field_simp
  have hd_le : deriv φ 0 ≤ -c := by
    refine le_of_tendsto (hslope.comp hpos_seq) (Eventually.of_forall fun n ↦ ?_)
    let hn : ℝ := (1 : ℝ) / (10 * ((n : ℝ) + 1))
    have hn_pos : 0 < hn := by positivity
    have hn_le : hn ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hj := hjump hn_pos.le hn_le
    dsimp only [Function.comp_apply]
    rw [zero_add, smul_eq_mul, inv_mul_le_iff₀ hn_pos]
    linarith
  have hd_ge : c ≤ deriv φ 0 := by
    refine ge_of_tendsto (hslope.comp hneg_seq) (Eventually.of_forall fun n ↦ ?_)
    let hn : ℝ := (1 : ℝ) / (10 * ((n : ℝ) + 1))
    have hn_pos : 0 < hn := by positivity
    have hn_le : hn ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hj := hjump hn_pos.le hn_le
    dsimp only [Function.comp_apply]
    rw [zero_add, heven hn_pos.le hn_le, smul_eq_mul, inv_neg, neg_mul,
      show -(hn⁻¹ * (φ hn - φ 0)) = hn⁻¹ * (φ 0 - φ hn) by ring, le_inv_mul_iff₀ hn_pos]
    linarith
  linarith

private lemma fiberHopfLax_cusp_sub_zero_le_small {r h : ℝ} (hr0 : 0 < r) (hr16 : r < 1 / 6)
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 10) :
    fiberHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag r
        ⟨cuspPtAmbient h, mem_euclideanCube_cuspPtAmbient (abs_le.mpr ⟨by linarith, by linarith⟩)⟩ -
      fiberHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag r
        ⟨cuspPtAmbient 0, mem_euclideanCube_cuspPtAmbient (by norm_num)⟩ ≤
      (80003 + 2 * Real.sqrt 10 * r ^ (-(1 / 2 : ℝ))) * h := by
  have hh_mem : |h| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  let ph : euclideanCube 2 (-1) 1 := ⟨cuspPtAmbient h, mem_euclideanCube_cuspPtAmbient hh_mem⟩
  let p0 : euclideanCube 2 (-1) 1 :=
    ⟨cuspPtAmbient 0, mem_euclideanCube_cuspPtAmbient (by norm_num)⟩
  have : Nonempty (euclideanCube 2 (-1) 1) := ⟨p0⟩
  have h0_up :
      fiberHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag r p0 ≤ 0 := by
    have h1 := fiberHopfLax_le_self isSectionOf_cuspSection continuous_cuspQuotient
      continuous_cuspSection bddBelow_range_quadraticLag hr0.le p0
    have hq0 : quadraticLag (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by simp [quadraticLag_def]
    have hg0 : sectionMaxCoord cuspSection p0 = 0 := by
      rw [sectionMaxCoord_cuspSection]; simp [p0, cuspPtAmbient]
    rw [hq0, mul_zero, zero_add, hg0] at h1
    exact h1
  have h0_lo : -(80000 : ℝ) * r ≤
      fiberHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag r p0 := by
    have hg0 : sectionMaxCoord cuspSection p0 = 0 := by
      rw [sectionMaxCoord_cuspSection]; simp [p0, cuspPtAmbient]
    rw [← sub_zero (fiberHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag r p0),
      ← hg0, le_sub_iff_add_le']
    refine le_fiberHopfLax isSectionOf_cuspSection continuous_cuspQuotient fun z ↦ ?_
    have hgz := isIntrinsicallyLipschitzSection_cuspSection.neg_mul_infDist_le_sectionMaxCoord_sub
      p0 z
    have hdist : ‖cuspSection p0 - closestFiberPoint isSectionOf_cuspSection
        continuous_cuspQuotient (cuspSection p0) z‖ =
        Metric.infDist (cuspSection p0) (cuspQuotient ⁻¹' {z}) :=
      norm_sub_closestFiberPoint isSectionOf_cuspSection continuous_cuspQuotient (cuspSection p0) z
    have hleg := quadraticLag_legendre_bound (κ := 2) 400
      (r⁻¹ • (cuspSection p0 - closestFiberPoint isSectionOf_cuspSection
        continuous_cuspQuotient (cuspSection p0) z))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0), hdist] at hleg
    have hmul : 400 * Metric.infDist (cuspSection p0) (cuspQuotient ⁻¹' {z}) -
        r * quadraticLag (r⁻¹ • (cuspSection p0 - closestFiberPoint isSectionOf_cuspSection
          continuous_cuspQuotient (cuspSection p0) z)) ≤ r * 80000 := by
      have h1 := mul_le_mul_of_nonneg_left hleg hr0.le
      have h2 : r * (400 * (r⁻¹ * Metric.infDist (cuspSection p0) (cuspQuotient ⁻¹' {z})) -
          quadraticLag (r⁻¹ • (cuspSection p0 - closestFiberPoint isSectionOf_cuspSection
            continuous_cuspQuotient (cuspSection p0) z))) =
          400 * Metric.infDist (cuspSection p0) (cuspQuotient ⁻¹' {z}) -
            r * quadraticLag (r⁻¹ • (cuspSection p0 - closestFiberPoint isSectionOf_cuspSection
              continuous_cuspQuotient (cuspSection p0) z)) := by
        field_simp [hr0.ne']
      nlinarith
    linarith
  by_cases hrh : r ≤ h
  · have hh_up : fiberHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag r ph ≤
        0 := by
      have h1 := fiberHopfLax_le_self isSectionOf_cuspSection continuous_cuspQuotient
        continuous_cuspSection bddBelow_range_quadraticLag hr0.le ph
      have hq0 : quadraticLag (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by simp [quadraticLag_def]
      have hgh : sectionMaxCoord cuspSection ph = -3 * h ^ 2 := by
        rw [sectionMaxCoord_cuspSection]; simp [ph, cuspPtAmbient]
      nlinarith [sq_nonneg h]
    have hdiff : fiberHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag r ph -
        fiberHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag r p0 ≤
        80000 * h := by linarith
    have hnonneg : 0 ≤ (3 + 2 * Real.sqrt 10 * r ^ (-(1 / 2 : ℝ))) * h := by positivity
    linarith
  · have hhr : h < r := not_le.mp hrh
    have hlt : (⨅ z : euclideanCube 2 (-1) 1,
        r * quadraticLag (r⁻¹ • (cuspSection p0 - closestFiberPoint isSectionOf_cuspSection
          continuous_cuspQuotient (cuspSection p0) z)) + sectionMaxCoord cuspSection z) <
        fiberHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag r p0 + h ^ 2 := by
      rw [← fiberHopfLax_def]; exact lt_add_of_pos_right _ (sq_pos_of_pos hh0)
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_lt_of_csInf_lt (range_nonempty _) hlt
    let w0 := closestFiberPoint isSectionOf_cuspSection continuous_cuspQuotient (cuspSection p0) z
    have hw0_mem : w0 ∈ cuspQuotient ⁻¹' {z} :=
      closestFiberPoint_mem isSectionOf_cuspSection continuous_cuspQuotient (cuspSection p0) z
    have hg_ge : -4 ≤ sectionMaxCoord cuspSection z := by
      rw [sectionMaxCoord_cuspSection]
      have hz0sq : z.1.ofLp 0 ^ 2 ≤ 1 := by nlinarith [(z.2 0).1, (z.2 0).2]
      linarith [(z.2 1).1]
    have hnorm_w0 : ‖cuspSection p0 - w0‖ ≤ Real.sqrt (10 * r) := by
      have hquad : r * quadraticLag (r⁻¹ • (cuspSection p0 - w0)) < 4 + h ^ 2 := by linarith
      rw [quadraticLag_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0)] at hquad
      have heq : r * ((1 / 2 : ℝ) * (r⁻¹ * ‖cuspSection p0 - w0‖) ^ 2) =
          ‖cuspSection p0 - w0‖ ^ 2 / (2 * r) := by
        field_simp [hr0.ne']
      rw [heq] at hquad
      have hsq : ‖cuspSection p0 - w0‖ ^ 2 ≤ 10 * r := by
        rw [div_lt_iff₀ (by positivity)] at hquad; nlinarith
      exact Real.le_sqrt_of_sq_le hsq
    have hΔf : ‖cuspSection ph - cuspSection p0‖ ≤ 2 * h := by
      have hsq : ‖cuspSection ph - cuspSection p0‖ ^ 2 ≤ (2 * h) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, cuspSection_def, cuspAmbientMap_ofLp_zero,
          cuspAmbientMap_ofLp_one]
        dsimp [ph, p0, cuspPtAmbient]
        have hh4 : 9 * h ^ 4 ≤ 3 * h ^ 2 := by
          have : h ^ 2 ≤ 1 / 100 := by nlinarith
          nlinarith [sq_nonneg h]
        nlinarith [sq_nonneg h]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hph_le := fiberHopfLax_le isSectionOf_cuspSection continuous_cuspQuotient
      continuous_cuspSection bddBelow_range_quadraticLag hr0.le ph z
    have hinf_le : Metric.infDist (cuspSection ph) (cuspQuotient ⁻¹' {z}) ≤
        ‖cuspSection ph - w0‖ := by
      simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hw0_mem
    have hnorm_wh : ‖cuspSection ph - closestFiberPoint isSectionOf_cuspSection
        continuous_cuspQuotient (cuspSection ph) z‖ ≤ ‖cuspSection ph - w0‖ := by
      rw [norm_sub_closestFiberPoint]; exact hinf_le
    have hquad_cmp :
        r * quadraticLag (r⁻¹ • (cuspSection ph - closestFiberPoint isSectionOf_cuspSection
            continuous_cuspQuotient (cuspSection ph) z)) -
          r * quadraticLag (r⁻¹ • (cuspSection p0 - w0)) ≤
          2 * h + 2 * Real.sqrt 10 * r ^ (-(1 / 2 : ℝ)) * h := by
      rw [quadraticLag_def, quadraticLag_def, norm_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr0)]
      let c_ph := closestFiberPoint isSectionOf_cuspSection continuous_cuspQuotient
        (cuspSection ph) z
      have hsq1 : r * ((1 / 2 : ℝ) * (r⁻¹ * ‖cuspSection ph - c_ph‖) ^ 2) -
          r * ((1 / 2 : ℝ) * (r⁻¹ * ‖cuspSection p0 - w0‖) ^ 2) ≤
          (‖cuspSection ph - w0‖ ^ 2 - ‖cuspSection p0 - w0‖ ^ 2) / (2 * r) := by
        have hsq_le := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hnorm_wh
        have hdiv := div_le_div_of_nonneg_right
          (sub_le_sub_right hsq_le (‖cuspSection p0 - w0‖ ^ 2)) (by positivity : 0 ≤ 2 * r)
        refine le_trans ?_ hdiv
        apply le_of_eq; field_simp [hr0.ne']; ring
      have htri :
          ‖cuspSection ph - w0‖ ≤ ‖cuspSection p0 - w0‖ + ‖cuspSection ph - cuspSection p0‖ := by
        simpa [sub_add_sub_cancel] using
          (norm_add_le (cuspSection ph - cuspSection p0) (cuspSection p0 - w0)).trans_eq
            (add_comm _ _)
      have hsq2 : ‖cuspSection ph - w0‖ ^ 2 - ‖cuspSection p0 - w0‖ ^ 2 ≤
          (2 * h) ^ 2 + 2 * (2 * h) * Real.sqrt (10 * r) := by
        have hmul1 : ‖cuspSection ph - w0‖ ≤ ‖cuspSection p0 - w0‖ + 2 * h := by linarith
        have hsq_u := pow_le_pow_left₀ (norm_nonneg _) hmul1 2
        have hmul_w : 4 * h * ‖cuspSection p0 - w0‖ ≤ 4 * h * Real.sqrt (10 * r) :=
          mul_le_mul_of_nonneg_left hnorm_w0 (by positivity)
        linarith
      have hdiv2 : ((2 * h) ^ 2 + 2 * (2 * h) * Real.sqrt (10 * r)) / (2 * r) ≤
          2 * h + 2 * Real.sqrt 10 * r ^ (-(1 / 2 : ℝ)) * h := by
        have hterm1 : (2 * h) ^ 2 / (2 * r) ≤ 2 * h := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        have hsqrt_eq : Real.sqrt (10 * r) = Real.sqrt 10 * Real.sqrt r :=
          Real.sqrt_mul (by norm_num) r
        have hterm2 : (2 * (2 * h) * Real.sqrt (10 * r)) / (2 * r) =
            2 * Real.sqrt 10 * r ^ (-(1 / 2 : ℝ)) * h := by
          rw [hsqrt_eq, Real.rpow_neg hr0.le, ← Real.sqrt_eq_rpow]
          have hsr : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0.le
          have hsr_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
          field_simp [hr0.ne', hsr_ne]; nlinarith
        linarith [add_div ((2 * h) ^ 2) (2 * (2 * h) * Real.sqrt (10 * r)) (2 * r)]
      exact hsq1.trans ((div_le_div_of_nonneg_right hsq2 (by positivity)).trans hdiv2)
    have hh2_le : h ^ 2 ≤ h := by nlinarith
    linarith

private lemma inverseStableDensity_scale {β r t : ℝ} (hβ0 : 0 < β) (hr : 0 < r) (ht : 0 < t) :
    inverseStableDensity β r t = t ^ (-β) * inverseStableDensity β (r * t ^ (-β)) 1 := by
  have hrt : 0 < r * t ^ (-β) := mul_pos hr (Real.rpow_pos_of_pos ht _)
  rw [inverseStableDensity_of_pos hr ht, inverseStableDensity_of_pos hrt one_pos, one_mul]
  have h1 : (r * t ^ (-β)) ^ (-1 / β) = t * r ^ (-1 / β) := by
    rw [Real.mul_rpow hr.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le,
      show (-β) * (-1 / β) = 1 by field_simp [hβ0.ne'], Real.rpow_one]
    ring
  have h2 : t ^ (-β) * (r * t ^ (-β)) ^ (-1 - 1 / β) = t * r ^ (-1 - 1 / β) := by
    rw [Real.mul_rpow hr.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le,
      show (-β) * (-1 - 1 / β) = β + 1 by field_simp [hβ0.ne']; ring]
    calc
      t ^ (-β) * (r ^ (-1 - 1 / β) * t ^ (β + 1)) =
          r ^ (-1 - 1 / β) * (t ^ (-β) * t ^ (β + 1)) := by ring
      _ = r ^ (-1 - 1 / β) * t ^ (-β + (β + 1)) := by rw [← Real.rpow_add ht]
      _ = t * r ^ (-1 - 1 / β) := by
          rw [show -β + (β + 1) = 1 by ring, Real.rpow_one]; ring
  rw [h1]
  calc
    t / β * r ^ (-1 - 1 / β) * stableSubDensity (2 * β) 1 (t * r ^ (-1 / β)) =
        (t * r ^ (-1 - 1 / β)) / β * stableSubDensity (2 * β) 1 (t * r ^ (-1 / β)) := by ring
    _ = (t ^ (-β) * (r * t ^ (-β)) ^ (-1 - 1 / β)) / β *
          stableSubDensity (2 * β) 1 (t * r ^ (-1 / β)) := by rw [h2]
    _ = t ^ (-β) * (1 / β * (r * t ^ (-β)) ^ (-1 - 1 / β) *
          stableSubDensity (2 * β) 1 (t * r ^ (-1 / β))) := by ring

/-- **Main Remark Counterexample (Unshifted)**: on
`Y = euclideanCube 2 (-1) 1 ⊆ EuclideanSpace ℝ (Fin 2)` with open quotient map `cuspQuotient` and
`C^∞` intrinsically `400`-Lipschitz section `cuspSection`, for every `0 < β < 1` there exists
`t > 0` such that `intrinsicHopfLax ... β t` (extended via `cubeClamp 2 (-1) 1`) is not
differentiable at `0 ∈ interior (euclideanCube 2 (-1) 1)`. -/
theorem exists_not_differentiableAt_intrinsicHopfLax_cusp {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ t > 0, ¬ DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 2) ↦
      intrinsicHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag β t
        (cubeClamp 2 (-1) 1 (by norm_num) v)) 0 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hG1β : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos h1β
  let L₀ : ℝ := (1 : ℝ) ^ (-β) / Real.Gamma (1 - β)
  have hL₀ : 0 < L₀ := by dsimp [L₀]; simp [hG1β]
  have htend := tendsto_inverseStableDensity_nhdsWithin_zero hβ0 hβ1 one_pos
  have hev := htend.eventually (Ici_mem_nhds (half_lt_self hL₀))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hev
  obtain ⟨M, hM_pos, hM_bd⟩ := inverseStableDensity_le_const_mul_rpow_neg hβ0 hβ1
  let A₁ : ℝ := M * (80003 + 4 * Real.sqrt 10)
  let c₀ : ℝ := 3 / (8 * Real.Gamma (1 - β))
  have hc₀_pos : 0 < c₀ := by positivity
  let B : ℝ := (A₁ + 1) / c₀
  let t : ℝ := ((Real.exp B + 1) / (6 * δ)) ^ (1 / β)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have ht_pow : t ^ β = (Real.exp B + 1) / (6 * δ) := by
    dsimp [t]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one]
  have h6δt : Real.exp B < 6 * δ * t ^ β := by
    rw [ht_pow, mul_div_cancel₀ _ (by positivity)]; linarith
  have h16_lt : 1 / 6 < δ * t ^ β := by
    have hgt : 1 < 6 * δ * t ^ β := by
      rw [ht_pow, mul_div_cancel₀ _ (by positivity)]
      linarith [Real.exp_pos B]
    linarith
  refine ⟨t, ht_pos, ?_⟩
  let U : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦
    intrinsicHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag β t
      (cubeClamp 2 (-1) 1 (by norm_num) v)
  intro hdiff
  let φ : ℝ → ℝ := fun h ↦ U (cuspPtAmbient h)
  have h0_pt : cuspPtAmbient 0 = 0 := by ext i; fin_cases i <;> simp [cuspPtAmbient]
  have hdiff_φ : DifferentiableAt ℝ φ 0 :=
    (h0_pt ▸ hdiff).comp (0 : ℝ) hasDerivAt_cuspPtAmbient.differentiableAt
  have hd : HasDerivAt φ (deriv φ 0) 0 := hdiff_φ.hasDerivAt
  have hjump : ∀ {h : ℝ}, 0 < h → h ≤ 1 / 10 → φ h - φ 0 ≤ -(t ^ (-β)) * h := by
    intro h hh0 hh1
    have hmem_h := mem_euclideanCube_cuspPtAmbient (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hmem_0 := mem_euclideanCube_cuspPtAmbient (by norm_num : |(0 : ℝ)| ≤ 1)
    have hφh : φ h = intrinsicHopfLax isSectionOf_cuspSection continuous_cuspQuotient
        quadraticLag β t ⟨cuspPtAmbient h, hmem_h⟩ := by
      dsimp only [φ, U]; rw [cubeClamp_of_mem (by norm_num) hmem_h]
    have hφ0 : φ 0 = intrinsicHopfLax isSectionOf_cuspSection continuous_cuspQuotient
        quadraticLag β t ⟨cuspPtAmbient 0, hmem_0⟩ := by
      dsimp only [φ, U]; rw [cubeClamp_of_mem (by norm_num) hmem_0]
    rw [hφh, hφ0,
      intrinsicHopfLax_eq_integral_density isSectionOf_cuspSection continuous_cuspQuotient
        continuous_cuspSection continuous_quadraticLag bddBelow_range_quadraticLag hβ0 hβ1 ht_pos,
      intrinsicHopfLax_eq_integral_density isSectionOf_cuspSection continuous_cuspQuotient
        continuous_cuspSection continuous_quadraticLag bddBelow_range_quadraticLag hβ0 hβ1 ht_pos]
    have hint_h := integrableOn_fiberHopfLax_mul_inverseStableDensity
      isSectionOf_cuspSection continuous_cuspQuotient continuous_cuspSection
      continuous_quadraticLag bddBelow_range_quadraticLag hβ0 hβ1 ht_pos ⟨cuspPtAmbient h, hmem_h⟩
    have hint_0 := integrableOn_fiberHopfLax_mul_inverseStableDensity
      isSectionOf_cuspSection continuous_cuspQuotient continuous_cuspSection
      continuous_quadraticLag bddBelow_range_quadraticLag hβ0 hβ1 ht_pos ⟨cuspPtAmbient 0, hmem_0⟩
    rw [← integral_sub hint_h hint_0]
    let g_maj : ℝ → ℝ := fun r ↦
      (if r < 1 / 6 then 80003 + 2 * Real.sqrt 10 * r ^ (-(1 / 2 : ℝ)) else -(3 / (4 * r))) * h *
        inverseStableDensity β r t
    have hint_oi := integrableOn_inverseStableDensity hβ0 hβ1 ht_pos
    have hint_half := integrableOn_rpow_neg_half_mul_inverseStableDensity hβ0 hβ1 ht_pos
    have hint_maj1 : IntegrableOn (fun r : ℝ ↦
        (80003 + 2 * Real.sqrt 10 * r ^ (-(1 / 2 : ℝ))) * inverseStableDensity β r t)
        (Ioo 0 (1 / 6)) volume := by
      have h1 :=
        IntegrableOn.mono_set
          ((hint_oi.const_mul (80003 : ℝ)).add (hint_half.const_mul (2 * Real.sqrt 10)))
          (Ioo_subset_Ioi_self : Ioo (0 : ℝ) (1 / 6) ⊆ Ioi 0)
      exact IntegrableOn.congr_fun h1 (fun r _ ↦ by dsimp [Pi.add_apply]; ring) measurableSet_Ioo
    have hint_maj2 : IntegrableOn (fun r : ℝ ↦ (-(3 / (4 * r))) * inverseStableDensity β r t)
        (Ici (1 / 6)) volume := by
      refine ((hint_oi.mono_set (Ici_subset_Ioi.mpr (by norm_num : (0 : ℝ) < 1 / 6))).const_mul
        (9 / 2 : ℝ)).mono' ?_ ?_
      · have hm : Measurable (fun r : ℝ ↦ (-(3 / (4 * r))) * inverseStableDensity β r t) :=
          ((measurable_const.div (measurable_const.mul measurable_id)).neg).mul
            (measurable_inverseStableDensity β t)
        exact hm.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
        have hr16 : 1 / 6 ≤ r := hr
        have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr16
        have hdn : 0 ≤ inverseStableDensity β r t := inverseStableDensity_nonneg hβ0 r t
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity),
          abs_of_nonneg hdn]
        have hfac : 3 / (4 * r) ≤ 9 / 2 := by
          rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
        exact mul_le_mul_of_nonneg_right hfac hdn
    have hint_maj : IntegrableOn g_maj (Ioi 0) volume := by
      rw [← Ioo_union_Ici_eq_Ioi (by norm_num : (0 : ℝ) < 1 / 6)]
      refine IntegrableOn.union ?_ ?_
      · exact IntegrableOn.congr_fun (hint_maj1.const_mul h)
          (fun r hr ↦ by dsimp only [g_maj]; rw [ite_eq_left hr.2]; ring) measurableSet_Ioo
      · exact IntegrableOn.congr_fun (hint_maj2.const_mul h)
          (fun r hr ↦ by dsimp only [g_maj]; rw [ite_eq_right (not_lt.mpr hr)]; ring)
          measurableSet_Ici
    have hsplit : (∫ r in Ioi (0 : ℝ), g_maj r) =
        h * ((∫ r in Ioo (0 : ℝ) (1 / 6),
            (80003 + 2 * Real.sqrt 10 * r ^ (-(1 / 2 : ℝ))) * inverseStableDensity β r t) -
          (∫ r in Ici (1 / 6), (3 / (4 * r)) * inverseStableDensity β r t)) := by
      have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 6)) (Ici (1 / 6)) :=
        Set.disjoint_left.mpr fun _ hx1 hx2 ↦ absurd hx1.2 (not_lt.mpr hx2)
      rw [← Ioo_union_Ici_eq_Ioi (by norm_num : (0 : ℝ) < 1 / 6),
        setIntegral_union hdisj measurableSet_Ici
          (hint_maj.mono_set Ioo_subset_Ioi_self)
          (hint_maj.mono_set (Ici_subset_Ioi.mpr (by norm_num)))]
      have heq1 : ∫ r in Ioo (0 : ℝ) (1 / 6), g_maj r =
          h * ∫ r in Ioo (0 : ℝ) (1 / 6),
            (80003 + 2 * Real.sqrt 10 * r ^ (-(1 / 2 : ℝ))) * inverseStableDensity β r t := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        dsimp only [g_maj]; rw [ite_eq_left hr.2]; ring
      have heq2 : ∫ r in Ici (1 / 6), g_maj r =
          -h * ∫ r in Ici (1 / 6), (3 / (4 * r)) * inverseStableDensity β r t := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ici fun r hr ↦ ?_
        dsimp only [g_maj]; rw [ite_eq_right (not_lt.mpr hr)]; ring
      rw [heq1, heq2]; ring
    have hsmall_bd : (∫ r in Ioo (0 : ℝ) (1 / 6),
        (80003 + 2 * Real.sqrt 10 * r ^ (-(1 / 2 : ℝ))) * inverseStableDensity β r t) ≤
        A₁ * t ^ (-β) := by
      have hint_rpow_ioc : IntegrableOn (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) (Ioc 0 1) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).1
      have hint_dom_ioc : IntegrableOn
          (fun r : ℝ ↦ (M * t ^ (-β)) * (80003 + 2 * Real.sqrt 10 * r ^ (-(1 / 2 : ℝ))))
          (Ioc 0 1) volume :=
        IntegrableOn.congr_fun
          (((integrableOn_const (C := (80003 : ℝ)) (hs := measure_Ioc_lt_top.ne)).add
            (hint_rpow_ioc.const_mul (2 * Real.sqrt 10))).const_mul (M * t ^ (-β)))
          (fun r _ ↦ by dsimp [Pi.add_apply]) measurableSet_Ioc
      have h1 : (∫ r in Ioo (0 : ℝ) (1 / 6),
          (80003 + 2 * Real.sqrt 10 * r ^ (-(1 / 2 : ℝ))) * inverseStableDensity β r t) ≤
          ∫ r in Ioo (0 : ℝ) (1 / 6),
            (M * t ^ (-β)) * (80003 + 2 * Real.sqrt 10 * r ^ (-(1 / 2 : ℝ))) := by
        refine setIntegral_mono_on hint_maj1
          (hint_dom_ioc.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right (by norm_num))))
          measurableSet_Ioo fun r hr ↦ ?_
        have hr0 : 0 < r := hr.1
        have hnn : 0 ≤ 80003 + 2 * Real.sqrt 10 * r ^ (-(1 / 2 : ℝ)) := by positivity
        rw [mul_comm (M * t ^ (-β))]
        exact mul_le_mul_of_nonneg_left (hM_bd hr.1 ht_pos) hnn
      have h2 : (∫ r in Ioo (0 : ℝ) (1 / 6),
          (M * t ^ (-β)) * (80003 + 2 * Real.sqrt 10 * r ^ (-(1 / 2 : ℝ)))) ≤
          ∫ r in Ioc (0 : ℝ) 1,
            (M * t ^ (-β)) * (80003 + 2 * Real.sqrt 10 * r ^ (-(1 / 2 : ℝ))) := by
        refine setIntegral_mono_set hint_dom_ioc (ae_restrict_of_forall_mem measurableSet_Ioc
          fun r hr ↦ by positivity [hr.1.le, hM_pos.le, Real.rpow_nonneg ht_pos.le (-β)]) ?_
        exact (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right (by norm_num))).eventuallySubset
      have h3 : (∫ r in Ioc (0 : ℝ) 1,
          (M * t ^ (-β)) * (80003 + 2 * Real.sqrt 10 * r ^ (-(1 / 2 : ℝ)))) =
          A₁ * t ^ (-β) := by
        rw [integral_const_mul]
        have heval_c : ∫ _ in Ioc (0 : ℝ) 1, (80003 : ℝ) = 80003 := by
          simp [Real.volume_real_Ioc_of_le zero_le_one]
        have heval_r : ∫ r in Ioc (0 : ℝ) 1, r ^ (-(1 / 2 : ℝ)) = 2 := by
          rw [← intervalIntegral.integral_of_le zero_le_one,
            integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
          norm_num
        rw [integral_add (integrableOn_const (C := (80003 : ℝ)) (hs := measure_Ioc_lt_top.ne))
          (hint_rpow_ioc.const_mul (2 * Real.sqrt 10)), heval_c, integral_const_mul, heval_r]
        dsimp [A₁]; ring
      linarith
    have hbig_bd : (A₁ + 1) * t ^ (-β) ≤
        ∫ r in Ici (1 / 6), (3 / (4 * r)) * inverseStableDensity β r t := by
      have hint_pos :
          IntegrableOn (fun r : ℝ ↦ (3 / (4 * r)) * inverseStableDensity β r t)
            (Ici (1 / 6)) volume :=
        by simpa using hint_maj2.neg
      have hint_ioo : IntegrableOn (fun r : ℝ ↦ (3 / (4 * r)) * inverseStableDensity β r t)
          (Ioo (1 / 6) (δ * t ^ β)) volume :=
        hint_pos.mono_set (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)
      have hint_inv : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioo (1 / 6) (δ * t ^ β)) volume := by
        have hco : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc (1 / 6) (δ * t ^ β)) :=
          continuousOn_inv₀.mono fun r hr ↦ (lt_of_lt_of_le (by norm_num) hr.1).ne'
        exact hco.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have h1 : (∫ r in Ioo (1 / 6) (δ * t ^ β), (3 / (4 * r)) * inverseStableDensity β r t) ≤
          ∫ r in Ici (1 / 6), (3 / (4 * r)) * inverseStableDensity β r t := by
        refine setIntegral_mono_set hint_pos (ae_restrict_of_forall_mem measurableSet_Ici
          fun r hr ↦ ?_) (Ioo_subset_Icc_self.trans Icc_subset_Ici_self).eventuallySubset
        have hr0 : (0 : ℝ) < r := lt_of_lt_of_le (by norm_num) hr
        exact mul_nonneg (by positivity) (inverseStableDensity_nonneg hβ0 r t)
      have h2 : (c₀ * t ^ (-β)) * ∫ r in Ioo (1 / 6) (δ * t ^ β), r⁻¹ ≤
          ∫ r in Ioo (1 / 6) (δ * t ^ β), (3 / (4 * r)) * inverseStableDensity β r t := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hint_inv.const_mul _) hint_ioo measurableSet_Ioo fun r hr ↦ ?_
        have hr_pos : 0 < r := lt_trans (by norm_num) hr.1
        have hu_pos : 0 < r * t ^ (-β) := mul_pos hr_pos (Real.rpow_pos_of_pos ht_pos _)
        have hu_lt : r * t ^ (-β) < δ := by
          have hmul := mul_lt_mul_of_pos_right hr.2 (Real.rpow_pos_of_pos ht_pos (-β))
          rw [mul_assoc, ← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero, mul_one] at hmul
          exact hmul
        have hdist : dist (r * t ^ (-β)) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
          exact hu_lt
        have hd_ge := hδ_le hdist hu_pos
        have hscale : (1 / (2 * Real.Gamma (1 - β))) * t ^ (-β) ≤ inverseStableDensity β r t := by
          rw [inverseStableDensity_scale hβ0 hr_pos ht_pos, mul_comm (t ^ (-β))]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht_pos.le _)
          rw [Real.one_rpow] at hd_ge
          exact le_trans (le_of_eq (by ring)) hd_ge
        calc
          (c₀ * t ^ (-β)) * r⁻¹ = (3 / (4 * r)) * ((1 / (2 * Real.Gamma (1 - β))) * t ^ (-β)) := by
            dsimp [c₀]; ring
          _ ≤ (3 / (4 * r)) * inverseStableDensity β r t :=
            mul_le_mul_of_nonneg_left hscale (by positivity)
      have h3 : ∫ r in Ioo (1 / 6) (δ * t ^ β), r⁻¹ = Real.log (6 * δ * t ^ β) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h16_lt.le,
          integral_inv_of_pos (by norm_num) (by positivity)]
        congr 1; ring
      have h4 : B ≤ Real.log (6 * δ * t ^ β) :=
        (Real.log_exp B).symm.trans_le (Real.log_le_log (Real.exp_pos B) h6δt.le)
      have h5 : (A₁ + 1) * t ^ (-β) ≤ (c₀ * t ^ (-β)) * Real.log (6 * δ * t ^ β) := by
        calc
          (A₁ + 1) * t ^ (-β) = (c₀ * t ^ (-β)) * B := by dsimp [B]; field_simp [hc₀_pos.ne']
          _ ≤ (c₀ * t ^ (-β)) * Real.log (6 * δ * t ^ β) :=
            mul_le_mul_of_nonneg_left h4 (mul_nonneg hc₀_pos.le (Real.rpow_nonneg ht_pos.le _))
      rw [h3] at h2
      linarith
    calc
      ∫ r in Ioi (0 : ℝ),
          (fiberHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag r
              ⟨cuspPtAmbient h, hmem_h⟩ * inverseStableDensity β r t -
            fiberHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag r
              ⟨cuspPtAmbient 0, hmem_0⟩ * inverseStableDensity β r t) ≤
          ∫ r in Ioi (0 : ℝ), g_maj r := by
        refine setIntegral_mono_on (hint_h.sub hint_0) hint_maj measurableSet_Ioi fun r hr ↦ ?_
        have hr_pos : 0 < r := mem_Ioi.mp hr
        have hdn : 0 ≤ inverseStableDensity β r t := inverseStableDensity_nonneg hβ0 r t
        rw [← sub_mul]
        refine mul_le_mul_of_nonneg_right ?_ hdn
        split_ifs with hr16
        · exact (fiberHopfLax_cusp_sub_zero_le_small hr_pos hr16 hh0 hh1).trans_eq (by ring)
        · exact (fiberHopfLax_cusp_sub_zero_le_of_ge (not_lt.mp hr16) hh0.le hh1).trans_eq
            (by ring)
      _ ≤ -(t ^ (-β)) * h := by rw [hsplit]; nlinarith
  have heven : ∀ {h : ℝ}, 0 ≤ h → h ≤ 1 / 10 → φ (-h) = φ h := by
    intro h hh0 hh1
    have hp_abs : |h| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hn_abs : |-h| ≤ 1 := by simpa [abs_neg] using hp_abs
    have hp_mem := mem_euclideanCube_cuspPtAmbient hp_abs
    have hn_mem := mem_euclideanCube_cuspPtAmbient hn_abs
    have hneg_eq : φ (-h) = intrinsicHopfLax isSectionOf_cuspSection continuous_cuspQuotient
        quadraticLag β t ⟨cuspPtAmbient (-h), hn_mem⟩ := by
      dsimp only [φ, U]; rw [cubeClamp_of_mem (by norm_num) hn_mem]
    have hpos_eq : φ h = intrinsicHopfLax isSectionOf_cuspSection continuous_cuspQuotient
        quadraticLag β t ⟨cuspPtAmbient h, hp_mem⟩ := by
      dsimp only [φ, U]; rw [cubeClamp_of_mem (by norm_num) hp_mem]
    rw [hneg_eq, hpos_eq]
    simp only [intrinsicHopfLax_def, fiberHopfLax_cusp_neg _ hp_abs]
  have hslope := hd.tendsto_slope_zero
  have hpos_seq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (10 * ((n : ℝ) + 1))) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ ne_of_gt (by positivity))
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 10 : ℝ)
    rw [mul_zero] at h0
    exact h0.congr fun n ↦ by field_simp
  have hneg_seq :
      Tendsto (fun n : ℕ ↦ -((1 : ℝ) / (10 * ((n : ℝ) + 1)))) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ neg_ne_zero.mpr (by positivity))
    have h0 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 10 : ℝ)).neg
    rw [mul_zero, neg_zero] at h0
    exact h0.congr fun n ↦ by field_simp
  have hd_le : deriv φ 0 ≤ -(t ^ (-β)) := by
    refine le_of_tendsto (hslope.comp hpos_seq) (Eventually.of_forall fun n ↦ ?_)
    let hn : ℝ := (1 : ℝ) / (10 * ((n : ℝ) + 1))
    have hn_pos : 0 < hn := by positivity
    have hn_le : hn ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hj := hjump hn_pos hn_le
    dsimp only [Function.comp_apply]
    rw [zero_add, smul_eq_mul, inv_mul_le_iff₀ hn_pos]
    linarith
  have hd_ge : t ^ (-β) ≤ deriv φ 0 := by
    refine ge_of_tendsto (hslope.comp hneg_seq) (Eventually.of_forall fun n ↦ ?_)
    let hn : ℝ := (1 : ℝ) / (10 * ((n : ℝ) + 1))
    have hn_pos : 0 < hn := by positivity
    have hn_le : hn ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hj := hjump hn_pos hn_le
    dsimp only [Function.comp_apply]
    rw [zero_add, heven hn_pos.le hn_le, smul_eq_mul, inv_neg, neg_mul,
      show -(hn⁻¹ * (φ hn - φ 0)) = hn⁻¹ * (φ 0 - φ hn) by ring, le_inv_mul_iff₀ hn_pos]
    linarith
  have ht_rpow_pos : 0 < t ^ (-β) := Real.rpow_pos_of_pos ht_pos _
  linarith

/-- Restriction form of `not_differentiableAt_shiftedIntrinsicHopfLax_cusp` directly on
`Y = euclideanCube 2 (-1) 1` via `DifferentiableWithinAt`, holding for every ambient extension
`G : EuclideanSpace ℝ (Fin 2) → ℝ` agreeing with `u_β^shift` on `Y`. -/
theorem not_differentiableWithinAt_shiftedIntrinsicHopfLax_cusp {β t : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (ht : 0 < t) (G : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hG : ∀ (v : EuclideanSpace ℝ (Fin 2)) (hv : v ∈ euclideanCube 2 (-1) 1),
      G v = shiftedIntrinsicHopfLax isSectionOf_cuspSection continuous_cuspQuotient
        quadraticLag β t ⟨v, hv⟩) :
    ¬ DifferentiableWithinAt ℝ G (euclideanCube 2 (-1) 1) 0 := by
  intro hdiff
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ euclideanCube 2 (-1) 1 :=
    interior_subset zero_mem_interior_euclideanCube_two
  have hd : DifferentiableWithinAt ℝ (fun v : EuclideanSpace ℝ (Fin 2) ↦
      shiftedIntrinsicHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag β t
        (cubeClamp 2 (-1) 1 (by norm_num) v)) (euclideanCube 2 (-1) 1) 0 := by
    refine hdiff.congr (fun v hv ↦ ?_) ?_
    · rw [hG v hv, cubeClamp_of_mem (by norm_num) hv]
    · rw [hG 0 h0, cubeClamp_of_mem (by norm_num) h0]
  exact not_differentiableAt_shiftedIntrinsicHopfLax_cusp hβ0 hβ1 ht
    (hd.differentiableAt (mem_interior_iff_mem_nhds.mp zero_mem_interior_euclideanCube_two))

/-- Restriction form of `exists_not_differentiableAt_intrinsicHopfLax_cusp` directly on
`Y = euclideanCube 2 (-1) 1` via `DifferentiableWithinAt`, holding for every ambient extension
`G : EuclideanSpace ℝ (Fin 2) → ℝ` agreeing with `u_β` on `Y`. -/
theorem exists_not_differentiableWithinAt_intrinsicHopfLax_cusp {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    ∃ t > 0, ∀ G : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ (v : EuclideanSpace ℝ (Fin 2)) (hv : v ∈ euclideanCube 2 (-1) 1),
        G v = intrinsicHopfLax isSectionOf_cuspSection continuous_cuspQuotient
          quadraticLag β t ⟨v, hv⟩) →
      ¬ DifferentiableWithinAt ℝ G (euclideanCube 2 (-1) 1) 0 := by
  obtain ⟨t, ht, hnot⟩ := exists_not_differentiableAt_intrinsicHopfLax_cusp hβ0 hβ1
  refine ⟨t, ht, fun G hG hdiff ↦ hnot ?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ euclideanCube 2 (-1) 1 :=
    interior_subset zero_mem_interior_euclideanCube_two
  have hd : DifferentiableWithinAt ℝ (fun v : EuclideanSpace ℝ (Fin 2) ↦
      intrinsicHopfLax isSectionOf_cuspSection continuous_cuspQuotient quadraticLag β t
        (cubeClamp 2 (-1) 1 (by norm_num) v)) (euclideanCube 2 (-1) 1) 0 := by
    refine hdiff.congr (fun v hv ↦ ?_) ?_
    · rw [hG v hv, cubeClamp_of_mem (by norm_num) hv]
    · rw [hG 0 h0, cubeClamp_of_mem (by norm_num) h0]
  exact hd.differentiableAt (mem_interior_iff_mem_nhds.mp zero_mem_interior_euclideanCube_two)

end SmoothSectionNonDifferentiable

end Papers.arxiv_2501_05804
