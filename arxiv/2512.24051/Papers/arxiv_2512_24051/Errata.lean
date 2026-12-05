module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Basti, Fabio Camilli, "$$L^p$$
   error estimates for numerical approximation of convex Hamilton–Jacobi equations",
   arXiv:2512.24051, https://arxiv.org/abs/2512.24051, DOI:
   https://doi.org/10.1007/s00211-026-01569-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24051.SemiLagrangianControl

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.NumberTheory.Real.Irrational

/-!
# Sharpness Counterexamples and Hypothesis Necessity

Self-contained counterexamples on genuine carriers for Alessio Basti and Fabio Camilli,
*"$L^p$ error estimates for numerical approximation of convex Hamilton–Jacobi equations"*
(`arXiv:2512.24051v2`, `Basti_Camilli_accepted.tex`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Section 1.1 Lemma 1.2 factor-of-2 normalization**:
  - `not_isPeriodicSemiConcaveDiff_periodicCosWitness_of_lt_one`,
    `not_isPeriodicSemiConcaveDiff_half_periodicCosWitness`,
    `not_distributionalHessian_half_periodicCosWitness`,
    `equivdefsemicon_factor_two_counterexample`.
- **Section 1.1 Lemma 1.2 continuity/measurability hypothesis**:
  - `hamelPeriodicAdditive`, `isLatticePeriodic_hamelPeriodicAdditive`,
    `isPeriodicSemiConcaveDiff_zero_hamelPeriodicAdditive`,
    `not_isPeriodicSemiconcave_hamelPeriodicAdditive`,
    `equivdefsemicon_continuity_counterexample`.
- **Section 3.1 Lemma 3.1(iii) necessity of potential semiconcavity in `(V1)`**:
  - `isPaperPotential_periodicSawtoothWitness`,
    `lemma_prop_semilag_iii_counterexample`.
- **Section 3.1 Lemma 3.3(ii)–(iv) necessity of potential semiconcavity, differentiability, and
  strict convexity**:
  - `veePotential1D`, `cosDatum1D`,
    `lemma_optimal_control_ii_and_iv_without_semiconcave_counterexample`,
  - `sqSawtoothPotential1D`,
    `lemma_optimal_control_iii_backward_without_diff_V_counterexample`,
  - `flatBottomHam1D`,
    `lemma_optimal_control_without_strictConvex_counterexample`,
  - `repaired_semilag_hypotheses_jointly_inhabited_fin1`.

## Source correspondence

- `Basti_Camilli_accepted.tex` (`arXiv:2512.24051v2`):
  - Section 1.1 Definition 1.1 and Lemma 1.2:
    `equivdefsemicon_factor_two_counterexample`, `equivdefsemicon_continuity_counterexample`.
  - Section 3.1 Lemma 3.1(iii): `lemma_prop_semilag_iii_counterexample` (necessity of the
    semiconcavity assumption on `V` in `(V1)`).
  - Section 3.1 Lemma 3.3(ii)–(iv):
    `lemma_optimal_control_ii_and_iv_without_semiconcave_counterexample`,
    `lemma_optimal_control_iii_backward_without_diff_V_counterexample`,
    `lemma_optimal_control_without_strictConvex_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_24051

open Asymptotics Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Section 1.1 (`equivdefsemicon`): Factor-of-2 and Continuity Counterexamples -/

section EquivDefSemiconErrata

private lemma fderiv_apply_eq_deriv_line {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : Differentiable ℝ f) (x v : EuclideanSpace ℝ (Fin 1)) {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) d 0) :
    fderiv ℝ f x v = d := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 := by
    have hfx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using (hf x).hasFDerivAt
    simpa only [Function.comp_def] using hfx.comp_hasDerivAt 0 hline
  exact hcomp.unique hd

private lemma fderiv_periodicCosWitness_single (y : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ Dynamics.periodicCosWitness y (EuclideanSpace.single 0 1) =
      -Real.sin (2 * Real.pi * y 0) / (2 * Real.pi) := by
  refine fderiv_apply_eq_deriv_line
    (Dynamics.contDiff_periodicCosWitness.differentiable (by simp)) y _ ?_
  have hfun : (fun t : ℝ ↦ Dynamics.periodicCosWitness (y + t • EuclideanSpace.single 0 1)) =
      fun t : ℝ ↦ Real.cos (2 * Real.pi * (y 0 + t)) / (4 * Real.pi ^ 2) := by
    ext t; simp [Dynamics.periodicCosWitness_apply, PiLp.add_apply]
  rw [hfun]
  have harg : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * (y 0 + t)) (2 * Real.pi) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (y 0)).const_mul (2 * Real.pi)
  have hcos' := (Real.hasDerivAt_cos (2 * Real.pi * (y 0 + 0))).comp 0 harg
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * Real.pi * (y 0 + t)))
      (-Real.sin (2 * Real.pi * y 0) * (2 * Real.pi)) 0 := by
    simpa [Function.comp_def] using hcos'
  refine (hcos.div_const (4 * Real.pi ^ 2)).congr_deriv ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

private lemma second_fderiv_periodicCosWitness_half :
    fderiv ℝ (fun y ↦ fderiv ℝ Dynamics.periodicCosWitness y (EuclideanSpace.single 0 1))
      ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 1 := by
  have hcd2 : ContDiff ℝ 2 Dynamics.periodicCosWitness :=
    Dynamics.contDiff_periodicCosWitness.of_le (WithTop.coe_le_coe.mpr le_top)
  have hcd1 : ContDiff ℝ 1
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        fderiv ℝ Dynamics.periodicCosWitness y (EuclideanSpace.single 0 1)) :=
    (hcd2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  refine fderiv_apply_eq_deriv_line (hcd1.differentiable one_ne_zero)
    ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) ?_
  simp_rw [fderiv_periodicCosWitness_single]
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hfun : (fun t : ℝ ↦
        -Real.sin (2 * Real.pi * (((1 / 2 : ℝ) • e + t • e) 0)) / (2 * Real.pi)) =
      fun t : ℝ ↦ -Real.sin (Real.pi + 2 * Real.pi * t) / (2 * Real.pi) := by
    ext t
    have he0 : e 0 = 1 := by simp [e]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0, mul_one]
    ring_nf
  change HasDerivAt (fun t : ℝ ↦ -Real.sin (2 * Real.pi * (((1 / 2 : ℝ) • e +
    t • e) 0)) / (2 * Real.pi)) 1 0
  rw [hfun]
  have harg : HasDerivAt (fun t : ℝ ↦ Real.pi + 2 * Real.pi * t) (2 * Real.pi) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * Real.pi)).const_add Real.pi
  have hsin' := ((Real.hasDerivAt_sin (Real.pi + 2 * Real.pi * 0)).comp 0 harg).fun_neg
  have hsin : HasDerivAt (fun t : ℝ ↦ -Real.sin (Real.pi + 2 * Real.pi * t))
      (-(Real.cos (Real.pi + 2 * Real.pi * 0) * (2 * Real.pi))) 0 := by
    simpa [Function.comp_def] using hsin'
  refine (hsin.div_const (2 * Real.pi)).congr_deriv ?_
  simp only [mul_zero, add_zero, Real.cos_pi, neg_mul, neg_neg]
  field_simp [Real.pi_ne_zero]

/-- `Dynamics.periodicCosWitness` fails `Dynamics.IsPeriodicSemiConcaveDiff C` for every `C < 1`,
showing that the sharp second-difference constant corresponding to `IsPeriodicSemiconcave (1 / 2)`
is `2 * (1 / 2) = 1` rather than `1 / 2`. -/
theorem not_isPeriodicSemiConcaveDiff_periodicCosWitness_of_lt_one {C : ℝ} (hC : C < 1) :
    ¬ Dynamics.IsPeriodicSemiConcaveDiff C Dynamics.periodicCosWitness := by
  intro hdiff
  have hle := hessian_bilin_le_of_isPeriodicSemiConcaveDiff
    (Dynamics.contDiff_periodicCosWitness.of_le (WithTop.coe_le_coe.mpr le_top)) hdiff
    ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  rw [second_fderiv_periodicCosWitness_half] at hle
  simp only [PiLp.norm_single, norm_one, one_pow, mul_one] at hle
  linarith

/-- `Dynamics.periodicCosWitness` fails `Dynamics.IsPeriodicSemiConcaveDiff (1 / 2)` despite
satisfying `IsPeriodicSemiconcave (1 / 2)`. -/
theorem not_isPeriodicSemiConcaveDiff_half_periodicCosWitness :
    ¬ Dynamics.IsPeriodicSemiConcaveDiff (1 / 2) Dynamics.periodicCosWitness :=
  not_isPeriodicSemiConcaveDiff_periodicCosWitness_of_lt_one (by norm_num)

/-- `Dynamics.periodicCosWitness` also fails the distributional Hessian bound `(iii)` of
`equivdefsemicon` with constant `1 / 2`. -/
theorem not_distributionalHessian_half_periodicCosWitness :
    ¬ (∀ (φ : EuclideanSpace ℝ (Fin 1) → ℝ), ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) → ∀ v : EuclideanSpace ℝ (Fin 1),
        ∫ x, Dynamics.periodicCosWitness x * fderiv ℝ (fun y ↦ fderiv ℝ φ y v) x v ≤
          (1 / 2) * ‖v‖ ^ 2 * ∫ x, φ x) := by
  intro hdist
  exact not_isPeriodicSemiConcaveDiff_half_periodicCosWitness
    ((isPeriodicSemiConcaveDiff_iff_distributionalHessian
      Dynamics.isLatticePeriodic_periodicCosWitness
      Dynamics.contDiff_periodicCosWitness.continuous).mpr hdist)

/-- Combined factor-of-2 counterexample for Definition 1.1 and `\label{equivdefsemicon}`:
`Dynamics.periodicCosWitness` satisfies `IsPeriodicSemiconcave (1 / 2)` and
`Dynamics.IsPeriodicSemiConcaveDiff 1`, yet fails `Dynamics.IsPeriodicSemiConcaveDiff (1 / 2)`. -/
theorem equivdefsemicon_factor_two_counterexample :
    IsPeriodicSemiconcave (1 / 2) Dynamics.periodicCosWitness ∧
      Dynamics.IsPeriodicSemiConcaveDiff 1 Dynamics.periodicCosWitness ∧
      ¬ Dynamics.IsPeriodicSemiConcaveDiff (1 / 2) Dynamics.periodicCosWitness :=
  ⟨isPeriodicSemiconcave_iff.mpr Dynamics.isPeriodicSemiConcaveInterp_periodicCosWitness,
    Dynamics.isPeriodicSemiConcaveDiff_periodicCosWitness,
    not_isPeriodicSemiConcaveDiff_half_periodicCosWitness⟩

private lemma linearIndependent_rat_one_sqrt_two :
    LinearIndependent ℚ (![(1 : ℝ), Real.sqrt 2] : Fin 2 → ℝ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def, mul_one] at hg
  have hg1 : g 1 = 0 := by
    by_contra hne
    have hne_r : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
    have hsqrt : Real.sqrt 2 = ((-g 0 / g 1 : ℚ) : ℝ) := by
      push_cast; field_simp [hne_r]; linarith
    exact irrational_sqrt_two.ne_rat (-g 0 / g 1) hsqrt
  have hg0 : g 0 = 0 := by
    rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hg
    exact Rat.cast_eq_zero.mp hg
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

private abbrev hamelSpan : Submodule ℚ ℝ :=
  Submodule.span ℚ (Set.range (![(1 : ℝ), Real.sqrt 2] : Fin 2 → ℝ))

private def hamelComplement : Submodule ℚ ℝ :=
  (Submodule.exists_isCompl hamelSpan).choose

private lemma hamelSpan_isCompl : IsCompl hamelSpan hamelComplement :=
  (Submodule.exists_isCompl hamelSpan).choose_spec

private def hamelSqrtTwoLinear : ℝ →ₗ[ℚ] ℝ :=
  let b₀ : Module.Basis (Fin 2) ℚ hamelSpan :=
    Module.Basis.span linearIndependent_rat_one_sqrt_two
  let f₀ : hamelSpan →ₗ[ℚ] ℝ := b₀.constr ℚ ![0, 1]
  f₀.comp ((LinearMap.fst ℚ hamelSpan hamelComplement).comp
    (Submodule.prodEquivOfIsCompl hamelSpan hamelComplement hamelSpan_isCompl).symm.toLinearMap)

private lemma hamelSqrtTwoLinear_one : hamelSqrtTwoLinear 1 = 0 := by
  let b₀ : Module.Basis (Fin 2) ℚ hamelSpan :=
    Module.Basis.span linearIndependent_rat_one_sqrt_two
  have hb0 : (b₀ 0 : ℝ) = 1 := by simp [b₀, Module.Basis.span_apply]
  have hmem : (1 : ℝ) ∈ hamelSpan := hb0 ▸ (b₀ 0).2
  have h1 : (⟨1, hmem⟩ : hamelSpan) = b₀ 0 := Subtype.ext hb0.symm
  dsimp only [hamelSqrtTwoLinear]
  change (b₀.constr ℚ ![0, 1]) ((Submodule.prodEquivOfIsCompl hamelSpan hamelComplement
    hamelSpan_isCompl).symm (⟨1, hmem⟩ : hamelSpan)).1 = 0
  rw [Submodule.prodEquivOfIsCompl_symm_apply_left, h1, Module.Basis.constr_basis]
  simp

private lemma hamelSqrtTwoLinear_sqrt_two : hamelSqrtTwoLinear (Real.sqrt 2) = 1 := by
  let b₀ : Module.Basis (Fin 2) ℚ hamelSpan :=
    Module.Basis.span linearIndependent_rat_one_sqrt_two
  have hb1 : (b₀ 1 : ℝ) = Real.sqrt 2 := by simp [b₀, Module.Basis.span_apply]
  have hmem : Real.sqrt 2 ∈ hamelSpan := hb1 ▸ (b₀ 1).2
  have h1 : (⟨Real.sqrt 2, hmem⟩ : hamelSpan) = b₀ 1 := Subtype.ext hb1.symm
  dsimp only [hamelSqrtTwoLinear]
  change (b₀.constr ℚ ![0, 1]) ((Submodule.prodEquivOfIsCompl hamelSpan hamelComplement
    hamelSpan_isCompl).symm (⟨Real.sqrt 2, hmem⟩ : hamelSpan)).1 = 1
  rw [Submodule.prodEquivOfIsCompl_symm_apply_left, h1, Module.Basis.constr_basis]
  simp

/-- A `ℚ`-linear `ℤ`-periodic Hamel additive function on `EuclideanSpace ℝ (Fin 1)` sending
`1 ↦ 0` and `√2 ↦ 1`. -/
def hamelPeriodicAdditive (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  hamelSqrtTwoLinear (x 0)

private lemma hamelPeriodicAdditive_eq (x : EuclideanSpace ℝ (Fin 1)) :
    hamelPeriodicAdditive x = hamelSqrtTwoLinear (x 0) := rfl

@[simp, grind =] lemma hamelPeriodicAdditive_zero : hamelPeriodicAdditive 0 = 0 := by
  rw [hamelPeriodicAdditive_eq, PiLp.zero_apply, map_zero]

@[simp, grind =] lemma hamelPeriodicAdditive_single_one :
    hamelPeriodicAdditive (EuclideanSpace.single 0 1) = 0 := by
  rw [hamelPeriodicAdditive_eq]; simpa using hamelSqrtTwoLinear_one

@[simp, grind =] lemma hamelPeriodicAdditive_single_sqrt_two :
    hamelPeriodicAdditive (EuclideanSpace.single 0 (Real.sqrt 2)) = 1 := by
  rw [hamelPeriodicAdditive_eq]; simpa using hamelSqrtTwoLinear_sqrt_two

/-- `hamelPeriodicAdditive` is `ℤ^1`-lattice periodic. -/
theorem isLatticePeriodic_hamelPeriodicAdditive :
    Dynamics.IsLatticePeriodic hamelPeriodicAdditive := by
  intro x k
  rw [hamelPeriodicAdditive_eq, hamelPeriodicAdditive_eq, Dynamics.intShift_apply, map_add]
  have hk : hamelSqrtTwoLinear (k 0 : ℝ) = 0 := by
    rw [show (k 0 : ℝ) = (k 0 : ℚ) • (1 : ℝ) by simp [Rat.smul_def],
      map_smul, hamelSqrtTwoLinear_one, smul_zero]
  rw [hk, add_zero]

/-- `hamelPeriodicAdditive` satisfies the symmetric second-difference inequality `(ii)` of
`equivdefsemicon` with constant `0`. -/
theorem isPeriodicSemiConcaveDiff_zero_hamelPeriodicAdditive :
    Dynamics.IsPeriodicSemiConcaveDiff 0 hamelPeriodicAdditive := by
  refine ⟨isLatticePeriodic_hamelPeriodicAdditive, fun x y ↦ ?_⟩
  rw [hamelPeriodicAdditive_eq, hamelPeriodicAdditive_eq, hamelPeriodicAdditive_eq,
    PiLp.add_apply, PiLp.sub_apply, zero_mul]
  have hlin : hamelSqrtTwoLinear (x 0 + y 0) + hamelSqrtTwoLinear (x 0 - y 0) -
      2 * hamelSqrtTwoLinear (x 0) = 0 := by
    have h2 : (2 : ℝ) * hamelSqrtTwoLinear (x 0) = hamelSqrtTwoLinear ((2 : ℚ) • x 0) := by
      rw [map_smul, Rat.smul_def]; norm_num
    rw [h2, ← map_add, ← map_sub]
    have hzero : x 0 + y 0 + (x 0 - y 0) - (2 : ℚ) • x 0 = 0 := by
      rw [Rat.smul_def]; norm_num; ring
    rw [hzero, map_zero]
  exact hlin.le

/-- `hamelPeriodicAdditive` fails interpolation semiconcavity `IsPeriodicSemiconcave C` for
every `C : ℝ`, showing that `(ii) ⇒ (i)` in `equivdefsemicon` requires continuity or
measurability. -/
theorem not_isPeriodicSemiconcave_hamelPeriodicAdditive (C : ℝ) :
    ¬ IsPeriodicSemiconcave C hamelPeriodicAdditive := by
  rw [isPeriodicSemiconcave_iff]
  rintro ⟨_, hinterp⟩
  let m : ℕ := Nat.floor (max C 0) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_gt : max C 0 < (m : ℝ) := by simpa [m] using Nat.lt_floor_add_one (max C 0)
  let t : ℝ := Int.fract (1 / 2 - (m : ℝ) * Real.sqrt 2)
  have ht_nonneg : 0 ≤ t := Int.fract_nonneg _
  have ht_lt_one : t < 1 := Int.fract_lt_one _
  have ht_pos : 0 < t := by
    refine lt_of_le_of_ne ht_nonneg fun h0 ↦ ?_
    obtain ⟨k, hk⟩ := Int.fract_eq_zero_iff.mp h0.symm
    have hsqrt : Real.sqrt 2 = (((1 / 2 - (k : ℚ)) / (m : ℚ) : ℚ) : ℝ) := by
      push_cast
      have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      field_simp [hm_r]; linarith
    exact irrational_sqrt_two.ne_rat ((1 / 2 - (k : ℚ)) / (m : ℚ)) hsqrt
  have hφ_t : hamelSqrtTwoLinear t = -(m : ℝ) := by
    have ht_eq : t = (1 / 2 : ℚ) • (1 : ℝ) - (m : ℚ) • Real.sqrt 2 -
        (⌊1 / 2 - (m : ℝ) * Real.sqrt 2⌋ : ℚ) • (1 : ℝ) := by
      dsimp only [t]; rw [Int.fract]; simp [Rat.smul_def]
    rw [ht_eq, map_sub, map_sub, map_smul, map_smul, map_smul,
      hamelSqrtTwoLinear_one, hamelSqrtTwoLinear_sqrt_two]
    simp [Rat.smul_def]
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have h1 := hinterp e 0 t ⟨ht_pos, ht_lt_one⟩
  have he_val : hamelPeriodicAdditive e = 0 := hamelPeriodicAdditive_single_one
  have h0_val : hamelPeriodicAdditive 0 = 0 := hamelPeriodicAdditive_zero
  have hcomb : (t • e + (1 - t) • (0 : EuclideanSpace ℝ (Fin 1))) 0 = t := by simp [e]
  have hnorm : ‖e - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 := by simp [e, PiLp.norm_single]
  rw [he_val, h0_val, hnorm, hamelPeriodicAdditive_eq, hcomb, hφ_t] at h1
  have ht_prod : 0 ≤ t * (1 - t) ∧ t * (1 - t) ≤ 1 := by
    refine ⟨mul_nonneg ht_pos.le (sub_nonneg.mpr ht_lt_one.le), ?_⟩; nlinarith
  have hC_bound : t * (1 - t) * C ≤ max C 0 := calc
    t * (1 - t) * C ≤ t * (1 - t) * max C 0 :=
      mul_le_mul_of_nonneg_left (le_max_left C 0) ht_prod.1
    _ ≤ 1 * max C 0 := mul_le_mul_of_nonneg_right ht_prod.2 (le_max_right C 0)
    _ = max C 0 := one_mul _
  linarith

/-- Combined continuity/measurability counterexample for `\label{equivdefsemicon}`:
there exists a `ℤ^1`-periodic function satisfying `Dynamics.IsPeriodicSemiConcaveDiff 0`
that fails `IsPeriodicSemiconcave C` for every `C : ℝ`. -/
theorem equivdefsemicon_continuity_counterexample :
    ∃ u : EuclideanSpace ℝ (Fin 1) → ℝ,
      Dynamics.IsLatticePeriodic u ∧
      Dynamics.IsPeriodicSemiConcaveDiff 0 u ∧
      ∀ C : ℝ, ¬ IsPeriodicSemiconcave C u :=
  ⟨hamelPeriodicAdditive,
    isLatticePeriodic_hamelPeriodicAdditive,
    isPeriodicSemiConcaveDiff_zero_hamelPeriodicAdditive,
    not_isPeriodicSemiconcave_hamelPeriodicAdditive⟩

end EquivDefSemiconErrata

/-! ### 2. Section 3.1 (`lemma:prop_semilag` & `lemma:optimal_control`) Counterexamples -/

section SemiLagrangianErrata

private lemma norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

private lemma abs_fract_sub_half_le (s : ℝ) (k : ℤ) :
    |Int.fract s - 1 / 2| ≤ |s - ((k : ℝ) + 1 / 2)| := by
  have h0 : 0 ≤ Int.fract s := Int.fract_nonneg s
  have h1 : Int.fract s < 1 := Int.fract_lt_one s
  have hfr_abs : |Int.fract s - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hrew : s - ((k : ℝ) + 1 / 2) = (Int.fract s - 1 / 2) + ((⌊s⌋ - k : ℤ) : ℝ) := by
    push_cast; rw [Int.fract]; ring
  rw [hrew]
  set m : ℤ := ⌊s⌋ - k
  rcases lt_trichotomy m 0 with hm | hm | hm
  · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
    have hneg : (Int.fract s - 1 / 2) + (m : ℝ) ≤ -(1 / 2) := by linarith
    exact hfr_abs.trans (by rw [abs_of_nonpos (by linarith)]; linarith)
  · rw [hm, Int.cast_zero, add_zero]
  · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hm
    have hpos : 1 / 2 ≤ (Int.fract s - 1 / 2) + (m : ℝ) := by linarith
    exact hfr_abs.trans (by rw [abs_of_nonneg (by linarith)]; exact hpos)

private lemma abs_fract_sub_half_eq_floor (s : ℝ) :
    |Int.fract s - 1 / 2| = |s - ((⌊s⌋ : ℝ) + 1 / 2)| := by
  congr 1; rw [Int.fract]; ring

/-- `Dynamics.periodicSawtoothWitness` is `1`-Lipschitz and hence satisfies `(V1)`
(`IsPaperPotential 1`). -/
theorem isPaperPotential_periodicSawtoothWitness :
    IsPaperPotential 1 Dynamics.periodicSawtoothWitness := by
  rw [isPaperPotential_iff]
  refine ⟨Dynamics.isLatticePeriodic_periodicSawtoothWitness,
    LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, norm_fin1_eq_abs, PiLp.sub_apply,
    Dynamics.periodicSawtoothWitness_apply, Dynamics.periodicSawtoothWitness_apply]
  have hside : ∀ a b : ℝ, |Int.fract a - 1 / 2| - |Int.fract b - 1 / 2| ≤ |a - b| := fun a b ↦ by
    have h1 := abs_fract_sub_half_le a ⌊b⌋
    have h2 := abs_fract_sub_half_eq_floor b
    have htri := abs_sub_le a b ((⌊b⌋ : ℝ) + 1 / 2)
    linarith
  exact abs_le.mpr ⟨by linarith [abs_sub_comm (x 0) (y 0) ▸ hside (y 0) (x 0)], hside (x 0) (y 0)⟩

/-- Quadratic kinetic Hamiltonian `p ↦ (1 / 2) * ‖p‖ ^ 2` on `EuclideanSpace ℝ (Fin 1)`. -/
def quadHam1D (p : EuclideanSpace ℝ (Fin 1)) : ℝ := (1 / 2 : ℝ) * ‖p‖ ^ 2

private lemma isPaperHamiltonian_quadHam1D : IsPaperHamiltonian quadHam1D :=
  isPaperHamiltonian_half_norm_sq

private lemma strictConvexOn_quadHam1D : StrictConvexOn ℝ Set.univ quadHam1D := by
  refine ⟨convex_univ, fun p _ q _ hpq a b ha hb hab ↦ ?_⟩
  dsimp only [quadHam1D, smul_eq_mul]
  have h1 := norm_add_sq_real (a • p) (b • q)
  have h2 := norm_sub_sq_real p q
  simp only [norm_smul, Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
    mul_pow] at h1
  have hsub : b = 1 - a := eq_sub_of_add_eq' hab
  subst hsub
  have hpos : 0 < ‖p - q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpq))
  nlinarith [mul_pos ha hb]

private lemma lagrangianEReal_quadHam1D (q : EuclideanSpace ℝ (Fin 1)) :
    lagrangianEReal quadHam1D q = (((1 / 2 : ℝ) * ‖q‖ ^ 2 : ℝ) : EReal) := by
  apply le_antisymm
  · rw [lagrangianEReal_def]
    refine TauCeti.fenchelConjugate_le (innerₗ _) fun p ↦ ?_
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    dsimp only [quadHam1D]
    have h := norm_sub_sq_real p q
    nlinarith [sq_nonneg ‖p - q‖]
  · have h := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun z ↦ (quadHam1D z : EReal)) q q
    rw [innerₗ_apply_apply, ← EReal.coe_sub, ← lagrangianEReal_def, real_inner_self_eq_norm_sq] at h
    dsimp only [quadHam1D] at h
    exact (le_of_eq (congrArg (fun r : ℝ ↦ (r : EReal)) (by ring))).trans h

private lemma lagrangianDom_quadHam1D : lagrangianDom quadHam1D = Set.univ := by
  ext q
  rw [mem_lagrangianDom_iff, lagrangianEReal_quadHam1D]
  simp only [mem_univ, iff_true]
  exact EReal.coe_ne_top _

private lemma lagrangianOf_quadHam1D (q : EuclideanSpace ℝ (Fin 1)) :
    lagrangianOf quadHam1D q = (1 / 2 : ℝ) * ‖q‖ ^ 2 := by
  rw [lagrangianOf_def, ← lagrangianEReal_def, lagrangianEReal_quadHam1D, EReal.toReal_coe]

private lemma isPaperInitialDatum_zero_fin1 :
    IsPaperInitialDatum 0 0 (0 : EuclideanSpace ℝ (Fin 1) → ℝ) :=
  isPaperInitialDatum_iff.mpr ⟨fun _ _ ↦ rfl, LipschitzWith.const 0,
    Dynamics.isPeriodicSemiConcaveInterp_iff.mpr ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ by simp⟩⟩

private lemma slValue_quadHam1D_zero_one_step (V : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    slValue quadHam1D V 0 1 1 0 x = V x := by
  rw [slValue_def]
  have hcost : ∀ α : Fin (1 - 0) → EuclideanSpace ℝ (Fin 1),
      slDiscreteCost quadHam1D V 0 1 1 x 0 α = (1 / 2 : ℝ) * ‖α 0‖ ^ 2 + V x := fun α ↦ by
    simp [slDiscreteCost_apply, lagrangianOf_quadHam1D]
  have hadm0 : slDiscreteAdmissible quadHam1D 0 1 0 :=
    slDiscreteAdmissible_zero isPaperHamiltonian_quadHam1D 0 1
  have hbdd : BddBelow {r : ℝ | ∃ α, slDiscreteAdmissible quadHam1D 0 1 α ∧
      r = slDiscreteCost quadHam1D V 0 1 1 x 0 α} :=
    ⟨V x, by rintro _ ⟨α, -, rfl⟩; rw [hcost]; linarith [sq_nonneg ‖α 0‖]⟩
  apply le_antisymm
  · refine le_trans (csInf_le hbdd ⟨0, hadm0, rfl⟩) ?_
    rw [hcost]; simp
  · refine le_csInf ⟨_, ⟨0, hadm0, rfl⟩⟩ ?_
    rintro _ ⟨α, -, rfl⟩; rw [hcost]; linarith [sq_nonneg ‖α 0‖]

/-- **Counterexample to unamended Lemma 3.1(iii) (`\label{lemma:prop_semilag}`, line 674)**:
there exist `H₀, V, g` on `EuclideanSpace ℝ (Fin 1)` satisfying all standing assumptions
`(H1)`–`(H2)`, `(V1)`, `(G1)` (and strict convexity of `H₀`) such that for `T = 1, N = 1, Δt = 1`,
`u_0^{Δt} = slValue H₀ V g 1 1 0` fails semiconcavity for every constant `C : ℝ`. -/
theorem lemma_prop_semilag_iii_counterexample :
    ∃ (H₀ V g : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsPaperHamiltonian H₀ ∧
      StrictConvexOn ℝ Set.univ H₀ ∧
      IsPaperPotential 1 V ∧
      IsPaperInitialDatum 0 0 g ∧
      ∀ C : ℝ,
        ¬ Dynamics.IsPeriodicSemiConcaveDiff C (slValue H₀ V g 1 1 0) ∧
        ¬ IsPeriodicSemiconcave C (slValue H₀ V g 1 1 0) := by
  refine ⟨quadHam1D, Dynamics.periodicSawtoothWitness, 0,
    isPaperHamiltonian_quadHam1D, strictConvexOn_quadHam1D,
    isPaperPotential_periodicSawtoothWitness, isPaperInitialDatum_zero_fin1, fun C ↦ ?_⟩
  have heq : slValue quadHam1D Dynamics.periodicSawtoothWitness 0 1 1 0 =
      Dynamics.periodicSawtoothWitness :=
    funext (slValue_quadHam1D_zero_one_step Dynamics.periodicSawtoothWitness)
  rw [heq]
  refine ⟨Dynamics.not_isPeriodicSemiConcaveDiff_periodicSawtoothWitness C, fun hsc ↦ ?_⟩
  have hc := isPaperPotential_periodicSawtoothWitness.continuous
  exact Dynamics.not_isPeriodicSemiConcaveDiff_periodicSawtoothWitness (2 * C)
    ((isPeriodicSemiconcave_iff_diff hc).mp hsc)

/-- Shifted V-shaped periodic Lipschitz potential `V(y) = 10 * W(y + (1 / 2) e₀)` on `Fin 1`,
satisfying `V(y) = 10 * |y 0|` on `[-1 / 2, 1 / 2]`. -/
def veePotential1D (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  10 * Dynamics.periodicSawtoothWitness (y + (1 / 2 : ℝ) • EuclideanSpace.single 0 1)

private lemma isPaperPotential_veePotential1D : IsPaperPotential 10 veePotential1D := by
  rw [isPaperPotential_iff]
  refine ⟨fun x k ↦ ?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  · dsimp only [veePotential1D]
    rw [show Dynamics.intShift k x + (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) =
        Dynamics.intShift k (x + (1 / 2 : ℝ) • EuclideanSpace.single 0 1) by
      simp only [Dynamics.intShift_def]; abel,
      Dynamics.isLatticePeriodic_periodicSawtoothWitness _ k]
  · dsimp only [veePotential1D]
    rw [NNReal.coe_ofNat, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
    have hd := isPaperPotential_periodicSawtoothWitness.lipschitzWith.dist_le_mul
      (x + (1 / 2 : ℝ) • EuclideanSpace.single 0 1)
      (y + (1 / 2 : ℝ) • EuclideanSpace.single 0 1)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_add_right] at hd
    exact mul_le_mul_of_nonneg_left hd (by norm_num)

private lemma veePotential1D_nonneg (y : EuclideanSpace ℝ (Fin 1)) : 0 ≤ veePotential1D y := by
  dsimp only [veePotential1D, Dynamics.periodicSawtoothWitness_apply]
  positivity

private lemma veePotential1D_eq_abs_of_le_half {y : EuclideanSpace ℝ (Fin 1)}
    (hy : |y 0| ≤ 1 / 2) : veePotential1D y = 10 * |y 0| := by
  dsimp only [veePotential1D, Dynamics.periodicSawtoothWitness_apply]
  have he : ((1 / 2 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) 0 = 1 / 2 := by
    simp [EuclideanSpace.single]
  rw [PiLp.add_apply, he]
  rcases eq_or_lt_of_le (abs_le.mp hy).2 with htop | hlt
  · rw [htop, show (1 / 2 : ℝ) + 1 / 2 = (1 : ℤ) by norm_num, Int.fract_intCast]
    norm_num
  · have hfr : Int.fract (y 0 + 1 / 2) = y 0 + 1 / 2 :=
      Int.fract_eq_self.mpr ⟨by linarith [(abs_le.mp hy).1], by linarith⟩
    rw [hfr, add_sub_cancel_right]

private lemma veePotential1D_zero : veePotential1D 0 = 0 := by
  rw [veePotential1D_eq_abs_of_le_half (by simp)]; simp

private lemma veePotential1D_neg (y : EuclideanSpace ℝ (Fin 1)) :
    veePotential1D (-y) = veePotential1D y := by
  by_cases h0 : Int.fract (y 0 + 1 / 2) = 0
  · obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.mp h0
    have hneg : -y 0 + 1 / 2 = ((1 - m : ℤ) : ℝ) := by push_cast; linarith
    have he : ((1 / 2 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) 0 = 1 / 2 := by
      simp [EuclideanSpace.single]
    dsimp only [veePotential1D, Dynamics.periodicSawtoothWitness_apply]
    rw [PiLp.add_apply, PiLp.add_apply, PiLp.neg_apply, he, h0, hneg, Int.fract_intCast]
  · have he : ((1 / 2 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) 0 = 1 / 2 := by
      simp [EuclideanSpace.single]
    have hsum : (-y 0 + 1 / 2) = -(y 0 + 1 / 2) + (1 : ℤ) := by push_cast; ring
    have hfr : Int.fract (-y 0 + 1 / 2) = 1 - Int.fract (y 0 + 1 / 2) := by
      rw [hsum, Int.fract_add_intCast, Int.fract_neg h0]
    dsimp only [veePotential1D, Dynamics.periodicSawtoothWitness_apply]
    rw [PiLp.add_apply, PiLp.add_apply, PiLp.neg_apply, he, hfr]
    congr 1
    rw [show 1 - Int.fract (y 0 + 1 / 2) - 1 / 2 = -(Int.fract (y 0 + 1 / 2) - 1 / 2) by ring,
      abs_neg]

/-- Smooth periodic terminal datum `g(y) = cos(2 π y₀)` on `Fin 1`. -/
def cosDatum1D (y : EuclideanSpace ℝ (Fin 1)) : ℝ := Real.cos (2 * Real.pi * y 0)

private lemma cosDatum1D_eq_mul (y : EuclideanSpace ℝ (Fin 1)) :
    cosDatum1D y = (4 * Real.pi ^ 2) * Dynamics.periodicCosWitness y := by
  dsimp only [cosDatum1D, Dynamics.periodicCosWitness_apply]
  field_simp [Real.pi_ne_zero]

private lemma isPaperInitialDatum_cosDatum1D :
    IsPaperInitialDatum (Real.toNNReal (2 * Real.pi ^ 2)) (Real.toNNReal (2 * Real.pi ^ 2))
      cosDatum1D := by
  have hc_pos : 0 < 4 * Real.pi ^ 2 := by positivity
  have hsc : Dynamics.IsPeriodicSemiConcaveInterp
      ((Real.toNNReal (2 * Real.pi ^ 2) : ℝ≥0) : ℝ) cosDatum1D := by
    rw [Dynamics.isPeriodicSemiConcaveInterp_iff, Real.coe_toNNReal _ (by positivity)]
    refine ⟨fun x k ↦ ?_, fun x y θ hθ ↦ ?_⟩
    · rw [cosDatum1D_eq_mul, cosDatum1D_eq_mul, Dynamics.isLatticePeriodic_periodicCosWitness x k]
    · have h0 := (Dynamics.isPeriodicSemiConcaveInterp_iff.mp
        Dynamics.isPeriodicSemiConcaveInterp_periodicCosWitness).2 x y θ hθ
      calc
        θ * cosDatum1D x + (1 - θ) * cosDatum1D y -
            θ * (1 - θ) * (2 * Real.pi ^ 2) * ‖x - y‖ ^ 2
          = 4 * Real.pi ^ 2 *
              (θ * Dynamics.periodicCosWitness x + (1 - θ) * Dynamics.periodicCosWitness y -
                θ * (1 - θ) * (1 / 2) * ‖x - y‖ ^ 2) := by
            rw [cosDatum1D_eq_mul, cosDatum1D_eq_mul]; ring
        _ ≤ 4 * Real.pi ^ 2 * Dynamics.periodicCosWitness (θ • x + (1 - θ) • y) :=
          mul_le_mul_of_nonneg_left h0 hc_pos.le
        _ = cosDatum1D (θ • x + (1 - θ) • y) := (cosDatum1D_eq_mul _).symm
  rw [isPaperInitialDatum_iff]
  refine ⟨(Dynamics.isPeriodicSemiConcaveInterp_iff.mp hsc).1, ?_, hsc⟩
  have hlip := Dynamics.lipschitzWith_of_isPeriodicSemiConcaveInterp hsc
  convert hlip using 1
  ext
  simp

/-- **Counterexample to unamended Lemma 3.3(ii) and 3.3(iv) (`\label{lemma:optimal_control}`,
lines 699 & 707–711) under `(V1)` without semiconcavity of `V`**:
even when `H₀` is smooth and strictly convex (`quadHam1D`), `g` satisfies `(G1)` (`cosDatum1D`),
and `V` satisfies `(V1)` (`veePotential1D`), for `N = 2, Δt = 1, T = 2` there exists an optimal
control `α ∈ slOptControls H₀ V g 1 2 0 0` such that:
1. at interior step `k = 1` (`0 < 1 < 2`), `slOptControls H₀ V g 1 2 1 (slDiscreteTraj 0 1 α 1)`
   contains at least two distinct controls (refuting `(ii)`), and
2. `slValue H₀ V g 1 2 1` is not differentiable at `slDiscreteTraj 0 1 α 0 - 1 • α 0`
   (refuting `(iv)`). -/
theorem lemma_optimal_control_ii_and_iv_without_semiconcave_counterexample :
    IsPaperHamiltonian quadHam1D ∧
      StrictConvexOn ℝ Set.univ quadHam1D ∧
      IsPaperPotential 10 veePotential1D ∧
      IsPaperInitialDatum (Real.toNNReal (2 * Real.pi ^ 2)) (Real.toNNReal (2 * Real.pi ^ 2))
        cosDatum1D ∧
      ∃ α ∈ slOptControls quadHam1D veePotential1D cosDatum1D 1 2 0 0,
        (¬ ∃ β, slOptControls quadHam1D veePotential1D cosDatum1D 1 2 1
            (slDiscreteTraj 0 1 α (1 - 0)) = {β}) ∧
          ¬ DifferentiableAt ℝ (slValue quadHam1D veePotential1D cosDatum1D 1 2 1)
            (slDiscreteTraj 0 1 α 0 - (1 : ℝ) • α 0) := by
  refine ⟨isPaperHamiltonian_quadHam1D, strictConvexOn_quadHam1D, isPaperPotential_veePotential1D,
    isPaperInitialDatum_cosDatum1D, ?_⟩
  have hadm : ∀ n N (γ : Fin (N - n) → EuclideanSpace ℝ (Fin 1)),
      slDiscreteAdmissible quadHam1D n N γ :=
    slDiscreteAdmissible_iff_of_lagrangianDom_eq_univ lagrangianDom_quadHam1D
  have hcos_bdd : BddBelow (Set.range cosDatum1D) :=
    ⟨-1, by rintro _ ⟨y, rfl⟩; exact Real.neg_one_le_cos _⟩
  obtain ⟨q_star, -, hq_eq⟩ := exists_slStep_min_of_continuous isPaperHamiltonian_quadHam1D.convexOn
    veePotential1D cosDatum1D (isPaperInitialDatum_cosDatum1D.continuous) hcos_bdd zero_lt_one 0
  rw [veePotential1D_zero, add_zero, one_mul, zero_sub, one_smul, lagrangianOf_quadHam1D] at hq_eq
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hhalf_le : slStep quadHam1D veePotential1D 1 cosDatum1D 0 ≤ -7 / 8 := by
    rw [slStep_def]
    have hbdd : BddBelow {r : ℝ | ∃ α ∈ lagrangianDom quadHam1D,
        r = cosDatum1D (0 - (1 : ℝ) • α) + 1 * (lagrangianOf quadHam1D α + veePotential1D 0)} :=
      ⟨-1, by
        rintro _ ⟨β, -, rfl⟩
        dsimp only [cosDatum1D]
        rw [veePotential1D_zero, lagrangianOf_quadHam1D]
        linarith [Real.neg_one_le_cos (2 * Real.pi * (0 - (1 : ℝ) • β) 0), sq_nonneg ‖β‖]⟩
    have hle := csInf_le hbdd ⟨(1 / 2 : ℝ) • e, by simp [lagrangianDom_quadHam1D], rfl⟩
    have hval : cosDatum1D (0 - (1 : ℝ) • ((1 / 2 : ℝ) • e)) +
        1 * (lagrangianOf quadHam1D ((1 / 2 : ℝ) • e) + veePotential1D 0) = -7 / 8 := by
      rw [veePotential1D_zero, lagrangianOf_quadHam1D, one_smul, zero_sub]
      have he0 : (-((1 / 2 : ℝ) • e)) 0 = -1 / 2 := by
        simp [e, EuclideanSpace.single]; norm_num
      have hnm : ‖(1 / 2 : ℝ) • e‖ = 1 / 2 := by
        simp [e, norm_smul, PiLp.norm_single]
      dsimp only [cosDatum1D]
      rw [he0, hnm, show 2 * Real.pi * (-1 / 2 : ℝ) = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
      norm_num
    linarith
  have hq_ne_zero : q_star ≠ 0 := by
    intro h0
    rw [h0, neg_zero, norm_zero] at hq_eq
    have hc0 : cosDatum1D 0 = 1 := by simp [cosDatum1D]
    linarith
  have hstep_lb : ∀ z β : EuclideanSpace ℝ (Fin 1),
      slStep quadHam1D veePotential1D 1 cosDatum1D 0 - 2 * Real.pi * |z 0| ≤
        cosDatum1D (z - β) + (1 / 2 : ℝ) * ‖β‖ ^ 2 := fun z β ↦ by
    have h1 : slStep quadHam1D veePotential1D 1 cosDatum1D 0 ≤
        cosDatum1D (-β) + (1 / 2 : ℝ) * ‖β‖ ^ 2 := by
      rw [slStep_def]
      have hbdd1 : BddBelow {r : ℝ | ∃ α ∈ lagrangianDom quadHam1D,
          r = cosDatum1D (0 - (1 : ℝ) • α) +
            1 * (lagrangianOf quadHam1D α + veePotential1D 0)} :=
        ⟨-1, by
          rintro _ ⟨γ, -, rfl⟩
          dsimp only [cosDatum1D]
          rw [veePotential1D_zero, lagrangianOf_quadHam1D]
          linarith [Real.neg_one_le_cos (2 * Real.pi * (0 - (1 : ℝ) • γ) 0), sq_nonneg ‖γ‖]⟩
      refine le_trans (csInf_le hbdd1 ⟨β, by simp [lagrangianDom_quadHam1D], rfl⟩) ?_
      simp [veePotential1D_zero, lagrangianOf_quadHam1D]
    have hcos_lip := Real.abs_cos_sub_cos_le (2 * Real.pi * (z - β) 0) (2 * Real.pi * (-β) 0)
    have harg : |2 * Real.pi * (z - β) 0 - 2 * Real.pi * (-β) 0| = 2 * Real.pi * |z 0| := by
      rw [PiLp.sub_apply, PiLp.neg_apply,
        show 2 * Real.pi * (z 0 - β 0) - 2 * Real.pi * (-β 0) = 2 * Real.pi * z 0 by ring,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    rw [harg] at hcos_lip
    dsimp only [cosDatum1D] at h1 ⊢
    linarith [(abs_le.mp hcos_lip).1]
  let α_plus : Fin (2 - 0) → EuclideanSpace ℝ (Fin 1) := ![0, q_star]
  have hcost2 : ∀ γ : Fin (2 - 0) → EuclideanSpace ℝ (Fin 1),
      slDiscreteCost quadHam1D veePotential1D cosDatum1D 1 2 0 0 γ =
        (1 / 2 : ℝ) * ‖γ 0‖ ^ 2 + veePotential1D (-γ 0) +
          (cosDatum1D (-γ 0 - γ 1) + (1 / 2 : ℝ) * ‖γ 1‖ ^ 2) := fun γ ↦ by
    rw [slDiscreteCost_apply, Fin.sum_univ_two]
    have ht0 : slDiscreteTraj 0 1 γ 0 = 0 := slDiscreteTraj_zero 0 1 γ
    have ht1 : slDiscreteTraj 0 1 γ 1 = -γ 0 := by
      rw [slDiscreteTraj_succ 0 1 γ (by omega : 0 < 2), ht0, zero_sub, one_smul]; rfl
    have ht2 : slDiscreteTraj 0 1 γ (2 - 0) = -γ 0 - γ 1 := by
      change slDiscreteTraj 0 1 γ (1 + 1) = -γ 0 - γ 1
      rw [slDiscreteTraj_succ 0 1 γ (by omega : 1 < 2), ht1, one_smul]
      rfl
    dsimp only [Fin.val_zero, Fin.val_one]
    rw [ht0, ht1, ht2, veePotential1D_zero, lagrangianOf_quadHam1D, lagrangianOf_quadHam1D]
    ring
  have hcost_ge : ∀ γ : Fin (2 - 0) → EuclideanSpace ℝ (Fin 1),
      slStep quadHam1D veePotential1D 1 cosDatum1D 0 ≤
        slDiscreteCost quadHam1D veePotential1D cosDatum1D 1 2 0 0 γ := fun γ ↦ by
    rw [hcost2 γ]
    by_cases hle : |γ 0 0| ≤ 1 / 2
    · have hvee : veePotential1D (-γ 0) = 10 * |γ 0 0| := by
        rw [veePotential1D_neg, veePotential1D_eq_abs_of_le_half hle]
      have hlb := hstep_lb (-γ 0) (γ 1)
      rw [PiLp.neg_apply, abs_neg] at hlb
      have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_le_four]
      have hpos_term : 0 ≤ (10 - 2 * Real.pi) * |γ 0 0| :=
        mul_nonneg (by linarith) (abs_nonneg _)
      nlinarith [sq_nonneg ‖γ 0‖]
    · push Not at hle
      have hnm : (1 / 2 : ℝ) ^ 2 ≤ ‖γ 0‖ ^ 2 := by
        rw [norm_fin1_eq_abs]; nlinarith [abs_nonneg (γ 0 0)]
      have hcos_ge : -1 ≤ cosDatum1D (-γ 0 - γ 1) := Real.neg_one_le_cos _
      have hvee_nn : 0 ≤ veePotential1D (-γ 0) := veePotential1D_nonneg _
      nlinarith [sq_nonneg ‖γ 1‖]
  have hcost_α : slDiscreteCost quadHam1D veePotential1D cosDatum1D 1 2 0 0 α_plus =
      slStep quadHam1D veePotential1D 1 cosDatum1D 0 := by
    rw [hcost2 α_plus, hq_eq]
    simp [α_plus, veePotential1D_zero]
  have hbdd0 : BddBelow {r : ℝ | ∃ γ, slDiscreteAdmissible quadHam1D 0 2 γ ∧
      r = slDiscreteCost quadHam1D veePotential1D cosDatum1D 1 2 0 0 γ} :=
    ⟨slStep quadHam1D veePotential1D 1 cosDatum1D 0, by rintro _ ⟨γ, -, rfl⟩; exact hcost_ge γ⟩
  have hval0 : slValue quadHam1D veePotential1D cosDatum1D 1 2 0 0 =
      slStep quadHam1D veePotential1D 1 cosDatum1D 0 := by
    rw [slValue_def]
    refine le_antisymm ?_ (le_csInf ⟨_, ⟨α_plus, hadm 0 2 α_plus, rfl⟩⟩ ?_)
    · exact (csInf_le hbdd0 ⟨α_plus, hadm 0 2 α_plus, rfl⟩).trans_eq hcost_α
    · rintro _ ⟨γ, -, rfl⟩; exact hcost_ge γ
  have hα_mem : α_plus ∈ slOptControls quadHam1D veePotential1D cosDatum1D 1 2 0 0 :=
    mem_slOptControls_iff.mpr ⟨hadm 0 2 α_plus, hval0.trans hcost_α.symm⟩
  refine ⟨α_plus, hα_mem, ?_, ?_⟩
  · have htr1 : slDiscreteTraj 0 1 α_plus (1 - 0) = 0 := by
      rw [show (1 - 0 : ℕ) = 1 from rfl, slDiscreteTraj_succ 0 1 α_plus (by omega : 0 < 2),
        slDiscreteTraj_zero]
      simp [α_plus]
    rw [htr1]
    have hval1 : slValue quadHam1D veePotential1D cosDatum1D 1 2 1 0 =
        slStep quadHam1D veePotential1D 1 cosDatum1D 0 := by
      rw [slValue_eq_slScheme isPaperHamiltonian_quadHam1D isPaperPotential_veePotential1D
        isPaperInitialDatum_cosDatum1D zero_lt_one (by omega : 1 ≤ 2) 0,
        slScheme_eq_slStep _ _ _ _ (by omega : 1 < 2),
        show slScheme quadHam1D veePotential1D cosDatum1D 1 2 (1 + 1) = cosDatum1D from
          funext (slScheme_terminal quadHam1D veePotential1D cosDatum1D 1 2)]
    let β₁ : Fin (2 - 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ q_star
    let β₂ : Fin (2 - 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ -q_star
    have hβ₁ : β₁ ∈ slOptControls quadHam1D veePotential1D cosDatum1D 1 2 1 0 := by
      rw [mem_slOptControls_iff]
      refine ⟨hadm 1 2 β₁, ?_⟩
      rw [hval1, hq_eq, slDiscreteCost_apply, Fin.sum_univ_one]
      have ht : slDiscreteTraj 0 1 β₁ 1 = -q_star := by
        rw [slDiscreteTraj_succ 0 1 β₁ (by omega : 0 < 1), slDiscreteTraj_zero]
        simp [β₁]
      dsimp only [Fin.val_zero, β₁]
      rw [slDiscreteTraj_zero, show (2 - 1 : ℕ) = 1 from rfl, ht, veePotential1D_zero,
        lagrangianOf_quadHam1D]
      ring
    have hβ₂ : β₂ ∈ slOptControls quadHam1D veePotential1D cosDatum1D 1 2 1 0 := by
      rw [mem_slOptControls_iff]
      refine ⟨hadm 1 2 β₂, ?_⟩
      rw [hval1, hq_eq, slDiscreteCost_apply, Fin.sum_univ_one]
      have ht : slDiscreteTraj 0 1 β₂ 1 = q_star := by
        rw [slDiscreteTraj_succ 0 1 β₂ (by omega : 0 < 1), slDiscreteTraj_zero]
        simp [β₂]
      have hcos_even : cosDatum1D q_star = cosDatum1D (-q_star) := by
        simp [cosDatum1D, Real.cos_neg]
      dsimp only [Fin.val_zero, β₂]
      rw [slDiscreteTraj_zero, show (2 - 1 : ℕ) = 1 from rfl, ht, veePotential1D_zero,
        lagrangianOf_quadHam1D, norm_neg, hcos_even]
      ring
    rintro ⟨β, hβ_eq⟩
    have h1 : β₁ = β := Set.mem_singleton_iff.mp (hβ_eq ▸ hβ₁)
    have h2 : β₂ = β := Set.mem_singleton_iff.mp (hβ_eq ▸ hβ₂)
    have heq_q : q_star = -q_star := congrFun (h1.trans h2.symm) 0
    have hq0 : q_star 0 = 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq_q
      simp only [PiLp.neg_apply] at h
      linarith
    refine hq_ne_zero ?_
    ext i; fin_cases i; exact hq0
  · have hpt : slDiscreteTraj 0 1 α_plus 0 - (1 : ℝ) • α_plus 0 = 0 := by
      rw [slDiscreteTraj_zero]; simp [α_plus]
    rw [hpt]
    intro hdiff
    let u₁ := slValue quadHam1D veePotential1D cosDatum1D 1 2 1
    have hu₁_even : ∀ z, u₁ (-z) = u₁ z := fun z ↦ by
      have hcost_neg : ∀ γ : Fin (2 - 1) → EuclideanSpace ℝ (Fin 1),
          slDiscreteCost quadHam1D veePotential1D cosDatum1D 1 2 (-z) 1 γ =
            slDiscreteCost quadHam1D veePotential1D cosDatum1D 1 2 z 1 (-γ) := fun γ ↦ by
        rw [slDiscreteCost_apply, slDiscreteCost_apply, Fin.sum_univ_one, Fin.sum_univ_one]
        have ht1 : slDiscreteTraj (-z) 1 γ (2 - 1) = -z - γ 0 := by
          change slDiscreteTraj (-z) 1 γ (0 + 1) = -z - γ 0
          rw [slDiscreteTraj_succ (-z) 1 γ (by omega : 0 < 1), slDiscreteTraj_zero, one_smul]
          rfl
        have ht2 : slDiscreteTraj z 1 (-γ) (2 - 1) = z + γ 0 := by
          change slDiscreteTraj z 1 (-γ) (0 + 1) = z + γ 0
          rw [slDiscreteTraj_succ z 1 (-γ) (by omega : 0 < 1), slDiscreteTraj_zero, one_smul,
            Pi.neg_apply, sub_neg_eq_add]
          rfl
        have hc : cosDatum1D (-z - γ 0) = cosDatum1D (z + γ 0) := by
          dsimp only [cosDatum1D]
          rw [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply,
            show 2 * Real.pi * (-z 0 - γ 0 0) = -(2 * Real.pi * (z 0 + γ 0 0)) by ring,
            Real.cos_neg]
        dsimp only [Fin.val_zero, Pi.neg_apply]
        rw [slDiscreteTraj_zero, slDiscreteTraj_zero, ht1, ht2,
          veePotential1D_neg, lagrangianOf_quadHam1D, lagrangianOf_quadHam1D, norm_neg, hc]
      dsimp only [u₁]
      rw [slValue_def, slValue_def]
      congr 1; ext r
      constructor
      · rintro ⟨γ, -, rfl⟩
        exact ⟨-γ, hadm 1 2 (-γ), hcost_neg γ⟩
      · rintro ⟨γ, -, rfl⟩
        refine ⟨-γ, hadm 1 2 (-γ), ?_⟩
        have h := hcost_neg (-γ)
        rw [neg_neg] at h
        exact h.symm
    have hu₁_lb : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → u₁ 0 + 2 * t ≤ u₁ (t • e) := fun t ht0 ht1 ↦ by
      have h0_eq : u₁ 0 = slStep quadHam1D veePotential1D 1 cosDatum1D 0 := by
        dsimp only [u₁]
        rw [slValue_eq_slScheme isPaperHamiltonian_quadHam1D isPaperPotential_veePotential1D
          isPaperInitialDatum_cosDatum1D zero_lt_one (by omega : 1 ≤ 2) 0,
          slScheme_eq_slStep _ _ _ _ (by omega : 1 < 2),
          show slScheme quadHam1D veePotential1D cosDatum1D 1 2 (1 + 1) = cosDatum1D from
            funext (slScheme_terminal quadHam1D veePotential1D cosDatum1D 1 2)]
      rw [h0_eq]
      dsimp only [u₁]
      rw [slValue_def]
      refine le_csInf ⟨_, ⟨0, hadm 1 2 0, rfl⟩⟩ ?_
      rintro _ ⟨γ, -, rfl⟩
      rw [slDiscreteCost_apply, Fin.sum_univ_one]
      have ht_tr : slDiscreteTraj (t • e) 1 γ (2 - 1) = t • e - γ 0 := by
        change slDiscreteTraj (t • e) 1 γ (0 + 1) = t • e - γ 0
        rw [slDiscreteTraj_succ (t • e) 1 γ (by omega : 0 < 1), slDiscreteTraj_zero, one_smul]
        rfl
      have hte0 : |(t • e) 0| = t := by
        simp [e, EuclideanSpace.single, abs_of_pos ht0]
      have hvee : veePotential1D (t • e) = 10 * t := by
        rw [veePotential1D_eq_abs_of_le_half (hte0.trans_le ht1), hte0]
      have hlb := hstep_lb (t • e) (γ 0)
      rw [hte0] at hlb
      have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_le_four]
      have hpit : 2 * Real.pi * t ≤ 8 * t := mul_le_mul_of_nonneg_right hpi ht0.le
      dsimp only [Fin.val_zero]
      rw [slDiscreteTraj_zero, ht_tr, lagrangianOf_quadHam1D, hvee, one_mul]
      linarith
    have hlin_pos : HasDerivAt (fun t : ℝ ↦ u₁ (t • e))
        (fderiv ℝ u₁ 0 e) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • e) e 0 := by
        simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const e
      have h2 : HasFDerivAt u₁ (fderiv ℝ u₁ 0) ((0 : ℝ) • e) := by
        simpa using hdiff.hasFDerivAt
      simpa only [Function.comp_def] using h2.comp_hasDerivAt 0 h1
    have ho := (hasDerivAt_iff_isLittleO.mp hlin_pos).bound (by norm_num : (0 : ℝ) < 1)
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp ho
    let t₀ : ℝ := min (r / 2) (1 / 2)
    have ht₀_pos : 0 < t₀ := lt_min (half_pos hr_pos) (by norm_num)
    have hdist_pos : dist t₀ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    have hdist_neg : dist (-t₀) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht₀_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    have hb_pos := @hr t₀ hdist_pos
    have hb_neg := @hr (-t₀) hdist_neg
    have hev0 : u₁ ((-t₀) • e) = u₁ (t₀ • e) := by rw [neg_smul, hu₁_even]
    simp only [zero_smul, sub_zero, smul_eq_mul, Real.norm_eq_abs, one_mul, abs_neg,
      abs_of_pos ht₀_pos, hev0] at hb_pos hb_neg
    have hlb0 := hu₁_lb t₀ ht₀_pos (min_le_right _ _)
    linarith [(abs_le.mp hb_pos).2, (abs_le.mp hb_neg).2]

/-- Squared sawtooth potential `V(y) = W(y)²` on `Fin 1`: periodic, `1`-Lipschitz, and
`2`-semiconcave (`IsSemiconcavePotential 1 2`), yet non-differentiable at `0`. -/
def sqSawtoothPotential1D (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Dynamics.periodicSawtoothWitness y ^ 2

private lemma isSemiconcavePotential_sqSawtoothPotential1D :
    IsSemiconcavePotential 1 2 sqSawtoothPotential1D := by
  have hper : Dynamics.IsLatticePeriodic sqSawtoothPotential1D := fun x k ↦ by
    dsimp only [sqSawtoothPotential1D]
    rw [Dynamics.isLatticePeriodic_periodicSawtoothWitness x k]
  have hW_bd : ∀ z : EuclideanSpace ℝ (Fin 1), |Dynamics.periodicSawtoothWitness z| ≤ 1 / 2 :=
    fun z ↦ by
      rw [Dynamics.periodicSawtoothWitness_apply, abs_abs]
      exact abs_le.mpr ⟨by linarith [Int.fract_nonneg (z 0)],
        by linarith [Int.fract_lt_one (z 0)]⟩
  have hlip : LipschitzWith 1 sqSawtoothPotential1D := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    dsimp only [sqSawtoothPotential1D]
    rw [show Dynamics.periodicSawtoothWitness x ^ 2 - Dynamics.periodicSawtoothWitness y ^ 2 =
        (Dynamics.periodicSawtoothWitness x + Dynamics.periodicSawtoothWitness y) *
          (Dynamics.periodicSawtoothWitness x - Dynamics.periodicSawtoothWitness y) by ring,
      abs_mul]
    have hsum : |Dynamics.periodicSawtoothWitness x + Dynamics.periodicSawtoothWitness y| ≤ 1 :=
      (abs_add_le _ _).trans (by linarith [hW_bd x, hW_bd y])
    have hdiff := isPaperPotential_periodicSawtoothWitness.lipschitzWith.dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hdiff
    exact (mul_le_mul_of_nonneg_right hsum (abs_nonneg _)).trans (by linarith)
  rw [isSemiconcavePotential_iff, Dynamics.isPeriodicSemiConcaveDiff_iff]
  refine ⟨hper, hlip, ⟨hper, fun x y ↦ ?_⟩⟩
  dsimp only [sqSawtoothPotential1D, Dynamics.periodicSawtoothWitness_apply]
  let k : ℤ := ⌊x 0⌋
  have hxp1 : |Int.fract ((x + y) 0) - 1 / 2| ≤ |(x 0 + y 0) - ((k : ℝ) + 1 / 2)| := by
    rw [PiLp.add_apply]
    exact abs_fract_sub_half_le (x 0 + y 0) k
  have hxp : |Int.fract ((x + y) 0) - 1 / 2| ^ 2 ≤ ((x 0 + y 0) - ((k : ℝ) + 1 / 2)) ^ 2 := by
    rw [← sq_abs ((x 0 + y 0) - ((k : ℝ) + 1 / 2))]
    exact pow_le_pow_left₀ (abs_nonneg _) hxp1 2
  have hxm1 : |Int.fract ((x - y) 0) - 1 / 2| ≤ |(x 0 - y 0) - ((k : ℝ) + 1 / 2)| := by
    rw [PiLp.sub_apply]
    exact abs_fract_sub_half_le (x 0 - y 0) k
  have hxm : |Int.fract ((x - y) 0) - 1 / 2| ^ 2 ≤ ((x 0 - y 0) - ((k : ℝ) + 1 / 2)) ^ 2 := by
    rw [← sq_abs ((x 0 - y 0) - ((k : ℝ) + 1 / 2))]
    exact pow_le_pow_left₀ (abs_nonneg _) hxm1 2
  have hx0 : |Int.fract (x 0) - 1 / 2| ^ 2 = (x 0 - ((k : ℝ) + 1 / 2)) ^ 2 := by
    rw [abs_fract_sub_half_eq_floor (x 0), sq_abs]
  have hny : ‖y‖ ^ 2 = y 0 ^ 2 := by rw [norm_fin1_eq_abs, sq_abs]
  have hring : ((x 0 + y 0) - ((k : ℝ) + 1 / 2)) ^ 2 +
      ((x 0 - y 0) - ((k : ℝ) + 1 / 2)) ^ 2 - 2 * (x 0 - ((k : ℝ) + 1 / 2)) ^ 2 =
        2 * y 0 ^ 2 := by ring
  rw [hx0, hny]
  linarith

/-- **Counterexample to unamended Lemma 3.3(iii) backward `(⇐)` (`\eqref{optimal_control_1}`,
lines 701–706) without `DifferentiableAt ℝ V x`**:
even when `H₀` is smooth and strictly convex (`quadHam1D`), `V` satisfies the repaired
semiconcave potential assumption (`IsSemiconcavePotential 1 2 sqSawtoothPotential1D`), and `g = 0`
satisfies `(G1)`, at `x = 0` (`N = 1, Δt = 1, T = 1`) the optimal control set
`slOptControls H₀ V g 1 1 0 0` is a singleton `{0}`, yet `slValue H₀ V g 1 1 0` is not
differentiable at `0`. -/
theorem lemma_optimal_control_iii_backward_without_diff_V_counterexample :
    IsPaperHamiltonian quadHam1D ∧
      StrictConvexOn ℝ Set.univ quadHam1D ∧
      IsSemiconcavePotential 1 2 sqSawtoothPotential1D ∧
      IsPaperInitialDatum 0 0 (0 : EuclideanSpace ℝ (Fin 1) → ℝ) ∧
      (∃! α, α ∈ slOptControls quadHam1D sqSawtoothPotential1D 0 1 1 0 0) ∧
      ¬ DifferentiableAt ℝ (slValue quadHam1D sqSawtoothPotential1D 0 1 1 0) 0 := by
  refine ⟨isPaperHamiltonian_quadHam1D, strictConvexOn_quadHam1D,
    isSemiconcavePotential_sqSawtoothPotential1D, isPaperInitialDatum_zero_fin1, ?_, ?_⟩
  · refine ⟨0, ?_, fun α hα ↦ ?_⟩
    · dsimp only
      rw [mem_slOptControls_iff, slValue_quadHam1D_zero_one_step]
      refine ⟨slDiscreteAdmissible_zero isPaperHamiltonian_quadHam1D 0 1, ?_⟩
      simp [slDiscreteCost_apply, lagrangianOf_quadHam1D]
    · dsimp only at hα
      rw [mem_slOptControls_iff, slValue_quadHam1D_zero_one_step] at hα
      rcases hα with ⟨-, hcost⟩
      have hcost_eq : slDiscreteCost quadHam1D sqSawtoothPotential1D 0 1 1 0 0 α =
          (1 / 2 : ℝ) * ‖α 0‖ ^ 2 + sqSawtoothPotential1D 0 := by
        simp [slDiscreteCost_apply, lagrangianOf_quadHam1D]
      rw [hcost_eq] at hcost
      have h0 : ‖α 0‖ = 0 := by nlinarith [sq_nonneg ‖α 0‖, norm_nonneg (α 0)]
      funext j; fin_cases j; exact norm_eq_zero.mp h0
  · rw [show slValue quadHam1D sqSawtoothPotential1D 0 1 1 0 = sqSawtoothPotential1D from
      funext (slValue_quadHam1D_zero_one_step sqSawtoothPotential1D)]
    intro hdiff
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hlin : HasDerivAt (fun t : ℝ ↦ sqSawtoothPotential1D (t • e))
        (fderiv ℝ sqSawtoothPotential1D 0 e) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • e) e 0 := by
        simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const e
      have h2 : HasFDerivAt sqSawtoothPotential1D (fderiv ℝ sqSawtoothPotential1D 0)
          ((0 : ℝ) • e) := by simpa using hdiff.hasFDerivAt
      simpa only [Function.comp_def] using h2.comp_hasDerivAt 0 h1
    have ho := (hasDerivAt_iff_isLittleO.mp hlin).bound (by norm_num : (0 : ℝ) < 1 / 4)
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp ho
    let t₀ : ℝ := min (r / 2) (1 / 4)
    have ht₀_pos : 0 < t₀ := lt_min (half_pos hr_pos) (by norm_num)
    have ht₀_le : t₀ ≤ 1 / 4 := min_le_right _ _
    have hdist_pos : dist t₀ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    have hdist_neg : dist (-t₀) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht₀_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    have hb_pos := @hr t₀ hdist_pos
    have hb_neg := @hr (-t₀) hdist_neg
    have hval0 : sqSawtoothPotential1D 0 = 1 / 4 := by
      dsimp only [sqSawtoothPotential1D, Dynamics.periodicSawtoothWitness_apply]; norm_num
    have hvalt_pos : sqSawtoothPotential1D (t₀ • e) = (1 / 2 - t₀) ^ 2 := by
      dsimp only [sqSawtoothPotential1D, Dynamics.periodicSawtoothWitness_apply]
      have he0 : (t₀ • e) 0 = t₀ := by simp [e, EuclideanSpace.single]
      rw [he0, Int.fract_eq_self.mpr ⟨ht₀_pos.le, by linarith⟩, sq_abs]; ring
    have hvalt_neg : sqSawtoothPotential1D ((-t₀) • e) = (1 / 2 - t₀) ^ 2 := by
      dsimp only [sqSawtoothPotential1D, Dynamics.periodicSawtoothWitness_apply]
      have he0 : ((-t₀) • e) 0 = -t₀ := by simp [e, EuclideanSpace.single]
      have hfr : Int.fract (-t₀) = 1 - t₀ := by
        rw [show -t₀ = (1 - t₀) + ((-1 : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast]
        exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      rw [he0, hfr, sq_abs]; ring
    simp only [zero_smul, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_neg,
      abs_of_pos ht₀_pos, hval0, hvalt_pos, hvalt_neg] at hb_pos hb_neg
    nlinarith [(abs_le.mp hb_pos).1, (abs_le.mp hb_neg).1]

private lemma hasDerivAt_posPart_pow4 (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ max r 0 ^ 4) (4 * max s 0 ^ 3) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : (fun r : ℝ ↦ max r 0 ^ 4) =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hs] with r hr
      simp [max_eq_right hr.le]
    rw [max_eq_right hs.le]
    simpa using (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : (4 : ℝ) * max 0 0 ^ 3 = 0 := by norm_num
    rw [h0]
    refine squeeze_zero_norm (a := fun r : ℝ ↦ |r| ^ 3) (fun r ↦ ?_) ?_
    · have hrhs : max (0 + r) 0 ^ 4 - max (0 : ℝ) 0 ^ 4 = max r 0 ^ 4 := by norm_num
      rw [hrhs, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      have hmax_le : max r 0 ≤ |r| := max_le (le_abs_self r) (abs_nonneg r)
      have hpow4 : |max r 0 ^ 4| ≤ |r| ^ 4 := by
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (le_max_right r 0) hmax_le 4
      rcases eq_or_ne |r| 0 with hr0 | hne
      · rw [hr0]; norm_num
      · calc
          |r|⁻¹ * |max r 0 ^ 4| ≤ |r|⁻¹ * |r| ^ 4 :=
            mul_le_mul_of_nonneg_left hpow4 (inv_nonneg.mpr (abs_nonneg r))
          _ = |r| ^ 3 := by rw [inv_mul_eq_iff_eq_mul₀ hne]; ring
    · have hc : Continuous (fun r : ℝ ↦ |r| ^ 3) := continuous_abs.pow 3
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · have hev : (fun r : ℝ ↦ max r 0 ^ 4) =ᶠ[𝓝 s] fun r ↦ r ^ 4 := by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      simp [max_eq_left hr.le]
    rw [max_eq_left hs.le]
    exact ((hasDerivAt_pow 4 s).congr_deriv (by ring)).congr_of_eventuallyEq hev

private lemma hasDerivAt_posPart_pow3 (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ max r 0 ^ 3) (3 * max s 0 ^ 2) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : (fun r : ℝ ↦ max r 0 ^ 3) =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hs] with r hr
      simp [max_eq_right hr.le]
    rw [max_eq_right hs.le]
    simpa using (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : (3 : ℝ) * max 0 0 ^ 2 = 0 := by norm_num
    rw [h0]
    refine squeeze_zero_norm (a := fun r : ℝ ↦ |r| ^ 2) (fun r ↦ ?_) ?_
    · have hrhs : max (0 + r) 0 ^ 3 - max (0 : ℝ) 0 ^ 3 = max r 0 ^ 3 := by norm_num
      rw [hrhs, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      have hmax_le : max r 0 ≤ |r| := max_le (le_abs_self r) (abs_nonneg r)
      have hpow3 : |max r 0 ^ 3| ≤ |r| ^ 3 := by
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (le_max_right r 0) hmax_le 3
      rcases eq_or_ne |r| 0 with hr0 | hne
      · rw [hr0]; norm_num
      · calc
          |r|⁻¹ * |max r 0 ^ 3| ≤ |r|⁻¹ * |r| ^ 3 :=
            mul_le_mul_of_nonneg_left hpow3 (inv_nonneg.mpr (abs_nonneg r))
          _ = |r| ^ 2 := by rw [inv_mul_eq_iff_eq_mul₀ hne]; ring
    · have hc : Continuous (fun r : ℝ ↦ |r| ^ 2) := continuous_abs.pow 2
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · have hev : (fun r : ℝ ↦ max r 0 ^ 3) =ᶠ[𝓝 s] fun r ↦ r ^ 3 := by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      simp [max_eq_left hr.le]
    rw [max_eq_left hs.le]
    exact ((hasDerivAt_pow 3 s).congr_deriv (by ring)).congr_of_eventuallyEq hev

private lemma hasDerivAt_four_posPart_pow3 (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ 4 * max r 0 ^ 3) (12 * max s 0 ^ 2) s :=
  ((hasDerivAt_posPart_pow3 s).const_mul 4).congr_deriv (by ring)

private lemma contDiff_two_posPart_pow4 : ContDiff ℝ 2 (fun r : ℝ ↦ max r 0 ^ 4) := by
  have hd1 : deriv (fun r : ℝ ↦ max r 0 ^ 4) = fun r ↦ 4 * max r 0 ^ 3 :=
    funext fun s ↦ (hasDerivAt_posPart_pow4 s).deriv
  have hd2 : deriv (fun r : ℝ ↦ 4 * max r 0 ^ 3) = fun r ↦ 12 * max r 0 ^ 2 :=
    funext fun s ↦ (hasDerivAt_four_posPart_pow3 s).deriv
  have hcd1 : ContDiff ℝ (0 + 1) (fun r : ℝ ↦ 4 * max r 0 ^ 3) := by
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_four_posPart_pow3 s).differentiableAt, by simp, ?_⟩
    rw [hd2, contDiff_zero]
    exact continuous_const.mul ((continuous_id.max continuous_const).pow 2)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun s ↦ (hasDerivAt_posPart_pow4 s).differentiableAt, by simp,
    by simpa only [zero_add, hd1] using hcd1⟩

/-- Non-strictly-convex `C²` coercive Hamiltonian on `Fin 1`:
`H₀(p) = max(p₀ - 1, 0)⁴ + max(-p₀ - 1, 0)⁴`, which vanishes on `[-1, 1]`. -/
def flatBottomHam1D (p : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  max (p 0 - 1) 0 ^ 4 + max (-p 0 - 1) 0 ^ 4

private lemma convex_pow4_comb {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ 4 ≤ a * x ^ 4 + b * y ^ 4 := by
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
  subst hb_eq
  have h2 : (a * x + (1 - a) * y) ^ 2 ≤ a * x ^ 2 + (1 - a) * y ^ 2 := by
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
  have h4a : ((a * x + (1 - a) * y) ^ 2) ^ 2 ≤ (a * x ^ 2 + (1 - a) * y ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h2 2
  have h4b : (a * x ^ 2 + (1 - a) * y ^ 2) ^ 2 ≤ a * (x ^ 2) ^ 2 + (1 - a) * (y ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (x ^ 2 - y ^ 2), mul_nonneg ha hb]
  calc
    (a * x + (1 - a) * y) ^ 4 = ((a * x + (1 - a) * y) ^ 2) ^ 2 := by ring
    _ ≤ a * (x ^ 2) ^ 2 + (1 - a) * (y ^ 2) ^ 2 := h4a.trans h4b
    _ = a * x ^ 4 + (1 - a) * y ^ 4 := by ring

private lemma isPaperHamiltonian_flatBottomHam1D : IsPaperHamiltonian flatBottomHam1D := by
  have hproj : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.of_le le_top
  have hcd : ContDiff ℝ 2 flatBottomHam1D :=
    (contDiff_two_posPart_pow4.comp (hproj.sub contDiff_const)).add
      (contDiff_two_posPart_pow4.comp ((hproj.neg).sub contDiff_const))
  have hconv : ConvexOn ℝ Set.univ flatBottomHam1D := by
    refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
    dsimp only [flatBottomHam1D]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hlin (sgn : ℝ) : sgn * (a * p 0 + b * q 0) - 1 =
        a * (sgn * p 0 - 1) + b * (sgn * q 0 - 1) := by
      have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
      subst hb_eq; ring
    have hpart (sgn : ℝ) : max (sgn * (a * p 0 + b * q 0) - 1) 0 ^ 4 ≤
        a * max (sgn * p 0 - 1) 0 ^ 4 + b * max (sgn * q 0 - 1) 0 ^ 4 := by
      have hmax : max (sgn * (a * p 0 + b * q 0) - 1) 0 ≤
          a * max (sgn * p 0 - 1) 0 + b * max (sgn * q 0 - 1) 0 := by
        rw [hlin sgn]
        refine max_le ?_ (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ 0) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ 0) hb)
      exact (pow_le_pow_left₀ (le_max_right _ 0) hmax 4).trans
        (convex_pow4_comb ha hb hab)
    have h1 := hpart 1
    have h2 := hpart (-1)
    simp only [one_mul, neg_mul] at h1 h2
    linarith
  have hcoerc : Tendsto flatBottomHam1D (cocompact (EuclideanSpace ℝ (Fin 1))) atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    let R : ℝ := max 1 (max B 0 + 2)
    have hmem : (closedBall (0 : EuclideanSpace ℝ (Fin 1)) R)ᶜ ∈
        cocompact (EuclideanSpace ℝ (Fin 1)) :=
      (isCompact_closedBall 0 R).compl_mem_cocompact
    filter_upwards [hmem] with p hp
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le, norm_fin1_eq_abs] at hp
    have hp1 : 1 < |p 0| := (le_max_left 1 _).trans_lt hp
    have hu_gt : max B 0 + 1 < |p 0| - 1 := by
      linarith [le_max_right 1 (max B 0 + 2)]
    have hu_ge1 : 1 ≤ |p 0| - 1 := by linarith [le_max_right B 0]
    have hpow : max B 0 ≤ (|p 0| - 1) ^ 4 := by
      set u : ℝ := |p 0| - 1
      have hu2 : u ≤ u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
      have hu4 : u ^ 2 ≤ u ^ 4 := by nlinarith [sq_nonneg (u ^ 2 - 1)]
      linarith
    have hle_H : (|p 0| - 1) ^ 4 ≤ flatBottomHam1D p := by
      dsimp only [flatBottomHam1D]
      rcases le_total 0 (p 0) with hnn | hnp
      · rw [abs_of_nonneg hnn] at hp1 ⊢
        have hm : max (p 0 - 1) 0 = p 0 - 1 := max_eq_left (by linarith)
        rw [hm]
        linarith [pow_nonneg (le_max_right (-p 0 - 1) 0) 4]
      · rw [abs_of_nonpos hnp] at hp1 ⊢
        have hm : max (-p 0 - 1) 0 = -p 0 - 1 := max_eq_left (by linarith)
        rw [hm]
        linarith [pow_nonneg (le_max_right (p 0 - 1) 0) 4]
    exact (le_max_left B 0).trans (hpow.trans hle_H)
  exact isPaperHamiltonian_iff.mpr ⟨hcd, hconv, hcoerc⟩

private lemma lagrangianDom_flatBottomHam1D : lagrangianDom flatBottomHam1D = Set.univ := by
  ext q
  simp only [mem_lagrangianDom_iff, mem_univ, iff_true, lagrangianEReal_def]
  refine ne_top_of_le_ne_top (EReal.coe_ne_top (|q 0| + q 0 ^ 2 + 1))
    (TauCeti.fenchelConjugate_le (innerₗ _) fun p ↦ ?_)
  rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have hin : ⟪p, q⟫ ≤ |p 0| * |q 0| := by
    refine (real_inner_le_norm p q).trans_eq ?_
    rw [norm_fin1_eq_abs, norm_fin1_eq_abs]
  by_cases hp : |p 0| ≤ 1
  · have hH_nn : 0 ≤ flatBottomHam1D p := by dsimp only [flatBottomHam1D]; positivity
    have hmul : |p 0| * |q 0| ≤ |q 0| := mul_le_of_le_one_left (abs_nonneg _) hp
    nlinarith [sq_nonneg (q 0)]
  · push Not at hp
    set u : ℝ := |p 0| - 1
    have hu_nn : 0 ≤ u := by dsimp [u]; linarith
    have hH_ge : u ^ 4 ≤ flatBottomHam1D p := by
      dsimp only [flatBottomHam1D]
      rcases le_total 0 (p 0) with hnn | hnp
      · have hu_eq : u = p 0 - 1 := by dsimp [u]; rw [abs_of_nonneg hnn]
        have hm : max (p 0 - 1) 0 = p 0 - 1 :=
          max_eq_left (by rw [abs_of_nonneg hnn] at hp; linarith)
        rw [hu_eq, hm]
        linarith [pow_nonneg (le_max_right (-p 0 - 1) 0) 4]
      · have hu_eq : u = -p 0 - 1 := by dsimp [u]; rw [abs_of_nonpos hnp]
        have hm : max (-p 0 - 1) 0 = -p 0 - 1 :=
          max_eq_left (by rw [abs_of_nonpos hnp] at hp; linarith)
        rw [hu_eq, hm]
        linarith [pow_nonneg (le_max_right (p 0 - 1) 0) 4]
    have hp_eq : |p 0| = u + 1 := by dsimp [u]; ring
    rw [hp_eq] at hin
    nlinarith [sq_nonneg (u - |q 0|), sq_nonneg (u ^ 2 - 1), sq_abs (q 0)]

/-- **Counterexample to unamended Lemma 3.3(iii)–(iv) (`\label{lemma:optimal_control}`,
lines 701–711) without `StrictConvexOn ℝ Set.univ H₀`**:
`flatBottomHam1D` satisfies `(H1)`–`(H2)` (`IsPaperHamiltonian`), `V = 0` is smooth and satisfies
`IsSemiconcavePotential 0 0 0`, and `g = 0` satisfies `(G1)`, yet for `N = 1, Δt = 1, T = 1` at
`x = 0`, `slValue` is differentiable at `0` and `0` is the unique optimal control in
`slOptControls`, while `lagrangianOf flatBottomHam1D` is not differentiable at `0`. -/
theorem lemma_optimal_control_without_strictConvex_counterexample :
    IsPaperHamiltonian flatBottomHam1D ∧
      IsSemiconcavePotential 0 0 (0 : EuclideanSpace ℝ (Fin 1) → ℝ) ∧
      IsPaperInitialDatum 0 0 (0 : EuclideanSpace ℝ (Fin 1) → ℝ) ∧
      DifferentiableAt ℝ (slValue flatBottomHam1D 0 0 1 1 0) 0 ∧
      (0 : Fin (1 - 0) → EuclideanSpace ℝ (Fin 1)) ∈
        slOptControls flatBottomHam1D 0 0 1 1 0 0 ∧
      (∃! α, α ∈ slOptControls flatBottomHam1D 0 0 1 1 0 0) ∧
      ¬ DifferentiableAt ℝ (lagrangianOf flatBottomHam1D)
        ((0 : Fin (1 - 0) → EuclideanSpace ℝ (Fin 1)) 0) := by
  have hV0 : IsSemiconcavePotential 0 0 (0 : EuclideanSpace ℝ (Fin 1) → ℝ) :=
    isSemiconcavePotential_iff.mpr ⟨fun _ _ ↦ rfl, LipschitzWith.const 0,
      Dynamics.isPeriodicSemiConcaveDiff_iff.mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩⟩
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hL_lb : ∀ q : EuclideanSpace ℝ (Fin 1), |q 0| ≤ lagrangianOf flatBottomHam1D q := fun q ↦ by
    have hq_dom : q ∈ lagrangianDom flatBottomHam1D := by simp [lagrangianDom_flatBottomHam1D]
    have h1 := fenchel_young_lagrangianOf e hq_dom
    have h2 := fenchel_young_lagrangianOf (-e) hq_dom
    have hHe : flatBottomHam1D e = 0 := by simp [flatBottomHam1D, e, EuclideanSpace.single]
    have hHne : flatBottomHam1D (-e) = 0 := by simp [flatBottomHam1D, e, EuclideanSpace.single]
    have hine : ⟪e, q⟫ = q 0 := by simp [e, EuclideanSpace.inner_single_left]
    have hinne : ⟪-e, q⟫ = -q 0 := by simp [e, inner_neg_left, EuclideanSpace.inner_single_left]
    rw [hHe, hine, sub_zero] at h1
    rw [hHne, hinne, sub_zero] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hL0 : lagrangianOf flatBottomHam1D 0 = 0 := by
    apply le_antisymm
    · have hle : lagrangianEReal flatBottomHam1D 0 ≤ (0 : EReal) := by
        rw [lagrangianEReal_def]
        refine TauCeti.fenchelConjugate_le (innerₗ _) fun p ↦ ?_
        rw [innerₗ_apply_apply, inner_zero_right, ← EReal.coe_zero, ← EReal.coe_sub,
          EReal.coe_le_coe_iff]
        have hH_nn : 0 ≤ flatBottomHam1D p := by dsimp only [flatBottomHam1D]; positivity
        linarith
      have hdom0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ lagrangianDom flatBottomHam1D := by
        simp [lagrangianDom_flatBottomHam1D]
      rwa [← coe_lagrangianOf_eq hdom0, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
    · simpa using hL_lb 0
  have hsl0 : slValue flatBottomHam1D 0 0 1 1 0 = 0 := by
    ext x; rw [Pi.zero_apply, slValue_def]
    have hcost : ∀ α : Fin (1 - 0) → EuclideanSpace ℝ (Fin 1),
        slDiscreteCost flatBottomHam1D 0 0 1 1 x 0 α = lagrangianOf flatBottomHam1D (α 0) :=
      fun α ↦ by simp [slDiscreteCost_apply]
    have hbdd0 : BddBelow {r : ℝ | ∃ α, slDiscreteAdmissible flatBottomHam1D 0 1 α ∧
        r = slDiscreteCost flatBottomHam1D 0 0 1 1 x 0 α} :=
      ⟨0, by rintro _ ⟨α, -, rfl⟩; rw [hcost]; exact (abs_nonneg _).trans (hL_lb (α 0))⟩
    apply le_antisymm
    · refine le_trans (csInf_le hbdd0
        ⟨0, slDiscreteAdmissible_zero isPaperHamiltonian_flatBottomHam1D 0 1, rfl⟩) ?_
      rw [hcost]; exact le_of_eq hL0
    · refine le_csInf
        ⟨_, ⟨0, slDiscreteAdmissible_zero isPaperHamiltonian_flatBottomHam1D 0 1, rfl⟩⟩ ?_
      rintro _ ⟨α, -, rfl⟩; rw [hcost]; exact (abs_nonneg _).trans (hL_lb (α 0))
  have h0_mem : (0 : Fin (1 - 0) → EuclideanSpace ℝ (Fin 1)) ∈
      slOptControls flatBottomHam1D 0 0 1 1 0 0 := by
    rw [mem_slOptControls_iff, hsl0]
    refine ⟨slDiscreteAdmissible_zero isPaperHamiltonian_flatBottomHam1D 0 1, ?_⟩
    simp [slDiscreteCost_apply, hL0]
  have hdiff0 : DifferentiableAt ℝ (slValue flatBottomHam1D 0 0 1 1 0) 0 := by
    rw [hsl0]; exact differentiableAt_const (0 : ℝ)
  refine ⟨isPaperHamiltonian_flatBottomHam1D, hV0, isPaperInitialDatum_zero_fin1,
    hdiff0, h0_mem, ⟨0, h0_mem, fun α hα ↦ ?_⟩, ?_⟩
  · dsimp only at hα
    rw [mem_slOptControls_iff, hsl0] at hα
    rcases hα with ⟨-, hcost⟩
    have hcost_eq : slDiscreteCost flatBottomHam1D 0 0 1 1 0 0 α =
        lagrangianOf flatBottomHam1D (α 0) := by
      simp [slDiscreteCost_apply]
    rw [Pi.zero_apply, hcost_eq] at hcost
    have hle := hL_lb (α 0)
    have h0_coord : (α 0) 0 = 0 := abs_nonpos_iff.mp (by linarith)
    funext j; fin_cases j; ext k; fin_cases k; exact h0_coord
  · simp only [Pi.zero_apply]
    intro hdiff
    have hlin : HasDerivAt (fun t : ℝ ↦ lagrangianOf flatBottomHam1D (t • e))
        (fderiv ℝ (lagrangianOf flatBottomHam1D) 0 e) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • e) e 0 := by
        simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const e
      have h2 : HasFDerivAt (lagrangianOf flatBottomHam1D)
          (fderiv ℝ (lagrangianOf flatBottomHam1D) 0) ((0 : ℝ) • e) := by
        simpa using hdiff.hasFDerivAt
      simpa only [Function.comp_def] using h2.comp_hasDerivAt 0 h1
    have ho := (hasDerivAt_iff_isLittleO.mp hlin).bound (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp ho
    let t₀ : ℝ := r / 2
    have ht₀_pos : 0 < t₀ := half_pos hr_pos
    have hb_pos := @hr t₀ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]; exact half_lt_self hr_pos)
    have hb_neg := @hr (-t₀) (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht₀_pos]; exact half_lt_self hr_pos)
    simp only [zero_smul, hL0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_neg,
      abs_of_pos ht₀_pos, neg_smul] at hb_pos hb_neg
    have hge_pos : t₀ ≤ lagrangianOf flatBottomHam1D (t₀ • e) := by
      have h := hL_lb (t₀ • e)
      simpa [e, EuclideanSpace.single, abs_of_pos ht₀_pos] using h
    have hge_neg : t₀ ≤ lagrangianOf flatBottomHam1D (-(t₀ • e)) := by
      have h := hL_lb (-(t₀ • e))
      simpa [e, EuclideanSpace.single, abs_of_pos ht₀_pos] using h
    linarith [ht₀_pos, hge_pos, hge_neg, (abs_le.mp hb_pos).2, (abs_le.mp hb_neg).2]

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` simultaneously inhabiting all standing
assumptions `(H1)`–`(H2)`, `(V1)`, `(G1)` together with the repaired semiconcavity and strict
convexity hypotheses of Section 3.1 (`StrictConvexOn ℝ Set.univ H₀` and
`IsSemiconcavePotential`). -/
theorem repaired_semilag_hypotheses_jointly_inhabited_fin1 :
    ∃ (H₀ V g : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsPaperHamiltonian H₀ ∧
      StrictConvexOn ℝ Set.univ H₀ ∧
      IsSemiconcavePotential (Real.toNNReal (1 / 2)) 1 V ∧
      IsPaperInitialDatum (Real.toNNReal (1 / 2)) (Real.toNNReal (1 / 2)) g ∧
      Differentiable ℝ V ∧
      H₀ ≠ 0 ∧ V ≠ 0 ∧ g ≠ 0 := by
  refine ⟨quadHam1D, Dynamics.periodicCosWitness, Dynamics.periodicCosWitness,
    isPaperHamiltonian_quadHam1D, strictConvexOn_quadHam1D,
    isSemiconcavePotential_periodicCosWitness, isPaperInitialDatum_periodicCosWitness,
    Dynamics.contDiff_periodicCosWitness.differentiable (by simp), ?_, ?_, ?_⟩ <;> intro h0
  · have h1 := congrFun h0 (EuclideanSpace.single 0 1)
    simp [quadHam1D, PiLp.norm_single] at h1
  · have h1 := congrFun h0 0; simp [Dynamics.periodicCosWitness_apply] at h1
  · have h1 := congrFun h0 0; simp [Dynamics.periodicCosWitness_apply] at h1

end SemiLagrangianErrata

end Papers.arxiv_2512_24051
