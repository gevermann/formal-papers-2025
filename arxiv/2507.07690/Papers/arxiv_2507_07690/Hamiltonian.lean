module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harpreet Singh, Malay K. Nandy, "Trapped
   string states in AdS$_5$ black hole geometry: A path toward Hawking radiation",
   arXiv:2507.07690 (v1), https://arxiv.org/abs/2507.07690. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07690.Geometry
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hamiltonian Dynamics of the Closed Bosonic String in AdS$_5$--Schwarzschild

Formalization of Section 3 of *Trapped string states in AdS$_5$ black hole geometry: A path toward
Hawking radiation* (`arXiv:2507.07690v1`) under standard Lean axioms (`stringVelMap`,
`stringHamiltonian`, `legendreHamiltonian_stringLagrangian_eq`, `hasFDerivAt_stringHamiltonian`,
`hamiltonianVectorField_stringHamiltonian_components`, cyclic conservation of `p_t` and `p_φ`,
Hamiltonian energy conservation, Euler--Lagrange correspondence via
`TauCeti.eulerLagrange_of_hasDerivAt_hamiltonianVectorField`, Virasoro constraint equivalence
`virasoroDiag = 0 ↔ stringHamiltonian = 0`, and non-vacuity on `ads5MetricFn`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter Set TopologicalSpace
open TauCeti (linearLegendreMap legendreHamiltonian strongDualCotangentSymplecticForm)
open TauCeti.SymplecticForm (hamiltonianVectorField)
open scoped Topology

namespace Papers.arxiv_2507_07690

private theorem eq_sum_single_fin4 (u : EuclideanSpace ℝ (Fin 4)) :
    u = ∑ i : Fin 4, u i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  fin_cases j <;> simp [Fin.sum_univ_four]

private theorem strongDual_apply_eq_sum (p : StrongDual ℝ (EuclideanSpace ℝ (Fin 4)))
    (u : EuclideanSpace ℝ (Fin 4)) :
    p u = ∑ i : Fin 4, u i * p (EuclideanSpace.single i 1) := by
  conv_lhs => rw [eq_sum_single_fin4 u]
  simp only [map_sum, map_smul, smul_eq_mul]

private theorem hasFDerivAt_proj_fin4 (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 4) ↦ u i)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i) v := by
  simpa only [EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i).hasFDerivAt

/-! ### 1. Canonical Momenta and Legendre Map -/

/-- Velocity Fréchet derivative of `stringLagrangian` at `(q, v)` away from `α' = 0` and
`f (q 1) = 0`. -/
theorem hasFDerivAt_stringLagrangian_snd {α' k : ℝ} (hα : α' ≠ 0) {f : ℝ → ℝ}
    {q v : EuclideanSpace ℝ (Fin 4)} (hf : f (q 1) ≠ 0) :
    HasFDerivAt (fun u ↦ stringLagrangian α' k f q u)
      ((-(1 / (2 * Real.pi * α')) * f (q 1) * v 0) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 0 +
        ((1 / (2 * Real.pi * α')) * (v 1 / f (q 1))) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 1 +
        ((1 / (2 * Real.pi * α')) * ((q 1) ^ 2 * v 2)) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2 +
        ((1 / (2 * Real.pi * α')) * ((q 1) ^ 2 * (Real.cos (q 2)) ^ 2 * v 3)) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3) v := by
  have hfun : (fun u ↦ stringLagrangian α' k f q u) = fun u ↦ -(1 / (4 * Real.pi * α')) *
      (f (q 1) * (u 0) ^ 2 - (u 1) ^ 2 * (f (q 1))⁻¹ -
        (q 1) ^ 2 * ((u 2) ^ 2 + (u 3) ^ 2 * (Real.cos (q 2)) ^ 2) +
        k ^ 2 * (q 1) ^ 2 * (Real.sin (q 2)) ^ 2) :=
    funext fun u ↦ by rw [stringLagrangian_apply, div_eq_mul_inv ((u 1) ^ 2)]
  rw [hfun]
  have hp (i : Fin 4) := hasFDerivAt_proj_fin4 i v
  have h0 := ((hp 0).pow 2).const_mul (f (q 1))
  have h1 := ((hp 1).pow 2).mul_const (f (q 1))⁻¹
  have h23 := (((hp 2).pow 2).add (((hp 3).pow 2).mul_const ((Real.cos (q 2)) ^ 2))).const_mul
    ((q 1) ^ 2)
  have htot :=
    (((h0.sub h1).sub h23).add_const (k ^ 2 * (q 1) ^ 2 * (Real.sin (q 2)) ^ 2)).const_mul
      (-(1 / (4 * Real.pi * α')))
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  field_simp [Real.pi_ne_zero, hα, hf]
  ring

/-- Pointwise canonical momenta `p_i = ∂ℒ/∂v^i` at `EuclideanSpace.single i 1`. -/
theorem fderiv_stringLagrangian_snd_single {α' k : ℝ} (hα : α' ≠ 0) {f : ℝ → ℝ}
    {q v : EuclideanSpace ℝ (Fin 4)} (hf : f (q 1) ≠ 0) :
    fderiv ℝ (fun u ↦ stringLagrangian α' k f q u) v (EuclideanSpace.single 0 1) =
        -(1 / (2 * Real.pi * α')) * f (q 1) * v 0 ∧
      fderiv ℝ (fun u ↦ stringLagrangian α' k f q u) v (EuclideanSpace.single 1 1) =
        1 / (2 * Real.pi * α') * (v 1 / f (q 1)) ∧
      fderiv ℝ (fun u ↦ stringLagrangian α' k f q u) v (EuclideanSpace.single 2 1) =
        1 / (2 * Real.pi * α') * (q 1) ^ 2 * v 2 ∧
      fderiv ℝ (fun u ↦ stringLagrangian α' k f q u) v (EuclideanSpace.single 3 1) =
        1 / (2 * Real.pi * α') * (q 1) ^ 2 * (Real.cos (q 2)) ^ 2 * v 3 := by
  rw [(hasFDerivAt_stringLagrangian_snd (k := k) hα hf).fderiv]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, PiLp.single_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add] <;>
    ring

/-- Component values of the `TauCeti.linearLegendreMap` momentum covector of `stringLagrangian`. -/
theorem linearLegendreMap_stringLagrangian_single {α' k : ℝ} (hα : α' ≠ 0) {f : ℝ → ℝ}
    {q v : EuclideanSpace ℝ (Fin 4)} (hf : f (q 1) ≠ 0) :
    (linearLegendreMap (fun z ↦ stringLagrangian α' k f z.1 z.2) (q, v)).2
        (EuclideanSpace.single 0 1) = -(1 / (2 * Real.pi * α')) * f (q 1) * v 0 ∧
      (linearLegendreMap (fun z ↦ stringLagrangian α' k f z.1 z.2) (q, v)).2
          (EuclideanSpace.single 1 1) = 1 / (2 * Real.pi * α') * (v 1 / f (q 1)) ∧
      (linearLegendreMap (fun z ↦ stringLagrangian α' k f z.1 z.2) (q, v)).2
          (EuclideanSpace.single 2 1) = 1 / (2 * Real.pi * α') * (q 1) ^ 2 * v 2 ∧
      (linearLegendreMap (fun z ↦ stringLagrangian α' k f z.1 z.2) (q, v)).2
          (EuclideanSpace.single 3 1) =
        1 / (2 * Real.pi * α') * (q 1) ^ 2 * (Real.cos (q 2)) ^ 2 * v 3 := by
  simpa only [TauCeti.linearLegendreMap_snd] using
    fderiv_stringLagrangian_snd_single (k := k) hα hf

/-- Joint differentiability of `stringLagrangian` away from zeros of `f (q 1)`. -/
theorem differentiableAt_stringLagrangian {α' k : ℝ} {f : ℝ → ℝ}
    {q v : EuclideanSpace ℝ (Fin 4)} (hfd : DifferentiableAt ℝ f (q 1)) (hf : f (q 1) ≠ 0) :
    DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
        stringLagrangian α' k f z.1 z.2) (q, v) := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      stringLagrangian α' k f z.1 z.2) = fun z ↦
      -(1 / (4 * Real.pi * α')) * (f (z.1 1) * (z.2 0) ^ 2 - (z.2 1) ^ 2 * (f (z.1 1))⁻¹ -
        (z.1 1) ^ 2 * ((z.2 2) ^ 2 + (z.2 3) ^ 2 * (Real.cos (z.1 2)) ^ 2) +
        k ^ 2 * (z.1 1) ^ 2 * (Real.sin (z.1 2)) ^ 2) :=
    funext fun z ↦ by rw [stringLagrangian_apply, div_eq_mul_inv ((z.2 1) ^ 2)]
  rw [hfun]
  have hq (i : Fin 4) : DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ z.1 i) (q, v) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i).comp
      (fst ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)))).differentiableAt
  have hv (i : Fin 4) : DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ z.2 i) (q, v) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i).comp
      (snd ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)))).differentiableAt
  have hfq := hfd.comp (q, v) (hq 1)
  have hsin := Real.differentiable_sin.differentiableAt.comp (q, v) (hq 2)
  have hcos := Real.differentiable_cos.differentiableAt.comp (q, v) (hq 2)
  exact ((((hfq.mul ((hv 0).pow 2)).sub (((hv 1).pow 2).mul (hfq.inv hf))).sub
    (((hq 1).pow 2).mul (((hv 2).pow 2).add (((hv 3).pow 2).mul (hcos.pow 2))))).add
    ((((hq 1).pow 2).const_mul (k ^ 2)).mul (hsin.pow 2))).const_mul _

/-! ### 2. Inverse Legendre Velocity Map and String Hamiltonian -/

/-- Inverse Legendre velocity map `w(q, p) = (ṫ, ṙ, θ̇, φ̇)` solving `∂_v ℒ(q, w(q, p)) = p`. -/
def stringVelMap (α' : ℝ) (f : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2
    ![-(2 * Real.pi * α' * z.2 (EuclideanSpace.single 0 1) / f (z.1 1)),
      2 * Real.pi * α' * f (z.1 1) * z.2 (EuclideanSpace.single 1 1),
      2 * Real.pi * α' * z.2 (EuclideanSpace.single 2 1) / (z.1 1) ^ 2,
      2 * Real.pi * α' * z.2 (EuclideanSpace.single 3 1) /
        ((z.1 1) ^ 2 * (Real.cos (z.1 2)) ^ 2)]

theorem stringVelMap_def (α' : ℝ) (f : ℝ → ℝ) : stringVelMap α' f = fun z ↦ WithLp.toLp 2
    ![-(2 * Real.pi * α' * z.2 (EuclideanSpace.single 0 1) / f (z.1 1)),
      2 * Real.pi * α' * f (z.1 1) * z.2 (EuclideanSpace.single 1 1),
      2 * Real.pi * α' * z.2 (EuclideanSpace.single 2 1) / (z.1 1) ^ 2,
      2 * Real.pi * α' * z.2 (EuclideanSpace.single 3 1) /
        ((z.1 1) ^ 2 * (Real.cos (z.1 2)) ^ 2)] := by rfl

@[simp] theorem stringVelMap_apply (α' : ℝ) (f : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))) (i : Fin 4) :
    stringVelMap α' f z i =
      ![-(2 * Real.pi * α' * z.2 (EuclideanSpace.single 0 1) / f (z.1 1)),
        2 * Real.pi * α' * f (z.1 1) * z.2 (EuclideanSpace.single 1 1),
        2 * Real.pi * α' * z.2 (EuclideanSpace.single 2 1) / (z.1 1) ^ 2,
        2 * Real.pi * α' * z.2 (EuclideanSpace.single 3 1) /
          ((z.1 1) ^ 2 * (Real.cos (z.1 2)) ^ 2)] i := by rfl

/-- Left inverse property of `stringVelMap` for `linearLegendreMap` of `stringLagrangian`. -/
theorem stringVelMap_linearLegendreMap {α' k : ℝ} {f : ℝ → ℝ}
    {q v : EuclideanSpace ℝ (Fin 4)} (hα : α' ≠ 0) (hf : f (q 1) ≠ 0) (hr : q 1 ≠ 0)
    (hcos : Real.cos (q 2) ≠ 0) :
    stringVelMap α' f (linearLegendreMap (fun z ↦ stringLagrangian α' k f z.1 z.2) (q, v)) =
      v := by
  obtain ⟨h0, h1, h2, h3⟩ := linearLegendreMap_stringLagrangian_single (k := k) hα hf
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  ext i
  rw [stringVelMap_apply, TauCeti.linearLegendreMap_fst]
  match i with
  | 0 => dsimp; rw [h0]; field_simp
  | 1 => dsimp; rw [h1]; field_simp
  | 2 => dsimp; rw [h2]; field_simp
  | 3 => dsimp; rw [h3]; field_simp

/-- `stringVelMap α' f (q, p)` solves `∂_v ℒ(q, w) = p`. -/
theorem fderiv_stringLagrangian_snd_stringVelMap {α' k : ℝ} {f : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 4)} {p : StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    (hα : α' ≠ 0) (hf : f (q 1) ≠ 0) (hr : q 1 ≠ 0) (hcos : Real.cos (q 2) ≠ 0) :
    fderiv ℝ (fun v ↦ stringLagrangian α' k f q v) (stringVelMap α' f (q, p)) = p := by
  obtain ⟨h0, h1, h2, h3⟩ :=
    fderiv_stringLagrangian_snd_single (k := k) (v := stringVelMap α' f (q, p)) hα hf
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  ext u
  rw [strongDual_apply_eq_sum _ u, strongDual_apply_eq_sum p u]
  simp only [Fin.sum_univ_four, h0, h1, h2, h3, stringVelMap_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp

/-- Right inverse property: `linearLegendreMap` evaluated at `(q, stringVelMap α' f (q, p))`
recovers `(q, p)`. -/
theorem linearLegendreMap_stringVelMap {α' k : ℝ} {f : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 4)}
    {p : StrongDual ℝ (EuclideanSpace ℝ (Fin 4))} (hα : α' ≠ 0) (hf : f (q 1) ≠ 0)
    (hr : q 1 ≠ 0) (hcos : Real.cos (q 2) ≠ 0) :
    linearLegendreMap (fun z ↦ stringLagrangian α' k f z.1 z.2)
      (q, stringVelMap α' f (q, p)) = (q, p) :=
  Prod.ext (TauCeti.linearLegendreMap_fst _ _)
    ((TauCeti.linearLegendreMap_snd _ _).trans
      (fderiv_stringLagrangian_snd_stringVelMap hα hf hr hcos))

/-- Differentiability of `stringVelMap` away from singularities `f r = 0`, `r = 0`, `cos θ = 0`. -/
theorem differentiableAt_stringVelMap {α' : ℝ} {f : ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    (hfd : DifferentiableAt ℝ f (z.1 1)) (hf : f (z.1 1) ≠ 0) (hr : z.1 1 ≠ 0)
    (hcos : Real.cos (z.1 2) ≠ 0) :
    DifferentiableAt ℝ (stringVelMap α' f) z := by
  have hfun : stringVelMap α' f = fun y ↦ (EuclideanSpace.equiv (Fin 4) ℝ).symm
      ![-(2 * Real.pi * α' * y.2 (EuclideanSpace.single 0 1) * (f (y.1 1))⁻¹),
        2 * Real.pi * α' * f (y.1 1) * y.2 (EuclideanSpace.single 1 1),
        2 * Real.pi * α' * y.2 (EuclideanSpace.single 2 1) * ((y.1 1) ^ 2)⁻¹,
        2 * Real.pi * α' * y.2 (EuclideanSpace.single 3 1) *
          ((y.1 1) ^ 2 * (Real.cos (y.1 2)) ^ 2)⁻¹] := by
    ext y i; rw [stringVelMap_apply]; fin_cases i <;> simp [div_eq_mul_inv]
  rw [hfun]
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.differentiableAt.comp z (differentiableAt_pi.mpr
    fun i ↦ ?_)
  have hq (j : Fin 4) : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) ↦ y.1 j) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) j).comp
      (fst ℝ (EuclideanSpace ℝ (Fin 4)) (StrongDual ℝ (EuclideanSpace ℝ (Fin 4))))).differentiableAt
  have hp (j : Fin 4) : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) ↦
        y.2 (EuclideanSpace.single j 1)) z :=
    ((apply ℝ ℝ (EuclideanSpace.single j 1)).comp
      (snd ℝ (EuclideanSpace ℝ (Fin 4)) (StrongDual ℝ (EuclideanSpace ℝ (Fin 4))))).differentiableAt
  have hfq := hfd.comp z (hq 1)
  have hcosy := Real.differentiable_cos.differentiableAt.comp z (hq 2)
  fin_cases i
  · exact (((hp 0).const_mul (2 * Real.pi * α')).mul (hfq.inv hf)).neg
  · exact ((hfq.const_mul (2 * Real.pi * α')).mul (hp 1))
  · exact ((hp 2).const_mul (2 * Real.pi * α')).mul (((hq 1).pow 2).inv (pow_ne_zero 2 hr))
  · exact ((hp 3).const_mul (2 * Real.pi * α')).mul
      ((((hq 1).pow 2).mul (hcosy.pow 2)).inv
        (mul_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 2 hcos)))

/-- The closed string Hamiltonian `ℋ(q, p)` in the AdS$_5$--Schwarzschild background. -/
def stringHamiltonian (α' k : ℝ) (f : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 4))
    (p : StrongDual ℝ (EuclideanSpace ℝ (Fin 4))) : ℝ :=
  Real.pi * α' * (f (q 1) * (p (EuclideanSpace.single 1 1)) ^ 2 +
    (p (EuclideanSpace.single 2 1)) ^ 2 / (q 1) ^ 2 +
    (p (EuclideanSpace.single 3 1)) ^ 2 / ((q 1) ^ 2 * (Real.cos (q 2)) ^ 2) -
    (p (EuclideanSpace.single 0 1)) ^ 2 / f (q 1)) +
    1 / (4 * Real.pi * α') * k ^ 2 * (q 1) ^ 2 * (Real.sin (q 2)) ^ 2

theorem stringHamiltonian_def (α' k : ℝ) (f : ℝ → ℝ) : stringHamiltonian α' k f = fun q p ↦
    Real.pi * α' * (f (q 1) * (p (EuclideanSpace.single 1 1)) ^ 2 +
      (p (EuclideanSpace.single 2 1)) ^ 2 / (q 1) ^ 2 +
      (p (EuclideanSpace.single 3 1)) ^ 2 / ((q 1) ^ 2 * (Real.cos (q 2)) ^ 2) -
      (p (EuclideanSpace.single 0 1)) ^ 2 / f (q 1)) +
      1 / (4 * Real.pi * α') * k ^ 2 * (q 1) ^ 2 * (Real.sin (q 2)) ^ 2 := by rfl

@[simp] theorem stringHamiltonian_apply (α' k : ℝ) (f : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 4))
    (p : StrongDual ℝ (EuclideanSpace ℝ (Fin 4))) : stringHamiltonian α' k f q p =
    Real.pi * α' * (f (q 1) * (p (EuclideanSpace.single 1 1)) ^ 2 +
      (p (EuclideanSpace.single 2 1)) ^ 2 / (q 1) ^ 2 +
      (p (EuclideanSpace.single 3 1)) ^ 2 / ((q 1) ^ 2 * (Real.cos (q 2)) ^ 2) -
      (p (EuclideanSpace.single 0 1)) ^ 2 / f (q 1)) +
      1 / (4 * Real.pi * α') * k ^ 2 * (q 1) ^ 2 * (Real.sin (q 2)) ^ 2 := by rfl

/-- The `TauCeti.legendreHamiltonian` of `stringLagrangian` with inverse `stringVelMap` equals
`stringHamiltonian`. -/
theorem legendreHamiltonian_stringLagrangian_eq {α' k : ℝ} {f : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 4)} {p : StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    (hα : α' ≠ 0) (hf : f (q 1) ≠ 0) (hr : q 1 ≠ 0) (hcos : Real.cos (q 2) ≠ 0) :
    legendreHamiltonian (fun z ↦ stringLagrangian α' k f z.1 z.2) (stringVelMap α' f) (q, p) =
      stringHamiltonian α' k f q p := by
  rw [TauCeti.legendreHamiltonian_apply, stringLagrangian_apply, stringHamiltonian_apply,
    strongDual_apply_eq_sum p]
  simp only [Fin.sum_univ_four, stringVelMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Local agreement on a neighborhood of `(q, p)` between `legendreHamiltonian` and
`stringHamiltonian`. -/
theorem eventuallyEq_legendreHamiltonian_stringHamiltonian {α' k : ℝ} {f : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 4)} {p : StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    (hα : α' ≠ 0) (hfc : ContinuousAt f (q 1)) (hf : f (q 1) ≠ 0) (hr : q 1 ≠ 0)
    (hcos : Real.cos (q 2) ≠ 0) :
    legendreHamiltonian (fun z ↦ stringLagrangian α' k f z.1 z.2) (stringVelMap α' f) =ᶠ[𝓝 (q, p)]
      fun z ↦ stringHamiltonian α' k f z.1 z.2 := by
  have hq (i : Fin 4) : ContinuousAt
      (fun z : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) ↦ z.1 i)
      (q, p) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i).comp
      (fst ℝ (EuclideanSpace ℝ (Fin 4))
        (StrongDual ℝ (EuclideanSpace ℝ (Fin 4))))).continuous).continuousAt
  have hfc_comp : ContinuousAt
      (fun z : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) ↦ f (z.1 1))
      (q, p) :=
    hfc.comp (f := fun z : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) ↦
      z.1 1) (hq 1)
  have hf_ne := hfc_comp.preimage_mem_nhds (isOpen_ne.mem_nhds hf)
  have hr_ne := (hq 1).preimage_mem_nhds (isOpen_ne.mem_nhds hr)
  have hcos_ne := (Real.continuous_cos.continuousAt.comp
    (f := fun z : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) ↦ z.1 2)
    (hq 2)).preimage_mem_nhds (isOpen_ne.mem_nhds hcos)
  filter_upwards [hf_ne, hr_ne, hcos_ne] with z hfz hrz hcosz
  exact legendreHamiltonian_stringLagrangian_eq hα hfz hrz hcosz

/-! ### 3. Derivative of `stringHamiltonian` and Hamilton's Equations -/

private def stringHamQFDeriv (α' k : ℝ) (f : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 4))
    (p : StrongDual ℝ (EuclideanSpace ℝ (Fin 4))) : StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) :=
  (Real.pi * α' * (deriv f (q 1) * (p (EuclideanSpace.single 1 1)) ^ 2 +
      (p (EuclideanSpace.single 0 1)) ^ 2 * deriv f (q 1) / (f (q 1)) ^ 2 -
      2 * (p (EuclideanSpace.single 2 1)) ^ 2 / (q 1) ^ 3 -
      2 * (p (EuclideanSpace.single 3 1)) ^ 2 / ((q 1) ^ 3 * (Real.cos (q 2)) ^ 2)) +
      k ^ 2 * q 1 * (Real.sin (q 2)) ^ 2 / (2 * Real.pi * α')) •
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 1 +
    (2 * Real.pi * α' * (p (EuclideanSpace.single 3 1)) ^ 2 * Real.sin (q 2) /
      ((q 1) ^ 2 * (Real.cos (q 2)) ^ 3) +
      k ^ 2 * (q 1) ^ 2 * Real.sin (q 2) * Real.cos (q 2) / (2 * Real.pi * α')) •
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2

private theorem stringHamQFDeriv_apply (α' k : ℝ) (f : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 4))
    (p : StrongDual ℝ (EuclideanSpace ℝ (Fin 4))) (δ : EuclideanSpace ℝ (Fin 4)) :
    stringHamQFDeriv α' k f q p δ =
      (Real.pi * α' * (deriv f (q 1) * (p (EuclideanSpace.single 1 1)) ^ 2 +
        (p (EuclideanSpace.single 0 1)) ^ 2 * deriv f (q 1) / (f (q 1)) ^ 2 -
        2 * (p (EuclideanSpace.single 2 1)) ^ 2 / (q 1) ^ 3 -
        2 * (p (EuclideanSpace.single 3 1)) ^ 2 / ((q 1) ^ 3 * (Real.cos (q 2)) ^ 2)) +
        k ^ 2 * q 1 * (Real.sin (q 2)) ^ 2 / (2 * Real.pi * α')) * δ 1 +
      (2 * Real.pi * α' * (p (EuclideanSpace.single 3 1)) ^ 2 * Real.sin (q 2) /
        ((q 1) ^ 2 * (Real.cos (q 2)) ^ 3) +
        k ^ 2 * (q 1) ^ 2 * Real.sin (q 2) * Real.cos (q 2) / (2 * Real.pi * α')) * δ 2 := by
  simp only [stringHamQFDeriv, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]

/-- Full phase-space Fréchet derivative of `stringHamiltonian` at `(q, p)`. -/
theorem hasFDerivAt_stringHamiltonian {α' k : ℝ} {f : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 4)} {p : StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    (hfd : DifferentiableAt ℝ f (q 1)) (hf : f (q 1) ≠ 0) (hr : q 1 ≠ 0)
    (hcos : Real.cos (q 2) ≠ 0) :
    HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) ↦
        stringHamiltonian α' k f z.1 z.2)
      (((Real.pi * α' * (deriv f (q 1) * (p (EuclideanSpace.single 1 1)) ^ 2 +
          (p (EuclideanSpace.single 0 1)) ^ 2 * deriv f (q 1) / (f (q 1)) ^ 2 -
          2 * (p (EuclideanSpace.single 2 1)) ^ 2 / (q 1) ^ 3 -
          2 * (p (EuclideanSpace.single 3 1)) ^ 2 / ((q 1) ^ 3 * (Real.cos (q 2)) ^ 2)) +
          k ^ 2 * q 1 * (Real.sin (q 2)) ^ 2 / (2 * Real.pi * α')) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 1 +
        (2 * Real.pi * α' * (p (EuclideanSpace.single 3 1)) ^ 2 * Real.sin (q 2) /
          ((q 1) ^ 2 * (Real.cos (q 2)) ^ 3) +
          k ^ 2 * (q 1) ^ 2 * Real.sin (q 2) * Real.cos (q 2) / (2 * Real.pi * α')) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).coprod
        (apply ℝ ℝ (stringVelMap α' f (q, p)))) (q, p) := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) ↦
      stringHamiltonian α' k f z.1 z.2) = fun z ↦
      Real.pi * α' * (f (z.1 1) * (z.2 (EuclideanSpace.single 1 1)) ^ 2 +
        (z.2 (EuclideanSpace.single 2 1)) ^ 2 * ((z.1 1) ^ 2)⁻¹ +
        (z.2 (EuclideanSpace.single 3 1)) ^ 2 * ((z.1 1) ^ 2 * (Real.cos (z.1 2)) ^ 2)⁻¹ -
        (z.2 (EuclideanSpace.single 0 1)) ^ 2 * (f (z.1 1))⁻¹) +
        1 / (4 * Real.pi * α') * k ^ 2 * (z.1 1) ^ 2 * (Real.sin (z.1 2)) ^ 2 :=
    funext fun z ↦ by rw [stringHamiltonian_apply]; simp only [div_eq_mul_inv]
  rw [hfun]
  have hq (i : Fin 4) : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) ↦ z.1 i)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i).comp
        (fst ℝ (EuclideanSpace ℝ (Fin 4)) (StrongDual ℝ (EuclideanSpace ℝ (Fin 4))))) (q, p) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i).comp
      (fst ℝ (EuclideanSpace ℝ (Fin 4)) (StrongDual ℝ (EuclideanSpace ℝ (Fin 4))))).hasFDerivAt
  have hp (i : Fin 4) : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) ↦
        z.2 (EuclideanSpace.single i 1))
      ((apply ℝ ℝ (EuclideanSpace.single i 1)).comp
        (snd ℝ (EuclideanSpace ℝ (Fin 4)) (StrongDual ℝ (EuclideanSpace ℝ (Fin 4))))) (q, p) :=
    ((apply ℝ ℝ (EuclideanSpace.single i 1)).comp
      (snd ℝ (EuclideanSpace ℝ (Fin 4)) (StrongDual ℝ (EuclideanSpace ℝ (Fin 4))))).hasFDerivAt
  have hfq := hfd.hasDerivAt.hasFDerivAt.comp (q, p) (hq 1)
  have hsin := (Real.hasDerivAt_sin (q 2)).hasFDerivAt.comp (q, p) (hq 2)
  have hcos_d := (Real.hasDerivAt_cos (q 2)).hasFDerivAt.comp (q, p) (hq 2)
  have hinv_r2 := (hasFDerivAt_inv (pow_ne_zero 2 hr)).comp (q, p) ((hq 1).pow 2)
  have hinv_rc := (hasFDerivAt_inv (mul_ne_zero (pow_ne_zero 2 hr)
    (pow_ne_zero 2 hcos))).comp (q, p) (((hq 1).pow 2).mul (hcos_d.pow 2))
  have hinv_f := (hasFDerivAt_inv hf).comp (q, p) hfq
  have ht1 := hfq.mul ((hp 1).pow 2)
  have ht2 := ((hp 2).pow 2).mul hinv_r2
  have ht3 := ((hp 3).pow 2).mul hinv_rc
  have ht0 := ((hp 0).pow 2).mul hinv_f
  have hkin := (((ht1.add ht2).add ht3).sub ht0).const_mul (Real.pi * α')
  have hpot := (((hq 1).pow 2).const_mul (1 / (4 * Real.pi * α') * k ^ 2)).mul (hsin.pow 2)
  refine (hkin.add hpot).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
  have hδ2 := strongDual_apply_eq_sum δ.2 (stringVelMap α' f (q, p))
  simp only [coprod_apply, apply_apply, hδ2, Fin.sum_univ_four, stringVelMap_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_apply, sub_apply, smul_apply,
    coe_comp, Function.comp_apply, coe_fst', coe_snd', EuclideanSpace.coe_proj,
    toSpanSingleton_apply, Pi.mul_apply, smul_eq_mul]
  have hr2 : q 1 ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hc2 : Real.cos (q 2) ^ 2 ≠ 0 := pow_ne_zero 2 hcos
  field_simp
  ring_nf

private theorem hamiltonianVectorField_stringHamiltonian_eq_qfderiv {α' k : ℝ} {f : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 4)} {p : StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    (hfd : DifferentiableAt ℝ f (q 1)) (hf : f (q 1) ≠ 0) (hr : q 1 ≠ 0)
    (hcos : Real.cos (q 2) ≠ 0) :
    (strongDualCotangentSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
        (fun z ↦ stringHamiltonian α' k f z.1 z.2) (q, p) =
      (stringVelMap α' f (q, p), -stringHamQFDeriv α' k f q p) := by
  rw [eq_comm, TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff,
    (hasFDerivAt_stringHamiltonian hfd hf hr hcos).fderiv]
  intro δ
  simp only [TauCeti.strongDualCotangentSymplecticForm_apply, coprod_apply, neg_apply, apply_apply,
    stringHamQFDeriv]
  ring

/-- Bridge between the Hamiltonian vector field of `stringHamiltonian` and the Legendre
Hamiltonian vector field of `stringLagrangian`. -/
theorem hamiltonianVectorField_stringHamiltonian_eq_legendre {α' k : ℝ} {f : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 4)} {p : StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    (hα : α' ≠ 0) (hfd : DifferentiableAt ℝ f (q 1)) (hf : f (q 1) ≠ 0) (hr : q 1 ≠ 0)
    (hcos : Real.cos (q 2) ≠ 0) :
    (strongDualCotangentSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
        (fun z ↦ stringHamiltonian α' k f z.1 z.2) (q, p) =
      (stringVelMap α' f (q, p),
        fderiv ℝ (fun q' ↦ stringLagrangian α' k f q' (stringVelMap α' f (q, p))) q) := by
  rw [← TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _
    (eventuallyEq_legendreHamiltonian_stringHamiltonian hα hfd.continuousAt hf hr hcos),
    TauCeti.hamiltonianVectorField_legendreHamiltonian
      (differentiableAt_stringVelMap hfd hf hr hcos)
      (differentiableAt_stringLagrangian hfd hf)
      (fderiv_stringLagrangian_snd_stringVelMap hα hf hr hcos)]

/-- The 4 velocity components and 4 momentum-derivative components of the Hamiltonian vector
field of `stringHamiltonian` (Hamilton's 8 equations in phase space). -/
theorem hamiltonianVectorField_stringHamiltonian_components {α' k : ℝ} {f : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 4)} {p : StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    (hfd : DifferentiableAt ℝ f (q 1)) (hf : f (q 1) ≠ 0) (hr : q 1 ≠ 0)
    (hcos : Real.cos (q 2) ≠ 0) :
    let X := (strongDualCotangentSymplecticForm
      (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
        (fun z ↦ stringHamiltonian α' k f z.1 z.2) (q, p)
    X.1 0 = -(2 * Real.pi * α' * p (EuclideanSpace.single 0 1) / f (q 1)) ∧
    X.1 1 = 2 * Real.pi * α' * f (q 1) * p (EuclideanSpace.single 1 1) ∧
    X.1 2 = 2 * Real.pi * α' * p (EuclideanSpace.single 2 1) / (q 1) ^ 2 ∧
    X.1 3 = 2 * Real.pi * α' * p (EuclideanSpace.single 3 1) /
      ((q 1) ^ 2 * (Real.cos (q 2)) ^ 2) ∧
    X.2 (EuclideanSpace.single 0 1) = 0 ∧
    X.2 (EuclideanSpace.single 1 1) =
      -(Real.pi * α' * (p (EuclideanSpace.single 0 1)) ^ 2 * deriv f (q 1) / (f (q 1)) ^ 2) -
        Real.pi * α' * (p (EuclideanSpace.single 1 1)) ^ 2 * deriv f (q 1) +
        2 * Real.pi * α' * (p (EuclideanSpace.single 2 1)) ^ 2 / (q 1) ^ 3 +
        2 * Real.pi * α' * (p (EuclideanSpace.single 3 1)) ^ 2 /
          ((q 1) ^ 3 * (Real.cos (q 2)) ^ 2) -
        k ^ 2 * q 1 * (Real.sin (q 2)) ^ 2 / (2 * Real.pi * α') ∧
    X.2 (EuclideanSpace.single 2 1) =
      -(2 * Real.pi * α' * (p (EuclideanSpace.single 3 1)) ^ 2 * Real.sin (q 2) /
          ((q 1) ^ 2 * (Real.cos (q 2)) ^ 3)) -
        k ^ 2 * (q 1) ^ 2 * Real.sin (q 2) * Real.cos (q 2) / (2 * Real.pi * α') ∧
    X.2 (EuclideanSpace.single 3 1) = 0 := by
  dsimp only
  rw [hamiltonianVectorField_stringHamiltonian_eq_qfderiv hfd hf hr hcos]
  simp only [stringVelMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    neg_apply, stringHamQFDeriv_apply, PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_zero, mul_one, add_zero, zero_add]
  refine ⟨trivial, trivial, trivial, trivial, by simp, by ring, by ring, by simp⟩

/-! ### 4. Integral Curves, Cyclic Conservation Laws, Energy Conservation, and Euler--Lagrange -/

/-- Along any Hamiltonian trajectory `γ` on a preconnected domain `s` avoiding singularities, the
cyclic momenta `p_t` and `p_φ` are constant (`P₀` and `P₄`) and `stringHamiltonian` is
conserved. -/
theorem cyclic_momenta_and_energy_const_of_hamiltonianTrajectory {α' k : ℝ} {f : ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ τ ∈ s, HasDerivWithinAt γ
      ((strongDualCotangentSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
        (fun z ↦ stringHamiltonian α' k f z.1 z.2) (γ τ)) s τ)
    (hfd : ∀ τ ∈ s, DifferentiableAt ℝ f ((γ τ).1 1))
    (hf : ∀ τ ∈ s, f ((γ τ).1 1) ≠ 0) (hr : ∀ τ ∈ s, (γ τ).1 1 ≠ 0)
    (hcos : ∀ τ ∈ s, Real.cos ((γ τ).1 2) ≠ 0) {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ s) (hτ : τ ∈ s) :
    (γ τ).2 (EuclideanSpace.single 0 1) = (γ τ₀).2 (EuclideanSpace.single 0 1) ∧
    (γ τ).2 (EuclideanSpace.single 3 1) = (γ τ₀).2 (EuclideanSpace.single 3 1) ∧
    stringHamiltonian α' k f (γ τ).1 (γ τ).2 =
      stringHamiltonian α' k f (γ τ₀).1 (γ τ₀).2 := by
  have hconst_i (i : Fin 4) (hi : ∀ x ∈ s,
      ((strongDualCotangentSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
        (fun z ↦ stringHamiltonian α' k f z.1 z.2) (γ x)).2
        (EuclideanSpace.single i 1) = 0) :
      (γ τ).2 (EuclideanSpace.single i 1) = (γ τ₀).2 (EuclideanSpace.single i 1) := by
    let proj_i :
        (EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))) →L[ℝ] ℝ :=
      (apply ℝ ℝ (EuclideanSpace.single i 1)).comp
        (snd ℝ (EuclideanSpace ℝ (Fin 4)) (StrongDual ℝ (EuclideanSpace ℝ (Fin 4))))
    have hd (x : ℝ) (hx : x ∈ s) :
        HasDerivWithinAt (fun u ↦ (γ u).2 (EuclideanSpace.single i 1)) 0 s x := by
      have hx' := proj_i.hasFDerivAt.comp_hasDerivWithinAt x (hγ x hx)
      change HasDerivWithinAt (fun u ↦ (γ u).2 (EuclideanSpace.single i 1))
        (((strongDualCotangentSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
          (fun z ↦ stringHamiltonian α' k f z.1 z.2) (γ x)).2
          (EuclideanSpace.single i 1)) s x at hx'
      rwa [hi x hx] at hx'
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u ↦ (γ u).2 (EuclideanSpace.single i 1)) (f' := fun _ ↦ (0 : ℝ)) (C := 0)
      hd (fun _ _ ↦ by simp) (isPreconnected_iff_ordConnected.1 hs).convex hτ₀ hτ
    simpa [sub_eq_zero] using hle
  have hpt : (γ τ).2 (EuclideanSpace.single 0 1) = (γ τ₀).2 (EuclideanSpace.single 0 1) :=
    hconst_i 0 fun x hx ↦
      (hamiltonianVectorField_stringHamiltonian_components (hfd x hx) (hf x hx) (hr x hx)
        (hcos x hx)).2.2.2.2.1
  have hpφ : (γ τ).2 (EuclideanSpace.single 3 1) = (γ τ₀).2 (EuclideanSpace.single 3 1) :=
    hconst_i 3 fun x hx ↦
      (hamiltonianVectorField_stringHamiltonian_components (hfd x hx) (hf x hx) (hr x hx)
        (hcos x hx)).2.2.2.2.2.2.2
  have hH : stringHamiltonian α' k f (γ τ).1 (γ τ).2 =
      stringHamiltonian α' k f (γ τ₀).1 (γ τ₀).2 :=
    (strongDualCotangentSymplecticForm
      (V := EuclideanSpace ℝ (Fin 4))).apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
      hs hγ (fun x hx ↦ (hasFDerivAt_stringHamiltonian (hfd x hx) (hf x hx) (hr x hx)
        (hcos x hx)).differentiableAt) hτ₀ hτ
  exact ⟨hpt, hpφ, hH⟩

/-- Hamilton's 8 equations of motion for `stringHamiltonian` (velocities `dt/dτ`, `dr/dτ`,
`dθ/dτ`, `dφ/dτ` and momentum derivatives `dp_t/dτ = 0`, `dp_r/dτ`, `dp_θ/dτ`, `dp_φ/dτ = 0`)
along an integral curve `γ` at time `τ`. -/
theorem hamiltonEquations_of_hasDerivAt {α' k : ℝ} {f : ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))} {τ : ℝ}
    (hγ : HasDerivAt γ
      ((strongDualCotangentSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
        (fun z ↦ stringHamiltonian α' k f z.1 z.2) (γ τ)) τ)
    (hfd : DifferentiableAt ℝ f ((γ τ).1 1)) (hf : f ((γ τ).1 1) ≠ 0)
    (hr : (γ τ).1 1 ≠ 0) (hcos : Real.cos ((γ τ).1 2) ≠ 0) :
    let q := (γ τ).1
    let p := (γ τ).2
    HasDerivAt (fun s ↦ (γ s).1 0)
      (-(2 * Real.pi * α' * p (EuclideanSpace.single 0 1) / f (q 1))) τ ∧
    HasDerivAt (fun s ↦ (γ s).1 1)
      (2 * Real.pi * α' * f (q 1) * p (EuclideanSpace.single 1 1)) τ ∧
    HasDerivAt (fun s ↦ (γ s).1 2)
      (2 * Real.pi * α' * p (EuclideanSpace.single 2 1) / (q 1) ^ 2) τ ∧
    HasDerivAt (fun s ↦ (γ s).1 3)
      (2 * Real.pi * α' * p (EuclideanSpace.single 3 1) / ((q 1) ^ 2 * (Real.cos (q 2)) ^ 2)) τ ∧
    HasDerivAt (fun s ↦ (γ s).2 (EuclideanSpace.single 0 1)) 0 τ ∧
    HasDerivAt (fun s ↦ (γ s).2 (EuclideanSpace.single 1 1))
      (-(Real.pi * α' * (p (EuclideanSpace.single 0 1)) ^ 2 * deriv f (q 1) / (f (q 1)) ^ 2) -
        Real.pi * α' * (p (EuclideanSpace.single 1 1)) ^ 2 * deriv f (q 1) +
        2 * Real.pi * α' * (p (EuclideanSpace.single 2 1)) ^ 2 / (q 1) ^ 3 +
        2 * Real.pi * α' * (p (EuclideanSpace.single 3 1)) ^ 2 /
          ((q 1) ^ 3 * (Real.cos (q 2)) ^ 2) -
        k ^ 2 * q 1 * (Real.sin (q 2)) ^ 2 / (2 * Real.pi * α')) τ ∧
    HasDerivAt (fun s ↦ (γ s).2 (EuclideanSpace.single 2 1))
      (-(2 * Real.pi * α' * (p (EuclideanSpace.single 3 1)) ^ 2 * Real.sin (q 2) /
          ((q 1) ^ 2 * (Real.cos (q 2)) ^ 3)) -
        k ^ 2 * (q 1) ^ 2 * Real.sin (q 2) * Real.cos (q 2) / (2 * Real.pi * α')) τ ∧
    HasDerivAt (fun s ↦ (γ s).2 (EuclideanSpace.single 3 1)) 0 τ := by
  obtain ⟨c0, c1, c2, c3, d0, d1, d2, d3⟩ :=
    hamiltonianVectorField_stringHamiltonian_components (α' := α') (k := k) hfd hf hr hcos
  have hq (i : Fin 4) : HasDerivAt (fun s ↦ (γ s).1 i)
      (((strongDualCotangentSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
        (fun z ↦ stringHamiltonian α' k f z.1 z.2) (γ τ)).1 i) τ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i).comp
      (fst ℝ (EuclideanSpace ℝ (Fin 4))
        (StrongDual ℝ (EuclideanSpace ℝ (Fin 4))))).hasFDerivAt.comp_hasDerivAt τ hγ
  have hp (i : Fin 4) : HasDerivAt (fun s ↦ (γ s).2 (EuclideanSpace.single i 1))
      (((strongDualCotangentSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
        (fun z ↦ stringHamiltonian α' k f z.1 z.2) (γ τ)).2
        (EuclideanSpace.single i 1)) τ :=
    ((apply ℝ ℝ (EuclideanSpace.single i 1)).comp
      (snd ℝ (EuclideanSpace ℝ (Fin 4))
        (StrongDual ℝ (EuclideanSpace ℝ (Fin 4))))).hasFDerivAt.comp_hasDerivAt τ hγ
  exact ⟨c0 ▸ hq 0, c1 ▸ hq 1, c2 ▸ hq 2, c3 ▸ hq 3, d0 ▸ hp 0, d1 ▸ hp 1, d2 ▸ hp 2, d3 ▸ hp 3⟩

/-- Any Hamiltonian trajectory for `stringHamiltonian` satisfies the Euler--Lagrange equations of
`stringLagrangian` via `TauCeti.eulerLagrange_of_hasDerivAt_hamiltonianVectorField`. -/
theorem eulerLagrange_stringLagrangian_of_hamiltonianTrajectory {α' k : ℝ} {f : ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))} {τ : ℝ}
    (hα : α' ≠ 0)
    (hγ : HasDerivAt γ
      ((strongDualCotangentSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
        (fun z ↦ stringHamiltonian α' k f z.1 z.2) (γ τ)) τ)
    (hfd : DifferentiableAt ℝ f ((γ τ).1 1)) (hf : f ((γ τ).1 1) ≠ 0)
    (hr : (γ τ).1 1 ≠ 0) (hcos : Real.cos ((γ τ).1 2) ≠ 0) :
    HasDerivAt (fun s ↦ (γ s).1) (stringVelMap α' f (γ τ)) τ ∧
      linearLegendreMap (fun z ↦ stringLagrangian α' k f z.1 z.2)
        ((γ τ).1, stringVelMap α' f (γ τ)) = γ τ ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ stringLagrangian α' k f (γ s).1 u)
        (stringVelMap α' f (γ s)))
        (fderiv ℝ (fun y ↦ stringLagrangian α' k f y (stringVelMap α' f (γ τ))) (γ τ).1) τ := by
  have heq := eventuallyEq_legendreHamiltonian_stringHamiltonian (k := k) (p := (γ τ).2) hα
    hfd.continuousAt hf hr hcos
  have hγL : HasDerivAt γ
      ((strongDualCotangentSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
        (legendreHamiltonian (fun z ↦ stringLagrangian α' k f z.1 z.2) (stringVelMap α' f))
        (γ τ)) τ := by
    rwa [TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _ heq]
  have hq1 : ContinuousAt (fun s ↦ (γ s).1 1) τ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 1).comp
      (fst ℝ (EuclideanSpace ℝ (Fin 4))
        (StrongDual ℝ (EuclideanSpace ℝ (Fin 4))))).continuous.continuousAt.comp hγ.continuousAt
  have hq2 : ContinuousAt (fun s ↦ (γ s).1 2) τ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).comp
      (fst ℝ (EuclideanSpace ℝ (Fin 4))
        (StrongDual ℝ (EuclideanSpace ℝ (Fin 4))))).continuous.continuousAt.comp hγ.continuousAt
  have hfc_comp : ContinuousAt (fun s ↦ f ((γ s).1 1)) τ :=
    hfd.continuousAt.comp (f := fun s ↦ (γ s).1 1) hq1
  have hp_nhds : ∀ᶠ s in 𝓝 τ,
      fderiv ℝ (fun v ↦ stringLagrangian α' k f (γ s).1 v) (stringVelMap α' f (γ s)) = (γ s).2 := by
    filter_upwards [hfc_comp.preimage_mem_nhds (isOpen_ne.mem_nhds hf),
      hq1.preimage_mem_nhds (isOpen_ne.mem_nhds hr),
      (Real.continuous_cos.continuousAt.comp (f := fun s ↦ (γ s).1 2) hq2).preimage_mem_nhds
        (isOpen_ne.mem_nhds hcos)] with s hfs hrs hcs
    exact fderiv_stringLagrangian_snd_stringVelMap hα hfs hrs hcs
  exact TauCeti.eulerLagrange_of_hasDerivAt_hamiltonianVectorField hγL
    (differentiableAt_stringVelMap hfd hf hr hcos) (differentiableAt_stringLagrangian hfd hf)
    hp_nhds

/-- Equivalence between Euler--Lagrange solutions of `stringLagrangian` and Hamiltonian trajectories
of `stringHamiltonian` via `TauCeti.hasDerivAt_linearLegendreMap_iff`. -/
theorem hasDerivAt_linearLegendreMap_stringLagrangian_iff {α' k : ℝ} {f : ℝ → ℝ}
    {q v : ℝ → EuclideanSpace ℝ (Fin 4)} {τ : ℝ} (hα : α' ≠ 0)
    (hfd : DifferentiableAt ℝ f (q τ 1)) (hf : f (q τ 1) ≠ 0) (hr : q τ 1 ≠ 0)
    (hcos : Real.cos (q τ 2) ≠ 0) :
    HasDerivAt (fun s ↦ linearLegendreMap (fun z ↦ stringLagrangian α' k f z.1 z.2) (q s, v s))
        ((strongDualCotangentSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
          (fun z ↦ stringHamiltonian α' k f z.1 z.2)
          (linearLegendreMap (fun z ↦ stringLagrangian α' k f z.1 z.2) (q τ, v τ))) τ ↔
      HasDerivAt q (v τ) τ ∧
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ stringLagrangian α' k f (q s) u) (v s))
          (fderiv ℝ (fun y ↦ stringLagrangian α' k f y (v τ)) (q τ)) τ := by
  have heq := eventuallyEq_legendreHamiltonian_stringHamiltonian (α' := α') (k := k)
    (q := q τ) (p := (linearLegendreMap (fun z ↦ stringLagrangian α' k f z.1 z.2) (q τ, v τ)).2)
    hα hfd.continuousAt hf hr hcos
  have hz : (q τ, (linearLegendreMap (fun z ↦ stringLagrangian α' k f z.1 z.2) (q τ, v τ)).2) =
      linearLegendreMap (fun z ↦ stringLagrangian α' k f z.1 z.2) (q τ, v τ) :=
    Prod.ext (TauCeti.linearLegendreMap_fst (fun z ↦ stringLagrangian α' k f z.1 z.2)
      (q τ, v τ)).symm rfl
  rw [hz] at heq
  rw [← TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _ heq]
  have hq_fst :
      (linearLegendreMap (fun z ↦ stringLagrangian α' k f z.1 z.2) (q τ, v τ)).1 = q τ :=
    TauCeti.linearLegendreMap_fst _ _
  exact TauCeti.hasDerivAt_linearLegendreMap_iff
    (differentiableAt_stringVelMap
      (z := linearLegendreMap (fun z ↦ stringLagrangian α' k f z.1 z.2) (q τ, v τ))
      (by rwa [hq_fst]) (by rwa [hq_fst]) (by rwa [hq_fst]) (by rwa [hq_fst]))
    (differentiableAt_stringLagrangian hfd hf)
    (stringVelMap_linearLegendreMap hα hf hr hcos)

/-- Lagrangian energy conservation along global Euler--Lagrange solutions equals conservation of
`stringHamiltonian`, via `TauCeti.energy_eq_of_eulerLagrange`. -/
theorem stringHamiltonian_eq_of_eulerLagrange {α' k : ℝ} {f : ℝ → ℝ}
    {q v : ℝ → EuclideanSpace ℝ (Fin 4)} (hα : α' ≠ 0) (hq : ∀ τ, HasDerivAt q (v τ) τ)
    (hEL : ∀ τ, HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ stringLagrangian α' k f (q s) u) (v s))
      (fderiv ℝ (fun y ↦ stringLagrangian α' k f y (v τ)) (q τ)) τ)
    (hfd : ∀ τ, DifferentiableAt ℝ f (q τ 1)) (hf : ∀ τ, f (q τ 1) ≠ 0)
    (hr : ∀ τ, q τ 1 ≠ 0) (hcos : ∀ τ, Real.cos (q τ 2) ≠ 0) (hv : ∀ τ, DifferentiableAt ℝ v τ)
    (τ₀ τ : ℝ) :
    stringHamiltonian α' k f (q τ) (fderiv ℝ (fun u ↦ stringLagrangian α' k f (q τ) u) (v τ)) =
      stringHamiltonian α' k f (q τ₀)
        (fderiv ℝ (fun u ↦ stringLagrangian α' k f (q τ₀) u) (v τ₀)) := by
  have hE := TauCeti.energy_eq_of_eulerLagrange
    (L := fun z ↦ stringLagrangian α' k f z.1 z.2) hq hEL
    (fun s ↦ differentiableAt_stringLagrangian (hfd s) (hf s)) hv τ τ₀
  have hL (s : ℝ) : stringHamiltonian α' k f (q s)
      (fderiv ℝ (fun u ↦ stringLagrangian α' k f (q s) u) (v s)) =
      fderiv ℝ (fun u ↦ stringLagrangian α' k f (q s) u) (v s) (v s) -
        stringLagrangian α' k f (q s) (v s) := by
    have hz : linearLegendreMap (fun z ↦ stringLagrangian α' k f z.1 z.2) (q s, v s) =
        (q s, fderiv ℝ (fun u ↦ stringLagrangian α' k f (q s) u) (v s)) :=
      Prod.ext (TauCeti.linearLegendreMap_fst _ _) (TauCeti.linearLegendreMap_snd _ _)
    have h1 := legendreHamiltonian_stringLagrangian_eq (α' := α') (k := k) (f := f)
      (q := q s) (p := fderiv ℝ (fun u ↦ stringLagrangian α' k f (q s) u) (v s))
      hα (hf s) (hr s) (hcos s)
    have h2 := TauCeti.legendreHamiltonian_linearLegendreMap
      (L := fun z ↦ stringLagrangian α' k f z.1 z.2) (w := stringVelMap α' f)
      (x := (q s, v s)) (stringVelMap_linearLegendreMap hα (hf s) (hr s) (hcos s))
    rw [hz] at h2
    exact h1.symm.trans h2
  rw [hL τ, hL τ₀, hE]

/-! ### 5. Virasoro Constraint Reduction (`ℋ = 0`) -/

/-- Substituting Hamilton's velocity equations into the diagonal Virasoro constraint
`virasoroDiag` yields `4 * π * α' * stringHamiltonian`. -/
theorem virasoroDiag_stringEmbedding_eq_mul_stringHamiltonian {α' k : ℝ} {f : ℝ → ℝ}
    {t r θ φ : ℝ → ℝ} {τ σ : ℝ} {p : StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    (hα : α' ≠ 0) (hf : f (r τ) ≠ 0) (hr0 : r τ ≠ 0) (hcos : Real.cos (θ τ) ≠ 0)
    (ht : DifferentiableAt ℝ t τ) (hr : DifferentiableAt ℝ r τ)
    (hθ : DifferentiableAt ℝ θ τ) (hφ : DifferentiableAt ℝ φ τ)
    (hdt : deriv t τ = -(2 * Real.pi * α' * p (EuclideanSpace.single 0 1) / f (r τ)))
    (hdr : deriv r τ = 2 * Real.pi * α' * f (r τ) * p (EuclideanSpace.single 1 1))
    (hdθ : deriv θ τ = 2 * Real.pi * α' * p (EuclideanSpace.single 2 1) / (r τ) ^ 2)
    (hdφ : deriv φ τ = 2 * Real.pi * α' * p (EuclideanSpace.single 3 1) /
      ((r τ) ^ 2 * (Real.cos (θ τ)) ^ 2)) :
    virasoroDiag f (stringEmbedding t r θ φ k τ σ)
        (deriv (fun s ↦ stringEmbedding t r θ φ k s σ) τ)
        (deriv (fun u ↦ stringEmbedding t r θ φ k τ u) σ) =
      4 * Real.pi * α' * stringHamiltonian α' k f (stringConfig t r θ φ τ) p := by
  rw [virasoroDiag_stringEmbedding f ht hr hθ hφ, stringHamiltonian_apply, hdt, hdr, hdθ, hdφ]
  simp only [stringConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- The diagonal Virasoro constraint is equivalent to the vanishing of the Hamiltonian
`stringHamiltonian = 0`. -/
theorem virasoroDiag_stringEmbedding_eq_zero_iff_stringHamiltonian {α' k : ℝ} {f : ℝ → ℝ}
    {t r θ φ : ℝ → ℝ} {τ σ : ℝ} {p : StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    (hα : α' ≠ 0) (hf : f (r τ) ≠ 0) (hr0 : r τ ≠ 0) (hcos : Real.cos (θ τ) ≠ 0)
    (ht : DifferentiableAt ℝ t τ) (hr : DifferentiableAt ℝ r τ)
    (hθ : DifferentiableAt ℝ θ τ) (hφ : DifferentiableAt ℝ φ τ)
    (hdt : deriv t τ = -(2 * Real.pi * α' * p (EuclideanSpace.single 0 1) / f (r τ)))
    (hdr : deriv r τ = 2 * Real.pi * α' * f (r τ) * p (EuclideanSpace.single 1 1))
    (hdθ : deriv θ τ = 2 * Real.pi * α' * p (EuclideanSpace.single 2 1) / (r τ) ^ 2)
    (hdφ : deriv φ τ = 2 * Real.pi * α' * p (EuclideanSpace.single 3 1) /
      ((r τ) ^ 2 * (Real.cos (θ τ)) ^ 2)) :
    virasoroDiag f (stringEmbedding t r θ φ k τ σ)
        (deriv (fun s ↦ stringEmbedding t r θ φ k s σ) τ)
        (deriv (fun u ↦ stringEmbedding t r θ φ k τ u) σ) = 0 ↔
      stringHamiltonian α' k f (stringConfig t r θ φ τ) p = 0 := by
  rw [virasoroDiag_stringEmbedding_eq_mul_stringHamiltonian hα hf hr0 hcos ht hr hθ hφ hdt hdr hdθ
    hdφ, mul_eq_zero]
  simp [hα, Real.pi_ne_zero]

/-- Along any Hamiltonian trajectory `γ`, the diagonal Virasoro constraint equals
`4 * π * α' * stringHamiltonian`, hence vanishes iff `stringHamiltonian = 0`. -/
theorem virasoroDiag_stringEmbedding_of_hamiltonianTrajectory {α' k : ℝ} {f : ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))} {τ σ : ℝ}
    (hα : α' ≠ 0)
    (hγ : HasDerivAt γ
      ((strongDualCotangentSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
        (fun z ↦ stringHamiltonian α' k f z.1 z.2) (γ τ)) τ)
    (hfd : DifferentiableAt ℝ f ((γ τ).1 1)) (hf : f ((γ τ).1 1) ≠ 0)
    (hr : (γ τ).1 1 ≠ 0) (hcos : Real.cos ((γ τ).1 2) ≠ 0) :
    (virasoroDiag f
      (stringEmbedding (fun s ↦ (γ s).1 0) (fun s ↦ (γ s).1 1) (fun s ↦ (γ s).1 2)
        (fun s ↦ (γ s).1 3) k τ σ)
      (deriv (fun s ↦ stringEmbedding (fun u ↦ (γ u).1 0) (fun u ↦ (γ u).1 1)
        (fun u ↦ (γ u).1 2) (fun u ↦ (γ u).1 3) k s σ) τ)
      (deriv (fun u ↦ stringEmbedding (fun s ↦ (γ s).1 0) (fun s ↦ (γ s).1 1)
        (fun s ↦ (γ s).1 2) (fun s ↦ (γ s).1 3) k τ u) σ) =
      4 * Real.pi * α' * stringHamiltonian α' k f (γ τ).1 (γ τ).2) ∧
    (virasoroDiag f
      (stringEmbedding (fun s ↦ (γ s).1 0) (fun s ↦ (γ s).1 1) (fun s ↦ (γ s).1 2)
        (fun s ↦ (γ s).1 3) k τ σ)
      (deriv (fun s ↦ stringEmbedding (fun u ↦ (γ u).1 0) (fun u ↦ (γ u).1 1)
        (fun u ↦ (γ u).1 2) (fun u ↦ (γ u).1 3) k s σ) τ)
      (deriv (fun u ↦ stringEmbedding (fun s ↦ (γ s).1 0) (fun s ↦ (γ s).1 1)
        (fun s ↦ (γ s).1 2) (fun s ↦ (γ s).1 3) k τ u) σ) = 0 ↔
      stringHamiltonian α' k f (γ τ).1 (γ τ).2 = 0) := by
  obtain ⟨ht, hr', hθ, hφ, _, _, _, _⟩ := hamiltonEquations_of_hasDerivAt hγ hfd hf hr hcos
  have hcfg : stringConfig (fun s ↦ (γ s).1 0) (fun s ↦ (γ s).1 1) (fun s ↦ (γ s).1 2)
      (fun s ↦ (γ s).1 3) τ = (γ τ).1 := by
    ext i
    fin_cases i <;> simp [stringConfig_apply]
  refine ⟨?_, ?_⟩
  · simpa [hcfg] using virasoroDiag_stringEmbedding_eq_mul_stringHamiltonian hα hf hr hcos
      ht.differentiableAt hr'.differentiableAt hθ.differentiableAt hφ.differentiableAt
      ht.deriv hr'.deriv hθ.deriv hφ.deriv
  · simpa [hcfg] using virasoroDiag_stringEmbedding_eq_zero_iff_stringHamiltonian hα hf hr hcos
      ht.differentiableAt hr'.differentiableAt hθ.differentiableAt hφ.differentiableAt
      ht.deriv hr'.deriv hθ.deriv hφ.deriv

/-- Along a Hamiltonian trajectory `γ` on a preconnected domain `s`, if the diagonal Virasoro
constraint holds at `τ₀ ∈ s`, then `stringHamiltonian = 0` holds everywhere on `s`, with cyclic
constants `P₀ = p_t(τ₀)` and `P₄ = p_φ(τ₀)`. -/
theorem stringHamiltonian_eq_zero_along_trajectory_of_virasoroDiag {α' k : ℝ} {f : ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))} {s : Set ℝ}
    {τ₀ σ : ℝ} (hα : α' ≠ 0) (hs : IsPreconnected s) (hτ₀ : τ₀ ∈ s)
    (hγ : ∀ τ ∈ s, HasDerivAt γ
      ((strongDualCotangentSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
        (fun z ↦ stringHamiltonian α' k f z.1 z.2) (γ τ)) τ)
    (hfd : ∀ τ ∈ s, DifferentiableAt ℝ f ((γ τ).1 1))
    (hf : ∀ τ ∈ s, f ((γ τ).1 1) ≠ 0) (hr : ∀ τ ∈ s, (γ τ).1 1 ≠ 0)
    (hcos : ∀ τ ∈ s, Real.cos ((γ τ).1 2) ≠ 0)
    (hvir : virasoroDiag f
      (stringEmbedding (fun u ↦ (γ u).1 0) (fun u ↦ (γ u).1 1) (fun u ↦ (γ u).1 2)
        (fun u ↦ (γ u).1 3) k τ₀ σ)
      (deriv (fun u ↦ stringEmbedding (fun w ↦ (γ w).1 0) (fun w ↦ (γ w).1 1)
        (fun w ↦ (γ w).1 2) (fun w ↦ (γ w).1 3) k u σ) τ₀)
      (deriv (fun u ↦ stringEmbedding (fun w ↦ (γ w).1 0) (fun w ↦ (γ w).1 1)
        (fun w ↦ (γ w).1 2) (fun w ↦ (γ w).1 3) k τ₀ u) σ) = 0) :
    let P₀ := (γ τ₀).2 (EuclideanSpace.single 0 1)
    let P₄ := (γ τ₀).2 (EuclideanSpace.single 3 1)
    ∀ τ ∈ s,
      stringHamiltonian α' k f (γ τ).1 (γ τ).2 = 0 ∧
      Real.pi * α' * (f ((γ τ).1 1) * ((γ τ).2 (EuclideanSpace.single 1 1)) ^ 2 +
        ((γ τ).2 (EuclideanSpace.single 2 1)) ^ 2 / ((γ τ).1 1) ^ 2 +
        P₄ ^ 2 / (((γ τ).1 1) ^ 2 * (Real.cos ((γ τ).1 2)) ^ 2) -
        P₀ ^ 2 / f ((γ τ).1 1)) +
        1 / (4 * Real.pi * α') * k ^ 2 * ((γ τ).1 1) ^ 2 * (Real.sin ((γ τ).1 2)) ^ 2 = 0 := by
  have hH0 : stringHamiltonian α' k f (γ τ₀).1 (γ τ₀).2 = 0 :=
    (virasoroDiag_stringEmbedding_of_hamiltonianTrajectory hα (hγ τ₀ hτ₀) (hfd τ₀ hτ₀)
      (hf τ₀ hτ₀) (hr τ₀ hτ₀) (hcos τ₀ hτ₀)).2.mp hvir
  intro P₀ P₄ τ hτ
  obtain ⟨hpt, hpφ, hH⟩ := cyclic_momenta_and_energy_const_of_hamiltonianTrajectory hs
    (fun x hx ↦ (hγ x hx).hasDerivWithinAt) hfd hf hr hcos hτ₀ hτ
  have hHz : stringHamiltonian α' k f (γ τ).1 (γ τ).2 = 0 := hH.trans hH0
  refine ⟨hHz, ?_⟩
  simpa only [stringHamiltonian_apply, hpt, hpφ] using hHz

/-! ### 6. Non-Vacuity Witness on the AdS$_5$--Schwarzschild Background -/

/-- Concrete non-vacuity witness: for any `α' ≠ 0`, `k`, `μ > 0`, and `lam ≥ 0`, there exist a
configuration `q` in the exterior AdS$_5$--Schwarzschild region and a non-zero momentum covector `p`
satisfying all regularity hypotheses, Legendre invertibility, and the zero-Hamiltonian Virasoro
constraint `stringHamiltonian = 0`. -/
theorem exists_ads5Schwarzschild_hamiltonian_witness {α' k μ lam : ℝ} (hα : α' ≠ 0)
    (hμ : 0 < μ) (hlam : 0 ≤ lam) :
    ∃ (q : EuclideanSpace ℝ (Fin 4)) (p : StrongDual ℝ (EuclideanSpace ℝ (Fin 4))),
      DifferentiableAt ℝ (ads5MetricFn μ lam) (q 1) ∧
      0 < ads5MetricFn μ lam (q 1) ∧
      0 < q 1 ∧
      Real.cos (q 2) ≠ 0 ∧
      p (EuclideanSpace.single 0 1) ≠ 0 ∧
      p (EuclideanSpace.single 1 1) = 1 ∧
      linearLegendreMap (fun z ↦ stringLagrangian α' k (ads5MetricFn μ lam) z.1 z.2)
        (q, stringVelMap α' (ads5MetricFn μ lam) (q, p)) = (q, p) ∧
      stringHamiltonian α' k (ads5MetricFn μ lam) q p = 0 := by
  let r₀ : ℝ := 2 * Real.sqrt μ
  have hr_pos : 0 < r₀ := by positivity [Real.sqrt_pos.mpr hμ]
  have hr_gt : Real.sqrt μ < r₀ := by
    dsimp [r₀]; linarith [Real.sqrt_pos.mpr hμ]
  have hf_pos : 0 < ads5MetricFn μ lam r₀ := ads5MetricFn_pos_of_gt_sqrt hlam hr_gt
  let q : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, r₀, Real.pi / 4, 0]
  have hq1 : q 1 = r₀ := rfl
  have hq2 : q 2 = Real.pi / 4 := rfl
  have hcos : Real.cos (q 2) ≠ 0 := by
    rw [hq2, Real.cos_pi_div_four]; positivity
  let s : ℝ := (ads5MetricFn μ lam r₀) ^ 2 +
    ads5MetricFn μ lam r₀ * k ^ 2 * r₀ ^ 2 / (8 * Real.pi ^ 2 * α' ^ 2)
  have hs_pos : 0 < s := by
    have h1 : 0 < (ads5MetricFn μ lam r₀) ^ 2 := sq_pos_of_pos hf_pos
    have h2 : 0 ≤ ads5MetricFn μ lam r₀ * k ^ 2 * r₀ ^ 2 / (8 * Real.pi ^ 2 * α' ^ 2) := by
      positivity
    linarith
  let p₀ : ℝ := Real.sqrt s
  have hp₀_pos : 0 < p₀ := Real.sqrt_pos.mpr hs_pos
  have hp₀_sq : p₀ ^ 2 = s := Real.sq_sqrt hs_pos.le
  let p : StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) :=
    p₀ • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 0 +
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 1
  have hp0 : p (EuclideanSpace.single 0 1) = p₀ := by simp [p]
  have hp1 : p (EuclideanSpace.single 1 1) = 1 := by simp [p]
  have hp2 : p (EuclideanSpace.single 2 1) = 0 := by simp [p]
  have hp3 : p (EuclideanSpace.single 3 1) = 0 := by simp [p]
  have hfd : DifferentiableAt ℝ (ads5MetricFn μ lam) (q 1) :=
    (contDiffAt_ads5MetricFn (hq1 ▸ hr_pos.ne')).differentiableAt (by simp)
  refine ⟨q, p, hfd, hq1 ▸ hf_pos, hq1 ▸ hr_pos, hcos, hp0 ▸ hp₀_pos.ne', hp1,
    linearLegendreMap_stringVelMap hα (hq1 ▸ hf_pos.ne') (hq1 ▸ hr_pos.ne') hcos, ?_⟩
  rw [stringHamiltonian_apply, hp0, hp1, hp2, hp3, hq1, hq2, Real.sin_pi_div_four,
    Real.cos_pi_div_four, hp₀_sq]
  dsimp [s]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hf0 : ads5MetricFn μ lam r₀ ≠ 0 := hf_pos.ne'
  have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    norm_num [div_pow]
  rw [hsq2]
  field_simp
  ring

end Papers.arxiv_2507_07690

end
