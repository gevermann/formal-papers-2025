module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Huerta, Pablo Monzón,
   "Detectability via observability in a nonuniform framework: dual relationship with
   controllability and stabilizability", arXiv:2508.09918v1, https://arxiv.org/abs/2508.09918.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09918.Propagator

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Adjoint/Dual Systems, LTV Trajectories, and Controllability/Observability Gramians

Adjoint and dual linear time-varying systems, controlled trajectories, controllability and
observability Gramians, quadratic-form and Loewner order properties, and Gramian duality
(Theorem 3) for `arXiv:2508.09918v1`.

## Main declarations

- `Papers.arxiv_2508_09918.adjointA`, `Papers.arxiv_2508_09918.adjointB`
- `Papers.arxiv_2508_09918.dualA`, `Papers.arxiv_2508_09918.dualB`
- `Papers.arxiv_2508_09918.transitionMatrix_adjoint`
- `Papers.arxiv_2508_09918.transitionMatrix_dual`
- `Papers.arxiv_2508_09918.ctrlTrajectory`
- `Papers.arxiv_2508_09918.ctrlGramian`, `Papers.arxiv_2508_09918.ctrlForwardGramian`
- `Papers.arxiv_2508_09918.obsGramian`, `Papers.arxiv_2508_09918.obsBackwardGramian`
- `Papers.arxiv_2508_09918.theorem_3_gramian_duality`

## Source correspondence

Corresponds to Sections 1, 2.1, and 3.1 of Huerta & Monzón (`arXiv:2508.09918v1`):
- Equation (1.3), Definition 1, and
  Equation (2.4): `ctrlTrajectory`, `ctrlGramian`, `ctrlForwardGramian`,
  `obsGramian`.
- Equations (3.3)–(3.7): `adjointA`, `adjointB`, `dualA`, `dualB`,
  `obsBackwardGramian`, `transitionMatrix_adjoint`, `transitionMatrix_dual`.
- Theorem 3: `theorem_3_gramian_duality`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2508_09918

open Filter MeasureTheory Set intervalIntegral
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Topology

/-! ### 1. Adjoint and Dual Systems and Their Transition Matrices -/

section AdjointDual

/-- Adjoint state matrix `A_a(t) := -A(t)ᵀ` of the system `\dot{x} = A(t) x`. -/
@[expose]
def adjointA {ι : Type*} (A : ℝ → Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  -(A t)ᵀ

/-- Adjoint input matrix `B_a(t) := -C(t)ᵀ` corresponding to output matrix `C(t)`. -/
@[expose]
def adjointB {ι κ : Type*} (C : ℝ → Matrix κ ι ℝ) (t : ℝ) : Matrix ι κ ℝ :=
  -(C t)ᵀ

/-- Dual state matrix `A_d(t) := A(-t)ᵀ` of the system `\dot{x} = A(t) x`. -/
@[expose]
def dualA {ι : Type*} (A : ℝ → Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  (A (-t))ᵀ

/-- Dual input matrix `B_d(t) := C(-t)ᵀ` corresponding to output matrix `C(t)`. -/
@[expose]
def dualB {ι κ : Type*} (C : ℝ → Matrix κ ι ℝ) (t : ℝ) : Matrix ι κ ℝ :=
  (C (-t))ᵀ

@[simp, grind =]
theorem adjointA_apply {ι : Type*} (A : ℝ → Matrix ι ι ℝ) (t : ℝ) :
    adjointA A t = -(A t)ᵀ :=
  rfl

@[simp, grind =]
theorem adjointB_apply {ι κ : Type*} (C : ℝ → Matrix κ ι ℝ) (t : ℝ) :
    adjointB C t = -(C t)ᵀ :=
  rfl

@[simp, grind =]
theorem dualA_apply {ι : Type*} (A : ℝ → Matrix ι ι ℝ) (t : ℝ) :
    dualA A t = (A (-t))ᵀ :=
  rfl

@[simp, grind =]
theorem dualB_apply {ι κ : Type*} (C : ℝ → Matrix κ ι ℝ) (t : ℝ) :
    dualB C t = (C (-t))ᵀ :=
  rfl

/-- Involution law for the adjoint state matrix: `adjointA (adjointA A) t = A t`. -/
theorem adjointA_adjointA {ι : Type*} (A : ℝ → Matrix ι ι ℝ) (t : ℝ) :
    adjointA (adjointA A) t = A t := by
  simp

/-- Involution law for the dual state matrix: `dualA (dualA A) t = A t`. -/
theorem dualA_dualA {ι : Type*} (A : ℝ → Matrix ι ι ℝ) (t : ℝ) :
    dualA (dualA A) t = A t := by
  simp

/-- Local bounded measurability is preserved by `adjointA`. -/
theorem isLocallyBoundedMeasurable_adjointA {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) :
    IsLocallyBoundedMeasurable (adjointA A) :=
  (isLocallyBoundedMeasurable_transpose hA).neg

/-- Local bounded measurability is preserved by `adjointB`. -/
theorem isLocallyBoundedMeasurable_adjointB {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {C : ℝ → Matrix κ ι ℝ}
    (hC : IsLocallyBoundedMeasurable C) :
    IsLocallyBoundedMeasurable (adjointB C) :=
  (isLocallyBoundedMeasurable_transpose hC).neg

/-- Local bounded measurability is preserved by `dualA`. -/
theorem isLocallyBoundedMeasurable_dualA {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) :
    IsLocallyBoundedMeasurable (dualA A) :=
  isLocallyBoundedMeasurable_transpose hA.comp_neg

/-- Local bounded measurability is preserved by `dualB`. -/
theorem isLocallyBoundedMeasurable_dualB {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {C : ℝ → Matrix κ ι ℝ}
    (hC : IsLocallyBoundedMeasurable C) :
    IsLocallyBoundedMeasurable (dualB C) :=
  isLocallyBoundedMeasurable_transpose hC.comp_neg

private noncomputable def entryCLM {ι : Type*} [Fintype ι] (i j : ι) :
    Matrix ι ι ℝ →L[ℝ] ℝ :=
  ({ toFun := fun M ↦ M i j
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : Matrix ι ι ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

/-- Transition matrix identity for the adjoint system (Eq. (3.6) `\label{Psiadjunto}`):
`Ψ_a(t, τ) = Φ_A(τ, t)ᵀ` for all `t, τ ∈ ℝ`. -/
theorem transitionMatrix_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (t τ : ℝ) :
    transitionMatrix (adjointA A) t τ = (transitionMatrix A τ t)ᵀ := by
  have hAa := isLocallyBoundedMeasurable_adjointA hA
  let Y : ℝ → Matrix ι ι ℝ := fun r ↦ (transitionMatrix (adjointA A) r τ)ᵀ
  let Z : ℝ → Matrix ι ι ℝ := fun r ↦ transitionMatrix A r τ
  have hY_entry_ac : ∀ i j : ι, ∀ a b : ℝ,
      AbsolutelyContinuousOnInterval (fun r ↦ Y r i j) a b := fun i j a b ↦
    (entryCLM j i).lipschitzWith.comp_absolutelyContinuousOnInterval
      (absolutelyContinuousOnInterval_transitionMatrix hAa τ a b)
  have hZ_entry_ac : ∀ i j : ι, ∀ a b : ℝ,
      AbsolutelyContinuousOnInterval (fun r ↦ Z r i j) a b := fun i j a b ↦
    (entryCLM i j).lipschitzWith.comp_absolutelyContinuousOnInterval
      (absolutelyContinuousOnInterval_transitionMatrix hA τ a b)
  have hW_entry_ac : ∀ i j : ι, ∀ a b : ℝ,
      AbsolutelyContinuousOnInterval (fun r ↦ (Y r * Z r) i j) a b := by
    intro i j a b
    simp_rw [Matrix.mul_apply]
    have hsum_ac : ∀ s : Finset ι,
        AbsolutelyContinuousOnInterval (fun r ↦ ∑ k ∈ s, Y r i k * Z r k j) a b :=
      Finset.induction
        (by
          simp only [Finset.sum_empty]
          exact (LipschitzWith.const (0 : ℝ)).comp_absolutelyContinuousOnInterval
            (hY_entry_ac i j a b))
        fun k s hk ih ↦ by
          simp_rw [Finset.sum_insert hk]
          exact ((hY_entry_ac i k a b).mul (hZ_entry_ac k j a b)).add ih
    exact hsum_ac Finset.univ
  have hW_entry_diff : ∀ i j : ι, ∀ᵐ r, HasDerivAt (fun s ↦ (Y s * Z s) i j) 0 r := by
    intro i j
    filter_upwards [ae_hasDerivAt_transitionMatrix hAa τ,
      ae_hasDerivAt_transitionMatrix hA τ] with r hrY hrZ
    have hterm : ∀ k ∈ (Finset.univ : Finset ι),
        HasDerivAt (fun s ↦ Y s i k * Z s k j)
          ((adjointA A r * transitionMatrix (adjointA A) r τ) k i * Z r k j +
            Y r i k * (A r * transitionMatrix A r τ) k j) r := fun k _ ↦
      ((entryCLM k i).hasFDerivAt.comp_hasDerivAt r hrY).mul
        ((entryCLM k j).hasFDerivAt.comp_hasDerivAt r hrZ)
    have hsum : HasDerivAt (fun s ↦ (Y s * Z s) i j)
        (∑ k : ι, ((adjointA A r * transitionMatrix (adjointA A) r τ) k i * Z r k j +
          Y r i k * (A r * transitionMatrix A r τ) k j)) r := by
      simpa only [Matrix.mul_apply] using HasDerivAt.fun_sum hterm
    refine hsum.congr_deriv ?_
    simp only [Y, Z, Matrix.transpose_apply, adjointA_apply, Matrix.neg_apply, Matrix.mul_apply,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine neg_add_eq_zero.mpr (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_)
    ring
  have hWt1 : Y t * transitionMatrix A t τ = 1 := by
    ext i j
    let a := min τ t
    let b := max τ t
    have hab : a ≤ b := min_le_max
    have hW_eq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab (integrableOn_zero (μ := volume))).mp
      ⟨hW_entry_ac i j a b, ae_restrict_of_ae (hW_entry_diff i j)⟩
    have hWt := hW_eq t ⟨min_le_right τ t, le_max_right τ t⟩
    have hWτ := hW_eq τ ⟨min_le_left τ t, le_max_left τ t⟩
    simp only [intervalIntegral.integral_zero, add_zero] at hWt hWτ
    have hWτ1 : (Y τ * Z τ) i j = (1 : Matrix ι ι ℝ) i j := by
      simp [Y, Z, transitionMatrix_self hAa τ, transitionMatrix_self hA τ]
    exact hWt.trans (hWτ.symm.trans hWτ1)
  have hYeq : Y t = transitionMatrix A τ t := by
    calc
      Y t = (Y t * transitionMatrix A t τ) * transitionMatrix A τ t := by
            rw [Matrix.mul_assoc, transitionMatrix_mul_symm hA t τ, Matrix.mul_one]
      _ = transitionMatrix A τ t := by rw [hWt1, Matrix.one_mul]
  simpa [Y] using congr_arg Matrix.transpose hYeq

/-- Transition matrix identity for the dual system (Eq. (3.7) `\label{Psidual}`):
`Ψ_d(t, τ) = Φ_A(-τ, -t)ᵀ` for all `t, τ ∈ ℝ`. -/
theorem transitionMatrix_dual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (t τ : ℝ) :
    transitionMatrix (dualA A) t τ = (transitionMatrix A (-τ) (-t))ᵀ := by
  have hAd := isLocallyBoundedMeasurable_dualA hA
  let U : ℝ → Matrix ι ι ℝ := fun r ↦ transitionMatrix (dualA A) (-r) τ
  have hU_cont : Continuous U := (continuous_transitionMatrix_left hAd τ).comp continuous_neg
  have hU_sol : ∀ r : ℝ, U r = 1 + ∫ s in (-τ)..r, adjointA A s * U s := by
    intro r
    dsimp only [U]
    rw [transitionMatrix_eq_one_add_integral hAd (-r) τ]
    congr 1
    have hcomp := intervalIntegral.integral_comp_neg
      (fun u ↦ dualA A u * transitionMatrix (dualA A) u τ) (a := r) (b := -τ)
    rw [neg_neg] at hcomp
    rw [intervalIntegral.integral_symm r (-τ), ← hcomp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [adjointA, dualA]
  have hU_eq : U (-t) = transitionMatrix (adjointA A) (-t) (-τ) :=
    eq_transitionMatrix_of_eq_one_add_integral (isLocallyBoundedMeasurable_adjointA hA)
      ⟨min_le_left (-τ) (-t), le_max_left (-τ) (-t)⟩ hU_cont.continuousOn
      (fun r _ ↦ hU_sol r) (-t) ⟨min_le_right (-τ) (-t), le_max_right (-τ) (-t)⟩
  simpa [U, transitionMatrix_adjoint hA (-t) (-τ)] using hU_eq

@[simp, grind =]
theorem norm_transitionMatrix_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (t τ : ℝ) :
    ‖transitionMatrix (adjointA A) t τ‖ = ‖transitionMatrix A τ t‖ := by
  rw [transitionMatrix_adjoint hA t τ]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose (transitionMatrix A τ t)

@[simp, grind =]
theorem norm_transitionMatrix_dual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (t τ : ℝ) :
    ‖transitionMatrix (dualA A) t τ‖ = ‖transitionMatrix A (-τ) (-t)‖ := by
  rw [transitionMatrix_dual hA t τ]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose (transitionMatrix A (-τ) (-t))

end AdjointDual

/-! ### 2. Controlled LTV Trajectories and Controllability/Observability Gramians -/

section Gramians

/-- State trajectory `x(t, t₀, x₀, u)` of `\dot{x} = A(t) x + B(t) u` (Definition 1, system
(2.1)). -/
@[expose]
noncomputable def ctrlTrajectory {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) (u : ℝ → EuclideanSpace ℝ κ) (t : ℝ) :
    EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm
    (transitionMatrix A t t₀ *ᵥ x₀ +
      transitionMatrix A t t₀ *ᵥ
        ∫ s in t₀..t, transitionMatrix A t₀ s *ᵥ (B s *ᵥ u s))

/-- Definitional unfolding of `ctrlTrajectory`. -/
theorem ctrlTrajectory_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) (u : ℝ → EuclideanSpace ℝ κ) (t : ℝ) :
    ctrlTrajectory A B t₀ x₀ u t =
      (EuclideanSpace.equiv ι ℝ).symm
        (transitionMatrix A t t₀ *ᵥ x₀ +
          transitionMatrix A t t₀ *ᵥ
            ∫ s in t₀..t, transitionMatrix A t₀ s *ᵥ (B s *ᵥ u s)) :=
  rfl

@[simp, grind =]
theorem ctrlTrajectory_self {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A)
    (B : ℝ → Matrix ι κ ℝ) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ ι)
    (u : ℝ → EuclideanSpace ℝ κ) :
    ctrlTrajectory A B t₀ x₀ u t₀ = x₀ := by
  simp [ctrlTrajectory_def, transitionMatrix_self hA t₀]

/-- Controllability Gramian (forward-backward form, Definition 1):
`W(a, b) = ∫_a^b Φ_A(a, s) B(s) B(s)ᵀ Φ_A(a, s)ᵀ ds`. -/
@[expose]
noncomputable def ctrlGramian {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (a b : ℝ) : Matrix ι ι ℝ :=
  ∫ s in a..b,
    transitionMatrix A a s * B s * (B s)ᵀ * (transitionMatrix A a s)ᵀ

/-- Forward-terminal controllability Gramian (Eq. (2.4) `\label{definicionK}`):
`K(a, b) = Φ_A(b, a) W(a, b) Φ_A(b, a)ᵀ`. -/
@[expose]
noncomputable def ctrlForwardGramian {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (a b : ℝ) : Matrix ι ι ℝ :=
  transitionMatrix A b a * ctrlGramian A B a b * (transitionMatrix A b a)ᵀ

/-- Observability Gramian (Eq. (1.3) `\label{gramianobservability}`):
`M(a, b) = ∫_a^b Φ_A(s, a)ᵀ C(s)ᵀ C(s) Φ_A(s, a) ds`. -/
@[expose]
noncomputable def obsGramian {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (a b : ℝ) : Matrix ι ι ℝ :=
  ∫ s in a..b,
    (transitionMatrix A s a)ᵀ * (C s)ᵀ * C s * transitionMatrix A s a

/-- Forward-terminal observability Gramian (Eq. (3.3) `\label{UC02N}`):
`N(a, b) = Φ_A(a, b)ᵀ M(a, b) Φ_A(a, b)`. -/
@[expose]
noncomputable def obsBackwardGramian {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (a b : ℝ) : Matrix ι ι ℝ :=
  (transitionMatrix A a b)ᵀ * obsGramian A C a b * transitionMatrix A a b

/-- Definitional unfolding of `ctrlGramian`. -/
theorem ctrlGramian_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (a b : ℝ) :
    ctrlGramian A B a b =
      ∫ s in a..b,
        transitionMatrix A a s * B s * (B s)ᵀ * (transitionMatrix A a s)ᵀ :=
  rfl

/-- Definitional unfolding of `ctrlForwardGramian`. -/
theorem ctrlForwardGramian_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (a b : ℝ) :
    ctrlForwardGramian A B a b =
      transitionMatrix A b a * ctrlGramian A B a b * (transitionMatrix A b a)ᵀ :=
  rfl

/-- Definitional unfolding of `obsGramian`. -/
theorem obsGramian_def {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (a b : ℝ) :
    obsGramian A C a b =
      ∫ s in a..b,
        (transitionMatrix A s a)ᵀ * (C s)ᵀ * C s * transitionMatrix A s a :=
  rfl

/-- Definitional unfolding of `obsBackwardGramian`. -/
theorem obsBackwardGramian_def {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (a b : ℝ) :
    obsBackwardGramian A C a b =
      (transitionMatrix A a b)ᵀ * obsGramian A C a b * transitionMatrix A a b :=
  rfl

private noncomputable def quadFormCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  ({ toFun := fun M ↦ inner ℝ x (M.toEuclideanLin x)
     map_add' := fun M N ↦ by rw [map_add, LinearMap.add_apply, inner_add_right]
     map_smul' := fun c M ↦ by
       rw [map_smul, LinearMap.smul_apply, real_inner_smul_right, RingHom.id_apply, smul_eq_mul] } :
    Matrix ι ι ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma inner_toEuclideanLin_intervalIntegral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → Matrix ι ι ℝ} {a b : ℝ} (x : EuclideanSpace ℝ ι)
    (hf : IntervalIntegrable f volume a b) :
    inner ℝ x ((∫ s in a..b, f s).toEuclideanLin x) =
      ∫ s in a..b, inner ℝ x ((f s).toEuclideanLin x) := by
  simpa only [quadFormCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk] using ((quadFormCLM x).intervalIntegral_comp_comm hf).symm

/-- Local bounded measurability of the controllability Gramian integrand. -/
theorem isLocallyBoundedMeasurable_ctrlIntegrand {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B) (a : ℝ) :
    IsLocallyBoundedMeasurable
      (fun s ↦ transitionMatrix A a s * B s * (B s)ᵀ * (transitionMatrix A a s)ᵀ) :=
  isLocallyBoundedMeasurable_mul
    (isLocallyBoundedMeasurable_mul
      (isLocallyBoundedMeasurable_mul
        (isLocallyBoundedMeasurable_transitionMatrix_right hA a) hB)
      (isLocallyBoundedMeasurable_transpose hB))
    (isLocallyBoundedMeasurable_transpose (A := fun s ↦ transitionMatrix A a s)
      (isLocallyBoundedMeasurable_transitionMatrix_right hA a))

/-- Local bounded measurability of the observability Gramian integrand. -/
theorem isLocallyBoundedMeasurable_obsIntegrand {ι μ : Type*} [Fintype ι] [Fintype μ]
    [DecidableEq ι] {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C) (a : ℝ) :
    IsLocallyBoundedMeasurable
      (fun s ↦ (transitionMatrix A s a)ᵀ * (C s)ᵀ * C s * transitionMatrix A s a) := by
  classical
  exact isLocallyBoundedMeasurable_mul
    (isLocallyBoundedMeasurable_mul
      (isLocallyBoundedMeasurable_mul
        (isLocallyBoundedMeasurable_transpose (A := fun s ↦ transitionMatrix A s a)
          (isLocallyBoundedMeasurable_transitionMatrix_left hA a))
        (isLocallyBoundedMeasurable_transpose hC))
      hC)
    (isLocallyBoundedMeasurable_transitionMatrix_left hA a)

/-- Forward-terminal controllability Gramian as a single integral:
`K(a, b) = ∫_a^b Φ_A(b, s) B(s) B(s)ᵀ Φ_A(b, s)ᵀ ds`. -/
theorem ctrlForwardGramian_eq_integral {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B) (a b : ℝ) :
    ctrlForwardGramian A B a b =
      ∫ s in a..b, transitionMatrix A b s * B s * (B s)ᵀ * (transitionMatrix A b s)ᵀ := by
  rw [ctrlForwardGramian_def, ctrlGramian_def]
  have hint : IntervalIntegrable
      (fun s ↦ transitionMatrix A a s * B s * (B s)ᵀ * (transitionMatrix A a s)ᵀ) volume a b :=
    (isLocallyBoundedMeasurable_ctrlIntegrand hA hB a).intervalIntegrable a b
  rw [const_mul_intervalIntegral (transitionMatrix A b a) hint,
    intervalIntegral_mul_const (transitionMatrix A b a)ᵀ
      ((isLocallyBoundedMeasurable_mul (isLocallyBoundedMeasurable_const (transitionMatrix A b a))
        (isLocallyBoundedMeasurable_ctrlIntegrand hA hB a)).intervalIntegrable a b)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  calc
    transitionMatrix A b a *
        (transitionMatrix A a s * B s * (B s)ᵀ * (transitionMatrix A a s)ᵀ) *
        (transitionMatrix A b a)ᵀ
        = (transitionMatrix A b a * transitionMatrix A a s) * B s * (B s)ᵀ *
            (transitionMatrix A b a * transitionMatrix A a s)ᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = transitionMatrix A b s * B s * (B s)ᵀ * (transitionMatrix A b s)ᵀ := by
          rw [transitionMatrix_mul hA b a s]

/-- Forward-terminal observability Gramian as a single integral:
`N(a, b) = ∫_a^b Φ_A(s, b)ᵀ C(s)ᵀ C(s) Φ_A(s, b) ds`. -/
theorem obsBackwardGramian_eq_integral {ι μ : Type*} [Fintype ι] [Fintype μ]
    [DecidableEq ι] {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C) (a b : ℝ) :
    obsBackwardGramian A C a b =
      ∫ s in a..b, (transitionMatrix A s b)ᵀ * (C s)ᵀ * C s * transitionMatrix A s b := by
  classical
  rw [obsBackwardGramian_def, obsGramian_def]
  have hint : IntervalIntegrable
      (fun s ↦ (transitionMatrix A s a)ᵀ * (C s)ᵀ * C s * transitionMatrix A s a) volume a b :=
    (isLocallyBoundedMeasurable_obsIntegrand hA hC a).intervalIntegrable a b
  rw [const_mul_intervalIntegral (transitionMatrix A a b)ᵀ hint,
    intervalIntegral_mul_const (transitionMatrix A a b)
      ((isLocallyBoundedMeasurable_mul (isLocallyBoundedMeasurable_const (transitionMatrix A a b)ᵀ)
        (isLocallyBoundedMeasurable_obsIntegrand hA hC a)).intervalIntegrable a b)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  calc
    (transitionMatrix A a b)ᵀ *
        ((transitionMatrix A s a)ᵀ * (C s)ᵀ * C s * transitionMatrix A s a) *
        transitionMatrix A a b
        = (transitionMatrix A s a * transitionMatrix A a b)ᵀ * (C s)ᵀ * C s *
            (transitionMatrix A s a * transitionMatrix A a b) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (transitionMatrix A s b)ᵀ * (C s)ᵀ * C s * transitionMatrix A s b := by
          rw [transitionMatrix_mul hA s a b]

/-- Interval additivity of `ctrlGramian`:
`W(a, c) = W(a, b) + Φ_A(a, b) W(b, c) Φ_A(a, b)ᵀ` for all `a, b, c ∈ ℝ`. -/
theorem ctrlGramian_add {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B) (a b c : ℝ) :
    ctrlGramian A B a c =
      ctrlGramian A B a b +
        transitionMatrix A a b * ctrlGramian A B b c * (transitionMatrix A a b)ᵀ := by
  have hint1 := (isLocallyBoundedMeasurable_ctrlIntegrand hA hB a).intervalIntegrable a b
  have hint2 := (isLocallyBoundedMeasurable_ctrlIntegrand hA hB a).intervalIntegrable b c
  rw [ctrlGramian_def, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  congr 1
  have hint_bc := (isLocallyBoundedMeasurable_ctrlIntegrand hA hB b).intervalIntegrable b c
  rw [ctrlGramian_def, const_mul_intervalIntegral (transitionMatrix A a b) hint_bc,
    intervalIntegral_mul_const (transitionMatrix A a b)ᵀ
      ((isLocallyBoundedMeasurable_mul (isLocallyBoundedMeasurable_const (transitionMatrix A a b))
        (isLocallyBoundedMeasurable_ctrlIntegrand hA hB b)).intervalIntegrable b c)]
  symm
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  calc
    transitionMatrix A a b *
        (transitionMatrix A b s * B s * (B s)ᵀ * (transitionMatrix A b s)ᵀ) *
        (transitionMatrix A a b)ᵀ
        = (transitionMatrix A a b * transitionMatrix A b s) * B s * (B s)ᵀ *
            (transitionMatrix A a b * transitionMatrix A b s)ᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = transitionMatrix A a s * B s * (B s)ᵀ * (transitionMatrix A a s)ᵀ := by
          rw [transitionMatrix_mul hA a b s]

/-- Interval additivity of `obsGramian`:
`M(a, c) = M(a, b) + Φ_A(b, a)ᵀ M(b, c) Φ_A(b, a)` for all `a, b, c ∈ ℝ`. -/
theorem obsGramian_add {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C) (a b c : ℝ) :
    obsGramian A C a c =
      obsGramian A C a b +
        (transitionMatrix A b a)ᵀ * obsGramian A C b c * transitionMatrix A b a := by
  classical
  have hint1 := (isLocallyBoundedMeasurable_obsIntegrand hA hC a).intervalIntegrable a b
  have hint2 := (isLocallyBoundedMeasurable_obsIntegrand hA hC a).intervalIntegrable b c
  rw [obsGramian_def, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  congr 1
  have hint_bc := (isLocallyBoundedMeasurable_obsIntegrand hA hC b).intervalIntegrable b c
  rw [obsGramian_def, const_mul_intervalIntegral (transitionMatrix A b a)ᵀ hint_bc,
    intervalIntegral_mul_const (transitionMatrix A b a)
      ((isLocallyBoundedMeasurable_mul (isLocallyBoundedMeasurable_const (transitionMatrix A b a)ᵀ)
        (isLocallyBoundedMeasurable_obsIntegrand hA hC b)).intervalIntegrable b c)]
  symm
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  calc
    (transitionMatrix A b a)ᵀ *
        ((transitionMatrix A s b)ᵀ * (C s)ᵀ * C s * transitionMatrix A s b) *
        transitionMatrix A b a
        = (transitionMatrix A s b * transitionMatrix A b a)ᵀ * (C s)ᵀ * C s *
            (transitionMatrix A s b * transitionMatrix A b a) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (transitionMatrix A s a)ᵀ * (C s)ᵀ * C s * transitionMatrix A s a := by
          rw [transitionMatrix_mul hA s b a]

/-- Base-point change identity for the controllability Gramian:
`Φ_A(t₀, a) W(a, b) Φ_A(t₀, a)ᵀ = Φ_A(t₀, b) K(a, b) Φ_A(t₀, b)ᵀ`. -/
theorem ctrlGramian_left_congruence {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A)
    (B : ℝ → Matrix ι κ ℝ) (t₀ a b : ℝ) :
    transitionMatrix A t₀ a * ctrlGramian A B a b * (transitionMatrix A t₀ a)ᵀ =
      transitionMatrix A t₀ b * ctrlForwardGramian A B a b * (transitionMatrix A t₀ b)ᵀ := by
  rw [ctrlForwardGramian_def]
  calc
    transitionMatrix A t₀ a * ctrlGramian A B a b * (transitionMatrix A t₀ a)ᵀ
        = (transitionMatrix A t₀ b * transitionMatrix A b a) * ctrlGramian A B a b *
            (transitionMatrix A t₀ b * transitionMatrix A b a)ᵀ := by
          rw [transitionMatrix_mul hA t₀ b a]
    _ = transitionMatrix A t₀ b *
          (transitionMatrix A b a * ctrlGramian A B a b * (transitionMatrix A b a)ᵀ) *
          (transitionMatrix A t₀ b)ᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- Quadratic-form formula for the controllability Gramian:
`⟪x, W(a, b) x⟫ = ∫_a^b ‖B(s)ᵀ Φ_A(a, s)ᵀ x‖² ds`. -/
theorem inner_toEuclideanLin_ctrlGramian {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (a b : ℝ) (x : EuclideanSpace ℝ ι) :
    inner ℝ x ((ctrlGramian A B a b).toEuclideanLin x) =
      ∫ s in a..b, ‖(EuclideanSpace.equiv κ ℝ).symm
        ((B s)ᵀ *ᵥ (transitionMatrix A a s)ᵀ *ᵥ x)‖ ^ 2 := by
  have hint := (isLocallyBoundedMeasurable_ctrlIntegrand hA hB a).intervalIntegrable a b
  rw [ctrlGramian_def, inner_toEuclideanLin_intervalIntegral x hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  let M : Matrix ι κ ℝ := transitionMatrix A a s * B s
  have hM : transitionMatrix A a s * B s * (B s)ᵀ * (transitionMatrix A a s)ᵀ =
      Mᵀᴴ * (1 : Matrix κ κ ℝ) * Mᵀ := by
    simp only [M, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      Matrix.transpose_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hvec : (B s)ᵀ *ᵥ (transitionMatrix A a s)ᵀ *ᵥ x.ofLp = Mᵀ *ᵥ x.ofLp := by
    simp only [M, Matrix.transpose_mul, Matrix.mulVec_mulVec]
  rw [hM, hvec, ← real_inner_self_eq_norm_sq,
    ← Mᵀ.inner_toEuclideanLin_toEuclideanLin (1 : Matrix κ κ ℝ) x]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  rfl

/-- Quadratic-form formula for the observability Gramian:
`⟪x, M(a, b) x⟫ = ∫_a^b ‖C(s) Φ_A(s, a) x‖² ds`. -/
theorem inner_toEuclideanLin_obsGramian {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C)
    (a b : ℝ) (x : EuclideanSpace ℝ ι) :
    inner ℝ x ((obsGramian A C a b).toEuclideanLin x) =
      ∫ s in a..b, ‖(EuclideanSpace.equiv μ ℝ).symm
        (C s *ᵥ transitionMatrix A s a *ᵥ x)‖ ^ 2 := by
  classical
  have hint := (isLocallyBoundedMeasurable_obsIntegrand hA hC a).intervalIntegrable a b
  rw [obsGramian_def, inner_toEuclideanLin_intervalIntegral x hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  let M : Matrix μ ι ℝ := C s * transitionMatrix A s a
  have hM : (transitionMatrix A s a)ᵀ * (C s)ᵀ * C s * transitionMatrix A s a =
      Mᴴ * (1 : Matrix μ μ ℝ) * M := by
    simp only [M, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.one_mul, Matrix.mul_assoc]
  have hvec : C s *ᵥ transitionMatrix A s a *ᵥ x.ofLp = M *ᵥ x.ofLp := by
    simp only [M, Matrix.mulVec_mulVec]
  rw [hM, hvec, ← real_inner_self_eq_norm_sq,
    ← M.inner_toEuclideanLin_toEuclideanLin (1 : Matrix μ μ ℝ) x]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  rfl

private lemma posSemidef_of_eq_integral_transpose_mul_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {f : ℝ → Matrix κ ι ℝ}
    (hf : IsLocallyBoundedMeasurable f) {a b : ℝ} (hab : a ≤ b) :
    (∫ s in a..b, (f s)ᵀ * f s).PosSemidef := by
  classical
  have hint : IntervalIntegrable (fun s ↦ (f s)ᵀ * f s) volume a b :=
    (isLocallyBoundedMeasurable_mul (isLocallyBoundedMeasurable_transpose hf) hf).intervalIntegrable
      a b
  have hsymm : (∫ s in a..b, (f s)ᵀ * f s).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      transpose_intervalIntegral hint]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [Matrix.transpose_mul]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun v ↦ ?_⟩
  let x : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm v
  have hx : star v ⬝ᵥ ((∫ s in a..b, (f s)ᵀ * f s) *ᵥ v) =
      inner ℝ x ((∫ s in a..b, (f s)ᵀ * f s).toEuclideanLin x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [hx, inner_toEuclideanLin_intervalIntegral x hint]
  refine intervalIntegral.integral_nonneg hab fun s _ ↦ ?_
  have hsq : inner ℝ x (((f s)ᵀ * f s).toEuclideanLin x) = ‖(f s).toEuclideanLin x‖ ^ 2 := by
    have hm : (f s)ᵀ * f s = (f s)ᴴ * (1 : Matrix κ κ ℝ) * f s := by
      simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hm, ← real_inner_self_eq_norm_sq,
      ← (f s).inner_toEuclideanLin_toEuclideanLin (1 : Matrix κ κ ℝ) x]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  rw [hsq]
  exact sq_nonneg _

/-- Positive semidefiniteness of `ctrlGramian A B a b` for `a ≤ b`. -/
theorem posSemidef_ctrlGramian {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {a b : ℝ} (hab : a ≤ b) :
    (ctrlGramian A B a b).PosSemidef := by
  have heq : ctrlGramian A B a b =
      ∫ s in a..b,
        ((B s)ᵀ * (transitionMatrix A a s)ᵀ)ᵀ * ((B s)ᵀ * (transitionMatrix A a s)ᵀ) := by
    rw [ctrlGramian_def]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [heq]
  exact posSemidef_of_eq_integral_transpose_mul_self
    (isLocallyBoundedMeasurable_mul (isLocallyBoundedMeasurable_transpose hB)
      (isLocallyBoundedMeasurable_transpose (A := fun s ↦ transitionMatrix A a s)
        (isLocallyBoundedMeasurable_transitionMatrix_right hA a))) hab

/-- Positive semidefiniteness of `ctrlForwardGramian A B a b` for `a ≤ b`. -/
theorem posSemidef_ctrlForwardGramian {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {a b : ℝ} (hab : a ≤ b) :
    (ctrlForwardGramian A B a b).PosSemidef := by
  rw [ctrlForwardGramian_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    (posSemidef_ctrlGramian hA hB hab).mul_mul_conjTranspose_same (transitionMatrix A b a)

/-- Positive semidefiniteness of `obsGramian A C a b` for `a ≤ b`. -/
theorem posSemidef_obsGramian {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C)
    {a b : ℝ} (hab : a ≤ b) :
    (obsGramian A C a b).PosSemidef := by
  classical
  have heq : obsGramian A C a b =
      ∫ s in a..b, (C s * transitionMatrix A s a)ᵀ * (C s * transitionMatrix A s a) := by
    rw [obsGramian_def]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [heq]
  exact posSemidef_of_eq_integral_transpose_mul_self
    (isLocallyBoundedMeasurable_mul hC
      (isLocallyBoundedMeasurable_transitionMatrix_left hA a)) hab

/-- Positive semidefiniteness of `obsBackwardGramian A C a b` for `a ≤ b`. -/
theorem posSemidef_obsBackwardGramian {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C)
    {a b : ℝ} (hab : a ≤ b) :
    (obsBackwardGramian A C a b).PosSemidef := by
  rw [obsBackwardGramian_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    (posSemidef_obsGramian hA hC hab).conjTranspose_mul_mul_same (transitionMatrix A a b)

/-- Loewner monotonicity of `ctrlGramian` in the right endpoint: for `b ≤ c`,
`ctrlGramian A B a b ≤ ctrlGramian A B a c`. -/
theorem ctrlGramian_mono_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {a b c : ℝ} (hbc : b ≤ c) :
    ctrlGramian A B a b ≤ ctrlGramian A B a c := by
  rw [Matrix.le_iff, ctrlGramian_add hA hB a b c, add_sub_cancel_left]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    (posSemidef_ctrlGramian hA hB hbc).mul_mul_conjTranspose_same (transitionMatrix A a b)

/-- Loewner monotonicity of `obsGramian` in the right endpoint: for `b ≤ c`,
`obsGramian A C a b ≤ obsGramian A C a c`. -/
theorem obsGramian_mono_right {ι μ : Type*} [Fintype ι] [Fintype μ]
    [DecidableEq ι] {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C)
    {a b c : ℝ} (hbc : b ≤ c) :
    obsGramian A C a b ≤ obsGramian A C a c := by
  rw [Matrix.le_iff, obsGramian_add hA hC a b c, add_sub_cancel_left]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    (posSemidef_obsGramian hA hC hbc).conjTranspose_mul_mul_same (transitionMatrix A b a)

/-- Loewner congruence monotonicity for `P * Q * Pᵀ`:
if `Q₁ ≤ Q₂` then `P * Q₁ * Pᵀ ≤ P * Q₂ * Pᵀ`. -/
theorem loewner_mul_transpose_mono {ι κ : Type*} [Fintype ι] [Finite κ]
    {Q₁ Q₂ : Matrix ι ι ℝ} (hQ : Q₁ ≤ Q₂) (P : Matrix κ ι ℝ) :
    P * Q₁ * Pᵀ ≤ P * Q₂ * Pᵀ := by
  classical
  have := Fintype.ofFinite κ
  rw [Matrix.le_iff] at hQ ⊢
  have hdiff : P * Q₂ * Pᵀ - P * Q₁ * Pᵀ = P * (Q₂ - Q₁) * Pᴴ := by
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  exact hQ.mul_mul_conjTranspose_same P

/-- Loewner congruence monotonicity for `Pᵀ * Q * P`:
if `Q₁ ≤ Q₂` then `Pᵀ * Q₁ * P ≤ Pᵀ * Q₂ * P`. -/
theorem loewner_transpose_mul_mono {ι κ : Type*} [Fintype ι] [Finite κ]
    {Q₁ Q₂ : Matrix ι ι ℝ} (hQ : Q₁ ≤ Q₂) (P : Matrix ι κ ℝ) :
    Pᵀ * Q₁ * P ≤ Pᵀ * Q₂ * P := by
  classical
  have := Fintype.ofFinite κ
  rw [Matrix.le_iff] at hQ ⊢
  have hdiff : Pᵀ * Q₂ * P - Pᵀ * Q₁ * P = Pᴴ * (Q₂ - Q₁) * P := by
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  exact hQ.conjTranspose_mul_mul_same P

/-- Loewner inequality relating `ctrlGramian A B b c` and `ctrlGramian A B a c` for `a ≤ b`:
`ctrlGramian A B b c ≤ Φ_A(b, a) * ctrlGramian A B a c * Φ_A(b, a)ᵀ`. -/
theorem ctrlGramian_le_congruence {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {a b c : ℝ} (hab : a ≤ b) :
    ctrlGramian A B b c ≤
      transitionMatrix A b a * ctrlGramian A B a c * (transitionMatrix A b a)ᵀ := by
  have hcong : transitionMatrix A b a * ctrlGramian A B a c * (transitionMatrix A b a)ᵀ =
      transitionMatrix A b a * ctrlGramian A B a b * (transitionMatrix A b a)ᵀ +
        ctrlGramian A B b c := by
    rw [ctrlGramian_add hA hB a b c, Matrix.mul_add, Matrix.add_mul]
    have hid1 : transitionMatrix A b a *
        (transitionMatrix A a b * ctrlGramian A B b c * (transitionMatrix A a b)ᵀ) *
        (transitionMatrix A b a)ᵀ = ctrlGramian A B b c := by
      calc
        transitionMatrix A b a *
            (transitionMatrix A a b * ctrlGramian A B b c * (transitionMatrix A a b)ᵀ) *
            (transitionMatrix A b a)ᵀ
            = (transitionMatrix A b a * transitionMatrix A a b) * ctrlGramian A B b c *
                (transitionMatrix A b a * transitionMatrix A a b)ᵀ := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = ctrlGramian A B b c := by
              rw [transitionMatrix_mul_symm hA b a, Matrix.transpose_one, Matrix.one_mul,
                Matrix.mul_one]
    rw [hid1]
  rw [Matrix.le_iff, hcong, add_sub_cancel_right]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    (posSemidef_ctrlGramian hA hB hab).mul_mul_conjTranspose_same (transitionMatrix A b a)

/-- Theorem 3:
The observability Gramians `M(t, t + σ)` and `N(t, t + σ)` of `(A, C)` equal the
controllability Gramians of the adjoint system `(A_a, B_a) = (-Aᵀ, -Cᵀ)` and the
time-reversed controllability Gramians of the dual system `(A_d, B_d) = (A(-·)ᵀ, C(-·)ᵀ)`:
`M(t, t + σ) = W_a(t, t + σ) = K_d(-t - σ, -t)` and
`N(t, t + σ) = K_a(t, t + σ) = W_d(-t - σ, -t)`. -/
theorem theorem_3_gramian_duality {ι μ : Type*} [Fintype ι] [Fintype μ]
    [DecidableEq ι] {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C) (t σ : ℝ) :
    (obsGramian A C t (t + σ) = ctrlGramian (adjointA A) (adjointB C) t (t + σ) ∧
      obsGramian A C t (t + σ) = ctrlForwardGramian (dualA A) (dualB C) (-t - σ) (-t)) ∧
    (obsBackwardGramian A C t (t + σ) = ctrlForwardGramian (adjointA A) (adjointB C) t (t + σ) ∧
      obsBackwardGramian A C t (t + σ) = ctrlGramian (dualA A) (dualB C) (-t - σ) (-t)) := by
  classical
  have hMa : obsGramian A C t (t + σ) = ctrlGramian (adjointA A) (adjointB C) t (t + σ) := by
    rw [obsGramian_def, ctrlGramian_def]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [transitionMatrix_adjoint hA t s, adjointB_apply, Matrix.transpose_neg]
    simp only [Matrix.transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_assoc]
  have hNa : obsBackwardGramian A C t (t + σ) =
      ctrlForwardGramian (adjointA A) (adjointB C) t (t + σ) := by
    rw [obsBackwardGramian_def, ctrlForwardGramian_def, ← hMa,
      transitionMatrix_adjoint hA (t + σ) t, Matrix.transpose_transpose]
  have hNd : obsBackwardGramian A C t (t + σ) =
      ctrlGramian (dualA A) (dualB C) (-t - σ) (-t) := by
    rw [obsBackwardGramian_eq_integral hA hC t (t + σ), ctrlGramian_def]
    have hcomp := intervalIntegral.integral_comp_neg
      (fun r ↦ transitionMatrix (dualA A) (-t - σ) r * dualB C r * (dualB C r)ᵀ *
        (transitionMatrix (dualA A) (-t - σ) r)ᵀ) (a := t) (b := t + σ)
    have hneg_l : -(t + σ) = -t - σ := by ring
    rw [hneg_l] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hneg : -(-t - σ) = t + σ := by ring
    rw [transitionMatrix_dual hA (-t - σ) (-s), dualB_apply]
    simp only [neg_neg, hneg, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hMd : obsGramian A C t (t + σ) =
      ctrlForwardGramian (dualA A) (dualB C) (-t - σ) (-t) := by
    rw [ctrlForwardGramian_def, ← hNd, obsBackwardGramian_def,
      transitionMatrix_dual hA (-t) (-t - σ), neg_neg, show -(-t - σ) = t + σ by ring,
      Matrix.transpose_transpose]
    calc
      obsGramian A C t (t + σ)
          = (transitionMatrix A t (t + σ) * transitionMatrix A (t + σ) t)ᵀ *
              obsGramian A C t (t + σ) *
              (transitionMatrix A t (t + σ) * transitionMatrix A (t + σ) t) := by
            rw [transitionMatrix_mul_symm hA t (t + σ), Matrix.transpose_one, Matrix.one_mul,
              Matrix.mul_one]
      _ = (transitionMatrix A (t + σ) t)ᵀ *
            ((transitionMatrix A t (t + σ))ᵀ * obsGramian A C t (t + σ) *
              transitionMatrix A t (t + σ)) *
            transitionMatrix A (t + σ) t := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  exact ⟨⟨hMa, hMd⟩, ⟨hNa, hNd⟩⟩

end Gramians

end Papers.arxiv_2508_09918
