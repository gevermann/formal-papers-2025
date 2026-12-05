module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debraj Banerjee, Kunal Narayan Chaudhury,
   "On the Schur Stability of Some Image Reconstruction Operators", arXiv:2509.06715v1,
   https://arxiv.org/abs/2509.06715v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2509_06715.Defs

import PaperLib.LinearAlgebra.Charpoly.FaddeevLeVerrier
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Analyticity of Parametric Operators and Perturbation Helpers for `arXiv:2509.06715`

This module formalizes Proposition 3.1 (`prop:analyticPR`) from Banerjee and Chaudhury
(`arXiv:2509.06715`, Section 3.1), proving complex analyticity (`AnalyticOnNhd ℂ` and
`AnalyticAt ℂ`) and derivative formulas at the origin for `opPC` and `opRC`, together with
matrix-calculus, simple-eigenvalue adjugate, and dominant-root persistence theorems needed for
eigenvalue perturbation.
-/

namespace Papers.arxiv_2509_06715

open Matrix Complex Filter Topology Polynomial
open scoped ContDiff

public section

section MatrixCalculus

/-- A curve into complex matrices has derivative `f'` at `z₀` iff each entry does. -/
theorem hasDerivAt_matrix_iff_pi {ι : Type*} [Finite ι] {f : ℂ → Matrix ι ι ℂ}
    {f' : Matrix ι ι ℂ} {z₀ : ℂ} :
    HasDerivAt f f' z₀ ↔ ∀ i j, HasDerivAt (fun z ↦ f z i j) (f' i j) z₀ := by
  have _ := Fintype.ofFinite ι
  exact (hasDerivAt_pi (E' := fun _ : ι ↦ (ι → ℂ)) (φ := fun z i j ↦ f z i j)
    (φ' := fun i j ↦ f' i j) (x := z₀)).trans <| forall_congr' fun i ↦
    hasDerivAt_pi (E' := fun _ : ι ↦ ℂ) (φ := fun z j ↦ f z i j) (φ' := fun j ↦ f' i j)

/-- A curve into complex matrices is complex differentiable at `z₀` iff each entry is. -/
theorem differentiableAt_matrix_iff_pi {ι : Type*} [Finite ι]
    {f : ℂ → Matrix ι ι ℂ} {z₀ : ℂ} :
    DifferentiableAt ℂ f z₀ ↔ ∀ i j, DifferentiableAt ℂ (fun z ↦ f z i j) z₀ := by
  have _ := Fintype.ofFinite ι
  exact (differentiableAt_pi (F' := fun _ : ι ↦ (ι → ℂ))
    (Φ := fun z i j ↦ f z i j) (x := z₀)).trans <| forall_congr' fun i ↦
    differentiableAt_pi (F' := fun _ : ι ↦ ℂ) (Φ := fun z j ↦ f z i j)

/-- The matrix determinant on `ι → ι → ℂ` is `ContDiff ℂ ⊤`. -/
theorem contDiff_det_pi {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ContDiff ℂ ⊤ (fun A : ι → ι → ℂ ↦ (Matrix.of A).det) := by
  have hentry : ∀ i j : ι, ContDiff ℂ ⊤ (fun A : ι → ι → ℂ ↦ A i j) := fun i j ↦
    (contDiff_apply (𝕜 := ℂ) (F' := fun _ ↦ ℂ) j).comp
      (contDiff_apply (𝕜 := ℂ) (F' := fun _ ↦ ι → ℂ) i)
  have hprod : ∀ σ : Equiv.Perm ι, ContDiff ℂ ⊤ (fun A : ι → ι → ℂ ↦ ∏ i : ι, A (σ i) i) := by
    intro σ
    suffices ∀ s : Finset ι, ContDiff ℂ ⊤ (fun A : ι → ι → ℂ ↦ ∏ i ∈ s, A (σ i) i) from
      this Finset.univ
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℂ ⊤ (fun _ : ι → ι → ℂ ↦ (1 : ℂ)))
    | @insert a s ha ih => simp_rw [Finset.prod_insert ha]; exact (hentry (σ a) a).mul ih
  simpa [Matrix.det_apply, Units.smul_def, zsmul_eq_mul] using
    ContDiff.sum fun σ _ ↦ contDiff_const.mul (hprod σ)

/-- Jacobi's formula for the complex derivative of `z ↦ (A z).det`. -/
theorem hasDerivAt_det_of_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℂ → Matrix ι ι ℂ} {A' : Matrix ι ι ℂ} {z₀ : ℂ} (hA : HasDerivAt A A' z₀) :
    HasDerivAt (fun z ↦ (A z).det) ((A z₀).adjugate * A').trace z₀ := by
  have hentry := hasDerivAt_matrix_iff_pi.mp hA
  have hprod : ∀ σ : Equiv.Perm ι,
      HasDerivAt (fun z ↦ ∏ i : ι, A z (σ i) i)
        (∑ j ∈ Finset.univ, (∏ i ∈ Finset.univ.erase j, A z₀ (σ i) i) • A' (σ j) j) z₀ :=
    fun σ ↦ HasDerivAt.fun_finsetProd fun i _ ↦ hentry (σ i) i
  have hsum : HasDerivAt (fun z ↦ (A z).det)
      (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) *
        ∑ j ∈ Finset.univ, (∏ i ∈ Finset.univ.erase j, A z₀ (σ i) i) • A' (σ j) j) z₀ := by
    simpa [Matrix.det_apply, Units.smul_def, zsmul_eq_mul] using
      HasDerivAt.fun_sum (u := Finset.univ) fun σ _ ↦
        (hprod σ).const_mul (Equiv.Perm.sign σ : ℂ)
  convert hsum using 1
  rw [← Matrix.sum_det_updateCol_eq_trace_adjugate_mul]
  simp_rw [Matrix.det_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, smul_eq_mul]
  congr 1
  conv_lhs =>
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i ↦ Matrix.updateCol (A z₀) σ (fun r ↦ A' r σ) (j i) i) (Finset.mem_univ σ)]
  simp only [Matrix.updateCol_self, mul_comm (A' (j σ) σ)]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)

private lemma differentiable_det_of_differentiable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℂ → Matrix ι ι ℂ} (hA : Differentiable ℂ A) :
    Differentiable ℂ (fun z ↦ (A z).det) := fun z ↦
  (hasDerivAt_det_of_hasDerivAt (hasDerivAt_matrix_iff_pi.mpr fun i j ↦
    (differentiableAt_matrix_iff_pi.mp (hA z) i j).hasDerivAt)).differentiableAt

private lemma differentiable_adjugate_of_differentiable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℂ → Matrix ι ι ℂ} (hA : Differentiable ℂ A) :
    Differentiable ℂ (fun z ↦ (A z).adjugate) := by
  intro z₀
  refine differentiableAt_matrix_iff_pi.mpr fun i j ↦ ?_
  have hrow : Differentiable ℂ (fun z ↦ (A z).updateRow j (Pi.single i 1)) := fun z ↦
    differentiableAt_matrix_iff_pi.mpr fun r c ↦ by
      by_cases hr : r = j
      · subst hr; simp only [Matrix.updateRow_self]; exact differentiableAt_const _
      · simp only [Matrix.updateRow_ne hr]; exact differentiableAt_matrix_iff_pi.mp (hA z) r c
  simpa [Matrix.adjugate_apply] using (differentiable_det_of_differentiable hrow z₀)

end MatrixCalculus

section AnalyticPR

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma opPC_entry_eq (W B : Matrix ι ι ℝ) (w : ℂ) (i j : ι) :
    opPC W B w i j =
      (W.map Complex.ofRealHom) i j -
        w * (W.map Complex.ofRealHom * B.map Complex.ofRealHom) i j := by
  simp only [opPC_def, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Proposition 3.1 (`prop:analyticPR`, derivative of `P`): for any real matrices `W, B`, the
complex extension `P(z) = W (I - z B)` is complex differentiable everywhere on `ℂ` with derivative
`P'(z) = -W B`. -/
theorem hasDerivAt_opPC (W B : Matrix ι ι ℝ) (z : ℂ) :
    HasDerivAt (opPC W B) (-(W.map Complex.ofRealHom * B.map Complex.ofRealHom)) z := by
  refine hasDerivAt_matrix_iff_pi.mpr fun i j ↦ ?_
  have hentry : (fun w : ℂ ↦ opPC W B w i j) = fun w ↦
      (W.map Complex.ofRealHom) i j -
        w * (W.map Complex.ofRealHom * B.map Complex.ofRealHom) i j :=
    funext fun w ↦ opPC_entry_eq W B w i j
  rw [hentry]
  have hmul :=
    (hasDerivAt_id z).mul_const ((W.map Complex.ofRealHom * B.map Complex.ofRealHom) i j)
  simpa using (hasDerivAt_const z ((W.map Complex.ofRealHom) i j)).fun_sub hmul

/-- Proposition 3.1 (`prop:analyticPR`, differentiability of `P`): `opPC W B` is complex
differentiable on all of `ℂ`. -/
theorem differentiable_opPC (W B : Matrix ι ι ℝ) : Differentiable ℂ (opPC W B) :=
  fun z ↦ differentiableAt_matrix_iff_pi.mpr fun i j ↦
    (hasDerivAt_matrix_iff_pi.mp (hasDerivAt_opPC W B z) i j).differentiableAt

open scoped Matrix.Norms.Elementwise in
/-- Proposition 3.1 (`prop:analyticPR`, analyticity of `P`): `opPC W B` is complex analytic on
all of `ℂ`. -/
theorem analyticOnNhd_opPC (W B : Matrix ι ι ℝ) : AnalyticOnNhd ℂ (opPC W B) Set.univ := by
  have _ : CompleteSpace (Matrix ι ι ℂ) := inferInstanceAs (CompleteSpace (ι → ι → ℂ))
  have hdiff : DifferentiableOn ℂ (opPC W B) Set.univ :=
    fun z _ ↦ (differentiable_opPC W B z).differentiableWithinAt
  exact hdiff.analyticOnNhd isOpen_univ

/-- Proposition 3.1 (`prop:analyticPR`, entrywise analyticity of `P` on `ℂ`). -/
theorem analyticOnNhd_opPC_entry (W B : Matrix ι ι ℝ) :
    ∀ i j, AnalyticOnNhd ℂ (fun z ↦ opPC W B z i j) Set.univ := by
  intro i j
  have hdiff : DifferentiableOn ℂ (fun z ↦ opPC W B z i j) Set.univ := fun z _ ↦
    (differentiableAt_matrix_iff_pi.mp (differentiable_opPC W B z) i j).differentiableWithinAt
  exact hdiff.analyticOnNhd isOpen_univ

open scoped Matrix.Norms.Elementwise in
/-- Proposition 3.1 (`prop:analyticPR`, analyticity of `P` at any `z₀ : ℂ`). -/
theorem analyticAt_opPC (W B : Matrix ι ι ℝ) (z₀ : ℂ) : AnalyticAt ℂ (opPC W B) z₀ :=
  analyticOnNhd_opPC W B z₀ (Set.mem_univ z₀)

/-- Proposition 3.1 (`prop:analyticPR`, entrywise analyticity of `P` at any `z₀ : ℂ`). -/
theorem analyticAt_opPC_entry (W B : Matrix ι ι ℝ) (z₀ : ℂ) :
    ∀ i j, AnalyticAt ℂ (fun z ↦ opPC W B z i j) z₀ :=
  fun i j ↦ analyticOnNhd_opPC_entry W B i j z₀ (Set.mem_univ z₀)

/-- Proposition 3.1 (`prop:analyticPR`, analyticity and derivative of `R`): there exists `r > 0`
such that `I + z B` is invertible on `Metric.ball (0 : ℂ) r`,
`R(z) = I - W + (I + z B)⁻¹ (2 W - I)` is complex analytic (both matrix-valued under
`Matrix.Norms.Elementwise` and entrywise) on `Metric.ball (0 : ℂ) r`, and
`R'(0) = -B (2 W - I)`. -/
theorem exists_ball_opRC_analyticOnNhd_and_hasDerivAt (W B : Matrix ι ι ℝ) :
    ∃ r : ℝ, 0 < r ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, IsUnit (1 + z • B.map Complex.ofRealHom)) ∧
      (open scoped Matrix.Norms.Elementwise in
        AnalyticOnNhd ℂ (opRC W B) (Metric.ball (0 : ℂ) r)) ∧
      (∀ i j, AnalyticOnNhd ℂ (fun z ↦ opRC W B z i j) (Metric.ball (0 : ℂ) r)) ∧
      HasDerivAt (opRC W B) (-B.map Complex.ofRealHom * (2 • W.map Complex.ofRealHom - 1)) 0 := by
  let Bℂ : Matrix ι ι ℂ := B.map Complex.ofRealHom
  let G : ℂ → Matrix ι ι ℂ := fun z ↦ 1 + z • Bℂ
  have hG_deriv : ∀ z : ℂ, HasDerivAt G Bℂ z := fun z ↦
    hasDerivAt_matrix_iff_pi.mpr fun i j ↦ by
      simp only [G, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simpa using (hasDerivAt_const z ((1 : Matrix ι ι ℂ) i j)).fun_add
        ((hasDerivAt_id z).mul_const (Bℂ i j))
  have hG_diff : Differentiable ℂ G := fun z ↦ differentiableAt_matrix_iff_pi.mpr fun i j ↦
    (hasDerivAt_matrix_iff_pi.mp (hG_deriv z) i j).differentiableAt
  have hdet_diff := differentiable_det_of_differentiable hG_diff
  have hadj_diff := differentiable_adjugate_of_differentiable hG_diff
  have hnhds : {z : ℂ | (G z).det ≠ 0} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_ne.preimage hdet_diff.continuous).mem_nhds (by simp [G])
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  have hunit : ∀ z ∈ Metric.ball (0 : ℂ) r, IsUnit (G z) := fun z hz ↦
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hr_sub hz))
  have hinv_diff : ∀ z ∈ Metric.ball (0 : ℂ) r, DifferentiableAt ℂ (fun w ↦ (G w)⁻¹) z := by
    intro z hz
    have hsmul : DifferentiableAt ℂ (fun w ↦ ((G w).det)⁻¹ • (G w).adjugate) z :=
      differentiableAt_matrix_iff_pi.mpr fun i j ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul]
        exact ((hdet_diff z).inv (hr_sub hz)).mul
          (differentiableAt_matrix_iff_pi.mp (hadj_diff z) i j)
    refine hsmul.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    have hGw : (G w).det ≠ 0 := hr_sub hw
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  have hR_diff : ∀ z ∈ Metric.ball (0 : ℂ) r, DifferentiableAt ℂ (opRC W B) z := fun z hz ↦
    differentiableAt_matrix_iff_pi.mpr fun i j ↦ by
      simp only [opRC_def, Matrix.add_apply, Matrix.mul_apply]
      exact (differentiableAt_const _).fun_add (DifferentiableAt.fun_sum fun k _ ↦
        (differentiableAt_matrix_iff_pi.mp (hinv_diff z hz) i k).mul_const _)
  have hR_an : open scoped Matrix.Norms.Elementwise in
      AnalyticOnNhd ℂ (opRC W B) (Metric.ball (0 : ℂ) r) := by
    open scoped Matrix.Norms.Elementwise in
    have _ : CompleteSpace (Matrix ι ι ℂ) := inferInstanceAs (CompleteSpace (ι → ι → ℂ))
    have hR_diffOn : DifferentiableOn ℂ (opRC W B) (Metric.ball (0 : ℂ) r) :=
      fun z hz ↦ (hR_diff z hz).differentiableWithinAt
    exact hR_diffOn.analyticOnNhd Metric.isOpen_ball
  have hR_entry_an :
      ∀ i j, AnalyticOnNhd ℂ (fun z ↦ opRC W B z i j) (Metric.ball (0 : ℂ) r) := fun i j ↦
    let hdiff : DifferentiableOn ℂ (fun z ↦ opRC W B z i j) (Metric.ball (0 : ℂ) r) :=
      fun z hz ↦ (differentiableAt_matrix_iff_pi.mp (hR_diff z hz) i j).differentiableWithinAt
    hdiff.analyticOnNhd Metric.isOpen_ball
  have hGinv_deriv0 : HasDerivAt (fun w ↦ (G w)⁻¹) (-Bℂ) 0 := by
    have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr_pos
    let D0 : Matrix ι ι ℂ := Matrix.of fun i j ↦ deriv (fun w ↦ (G w)⁻¹ i j) 0
    have hD0 : HasDerivAt (fun w ↦ (G w)⁻¹) D0 0 := hasDerivAt_matrix_iff_pi.mpr fun i j ↦
      (differentiableAt_matrix_iff_pi.mp (hinv_diff 0 h0mem) i j).hasDerivAt
    have hprod : HasDerivAt (fun w ↦ G w * (G w)⁻¹) (Bℂ * (G 0)⁻¹ + G 0 * D0) 0 :=
      hasDerivAt_matrix_iff_pi.mpr fun i j ↦ by
        simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
        exact HasDerivAt.fun_sum fun k _ ↦ by
          simpa [add_comm] using (hasDerivAt_matrix_iff_pi.mp (hG_deriv 0) i k).fun_mul
            (hasDerivAt_matrix_iff_pi.mp hD0 k j)
    have hev : (fun w ↦ G w * (G w)⁻¹) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : Matrix ι ι ℂ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0mem] with w hw
      exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hr_sub hw))
    have hprod0 : HasDerivAt (fun w ↦ G w * (G w)⁻¹) 0 0 := hasDerivAt_matrix_iff_pi.mpr fun i j ↦
      (hasDerivAt_const (0 : ℂ) ((1 : Matrix ι ι ℂ) i j)).congr_of_eventuallyEq
        (hev.mono fun w hw ↦ congrFun (congrFun hw i) j)
    have heq : Bℂ * (G 0)⁻¹ + G 0 * D0 = 0 := Matrix.ext fun i j ↦
      (hasDerivAt_matrix_iff_pi.mp hprod i j).unique (hasDerivAt_matrix_iff_pi.mp hprod0 i j)
    have hG0 : G 0 = 1 := by simp [G]
    rw [hG0, inv_one, mul_one, one_mul, add_eq_zero_iff_eq_neg'] at heq
    simpa [heq] using hD0
  refine ⟨r, hr_pos, hunit, hR_an, hR_entry_an, hasDerivAt_matrix_iff_pi.mpr fun i j ↦ ?_⟩
  simp only [opRC_def, Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply, neg_mul,
    Finset.sum_neg_distrib]
  have hsum : HasDerivAt
      (fun w : ℂ ↦ (1 - W.map Complex.ofRealHom) i j +
        ∑ k : ι, (1 + w • B.map Complex.ofRealHom)⁻¹ i k *
          (2 • W.map Complex.ofRealHom - 1 : Matrix ι ι ℂ) k j)
      (0 + ∑ k : ι, (-Bℂ) i k * (2 • W.map Complex.ofRealHom - 1 : Matrix ι ι ℂ) k j) 0 :=
    HasDerivAt.fun_add (𝕜 := ℂ) (hasDerivAt_const (0 : ℂ) ((1 - W.map Complex.ofRealHom) i j))
      (HasDerivAt.fun_sum (𝕜 := ℂ) fun k _ ↦
        (hasDerivAt_matrix_iff_pi.mp hGinv_deriv0 i k).mul_const
          ((2 • W.map Complex.ofRealHom - 1 : Matrix ι ι ℂ) k j))
  simpa [zero_add, Bℂ, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib] using hsum

open scoped Matrix.Norms.Elementwise in
/-- Proposition 3.1 (`prop:analyticPR`, analyticity of `R` at `0`). -/
theorem analyticAt_opRC_zero (W B : Matrix ι ι ℝ) : AnalyticAt ℂ (opRC W B) 0 := by
  obtain ⟨r, hr_pos, _, h_an, _, _⟩ := exists_ball_opRC_analyticOnNhd_and_hasDerivAt W B
  exact h_an 0 (Metric.mem_ball_self hr_pos)

/-- Proposition 3.1 (`prop:analyticPR`, entrywise analyticity of `R` at `0`). -/
theorem analyticAt_opRC_zero_entry (W B : Matrix ι ι ℝ) :
    ∀ i j, AnalyticAt ℂ (fun z ↦ opRC W B z i j) 0 := by
  obtain ⟨r, hr_pos, _, _, h_an, _⟩ := exists_ball_opRC_analyticOnNhd_and_hasDerivAt W B
  exact fun i j ↦ h_an i j 0 (Metric.mem_ball_self hr_pos)

end AnalyticPR

section PerturbationRho

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At a root of multiplicity `1`, the formal derivative evaluates to a nonzero value. -/
theorem derivative_eval_ne_zero_of_rootMultiplicity_eq_one {p : ℂ[X]} {μ : ℂ}
    (hmult : p.rootMultiplicity μ = 1) : p.derivative.eval μ ≠ 0 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hmult
  have hdvd : X - C μ ∣ p := by
    simpa [hmult] using Polynomial.pow_rootMultiplicity_dvd p μ
  obtain ⟨q, rfl⟩ := hdvd
  have hderiv : ((X - C μ) * q).derivative.eval μ = q.eval μ := by
    simp [Polynomial.derivative_mul]
  rw [hderiv]
  intro hq0
  obtain ⟨r, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
  have hle2 : 2 ≤ ((X - C μ) * ((X - C μ) * r)).rootMultiplicity μ :=
    (Polynomial.le_rootMultiplicity_iff hp0).mpr ⟨r, by ring⟩
  omega

private lemma exists_eq_smul_of_mulVec_eq_smul_of_rootMultiplicity_eq_one
    {A : Matrix ι ι ℂ} {μ : ℂ} (hmult : A.charpoly.rootMultiplicity μ = 1)
    {u w : ι → ℂ} (hu0 : u ≠ 0) (hu : A *ᵥ u = μ • u) (hw : A *ᵥ w = μ • w) :
    ∃ α : ℂ, w = α • u := by
  have hfin : Module.finrank ℂ (Module.End.maxGenEigenspace (Matrix.toLin' A) μ) = 1 := by
    rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin', hmult]
  have hspan_le : ℂ ∙ u ≤ Module.End.eigenspace (Matrix.toLin' A) μ :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr <| by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hu]
  have hspan_eq : Module.End.eigenspace (Matrix.toLin' A) μ = ℂ ∙ u := by
    refine (Submodule.eq_of_le_of_finrank_eq hspan_le ?_).symm
    have h1 : Module.finrank ℂ (ℂ ∙ u) = 1 := finrank_span_singleton hu0
    have h2 : Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) μ) ≤ 1 :=
      hfin ▸ Submodule.finrank_mono Module.End.eigenspace_le_maxGenEigenspace
    exact le_antisymm (h1 ▸ Submodule.finrank_mono hspan_le) (h1 ▸ h2)
  have hw_mem : w ∈ ℂ ∙ u := by
    rw [← hspan_eq, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hw]
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hw_mem
  exact ⟨α, rfl⟩

/-- At a simple eigenvalue `μ` of `A` with biorthogonal left/right eigenvectors `v, u`
(`star v ⬝ᵥ u = 1`), the adjugate of `μ I - A` equals `p_A'(μ) (u ⊗ v^*)`. -/
theorem adjugate_eq_vecMulVec_of_rootMultiplicity_eq_one
    {A : Matrix ι ι ℂ} {μ : ℂ} (hmult : A.charpoly.rootMultiplicity μ = 1)
    {v u : ι → ℂ} (hv : Aᵀ *ᵥ star v = μ • star v) (hu : A *ᵥ u = μ • u)
    (hvu : star v ⬝ᵥ u = 1) :
    (algebraMap ℂ (Matrix ι ι ℂ) μ - A).adjugate =
      Matrix.vecMulVec u (A.charpoly.derivative.eval μ • star v) := by
  have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hvu
  have hv0 : star v ≠ 0 := fun h0 ↦ by simp [h0] at hvu
  set B : Matrix ι ι ℂ := algebraMap ℂ (Matrix ι ι ℂ) μ - A
  have hBdet : B.det = 0 := (Matrix.eval_charpoly A μ).symm.trans
    ((Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic A).ne_zero).mp (by omega))
  have hB_adj : B * B.adjugate = 0 := by rw [Matrix.mul_adjugate, hBdet, zero_smul]
  have hadj_B : B.adjugate * B = 0 := by rw [Matrix.adjugate_mul, hBdet, zero_smul]
  have hcol : ∀ j : ι, ∃ c_j : ℂ, ∀ i : ι, B.adjugate i j = u i * c_j := by
    intro j
    have hBj : A *ᵥ (fun i ↦ B.adjugate i j) = μ • (fun i ↦ B.adjugate i j) := by
      have h0 : B *ᵥ (fun i ↦ B.adjugate i j) = 0 := by
        ext i
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun hB_adj i) j
      ext i
      have hi := congrFun h0 i
      simp only [B, Matrix.sub_mulVec, Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal,
        Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hi
      exact hi.symm
    obtain ⟨c_j, hc_j⟩ :=
      exists_eq_smul_of_mulVec_eq_smul_of_rootMultiplicity_eq_one hmult hu0 hu hBj
    exact ⟨c_j, fun i ↦ by simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun hc_j i⟩
  choose c hc using hcol
  have hadj_vec : B.adjugate = Matrix.vecMulVec u c := by ext i j; exact hc j i
  have hc_eig : Aᵀ *ᵥ c = μ • c := by
    have h0 : Matrix.vecMulVec u (c ᵥ* B) = 0 := by
      rw [← Matrix.vecMulVec_mul, ← hadj_vec, hadj_B]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu0
    have hcB : c ᵥ* B = 0 := by
      ext j
      have hij := congrFun (congrFun h0 i₀) j
      simp only [Matrix.vecMulVec_apply, Matrix.zero_apply, mul_eq_zero] at hij
      exact hij.resolve_left hi₀
    ext j
    have hj := congrFun hcB j
    simp only [B, Matrix.vecMul_sub, Matrix.algebraMap_eq_diagonal, Matrix.vecMul_diagonal,
      Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hj
    simpa [Matrix.mulVec_transpose, mul_comm] using hj.symm
  obtain ⟨α, rfl⟩ := exists_eq_smul_of_mulVec_eq_smul_of_rootMultiplicity_eq_one
    (by rwa [Matrix.charpoly_transpose]) hv0 hv hc_eig
  have htr : B.adjugate.trace = α := by
    rw [hadj_vec]
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ i : ι, u i * (α * star v i) = α * ∑ i : ι, star v i * u i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = α * (star v ⬝ᵥ u) := rfl
      _ = α := by rw [hvu, mul_one]
  rw [hadj_vec, ← htr, (Matrix.eval_derivative_charpoly A μ).symm]

private lemma polynomial_eval_sub_divByMonic_X_sub_C (p : ℂ[X]) (n : ℕ) (hdeg : p.natDegree ≤ n)
    (a w : ℂ) :
    ((p - C (p.eval a)) /ₘ (X - C a)).eval w =
      ∑ j ∈ Finset.range (n + 1), p.coeff j * ∑ m ∈ Finset.range j, a ^ (j - 1 - m) * w ^ m := by
  have hp_sum : p = ∑ j ∈ Finset.range (n + 1), C (p.coeff j) * X ^ j := by
    conv_lhs => rw [Polynomial.as_sum_range' p (n + 1) (Nat.lt_succ_of_le hdeg)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.C_mul_X_pow_eq_monomial]
  have heval_sum : C (p.eval a) = ∑ j ∈ Finset.range (n + 1), C (p.coeff j) * C (a ^ j) := by
    have ha : Polynomial.evalRingHom a p = ∑ j ∈ Finset.range (n + 1), p.coeff j * a ^ j := by
      conv_lhs => rw [hp_sum]
      simp [map_sum, map_mul, map_pow]
    change C (Polynomial.evalRingHom a p) = _
    rw [ha, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [map_mul, map_pow]
  have hsub : p - C (p.eval a) =
      (X - C a) * ∑ j ∈ Finset.range (n + 1),
        C (p.coeff j) * ∑ m ∈ Finset.range j, C (a ^ (j - 1 - m)) * X ^ m := by
    calc
      p - C (p.eval a) =
          ∑ j ∈ Finset.range (n + 1), C (p.coeff j) * X ^ j -
            ∑ j ∈ Finset.range (n + 1), C (p.coeff j) * C (a ^ j) :=
        congrArg₂ (· - ·) hp_sum heval_sum
      _ = ∑ j ∈ Finset.range (n + 1), (C (p.coeff j) * X ^ j - C (p.coeff j) * C (a ^ j)) :=
        (Finset.sum_sub_distrib _ _).symm
      _ = (X - C a) * ∑ j ∈ Finset.range (n + 1),
            C (p.coeff j) * ∑ m ∈ Finset.range j, C (a ^ (j - 1 - m)) * X ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hgeom := geom_sum₂_mul X (C a) j
        rw [← map_pow] at hgeom
        calc
          C (p.coeff j) * X ^ j - C (p.coeff j) * C (a ^ j)
            = C (p.coeff j) *
                ((∑ m ∈ Finset.range j, X ^ m * C a ^ (j - 1 - m)) * (X - C a)) := by
              rw [hgeom]; ring
          _ = (X - C a) *
                (C (p.coeff j) * ∑ m ∈ Finset.range j, C (a ^ (j - 1 - m)) * X ^ m) := by
              rw [mul_comm _ (X - C a), mul_left_comm]
              congr 2
              exact Finset.sum_congr rfl fun m _ ↦ by rw [map_pow]; ring
  rw [hsub, Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_sub_C a)]
  change Polynomial.evalRingHom w _ = _
  simp [map_sum, map_mul, map_pow]

private lemma norm_le_of_monic_isRoot {p : ℂ[X]} (hmon : p.Monic) (n : ℕ) (hdeg : p.natDegree ≤ n)
    {μ : ℂ} (hroot : p.IsRoot μ) :
    ‖μ‖ ≤ max 1 (∑ k ∈ Finset.range n, ‖p.coeff k‖) := by
  by_cases hμ1 : ‖μ‖ ≤ 1
  · exact le_trans hμ1 (le_max_left _ _)
  push Not at hμ1
  have hμ0 : 0 < ‖μ‖ := lt_trans zero_lt_one hμ1
  set d := p.natDegree
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hp1 : p = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero hmon (Nat.eq_zero_of_not_pos hd0)
    simp [hp1] at hroot
  have hev : p.eval μ = 0 := hroot
  have hlead : p.coeff d = 1 := hmon.leadingCoeff
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self d), Finset.sum_range_succ,
    hlead, one_mul, add_eq_zero_iff_eq_neg'] at hev
  have hnorm := congrArg norm hev
  rw [norm_pow, norm_neg] at hnorm
  have hbound : ‖μ‖ ^ d ≤ (∑ k ∈ Finset.range d, ‖p.coeff k‖) * ‖μ‖ ^ (d - 1) := by
    calc
      ‖μ‖ ^ d = ‖∑ k ∈ Finset.range d, p.coeff k * μ ^ k‖ := hnorm
      _ ≤ ∑ k ∈ Finset.range d, ‖p.coeff k‖ * ‖μ‖ ^ k := by
        simpa [norm_pow] using norm_sum_le (Finset.range d) (fun k ↦ p.coeff k * μ ^ k)
      _ ≤ ∑ k ∈ Finset.range d, ‖p.coeff k‖ * ‖μ‖ ^ (d - 1) := Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hμ1.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)))
          (norm_nonneg _)
      _ = (∑ k ∈ Finset.range d, ‖p.coeff k‖) * ‖μ‖ ^ (d - 1) := (Finset.sum_mul _ _ _).symm
  rw [show ‖μ‖ ^ d = ‖μ‖ * ‖μ‖ ^ (d - 1) by conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ']]
    at hbound
  have hμ_le_d : ‖μ‖ ≤ ∑ k ∈ Finset.range d, ‖p.coeff k‖ :=
    le_of_mul_le_mul_right hbound (pow_pos hμ0 _)
  exact le_trans (hμ_le_d.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hdeg)
    fun _ _ _ ↦ norm_nonneg _)) (le_max_right _ _)

private lemma continuousAt_finset_prod_coeff {κ : Type*} (s : Finset κ)
    {f : κ → ℂ → ℂ[X]} (hf : ∀ i ∈ s, ∀ k : ℕ, ContinuousAt (fun z ↦ (f i z).coeff k) 0)
    (k : ℕ) :
    ContinuousAt (fun z ↦ (∏ i ∈ s, f i z).coeff k) 0 := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simpa [Polynomial.coeff_one] using continuousAt_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    exact tendsto_finsetSum _ fun pq _ ↦ (hf a (Finset.mem_insert_self a s) pq.1).mul
      (ih (fun i hi m ↦ hf i (Finset.mem_insert_of_mem hi) m) pq.2)

private lemma continuousAt_charpoly_coeff {M : ℂ → Matrix ι ι ℂ}
    (hM : ContinuousAt M 0) (k : ℕ) :
    ContinuousAt (fun z ↦ (M z).charpoly.coeff k) 0 := by
  have hentry_cont : ∀ i j : ι, ContinuousAt (fun z ↦ M z i j) 0 := fun i j ↦
    (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hM)
  have hC : ∀ i j m, ContinuousAt (fun z ↦ (C (M z i j)).coeff m) 0 := fun i j m ↦ by
    by_cases hm : m = 0 <;> simp only [Polynomial.coeff_C, hm, ↓reduceIte]
    exacts [hentry_cont i j, continuousAt_const]
  have hentry : ∀ i j m, ContinuousAt (fun z ↦ ((M z).charmatrix i j).coeff m) 0 := fun i j m ↦ by
    simp only [Matrix.charmatrix_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Polynomial.coeff_sub]
      refine continuousAt_const.sub ?_
      exact hC i i m
    · simp only [Matrix.diagonal_apply_ne _ hij, zero_sub, Polynomial.coeff_neg]
      refine ContinuousAt.neg ?_
      exact hC i j m
  have hdet_eq : ∀ z, (M z).charpoly.coeff k = ∑ σ : Equiv.Perm ι,
      (Equiv.Perm.sign σ : ℂ) * (∏ i : ι, (M z).charmatrix (σ i) i).coeff k := fun z ↦ by
    rw [Matrix.charpoly, Matrix.det_apply, Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
  simp_rw [hdet_eq]
  exact tendsto_finsetSum Finset.univ fun σ _ ↦ continuousAt_const.mul
    (continuousAt_finset_prod_coeff Finset.univ (fun i _ m ↦ hentry (σ i) i m) k)

/-- If `lam₀` is a simple dominant eigenvalue of `M 0` and `lam` is a continuous branch of
eigenvalues of `M` with `lam 0 = lam₀`, then `lam z` remains the unique dominant eigenvalue
of `M z` (so `spectralRadiusC (M z) = ‖lam z‖`) in a neighborhood of `0`. -/
theorem eventually_spectralRadiusC_eq_norm
    {M : ℂ → Matrix ι ι ℂ} (hM_cont : ContinuousAt M 0)
    {lam₀ : ℂ} (hlam₀_simple : (M 0).charpoly.rootMultiplicity lam₀ = 1)
    (hlam₀_dom : ∀ μ ∈ spectrum ℂ (M 0), μ ≠ lam₀ → ‖μ‖ < ‖lam₀‖)
    {lam : ℂ → ℂ} (hlam_cont : ContinuousAt lam 0) (hlam0 : lam 0 = lam₀)
    (hlam_mem : ∀ᶠ z in 𝓝 (0 : ℂ), lam z ∈ spectrum ℂ (M z)) :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      spectralRadiusC (M z) = ‖lam z‖ ∧
      lam z ∈ spectrum ℂ (M z) ∧
      ∀ μ ∈ spectrum ℂ (M z), μ ≠ lam z → ‖μ‖ < ‖lam z‖ := by
  set n := Fintype.card ι
  have hspec_root : ∀ (A : Matrix ι ι ℂ) (μ : ℂ),
      μ ∈ spectrum ℂ A ↔ A.charpoly.IsRoot μ := fun A μ ↦ by
    rw [Matrix.mem_spectrum_iff_not_isUnit_eval_charpoly, isUnit_iff_ne_zero, not_not,
      Polynomial.IsRoot.def]
  by_cases hlam₀_zero : lam₀ = 0
  · subst hlam₀_zero
    have hroots0 : ∀ μ ∈ (M 0).charpoly.roots, μ = 0 := fun μ hμ ↦ by
      by_contra hμ0
      have hlt := hlam₀_dom μ ((hspec_root (M 0) μ).mpr
        ((Polynomial.mem_roots (Matrix.charpoly_monic (M 0)).ne_zero).mp hμ)) hμ0
      rw [norm_zero] at hlt
      exact not_lt_of_ge (norm_nonneg μ) hlt
    have hsplit : (M 0).charpoly.Splits := IsAlgClosed.splits _
    have hp0_eq : (M 0).charpoly = (X - C (0 : ℂ)) ^ n := by
      have hcard : (M 0).charpoly.roots.card = n :=
        hsplit.natDegree_eq_card_roots.symm.trans (Matrix.charpoly_natDegree_eq_dim (M 0))
      rw [hsplit.eq_prod_roots_of_monic (Matrix.charpoly_monic (M 0)),
        Multiset.eq_replicate.mpr ⟨hcard, hroots0⟩]
      simp
    have hn1 : Fintype.card ι = 1 := by
      have hm := hlam₀_simple
      rw [hp0_eq, Polynomial.rootMultiplicity_X_sub_C_pow] at hm
      simpa [n] using hm
    filter_upwards [hlam_mem] with z hz
    have huniq : ∀ μ ∈ spectrum ℂ (M z), μ = lam z := by
      have hcardz : (M z).charpoly.roots.card = 1 :=
        (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans
          (by rw [Matrix.charpoly_natDegree_eq_dim, hn1])
      obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hcardz
      have hmem_eq : ∀ μ, μ ∈ spectrum ℂ (M z) → μ = a := fun μ hμ ↦ by
        have hm := (Polynomial.mem_roots (Matrix.charpoly_monic (M z)).ne_zero).mpr
          ((hspec_root (M z) μ).mp hμ)
        rwa [ha, Multiset.mem_singleton] at hm
      exact fun μ hμ ↦ (hmem_eq μ hμ).trans (hmem_eq (lam z) hz).symm
    refine ⟨le_antisymm (spectralRadiusC_le_of_forall_mem_spectrum (norm_nonneg _)
      fun μ hμ ↦ by rw [huniq μ hμ]) (norm_le_spectralRadiusC hz),
      hz, fun μ hμ hne ↦ absurd (huniq μ hμ) hne⟩
  · have hlam₀_pos : 0 < ‖lam₀‖ := norm_pos_iff.mpr hlam₀_zero
    have hdeg_lt : ∀ z, (M z).charpoly.natDegree < n + 1 := fun z ↦ by
      rw [Matrix.charpoly_natDegree_eq_dim]; omega
    let S : Finset ℂ := ((M 0).charpoly.roots.toFinset).erase lam₀
    have hmem_S : ∀ {μ}, (M 0).charpoly.IsRoot μ → μ ≠ lam₀ → μ ∈ S := fun hroot hne ↦
      Finset.mem_erase.mpr ⟨hne, Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (Matrix.charpoly_monic (M 0)).ne_zero).mpr hroot)⟩
    have hS_lt : ∀ μ ∈ S, ‖μ‖ < ‖lam₀‖ := fun μ hμ ↦
      hlam₀_dom μ ((hspec_root (M 0) μ).mpr ((Polynomial.mem_roots
        (Matrix.charpoly_monic (M 0)).ne_zero).mp
          (Multiset.mem_toFinset.mp (Finset.mem_erase.mp hμ).2))) (Finset.mem_erase.mp hμ).1
    obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_roots⟩ :
        ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < ‖lam₀‖ ∧ ∀ μ, (M 0).charpoly.IsRoot μ → μ ≠ lam₀ → ‖μ‖ < r₁ := by
      by_cases hS : S.Nonempty
      · set m := S.sup' hS (fun μ ↦ ‖μ‖)
        have hm_lt : m < ‖lam₀‖ := (Finset.sup'_lt_iff hS).mpr hS_lt
        have hm_nn : 0 ≤ m := let ⟨μ₀, hμ₀⟩ := hS; (norm_nonneg μ₀).trans (Finset.le_sup' _ hμ₀)
        refine ⟨(m + ‖lam₀‖) / 2, by linarith, by linarith, fun μ hroot hne ↦
          lt_of_le_of_lt (Finset.le_sup' (fun x ↦ ‖x‖) (hmem_S hroot hne)) (by linarith)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        exact ⟨‖lam₀‖ / 2, by linarith, by linarith, fun μ hroot hne ↦
          by have hμS := hmem_S hroot hne; simp [hS] at hμS⟩
    let q : ℂ → ℂ[X] := fun z ↦
      ((M z).charpoly - C ((M z).charpoly.eval (lam z))) /ₘ (X - C (lam z))
    have hq_eval : ∀ z w : ℂ, (q z).eval w =
        ∑ j ∈ Finset.range (n + 1),
          (M z).charpoly.coeff j * ∑ m ∈ Finset.range j, (lam z) ^ (j - 1 - m) * w ^ m :=
      fun z w ↦ polynomial_eval_sub_divByMonic_X_sub_C (M z).charpoly n
        (by rw [Matrix.charpoly_natDegree_eq_dim]) (lam z) w
    have hq_cont : ContinuousAt (fun p : ℂ × ℂ ↦ (q p.1).eval p.2) ((0 : ℂ), lam₀) := by
      simp_rw [hq_eval]
      exact tendsto_finsetSum _ fun j _ ↦
        ((continuousAt_charpoly_coeff hM_cont j).comp_of_eq continuousAt_fst rfl).mul <|
          tendsto_finsetSum _ fun m _ ↦
            ((hlam_cont.comp_of_eq continuousAt_fst rfl).pow _).mul (continuousAt_snd.pow _)
    have hq0_ne : (q 0).eval lam₀ ≠ 0 := by
      have hp0_root : (M 0).charpoly.eval lam₀ = 0 :=
        (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic (M 0)).ne_zero).mp (by omega)
      have hq0_eq : (M 0).charpoly = (X - C lam₀) * q 0 := by
        have hdiv := Polynomial.modByMonic_add_div (M 0).charpoly (X - C lam₀)
        rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hp0_root, map_zero, zero_add] at hdiv
        simpa [q, hlam0, hp0_root] using hdiv.symm
      have hd : (M 0).charpoly.derivative.eval lam₀ = (q 0).eval lam₀ := by
        conv_lhs => rw [hq0_eq]
        simp [Polynomial.derivative_mul]
      exact hd ▸ derivative_eval_ne_zero_of_rootMultiplicity_eq_one hlam₀_simple
    have hq_nhds := hq_cont.preimage_mem_nhds (isOpen_ne.mem_nhds (by simpa using hq0_ne))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hq_nhds
    obtain ⟨U₁, hU₁, V₁, hV₁, hUV₁⟩ := hq_nhds
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp hV₁
    set δ : ℝ := min δ₀ ((‖lam₀‖ - r₁) / 2)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (by linarith)
    set B₀ : ℝ := (∑ k ∈ Finset.range n, ‖(M 0).charpoly.coeff k‖) + 1
    set R_max : ℝ := max 1 B₀
    have hB_ev : ∀ᶠ z in 𝓝 (0 : ℂ), ∑ k ∈ Finset.range n, ‖(M z).charpoly.coeff k‖ < B₀ :=
      (tendsto_finsetSum _ fun k _ ↦ (continuousAt_charpoly_coeff hM_cont k).norm).eventually
        (gt_mem_nhds (by simp [B₀]))
    let K : Set ℂ := {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ R_max ∧ δ ≤ ‖w - lam₀‖}
    have hK_closed : IsClosed K := by
      have h12 : IsClosed ({w : ℂ | r₁ ≤ ‖w‖} ∩ {w : ℂ | ‖w‖ ≤ R_max}) :=
        (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
      have h3 : IsClosed {w : ℂ | δ ≤ ‖w - lam₀‖} :=
        isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
      simpa [K, Set.inter_def, Set.mem_ofPred_eq, and_assoc] using h12.inter h3
    have hK_compact : IsCompact K := (isCompact_closedBall (0 : ℂ) R_max).of_isClosed_subset
      hK_closed fun w hw ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hw.2.1
    have hK_ne_zero : ∀ w ∈ K, (M 0).charpoly.eval w ≠ 0 := fun w hw hroot ↦ by
      have hw_ne : w ≠ lam₀ := fun h ↦ by
        have := hw.2.2; rw [h, sub_self, norm_zero] at this; linarith
      linarith [hw.1, hr₁_roots w hroot hw_ne]
    have hK_ev : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ w ∈ K, (M z).charpoly.eval w ≠ 0 := by
      by_cases hK_ne : K.Nonempty
      · have hp0_cont : Continuous (fun w : ℂ ↦ ‖(M 0).charpoly.eval w‖) := by
          have hev_eq : (fun w : ℂ ↦ (M 0).charpoly.eval w) =
              fun w ↦ ∑ k ∈ Finset.range (n + 1), (M 0).charpoly.coeff k * w ^ k :=
            funext fun w ↦ Polynomial.eval_eq_sum_range' (hdeg_lt 0) w
          have hpoly : Continuous (fun w : ℂ ↦ (M 0).charpoly.eval w) := by
            rw [hev_eq]
            exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_pow k)
          exact hpoly.norm
        obtain ⟨w₀, hw₀, hmin⟩ := hK_compact.exists_isMinOn hK_ne hp0_cont.continuousOn
        set m₀ : ℝ := ‖(M 0).charpoly.eval w₀‖
        have hdiff_tendsto : Tendsto (fun z ↦ ∑ k ∈ Finset.range (n + 1),
            ‖(M z).charpoly.coeff k - (M 0).charpoly.coeff k‖ * R_max ^ k)
            (𝓝 (0 : ℂ)) (𝓝 0) := by
          have h0 : (∑ k ∈ Finset.range (n + 1),
              ‖(M 0).charpoly.coeff k - (M 0).charpoly.coeff k‖ * R_max ^ k) = 0 := by simp
          rw [← h0]
          exact tendsto_finsetSum (Finset.range (n + 1)) fun k _ ↦
            ((Filter.Tendsto.sub (continuousAt_charpoly_coeff hM_cont k)
              continuousAt_const).norm).mul continuousAt_const
        have hdiff_ev : ∀ᶠ z in 𝓝 (0 : ℂ), ∑ k ∈ Finset.range (n + 1),
            ‖(M z).charpoly.coeff k - (M 0).charpoly.coeff k‖ * R_max ^ k < m₀ :=
          hdiff_tendsto.eventually (gt_mem_nhds (norm_pos_iff.mpr (hK_ne_zero w₀ hw₀)))
        filter_upwards [hdiff_ev] with z hz w hw hrootz
        have hdiff_le : ‖(M z).charpoly.eval w - (M 0).charpoly.eval w‖ ≤
            ∑ k ∈ Finset.range (n + 1),
              ‖(M z).charpoly.coeff k - (M 0).charpoly.coeff k‖ * R_max ^ k := by
          rw [Polynomial.eval_eq_sum_range' (hdeg_lt z),
            Polynomial.eval_eq_sum_range' (hdeg_lt 0), ← Finset.sum_sub_distrib]
          calc
            ‖∑ k ∈ Finset.range (n + 1),
                ((M z).charpoly.coeff k * w ^ k - (M 0).charpoly.coeff k * w ^ k)‖
              ≤ ∑ k ∈ Finset.range (n + 1),
                  ‖(M z).charpoly.coeff k * w ^ k - (M 0).charpoly.coeff k * w ^ k‖ :=
                norm_sum_le _ _
            _ = ∑ k ∈ Finset.range (n + 1),
                  ‖(M z).charpoly.coeff k - (M 0).charpoly.coeff k‖ * ‖w‖ ^ k :=
                Finset.sum_congr rfl fun k _ ↦ by rw [← sub_mul, norm_mul, norm_pow]
            _ ≤ ∑ k ∈ Finset.range (n + 1),
                  ‖(M z).charpoly.coeff k - (M 0).charpoly.coeff k‖ * R_max ^ k :=
                Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg w) hw.2.1 k) (norm_nonneg _)
        have hm₀_le : m₀ ≤ ‖(M 0).charpoly.eval w‖ := hmin hw
        rw [hrootz, zero_sub, norm_neg] at hdiff_le
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
        exact Filter.Eventually.of_forall fun _ w hw ↦ by simp [hK_ne] at hw
    have hlam_ball : ∀ᶠ z in 𝓝 (0 : ℂ), lam z ∈ Metric.ball lam₀ δ :=
      hlam_cont.eventually (by rw [hlam0]; exact Metric.ball_mem_nhds lam₀ hδ_pos)
    filter_upwards [hU₁, hB_ev, hK_ev, hlam_ball, hlam_mem] with z hzU₁ hzB hzK hzlam hmemz
    have hlam_gt_r₁ : r₁ < ‖lam z‖ := by
      have hdist : ‖lam z - lam₀‖ < δ := by simpa [dist_eq_norm] using hzlam
      have htri : ‖lam₀‖ ≤ ‖lam z‖ + ‖lam z - lam₀‖ := by
        calc ‖lam₀‖ = ‖lam z - (lam z - lam₀)‖ := by ring_nf
          _ ≤ ‖lam z‖ + ‖lam z - lam₀‖ := norm_sub_le _ _
      have hδ_lt_diff : δ < ‖lam₀‖ - r₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      linarith
    have hdom_z : ∀ μ ∈ spectrum ℂ (M z), μ ≠ lam z → ‖μ‖ < ‖lam z‖ := by
      intro μ hμ hne
      have hrootμ : (M z).charpoly.IsRoot μ := (hspec_root (M z) μ).mp hμ
      have hμ_le_R : ‖μ‖ ≤ R_max := le_trans (norm_le_of_monic_isRoot
        (Matrix.charpoly_monic (M z)) n (by rw [Matrix.charpoly_natDegree_eq_dim]) hrootμ)
        (max_le_max_left _ hzB.le)
      by_cases hμ_r₁ : ‖μ‖ < r₁
      · exact lt_trans hμ_r₁ hlam_gt_r₁
      push Not at hμ_r₁
      have hμ_ball : μ ∈ Metric.ball lam₀ δ := by
        by_contra hnot
        exact hzK μ ⟨hμ_r₁, hμ_le_R, by simpa [Metric.mem_ball, dist_eq_norm] using hnot⟩ hrootμ
      have hq_ne : (q z).eval μ ≠ 0 :=
        hUV₁ (Set.mk_mem_prod hzU₁ (hδ₀_sub (Metric.ball_subset_ball (min_le_left _ _) hμ_ball)))
      have hlam_root : (M z).charpoly.eval (lam z) = 0 := (hspec_root (M z) (lam z)).mp hmemz
      have hfac : (M z).charpoly.eval μ = (μ - lam z) * (q z).eval μ := by
        have hdiv := Polynomial.modByMonic_add_div (M z).charpoly (X - C (lam z))
        rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hlam_root, map_zero, zero_add] at hdiv
        rw [← show q z = (M z).charpoly /ₘ (X - C (lam z)) by simp [q, hlam_root]] at hdiv
        simpa [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          using (congrArg (Polynomial.eval μ) hdiv).symm
      have hev0 : (M z).charpoly.eval μ = 0 := hrootμ
      rw [hfac, mul_eq_zero] at hev0
      exact absurd (sub_eq_zero.mp (hev0.resolve_right hq_ne)) hne
    refine ⟨le_antisymm (spectralRadiusC_le_of_forall_mem_spectrum (norm_nonneg _) fun μ hμ ↦ ?_)
      (norm_le_spectralRadiusC hmemz), hmemz, hdom_z⟩
    by_cases hμ_eq : μ = lam z
    · rw [hμ_eq]
    · exact (hdom_z μ hμ hμ_eq).le

end PerturbationRho

end

end Papers.arxiv_2509_06715
