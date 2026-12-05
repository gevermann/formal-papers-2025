module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew M. Lin, Bing-Ze Lu, "Optimizing
   Mixed Quantum Channels via Projected Gradient Dynamics", arXiv:2506.21830,
   https://arxiv.org/abs/2506.21830, DOI: https://doi.org/10.1007/s11128-025-04995-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21830.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Invariant Preservation, Global Well-Posedness, Algorithm 1, and Monotonicity

This module proves invariance of the affine sum-to-one hyperplane and unitary manifold along the
projected gradient flow `\label{eq:dyflow}`, global forward existence and uniqueness, the
rank-dropping simplex event-restart algorithm, objective
monotonicity, the zero-dissipation equilibrium corollary, and a concrete
counterexample to the faulty partial-gradient-vanishing step in the proof of that corollary.

## Main declarations

* `Papers.arxiv_2506_21830.channelObjFDeriv` and `hasFDerivAt_channelObj_of_isHermitian`:
  Fréchet derivative of `channelObj` on `(Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)`.
* `Papers.arxiv_2506_21830.isDescentFlowSolution_sum_p_const`,
  `isDescentFlowSolution_unitary_mem`, `isDescentFlowSolution_unitary_norm`, and
  `existsUnique_globalForward_flow`: invariant preservation and global forward
  existence and uniqueness on `[0, ∞)`.
* `Papers.arxiv_2506_21830.stdSimplexSet`,
  `Papers.arxiv_2506_21830.dropZeroWeight_channelObj`,
  `Papers.arxiv_2506_21830.IsRestartReachable`, and
  `Papers.arxiv_2506_21830.algorithm1_terminates`: finite-step rank-dropping restart procedure.
* `Papers.arxiv_2506_21830.hasDerivWithinAt_channelObj_along_flow`,
  `Papers.arxiv_2506_21830.channelObj_antitone_along_flow`,
  `Papers.arxiv_2506_21830.channelObj_deriv_eq_zero_iff_flowField_eq_zero`, and
  `Papers.arxiv_2506_21830.exists_counterexample_coral_proof_p`: dissipation identity,
  monotonicity, equilibrium characterization, and proof-step counterexample.

## Source correspondence

* `\label{eq:sumto1}`, `\label{eq:dyflow}` (`main0303.tex:253-271`):
  `isDescentFlowSolution_sum_p_const`, `isDescentFlowSolution_unitary_mem`,
  `isDescentFlowSolution_unitary_norm`, `existsUnique_globalForward_flow`.
* `\label{alg:modified_descent}` (`main0303.tex:275-290`): `stdSimplexSet`,
  `dropZeroWeight_mixedUnitaryChannel`, `dropZeroWeight_channelObj`,
  `dropZeroWeight_mem_stdSimplex`, `IsRestartReachable`,
  `flow_firstSimplexExit_or_forever`, `algorithm1_terminates`.
* `\label{thm:conv}`, `\label{eq:normdudt}`
  (`main0303.tex:300-439`): `hasDerivWithinAt_channelObj_along_flow`,
  `channelObj_deriv_nonpos_along_flow`, `channelObj_antitone_along_flow`,
  `channelObj_deriv_eq_zero_iff_flowField_eq_zero`, `exists_counterexample_coral_proof_p`.

## Formalization Notes

* `main0303.tex:347` and `main0303.tex:438`: the proof of the corollary to `\label{thm:conv}`
  erroneously claims `-(∑ ℓ, g ℓ ^ 2 - (1 / r) (∑ ℓ, g ℓ) ^ 2) ≤ -(1 - 1 / r) ∑ ℓ, g ℓ ^ 2`
  and deduces `∂f/∂p_ℓ = 0` from `∑ k, (∂f/∂p_k) (dp_k/dt) = 0`. Both claims fail for `r = 2`,
  `g = ![1, 1]` (`exists_counterexample_coral_proof_p`), though the corollary statement itself holds
  (`channelObj_deriv_eq_zero_iff_flowField_eq_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21830

open Complex Filter Finset Matrix Set Topology
open scoped Matrix.Norms.Frobenius ComplexConjugate ComplexOrder InnerProductSpace

/-! ### Real Frobenius sum lemmas and continuous linear/bilinear building blocks -/

section SmoothAndFDeriv

/-- Linearity of `realFrobInner` over finite sums in the left argument. -/
theorem realFrobInner_sum_left {ι m n : Type*} [Fintype m] [Fintype n] (s : Finset ι)
    (A : ι → Matrix m n ℂ) (B : Matrix m n ℂ) :
    realFrobInner (∑ i ∈ s, A i) B = ∑ i ∈ s, realFrobInner (A i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, realFrobInner_add_left, ih, Finset.sum_insert ha]

/-- Linearity of `realFrobInner` over finite sums in the right argument. -/
theorem realFrobInner_sum_right {ι m n : Type*} [Fintype m] [Fintype n] (s : Finset ι)
    (A : Matrix m n ℂ) (B : ι → Matrix m n ℂ) :
    realFrobInner A (∑ i ∈ s, B i) = ∑ i ∈ s, realFrobInner A (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, realFrobInner_add_right, ih, Finset.sum_insert ha]

/-- Cauchy–Schwarz bound for the real Frobenius inner product. -/
theorem norm_realFrobInner_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    ‖realFrobInner A B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [Real.norm_eq_abs, realFrobInner_def]
  exact (Complex.abs_re_le_norm ⟪A, B⟫_ℂ).trans (norm_inner_le_norm A B)

private def conjTransposeCLM {n : ℕ} :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.mkContinuous
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun c A ↦ by
        rw [RingHom.id_apply, ← Complex.coe_smul, Matrix.conjTranspose_smul,
          Complex.star_def, Complex.conj_ofReal, Complex.coe_smul] }
    1 fun A ↦ by change ‖Aᴴ‖ ≤ 1 * ‖A‖; rw [one_mul, Matrix.frobenius_norm_conjTranspose]

private lemma conjTransposeCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    conjTransposeCLM A = Aᴴ := rfl

private def matrixMulRightCLM {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A * B
      map_add' := fun A₁ A₂ ↦ Matrix.add_mul A₁ A₂ B
      map_smul' := fun c A ↦ by
        rw [RingHom.id_apply, ← Complex.coe_smul, Matrix.smul_mul, Complex.coe_smul] }
    ‖B‖ fun A ↦ by change ‖A * B‖ ≤ ‖B‖ * ‖A‖; rw [mul_comm]; exact Matrix.frobenius_norm_mul A B

private lemma matrixMulRightCLM_apply {n : ℕ} (B A : Matrix (Fin n) (Fin n) ℂ) :
    matrixMulRightCLM B A = A * B := rfl

private def realSmulMatrixRightCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ (c : ℂ) • A
      map_add' := fun c₁ c₂ ↦ by rw [Complex.ofReal_add, add_smul]
      map_smul' := fun d c ↦ by
        rw [RingHom.id_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul, ← Complex.coe_smul] }
    ‖A‖ fun c ↦ by change ‖(c : ℂ) • A‖ ≤ ‖A‖ * ‖c‖; rw [Complex.coe_smul, norm_smul, mul_comm]

private lemma realSmulMatrixRightCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) :
    realSmulMatrixRightCLM A c = (c : ℂ) • A := rfl

private def matrixMulBilinear {n : ℕ} :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun B ↦ A * B
          map_add' := Matrix.mul_add A
          map_smul' := fun c B ↦ by
            rw [RingHom.id_apply, ← Complex.coe_smul, Matrix.mul_smul, Complex.coe_smul] }
      map_add' := fun A₁ A₂ ↦ LinearMap.ext fun B ↦ Matrix.add_mul A₁ A₂ B
      map_smul' := fun c A ↦ LinearMap.ext fun B ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [← Complex.coe_smul, Matrix.smul_mul, Complex.coe_smul] }
    1 fun A B ↦ by change ‖A * B‖ ≤ 1 * ‖A‖ * ‖B‖; rw [one_mul]; exact Matrix.frobenius_norm_mul A B

private lemma matrixMulBilinear_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    matrixMulBilinear A B = A * B := rfl

private def realFrobInnerBilinear {n : ℕ} :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun B ↦ realFrobInner A B
          map_add' := realFrobInner_add_right A
          map_smul' := fun c B ↦ realFrobInner_smul_real_right c A B }
      map_add' := fun A₁ A₂ ↦ LinearMap.ext fun B ↦ realFrobInner_add_left A₁ A₂ B
      map_smul' := fun c A ↦ LinearMap.ext fun B ↦ realFrobInner_smul_real_left c A B }
    1 fun A B ↦ by
      change ‖realFrobInner A B‖ ≤ 1 * ‖A‖ * ‖B‖
      rw [one_mul]
      exact norm_realFrobInner_le A B

private lemma realFrobInnerBilinear_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    realFrobInnerBilinear A B = realFrobInner A B := rfl

private def realSmulMatrixBilinear {n : ℕ} :
    ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun c ↦
        { toFun := fun A ↦ (c : ℂ) • A
          map_add' := fun A B ↦ smul_add (c : ℂ) A B
          map_smul' := fun d A ↦ by
            rw [RingHom.id_apply, ← Complex.coe_smul, ← Complex.coe_smul, smul_comm] }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun A ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Complex.ofReal_add,
          add_smul]
      map_smul' := fun d c ↦ LinearMap.ext fun A ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, Complex.ofReal_mul, mul_smul, ← Complex.coe_smul] }
    1 fun c A ↦ by
      change ‖(c : ℂ) • A‖ ≤ 1 * ‖c‖ * ‖A‖
      rw [one_mul, Complex.coe_smul, norm_smul]

private lemma realSmulMatrixBilinear_apply {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    realSmulMatrixBilinear c A = (c : ℂ) • A := rfl

private def skewPartCLM {n : ℕ} :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.mkContinuous
    { toFun := skewPart
      map_add' := skewPart_add
      map_smul' := fun c A ↦ by
        rw [RingHom.id_apply, ← Complex.coe_smul, skewPart_smul_real, Complex.coe_smul] }
    1 fun A ↦ by
      change ‖skewPart A‖ ≤ 1 * ‖A‖
      rw [one_mul, skewPart_def]
      calc ‖(1 / 2 : ℂ) • (A - Aᴴ)‖
          = ‖(1 / 2 : ℂ)‖ * ‖A - Aᴴ‖ := norm_smul _ _
        _ ≤ (1 / 2 : ℝ) * (‖A‖ + ‖Aᴴ‖) := by
            rw [show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
            exact mul_le_mul_of_nonneg_left (norm_sub_le A Aᴴ) (by norm_num)
        _ = ‖A‖ := by rw [Matrix.frobenius_norm_conjTranspose]; ring

private lemma skewPartCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    skewPartCLM A = skewPart A := rfl

private def prodProjP {n r : ℕ} (k : Fin r) :
    ((Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.1 k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by
      change ‖x.1 k‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact (norm_le_pi_norm x.1 k).trans (le_max_left _ _)

private def prodProjU {n r : ℕ} (k : Fin r) :
    ((Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.2 k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by
      change ‖x.2 k‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact (norm_le_pi_norm x.2 k).trans (le_max_right _ _)

private lemma hasDerivWithinAt_matrix_mul {n : ℕ}
    {A B : ℝ → Matrix (Fin n) (Fin n) ℂ} {A' B' : Matrix (Fin n) (Fin n) ℂ}
    {S : Set ℝ} {t : ℝ} (hA : HasDerivWithinAt A A' S t) (hB : HasDerivWithinAt B B' S t) :
    HasDerivWithinAt (fun s ↦ A s * B s) (A t * B' + A' * B t) S t := by
  have h1 : HasDerivWithinAt (fun s ↦ matrixMulBilinear (A s) (B s))
      (matrixMulBilinear.isBoundedBilinearMap.deriv (A t, B t) (A', B')) S t := by
    exact (matrixMulBilinear.isBoundedBilinearMap.hasFDerivAt
      (A t, B t)).comp_hasDerivWithinAt t (hA.prodMk hB)
  exact h1

private lemma hasDerivWithinAt_realFrobInner {n : ℕ}
    {A B : ℝ → Matrix (Fin n) (Fin n) ℂ} {A' B' : Matrix (Fin n) (Fin n) ℂ}
    {S : Set ℝ} {t : ℝ} (hA : HasDerivWithinAt A A' S t) (hB : HasDerivWithinAt B B' S t) :
    HasDerivWithinAt (fun s ↦ realFrobInner (A s) (B s))
      (realFrobInner (A t) B' + realFrobInner A' (B t)) S t := by
  have h1 : HasDerivWithinAt (fun s ↦ realFrobInnerBilinear (A s) (B s))
      (realFrobInnerBilinear.isBoundedBilinearMap.deriv (A t, B t) (A', B')) S t := by
    exact (realFrobInnerBilinear.isBoundedBilinearMap.hasFDerivAt
      (A t, B t)).comp_hasDerivWithinAt t (hA.prodMk hB)
  exact h1

private lemma hasDerivWithinAt_conjTranspose {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {A' : Matrix (Fin n) (Fin n) ℂ}
    {S : Set ℝ} {t : ℝ} (hA : HasDerivWithinAt A A' S t) :
    HasDerivWithinAt (fun s ↦ (A s)ᴴ) A'ᴴ S t :=
  (conjTransposeCLM.hasFDerivAt (x := A t)).comp_hasDerivWithinAt t hA

private lemma hasFDerivAt_matrix_mul {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u v : X → Matrix (Fin n) (Fin n) ℂ} {u' v' : X →L[ℝ] Matrix (Fin n) (Fin n) ℂ} {x : X}
    (hu : HasFDerivAt u u' x) (hv : HasFDerivAt v v' x) :
    HasFDerivAt (fun y ↦ u y * v y)
      ((matrixMulBilinear (u x)).comp v' + (matrixMulRightCLM (v x)).comp u') x := by
  have h1 : HasFDerivAt (fun y ↦ matrixMulBilinear (u y) (v y))
      ((matrixMulBilinear.isBoundedBilinearMap.deriv (u x, v x)).comp (u'.prod v')) x := by
    exact (matrixMulBilinear.isBoundedBilinearMap.hasFDerivAt (u x, v x)).comp x (hu.prodMk hv)
  exact h1.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

private lemma hasFDerivAt_realSmulMatrix {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c : X → ℝ} {v : X → Matrix (Fin n) (Fin n) ℂ}
    {c' : X →L[ℝ] ℝ} {v' : X →L[ℝ] Matrix (Fin n) (Fin n) ℂ} {x : X}
    (hc : HasFDerivAt c c' x) (hv : HasFDerivAt v v' x) :
    HasFDerivAt (fun y ↦ (c y : ℂ) • v y)
      ((realSmulMatrixBilinear (c x)).comp v' + (realSmulMatrixRightCLM (v x)).comp c') x := by
  have h1 : HasFDerivAt (fun y ↦ realSmulMatrixBilinear (c y) (v y))
      ((realSmulMatrixBilinear.isBoundedBilinearMap.deriv (c x, v x)).comp (c'.prod v')) x := by
    exact (realSmulMatrixBilinear.isBoundedBilinearMap.hasFDerivAt (c x, v x)).comp x (hc.prodMk hv)
  exact h1.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

private lemma hasFDerivAt_realFrobInner_self {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : X → Matrix (Fin n) (Fin n) ℂ} {u' : X →L[ℝ] Matrix (Fin n) (Fin n) ℂ} {x : X}
    (hu : HasFDerivAt u u' x) :
    HasFDerivAt (fun y ↦ realFrobInner (u y) (u y))
      ((2 : ℝ) • ((realFrobInnerBilinear (u x)).comp u')) x := by
  have h1 : HasFDerivAt (fun y ↦ realFrobInnerBilinear (u y) (u y))
      ((realFrobInnerBilinear.isBoundedBilinearMap.deriv (u x, u x)).comp (u'.prod u')) x := by
    exact (realFrobInnerBilinear.isBoundedBilinearMap.hasFDerivAt (u x, u x)).comp x (hu.prodMk hu)
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  change realFrobInner (u x) (u' h) + realFrobInner (u' h) (u x) = 2 * realFrobInner (u x) (u' h)
  rw [realFrobInner_comm (u' h) (u x), two_mul]

private lemma contDiff_clm_bilinear {X E F G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {u : X → E} {v : X → F}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 (fun x ↦ B (u x) (v x)) :=
  B.isBoundedBilinearMap.contDiff.comp (hu.prodMk hv)

private lemma contDiff_flowField {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) :
    ContDiff ℝ 1 (flowField (n := n) (r := r) ρ σ) := by
  have hpProj : ∀ k : Fin r, ContDiff ℝ 1
      (fun x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) ↦ x.1 k) :=
    fun k ↦ (prodProjP k).contDiff
  have huProj : ∀ k : Fin r, ContDiff ℝ 1
      (fun x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) ↦ x.2 k) :=
    fun k ↦ (prodProjU k).contDiff
  have hconjTerm : ∀ j, ContDiff ℝ 1
      (fun x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) ↦
        (x.1 j : ℂ) • (x.2 j * ρ * (x.2 j)ᴴ)) := fun j ↦
    contDiff_clm_bilinear realSmulMatrixBilinear (hpProj j)
      (contDiff_clm_bilinear matrixMulBilinear
        (contDiff_clm_bilinear matrixMulBilinear (huProj j) (contDiff_const (c := ρ)))
        (conjTransposeCLM.contDiff.comp (huProj j)))
  have hrem : ∀ k, ContDiff ℝ 1
      (fun x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) ↦
        channelRemainder ρ x.1 x.2 k) := fun k ↦ by
    simpa only [channelRemainder_def] using
      ContDiff.sum fun j (_ : j ∈ Finset.univ.erase k) ↦ hconjTerm j
  have hgradP : ∀ k, ContDiff ℝ 1
      (fun x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) ↦
        paperGradP ρ σ x.1 x.2 k) := fun k ↦ by
    have h1 := contDiff_clm_bilinear realFrobInnerBilinear
      ((hrem k).sub (contDiff_const (c := σ)))
      (contDiff_clm_bilinear matrixMulBilinear
        (contDiff_clm_bilinear matrixMulBilinear (huProj k) (contDiff_const (c := ρ)))
        (conjTransposeCLM.contDiff.comp (huProj k)))
    have hfun : (fun x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) ↦
        paperGradP ρ σ x.1 x.2 k) = fun x ↦
        realFrobInnerBilinear (channelRemainder ρ x.1 x.2 k - σ)
          (matrixMulBilinear (matrixMulBilinear (x.2 k) ρ) (conjTransposeCLM (x.2 k))) +
        x.1 k * ‖ρ‖ ^ 2 := by
      ext x
      rw [paperGradP_def, realFrobInnerBilinear_apply, matrixMulBilinear_apply,
        matrixMulBilinear_apply, conjTransposeCLM_apply]
    rw [hfun]
    exact h1.add ((hpProj k).mul (contDiff_const (c := ‖ρ‖ ^ 2)))
  have hgradU : ∀ k, ContDiff ℝ 1
      (fun x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) ↦
        paperGradU ρ σ x.1 x.2 k) := fun k ↦ by
    have h1 := contDiff_clm_bilinear matrixMulBilinear
      (contDiff_clm_bilinear matrixMulBilinear ((hrem k).sub (contDiff_const (c := σ)))
        (huProj k))
      (contDiff_const (c := ρ))
    have h2 := contDiff_clm_bilinear realSmulMatrixBilinear
      ((contDiff_const (c := (2 : ℝ))).mul (hpProj k)) h1
    have hfun : (fun x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) ↦
        paperGradU ρ σ x.1 x.2 k) = fun x ↦
        realSmulMatrixBilinear (2 * x.1 k)
          (matrixMulBilinear (matrixMulBilinear (channelRemainder ρ x.1 x.2 k - σ) (x.2 k)) ρ) := by
      ext x
      rw [paperGradU_def, realSmulMatrixBilinear_apply, matrixMulBilinear_apply,
        matrixMulBilinear_apply, smul_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [hfun]; exact h2
  have hflowP : ContDiff ℝ 1
      (fun x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) ↦ flowFieldP ρ σ x.1 x.2) :=
    contDiff_pi.2 fun k ↦ by
      have hsum : ContDiff ℝ 1
          (fun x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) ↦
            ∑ ℓ, paperGradP ρ σ x.1 x.2 ℓ) :=
        ContDiff.sum fun ℓ _ ↦ hgradP ℓ
      simpa only [flowFieldP_def] using
        (hgradP k).neg.add ((contDiff_const (c := (r : ℝ)⁻¹)).mul hsum)
  have hflowU : ContDiff ℝ 1
      (fun x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) ↦ flowFieldU ρ σ x.1 x.2) :=
    contDiff_pi.2 fun k ↦ by
      have hprod := contDiff_clm_bilinear matrixMulBilinear (huProj k).neg
        (skewPartCLM.contDiff.comp (contDiff_clm_bilinear matrixMulBilinear
          (conjTransposeCLM.contDiff.comp (huProj k)) (hgradU k)))
      have hfun : (fun x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) ↦
          flowFieldU ρ σ x.1 x.2 k) = fun x ↦
          matrixMulBilinear (-(x.2 k))
            (skewPartCLM (matrixMulBilinear (conjTransposeCLM (x.2 k))
              (paperGradU ρ σ x.1 x.2 k))) := by
        ext x
        rw [flowFieldU_def, matrixMulBilinear_apply, skewPartCLM_apply, matrixMulBilinear_apply,
          conjTransposeCLM_apply, neg_mul]
      rw [hfun]; exact hprod
  have hfun : flowField (n := n) (r := r) ρ σ =
      fun x ↦ (flowFieldP ρ σ x.1 x.2, flowFieldU ρ σ x.1 x.2) := by
    ext x <;> rw [flowField_def]
  rw [hfun]; exact hflowP.prodMk hflowU

/-- Linearized Fréchet differential of `channelObj ρ σ` at `(p, U)` for Hermitian `ρ, σ`. -/
def channelObjFDeriv {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    ((Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) →L[ℝ] ℝ :=
  ∑ k : Fin r,
    (realFrobInner (mixedUnitaryChannel p U ρ - σ) (U k * ρ * (U k)ᴴ)) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) k).comp
        (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin r → Matrix (Fin n) (Fin n) ℂ)) +
  ∑ k : Fin r,
    (LinearMap.mkContinuous
      { toFun := fun B ↦
          realFrobInner ((2 * p k : ℂ) • ((mixedUnitaryChannel p U ρ - σ) * U k * ρ)) B
        map_add' := realFrobInner_add_right _
        map_smul' := fun c B ↦ realFrobInner_smul_real_right c _ B }
      ‖(2 * p k : ℂ) • ((mixedUnitaryChannel p U ρ - σ) * U k * ρ)‖
      (fun B ↦ norm_realFrobInner_le _ B)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ Matrix (Fin n) (Fin n) ℂ) k).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin r → Matrix (Fin n) (Fin n) ℂ)))

/-- Definitional formula for `channelObjFDeriv`. -/
theorem channelObjFDeriv_def {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    channelObjFDeriv ρ σ p U =
      ∑ k : Fin r,
        (realFrobInner (mixedUnitaryChannel p U ρ - σ) (U k * ρ * (U k)ᴴ)) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) k).comp
            (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin r → Matrix (Fin n) (Fin n) ℂ)) +
      ∑ k : Fin r,
        (LinearMap.mkContinuous
          { toFun := fun B ↦
              realFrobInner ((2 * p k : ℂ) • ((mixedUnitaryChannel p U ρ - σ) * U k * ρ)) B
            map_add' := realFrobInner_add_right _
            map_smul' := fun c B ↦ realFrobInner_smul_real_right c _ B }
          ‖(2 * p k : ℂ) • ((mixedUnitaryChannel p U ρ - σ) * U k * ρ)‖
          (fun B ↦ norm_realFrobInner_le _ B)).comp
          ((ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin r ↦ Matrix (Fin n) (Fin n) ℂ) k).comp
            (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin r → Matrix (Fin n) (Fin n) ℂ))) := by
  rfl

/-- Evaluation formula for `channelObjFDeriv`. -/
@[simp]
theorem channelObjFDeriv_apply {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ)
    (v : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    channelObjFDeriv ρ σ p U v =
      ∑ k : Fin r,
        v.1 k * realFrobInner (mixedUnitaryChannel p U ρ - σ) (U k * ρ * (U k)ᴴ) +
      ∑ k : Fin r,
        realFrobInner ((2 * p k : ℂ) • ((mixedUnitaryChannel p U ρ - σ) * U k * ρ)) (v.2 k) := by
  rw [channelObjFDeriv_def]
  simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma realFrobInner_residual_term_deriv {n : ℕ} {ρ R : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.IsHermitian) (hR : R.IsHermitian) (p : ℝ) (U dU : Matrix (Fin n) (Fin n) ℂ) :
    realFrobInner R ((p : ℂ) • (dU * ρ * Uᴴ + U * ρ * dUᴴ)) =
      realFrobInner ((2 * p : ℂ) • (R * U * ρ)) dU := by
  have h1 : (U * ρ * dUᴴ)ᴴ = dU * ρ * Uᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hρ.eq, Matrix.mul_assoc]
  have h2 : realFrobInner R (U * ρ * dUᴴ) = realFrobInner R (dU * ρ * Uᴴ) := by
    calc realFrobInner R (U * ρ * dUᴴ)
        = realFrobInner Rᴴ (U * ρ * dUᴴ)ᴴ := (realFrobInner_conjTranspose _ _).symm
      _ = realFrobInner R (dU * ρ * Uᴴ) := by rw [hR.eq, h1]
  have h3 : realFrobInner R (dU * ρ * Uᴴ) = realFrobInner (R * U * ρ) dU := by
    rw [realFrobInner_comm R (dU * ρ * Uᴴ), Matrix.mul_assoc dU ρ Uᴴ, realFrobInner_mul_right,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρ.eq, Matrix.mul_assoc,
      realFrobInner_comm]
  rw [realFrobInner_ofReal_smul_right, realFrobInner_add_right, h2, h3, ← two_mul,
    ← mul_assoc, mul_comm p 2, ← realFrobInner_ofReal_smul_left (2 * p)]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]

private lemma hasFDerivAt_channelObj_aux {n r : ℕ} {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (projP : Fin r → X →L[ℝ] ℝ) (projU : Fin r → X →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (x₀ : X) (D : X →L[ℝ] ℝ)
    (hD : ∀ v : X, D v =
      ∑ k : Fin r,
        projP k v *
          realFrobInner (mixedUnitaryChannel (fun k ↦ projP k x₀) (fun k ↦ projU k x₀) ρ - σ)
            (projU k x₀ * ρ * (projU k x₀)ᴴ) +
      ∑ k : Fin r,
        realFrobInner
          ((2 * projP k x₀ : ℂ) •
            ((mixedUnitaryChannel (fun k ↦ projP k x₀) (fun k ↦ projU k x₀) ρ - σ) *
              projU k x₀ * ρ))
          (projU k v)) :
    HasFDerivAt (fun x ↦ (1 / 2 : ℝ) *
        realFrobInner (mixedUnitaryChannel (fun k ↦ projP k x) (fun k ↦ projU k x) ρ - σ)
          (mixedUnitaryChannel (fun k ↦ projP k x) (fun k ↦ projU k x) ρ - σ))
      D x₀ := by
  let p : Fin r → ℝ := fun k ↦ projP k x₀
  let U : Fin r → Matrix (Fin n) (Fin n) ℂ := fun k ↦ projU k x₀
  let term : Fin r → X → Matrix (Fin n) (Fin n) ℂ :=
    fun k x ↦ (projP k x : ℂ) • (projU k x * ρ * (projU k x)ᴴ)
  let term' : Fin r → X →L[ℝ] Matrix (Fin n) (Fin n) ℂ := fun k ↦
    (realSmulMatrixBilinear (p k)).comp
      ((matrixMulBilinear (U k * ρ)).comp (conjTransposeCLM.comp (projU k)) +
       (matrixMulRightCLM (U k)ᴴ).comp ((matrixMulRightCLM ρ).comp (projU k))) +
    (realSmulMatrixRightCLM (U k * ρ * (U k)ᴴ)).comp (projP k)
  have hterm : ∀ k, HasFDerivAt (term k) (term' k) x₀ := fun k ↦ by
    have hp : HasFDerivAt (fun x ↦ projP k x) (projP k) x₀ := (projP k).hasFDerivAt
    have hu_adj : HasFDerivAt (fun x ↦ (projU k x)ᴴ) (conjTransposeCLM.comp (projU k)) x₀ :=
      (conjTransposeCLM.hasFDerivAt (x := U k)).comp x₀ (projU k).hasFDerivAt
    have hu_rho : HasFDerivAt (fun x ↦ projU k x * ρ)
        ((matrixMulRightCLM ρ).comp (projU k)) x₀ :=
      ((matrixMulRightCLM ρ).comp (projU k)).hasFDerivAt
    exact hasFDerivAt_realSmulMatrix hp (hasFDerivAt_matrix_mul hu_rho hu_adj)
  let Φ : X → Matrix (Fin n) (Fin n) ℂ :=
    fun x ↦ mixedUnitaryChannel (fun k ↦ projP k x) (fun k ↦ projU k x) ρ - σ
  have hΦ : HasFDerivAt Φ (∑ k : Fin r, term' k) x₀ := by
    have hsum := (HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k).sub_const σ
    refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    simp [Φ, mixedUnitaryChannel_def, term]
  have hhalf := (hasFDerivAt_realFrobInner_self hΦ).const_mul (1 / 2 : ℝ)
  refine hhalf.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [hD v]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, sum_apply,
    realFrobInnerBilinear_apply, smul_eq_mul]
  rw [← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul, realFrobInner_sum_right]
  have hR : (Φ x₀).IsHermitian := (mixedUnitaryChannel_isHermitian hρ p U).sub hσ
  have hsplit : ∀ k : Fin r,
      realFrobInner (Φ x₀) (term' k v) =
        projP k v * realFrobInner (Φ x₀) (U k * ρ * (U k)ᴴ) +
        realFrobInner ((2 * p k : ℂ) • (Φ x₀ * U k * ρ)) (projU k v) := fun k ↦ by
    have htv : term' k v =
        (projP k v : ℂ) • (U k * ρ * (U k)ᴴ) +
        (p k : ℂ) • (projU k v * ρ * (U k)ᴴ + U k * ρ * (projU k v)ᴴ) := by
      simp only [term', add_apply, ContinuousLinearMap.comp_apply, realSmulMatrixBilinear_apply,
        matrixMulBilinear_apply, conjTransposeCLM_apply, matrixMulRightCLM_apply,
        realSmulMatrixRightCLM_apply]
      rw [add_comm ((p k : ℂ) • _), add_comm (U k * ρ * (projU k v)ᴴ)]
    rw [htv, realFrobInner_add_right, realFrobInner_ofReal_smul_right,
      realFrobInner_residual_term_deriv hρ hR (p k) (U k) (projU k v)]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rfl

/-- Fréchet differentiability of `channelObj ρ σ` for Hermitian matrices `ρ, σ`. -/
theorem hasFDerivAt_channelObj_of_isHermitian {n r : ℕ} {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    HasFDerivAt (fun x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) ↦
        channelObj ρ σ x.1 x.2)
      (channelObjFDeriv ρ σ p U) (p, U) := by
  have hfun : (fun x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) ↦
      channelObj ρ σ x.1 x.2) = fun x ↦ (1 / 2 : ℝ) *
      realFrobInner (mixedUnitaryChannel (fun k ↦ prodProjP k x) (fun k ↦ prodProjU k x) ρ - σ)
        (mixedUnitaryChannel (fun k ↦ prodProjP k x) (fun k ↦ prodProjU k x) ρ - σ) := by
    ext x; rw [channelObj_def, realFrobInner_self, norm_sub_rev]; rfl
  rw [hfun]
  exact hasFDerivAt_channelObj_aux hρ hσ (prodProjP (n := n) (r := r))
    (prodProjU (n := n) (r := r)) (p, U) (channelObjFDeriv ρ σ p U)
    (fun v ↦ channelObjFDeriv_apply ρ σ p U v)

end SmoothAndFDeriv

/-! ### Invariant preservation and global forward well-posedness -/

section InvariantsAndGlobalFlow

private lemma hasDerivWithinAt_fst {n r : ℕ}
    {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    {S : Set ℝ} {t : ℝ} (hγt : HasDerivWithinAt γ (flowField ρ σ (γ t)) S t) :
    HasDerivWithinAt (fun s ↦ (γ s).1) (flowFieldP ρ σ (γ t).1 (γ t).2) S t := by
  have h := (ContinuousLinearMap.fst ℝ (Fin r → ℝ)
    (Fin r → Matrix (Fin n) (Fin n) ℂ)).hasFDerivAt.comp_hasDerivWithinAt t hγt
  change HasDerivWithinAt (fun s ↦ (γ s).1) (flowField ρ σ (γ t)).1 S t at h
  rwa [flowField_fst] at h

private lemma hasDerivWithinAt_snd {n r : ℕ}
    {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    {S : Set ℝ} {t : ℝ} (hγt : HasDerivWithinAt γ (flowField ρ σ (γ t)) S t) :
    HasDerivWithinAt (fun s ↦ (γ s).2) (flowFieldU ρ σ (γ t).1 (γ t).2) S t := by
  have h := (ContinuousLinearMap.snd ℝ (Fin r → ℝ)
    (Fin r → Matrix (Fin n) (Fin n) ℂ)).hasFDerivAt.comp_hasDerivWithinAt t hγt
  change HasDerivWithinAt (fun s ↦ (γ s).2) (flowField ρ σ (γ t)).2 S t at h
  rwa [flowField_snd] at h

private lemma sum_p_const_of_Icc {n r : ℕ} (hr : 0 < r)
    {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    {t : ℝ} (ht : 0 ≤ t)
    (hγ : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt γ (flowField ρ σ (γ s)) (Icc (0 : ℝ) t) s) :
    ∑ k : Fin r, (γ t).1 k = ∑ k : Fin r, (γ 0).1 k := by
  rcases eq_or_lt_of_le ht with rfl | h0t
  · rfl
  · refine (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun s ↦ ∑ k : Fin r, (γ s).1 k) ?_ ?_ ⟨ht, le_rfl⟩ ⟨le_rfl, ht⟩
    · intro s hs
      have hp := hasDerivWithinAt_pi.1 (hasDerivWithinAt_fst (hγ s hs))
      exact (HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ ↦ hp k).differentiableWithinAt
    · intro s hs
      have hp := hasDerivWithinAt_pi.1 (hasDerivWithinAt_fst (hγ s hs))
      have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ ↦ hp k
      rw [sum_flowFieldP_eq_zero hr] at hsum
      rw [hsum.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc h0t s hs),
        ContinuousLinearMap.toSpanSingleton_zero]

/-- Sum-to-constant invariance of the simplex weights along `IsDescentFlowSolution`
(`\label{eq:sumto1}`, `r ≥ 1`). -/
theorem isDescentFlowSolution_sum_p_const {n r : ℕ} (hr : 0 < r)
    {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    (hγ : IsDescentFlowSolution ρ σ (Ici 0) γ) :
    ∀ t ∈ Ici (0 : ℝ), ∑ k : Fin r, (γ t).1 k = ∑ k : Fin r, (γ 0).1 k := by
  intro t ht
  rw [isDescentFlowSolution_def] at hγ
  exact sum_p_const_of_Icc hr ht fun s hs ↦ (hγ s hs.1).mono Icc_subset_Ici_self

private lemma hasDerivWithinAt_unitaryError_eq_zero {n r : ℕ}
    {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    {S : Set ℝ} {t : ℝ} (k : Fin r)
    (hγt : HasDerivWithinAt γ (flowField ρ σ (γ t)) S t) :
    HasDerivWithinAt (fun s ↦ ‖((γ s).2 k)ᴴ * (γ s).2 k - 1‖ ^ 2) 0 S t := by
  let U : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s ↦ (γ s).2 k
  let U' : Matrix (Fin n) (Fin n) ℂ := flowFieldU ρ σ (γ t).1 (γ t).2 k
  have hU : HasDerivWithinAt U U' S t := (hasDerivWithinAt_pi.1 (hasDerivWithinAt_snd hγt)) k
  have hM : HasDerivWithinAt (fun s ↦ (U s)ᴴ * U s - 1) ((U t)ᴴ * U' + U'ᴴ * U t) S t :=
    (hasDerivWithinAt_matrix_mul (hasDerivWithinAt_conjTranspose hU) hU).sub_const 1
  have hnorm := hasDerivWithinAt_realFrobInner hM hM
  have hfun : (fun s ↦ ‖((γ s).2 k)ᴴ * (γ s).2 k - 1‖ ^ 2) =
      fun s ↦ realFrobInner ((U s)ᴴ * U s - 1) ((U s)ᴴ * U s - 1) := by
    ext s; rw [realFrobInner_self]
  rw [hfun]
  refine hnorm.congr_deriv ?_
  let M : Matrix (Fin n) (Fin n) ℂ := (U t)ᴴ * U t - 1
  let S_k : Matrix (Fin n) (Fin n) ℂ := skewPart ((U t)ᴴ * paperGradU ρ σ (γ t).1 (γ t).2 k)
  have hS_skew : S_kᴴ = -S_k := skewPart_conjTranspose _
  have hU'_eq : U' = -(U t * S_k) := by dsimp [U', S_k]; rw [flowFieldU_def, neg_mul]
  have hU'_adj : U'ᴴ = S_k * (U t)ᴴ := by
    rw [hU'_eq, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, hS_skew, neg_mul, neg_neg]
  have hM'_eq : (U t)ᴴ * U' + U'ᴴ * U t = S_k * M - M * S_k := by
    rw [hU'_adj, hU'_eq, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_assoc S_k (U t)ᴴ (U t)]
    have hUU : (U t)ᴴ * U t = M + 1 := by simp [M]
    rw [hUU, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  have hterm1 : realFrobInner M (S_k * M) = 0 := by
    have hMM : (M * Mᴴ).IsHermitian := by
      change (M * Mᴴ)ᴴ = M * Mᴴ; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [realFrobInner_comm M (S_k * M), realFrobInner_mul_right, realFrobInner_comm S_k (M * Mᴴ),
      realFrobInner_hermitian_skewHermitian hMM hS_skew]
  have hterm2 : realFrobInner M (M * S_k) = 0 := by
    have hMM : (Mᴴ * M).IsHermitian := by
      change (Mᴴ * M)ᴴ = Mᴴ * M; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [realFrobInner_comm M (M * S_k), realFrobInner_mul_left, realFrobInner_comm S_k (Mᴴ * M),
      realFrobInner_hermitian_skewHermitian hMM hS_skew]
  have hzero : realFrobInner M ((U t)ᴴ * U' + U'ᴴ * U t) = 0 := by
    rw [hM'_eq, realFrobInner_sub_right, hterm1, hterm2, sub_zero]
  rw [realFrobInner_comm ((U t)ᴴ * U' + U'ᴴ * U t) M]
  change realFrobInner M ((U t)ᴴ * U' + U'ᴴ * U t) +
    realFrobInner M ((U t)ᴴ * U' + U'ᴴ * U t) = 0
  rw [hzero, add_zero]

/-- Identical vanishing of `d/dt ‖U_k(t)‖_F^2` along `IsDescentFlowSolution`
(`main0303.tex:269`). -/
theorem hasDerivWithinAt_norm_sq_U_eq_zero {n r : ℕ}
    {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    {S : Set ℝ} {t : ℝ} (k : Fin r)
    (hγt : HasDerivWithinAt γ (flowField ρ σ (γ t)) S t) :
    HasDerivWithinAt (fun s ↦ ‖(γ s).2 k‖ ^ 2) 0 S t := by
  let U : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s ↦ (γ s).2 k
  let U' : Matrix (Fin n) (Fin n) ℂ := flowFieldU ρ σ (γ t).1 (γ t).2 k
  have hU : HasDerivWithinAt U U' S t := (hasDerivWithinAt_pi.1 (hasDerivWithinAt_snd hγt)) k
  have hnorm := hasDerivWithinAt_realFrobInner hU hU
  have hfun : (fun s ↦ ‖(γ s).2 k‖ ^ 2) = fun s ↦ realFrobInner (U s) (U s) := by
    ext s; rw [realFrobInner_self]
  rw [hfun]
  refine hnorm.congr_deriv ?_
  let S_k : Matrix (Fin n) (Fin n) ℂ := skewPart ((U t)ᴴ * paperGradU ρ σ (γ t).1 (γ t).2 k)
  have hU'_eq : U' = -(U t * S_k) := by dsimp [U', S_k]; rw [flowFieldU_def, neg_mul]
  have hUU : ((U t)ᴴ * U t).IsHermitian := by
    change ((U t)ᴴ * U t)ᴴ = (U t)ᴴ * U t
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hzero : realFrobInner (U t) U' = 0 := by
    rw [hU'_eq, realFrobInner_neg_right, realFrobInner_comm, realFrobInner_mul_left,
      realFrobInner_comm S_k, realFrobInner_hermitian_skewHermitian hUU (skewPart_conjTranspose _),
      neg_zero]
  rw [realFrobInner_comm U' (U t), hzero, add_zero]

private lemma unitary_mem_of_Icc {n r : ℕ}
    {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    {t : ℝ} (ht : 0 ≤ t)
    (hγ : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt γ (flowField ρ σ (γ s)) (Icc (0 : ℝ) t) s)
    {k : Fin r} (hU₀ : (γ 0).2 k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (γ t).2 k ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  have herr_zero : ‖((γ t).2 k)ᴴ * (γ t).2 k - 1‖ ^ 2 = 0 := by
    have h1 : ((γ 0).2 k)ᴴ * (γ 0).2 k = 1 := by
      simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 hU₀
    rcases eq_or_lt_of_le ht with rfl | h0t
    · simp [h1]
    · have hconst := (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (f := fun s ↦ ‖((γ s).2 k)ᴴ * (γ s).2 k - 1‖ ^ 2)
        (fun s hs ↦ (hasDerivWithinAt_unitaryError_eq_zero k (hγ s hs)).differentiableWithinAt)
        (fun s hs ↦ by
          rw [(hasDerivWithinAt_unitaryError_eq_zero k (hγ s hs)).hasFDerivWithinAt.fderivWithin
            (uniqueDiffOn_Icc h0t s hs), ContinuousLinearMap.toSpanSingleton_zero])
        ⟨ht, le_rfl⟩ ⟨le_rfl, ht⟩
      simpa [h1] using hconst
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 herr_zero))

/-- Preservation of the unitary group constraint along `IsDescentFlowSolution`. -/
theorem isDescentFlowSolution_unitary_mem {n r : ℕ}
    {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    (hγ : IsDescentFlowSolution ρ σ (Ici 0) γ)
    {k : Fin r} (hU₀ : (γ 0).2 k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∀ t ∈ Ici (0 : ℝ), (γ t).2 k ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  intro t ht
  rw [isDescentFlowSolution_def] at hγ
  exact unitary_mem_of_Icc ht (fun s hs ↦ (hγ s hs.1).mono Icc_subset_Ici_self) hU₀

/-- Any unitary `n × n` complex matrix has Frobenius norm `√n`. -/
theorem norm_eq_sqrt_of_mem_unitaryGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ‖U‖ = Real.sqrt (n : ℝ) := by
  have hsq : ‖U‖ ^ 2 = (n : ℝ) := by
    have h1 : Uᴴ * U = 1 := by
      simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 hU
    rw [← realFrobInner_self, realFrobInner_eq_re_trace_conjTranspose_mul, h1, Matrix.trace_one,
      Fintype.card_fin, Complex.natCast_re]
  rw [← hsq, Real.sqrt_sq (norm_nonneg U)]

/-- Constant Frobenius norm `‖U_k(t)‖ = √n` along `IsDescentFlowSolution` starting in `U(n)`. -/
theorem isDescentFlowSolution_unitary_norm {n r : ℕ}
    {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    (hγ : IsDescentFlowSolution ρ σ (Ici 0) γ)
    {k : Fin r} (hU₀ : (γ 0).2 k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∀ t ∈ Ici (0 : ℝ), ‖(γ t).2 k‖ = Real.sqrt (n : ℝ) := fun t ht ↦
  norm_eq_sqrt_of_mem_unitaryGroup (isDescentFlowSolution_unitary_mem hγ hU₀ t ht)

private lemma realFrobInner_residual_conj_eq_paperGradP {n r : ℕ}
    (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    {U : Fin r → Matrix (Fin n) (Fin n) ℂ} {k : Fin r}
    (hUk : U k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    realFrobInner (mixedUnitaryChannel p U ρ - σ) (U k * ρ * (U k)ᴴ) =
      paperGradP ρ σ p U k := by
  have hsplit : mixedUnitaryChannel p U ρ - σ =
      (channelRemainder ρ p U k - σ) + (p k : ℂ) • (U k * ρ * (U k)ᴴ) := by
    rw [← channelRemainder_add_term ρ p U k]; abel
  rw [hsplit, realFrobInner_add_left, realFrobInner_ofReal_smul_left, realFrobInner_self,
    frobenius_norm_sq_conj_unitary_left hUk ρ, paperGradP_def]

private lemma sq_sum_abs_le_card_mul_sum_sq {r : ℕ} (p : Fin r → ℝ) :
    (∑ k : Fin r, |p k|) ^ 2 ≤ (r : ℝ) * ∑ k : Fin r, (p k) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
    (fun _ ↦ (1 : ℝ)) (fun k ↦ |p k|)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] using hcs

private lemma gronwall_rhs_bound_flowFieldP {n r : ℕ} (hr : 0 < r)
    (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    {U : Fin r → Matrix (Fin n) (Fin n) ℂ}
    (hUk : ∀ k : Fin r, U k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    2 * ∑ k : Fin r, p k * flowFieldP ρ σ p U k ≤
      (4 * (r : ℝ) * ‖ρ‖ ^ 2 + 4 * (r : ℝ) * ‖σ‖ * ‖ρ‖ + 1) * (∑ k : Fin r, (p k) ^ 2 + 1) := by
  have hconj : ∀ k : Fin r, ‖U k * ρ * (U k)ᴴ‖ = ‖ρ‖ := fun k ↦
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 (frobenius_norm_sq_conj_unitary_left (hUk k) ρ)
  have hchan : ‖mixedUnitaryChannel p U ρ - σ‖ ≤ ‖σ‖ + ‖ρ‖ * ∑ j : Fin r, |p j| := by
    calc ‖mixedUnitaryChannel p U ρ - σ‖
        ≤ ‖mixedUnitaryChannel p U ρ‖ + ‖σ‖ := norm_sub_le _ _
      _ ≤ (∑ j : Fin r, ‖(p j : ℂ) • (U j * ρ * (U j)ᴴ)‖) + ‖σ‖ := by
          rw [mixedUnitaryChannel_def]; gcongr; exact norm_sum_le _ _
      _ = ‖σ‖ + ‖ρ‖ * ∑ j : Fin r, |p j| := by
          have hterm : ∑ j : Fin r, ‖(p j : ℂ) • (U j * ρ * (U j)ᴴ)‖ =
              ∑ j : Fin r, |p j| * ‖ρ‖ := Finset.sum_congr rfl fun j _ ↦ by
            rw [Complex.coe_smul, norm_smul, Real.norm_eq_abs, hconj j]
          rw [hterm, ← Finset.sum_mul, add_comm, mul_comm]
  have hgp : ∀ ℓ : Fin r,
      |paperGradP ρ σ p U ℓ| ≤ ‖σ‖ * ‖ρ‖ + ‖ρ‖ ^ 2 * ∑ j : Fin r, |p j| := fun ℓ ↦ by
    rw [← realFrobInner_residual_conj_eq_paperGradP ρ σ p (hUk ℓ)]
    have hcs := norm_realFrobInner_le (mixedUnitaryChannel p U ρ - σ) (U ℓ * ρ * (U ℓ)ᴴ)
    rw [Real.norm_eq_abs, hconj ℓ] at hcs
    calc |realFrobInner (mixedUnitaryChannel p U ρ - σ) (U ℓ * ρ * (U ℓ)ᴴ)|
        ≤ ‖mixedUnitaryChannel p U ρ - σ‖ * ‖ρ‖ := hcs
      _ ≤ (‖σ‖ + ‖ρ‖ * ∑ j : Fin r, |p j|) * ‖ρ‖ :=
          mul_le_mul_of_nonneg_right hchan (norm_nonneg _)
      _ = ‖σ‖ * ‖ρ‖ + ‖ρ‖ ^ 2 * ∑ j : Fin r, |p j| := by ring
  have havg : |(r : ℝ)⁻¹ * ∑ ℓ : Fin r, paperGradP ρ σ p U ℓ| ≤
      ‖σ‖ * ‖ρ‖ + ‖ρ‖ ^ 2 * ∑ j : Fin r, |p j| := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg r))]
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
    calc (r : ℝ)⁻¹ * |∑ ℓ : Fin r, paperGradP ρ σ p U ℓ|
        ≤ (r : ℝ)⁻¹ * ∑ ℓ : Fin r, |paperGradP ρ σ p U ℓ| := mul_le_mul_of_nonneg_left
            (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.2 (Nat.cast_nonneg r))
      _ ≤ (r : ℝ)⁻¹ * ∑ _ℓ : Fin r, (‖σ‖ * ‖ρ‖ + ‖ρ‖ ^ 2 * ∑ j : Fin r, |p j|) := by
          gcongr with ℓ; exact hgp ℓ
      _ = ‖σ‖ * ‖ρ‖ + ‖ρ‖ ^ 2 * ∑ j : Fin r, |p j| := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]
  have hsum_bd : 2 * ∑ k : Fin r, p k * flowFieldP ρ σ p U k ≤
      4 * (‖σ‖ * ‖ρ‖) * (∑ k : Fin r, |p k|) + 4 * ‖ρ‖ ^ 2 * (∑ k : Fin r, |p k|) ^ 2 := by
    have hterm : ∀ k : Fin r, |p k * flowFieldP ρ σ p U k| ≤
        2 * |p k| * (‖σ‖ * ‖ρ‖ + ‖ρ‖ ^ 2 * ∑ j : Fin r, |p j|) := fun k ↦ by
      rw [abs_mul, flowFieldP_def]
      have hfp : |(-paperGradP ρ σ p U k) + (r : ℝ)⁻¹ * ∑ ℓ : Fin r, paperGradP ρ σ p U ℓ| ≤
          |paperGradP ρ σ p U k| + |(r : ℝ)⁻¹ * ∑ ℓ : Fin r, paperGradP ρ σ p U ℓ| := by
        simpa only [abs_neg] using abs_add_le (-paperGradP ρ σ p U k) _
      calc |p k| * |(-paperGradP ρ σ p U k) + (r : ℝ)⁻¹ * ∑ ℓ : Fin r, paperGradP ρ σ p U ℓ|
          ≤ |p k| * (|paperGradP ρ σ p U k| + |(r : ℝ)⁻¹ * ∑ ℓ : Fin r, paperGradP ρ σ p U ℓ|) :=
            mul_le_mul_of_nonneg_left hfp (abs_nonneg _)
        _ ≤ |p k| * (2 * (‖σ‖ * ‖ρ‖ + ‖ρ‖ ^ 2 * ∑ j : Fin r, |p j|)) := by
            gcongr; linarith [hgp k, havg]
        _ = 2 * |p k| * (‖σ‖ * ‖ρ‖ + ‖ρ‖ ^ 2 * ∑ j : Fin r, |p j|) := by ring
    have h1 : 2 * ∑ k : Fin r, p k * flowFieldP ρ σ p U k ≤
        2 * ∑ k : Fin r, |p k * flowFieldP ρ σ p U k| :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ le_abs_self _) zero_le_two
    have h2 : ∑ k : Fin r, |p k * flowFieldP ρ σ p U k| ≤
        2 * (‖σ‖ * ‖ρ‖) * (∑ k : Fin r, |p k|) + 2 * ‖ρ‖ ^ 2 * (∑ k : Fin r, |p k|) ^ 2 := by
      calc ∑ k : Fin r, |p k * flowFieldP ρ σ p U k|
          ≤ ∑ k : Fin r, (2 * |p k| * (‖σ‖ * ‖ρ‖ + ‖ρ‖ ^ 2 * ∑ j : Fin r, |p j|)) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = 2 * (∑ k : Fin r, |p k|) * (‖σ‖ * ‖ρ‖ + ‖ρ‖ ^ 2 * ∑ j : Fin r, |p j|) := by
            rw [← Finset.sum_mul]; congr 1; rw [← Finset.mul_sum]
        _ = 2 * (‖σ‖ * ‖ρ‖) * (∑ k : Fin r, |p k|) + 2 * ‖ρ‖ ^ 2 * (∑ k : Fin r, |p k|) ^ 2 := by
            ring
    linarith
  have hcs1 : ∑ k : Fin r, |p k| ≤ (r : ℝ) * (∑ k : Fin r, (p k) ^ 2 + 1) := by
    have hstep : ∑ k : Fin r, |p k| ≤ ∑ k : Fin r, (1 + (p k) ^ 2) :=
      Finset.sum_le_sum fun k _ ↦ by nlinarith [sq_nonneg (|p k| - 1), sq_abs (p k)]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hnn : 0 ≤ ∑ k : Fin r, (p k) ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg (p k)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hstep
    nlinarith
  have hlin_am : 4 * (‖σ‖ * ‖ρ‖) * (∑ k : Fin r, |p k|) ≤
      4 * (r : ℝ) * ‖σ‖ * ‖ρ‖ * (∑ k : Fin r, (p k) ^ 2 + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hcs1 (show 0 ≤ 4 * (‖σ‖ * ‖ρ‖) by positivity)]
  have hquad_am : 4 * ‖ρ‖ ^ 2 * (∑ k : Fin r, |p k|) ^ 2 ≤
      4 * (r : ℝ) * ‖ρ‖ ^ 2 * (∑ k : Fin r, (p k) ^ 2 + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left (sq_sum_abs_le_card_mul_sum_sq p)
      (show 0 ≤ 4 * ‖ρ‖ ^ 2 by positivity), show (0 : ℝ) ≤ 4 * ‖ρ‖ ^ 2 * (r : ℝ) by positivity]
  have hW_nn : 0 ≤ ∑ k : Fin r, (p k) ^ 2 + 1 :=
    add_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg _) zero_le_one
  nlinarith

private lemma continuousOn_finset_sum_aux {α β ι : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) (f : ι → α → β) {S : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Global forward existence and uniqueness on `[0, ∞)` for any initial weights and unitaries. -/
theorem existsUnique_globalForward_flow {n r : ℕ} (hr : 0 < r)
    (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p₀ : Fin r → ℝ)
    (U₀ : Fin r → Matrix (Fin n) (Fin n) ℂ)
    (hU₀ : ∀ k : Fin r, U₀ k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ),
      γ 0 = (p₀, U₀) ∧
      IsDescentFlowSolution ρ σ (Ici 0) γ ∧
      (∀ t ∈ Ici (0 : ℝ),
        (∀ k : Fin r, (γ t).2 k ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
        ∑ k : Fin r, (γ t).1 k = ∑ k : Fin r, p₀ k) ∧
      ∀ δ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ),
        δ 0 = (p₀, U₀) → IsDescentFlowSolution ρ σ (Ici 0) δ →
        EqOn δ γ (Ici 0) := by
  have hv : ContDiffOn ℝ 1 (flowField (n := n) (r := r) ρ σ) Set.univ :=
    (contDiff_flowField ρ σ).contDiffOn
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hv (Set.mem_univ (p₀, U₀))
  have hIci_sub : Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
      have hhalf : ε / 2 ∈ J := hball ⟨by linarith, by linarith⟩
      set T : ℝ := sSup J
      have hT_pos : 0 < T := lt_of_lt_of_le (half_pos hε) (hlub.1 hhalf)
      have hIco_sub : Ico (0 : ℝ) T ⊆ J := fun t ht ↦ by
        obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
        exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
      have hγ_Ico : ∀ t ∈ Ico (0 : ℝ) T, HasDerivAt γ (flowField ρ σ (γ t)) t :=
        fun t ht ↦ (hγ_sol t (hIco_sub ht)).2
      have hU_Ico : ∀ t ∈ Ico (0 : ℝ) T, ∀ k : Fin r, (γ t).2 k ∈ Matrix.unitaryGroup (Fin n) ℂ :=
        fun t ht k ↦ unitary_mem_of_Icc ht.1
          (fun s hs ↦ (hγ_Ico s ⟨hs.1, hs.2.trans_lt ht.2⟩).hasDerivWithinAt)
          (by simpa [hγ0] using hU₀ k)
      let A : ℝ := 4 * (r : ℝ) * ‖ρ‖ ^ 2 + 4 * (r : ℝ) * ‖σ‖ * ‖ρ‖ + 1
      have hA_nn : 0 ≤ A := by positivity
      let W : ℝ → ℝ := fun t ↦ ∑ k : Fin r, ((γ t).1 k) ^ 2 + 1
      let W' : ℝ → ℝ := fun t ↦ 2 * ∑ k : Fin r, (γ t).1 k * flowFieldP ρ σ (γ t).1 (γ t).2 k
      have hW_bound : ∀ t ∈ Ico (0 : ℝ) T, W t ≤ W 0 * Real.exp (A * T) := by
        intro t ht
        have hsub : Icc (0 : ℝ) t ⊆ Ico (0 : ℝ) T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
        have hγ_cont : ContinuousOn γ (Icc 0 t) := fun s hs ↦
          (hγ_Ico s (hsub hs)).continuousAt.continuousWithinAt
        have hW_cont : ContinuousOn W (Icc 0 t) :=
          (continuousOn_finset_sum_aux Finset.univ (fun k s ↦ ((γ s).1 k) ^ 2) fun k _ ↦
            (((continuous_apply k).comp continuous_fst).pow 2).continuousOn.comp hγ_cont
              (mapsTo_univ _ _)).add continuousOn_const
        have hW_deriv : ∀ s ∈ Ico (0 : ℝ) t, HasDerivWithinAt W (W' s) (Ici s) s := fun s hs ↦ by
          have hfst := hasDerivWithinAt_fst
            ((hγ_Ico s (hsub (Ico_subset_Icc_self hs))).hasDerivWithinAt (s := Ici s))
          have hps : ∀ k : Fin r, HasDerivWithinAt (fun u ↦ ((γ u).1 k) ^ 2)
              (2 * (γ s).1 k * flowFieldP ρ σ (γ s).1 (γ s).2 k) (Ici s) s := fun k ↦ by
            have hk_pow := ((hasDerivWithinAt_pi.1 hfst) k).pow 2
            refine hk_pow.congr_deriv ?_
            simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
          have hsum := (HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ ↦ hps k).add_const 1
          refine hsum.congr_deriv ?_
          dsimp [W']; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        have hW_le : ∀ s ∈ Ico (0 : ℝ) t, W' s ≤ -(-A) * W s := fun s hs ↦ by
          have hb := gronwall_rhs_bound_flowFieldP hr ρ σ (γ s).1
            (hU_Ico s (hsub (Ico_subset_Icc_self hs)))
          dsimp [W', W, A]; linarith
        have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hW_cont hW_deriv hW_le
          ⟨ht.1, le_rfl⟩
        have hW0_nn : 0 ≤ W 0 :=
          add_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg _) zero_le_one
        calc W t ≤ W 0 * Real.exp (-(-A) * (t - 0)) := by simpa only [← neg_mul] using hgron
          _ ≤ W 0 * Real.exp (A * T) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
              rw [neg_neg, sub_zero]; exact mul_le_mul_of_nonneg_left ht.2.le hA_nn)) hW0_nn
      let R_T : ℝ := Real.sqrt (W 0 * Real.exp (A * T))
      let K_T : Set ((Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :=
        (Set.univ.pi fun _ : Fin r ↦ Icc (-R_T) R_T) ×ˢ
        (Set.univ.pi fun _ : Fin r ↦
          (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)))
      have hK_T : IsCompact K_T :=
        (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
          (isCompact_univ_pi fun _ ↦ TauCeti.Matrix.isCompact_unitaryGroup)
      have hγ_trap : ∀ t ∈ Ico (0 : ℝ) T, γ t ∈ K_T := fun t ht ↦ by
        refine ⟨fun k _ ↦ ?_, fun k _ ↦ hU_Ico t ht k⟩
        have hsq_le : ((γ t).1 k) ^ 2 ≤ W 0 * Real.exp (A * T) := by
          have hle_sum : ((γ t).1 k) ^ 2 ≤ ∑ j : Fin r, ((γ t).1 j) ^ 2 :=
            Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
          have hWt := hW_bound t ht; dsimp [W] at hWt; linarith
        exact abs_le.1 ((Real.sqrt_sq_eq_abs ((γ t).1 k)).symm ▸ Real.sqrt_le_sqrt hsq_le)
      obtain ⟨t, ht_Ioo, ht_notK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hT_pos)
        (hescape hbdd K_T hK_T (subset_univ _))).exists
      exact ht_notK (hγ_trap t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
    intro t ht
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
  have hγ_Ici : IsDescentFlowSolution ρ σ (Ici 0) γ := by
    rw [isDescentFlowSolution_def]; intro t ht; exact (hγ_sol t (hIci_sub ht)).2.hasDerivWithinAt
  refine ⟨γ, hγ0, hγ_Ici, fun t ht ↦ ⟨fun k ↦ ?_, ?_⟩, fun δ hδ0 hδ ↦ ?_⟩
  · exact isDescentFlowSolution_unitary_mem hγ_Ici (by simpa [hγ0] using hU₀ k) t ht
  · simpa [hγ0] using isDescentFlowSolution_sum_p_const hr hγ_Ici t ht
  · rw [isDescentFlowSolution_def] at hδ hγ_Ici
    exact ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hv
      (fun t ht ↦ ⟨Set.mem_univ _, hδ t ht⟩) (fun t ht ↦ ⟨Set.mem_univ _, hγ_Ici t ht⟩)
      (hδ0.trans hγ0.symm)

end InvariantsAndGlobalFlow

/-! ### Rank-dropping simplex event-restart Algorithm 1 -/

section Algorithm1

/-- The standard probability simplex in `Fin r → ℝ`, realized as the image of
`Convexity.StdSimplex ℝ (Fin r)`. -/
def stdSimplexSet (r : ℕ) : Set (Fin r → ℝ) :=
  Set.range fun t : Convexity.StdSimplex ℝ (Fin r) ↦ ⇑t.weights

theorem stdSimplexSet_def (r : ℕ) :
    stdSimplexSet r = Set.range fun t : Convexity.StdSimplex ℝ (Fin r) ↦ ⇑t.weights := by
  rfl

theorem stdSimplexSet_eq_inter (r : ℕ) :
    stdSimplexSet r = (⋂ k : Fin r, {p : Fin r → ℝ | 0 ≤ p k}) ∩ {p | ∑ k, p k = 1} := by
  rw [stdSimplexSet_def, Convexity.StdSimplex.range_toFun_comp_weights]

theorem mem_stdSimplexSet_iff {r : ℕ} {p : Fin r → ℝ} :
    p ∈ stdSimplexSet r ↔ (∀ k : Fin r, 0 ≤ p k) ∧ ∑ k : Fin r, p k = 1 := by
  rw [stdSimplexSet_eq_inter, Set.mem_inter_iff, Set.mem_iInter]
  rfl

/-- Equivalence between `p ∈ stdSimplexSet r` and weights of a `Convexity.StdSimplex ℝ (Fin r)`. -/
theorem mem_stdSimplexSet_iff_exists_convexityStdSimplex {r : ℕ} {p : Fin r → ℝ} :
    p ∈ stdSimplexSet r ↔ ∃ s : Convexity.StdSimplex ℝ (Fin r), ∀ k, p k = s.weights k := by
  rw [stdSimplexSet_def, Set.mem_range]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, fun k ↦ by rw [← hs]⟩, fun ⟨s, hs⟩ ↦ ⟨s, funext fun k ↦ (hs k).symm⟩⟩

theorem isClosed_stdSimplexSet (r : ℕ) : IsClosed (stdSimplexSet r) := by
  rw [stdSimplexSet_eq_inter]
  refine (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)).inter ?_
  have hsum : Continuous (fun p : Fin r → ℝ ↦ ∑ k : Fin r, p k) :=
    continuousOn_univ.mp
      (continuousOn_finset_sum_aux (Finset.univ : Finset (Fin r))
        (fun k (p : Fin r → ℝ) ↦ p k) fun k _ ↦ (continuous_apply k).continuousOn)
  exact isClosed_eq hsum continuous_const

theorem isCompact_stdSimplexSet (r : ℕ) : IsCompact (stdSimplexSet r) := by
  refine (isCompact_univ_pi fun _ : Fin r ↦
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_stdSimplexSet r) fun p hp k _ ↦ ?_
  rw [mem_stdSimplexSet_iff] at hp
  refine ⟨hp.1 k, ?_⟩
  calc p k ≤ ∑ j : Fin r, p j := Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ k)
    _ = 1 := hp.2

/-- Dropping a zero-weight coordinate `kHat` preserves `mixedUnitaryChannel`. -/
theorem dropZeroWeight_mixedUnitaryChannel {n r' : ℕ} {p : Fin (r' + 1) → ℝ}
    {kHat : Fin (r' + 1)} (hkHat : p kHat = 0)
    (U : Fin (r' + 1) → Matrix (Fin n) (Fin n) ℂ) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    mixedUnitaryChannel (p ∘ kHat.succAbove) (U ∘ kHat.succAbove) ρ =
      mixedUnitaryChannel p U ρ := by
  rw [mixedUnitaryChannel_def, mixedUnitaryChannel_def,
    Fin.sum_univ_succAbove (fun k ↦ (p k : ℂ) • (U k * ρ * (U k)ᴴ)) kHat, hkHat,
    Complex.ofReal_zero, zero_smul, zero_add]
  rfl

/-- Dropping a zero-weight coordinate `kHat` preserves `channelObj`. -/
theorem dropZeroWeight_channelObj {n r' : ℕ} {p : Fin (r' + 1) → ℝ}
    {kHat : Fin (r' + 1)} (hkHat : p kHat = 0) (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (U : Fin (r' + 1) → Matrix (Fin n) (Fin n) ℂ) :
    channelObj ρ σ (p ∘ kHat.succAbove) (U ∘ kHat.succAbove) = channelObj ρ σ p U := by
  rw [channelObj_def, channelObj_def, dropZeroWeight_mixedUnitaryChannel hkHat]

/-- Dropping a zero-weight coordinate `kHat` from a point of `stdSimplexSet (r' + 1)` yields
a point of `stdSimplexSet r'` with `0 < r'`. -/
theorem dropZeroWeight_mem_stdSimplex {r' : ℕ} {p : Fin (r' + 1) → ℝ}
    (hp : p ∈ stdSimplexSet (r' + 1)) {kHat : Fin (r' + 1)} (hkHat : p kHat = 0) :
    0 < r' ∧ p ∘ kHat.succAbove ∈ stdSimplexSet r' := by
  rw [mem_stdSimplexSet_iff] at hp ⊢
  rcases hp with ⟨hnn, hsum⟩
  have hr'_pos : 0 < r' := by
    by_contra hr0
    have hr_eq : r' = 0 := Nat.eq_zero_of_not_pos hr0
    subst hr_eq
    have hsum0 : ∑ k : Fin 1, p k = p kHat := by
      rw [Fin.sum_univ_one, Fin.eq_zero kHat]
    linarith
  refine ⟨hr'_pos, fun j ↦ hnn (kHat.succAbove j), ?_⟩
  rw [Fin.sum_univ_succAbove p kHat, hkHat, zero_add] at hsum
  exact hsum

/-- First-exit trichotomy on `stdSimplexSet`: a flow starting in `stdSimplexSet r` either stays
in `stdSimplexSet r` for all `t ≥ 0` or hits a zero coordinate at a first exit time `tHat ≥ 0`
(requiring `2 ≤ r`) while remaining feasible on `[0, tHat]`. -/
theorem flow_firstSimplexExit_or_forever {n r : ℕ} (hr : 0 < r)
    {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    (hγ : IsDescentFlowSolution ρ σ (Ici 0) γ)
    (hp₀ : (γ 0).1 ∈ stdSimplexSet r) :
    (∀ t ∈ Ici (0 : ℝ), (γ t).1 ∈ stdSimplexSet r) ∨
      (2 ≤ r ∧ ∃ tHat ∈ Ici (0 : ℝ),
        (∀ t ∈ Icc (0 : ℝ) tHat, (γ t).1 ∈ stdSimplexSet r) ∧
        ∃ kHat : Fin r, (γ tHat).1 kHat = 0) := by
  by_cases hstay : ∀ t ∈ Ici (0 : ℝ), (γ t).1 ∈ stdSimplexSet r
  · exact Or.inl hstay
  · right
    push Not at hstay
    obtain ⟨T, hT0, hT_not⟩ := hstay
    have hsum_all : ∀ t ∈ Ici (0 : ℝ), ∑ k : Fin r, (γ t).1 k = 1 := by
      have h0 : ∑ k : Fin r, (γ 0).1 k = 1 := (mem_stdSimplexSet_iff.1 hp₀).2
      intro t ht
      rw [isDescentFlowSolution_sum_p_const hr hγ t ht, h0]
    have hT_neg : ∃ k : Fin r, (γ T).1 k < 0 := by
      by_contra hnn
      push Not at hnn
      exact hT_not (mem_stdSimplexSet_iff.2 ⟨hnn, hsum_all T hT0⟩)
    let E : Set ℝ := {t ∈ Ici (0 : ℝ) | ∃ k : Fin r, (γ t).1 k ≤ 0}
    have hγ_cont : ContinuousOn γ (Ici 0) := fun t ht ↦ by
      rw [isDescentFlowSolution_def] at hγ
      exact (hγ t ht).continuousWithinAt
    have hE_closed : IsClosed E := by
      have hEq : E = ⋃ k : Fin r, {t ∈ Ici (0 : ℝ) | (γ t).1 k ≤ 0} := by ext t; simp [E]
      rw [hEq]
      refine isClosed_iUnion_of_finite fun k ↦ ?_
      exact (((continuous_apply k).comp continuous_fst).continuousOn.comp hγ_cont
        (mapsTo_univ _ _)).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
    have hE_ne : E.Nonempty := by obtain ⟨k, hk⟩ := hT_neg; exact ⟨T, hT0, k, hk.le⟩
    have hE_bdd : BddBelow E := ⟨0, fun _ ht ↦ ht.1⟩
    set tHat : ℝ := sInf E
    have htHat_mem : tHat ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
    have hpos_before : ∀ t ∈ Ico (0 : ℝ) tHat, ∀ k : Fin r, 0 < (γ t).1 k := by
      intro t ht k
      by_contra hle
      push Not at hle
      exact (not_le_of_gt ht.2) (csInf_le hE_bdd ⟨ht.1, k, hle⟩)
    have hfeas_Icc : ∀ t ∈ Icc (0 : ℝ) tHat, (γ t).1 ∈ stdSimplexSet r := by
      intro t ht
      rw [mem_stdSimplexSet_iff]
      refine ⟨fun k ↦ ?_, hsum_all t ht.1⟩
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · rcases eq_or_lt_of_le ht.1 with h0t | h0t
        · rw [← h0t]; exact (mem_stdSimplexSet_iff.1 hp₀).1 k
        · have hcont_k : ContinuousWithinAt (fun s ↦ (γ s).1 k) (Ico (0 : ℝ) tHat) tHat :=
            (((continuous_apply k).comp continuous_fst).continuousAt.comp_continuousWithinAt
              (hγ_cont tHat htHat_mem.1)).mono fun s hs ↦ hs.1
          have hne : (𝓝[Ico (0 : ℝ) tHat] tHat).NeBot := by
            rw [nhdsWithin_Ico_eq_nhdsLT h0t]; infer_instance
          exact ge_of_tendsto hcont_k (eventually_nhdsWithin_of_forall fun s hs ↦
            (hpos_before s hs k).le)
      · exact (hpos_before t ⟨ht.1, ht_lt⟩ k).le
    obtain ⟨kHat, hkHat_le⟩ := htHat_mem.2
    have hkHat_ge : 0 ≤ (γ tHat).1 kHat :=
      (mem_stdSimplexSet_iff.1 (hfeas_Icc tHat ⟨htHat_mem.1, le_rfl⟩)).1 kHat
    have hkHat_eq : (γ tHat).1 kHat = 0 := le_antisymm hkHat_le hkHat_ge
    have hr2 : 2 ≤ r := by
      rcases Nat.exists_eq_succ_of_ne_zero hr.ne' with ⟨r', hr'⟩
      subst hr'
      have hdrop := dropZeroWeight_mem_stdSimplex (hfeas_Icc tHat ⟨htHat_mem.1, le_rfl⟩) hkHat_eq
      omega
    exact ⟨hr2, tHat, htHat_mem.1, hfeas_Icc, kHat, hkHat_eq⟩

/-- Inductive reachability under zero-weight rank-dropping restarts of Algorithm 1 in `m` steps. -/
inductive IsRestartReachable {n : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) :
    ∀ {r₁ r₂ : ℕ}, (Fin r₁ → ℝ) → (Fin r₁ → Matrix (Fin n) (Fin n) ℂ) →
      (Fin r₂ → ℝ) → (Fin r₂ → Matrix (Fin n) (Fin n) ℂ) → ℕ → Prop
  | refl {r : ℕ} (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
      IsRestartReachable ρ σ p U p U 0
  | step {r₁ r₂ : ℕ} {p₀ : Fin (r₁ + 1) → ℝ} {U₀ : Fin (r₁ + 1) → Matrix (Fin n) (Fin n) ℂ}
      {p₂ : Fin r₂ → ℝ} {U₂ : Fin r₂ → Matrix (Fin n) (Fin n) ℂ} {m : ℕ}
      (γ : ℝ → (Fin (r₁ + 1) → ℝ) × (Fin (r₁ + 1) → Matrix (Fin n) (Fin n) ℂ))
      (tHat : ℝ) (kHat : Fin (r₁ + 1)) :
      γ 0 = (p₀, U₀) →
      IsDescentFlowSolution ρ σ (Ici 0) γ →
      0 ≤ tHat →
      (∀ t ∈ Icc (0 : ℝ) tHat, (γ t).1 ∈ stdSimplexSet (r₁ + 1)) →
      (γ tHat).1 kHat = 0 →
      IsRestartReachable ρ σ ((γ tHat).1 ∘ kHat.succAbove) ((γ tHat).2 ∘ kHat.succAbove)
        p₂ U₂ m →
      IsRestartReachable ρ σ p₀ U₀ p₂ U₂ (m + 1)

/-- Each Algorithm 1 restart reduces rank by `1`, so `r₂ + m = r₁`. -/
theorem IsRestartReachable.rank_add_steps {n r₁ r₂ m : ℕ} {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    {p₀ : Fin r₁ → ℝ} {U₀ : Fin r₁ → Matrix (Fin n) (Fin n) ℂ}
    {p₂ : Fin r₂ → ℝ} {U₂ : Fin r₂ → Matrix (Fin n) (Fin n) ℂ}
    (h : IsRestartReachable ρ σ p₀ U₀ p₂ U₂ m) :
    r₂ + m = r₁ := by
  induction h with
  | refl => omega
  | step _ _ _ _ _ _ _ _ _ ih => omega

/-- Algorithm 1 restarts preserve feasibility in `stdSimplexSet` and `Matrix.unitaryGroup`. -/
theorem IsRestartReachable.feasible {n r₁ r₂ m : ℕ} {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    {p₀ : Fin r₁ → ℝ} {U₀ : Fin r₁ → Matrix (Fin n) (Fin n) ℂ}
    {p₂ : Fin r₂ → ℝ} {U₂ : Fin r₂ → Matrix (Fin n) (Fin n) ℂ}
    (h : IsRestartReachable ρ σ p₀ U₀ p₂ U₂ m)
    (hp₀ : p₀ ∈ stdSimplexSet r₁)
    (hU₀ : ∀ k : Fin r₁, U₀ k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    0 < r₂ ∧ p₂ ∈ stdSimplexSet r₂ ∧
      ∀ k : Fin r₂, U₂ k ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  induction h with
  | refl p U =>
    refine ⟨?_, hp₀, hU₀⟩
    by_contra hr0
    have hr_eq : _ = 0 := Nat.eq_zero_of_not_pos hr0
    have hsum := (mem_stdSimplexSet_iff.1 hp₀).2
    simp [hr_eq] at hsum
  | @step r₁ r₂ p₀ U₀ p₂ U₂ m γ tHat kHat hγ0 hγ htHat hfeas hkHat _ ih =>
    have hdrop := dropZeroWeight_mem_stdSimplex (hfeas tHat ⟨htHat, le_rfl⟩) hkHat
    have hU_next : ∀ j : Fin r₁, ((γ tHat).2 ∘ kHat.succAbove) j ∈ Matrix.unitaryGroup (Fin n) ℂ :=
      fun j ↦ isDescentFlowSolution_unitary_mem hγ (by simpa [hγ0] using hU₀ (kHat.succAbove j))
        tHat htHat
    exact ih hdrop.2 hU_next

end Algorithm1

/-! ### Dissipation identity, monotonicity, corollary, and counterexample -/

section MonotonicityAndCorollary

private lemma realFrobInner_fullGradU_flowFieldU {n r : ℕ} {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.IsHermitian) (p : Fin r → ℝ) {U : Fin r → Matrix (Fin n) (Fin n) ℂ} {k : Fin r}
    (hUk : U k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    realFrobInner ((2 * p k : ℂ) • ((mixedUnitaryChannel p U ρ - σ) * U k * ρ))
        (flowFieldU ρ σ p U k) =
      -‖flowFieldU ρ σ p U k‖ ^ 2 := by
  let S_k : Matrix (Fin n) (Fin n) ℂ := skewPart ((U k)ᴴ * paperGradU ρ σ p U k)
  have hS_skew : S_kᴴ = -S_k := skewPart_conjTranspose _
  have hU_left : (U k)ᴴ * U k = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 hUk
  have hchan_split : mixedUnitaryChannel p U ρ - σ =
      (channelRemainder ρ p U k - σ) + (p k : ℂ) • (U k * ρ * (U k)ᴴ) := by
    rw [← channelRemainder_add_term ρ p U k]; abel
  have hgrad_split : (2 * p k : ℂ) • ((mixedUnitaryChannel p U ρ - σ) * U k * ρ) =
      paperGradU ρ σ p U k + (2 * p k ^ 2 : ℂ) • (U k * (ρ * ρ)) := by
    rw [hchan_split, Matrix.add_mul, Matrix.add_mul, smul_add, paperGradU_def]
    congr 1
    · rw [← smul_smul]
    · rw [Matrix.smul_mul, Matrix.smul_mul, smul_smul]
      congr 1
      · ring
      · have h1 : U k * ρ * (U k)ᴴ * U k * ρ = U k * (ρ * ((U k)ᴴ * U k) * ρ) := by
          simp only [Matrix.mul_assoc]
        rw [h1, hU_left, Matrix.mul_one]
  have hflow_eq : flowFieldU ρ σ p U k = -(U k * S_k) := by
    dsimp [S_k]; rw [flowFieldU_def, neg_mul]
  have hH_herm : ((2 * p k ^ 2 : ℂ) • (ρ * ρ)).IsHermitian := by
    change ((2 * p k ^ 2 : ℂ) • (ρ * ρ))ᴴ = (2 * p k ^ 2 : ℂ) • (ρ * ρ)
    rw [Matrix.conjTranspose_smul, show star (2 * (p k : ℂ) ^ 2) = 2 * (p k : ℂ) ^ 2 by simp,
      Matrix.conjTranspose_mul, hρ.eq]
  have horth : realFrobInner ((2 * p k ^ 2 : ℂ) • (U k * (ρ * ρ))) (flowFieldU ρ σ p U k) = 0 := by
    rw [hflow_eq, realFrobInner_neg_right, realFrobInner_comm, realFrobInner_mul_left,
      ← Matrix.mul_smul, ← Matrix.mul_assoc, hU_left, Matrix.one_mul, realFrobInner_comm S_k,
      realFrobInner_hermitian_skewHermitian hH_herm hS_skew, neg_zero]
  have hmain : realFrobInner (paperGradU ρ σ p U k) (flowFieldU ρ σ p U k) =
      -‖flowFieldU ρ σ p U k‖ ^ 2 := by
    rw [hflow_eq, realFrobInner_neg_right, realFrobInner_comm, realFrobInner_mul_left,
      realFrobInner_comm S_k, realFrobInner_self_skewPart, norm_neg,
      ← frobenius_norm_sq_unitary_mul hUk S_k]
  rw [hgrad_split, realFrobInner_add_left, horth, add_zero, hmain]

/-- Exact unitary dissipation identity:
`Re ⟨∂f/∂U_k, -U_k skew(U_k^* ∂f/∂U_k)⟩ = -‖flowFieldU ρ σ p U k‖_F^2 ≤ 0` for `U_k ∈ U(n)`. -/
theorem realFrobInner_paperGradU_flowFieldU {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (p : Fin r → ℝ) {U : Fin r → Matrix (Fin n) (Fin n) ℂ} {k : Fin r}
    (hUk : U k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    realFrobInner (paperGradU ρ σ p U k) (flowFieldU ρ σ p U k) = -‖flowFieldU ρ σ p U k‖ ^ 2 := by
  let S_k : Matrix (Fin n) (Fin n) ℂ := skewPart ((U k)ᴴ * paperGradU ρ σ p U k)
  have hflow_eq : flowFieldU ρ σ p U k = -(U k * S_k) := by
    dsimp [S_k]; rw [flowFieldU_def, neg_mul]
  rw [hflow_eq, realFrobInner_neg_right, realFrobInner_comm, realFrobInner_mul_left,
    realFrobInner_comm S_k, realFrobInner_self_skewPart, norm_neg,
    ← frobenius_norm_sq_unitary_mul hUk S_k]

/-- Exact simplex dissipation identity:
`∑ k, paperGradP k * flowFieldP k = -(∑ k, (flowFieldP k) ^ 2)` (`r ≥ 1`). -/
theorem sum_paperGradP_mul_flowFieldP {n r : ℕ} (hr : 0 < r)
    (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    ∑ k : Fin r, paperGradP ρ σ p U k * flowFieldP ρ σ p U k =
      -(∑ k : Fin r, (flowFieldP ρ σ p U k) ^ 2) := by
  let avg : ℝ := (r : ℝ)⁻¹ * ∑ ℓ : Fin r, paperGradP ρ σ p U ℓ
  calc ∑ k : Fin r, paperGradP ρ σ p U k * flowFieldP ρ σ p U k
      = ∑ k : Fin r, (-(flowFieldP ρ σ p U k) ^ 2 + avg * flowFieldP ρ σ p U k) :=
        Finset.sum_congr rfl fun k _ ↦ by dsimp [avg]; rw [flowFieldP_def]; ring
    _ = -(∑ k : Fin r, (flowFieldP ρ σ p U k) ^ 2) + avg * ∑ k : Fin r, flowFieldP ρ σ p U k := by
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    _ = -(∑ k : Fin r, (flowFieldP ρ σ p U k) ^ 2) := by
        rw [sum_flowFieldP_eq_zero hr, mul_zero, add_zero]

/-- Exact evaluation of `channelObjFDeriv` on `flowField` at unitary matrices. -/
theorem channelObjFDeriv_flowField {n r : ℕ} (hr : 0 < r)
    {ρ σ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) (p : Fin r → ℝ)
    {U : Fin r → Matrix (Fin n) (Fin n) ℂ} (hU : ∀ k : Fin r, U k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    channelObjFDeriv ρ σ p U (flowField ρ σ (p, U)) =
      -(∑ k : Fin r, (flowFieldP ρ σ p U k) ^ 2 + ∑ k : Fin r, ‖flowFieldU ρ σ p U k‖ ^ 2) := by
  rw [channelObjFDeriv_apply, flowField_fst, flowField_snd]
  have hp_eq : ∑ k : Fin r, flowFieldP ρ σ p U k *
      realFrobInner (mixedUnitaryChannel p U ρ - σ) (U k * ρ * (U k)ᴴ) =
      -(∑ k : Fin r, (flowFieldP ρ σ p U k) ^ 2) := by
    calc ∑ k : Fin r, flowFieldP ρ σ p U k *
          realFrobInner (mixedUnitaryChannel p U ρ - σ) (U k * ρ * (U k)ᴴ)
        = ∑ k : Fin r, paperGradP ρ σ p U k * flowFieldP ρ σ p U k :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [realFrobInner_residual_conj_eq_paperGradP ρ σ p (hU k), mul_comm]
      _ = -(∑ k : Fin r, (flowFieldP ρ σ p U k) ^ 2) := sum_paperGradP_mul_flowFieldP hr ρ σ p U
  have hU_eq : ∑ k : Fin r, realFrobInner
      ((2 * p k : ℂ) • ((mixedUnitaryChannel p U ρ - σ) * U k * ρ)) (flowFieldU ρ σ p U k) =
      -(∑ k : Fin r, ‖flowFieldU ρ σ p U k‖ ^ 2) := by
    rw [Finset.sum_congr rfl fun k _ ↦ realFrobInner_fullGradU_flowFieldU hρ p (hU k),
      Finset.sum_neg_distrib]
  rw [hp_eq, hU_eq]; ring

/-- Exact dissipation identity along `IsDescentFlowSolution`: for Hermitian `ρ, σ`, `r ≥ 1`, and
unitary initial matrices,
`d/dt f(γ(t)) = -(∑ k, (flowFieldP ... k)^2 + ∑ k, ‖flowFieldU ... k‖_F^2)` on `[0, ∞)`. -/
theorem hasDerivWithinAt_channelObj_along_flow {n r : ℕ} (hr : 0 < r)
    {ρ σ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    (hγ : IsDescentFlowSolution ρ σ (Ici 0) γ)
    (hU₀ : ∀ k : Fin r, (γ 0).2 k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ channelObj ρ σ (γ s).1 (γ s).2)
      (-(∑ k : Fin r, (flowFieldP ρ σ (γ t).1 (γ t).2 k) ^ 2 +
         ∑ k : Fin r, ‖flowFieldU ρ σ (γ t).1 (γ t).2 k‖ ^ 2)) (Ici 0) t := by
  have hUt : ∀ k : Fin r, (γ t).2 k ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    fun k ↦ isDescentFlowSolution_unitary_mem hγ (hU₀ k) t ht
  rw [isDescentFlowSolution_def] at hγ
  exact ((hasFDerivAt_channelObj_of_isHermitian hρ hσ (γ t).1 (γ t).2).comp_hasDerivWithinAt t
    (hγ t ht)).congr_deriv (channelObjFDeriv_flowField hr hρ (γ t).1 hUt)

/-- Nonpositivity of the objective derivative along `IsDescentFlowSolution`. -/
theorem channelObj_deriv_nonpos_along_flow {n r : ℕ} (hr : 0 < r)
    {ρ σ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    (hγ : IsDescentFlowSolution ρ σ (Ici 0) γ)
    (hU₀ : ∀ k : Fin r, (γ 0).2 k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    derivWithin (fun s ↦ channelObj ρ σ (γ s).1 (γ s).2) (Ici 0) t ≤ 0 := by
  rw [(hasDerivWithinAt_channelObj_along_flow hr hρ hσ hγ hU₀ ht).derivWithin
    (uniqueDiffOn_Ici (0 : ℝ) t ht)]
  exact neg_nonpos.2 (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Monotone nonincrease of `channelObj` along `IsDescentFlowSolution`. -/
theorem channelObj_antitone_along_flow {n r : ℕ} (hr : 0 < r)
    {ρ σ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    (hγ : IsDescentFlowSolution ρ σ (Ici 0) γ)
    (hU₀ : ∀ k : Fin r, (γ 0).2 k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    AntitoneOn (fun t ↦ channelObj ρ σ (γ t).1 (γ t).2) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht ↦ (hasDerivWithinAt_channelObj_along_flow hr hρ hσ hγ hU₀ ht).continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht
      exact (hasDerivWithinAt_channelObj_along_flow hr hρ hσ hγ hU₀ ht.le).mono interior_subset)
    (fun t _ ↦ neg_nonpos.2 (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

/-- Objective monotonicity across a finite chain of Algorithm 1 restarts. -/
theorem IsRestartReachable.channelObj_le {n r₁ r₂ m : ℕ} (hr₁ : 0 < r₁)
    {ρ σ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    {p₀ : Fin r₁ → ℝ} {U₀ : Fin r₁ → Matrix (Fin n) (Fin n) ℂ}
    {p₂ : Fin r₂ → ℝ} {U₂ : Fin r₂ → Matrix (Fin n) (Fin n) ℂ}
    (h : IsRestartReachable ρ σ p₀ U₀ p₂ U₂ m)
    (hp₀ : p₀ ∈ stdSimplexSet r₁)
    (hU₀ : ∀ k : Fin r₁, U₀ k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    channelObj ρ σ p₂ U₂ ≤ channelObj ρ σ p₀ U₀ := by
  induction h with
  | refl => exact le_rfl
  | @step r₁ r₂ p₀ U₀ p₂ U₂ m γ tHat kHat hγ0 hγ htHat hfeas hkHat _ ih =>
    have hdrop := dropZeroWeight_mem_stdSimplex (hfeas tHat ⟨htHat, le_rfl⟩) hkHat
    have hU_next : ∀ j : Fin r₁,
        ((γ tHat).2 ∘ kHat.succAbove) j ∈ Matrix.unitaryGroup (Fin n) ℂ := fun j ↦
      isDescentFlowSolution_unitary_mem hγ (by simpa [hγ0] using hU₀ (kHat.succAbove j)) tHat htHat
    have hanti := channelObj_antitone_along_flow (Nat.succ_pos r₁) hρ hσ hγ
      (by simpa [hγ0] using hU₀)
    have hle_flow : channelObj ρ σ (γ tHat).1 (γ tHat).2 ≤ channelObj ρ σ p₀ U₀ := by
      simpa [hγ0] using hanti (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl) htHat htHat
    calc channelObj ρ σ p₂ U₂
        ≤ channelObj ρ σ ((γ tHat).1 ∘ kHat.succAbove) ((γ tHat).2 ∘ kHat.succAbove) :=
          ih hdrop.1 hdrop.2 hU_next
      _ = channelObj ρ σ (γ tHat).1 (γ tHat).2 := dropZeroWeight_channelObj hkHat ρ σ (γ tHat).2
      _ ≤ channelObj ρ σ p₀ U₀ := hle_flow

/-- Algorithm 1 terminates in at most `r - 1` zero-weight drops at
some feasible rank `r' ∈ [1, r]` whose global projected gradient flow remains inside
`stdSimplexSet r' × U(n)^{r'}` for all `t ≥ 0` with nonincreasing objective value. -/
theorem algorithm1_terminates {n r : ℕ} (hr : 0 < r)
    {ρ σ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    {p₀ : Fin r → ℝ} (hp₀ : p₀ ∈ stdSimplexSet r)
    {U₀ : Fin r → Matrix (Fin n) (Fin n) ℂ}
    (hU₀ : ∀ k : Fin r, U₀ k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ (r' m : ℕ) (p' : Fin r' → ℝ) (U' : Fin r' → Matrix (Fin n) (Fin n) ℂ)
      (γ' : ℝ → (Fin r' → ℝ) × (Fin r' → Matrix (Fin n) (Fin n) ℂ)),
      0 < r' ∧ r' + m = r ∧ m ≤ r - 1 ∧
      p' ∈ stdSimplexSet r' ∧
      (∀ k : Fin r', U' k ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
      IsRestartReachable ρ σ p₀ U₀ p' U' m ∧
      channelObj ρ σ p' U' ≤ channelObj ρ σ p₀ U₀ ∧
      γ' 0 = (p', U') ∧
      IsDescentFlowSolution ρ σ (Ici 0) γ' ∧
      ∀ t ∈ Ici (0 : ℝ),
        (γ' t).1 ∈ stdSimplexSet r' ∧
        ∀ k : Fin r', (γ' t).2 k ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    obtain ⟨γ, hγ0, hγ_sol, hγ_inv, -⟩ := existsUnique_globalForward_flow hr ρ σ p₀ U₀ hU₀
    rcases flow_firstSimplexExit_or_forever hr hγ_sol (by simpa [hγ0] using hp₀) with
      hforever | ⟨hr2, tHat, htHat, hfeas, kHat, hkHat⟩
    · refine ⟨r, 0, p₀, U₀, γ, hr, rfl, Nat.zero_le _, hp₀, hU₀,
        IsRestartReachable.refl p₀ U₀, le_rfl, hγ0, hγ_sol,
        fun t ht ↦ ⟨hforever t ht, (hγ_inv t ht).1⟩⟩
    · rcases Nat.exists_eq_succ_of_ne_zero hr.ne' with ⟨r₁, hr_eq⟩
      subst hr_eq
      have hdrop := dropZeroWeight_mem_stdSimplex (hfeas tHat ⟨htHat, le_rfl⟩) hkHat
      have hU_next : ∀ j : Fin r₁,
          ((γ tHat).2 ∘ kHat.succAbove) j ∈ Matrix.unitaryGroup (Fin n) ℂ :=
        fun j ↦ (hγ_inv tHat htHat).1 (kHat.succAbove j)
      obtain ⟨r', m, p', U', γ', hr'_pos, hrank, _, hp', hU', hreach, _, hγ'0, hγ'_sol,
        hγ'_inv⟩ := ih r₁ (Nat.lt_succ_self r₁) hdrop.1 hdrop.2 hU_next
      have hreach' := IsRestartReachable.step γ tHat kHat hγ0 hγ_sol htHat hfeas hkHat hreach
      exact ⟨r', m + 1, p', U', γ', hr'_pos, by omega, by omega, hp', hU', hreach',
        hreach'.channelObj_le hr hρ hσ hp₀ hU₀, hγ'0, hγ'_sol, hγ'_inv⟩

/-- Corollary to `\label{thm:conv}` (`main0303.tex:361-439`): along `IsDescentFlowSolution`,
`d/dt f(γ(t)) = 0` holds if and only if `dγ/dt = 0` (equivalently `IsEquilibrium ρ σ (γ t)`). -/
theorem channelObj_deriv_eq_zero_iff_flowField_eq_zero {n r : ℕ} (hr : 0 < r)
    {ρ σ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    (hγ : IsDescentFlowSolution ρ σ (Ici 0) γ)
    (hU₀ : ∀ k : Fin r, (γ 0).2 k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    (derivWithin (fun s ↦ channelObj ρ σ (γ s).1 (γ s).2) (Ici 0) t = 0 ↔
      derivWithin γ (Ici 0) t = 0) ∧
    (derivWithin (fun s ↦ channelObj ρ σ (γ s).1 (γ s).2) (Ici 0) t = 0 ↔
      IsEquilibrium ρ σ (γ t)) := by
  have hd_f := hasDerivWithinAt_channelObj_along_flow hr hρ hσ hγ hU₀ ht
  rw [isDescentFlowSolution_def] at hγ
  have huf := uniqueDiffOn_Ici (0 : ℝ) t ht
  have hdw : derivWithin γ (Ici 0) t = flowField ρ σ (γ t) := (hγ t ht).derivWithin huf
  rw [hd_f.derivWithin huf, hdw]
  have hiff : -(∑ k : Fin r, (flowFieldP ρ σ (γ t).1 (γ t).2 k) ^ 2 +
      ∑ k : Fin r, ‖flowFieldU ρ σ (γ t).1 (γ t).2 k‖ ^ 2) = 0 ↔
      IsEquilibrium ρ σ (γ t) := by
    rw [neg_eq_zero, isEquilibrium_iff,
      add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    simp [norm_eq_zero]
  exact ⟨hiff.trans (by rw [isEquilibrium_def]), hiff⟩

/-- Counterexample to the partial-gradient vanishing step in the proof of the corollary to
`\label{thm:conv}` (`main0303.tex:347, 438`): for `r = 2` and `g = ![1, 1]`, the simplex
dissipation term vanishes (`∑ k, g k * (-g k + (2 : ℝ)⁻¹ * ∑ ℓ, g ℓ) = 0`) and the inequality
`-(∑ ℓ, g ℓ ^ 2 - (2 : ℝ)⁻¹ * (∑ ℓ, g ℓ) ^ 2) ≤ -(1 - (2 : ℝ)⁻¹) * ∑ ℓ, g ℓ ^ 2` fails,
while `g 0 ≠ 0`. Moreover, `(n = 2, r = 2, ρ = diag(1, 0), σ = diag(0, 1), p = ![1/2, 1/2],
U = ![1, 1])` realizes `paperGradP ρ σ p U = ![1, 1]` at a feasible equilibrium with density
matrices `ρ, σ`. -/
theorem exists_counterexample_coral_proof_p :
    (∃ g : Fin 2 → ℝ, g = ![1, 1] ∧
      (∑ k : Fin 2, g k * (-g k + (2 : ℝ)⁻¹ * ∑ ℓ : Fin 2, g ℓ) = 0) ∧
      ¬ (-(∑ ℓ : Fin 2, g ℓ ^ 2 - (2 : ℝ)⁻¹ * (∑ ℓ : Fin 2, g ℓ) ^ 2) ≤
        -(1 - (2 : ℝ)⁻¹) * ∑ ℓ : Fin 2, g ℓ ^ 2) ∧
      g 0 ≠ 0) ∧
    (let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
     let σ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
     let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let U : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![1, 1]
     ρ.IsDensityMatrix ∧
     σ.IsDensityMatrix ∧
     p ∈ stdSimplexSet 2 ∧
     (∀ k : Fin 2, U k ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
     IsEquilibrium ρ σ (p, U) ∧
     paperGradP ρ σ p U = ![1, 1] ∧
     paperGradP ρ σ p U 0 ≠ 0) := by
  refine ⟨⟨![1, 1], rfl, by norm_num [Fin.sum_univ_two], by norm_num [Fin.sum_univ_two],
    by norm_num⟩, ?_⟩
  dsimp only
  have hρ : (Matrix.diagonal (![1, 0] : Fin 2 → ℂ)).IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨Matrix.PosSemidef.diagonal fun i ↦ by
        fin_cases i <;> first | exact zero_le_one | exact le_rfl,
      by simp [Matrix.trace_diagonal, Fin.sum_univ_two]⟩
  have hσ : (Matrix.diagonal (![0, 1] : Fin 2 → ℂ)).IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨Matrix.PosSemidef.diagonal fun i ↦ by
        fin_cases i <;> first | exact le_rfl | exact zero_le_one,
      by simp [Matrix.trace_diagonal, Fin.sum_univ_two]⟩
  have hp : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ stdSimplexSet 2 :=
    mem_stdSimplexSet_iff.2 ⟨fun k ↦ by fin_cases k <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hU : ∀ k : Fin 2, (![1, 1] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) k ∈
      Matrix.unitaryGroup (Fin 2) ℂ := fun k ↦ by fin_cases k <;> simp
  have hnormρ : ‖Matrix.diagonal (![1, 0] : Fin 2 → ℂ)‖ ^ 2 = 1 := by
    rw [← realFrobInner_self, realFrobInner_eq_sum_re_mul_conj]
    simp [Fin.sum_univ_two]
  have hgradP : paperGradP (Matrix.diagonal (![1, 0] : Fin 2 → ℂ))
      (Matrix.diagonal (![0, 1] : Fin 2 → ℂ)) ![1 / 2, 1 / 2] ![1, 1] = ![1, 1] := by
    ext k
    rw [paperGradP_def, channelRemainder_def, realFrobInner_eq_sum_re_mul_conj, hnormρ]
    fin_cases k <;> simp [Fin.sum_univ_two] <;> norm_num
  have hflowP : ∀ k : Fin 2,
      flowFieldP (Matrix.diagonal (![1, 0] : Fin 2 → ℂ))
        (Matrix.diagonal (![0, 1] : Fin 2 → ℂ)) ![1 / 2, 1 / 2] ![1, 1] k = 0 := fun k ↦ by
    rw [flowFieldP_def, hgradP]; fin_cases k <;> norm_num [Fin.sum_univ_two]
  have hflowU : ∀ k : Fin 2,
      flowFieldU (Matrix.diagonal (![1, 0] : Fin 2 → ℂ))
        (Matrix.diagonal (![0, 1] : Fin 2 → ℂ)) ![1 / 2, 1 / 2] ![1, 1] k = 0 := fun k ↦ by
    rw [flowFieldU_def]
    have hherm : (((![1, 1] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) k)ᴴ *
        paperGradU (Matrix.diagonal (![1, 0] : Fin 2 → ℂ))
          (Matrix.diagonal (![0, 1] : Fin 2 → ℂ)) ![1 / 2, 1 / 2] ![1, 1] k).IsHermitian := by
      rw [paperGradU_def, channelRemainder_def]
      ext i j
      fin_cases k <;> fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, Matrix.mul_apply]
    rw [skewPart_eq_zero_of_isHermitian hherm, Matrix.mul_zero]
  exact ⟨hρ, hσ, hp, hU, isEquilibrium_iff.2 ⟨hflowP, hflowU⟩, hgradP, by rw [hgradP]; norm_num⟩

end MonotonicityAndCorollary

end Papers.arxiv_2506_21830
