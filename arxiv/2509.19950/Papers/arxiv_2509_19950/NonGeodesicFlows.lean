module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Kubů, Piergiulio Tempesta,
   "Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation", arXiv:2509.19950,
   https://arxiv.org/abs/2509.19950, DOI: https://doi.org/10.1098/rspa.2025.1103. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19950.StackelLift

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Non-Geodesic Flows, Transcendental Integrals, and Linear-Momentum Lifts

This module formalizes the three families of non-geodesic integrable Hamiltonian systems generated
by momentum-dependent Stäckel lifts: a quadratic non-homogeneous 3D system together with its
homogeneous degree-2 Eisenhart lift in 4D, a transcendental 3D system with exponential momentum
couplings, and a 4D lifted quadratic system admitting explicit linear terms in the momenta under
standard Lean axioms.

## Main declarations

* `nonGeodCartBase2D`, `nonHomogQuadMatrix`, `nonHomogQuadVec`, `nonHomogQuadHamiltonians`:
  quadratic non-homogeneous 3D Stäckel lift, explicit component formulas, non-homogeneity in
  momenta when scalar potentials are nonzero, mutual involution, and Hamilton–Jacobi separation.
* `homogNonHomogQuadHamiltonians`, `homogNonHomogQuadHamiltonians_smul_snd`,
  `poissonBracket_stdOmega_homogNonHomogQuad_lastP_eq_zero`,
  `poissonBracket_stdOmega_homogNonHomogQuadHamiltonians_eq_zero`: standard Eisenhart
  homogenization on `PhaseSpace 4`, degree-2 momentum homogeneity, reduction at `p_w = 1`,
  conservation of `p_w`, and mutual involution.
* `transcendentalLiftMatrix`, `transcendentalLiftVec`, `transcendentalHamiltonians`,
  `poissonBracket_stdOmega_transcendentalHamiltonians_eq_zero`,
  `hamiltonJacobi_transcendental_iff_separation`: 3D transcendental Stäckel lift with `e^{p₁}` and
  `e^{-p₂}` couplings, explicit Hamiltonians, mutual involution, and separation equations.
* `linearTermLift3DMatrix`, `linearTermLift4DMatrix`, `linearTermLift4DVec`,
  `linearTermLift4DHamiltonians`: 4D lifted system with explicit linear terms in the momenta,
  quadratic-plus-linear momentum decomposition, row-separability, determinant, and mutual
  involution.

## Source correspondence

* Kubů and Tempesta, *Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation*
  (`arXiv:2509.19950`): Section `\ref{sec:7}` (Subsections 7.1, 7.2, and 7.3) and `\ref{eq:6.2}`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped Manifold ContDiff InnerProductSpace Gradient Matrix

namespace Papers.arxiv_2509_19950

/-! ### 0. Internal calculus and finite-index helpers -/

private def qProjCLM {n : ℕ} (i : Fin n) : PhaseSpace n →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)

private def pProjCLM {n : ℕ} (i : Fin n) : PhaseSpace n →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _)

private theorem differentiableAt_qProj {n : ℕ} (i : Fin n) (x : PhaseSpace n) :
    DifferentiableAt ℝ (fun y : PhaseSpace n ↦ y.1 i) x :=
  (qProjCLM i).differentiableAt

private theorem differentiableAt_pProj {n : ℕ} (i : Fin n) (x : PhaseSpace n) :
    DifferentiableAt ℝ (fun y : PhaseSpace n ↦ y.2 i) x :=
  (pProjCLM i).differentiableAt

private theorem diffAt_half_pSq {n : ℕ} (i : Fin n) (x : PhaseSpace n) :
    DifferentiableAt ℝ (fun y : PhaseSpace n ↦ (y.2 i) ^ 2 / 2) x := by
  simpa only [div_eq_mul_inv] using ((differentiableAt_pProj i x).fun_pow 2).mul_const (2 : ℝ)⁻¹

private theorem pderivQ_comp_real {n : ℕ} (i : Fin n) {φ : ℝ → ℝ} {F : PhaseSpace n → ℝ}
    {x : PhaseSpace n} (hφ : DifferentiableAt ℝ φ (F x)) (hF : DifferentiableAt ℝ F x) :
    pderivQ i (fun y ↦ φ (F y)) x = deriv φ (F x) * pderivQ i F x := by
  have hc : HasFDerivAt (fun y ↦ φ (F y)) _ x := hφ.hasDerivAt.comp_hasFDerivAt x hF.hasFDerivAt
  rw [pderivQ_def, hc.fderiv]; simp [pderivQ_def]

private theorem pderivP_comp_real {n : ℕ} (i : Fin n) {φ : ℝ → ℝ} {F : PhaseSpace n → ℝ}
    {x : PhaseSpace n} (hφ : DifferentiableAt ℝ φ (F x)) (hF : DifferentiableAt ℝ F x) :
    pderivP i (fun y ↦ φ (F y)) x = deriv φ (F x) * pderivP i F x := by
  have hc : HasFDerivAt (fun y ↦ φ (F y)) _ x := hφ.hasDerivAt.comp_hasFDerivAt x hF.hasFDerivAt
  rw [pderivP_def, hc.fderiv]; simp [pderivP_def]

private theorem poissonBracket_stdOmega_comp_both {n : ℕ} {φ ψ : ℝ → ℝ} {F G : PhaseSpace n → ℝ}
    {x : PhaseSpace n} (hφ : DifferentiableAt ℝ φ (F x)) (hψ : DifferentiableAt ℝ ψ (G x))
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    (stdOmega n).poissonBracket (fun y ↦ φ (F y)) (fun y ↦ ψ (G y)) x =
      deriv φ (F x) * deriv ψ (G x) * (stdOmega n).poissonBracket F G x := by
  have hd1 : DifferentiableAt ℝ (fun y ↦ φ (F y)) x := hφ.comp x hF
  have hd2 : DifferentiableAt ℝ (fun y ↦ ψ (G y)) x := hψ.comp x hG
  rw [poissonBracket_stdOmega_eq_sum hd1 hd2, poissonBracket_stdOmega_eq_sum hF hG,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pderivQ_comp_real i hφ hF, pderivP_comp_real i hψ hG,
    pderivP_comp_real i hφ hF, pderivQ_comp_real i hψ hG]
  ring

/-! ### 1. Quadratic and non-homogeneous 3D system and its 4D Eisenhart homogenization -/

/-- The constant 2D Cartesian Stäckel base matrix `[[0, 1/2], [1, -1/2]]`. -/
def nonGeodCartBase2D (_x : PhaseSpace 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1 / 2; 1, -(1 / 2)]

/-- Unfolding lemma for `nonGeodCartBase2D`. -/
theorem nonGeodCartBase2D_def (x : PhaseSpace 2) :
    nonGeodCartBase2D x = !![0, 1 / 2; 1, -(1 / 2)] := by rfl

/-- Determinant of `nonGeodCartBase2D`. -/
@[simp]
theorem det_nonGeodCartBase2D (x : PhaseSpace 2) :
    (nonGeodCartBase2D x).det = -(1 / 2) := by
  rw [nonGeodCartBase2D_def, Matrix.det_fin_two_of]; norm_num

/-- `nonGeodCartBase2D` is configuration row-separated. -/
theorem isConfigRowSeparated_nonGeodCartBase2D : IsConfigRowSeparated nonGeodCartBase2D := by
  rw [isConfigRowSeparated_iff]; intro _ _ _ _ _; rfl

/-- `nonGeodCartBase2D` is row-separated. -/
theorem isRowSeparated_nonGeodCartBase2D : IsRowSeparated nonGeodCartBase2D :=
  isConfigRowSeparated_nonGeodCartBase2D.isRowSeparated

private theorem inv_nonGeodCartBase2D (x : PhaseSpace 2) :
    (nonGeodCartBase2D x)⁻¹ = !![1, 1; 2, 0] := by
  ext i j
  rw [Matrix.inv_def, Ring.inverse_eq_inv', det_nonGeodCartBase2D, nonGeodCartBase2D_def,
    Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp

/-- The 3D momentum-dependent Stäckel lifting matrix
`[[0, 1/2, -V₁(x¹) p₁], [1, -1/2, -V₂(x²) p₂], [0, 0, 1]]` for the non-homogeneous lift. -/
def nonHomogQuadMatrix (V₁ V₂ : ℝ → ℝ) : PhaseSpace 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  stackelLiftMatrix nonGeodCartBase2D (fun i q p ↦ ![-V₁ q * p, -V₂ q * p] i) (fun _ _ ↦ 1)

/-- Unfolding lemma for `nonHomogQuadMatrix`. -/
theorem nonHomogQuadMatrix_def (V₁ V₂ : ℝ → ℝ) :
    nonHomogQuadMatrix V₁ V₂ =
      stackelLiftMatrix nonGeodCartBase2D (fun i q p ↦ ![-V₁ q * p, -V₂ q * p] i)
        (fun _ _ ↦ 1) := by rfl

/-- Determinant of `nonHomogQuadMatrix`. -/
@[simp]
theorem det_nonHomogQuadMatrix (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    (nonHomogQuadMatrix V₁ V₂ x).det = -(1 / 2) := by
  rw [nonHomogQuadMatrix_def, det_stackelLiftMatrix, det_nonGeodCartBase2D]; norm_num

/-- `nonHomogQuadMatrix` is row-separated on `PhaseSpace 3`. -/
theorem isRowSeparated_nonHomogQuadMatrix (V₁ V₂ : ℝ → ℝ) :
    IsRowSeparated (nonHomogQuadMatrix V₁ V₂) :=
  isRowSeparated_stackelLiftMatrix isRowSeparated_nonGeodCartBase2D _ _

/-- The generalized Stäckel vector `(p₁² / 2 + U₁(x¹), p₂² / 2 + U₂(x²), p_u + U₃(u))`. -/
def nonHomogQuadVec (U₁ U₂ U₃ : ℝ → ℝ) (x : PhaseSpace 3) : Fin 3 → ℝ :=
  ![(x.2 0) ^ 2 / 2 + U₁ (x.1 0), (x.2 1) ^ 2 / 2 + U₂ (x.1 1), x.2 2 + U₃ (x.1 2)]

/-- Unfolding lemma for `nonHomogQuadVec`. -/
theorem nonHomogQuadVec_def (U₁ U₂ U₃ : ℝ → ℝ) (x : PhaseSpace 3) :
    nonHomogQuadVec U₁ U₂ U₃ x =
      ![(x.2 0) ^ 2 / 2 + U₁ (x.1 0), (x.2 1) ^ 2 / 2 + U₂ (x.1 1), x.2 2 + U₃ (x.1 2)] := by rfl

/-- `nonHomogQuadVec` is a separated Stäckel vector. -/
theorem isSeparatedVec_nonHomogQuadVec (U₁ U₂ U₃ : ℝ → ℝ) :
    IsSeparatedVec (nonHomogQuadVec U₁ U₂ U₃) := by
  rw [isSeparatedVec_iff]
  intro i x y hq hp
  fin_cases i <;> simp_all [nonHomogQuadVec_def]

/-- The quadratic non-homogeneous 3D integrable Hamiltonian system `(H₁, H₂, H₃)` obtained from
`stackelHamiltonians (nonHomogQuadMatrix V₁ V₂) (nonHomogQuadVec U₁ U₂ U₃)` with `H₃ = raw₂²`. -/
def nonHomogQuadHamiltonians (V₁ V₂ U₁ U₂ U₃ : ℝ → ℝ) (x : PhaseSpace 3) : Fin 3 → ℝ :=
  let raw := stackelHamiltonians (nonHomogQuadMatrix V₁ V₂) (nonHomogQuadVec U₁ U₂ U₃) x
  ![raw 0, raw 1, (raw 2) ^ 2]

/-- Unfolding lemma for `nonHomogQuadHamiltonians`. -/
theorem nonHomogQuadHamiltonians_def (V₁ V₂ U₁ U₂ U₃ : ℝ → ℝ) (x : PhaseSpace 3) :
    nonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ x =
      let raw := stackelHamiltonians (nonHomogQuadMatrix V₁ V₂) (nonHomogQuadVec U₁ U₂ U₃) x
      ![raw 0, raw 1, (raw 2) ^ 2] := by rfl

/-- Explicit formula for the first non-homogeneous quadratic Hamiltonian `H₁`. -/
@[simp]
theorem nonHomogQuadHamiltonians_zero (V₁ V₂ U₁ U₂ U₃ : ℝ → ℝ) (x : PhaseSpace 3) :
    nonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ x 0 =
      (1 / 2) * ((x.2 0) ^ 2 + (x.2 1) ^ 2) + V₁ (x.1 0) * x.2 0 * x.2 2 +
        V₂ (x.1 1) * x.2 1 * x.2 2 +
        (V₁ (x.1 0) * x.2 0 + V₂ (x.1 1) * x.2 1) * U₃ (x.1 2) +
        U₁ (x.1 0) + U₂ (x.1 1) := by
  have hdet : (nonHomogQuadMatrix V₁ V₂ x).det ≠ 0 := by simp
  rw [nonHomogQuadHamiltonians_def, Matrix.cons_val_zero, nonHomogQuadMatrix_def,
    stackelLiftHamiltonians_three_zero _ _ _ _ x (nonHomogQuadMatrix_def V₁ V₂ ▸ hdet),
    ← nonHomogQuadMatrix_def, det_nonHomogQuadMatrix]
  simp [nonGeodCartBase2D_def, nonHomogQuadVec_def]; ring

/-- Explicit formula for the second non-homogeneous quadratic Hamiltonian `H₂`. -/
@[simp]
theorem nonHomogQuadHamiltonians_one (V₁ V₂ U₁ U₂ U₃ : ℝ → ℝ) (x : PhaseSpace 3) :
    nonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ x 1 =
      (x.2 0) ^ 2 + 2 * V₁ (x.1 0) * x.2 0 * x.2 2 +
        2 * V₁ (x.1 0) * U₃ (x.1 2) * x.2 0 + 2 * U₁ (x.1 0) := by
  have hdet : (nonHomogQuadMatrix V₁ V₂ x).det ≠ 0 := by simp
  rw [nonHomogQuadHamiltonians_def, Matrix.cons_val_one, Matrix.cons_val_zero,
    nonHomogQuadMatrix_def,
    stackelLiftHamiltonians_three_one _ _ _ _ x (nonHomogQuadMatrix_def V₁ V₂ ▸ hdet),
    ← nonHomogQuadMatrix_def, det_nonHomogQuadMatrix]
  simp [nonGeodCartBase2D_def, nonHomogQuadVec_def]; ring

/-- Explicit formula for the third non-homogeneous quadratic Hamiltonian `H₃ = (p_u + U₃(u))²`. -/
@[simp]
theorem nonHomogQuadHamiltonians_two (V₁ V₂ U₁ U₂ U₃ : ℝ → ℝ) (x : PhaseSpace 3) :
    nonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ x 2 = (x.2 2 + U₃ (x.1 2)) ^ 2 := by
  have hdet : (nonHomogQuadMatrix V₁ V₂ x).det ≠ 0 := by simp
  change (stackelHamiltonians (nonHomogQuadMatrix V₁ V₂) (nonHomogQuadVec U₁ U₂ U₃) x 2) ^ 2 = _
  rw [nonHomogQuadMatrix_def,
    stackelLiftHamiltonians_three_two _ _ _ _ x (nonHomogQuadMatrix_def V₁ V₂ ▸ hdet),
    ← nonHomogQuadMatrix_def, det_nonHomogQuadMatrix]
  simp [nonGeodCartBase2D_def, nonHomogQuadVec_def]

private theorem differentiableAt_nonHomogQuadMatrix_entry {V₁ V₂ : ℝ → ℝ} {x : PhaseSpace 3}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1)) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ nonHomogQuadMatrix V₁ V₂ y i j) x := by
  rw [nonHomogQuadMatrix_def]
  refine differentiableAt_stackelLiftMatrix
    (fun i' j' ↦ by simp only [nonGeodCartBase2D_def]; exact differentiableAt_const _)
    (fun k ↦ ?_) (differentiableAt_const (1 : ℝ)) i j
  fin_cases k
  · exact ((hV₁.comp x (differentiableAt_qProj 0 x)).fun_neg).fun_mul (differentiableAt_pProj 0 x)
  · exact ((hV₂.comp x (differentiableAt_qProj 1 x)).fun_neg).fun_mul (differentiableAt_pProj 1 x)

private theorem differentiableAt_nonHomogQuadVec_entry {U₁ U₂ U₃ : ℝ → ℝ} {x : PhaseSpace 3}
    (hU₁ : DifferentiableAt ℝ U₁ (x.1 0)) (hU₂ : DifferentiableAt ℝ U₂ (x.1 1))
    (hU₃ : DifferentiableAt ℝ U₃ (x.1 2)) (i : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ nonHomogQuadVec U₁ U₂ U₃ y i) x := by
  fin_cases i
  · exact (diffAt_half_pSq 0 x).fun_add (hU₁.comp x (differentiableAt_qProj 0 x))
  · exact (diffAt_half_pSq 1 x).fun_add (hU₂.comp x (differentiableAt_qProj 1 x))
  · exact (differentiableAt_pProj 2 x).fun_add (hU₃.comp x (differentiableAt_qProj 2 x))

/-- **Mutual Involution of the Non-Homogeneous Quadratic 3D System** (`stdOmega 3`):
`{H_a, H_b} = 0` for all `a, b : Fin 3`. -/
theorem poissonBracket_stdOmega_nonHomogQuadHamiltonians_eq_zero
    {V₁ V₂ U₁ U₂ U₃ : ℝ → ℝ} {x : PhaseSpace 3}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (hU₁ : DifferentiableAt ℝ U₁ (x.1 0)) (hU₂ : DifferentiableAt ℝ U₂ (x.1 1))
    (hU₃ : DifferentiableAt ℝ U₃ (x.1 2)) (a b : Fin 3) :
    (stdOmega 3).poissonBracket
      (fun y ↦ nonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y a)
      (fun y ↦ nonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y b) x = 0 := by
  let raw : Fin 3 → PhaseSpace 3 → ℝ := fun k y ↦
    stackelHamiltonians (nonHomogQuadMatrix V₁ V₂) (nonHomogQuadVec U₁ U₂ U₃) y k
  have hdet : (nonHomogQuadMatrix V₁ V₂ x).det ≠ 0 := by simp
  have hraw_diff : ∀ k, DifferentiableAt ℝ (raw k) x :=
    differentiableAt_stackelHamiltonians (differentiableAt_nonHomogQuadMatrix_entry hV₁ hV₂)
      (differentiableAt_nonHomogQuadVec_entry hU₁ hU₂ hU₃) hdet
  have hraw_pb : ∀ j k, (stdOmega 3).poissonBracket (raw j) (raw k) x = 0 :=
    poissonBracket_stackelHamiltonians_eq_zero (isRowSeparated_nonHomogQuadMatrix V₁ V₂)
      (isSeparatedVec_nonHomogQuadVec U₁ U₂ U₃)
      (differentiableAt_nonHomogQuadMatrix_entry hV₁ hV₂)
      (differentiableAt_nonHomogQuadVec_entry hU₁ hU₂ hU₃) hdet
  let scale : Fin 3 → ℝ → ℝ := ![id, id, fun t ↦ t ^ 2]
  have hscale_diff : ∀ k (t : ℝ), DifferentiableAt ℝ (scale k) t := fun k t ↦ by
    fin_cases k <;> dsimp [scale] <;> fun_prop
  have heq : ∀ k, (fun y ↦ nonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y k) =
      fun y ↦ scale k (raw k y) := fun k ↦ by funext y; fin_cases k <;> rfl
  rw [heq a, heq b, poissonBracket_stdOmega_comp_both (hscale_diff a _) (hscale_diff b _)
    (hraw_diff a) (hraw_diff b), hraw_pb a b, mul_zero]

/-- **Mutual Involution of the Non-Homogeneous Quadratic 3D System** (`paperOmega 3`). -/
theorem poissonBracket_paperOmega_nonHomogQuadHamiltonians_eq_zero
    {V₁ V₂ U₁ U₂ U₃ : ℝ → ℝ} {x : PhaseSpace 3}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (hU₁ : DifferentiableAt ℝ U₁ (x.1 0)) (hU₂ : DifferentiableAt ℝ U₂ (x.1 1))
    (hU₃ : DifferentiableAt ℝ U₃ (x.1 2)) (a b : Fin 3) :
    (paperOmega 3).poissonBracket
      (fun y ↦ nonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y a)
      (fun y ↦ nonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y b) x = 0 := by
  rw [poissonBracket_paperOmega_eq_zero_iff]
  exact poissonBracket_stdOmega_nonHomogQuadHamiltonians_eq_zero hV₁ hV₂ hU₁ hU₂ hU₃ a b

/-- **Hamilton–Jacobi Separation Equivalence** for the non-homogeneous quadratic 3D lift. -/
theorem hamiltonJacobi_nonHomogQuad_iff_separation
    (V₁ V₂ U₁ U₂ U₃ : ℝ → ℝ) (W : EuclideanSpace ℝ (Fin 3) → ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (h : Fin 3 → ℝ) :
    stackelHamiltonians (nonHomogQuadMatrix V₁ V₂) (nonHomogQuadVec U₁ U₂ U₃)
        (q, gradient W q) = h ↔
      ((gradient W q 0) ^ 2 / 2 + U₁ (q 0) - (1 / 2) * h 1 +
          V₁ (q 0) * gradient W q 0 * h 2 = 0) ∧
      ((gradient W q 1) ^ 2 / 2 + U₂ (q 1) - h 0 + (1 / 2) * h 1 +
          V₂ (q 1) * gradient W q 1 * h 2 = 0) ∧
      (gradient W q 2 + U₃ (q 2) - h 2 = 0) := by
  have hdet : (nonHomogQuadMatrix V₁ V₂ (q, gradient W q)).det ≠ 0 := by simp
  rw [nonHomogQuadMatrix_def, hamiltonJacobi_three_iff_separation _ _ _ _ W q h
    (nonHomogQuadMatrix_def V₁ V₂ ▸ hdet)]
  simp only [nonGeodCartBase2D_def, nonHomogQuadVec_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  exact ⟨fun ⟨e0, e1, e2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨e0, e1, e2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- **Non-Homogeneity in Momenta**: whenever at least one scalar potential `U₁(x¹)`, `U₂(x²)`, or
`U₃(u)` is nonzero at `q`, the 3D system `nonHomogQuadHamiltonians` is not homogeneous of degree
`2` in the momenta. -/
theorem not_forall_homogDegTwo_nonHomogQuadHamiltonians
    (V₁ V₂ U₁ U₂ U₃ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (hU : U₁ (q 0) ≠ 0 ∨ U₂ (q 1) ≠ 0 ∨ U₃ (q 2) ≠ 0) :
    ¬ ∀ (j : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) (c : ℝ),
        nonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ (q, c • p) j =
          c ^ 2 * nonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ (q, p) j := by
  intro hhom
  have h0 := hhom 0 0 0; have h1 := hhom 1 0 0; have h2 := hhom 2 0 0
  simp only [zero_smul, nonHomogQuadHamiltonians_zero, nonHomogQuadHamiltonians_one,
    nonHomogQuadHamiltonians_two, PiLp.zero_apply, zero_pow (by decide : 2 ≠ 0), add_zero,
    mul_zero, zero_mul, zero_add] at h0 h1 h2
  rcases hU with hU₁ | hU₂ | hU₃
  · exact hU₁ (by linarith)
  · exact hU₂ (by linarith)
  · exact hU₃ (by nlinarith)

/-- **Standard Eisenhart Homogenization of the 3D Non-Homogeneous Quadratic System**:
embedding `nonHomogQuadHamiltonians` into `PhaseSpace 4` with cyclic fourth coordinate
`(w, p_w) = (x.1 3, x.2 3)` by multiplying degree-1 momentum terms by `p_w`, degree-0 potential
terms by `p_w²`, and adjoining `H₄ = p_w² / 2`. -/
def homogNonHomogQuadHamiltonians (V₁ V₂ U₁ U₂ U₃ : ℝ → ℝ) (x : PhaseSpace 4) : Fin 4 → ℝ :=
  ![(1 / 2) * ((x.2 0) ^ 2 + (x.2 1) ^ 2) + V₁ (x.1 0) * x.2 0 * x.2 2 +
      V₂ (x.1 1) * x.2 1 * x.2 2 +
      (V₁ (x.1 0) * x.2 0 + V₂ (x.1 1) * x.2 1) * U₃ (x.1 2) * x.2 3 +
      (U₁ (x.1 0) + U₂ (x.1 1)) * (x.2 3) ^ 2,
    (x.2 0) ^ 2 + 2 * V₁ (x.1 0) * x.2 0 * x.2 2 +
      2 * V₁ (x.1 0) * U₃ (x.1 2) * x.2 0 * x.2 3 + 2 * U₁ (x.1 0) * (x.2 3) ^ 2,
    (x.2 2 + U₃ (x.1 2) * x.2 3) ^ 2,
    (1 / 2) * (x.2 3) ^ 2]

/-- Unfolding lemma for `homogNonHomogQuadHamiltonians`. -/
theorem homogNonHomogQuadHamiltonians_def (V₁ V₂ U₁ U₂ U₃ : ℝ → ℝ) (x : PhaseSpace 4) :
    homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ x =
      ![(1 / 2) * ((x.2 0) ^ 2 + (x.2 1) ^ 2) + V₁ (x.1 0) * x.2 0 * x.2 2 +
          V₂ (x.1 1) * x.2 1 * x.2 2 +
          (V₁ (x.1 0) * x.2 0 + V₂ (x.1 1) * x.2 1) * U₃ (x.1 2) * x.2 3 +
          (U₁ (x.1 0) + U₂ (x.1 1)) * (x.2 3) ^ 2,
        (x.2 0) ^ 2 + 2 * V₁ (x.1 0) * x.2 0 * x.2 2 +
          2 * V₁ (x.1 0) * U₃ (x.1 2) * x.2 0 * x.2 3 + 2 * U₁ (x.1 0) * (x.2 3) ^ 2,
        (x.2 2 + U₃ (x.1 2) * x.2 3) ^ 2,
        (1 / 2) * (x.2 3) ^ 2] := by rfl

/-- Restricting `homogNonHomogQuadHamiltonians` to `p_w = 1` recovers `nonHomogQuadHamiltonians`. -/
@[simp]
theorem homogNonHomogQuadHamiltonians_extendPhase_one (V₁ V₂ U₁ U₂ U₃ : ℝ → ℝ)
    (y : PhaseSpace 3) (w : ℝ) (j : Fin 3) :
    homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ (extendPhase y w 1) j.castSucc =
      nonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y j := by
  have hq0 : (extendPhase y w 1).1 0 = y.1 0 := by
    simpa using (dropLastPhase_fst_apply (extendPhase y w 1) 0).symm
  have hq1 : (extendPhase y w 1).1 1 = y.1 1 := by
    simpa using (dropLastPhase_fst_apply (extendPhase y w 1) 1).symm
  have hq2 : (extendPhase y w 1).1 2 = y.1 2 := by
    simpa using (dropLastPhase_fst_apply (extendPhase y w 1) 2).symm
  have hp0 : (extendPhase y w 1).2 0 = y.2 0 := by
    simpa using (dropLastPhase_snd_apply (extendPhase y w 1) 0).symm
  have hp1 : (extendPhase y w 1).2 1 = y.2 1 := by
    simpa using (dropLastPhase_snd_apply (extendPhase y w 1) 1).symm
  have hp2 : (extendPhase y w 1).2 2 = y.2 2 := by
    simpa using (dropLastPhase_snd_apply (extendPhase y w 1) 2).symm
  have hp3 : (extendPhase y w 1).2 3 = 1 := by simpa [lastP_apply] using lastP_extendPhase y w 1
  (fin_cases j <;>
    simp [homogNonHomogQuadHamiltonians_def, hq0, hq1, hq2, hp0, hp1, hp2, hp3]); ring

/-- **Degree-2 Momentum Homogeneity** of the Eisenhart-lifted 4D system. -/
theorem homogNonHomogQuadHamiltonians_smul_snd (V₁ V₂ U₁ U₂ U₃ : ℝ → ℝ)
    (x : PhaseSpace 4) (c : ℝ) (j : Fin 4) :
    homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ (x.1, c • x.2) j =
      c ^ 2 * homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ x j := by
  fin_cases j <;> simp [homogNonHomogQuadHamiltonians_def] <;> ring

/-- The fourth configuration coordinate `w = lastQ x` is cyclic for `homogNonHomogQuadHamiltonians`.
-/
@[simp]
theorem pderivQ_last_homogNonHomogQuadHamiltonians_eq_zero
    (V₁ V₂ U₁ U₂ U₃ : ℝ → ℝ) (x : PhaseSpace 4) (j : Fin 4) :
    pderivQ (Fin.last 3) (fun y ↦ homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y j) x = 0 := by
  refine pderivQ_eq_zero_of_const_along fun t ↦ ?_
  fin_cases j <;> simp [homogNonHomogQuadHamiltonians_def, qBasisVec_def]

private theorem hasFDerivAt_homogNonHomogQuad_all {V₁ V₂ U₁ U₂ U₃ : ℝ → ℝ} {x : PhaseSpace 4}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (hU₁ : DifferentiableAt ℝ U₁ (x.1 0)) (hU₂ : DifferentiableAt ℝ U₂ (x.1 1))
    (hU₃ : DifferentiableAt ℝ U₃ (x.1 2)) :
    let puShift := x.2 2 + U₃ (x.1 2) * x.2 3
    (∀ j : Fin 4, DifferentiableAt ℝ (fun y ↦ homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y j) x) ∧
    (∀ i : Fin 4,
      pderivQ i (fun y ↦ homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y 0) x =
        ![deriv V₁ (x.1 0) * x.2 0 * puShift + deriv U₁ (x.1 0) * (x.2 3) ^ 2,
          deriv V₂ (x.1 1) * x.2 1 * puShift + deriv U₂ (x.1 1) * (x.2 3) ^ 2,
          (V₁ (x.1 0) * x.2 0 + V₂ (x.1 1) * x.2 1) * deriv U₃ (x.1 2) * x.2 3, 0] i ∧
      pderivP i (fun y ↦ homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y 0) x =
        ![x.2 0 + V₁ (x.1 0) * puShift, x.2 1 + V₂ (x.1 1) * puShift,
          V₁ (x.1 0) * x.2 0 + V₂ (x.1 1) * x.2 1,
          (V₁ (x.1 0) * x.2 0 + V₂ (x.1 1) * x.2 1) * U₃ (x.1 2) +
            2 * (U₁ (x.1 0) + U₂ (x.1 1)) * x.2 3] i ∧
      pderivQ i (fun y ↦ homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y 1) x =
        ![2 * deriv V₁ (x.1 0) * x.2 0 * puShift + 2 * deriv U₁ (x.1 0) * (x.2 3) ^ 2,
          0, 2 * V₁ (x.1 0) * deriv U₃ (x.1 2) * x.2 0 * x.2 3, 0] i ∧
      pderivP i (fun y ↦ homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y 1) x =
        ![2 * x.2 0 + 2 * V₁ (x.1 0) * puShift, 0, 2 * V₁ (x.1 0) * x.2 0,
          2 * V₁ (x.1 0) * U₃ (x.1 2) * x.2 0 + 4 * U₁ (x.1 0) * x.2 3] i ∧
      pderivQ i (fun y ↦ homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y 2) x =
        ![0, 0, 2 * puShift * deriv U₃ (x.1 2) * x.2 3, 0] i ∧
      pderivP i (fun y ↦ homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y 2) x =
        ![0, 0, 2 * puShift, 2 * puShift * U₃ (x.1 2)] i ∧
      pderivQ i (fun y ↦ homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y 3) x = 0 ∧
      pderivP i (fun y ↦ homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y 3) x =
        ![0, 0, 0, x.2 3] i) := by
  have dV₁ := hV₁.hasDerivAt.comp_hasFDerivAt x (qProjCLM 0).hasFDerivAt
  have dV₂ := hV₂.hasDerivAt.comp_hasFDerivAt x (qProjCLM 1).hasFDerivAt
  have dU₁ := hU₁.hasDerivAt.comp_hasFDerivAt x (qProjCLM 0).hasFDerivAt
  have dU₂ := hU₂.hasDerivAt.comp_hasFDerivAt x (qProjCLM 1).hasFDerivAt
  have dU₃ := hU₃.hasDerivAt.comp_hasFDerivAt x (qProjCLM 2).hasFDerivAt
  have hf0 : HasFDerivAt (fun y ↦ homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y 0) _ x :=
    (((((hasFDerivAt_const (1 / 2 : ℝ) x).mul
      (((pProjCLM 0).hasFDerivAt.pow 2).add ((pProjCLM 1).hasFDerivAt.pow 2))).add
      ((dV₁.mul (pProjCLM 0).hasFDerivAt).mul (pProjCLM 2).hasFDerivAt)).add
      ((dV₂.mul (pProjCLM 1).hasFDerivAt).mul (pProjCLM 2).hasFDerivAt)).add
      ((((dV₁.mul (pProjCLM 0).hasFDerivAt).add (dV₂.mul (pProjCLM 1).hasFDerivAt)).mul dU₃).mul
        (pProjCLM 3).hasFDerivAt)).add
      ((dU₁.add dU₂).mul ((pProjCLM 3).hasFDerivAt.pow 2))
  have hf1 : HasFDerivAt (fun y ↦ homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y 1) _ x :=
    ((((pProjCLM 0).hasFDerivAt.pow 2).add
      ((((hasFDerivAt_const (2 : ℝ) x).mul dV₁).mul (pProjCLM 0).hasFDerivAt).mul
        (pProjCLM 2).hasFDerivAt)).add
      (((((hasFDerivAt_const (2 : ℝ) x).mul dV₁).mul dU₃).mul (pProjCLM 0).hasFDerivAt).mul
        (pProjCLM 3).hasFDerivAt)).add
      (((hasFDerivAt_const (2 : ℝ) x).mul dU₁).mul ((pProjCLM 3).hasFDerivAt.pow 2))
  have hf2 : HasFDerivAt (fun y ↦ homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y 2) _ x :=
    ((pProjCLM 2).hasFDerivAt.add (dU₃.mul (pProjCLM 3).hasFDerivAt)).pow 2
  have hf3 : HasFDerivAt (fun y ↦ homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y 3) _ x :=
    (hasFDerivAt_const (1 / 2 : ℝ) x).mul ((pProjCLM 3).hasFDerivAt.pow 2)
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j
    · exact hf0.differentiableAt
    · exact hf1.differentiableAt
    · exact hf2.differentiableAt
    · exact hf3.differentiableAt
  · simp only [pderivQ_def, pderivP_def, hf0.fderiv, hf1.fderiv, hf2.fderiv, hf3.fderiv]
    have hqAt : ∀ (j : Fin 4) (y : PhaseSpace 4), qProjCLM j y = y.1 j := fun _ _ ↦ rfl
    have hpAt : ∀ (j : Fin 4) (y : PhaseSpace 4), pProjCLM j y = y.2 j := fun _ _ ↦ rfl
    have hqQ : ∀ a b : Fin 4, (qBasisVec a).1 b = if a.1 = b.1 then 1 else 0 := fun a b ↦ by
      simp [qBasisVec_def, PiLp.single_apply, Fin.ext_iff, eq_comm]
    have hqP : ∀ a b : Fin 4, (qBasisVec a).2 b = 0 := fun _ _ ↦ by simp [qBasisVec_def]
    have hpQ : ∀ a b : Fin 4, (pBasisVec a).1 b = 0 := fun _ _ ↦ by simp [pBasisVec_def]
    have hpP : ∀ a b : Fin 4, (pBasisVec a).2 b = if a.1 = b.1 then 1 else 0 := fun a b ↦ by
      simp [pBasisVec_def, PiLp.single_apply, Fin.ext_iff, eq_comm]
    have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    fin_cases i <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · simp only [hqAt, hpAt, hqQ, hqP, hpQ, hpP, hv3,
          add_apply, smul_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply,
          one_div, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.val_zero, Fin.val_one, Fin.val_two,
          Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_add, smul_zero,
          add_zero, smul_eq_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          ite_true, ite_false, Nat.zero_ne_one, Nat.one_ne_zero, OfNat.zero_ne_ofNat,
          OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
        ring

/-- **Conservation of the Eisenhart Momentum `p_w`**: the lifted momentum `lastP` Poisson-commutes
with all four homogenized Hamiltonians under `stdOmega 4`. -/
theorem poissonBracket_stdOmega_homogNonHomogQuad_lastP_eq_zero
    {V₁ V₂ U₁ U₂ U₃ : ℝ → ℝ} {x : PhaseSpace 4}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (hU₁ : DifferentiableAt ℝ U₁ (x.1 0)) (hU₂ : DifferentiableAt ℝ U₂ (x.1 1))
    (hU₃ : DifferentiableAt ℝ U₃ (x.1 2)) (j : Fin 4) :
    (stdOmega 4).poissonBracket
      (fun y ↦ homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y j) lastP x = 0 := by
  have hdiff := (hasFDerivAt_homogNonHomogQuad_all hV₁ hV₂ hU₁ hU₂ hU₃).1 j
  have hlast : lastP (n := 3) = pCoord (Fin.last 3) := by rw [lastP_def, pCoord_def]
  rw [hlast, poissonBracket_stdOmega_eq_sum hdiff
    (by rw [pCoord_def]; exact differentiableAt_pProj _ x)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [pderivQ_pCoord, pderivP_pCoord, mul_zero, sub_zero]
  split_ifs with hi
  · rw [← hi, pderivQ_last_homogNonHomogQuadHamiltonians_eq_zero, zero_mul]
  · exact mul_zero _

/-- **Conservation of `p_w`** under the paper's symplectic form `paperOmega 4`. -/
theorem poissonBracket_paperOmega_homogNonHomogQuad_lastP_eq_zero
    {V₁ V₂ U₁ U₂ U₃ : ℝ → ℝ} {x : PhaseSpace 4}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (hU₁ : DifferentiableAt ℝ U₁ (x.1 0)) (hU₂ : DifferentiableAt ℝ U₂ (x.1 1))
    (hU₃ : DifferentiableAt ℝ U₃ (x.1 2)) (j : Fin 4) :
    (paperOmega 4).poissonBracket
      (fun y ↦ homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y j) lastP x = 0 := by
  rw [poissonBracket_paperOmega_eq_zero_iff]
  exact poissonBracket_stdOmega_homogNonHomogQuad_lastP_eq_zero hV₁ hV₂ hU₁ hU₂ hU₃ j

/-- **Mutual Involution of the 4D Eisenhart-Homogenized System** (`stdOmega 4`):
all four homogeneous quadratic integrals `(Ĥ₁, Ĥ₂, Ĥ₃, Ĥ₄)` are in mutual involution. -/
theorem poissonBracket_stdOmega_homogNonHomogQuadHamiltonians_eq_zero
    {V₁ V₂ U₁ U₂ U₃ : ℝ → ℝ} {x : PhaseSpace 4}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (hU₁ : DifferentiableAt ℝ U₁ (x.1 0)) (hU₂ : DifferentiableAt ℝ U₂ (x.1 1))
    (hU₃ : DifferentiableAt ℝ U₃ (x.1 2)) (a b : Fin 4) :
    (stdOmega 4).poissonBracket
      (fun y ↦ homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y a)
      (fun y ↦ homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y b) x = 0 := by
  obtain ⟨hdiff, hp⟩ := hasFDerivAt_homogNonHomogQuad_all hV₁ hV₂ hU₁ hU₂ hU₃
  rcases hp 0 with ⟨q00, p00, q01, p01, q02, p02, q03, p03⟩
  rcases hp 1 with ⟨q10, p10, q11, p11, q12, p12, q13, p13⟩
  rcases hp 2 with ⟨q20, p20, q21, p21, q22, p22, q23, p23⟩
  rcases hp 3 with ⟨q30, p30, q31, p31, q32, p32, q33, p33⟩
  have hfin4 : ∀ P : Fin 4 → Prop, P 0 → P 1 → P 2 → P 3 → ∀ k, P k := fun P h0 h1 h2 h3 k ↦ by
    fin_cases k <;> assumption
  revert a b
  refine hfin4 _ ?_ ?_ ?_ ?_ <;> refine hfin4 _ ?_ ?_ ?_ ?_ <;>
    · rw [poissonBracket_stdOmega_eq_sum (hdiff _) (hdiff _), Fin.sum_univ_four]
      simp only [q00, p00, q01, p01, q02, p02, q03, p03,
        q10, p10, q11, p11, q12, p12, q13, p13,
        q20, p20, q21, p21, q22, p22, q23, p23,
        q30, p30, q31, p31, q32, p32, q33, p33,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring

/-- **Mutual Involution of the 4D Eisenhart-Homogenized System** (`paperOmega 4`). -/
theorem poissonBracket_paperOmega_homogNonHomogQuadHamiltonians_eq_zero
    {V₁ V₂ U₁ U₂ U₃ : ℝ → ℝ} {x : PhaseSpace 4}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (hU₁ : DifferentiableAt ℝ U₁ (x.1 0)) (hU₂ : DifferentiableAt ℝ U₂ (x.1 1))
    (hU₃ : DifferentiableAt ℝ U₃ (x.1 2)) (a b : Fin 4) :
    (paperOmega 4).poissonBracket
      (fun y ↦ homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y a)
      (fun y ↦ homogNonHomogQuadHamiltonians V₁ V₂ U₁ U₂ U₃ y b) x = 0 := by
  rw [poissonBracket_paperOmega_eq_zero_iff]
  exact poissonBracket_stdOmega_homogNonHomogQuadHamiltonians_eq_zero hV₁ hV₂ hU₁ hU₂ hU₃ a b

/-! ### 2. Higher-order / transcendental 3D system -/

/-- The 3D momentum-dependent transcendental Stäckel lifting matrix
`[[0, 1/2, -V₁(x¹) e^{p₁}], [1, -1/2, -V₂(x²) e^{-p₂}], [0, 0, 1]]`. -/
def transcendentalLiftMatrix (V₁ V₂ : ℝ → ℝ) : PhaseSpace 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  stackelLiftMatrix nonGeodCartBase2D
    (fun i q p ↦ ![-V₁ q * Real.exp p, -V₂ q * Real.exp (-p)] i) (fun _ _ ↦ 1)

/-- Unfolding lemma for `transcendentalLiftMatrix`. -/
theorem transcendentalLiftMatrix_def (V₁ V₂ : ℝ → ℝ) :
    transcendentalLiftMatrix V₁ V₂ =
      stackelLiftMatrix nonGeodCartBase2D
        (fun i q p ↦ ![-V₁ q * Real.exp p, -V₂ q * Real.exp (-p)] i) (fun _ _ ↦ 1) := by rfl

/-- Determinant of `transcendentalLiftMatrix`. -/
@[simp]
theorem det_transcendentalLiftMatrix (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    (transcendentalLiftMatrix V₁ V₂ x).det = -(1 / 2) := by
  rw [transcendentalLiftMatrix_def, det_stackelLiftMatrix, det_nonGeodCartBase2D]; norm_num

/-- `transcendentalLiftMatrix` is row-separated on `PhaseSpace 3`. -/
theorem isRowSeparated_transcendentalLiftMatrix (V₁ V₂ : ℝ → ℝ) :
    IsRowSeparated (transcendentalLiftMatrix V₁ V₂) :=
  isRowSeparated_stackelLiftMatrix isRowSeparated_nonGeodCartBase2D _ _

/-- The Stäckel vector `(p₁² / 2, p₂² / 2, p_u)` on `PhaseSpace 3` for the transcendental lift. -/
def transcendentalLiftVec (x : PhaseSpace 3) : Fin 3 → ℝ :=
  ![(x.2 0) ^ 2 / 2, (x.2 1) ^ 2 / 2, x.2 2]

/-- Unfolding lemma for `transcendentalLiftVec`. -/
theorem transcendentalLiftVec_def (x : PhaseSpace 3) :
    transcendentalLiftVec x = ![(x.2 0) ^ 2 / 2, (x.2 1) ^ 2 / 2, x.2 2] := by rfl

/-- `transcendentalLiftVec` is a separated Stäckel vector. -/
theorem isSeparatedVec_transcendentalLiftVec : IsSeparatedVec transcendentalLiftVec := by
  rw [isSeparatedVec_iff]
  intro i x y _ hp
  fin_cases i <;> simp_all [transcendentalLiftVec_def]

/-- The rescaled 3D transcendental Hamiltonians `(H₁, H₂, H₃)` with `H₁ = raw₀`,
`H₂ = (1 / 2) * raw₁`, and `H₃ = (1 / 2) * raw₂²`. -/
def transcendentalHamiltonians (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) : Fin 3 → ℝ :=
  let raw := stackelHamiltonians (transcendentalLiftMatrix V₁ V₂) transcendentalLiftVec x
  ![raw 0, (1 / 2) * raw 1, (1 / 2) * (raw 2) ^ 2]

/-- Unfolding lemma for `transcendentalHamiltonians`. -/
theorem transcendentalHamiltonians_def (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    transcendentalHamiltonians V₁ V₂ x =
      let raw := stackelHamiltonians (transcendentalLiftMatrix V₁ V₂) transcendentalLiftVec x
      ![raw 0, (1 / 2) * raw 1, (1 / 2) * (raw 2) ^ 2] := by rfl

/-- Explicit formula for the first transcendental Hamiltonian `H₁`. -/
@[simp]
theorem transcendentalHamiltonians_zero (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    transcendentalHamiltonians V₁ V₂ x 0 =
      (1 / 2) * ((x.2 0) ^ 2 + (x.2 1) ^ 2) +
        V₁ (x.1 0) * Real.exp (x.2 0) * x.2 2 +
        V₂ (x.1 1) * Real.exp (-x.2 1) * x.2 2 := by
  have hdet : (transcendentalLiftMatrix V₁ V₂ x).det ≠ 0 := by simp
  rw [transcendentalHamiltonians_def, Matrix.cons_val_zero, transcendentalLiftMatrix_def,
    stackelLiftHamiltonians_three_zero _ _ _ _ x (transcendentalLiftMatrix_def V₁ V₂ ▸ hdet),
    ← transcendentalLiftMatrix_def, det_transcendentalLiftMatrix]
  simp [nonGeodCartBase2D_def, transcendentalLiftVec_def]; ring

/-- Explicit formula for the second transcendental Hamiltonian `H₂`. -/
@[simp]
theorem transcendentalHamiltonians_one (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    transcendentalHamiltonians V₁ V₂ x 1 =
      (1 / 2) * (x.2 0) ^ 2 + V₁ (x.1 0) * Real.exp (x.2 0) * x.2 2 := by
  have hdet : (transcendentalLiftMatrix V₁ V₂ x).det ≠ 0 := by simp
  rw [transcendentalHamiltonians_def, Matrix.cons_val_one, Matrix.cons_val_zero,
    transcendentalLiftMatrix_def,
    stackelLiftHamiltonians_three_one _ _ _ _ x (transcendentalLiftMatrix_def V₁ V₂ ▸ hdet),
    ← transcendentalLiftMatrix_def, det_transcendentalLiftMatrix]
  simp [nonGeodCartBase2D_def, transcendentalLiftVec_def]; ring

/-- Explicit formula for the third transcendental Hamiltonian `H₃ = (1 / 2) * p_u²`. -/
@[simp]
theorem transcendentalHamiltonians_two (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    transcendentalHamiltonians V₁ V₂ x 2 = (1 / 2) * (x.2 2) ^ 2 := by
  have hdet : (transcendentalLiftMatrix V₁ V₂ x).det ≠ 0 := by simp
  change (1 / 2) *
      (stackelHamiltonians (transcendentalLiftMatrix V₁ V₂) transcendentalLiftVec x 2) ^ 2 = _
  rw [transcendentalLiftMatrix_def,
    stackelLiftHamiltonians_three_two _ _ _ _ x (transcendentalLiftMatrix_def V₁ V₂ ▸ hdet),
    ← transcendentalLiftMatrix_def, det_transcendentalLiftMatrix]
  simp [nonGeodCartBase2D_def, transcendentalLiftVec_def]

private theorem differentiableAt_transcendentalLiftMatrix_entry {V₁ V₂ : ℝ → ℝ} {x : PhaseSpace 3}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1)) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ transcendentalLiftMatrix V₁ V₂ y i j) x := by
  rw [transcendentalLiftMatrix_def]
  refine differentiableAt_stackelLiftMatrix
    (fun i' j' ↦ by simp only [nonGeodCartBase2D_def]; exact differentiableAt_const _)
    (fun k ↦ ?_) (differentiableAt_const (1 : ℝ)) i j
  fin_cases k
  · exact ((hV₁.comp x (differentiableAt_qProj 0 x)).fun_neg).fun_mul
      (Real.differentiable_exp.differentiableAt.comp x (differentiableAt_pProj 0 x))
  · exact ((hV₂.comp x (differentiableAt_qProj 1 x)).fun_neg).fun_mul
      (Real.differentiable_exp.differentiableAt.comp x (differentiableAt_pProj 1 x).fun_neg)

private theorem differentiableAt_transcendentalLiftVec_entry (x : PhaseSpace 3) (i : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ transcendentalLiftVec y i) x := by
  fin_cases i
  · exact diffAt_half_pSq 0 x
  · exact diffAt_half_pSq 1 x
  · exact differentiableAt_pProj 2 x

/-- **Mutual Involution of the Transcendental 3D System** (`stdOmega 3`):
`{H_a, H_b} = 0` for all `a, b : Fin 3`. -/
theorem poissonBracket_stdOmega_transcendentalHamiltonians_eq_zero
    {V₁ V₂ : ℝ → ℝ} {x : PhaseSpace 3}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (a b : Fin 3) :
    (stdOmega 3).poissonBracket
      (fun y ↦ transcendentalHamiltonians V₁ V₂ y a)
      (fun y ↦ transcendentalHamiltonians V₁ V₂ y b) x = 0 := by
  let raw : Fin 3 → PhaseSpace 3 → ℝ := fun k y ↦
    stackelHamiltonians (transcendentalLiftMatrix V₁ V₂) transcendentalLiftVec y k
  have hdet : (transcendentalLiftMatrix V₁ V₂ x).det ≠ 0 := by simp
  have hraw_diff : ∀ k, DifferentiableAt ℝ (raw k) x :=
    differentiableAt_stackelHamiltonians (differentiableAt_transcendentalLiftMatrix_entry hV₁ hV₂)
      (differentiableAt_transcendentalLiftVec_entry x) hdet
  have hraw_pb : ∀ j k, (stdOmega 3).poissonBracket (raw j) (raw k) x = 0 :=
    poissonBracket_stackelHamiltonians_eq_zero (isRowSeparated_transcendentalLiftMatrix V₁ V₂)
      isSeparatedVec_transcendentalLiftVec
      (differentiableAt_transcendentalLiftMatrix_entry hV₁ hV₂)
      (differentiableAt_transcendentalLiftVec_entry x) hdet
  let scale : Fin 3 → ℝ → ℝ := ![id, fun t ↦ (1 / 2) * t, fun t ↦ (1 / 2) * t ^ 2]
  have hscale_diff : ∀ k (t : ℝ), DifferentiableAt ℝ (scale k) t := fun k t ↦ by
    fin_cases k <;> dsimp [scale] <;> fun_prop
  have heq : ∀ k, (fun y ↦ transcendentalHamiltonians V₁ V₂ y k) =
      fun y ↦ scale k (raw k y) := fun k ↦ by funext y; fin_cases k <;> rfl
  rw [heq a, heq b, poissonBracket_stdOmega_comp_both (hscale_diff a _) (hscale_diff b _)
    (hraw_diff a) (hraw_diff b), hraw_pb a b, mul_zero]

/-- **Mutual Involution of the Transcendental 3D System** (`paperOmega 3`). -/
theorem poissonBracket_paperOmega_transcendentalHamiltonians_eq_zero
    {V₁ V₂ : ℝ → ℝ} {x : PhaseSpace 3}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (a b : Fin 3) :
    (paperOmega 3).poissonBracket
      (fun y ↦ transcendentalHamiltonians V₁ V₂ y a)
      (fun y ↦ transcendentalHamiltonians V₁ V₂ y b) x = 0 := by
  rw [poissonBracket_paperOmega_eq_zero_iff]
  exact poissonBracket_stdOmega_transcendentalHamiltonians_eq_zero hV₁ hV₂ a b

/-- **Hamilton–Jacobi Separation Equivalence** for the 3D transcendental Stäckel lift. -/
theorem hamiltonJacobi_transcendental_iff_separation
    (V₁ V₂ : ℝ → ℝ) (W : EuclideanSpace ℝ (Fin 3) → ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (h : Fin 3 → ℝ) :
    stackelHamiltonians (transcendentalLiftMatrix V₁ V₂) transcendentalLiftVec
        (q, gradient W q) = h ↔
      ((gradient W q 0) ^ 2 / 2 - (1 / 2) * h 1 +
          V₁ (q 0) * Real.exp (gradient W q 0) * h 2 = 0) ∧
      ((gradient W q 1) ^ 2 / 2 - h 0 + (1 / 2) * h 1 +
          V₂ (q 1) * Real.exp (-gradient W q 1) * h 2 = 0) ∧
      (gradient W q 2 - h 2 = 0) := by
  have hdet : (transcendentalLiftMatrix V₁ V₂ (q, gradient W q)).det ≠ 0 := by simp
  rw [transcendentalLiftMatrix_def, hamiltonJacobi_three_iff_separation _ _ _ _ W q h
    (transcendentalLiftMatrix_def V₁ V₂ ▸ hdet)]
  simp only [nonGeodCartBase2D_def, transcendentalLiftVec_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  exact ⟨fun ⟨e0, e1, e2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨e0, e1, e2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-! ### 3. Lifted 4D Hamiltonians with explicit linear terms in the momenta -/

/-- Intermediate 3D Stäckel lift matrix
`[[0, 1/2, -V₁(x¹) + p₁], [1, -1/2, -V₂(x²) + p₂], [0, 0, 1]]`. -/
def linearTermLift3DMatrix (V₁ V₂ : ℝ → ℝ) : PhaseSpace 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  stackelLiftMatrix nonGeodCartBase2D (fun i q p ↦ ![-V₁ q + p, -V₂ q + p] i) (fun _ _ ↦ 1)

/-- Unfolding lemma for `linearTermLift3DMatrix`. -/
theorem linearTermLift3DMatrix_def (V₁ V₂ : ℝ → ℝ) :
    linearTermLift3DMatrix V₁ V₂ =
      stackelLiftMatrix nonGeodCartBase2D (fun i q p ↦ ![-V₁ q + p, -V₂ q + p] i)
        (fun _ _ ↦ 1) := by rfl

/-- Determinant of `linearTermLift3DMatrix`. -/
@[simp]
theorem det_linearTermLift3DMatrix (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    (linearTermLift3DMatrix V₁ V₂ x).det = -(1 / 2) := by
  rw [linearTermLift3DMatrix_def, det_stackelLiftMatrix, det_nonGeodCartBase2D]; norm_num

/-- `linearTermLift3DMatrix` is row-separated on `PhaseSpace 3`. -/
theorem isRowSeparated_linearTermLift3DMatrix (V₁ V₂ : ℝ → ℝ) :
    IsRowSeparated (linearTermLift3DMatrix V₁ V₂) :=
  isRowSeparated_stackelLiftMatrix isRowSeparated_nonGeodCartBase2D _ _

/-- Fourth-column coupling `(-W₁(x¹) + p₁, -W₂(x²) + p₂, -W₃(u₁))` of `linearTermLift4DMatrix`. -/
def linearTermLift4DCol (W₁ W₂ W₃ : ℝ → ℝ) : Fin 3 → ℝ → ℝ → ℝ :=
  fun i q p ↦ ![-W₁ q + p, -W₂ q + p, -W₃ q] i

/-- Unfolding lemma for `linearTermLift4DCol`. -/
theorem linearTermLift4DCol_def (W₁ W₂ W₃ : ℝ → ℝ) (i : Fin 3) (q p : ℝ) :
    linearTermLift4DCol W₁ W₂ W₃ i q p = ![-W₁ q + p, -W₂ q + p, -W₃ q] i := by rfl

/-- The 4D Stäckel lifting matrix `ℒ^{(4)}(q, p)` with top-left `3 × 3` block
`linearTermLift3DMatrix V₁ V₂`, fourth column `(-W₁(x¹) + p₁, -W₂(x²) + p₂, -W₃(u₁), 1)`, and
zero bottom-left row. -/
def linearTermLift4DMatrix (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) :
    PhaseSpace 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  stackelLiftMatrix (linearTermLift3DMatrix V₁ V₂) (linearTermLift4DCol W₁ W₂ W₃) (fun _ _ ↦ 1)

/-- Unfolding lemma for `linearTermLift4DMatrix`. -/
theorem linearTermLift4DMatrix_def (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) :
    linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃ =
      stackelLiftMatrix (linearTermLift3DMatrix V₁ V₂) (linearTermLift4DCol W₁ W₂ W₃)
        (fun _ _ ↦ 1) := by rfl

/-- Determinant of `linearTermLift4DMatrix`: `det ℒ^{(4)} = -1/2 ≠ 0`. -/
@[simp]
theorem det_linearTermLift4DMatrix (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) (x : PhaseSpace 4) :
    (linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃ x).det = -(1 / 2) := by
  rw [linearTermLift4DMatrix_def, det_stackelLiftMatrix, det_linearTermLift3DMatrix]; norm_num

/-- `linearTermLift4DMatrix` is row-separated on `PhaseSpace 4`. -/
theorem isRowSeparated_linearTermLift4DMatrix (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) :
    IsRowSeparated (linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃) :=
  isRowSeparated_stackelLiftMatrix (isRowSeparated_linearTermLift3DMatrix V₁ V₂) _ _

/-- The Stäckel vector `(p₁² / 2, p₂² / 2, p_{u₁}, p_{u₂})` on `PhaseSpace 4`. -/
def linearTermLift4DVec (x : PhaseSpace 4) : Fin 4 → ℝ :=
  ![(x.2 0) ^ 2 / 2, (x.2 1) ^ 2 / 2, x.2 2, x.2 3]

/-- Unfolding lemma for `linearTermLift4DVec`. -/
theorem linearTermLift4DVec_def (x : PhaseSpace 4) :
    linearTermLift4DVec x = ![(x.2 0) ^ 2 / 2, (x.2 1) ^ 2 / 2, x.2 2, x.2 3] := by rfl

/-- `linearTermLift4DVec` is a separated Stäckel vector on `PhaseSpace 4`. -/
theorem isSeparatedVec_linearTermLift4DVec : IsSeparatedVec linearTermLift4DVec := by
  rw [isSeparatedVec_iff]
  intro i x y _ hp
  fin_cases i <;> simp_all [linearTermLift4DVec_def]

/-- The 4D quadratic integrable Hamiltonians `(H₁, H₂, H₃, H₄)` with linear momentum terms. -/
def linearTermLift4DHamiltonians (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) (x : PhaseSpace 4) : Fin 4 → ℝ :=
  stackelHamiltonians (linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃) linearTermLift4DVec x

/-- Unfolding lemma for `linearTermLift4DHamiltonians`. -/
theorem linearTermLift4DHamiltonians_def (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) (x : PhaseSpace 4) :
    linearTermLift4DHamiltonians V₁ V₂ W₁ W₂ W₃ x =
      stackelHamiltonians (linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃) linearTermLift4DVec x := by rfl

private theorem inv_linearTermLift3DMatrix (V₁ V₂ : ℝ → ℝ) (y : PhaseSpace 3) :
    (linearTermLift3DMatrix V₁ V₂ y)⁻¹ =
      !![1, 1, (V₁ (y.1 0) - y.2 0) + (V₂ (y.1 1) - y.2 1);
         2, 0, 2 * (V₁ (y.1 0) - y.2 0);
         0, 0, 1] := by
  have hS : (nonGeodCartBase2D (dropLastPhase y)).det ≠ 0 := by simp
  have hfin3 : ∀ P : Fin 3 → Prop, P 0 → P 1 → P 2 → ∀ k, P k := fun P h0 h1 h2 k ↦ by
    fin_cases k <;> assumption
  ext i j
  revert i j
  have c0 : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
  have c1 : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
  have c2 : (2 : Fin 3) = Fin.last 2 := rfl
  have hM : linearTermLift3DMatrix V₁ V₂ y =
      stackelLiftMatrix nonGeodCartBase2D (fun i q p ↦ ![-V₁ q + p, -V₂ q + p] i)
        (fun _ _ ↦ 1) y :=
    congrFun (linearTermLift3DMatrix_def V₁ V₂) y
  refine hfin3 _ (hfin3 _ ?_ ?_ ?_) (hfin3 _ ?_ ?_ ?_) (hfin3 _ ?_ ?_ ?_)
  · rw [congrArg (fun M ↦ M⁻¹ 0 0) hM, c0,
      inv_stackelLiftMatrix_castSucc_castSucc _ _ _ y hS one_ne_zero, inv_nonGeodCartBase2D]
    simp
  · rw [congrArg (fun M ↦ M⁻¹ 0 1) hM, c0, c1,
      inv_stackelLiftMatrix_castSucc_castSucc _ _ _ y hS one_ne_zero, inv_nonGeodCartBase2D]
    simp
  · rw [congrArg (fun M ↦ M⁻¹ 0 2) hM, c0, c2,
      inv_stackelLiftMatrix_castSucc_last _ _ _ y hS one_ne_zero, inv_nonGeodCartBase2D]
    simp [Fin.sum_univ_two]; ring
  · rw [congrArg (fun M ↦ M⁻¹ 1 0) hM, c1, c0,
      inv_stackelLiftMatrix_castSucc_castSucc _ _ _ y hS one_ne_zero, inv_nonGeodCartBase2D]
    simp
  · rw [congrArg (fun M ↦ M⁻¹ 1 1) hM, c1,
      inv_stackelLiftMatrix_castSucc_castSucc _ _ _ y hS one_ne_zero, inv_nonGeodCartBase2D]
    simp
  · rw [congrArg (fun M ↦ M⁻¹ 1 2) hM, c1, c2,
      inv_stackelLiftMatrix_castSucc_last _ _ _ y hS one_ne_zero, inv_nonGeodCartBase2D]
    simp [Fin.sum_univ_two]; ring
  · rw [congrArg (fun M ↦ M⁻¹ 2 0) hM, c2, c0,
      inv_stackelLiftMatrix_last_castSucc _ _ _ y hS one_ne_zero]; simp
  · rw [congrArg (fun M ↦ M⁻¹ 2 1) hM, c2, c1,
      inv_stackelLiftMatrix_last_castSucc _ _ _ y hS one_ne_zero]; simp
  · rw [congrArg (fun M ↦ M⁻¹ 2 2) hM, c2,
      inv_stackelLiftMatrix_last_last _ _ _ y hS one_ne_zero]; simp

/-- Explicit formula for the fourth Hamiltonian `H₄ = p_{u₂}` of the 4D linear-momentum lift. -/
@[simp]
theorem linearTermLift4DHamiltonians_three (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) (x : PhaseSpace 4) :
    linearTermLift4DHamiltonians V₁ V₂ W₁ W₂ W₃ x 3 = x.2 3 := by
  have hS : (linearTermLift3DMatrix V₁ V₂ (dropLastPhase x)).det ≠ 0 := by simp
  change stackelHamiltonians (stackelLiftMatrix _ _ _) linearTermLift4DVec x (Fin.last 3) = _
  rw [stackelLiftHamiltonians_last _ _ _ _ x hS one_ne_zero]
  simp [linearTermLift4DVec_def]

/-- Explicit formula for the third Hamiltonian `H₃ = p_{u₁} + W₃(u₁) p_{u₂}`. -/
@[simp]
theorem linearTermLift4DHamiltonians_two (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) (x : PhaseSpace 4) :
    linearTermLift4DHamiltonians V₁ V₂ W₁ W₂ W₃ x 2 = x.2 2 + W₃ (x.1 2) * x.2 3 := by
  have hS : (linearTermLift3DMatrix V₁ V₂ (dropLastPhase x)).det ≠ 0 := by simp
  change stackelHamiltonians (stackelLiftMatrix _ _ _) linearTermLift4DVec x
      (2 : Fin 3).castSucc = _
  rw [stackelLiftHamiltonians_castSucc _ _ _ _ x hS one_ne_zero 2, inv_linearTermLift3DMatrix]
  simp [Fin.sum_univ_three, linearTermLift4DVec_def, linearTermLift4DCol]

/-- Explicit formula for `H₂`, with explicit linear-in-momentum terms `2 V₁(x¹) p_{u₁}` and
`2 (V₁(x¹) W₃(u₁) + W₁(x¹)) p_{u₂}`. -/
@[simp]
theorem linearTermLift4DHamiltonians_one (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) (x : PhaseSpace 4) :
    linearTermLift4DHamiltonians V₁ V₂ W₁ W₂ W₃ x 1 =
      (x.2 0) ^ 2 - 2 * x.2 0 * x.2 2 - 2 * (W₃ (x.1 2) + 1) * x.2 0 * x.2 3 +
        2 * V₁ (x.1 0) * x.2 2 + 2 * (V₁ (x.1 0) * W₃ (x.1 2) + W₁ (x.1 0)) * x.2 3 := by
  have hS : (linearTermLift3DMatrix V₁ V₂ (dropLastPhase x)).det ≠ 0 := by simp
  change stackelHamiltonians (stackelLiftMatrix _ _ _) linearTermLift4DVec x
      (1 : Fin 3).castSucc = _
  rw [stackelLiftHamiltonians_castSucc _ _ _ _ x hS one_ne_zero 1, inv_linearTermLift3DMatrix]
  simp [Fin.sum_univ_three, linearTermLift4DVec_def, linearTermLift4DCol]; ring

/-- Explicit formula for `H₁`, exhibiting its homogeneous quadratic momentum part together with
explicit linear momentum terms. -/
@[simp]
theorem linearTermLift4DHamiltonians_zero (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) (x : PhaseSpace 4) :
    linearTermLift4DHamiltonians V₁ V₂ W₁ W₂ W₃ x 0 =
      (1 / 2) * ((x.2 0) ^ 2 + (x.2 1) ^ 2) - (x.2 0 + x.2 1) * x.2 2 -
        (W₃ (x.1 2) + 1) * (x.2 0 + x.2 1) * x.2 3 +
        (V₁ (x.1 0) + V₂ (x.1 1)) * x.2 2 +
        ((V₁ (x.1 0) + V₂ (x.1 1)) * W₃ (x.1 2) + W₁ (x.1 0) + W₂ (x.1 1)) * x.2 3 := by
  have hS : (linearTermLift3DMatrix V₁ V₂ (dropLastPhase x)).det ≠ 0 := by simp
  change stackelHamiltonians (stackelLiftMatrix _ _ _) linearTermLift4DVec x
      (0 : Fin 3).castSucc = _
  rw [stackelLiftHamiltonians_castSucc _ _ _ _ x hS one_ne_zero 0, inv_linearTermLift3DMatrix]
  simp [Fin.sum_univ_three, linearTermLift4DVec_def, linearTermLift4DCol]; ring

/-- **Quadratic-Plus-Linear Momentum Scaling** of `linearTermLift4DHamiltonians` under `p ↦ c • p`.
-/
theorem linearTermLift4DHamiltonians_zero_smul_snd (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ)
    (x : PhaseSpace 4) (c : ℝ) :
    linearTermLift4DHamiltonians V₁ V₂ W₁ W₂ W₃ (x.1, c • x.2) 0 =
      c ^ 2 *
          ((1 / 2) * ((x.2 0) ^ 2 + (x.2 1) ^ 2) - (x.2 0 + x.2 1) * x.2 2 -
            (W₃ (x.1 2) + 1) * (x.2 0 + x.2 1) * x.2 3) +
        c *
          ((V₁ (x.1 0) + V₂ (x.1 1)) * x.2 2 +
            ((V₁ (x.1 0) + V₂ (x.1 1)) * W₃ (x.1 2) + W₁ (x.1 0) + W₂ (x.1 1)) * x.2 3) := by
  simp; ring

private theorem differentiableAt_linearTermLift4DMatrix_entry {V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ}
    {x : PhaseSpace 4}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (hW₁ : DifferentiableAt ℝ W₁ (x.1 0)) (hW₂ : DifferentiableAt ℝ W₂ (x.1 1))
    (hW₃ : DifferentiableAt ℝ W₃ (x.1 2)) (i j : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃ y i j) x := by
  rw [linearTermLift4DMatrix_def]
  refine differentiableAt_stackelLiftMatrix (fun i' j' ↦ ?_) (fun k ↦ ?_)
    (differentiableAt_const (1 : ℝ)) i j
  · rw [linearTermLift3DMatrix_def]
    refine differentiableAt_stackelLiftMatrix
      (fun a b ↦ by simp only [nonGeodCartBase2D_def]; exact differentiableAt_const _)
      (fun m ↦ ?_) (differentiableAt_const (1 : ℝ)) i' j'
    fin_cases m
    · have hV₁' : DifferentiableAt ℝ V₁ ((dropLastPhase x).1 0) :=
        (dropLastPhase_fst_apply x 0).symm ▸ hV₁
      exact ((hV₁'.comp (dropLastPhase x) (differentiableAt_qProj 0 _)).fun_neg).fun_add
        (differentiableAt_pProj 0 _)
    · have hV₂' : DifferentiableAt ℝ V₂ ((dropLastPhase x).1 1) :=
        (dropLastPhase_fst_apply x 1).symm ▸ hV₂
      exact ((hV₂'.comp (dropLastPhase x) (differentiableAt_qProj 1 _)).fun_neg).fun_add
        (differentiableAt_pProj 1 _)
  · fin_cases k
    · exact ((hW₁.comp x (differentiableAt_qProj 0 x)).fun_neg).fun_add
        (differentiableAt_pProj 0 x)
    · exact ((hW₂.comp x (differentiableAt_qProj 1 x)).fun_neg).fun_add
        (differentiableAt_pProj 1 x)
    · exact (hW₃.comp x (differentiableAt_qProj 2 x)).fun_neg

private theorem differentiableAt_linearTermLift4DVec_entry (x : PhaseSpace 4) (i : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ linearTermLift4DVec y i) x := by
  fin_cases i
  · exact diffAt_half_pSq 0 x
  · exact diffAt_half_pSq 1 x
  · exact differentiableAt_pProj 2 x
  · exact differentiableAt_pProj 3 x

/-- **Mutual Involution of the 4D Linear-Momentum Lift** (`stdOmega 4`):
all four Hamiltonians `(H₁, H₂, H₃, H₄)` are in mutual involution. -/
theorem poissonBracket_stdOmega_linearTermLift4DHamiltonians_eq_zero
    {V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ} {x : PhaseSpace 4}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (hW₁ : DifferentiableAt ℝ W₁ (x.1 0)) (hW₂ : DifferentiableAt ℝ W₂ (x.1 1))
    (hW₃ : DifferentiableAt ℝ W₃ (x.1 2)) (a b : Fin 4) :
    (stdOmega 4).poissonBracket
      (fun y ↦ linearTermLift4DHamiltonians V₁ V₂ W₁ W₂ W₃ y a)
      (fun y ↦ linearTermLift4DHamiltonians V₁ V₂ W₁ W₂ W₃ y b) x = 0 := by
  have hdet : (linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃ x).det ≠ 0 := by simp
  exact poissonBracket_stackelHamiltonians_eq_zero
    (isRowSeparated_linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃)
    isSeparatedVec_linearTermLift4DVec
    (differentiableAt_linearTermLift4DMatrix_entry hV₁ hV₂ hW₁ hW₂ hW₃)
    (differentiableAt_linearTermLift4DVec_entry x) hdet a b

/-- **Mutual Involution of the 4D Linear-Momentum Lift** (`paperOmega 4`). -/
theorem poissonBracket_paperOmega_linearTermLift4DHamiltonians_eq_zero
    {V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ} {x : PhaseSpace 4}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (hW₁ : DifferentiableAt ℝ W₁ (x.1 0)) (hW₂ : DifferentiableAt ℝ W₂ (x.1 1))
    (hW₃ : DifferentiableAt ℝ W₃ (x.1 2)) (a b : Fin 4) :
    (paperOmega 4).poissonBracket
      (fun y ↦ linearTermLift4DHamiltonians V₁ V₂ W₁ W₂ W₃ y a)
      (fun y ↦ linearTermLift4DHamiltonians V₁ V₂ W₁ W₂ W₃ y b) x = 0 := by
  rw [poissonBracket_paperOmega_eq_zero_iff]
  exact poissonBracket_stdOmega_linearTermLift4DHamiltonians_eq_zero hV₁ hV₂ hW₁ hW₂ hW₃ a b

/-- **Hamilton–Jacobi Separation Equivalence** for the 4D linear-momentum lift. -/
theorem hamiltonJacobi_linearTermLift4D_iff_separation
    (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) (W : EuclideanSpace ℝ (Fin 4) → ℝ)
    (q : EuclideanSpace ℝ (Fin 4)) (h : Fin 4 → ℝ) :
    linearTermLift4DHamiltonians V₁ V₂ W₁ W₂ W₃ (q, gradient W q) = h ↔
      ((gradient W q 0) ^ 2 / 2 - (1 / 2) * h 1 - (-V₁ (q 0) + gradient W q 0) * h 2 -
          (-W₁ (q 0) + gradient W q 0) * h 3 = 0) ∧
      ((gradient W q 1) ^ 2 / 2 - h 0 + (1 / 2) * h 1 -
          (-V₂ (q 1) + gradient W q 1) * h 2 - (-W₂ (q 1) + gradient W q 1) * h 3 = 0) ∧
      (gradient W q 2 - h 2 + W₃ (q 2) * h 3 = 0) ∧
      (gradient W q 3 - h 3 = 0) := by
  have hdet : (linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃ (q, gradient W q)).det ≠ 0 := by simp
  rw [linearTermLift4DHamiltonians_def, hamiltonJacobi_iff_separation _ _ W q h hdet]
  set M := linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃ (q, gradient W q)
  have hall :
      (∀ i : Fin 4, linearTermLift4DVec (q, gradient W q) i - ∑ j : Fin 4, M i j * h j = 0) ↔
        (linearTermLift4DVec (q, gradient W q) 0 - ∑ j : Fin 4, M 0 j * h j = 0) ∧
        (linearTermLift4DVec (q, gradient W q) 1 - ∑ j : Fin 4, M 1 j * h j = 0) ∧
        (linearTermLift4DVec (q, gradient W q) 2 - ∑ j : Fin 4, M 2 j * h j = 0) ∧
        (linearTermLift4DVec (q, gradient W q) 3 - ∑ j : Fin 4, M 3 j * h j = 0) :=
    ⟨fun H ↦ ⟨H 0, H 1, H 2, H 3⟩,
      fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩
  rw [hall]
  have e0 : (0 : Fin 4) = (0 : Fin 3).castSucc := rfl
  have e1 : (1 : Fin 4) = (1 : Fin 3).castSucc := rfl
  have e2 : (2 : Fin 4) = (2 : Fin 3).castSucc := rfl
  have e3 : (3 : Fin 4) = Fin.last 3 := rfl
  have c0 : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
  have c1 : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
  have c2 : (2 : Fin 3) = Fin.last 2 := rfl
  have hfin4 : ∀ P : Fin 4 → Prop, P 0 → P 1 → P 2 → P 3 → ∀ k, P k := fun P h0 h1 h2 h3 k ↦ by
    fin_cases k <;> assumption
  have mEntry : ∀ i j : Fin 4, M i j =
      !![0, 1 / 2, -V₁ (q 0) + gradient W q 0, -W₁ (q 0) + gradient W q 0;
         1, -(1 / 2), -V₂ (q 1) + gradient W q 1, -W₂ (q 1) + gradient W q 1;
         0, 0, 1, -W₃ (q 2);
         0, 0, 0, 1] i j := by
    refine hfin4 _
      (hfin4 _ ?_ ?_ ?_ ?_) (hfin4 _ ?_ ?_ ?_ ?_) (hfin4 _ ?_ ?_ ?_ ?_) (hfin4 _ ?_ ?_ ?_ ?_)
    · rw [show M 0 0 = linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃ (q, gradient W q) 0 0 from rfl,
        e0, linearTermLift4DMatrix_def, stackelLiftMatrix_castSucc_castSucc,
        linearTermLift3DMatrix_def, c0, stackelLiftMatrix_castSucc_castSucc]
      simp [nonGeodCartBase2D_def]
    · rw [show M 0 1 = linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃ (q, gradient W q) 0 1 from rfl,
        e0, e1, linearTermLift4DMatrix_def, stackelLiftMatrix_castSucc_castSucc,
        linearTermLift3DMatrix_def, c0, c1, stackelLiftMatrix_castSucc_castSucc]
      simp [nonGeodCartBase2D_def]
    · rw [show M 0 2 = linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃ (q, gradient W q) 0 2 from rfl,
        e0, e2, linearTermLift4DMatrix_def, stackelLiftMatrix_castSucc_castSucc,
        linearTermLift3DMatrix_def, c0, c2, stackelLiftMatrix_castSucc_last]; simp
    · rw [show M 0 3 = linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃ (q, gradient W q) 0 3 from rfl,
        e0, e3, linearTermLift4DMatrix_def, stackelLiftMatrix_castSucc_last]
      simp [linearTermLift4DCol]
    · rw [show M 1 0 = linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃ (q, gradient W q) 1 0 from rfl,
        e1, e0, linearTermLift4DMatrix_def, stackelLiftMatrix_castSucc_castSucc,
        linearTermLift3DMatrix_def, c1, c0, stackelLiftMatrix_castSucc_castSucc]
      simp [nonGeodCartBase2D_def]
    · rw [show M 1 1 = linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃ (q, gradient W q) 1 1 from rfl,
        e1, linearTermLift4DMatrix_def, stackelLiftMatrix_castSucc_castSucc,
        linearTermLift3DMatrix_def, c1, stackelLiftMatrix_castSucc_castSucc]
      simp [nonGeodCartBase2D_def]
    · rw [show M 1 2 = linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃ (q, gradient W q) 1 2 from rfl,
        e1, e2, linearTermLift4DMatrix_def, stackelLiftMatrix_castSucc_castSucc,
        linearTermLift3DMatrix_def, c1, c2, stackelLiftMatrix_castSucc_last]; simp
    · rw [show M 1 3 = linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃ (q, gradient W q) 1 3 from rfl,
        e1, e3, linearTermLift4DMatrix_def, stackelLiftMatrix_castSucc_last]
      simp [linearTermLift4DCol]
    · rw [show M 2 0 = linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃ (q, gradient W q) 2 0 from rfl,
        e2, e0, linearTermLift4DMatrix_def, stackelLiftMatrix_castSucc_castSucc,
        linearTermLift3DMatrix_def, c2, c0, stackelLiftMatrix_last_castSucc]; simp
    · rw [show M 2 1 = linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃ (q, gradient W q) 2 1 from rfl,
        e2, e1, linearTermLift4DMatrix_def, stackelLiftMatrix_castSucc_castSucc,
        linearTermLift3DMatrix_def, c2, c1, stackelLiftMatrix_last_castSucc]; simp
    · rw [show M 2 2 = linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃ (q, gradient W q) 2 2 from rfl,
        e2, linearTermLift4DMatrix_def, stackelLiftMatrix_castSucc_castSucc,
        linearTermLift3DMatrix_def, c2, stackelLiftMatrix_last_last]; simp
    · rw [show M 2 3 = linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃ (q, gradient W q) 2 3 from rfl,
        e2, e3, linearTermLift4DMatrix_def, stackelLiftMatrix_castSucc_last]
      simp [linearTermLift4DCol]
    · rw [show M 3 0 = linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃ (q, gradient W q) 3 0 from rfl,
        e3, e0, linearTermLift4DMatrix_def, stackelLiftMatrix_last_castSucc]; simp
    · rw [show M 3 1 = linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃ (q, gradient W q) 3 1 from rfl,
        e3, e1, linearTermLift4DMatrix_def, stackelLiftMatrix_last_castSucc]; simp
    · rw [show M 3 2 = linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃ (q, gradient W q) 3 2 from rfl,
        e3, e2, linearTermLift4DMatrix_def, stackelLiftMatrix_last_castSucc]; simp
    · rw [show M 3 3 = linearTermLift4DMatrix V₁ V₂ W₁ W₂ W₃ (q, gradient W q) 3 3 from rfl,
        e3, linearTermLift4DMatrix_def, stackelLiftMatrix_last_last]; simp
  simp only [Fin.sum_univ_four, mEntry, linearTermLift4DVec_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  exact ⟨fun ⟨s0, s1, s2, s3⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨s0, s1, s2, s3⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

end Papers.arxiv_2509_19950
