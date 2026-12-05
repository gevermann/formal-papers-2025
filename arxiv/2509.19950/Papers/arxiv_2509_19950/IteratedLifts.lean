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

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Papers.arxiv_2509_19950.StackelLift
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Symplectic.StandardCompatible

/-!
# Iterated Geodesic Stäckel Lifts and Riemannian Lifted Gauge Symplectomorphism

This module formalizes the three-dimensional and four-dimensional momentum-dependent geodesic
Stäckel lifts, the alternative Stäckel basis and its gauge-covariant completion of squares,
closedness (`dA = 0`) and exactness of the induced magnetic one-form, the Riemannian lifted
gauge diffeomorphism and its symplectomorphism property, and the general iterative geodesic
Stäckel lift in arbitrary dimension under standard Lean axioms.

## Main declarations

* `cartStackelBase2D`, `geodesicLift3DMatrix`, `geodesicLift3DVec`,
  `geodesicLift3DHamiltonians`: base 2D Cartesian Stäckel matrix, 3D momentum-dependent geodesic
  lifting matrix, explicit rescaled geodesic Hamiltonians, degree-2 momentum homogeneity, and
  mutual involution.
* `tildeGeodesic3DHamiltonians`, `tildeGeodesic3DHamiltonians_zero_eq_gaugeCovariant`:
  alternative Stäckel basis `(H₁ + H₃, H₂, H₃)`, mutual involution, and gauge-covariant
  completion-of-squares identity.
* `magneticPotentialForm`, `mextDerivₗ_magneticPotentialForm_eq_zero`,
  `mextDerivₗ_gaugeScalarForm_eq_magneticPotentialForm`: smooth magnetic potential 1-form
  `V₁(x¹) dx¹ + V₂(x²) dx²`, vanishing exterior derivative (`curl A = 0`), and exactness.
* `riemannianGaugeEquiv`, `mpullback_riemannianGaugeEquiv_stdOmega`,
  `mpullback_riemannianGaugeEquiv_paperOmega`, `nonmagneticGeodesicH₁`,
  `nonmagneticGeodesicH₁_comp_riemannianGaugeEquiv`: Riemannian lifted gauge diffeomorphism,
  symplectomorphism proofs for `stdOmega 3` and `paperOmega 3`, and pullback to `H̃₁`.
* `geodesicLift4DMatrix`, `geodesicLift4DVec`, `geodesicLift4DHamiltonians`: iterated 4D
  geodesic Stäckel lift, explicit Hamiltonians, degree-2 homogeneity, and mutual involution.
* `geodesicMomLiftMatrix`, `geodesicMomLiftHamiltonians`, `IsGradedGeodesicSystem`,
  `gradedGeodesicLiftMatrix`, `gradedGeodesicHamiltonians`: general single-step and multi-step
  iterative geodesic lifts preserving row-separability, degree-2 momentum homogeneity, and
  mutual involution in every dimension.

## Source correspondence

* Kubů and Tempesta, *Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation*
  (`arXiv:2509.19950v4`): Section `\ref{sec:5}`, `\ref{eq:4.1}`, `\ref{Stackel Riem lift}`,
  and `\ref{gauge riem lift}`.
-/

public section

noncomputable section

open scoped Manifold ContDiff InnerProductSpace Gradient Matrix

namespace Papers.arxiv_2509_19950

/-! ### 0. Internal calculus and Poisson-bracket helpers -/

private theorem contDiff_qCoord {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (fun x : PhaseSpace n ↦ x.1 i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst

private theorem contDiff_pCoord {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (fun x : PhaseSpace n ↦ x.2 i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd

private theorem differentiableAt_qCoord {n : ℕ} (i : Fin n) (x : PhaseSpace n) :
    DifferentiableAt ℝ (fun y : PhaseSpace n ↦ y.1 i) x :=
  (contDiff_qCoord i).differentiable (by simp) x

private theorem differentiableAt_pCoord {n : ℕ} (i : Fin n) (x : PhaseSpace n) :
    DifferentiableAt ℝ (fun y : PhaseSpace n ↦ y.2 i) x :=
  (contDiff_pCoord i).differentiable (by simp) x

private theorem pderivQ_comp_scalar {n : ℕ} (i : Fin n) {φ : ℝ → ℝ} {F : PhaseSpace n → ℝ}
    {x : PhaseSpace n} (hφ : DifferentiableAt ℝ φ (F x)) (hF : DifferentiableAt ℝ F x) :
    pderivQ i (fun y ↦ φ (F y)) x = deriv φ (F x) * pderivQ i F x := by
  rw [pderivQ_def]
  change fderiv ℝ (φ ∘ F) x (qBasisVec i) = _
  rw [(hφ.hasDerivAt.comp_hasFDerivAt x hF.hasFDerivAt).fderiv]
  simp [pderivQ_def]

private theorem pderivP_comp_scalar {n : ℕ} (i : Fin n) {φ : ℝ → ℝ} {F : PhaseSpace n → ℝ}
    {x : PhaseSpace n} (hφ : DifferentiableAt ℝ φ (F x)) (hF : DifferentiableAt ℝ F x) :
    pderivP i (fun y ↦ φ (F y)) x = deriv φ (F x) * pderivP i F x := by
  rw [pderivP_def]
  change fderiv ℝ (φ ∘ F) x (pBasisVec i) = _
  rw [(hφ.hasDerivAt.comp_hasFDerivAt x hF.hasFDerivAt).fderiv]
  simp [pderivP_def]

private theorem poissonBracket_stdOmega_comp {n : ℕ} {φ ψ : ℝ → ℝ} {F G : PhaseSpace n → ℝ}
    {x : PhaseSpace n} (hφ : DifferentiableAt ℝ φ (F x)) (hψ : DifferentiableAt ℝ ψ (G x))
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    (stdOmega n).poissonBracket (fun y ↦ φ (F y)) (fun y ↦ ψ (G y)) x =
      deriv φ (F x) * deriv ψ (G x) * (stdOmega n).poissonBracket F G x := by
  have hφF : DifferentiableAt ℝ (fun y ↦ φ (F y)) x := hφ.comp x hF
  have hψG : DifferentiableAt ℝ (fun y ↦ ψ (G y)) x := hψ.comp x hG
  rw [poissonBracket_stdOmega_eq_sum hφF hψG,
    poissonBracket_stdOmega_eq_sum hF hG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pderivQ_comp_scalar i hφ hF, pderivP_comp_scalar i hψ hG,
    pderivP_comp_scalar i hφ hF, pderivQ_comp_scalar i hψ hG]
  ring

private theorem poissonBracket_stdOmega_add_left {n : ℕ} {F₁ F₂ G : PhaseSpace n → ℝ}
    {x : PhaseSpace n} (hF₁ : DifferentiableAt ℝ F₁ x) (hF₂ : DifferentiableAt ℝ F₂ x)
    (hG : DifferentiableAt ℝ G x) :
    (stdOmega n).poissonBracket (fun y ↦ F₁ y + F₂ y) G x =
      (stdOmega n).poissonBracket F₁ G x + (stdOmega n).poissonBracket F₂ G x := by
  rw [poissonBracket_stdOmega_eq_sum (hF₁.fun_add hF₂) hG,
    poissonBracket_stdOmega_eq_sum hF₁ hG, poissonBracket_stdOmega_eq_sum hF₂ hG,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pderivQ_add i hF₁ hF₂, pderivP_add i hF₁ hF₂]
  ring

private theorem poissonBracket_stdOmega_add_right {n : ℕ} {F G₁ G₂ : PhaseSpace n → ℝ}
    {x : PhaseSpace n} (hF : DifferentiableAt ℝ F x) (hG₁ : DifferentiableAt ℝ G₁ x)
    (hG₂ : DifferentiableAt ℝ G₂ x) :
    (stdOmega n).poissonBracket F (fun y ↦ G₁ y + G₂ y) x =
      (stdOmega n).poissonBracket F G₁ x + (stdOmega n).poissonBracket F G₂ x := by
  rw [poissonBracket_stdOmega_eq_sum hF (hG₁.fun_add hG₂),
    poissonBracket_stdOmega_eq_sum hF hG₁, poissonBracket_stdOmega_eq_sum hF hG₂,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pderivQ_add i hG₁ hG₂, pderivP_add i hG₁ hG₂]
  ring

/-! ### 1. 3D Momentum-dependent geodesic Stäckel lift -/

/-- The constant 2D Cartesian Stäckel base matrix `[[0, 1/2], [1, -1/2]]`. -/
def cartStackelBase2D (_x : PhaseSpace 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1 / 2; 1, -(1 / 2)]

/-- Unfolding lemma for `cartStackelBase2D`. -/
theorem cartStackelBase2D_def (x : PhaseSpace 2) :
    cartStackelBase2D x = !![0, 1 / 2; 1, -(1 / 2)] := by rfl

/-- Determinant of `cartStackelBase2D`. -/
@[simp]
theorem det_cartStackelBase2D (x : PhaseSpace 2) :
    (cartStackelBase2D x).det = -(1 / 2) := by
  rw [cartStackelBase2D_def, Matrix.det_fin_two_of]; norm_num

/-- `cartStackelBase2D` is configuration row-separated. -/
theorem isConfigRowSeparated_cartStackelBase2D : IsConfigRowSeparated cartStackelBase2D := by
  rw [isConfigRowSeparated_iff]; intro _ _ _ _ _; rfl

/-- `cartStackelBase2D` is row-separated. -/
theorem isRowSeparated_cartStackelBase2D : IsRowSeparated cartStackelBase2D :=
  isConfigRowSeparated_cartStackelBase2D.isRowSeparated

/-- The 3D momentum-dependent geodesic Stäckel lift matrix `ℒ^{(3)}(q, p)` with top-left block
`cartStackelBase2D` and third column `(-V₁(x¹) p₁, -V₂(x²) p₂, 1)`. -/
def geodesicLift3DMatrix (V₁ V₂ : ℝ → ℝ) : PhaseSpace 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  stackelLiftMatrix cartStackelBase2D
    (fun i q p ↦ -Fin.cases (V₁ q * p) (fun _ ↦ V₂ q * p) i) (fun _ _ ↦ 1)

/-- Unfolding lemma for `geodesicLift3DMatrix`. -/
theorem geodesicLift3DMatrix_def (V₁ V₂ : ℝ → ℝ) :
    geodesicLift3DMatrix V₁ V₂ =
      stackelLiftMatrix cartStackelBase2D
        (fun i q p ↦ -Fin.cases (V₁ q * p) (fun _ ↦ V₂ q * p) i) (fun _ _ ↦ 1) := by rfl

/-- Determinant of `geodesicLift3DMatrix`. -/
@[simp]
theorem det_geodesicLift3DMatrix (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    (geodesicLift3DMatrix V₁ V₂ x).det = -(1 / 2) := by
  rw [geodesicLift3DMatrix_def, det_stackelLiftMatrix, det_cartStackelBase2D]; norm_num

/-- `geodesicLift3DMatrix` is row-separated on `PhaseSpace 3`. -/
theorem isRowSeparated_geodesicLift3DMatrix (V₁ V₂ : ℝ → ℝ) :
    IsRowSeparated (geodesicLift3DMatrix V₁ V₂) :=
  isRowSeparated_stackelLiftMatrix isRowSeparated_cartStackelBase2D _ _

/-- The Stäckel vector `(p₁² / 2, p₂² / 2, p_u)` for the 3D geodesic Stäckel lift. -/
def geodesicLift3DVec (x : PhaseSpace 3) : Fin 3 → ℝ :=
  ![(x.2 0) ^ 2 / 2, (x.2 1) ^ 2 / 2, x.2 2]

/-- Unfolding lemma for `geodesicLift3DVec`. -/
theorem geodesicLift3DVec_def (x : PhaseSpace 3) :
    geodesicLift3DVec x = ![(x.2 0) ^ 2 / 2, (x.2 1) ^ 2 / 2, x.2 2] := by rfl

/-- `geodesicLift3DVec` is a separated Stäckel vector. -/
theorem isSeparatedVec_geodesicLift3DVec : IsSeparatedVec geodesicLift3DVec := by
  rw [isSeparatedVec_iff]
  intro i x y _ hp
  fin_cases i <;> simp_all [geodesicLift3DVec_def]

/-- The rescaled 3D geodesic Hamiltonians `(H₁, H₂, H₃)` obtained from the Stäckel lift
`stackelHamiltonians (geodesicLift3DMatrix V₁ V₂) geodesicLift3DVec` by scaling the second
component by `1 / 2` and squaring the third component with factor `1 / 2`. -/
def geodesicLift3DHamiltonians (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) : Fin 3 → ℝ :=
  let raw := stackelHamiltonians (geodesicLift3DMatrix V₁ V₂) geodesicLift3DVec x
  ![raw 0, (1 / 2) * raw 1, (1 / 2) * (raw 2) ^ 2]

/-- Unfolding lemma for `geodesicLift3DHamiltonians`. -/
theorem geodesicLift3DHamiltonians_def (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    geodesicLift3DHamiltonians V₁ V₂ x =
      let raw := stackelHamiltonians (geodesicLift3DMatrix V₁ V₂) geodesicLift3DVec x
      ![raw 0, (1 / 2) * raw 1, (1 / 2) * (raw 2) ^ 2] := by rfl

/-- Explicit formula for the first 3D geodesic Hamiltonian `H₁`. -/
@[simp]
theorem geodesicLift3DHamiltonians_zero (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    geodesicLift3DHamiltonians V₁ V₂ x 0 =
      (1 / 2) * ((x.2 0) ^ 2 + (x.2 1) ^ 2) + V₁ (x.1 0) * x.2 0 * x.2 2 +
        V₂ (x.1 1) * x.2 1 * x.2 2 := by
  have hdet : (geodesicLift3DMatrix V₁ V₂ x).det ≠ 0 := by simp
  rw [geodesicLift3DHamiltonians_def, Matrix.cons_val_zero, geodesicLift3DMatrix_def,
    stackelLiftHamiltonians_three_zero _ _ _ _ x (geodesicLift3DMatrix_def V₁ V₂ ▸ hdet),
    ← geodesicLift3DMatrix_def, det_geodesicLift3DMatrix]
  have hcol1 : Fin.cases (V₁ (x.1 1) * x.2 1) (fun _ ↦ V₂ (x.1 1) * x.2 1) (1 : Fin 2) =
      V₂ (x.1 1) * x.2 1 := rfl
  simp only [cartStackelBase2D_def, geodesicLift3DVec_def, hcol1]
  simp; ring

/-- Explicit formula for the second 3D geodesic Hamiltonian `H₂`. -/
@[simp]
theorem geodesicLift3DHamiltonians_one (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    geodesicLift3DHamiltonians V₁ V₂ x 1 =
      (1 / 2) * (x.2 0) ^ 2 + V₁ (x.1 0) * x.2 0 * x.2 2 := by
  have hdet : (geodesicLift3DMatrix V₁ V₂ x).det ≠ 0 := by simp
  rw [geodesicLift3DHamiltonians_def, Matrix.cons_val_one, Matrix.cons_val_zero,
    geodesicLift3DMatrix_def,
    stackelLiftHamiltonians_three_one _ _ _ _ x (geodesicLift3DMatrix_def V₁ V₂ ▸ hdet),
    ← geodesicLift3DMatrix_def, det_geodesicLift3DMatrix]
  simp [cartStackelBase2D_def, geodesicLift3DVec_def]; ring

/-- Explicit formula for the third 3D geodesic Hamiltonian `H₃`. -/
@[simp]
theorem geodesicLift3DHamiltonians_two (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    geodesicLift3DHamiltonians V₁ V₂ x 2 = (1 / 2) * (x.2 2) ^ 2 := by
  have hdet : (geodesicLift3DMatrix V₁ V₂ x).det ≠ 0 := by simp
  change (1 / 2) *
      (stackelHamiltonians (geodesicLift3DMatrix V₁ V₂) geodesicLift3DVec x 2) ^ 2 = _
  rw [geodesicLift3DMatrix_def,
    stackelLiftHamiltonians_three_two _ _ _ _ x (geodesicLift3DMatrix_def V₁ V₂ ▸ hdet),
    ← geodesicLift3DMatrix_def, det_geodesicLift3DMatrix]
  simp [cartStackelBase2D_def, geodesicLift3DVec_def]

/-- All three 3D lifted geodesic Hamiltonians `(H₁, H₂, H₃)` are homogeneous of degree `2` in
the momenta. -/
theorem geodesicLift3DHamiltonians_smul_snd (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) (c : ℝ)
    (j : Fin 3) :
    geodesicLift3DHamiltonians V₁ V₂ (x.1, c • x.2) j =
      c ^ 2 * geodesicLift3DHamiltonians V₁ V₂ x j := by
  fin_cases j <;> dsimp only <;> simp <;> ring

private theorem differentiableAt_geodesicLift3DMatrix {V₁ V₂ : ℝ → ℝ} {x : PhaseSpace 3}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (i j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ geodesicLift3DMatrix V₁ V₂ y i j) x := by
  rw [geodesicLift3DMatrix_def]
  refine differentiableAt_stackelLiftMatrix (S := cartStackelBase2D)
    (col := fun k q p ↦ -Fin.cases (V₁ q * p) (fun _ ↦ V₂ q * p) k)
    (bottom := fun _ _ ↦ 1)
    (fun _ _ ↦ by simp only [cartStackelBase2D_def]; exact differentiableAt_const _)
    (fun k ↦ ?_) (differentiableAt_const (1 : ℝ)) i j
  fin_cases k <;> dsimp only [Fin.cases_zero, Fin.cases_succ]
  · exact ((hV₁.comp x (differentiableAt_qCoord 0 x)).mul (differentiableAt_pCoord 0 x)).neg
  · exact ((hV₂.comp x (differentiableAt_qCoord 1 x)).mul (differentiableAt_pCoord 1 x)).neg

private theorem differentiableAt_geodesicLift3DVec (x : PhaseSpace 3) (i : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ geodesicLift3DVec y i) x := by
  fin_cases i
  · have h : (fun y ↦ geodesicLift3DVec y 0) = fun y ↦ (y.2 0) ^ 2 * (1 / 2 : ℝ) :=
      funext fun y ↦ by rw [geodesicLift3DVec_def]; simp [div_eq_mul_inv]
    change DifferentiableAt ℝ (fun y ↦ geodesicLift3DVec y 0) x
    rw [h]
    exact ((differentiableAt_pCoord 0 x).pow 2).mul_const (1 / 2 : ℝ)
  · have h : (fun y ↦ geodesicLift3DVec y 1) = fun y ↦ (y.2 1) ^ 2 * (1 / 2 : ℝ) :=
      funext fun y ↦ by rw [geodesicLift3DVec_def]; simp [div_eq_mul_inv]
    change DifferentiableAt ℝ (fun y ↦ geodesicLift3DVec y 1) x
    rw [h]
    exact ((differentiableAt_pCoord 1 x).pow 2).mul_const (1 / 2 : ℝ)
  · have h : (fun y ↦ geodesicLift3DVec y 2) = fun y ↦ y.2 2 :=
      funext fun y ↦ by rw [geodesicLift3DVec_def]; rfl
    change DifferentiableAt ℝ (fun y ↦ geodesicLift3DVec y 2) x
    rw [h]
    exact differentiableAt_pCoord 2 x

private def geodesicLift3DScale : Fin 3 → ℝ → ℝ :=
  ![id, fun t ↦ (1 / 2) * t, fun t ↦ (1 / 2) * t ^ 2]

private theorem geodesicLift3DHamiltonians_eq_scale (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3)
    (a : Fin 3) :
    geodesicLift3DHamiltonians V₁ V₂ x a =
      geodesicLift3DScale a
        (stackelHamiltonians (geodesicLift3DMatrix V₁ V₂) geodesicLift3DVec x a) := by
  fin_cases a <;> rfl

private theorem differentiableAt_geodesicLift3DScale (a : Fin 3) (t : ℝ) :
    DifferentiableAt ℝ (geodesicLift3DScale a) t := by
  fin_cases a <;> dsimp only [geodesicLift3DScale, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  · exact differentiableAt_id
  · exact differentiableAt_id.const_mul (1 / 2)
  · exact (differentiableAt_id.pow 2).const_mul (1 / 2)

private theorem differentiableAt_geodesicLift3DHamiltonians {V₁ V₂ : ℝ → ℝ} {x : PhaseSpace 3}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1)) (a : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ geodesicLift3DHamiltonians V₁ V₂ y a) x := by
  simp only [geodesicLift3DHamiltonians_eq_scale]
  exact (differentiableAt_geodesicLift3DScale a _).comp x
    (differentiableAt_stackelHamiltonians (differentiableAt_geodesicLift3DMatrix hV₁ hV₂)
      (differentiableAt_geodesicLift3DVec x) (by simp) a)

/-- **Mutual Involution of the 3D Geodesic Stäckel Lift** (`stdOmega 3`):
`(H₁, H₂, H₃)` commute pairwise under the canonical Poisson bracket. -/
theorem poissonBracket_stdOmega_geodesicLift3DHamiltonians_eq_zero
    {V₁ V₂ : ℝ → ℝ} {x : PhaseSpace 3}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (a b : Fin 3) :
    (stdOmega 3).poissonBracket
      (fun y ↦ geodesicLift3DHamiltonians V₁ V₂ y a)
      (fun y ↦ geodesicLift3DHamiltonians V₁ V₂ y b) x = 0 := by
  simp only [geodesicLift3DHamiltonians_eq_scale]
  have hS := differentiableAt_geodesicLift3DMatrix hV₁ hV₂
  have hf := differentiableAt_geodesicLift3DVec x
  have hdet : (geodesicLift3DMatrix V₁ V₂ x).det ≠ 0 := by simp
  rw [poissonBracket_stdOmega_comp (differentiableAt_geodesicLift3DScale a _)
    (differentiableAt_geodesicLift3DScale b _)
    (differentiableAt_stackelHamiltonians hS hf hdet a)
    (differentiableAt_stackelHamiltonians hS hf hdet b),
    poissonBracket_stackelHamiltonians_eq_zero (isRowSeparated_geodesicLift3DMatrix V₁ V₂)
      isSeparatedVec_geodesicLift3DVec hS hf hdet a b,
    mul_zero]

/-- **Mutual Involution of the 3D Geodesic Stäckel Lift** (`paperOmega 3`). -/
theorem poissonBracket_paperOmega_geodesicLift3DHamiltonians_eq_zero
    {V₁ V₂ : ℝ → ℝ} {x : PhaseSpace 3}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (a b : Fin 3) :
    (paperOmega 3).poissonBracket
      (fun y ↦ geodesicLift3DHamiltonians V₁ V₂ y a)
      (fun y ↦ geodesicLift3DHamiltonians V₁ V₂ y b) x = 0 := by
  rw [poissonBracket_paperOmega_eq_zero_iff]
  exact poissonBracket_stdOmega_geodesicLift3DHamiltonians_eq_zero hV₁ hV₂ a b

/-! ### 2. Alternative Stäckel basis, closed magnetic 1-form, and gauge symplectomorphism -/

/-- Alternative 3D Stäckel basis `(H̃₁, H̃₂, H̃₃) = (H₁ + H₃, H₂, H₃)` with nonvanishing diagonal
contravariant metric components in `H̃₁`. -/
def tildeGeodesic3DHamiltonians (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) : Fin 3 → ℝ :=
  ![geodesicLift3DHamiltonians V₁ V₂ x 0 + geodesicLift3DHamiltonians V₁ V₂ x 2,
    geodesicLift3DHamiltonians V₁ V₂ x 1,
    geodesicLift3DHamiltonians V₁ V₂ x 2]

/-- Unfolding lemma for `tildeGeodesic3DHamiltonians`. -/
theorem tildeGeodesic3DHamiltonians_def (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    tildeGeodesic3DHamiltonians V₁ V₂ x =
      ![geodesicLift3DHamiltonians V₁ V₂ x 0 + geodesicLift3DHamiltonians V₁ V₂ x 2,
        geodesicLift3DHamiltonians V₁ V₂ x 1,
        geodesicLift3DHamiltonians V₁ V₂ x 2] := by rfl

/-- First component `H̃₁ = H₁ + H₃` of `tildeGeodesic3DHamiltonians`. -/
@[simp]
theorem tildeGeodesic3DHamiltonians_zero (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    tildeGeodesic3DHamiltonians V₁ V₂ x 0 =
      geodesicLift3DHamiltonians V₁ V₂ x 0 + geodesicLift3DHamiltonians V₁ V₂ x 2 := by rfl

/-- Second component `H̃₂ = H₂` of `tildeGeodesic3DHamiltonians`. -/
@[simp]
theorem tildeGeodesic3DHamiltonians_one (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    tildeGeodesic3DHamiltonians V₁ V₂ x 1 = geodesicLift3DHamiltonians V₁ V₂ x 1 := by rfl

/-- Third component `H̃₃ = H₃` of `tildeGeodesic3DHamiltonians`. -/
@[simp]
theorem tildeGeodesic3DHamiltonians_two (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    tildeGeodesic3DHamiltonians V₁ V₂ x 2 = geodesicLift3DHamiltonians V₁ V₂ x 2 := by rfl

/-- Mutual involution of the alternative Stäckel basis `(H̃₁, H̃₂, H̃₃)` for `stdOmega 3`. -/
theorem poissonBracket_stdOmega_tildeGeodesic3DHamiltonians_eq_zero
    {V₁ V₂ : ℝ → ℝ} {x : PhaseSpace 3}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (a b : Fin 3) :
    (stdOmega 3).poissonBracket
      (fun y ↦ tildeGeodesic3DHamiltonians V₁ V₂ y a)
      (fun y ↦ tildeGeodesic3DHamiltonians V₁ V₂ y b) x = 0 := by
  have hdiff := differentiableAt_geodesicLift3DHamiltonians hV₁ hV₂
  have hpb := poissonBracket_stdOmega_geodesicLift3DHamiltonians_eq_zero hV₁ hV₂
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · simp only [tildeGeodesic3DHamiltonians_zero]
    rw [poissonBracket_stdOmega_add_left (hdiff 0) (hdiff 2) ((hdiff 0).fun_add (hdiff 2)),
      poissonBracket_stdOmega_add_right (hdiff 0) (hdiff 0) (hdiff 2),
      poissonBracket_stdOmega_add_right (hdiff 2) (hdiff 0) (hdiff 2),
      hpb 0 0, hpb 0 2, hpb 2 0, hpb 2 2]; ring
  · simp only [tildeGeodesic3DHamiltonians_zero, tildeGeodesic3DHamiltonians_one]
    rw [poissonBracket_stdOmega_add_left (hdiff 0) (hdiff 2) (hdiff 1), hpb 0 1, hpb 2 1, add_zero]
  · simp only [tildeGeodesic3DHamiltonians_zero, tildeGeodesic3DHamiltonians_two]
    rw [poissonBracket_stdOmega_add_left (hdiff 0) (hdiff 2) (hdiff 2), hpb 0 2, hpb 2 2, add_zero]
  · simp only [tildeGeodesic3DHamiltonians_one, tildeGeodesic3DHamiltonians_zero]
    rw [poissonBracket_stdOmega_add_right (hdiff 1) (hdiff 0) (hdiff 2), hpb 1 0, hpb 1 2, add_zero]
  · exact hpb 1 1
  · exact hpb 1 2
  · simp only [tildeGeodesic3DHamiltonians_two, tildeGeodesic3DHamiltonians_zero]
    rw [poissonBracket_stdOmega_add_right (hdiff 2) (hdiff 0) (hdiff 2), hpb 2 0, hpb 2 2, add_zero]
  · exact hpb 2 1
  · exact hpb 2 2

/-- Mutual involution of the alternative Stäckel basis `(H̃₁, H̃₂, H̃₃)` for `paperOmega 3`. -/
theorem poissonBracket_paperOmega_tildeGeodesic3DHamiltonians_eq_zero
    {V₁ V₂ : ℝ → ℝ} {x : PhaseSpace 3}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (a b : Fin 3) :
    (paperOmega 3).poissonBracket
      (fun y ↦ tildeGeodesic3DHamiltonians V₁ V₂ y a)
      (fun y ↦ tildeGeodesic3DHamiltonians V₁ V₂ y b) x = 0 := by
  rw [poissonBracket_paperOmega_eq_zero_iff]
  exact poissonBracket_stdOmega_tildeGeodesic3DHamiltonians_eq_zero hV₁ hV₂ a b

/-- **Gauge-covariant completion-of-squares identity** for `H̃₁ = H₁ + H₃`. -/
theorem tildeGeodesic3DHamiltonians_zero_eq_gaugeCovariant (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    tildeGeodesic3DHamiltonians V₁ V₂ x 0 =
      (1 / 2) *
        ((x.2 0 + V₁ (x.1 0) * x.2 2) ^ 2 + (x.2 1 + V₂ (x.1 1) * x.2 2) ^ 2 +
          (1 - V₁ (x.1 0) ^ 2 - V₂ (x.1 1) ^ 2) * (x.2 2) ^ 2) := by
  simp only [tildeGeodesic3DHamiltonians_zero, geodesicLift3DHamiltonians_zero,
    geodesicLift3DHamiltonians_two]; ring

private def toSmoothMap {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) : C^∞⟮I, M; ℝ⟯ :=
  ⟨f, hf⟩

private theorem coe_toSmoothMap {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) : (toSmoothMap f hf : M → ℝ) = f := rfl

/-- The smooth magnetic vector potential 1-form `A = V₁(x¹) dx¹ + V₂(x²) dx²` on
`EuclideanSpace ℝ (Fin 3)`. -/
def magneticPotentialForm (V₁ V₂ : ℝ → ℝ) (hV₁ : ContDiff ℝ ∞ V₁) (hV₂ : ContDiff ℝ ∞ V₂) :
    TauCeti.SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ℝ 1 :=
  let π₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let π₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let f₁ : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := toSmoothMap V₁ (contMDiff_iff_contDiff.mpr hV₁)
  let f₂ : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := toSmoothMap V₂ (contMDiff_iff_contDiff.mpr hV₂)
  TauCeti.SmoothForm.mpullback π₀ (contMDiff_iff_contDiff.mpr π₀.contDiff)
      (TauCeti.SmoothForm.funSMulₗ f₁ TauCeti.SmoothForm.realLineCoordForm) +
    TauCeti.SmoothForm.mpullback π₁ (contMDiff_iff_contDiff.mpr π₁.contDiff)
      (TauCeti.SmoothForm.funSMulₗ f₂ TauCeti.SmoothForm.realLineCoordForm)

/-- Pointwise evaluation of the smooth 1-form `magneticPotentialForm` on a tangent vector. -/
@[simp]
theorem magneticPotentialForm_apply (V₁ V₂ : ℝ → ℝ)
    (hV₁ : ContDiff ℝ ∞ V₁) (hV₂ : ContDiff ℝ ∞ V₂) (q : EuclideanSpace ℝ (Fin 3))
    (v : Fin 1 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) q) :
    (magneticPotentialForm V₁ V₂ hV₁ hV₂).1 q v =
      V₁ (q 0) * (NormedSpace.fromTangentSpace q (v 0)) 0 +
        V₂ (q 1) * (NormedSpace.fromTangentSpace q (v 0)) 1 := by
  rw [magneticPotentialForm, TauCeti.SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, TauCeti.SmoothForm.mpullback_apply,
    TauCeti.SmoothForm.mpullback_apply, TauCeti.SmoothForm.coe_funSMulₗ,
    TauCeti.SmoothForm.coe_funSMulₗ]
  simp only [ContinuousAlternatingMap.smul_apply, TauCeti.SmoothForm.realLineCoordForm_apply,
    mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

/-- `magneticPotentialForm` is a closed 1-form on `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_magneticPotentialForm (V₁ V₂ : ℝ → ℝ)
    (hV₁ : ContDiff ℝ ∞ V₁) (hV₂ : ContDiff ℝ ∞ V₂) :
    (magneticPotentialForm V₁ V₂ hV₁ hV₂).IsClosed := by
  let π₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let π₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let f₁ : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := toSmoothMap V₁ (contMDiff_iff_contDiff.mpr hV₁)
  let f₂ : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := toSmoothMap V₂ (contMDiff_iff_contDiff.mpr hV₂)
  have h1 : (TauCeti.SmoothForm.funSMulₗ f₁ TauCeti.SmoothForm.realLineCoordForm).IsClosed :=
    TauCeti.SmoothForm.isClosed_of_finrank_le (by simp) _
  have h2 : (TauCeti.SmoothForm.funSMulₗ f₂ TauCeti.SmoothForm.realLineCoordForm).IsClosed :=
    TauCeti.SmoothForm.isClosed_of_finrank_le (by simp) _
  exact (h1.mpullback π₀ (contMDiff_iff_contDiff.mpr π₀.contDiff)).add
    (h2.mpullback π₁ (contMDiff_iff_contDiff.mpr π₁.contDiff))

/-- **Vanishing Magnetic Curl (`dA = 0`)**: the exterior derivative of
`A = V₁(x¹) dx¹ + V₂(x²) dx²` on `EuclideanSpace ℝ (Fin 3)` vanishes identically. -/
@[simp]
theorem mextDerivₗ_magneticPotentialForm_eq_zero (V₁ V₂ : ℝ → ℝ)
    (hV₁ : ContDiff ℝ ∞ V₁) (hV₂ : ContDiff ℝ ∞ V₂) :
    TauCeti.mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1
      (magneticPotentialForm V₁ V₂ hV₁ hV₂) = 0 :=
  (TauCeti.SmoothForm.isClosed_iff_mextDerivₗ_eq_zero (magneticPotentialForm V₁ V₂ hV₁ hV₂)).mp
    (isClosed_magneticPotentialForm V₁ V₂ hV₁ hV₂)

/-- Smooth 0-form `Φ₁(x¹) + Φ₂(x²)` serving as the scalar gauge primitive of `A`. -/
def gaugeScalarForm (Φ₁ Φ₂ : ℝ → ℝ) (hΦ₁ : ContDiff ℝ ∞ Φ₁) (hΦ₂ : ContDiff ℝ ∞ Φ₂) :
    TauCeti.SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ℝ 0 :=
  let π₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let π₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
    toSmoothMap (fun q ↦ Φ₁ (q 0) + Φ₂ (q 1))
      (contMDiff_iff_contDiff.mpr <| (hΦ₁.comp π₀.contDiff).add (hΦ₂.comp π₁.contDiff))
  TauCeti.SmoothForm.ofFunction g

private theorem contDiff_of_deriv_eq {Φ V : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hV : deriv Φ = V) :
    ContDiff ℝ ∞ V := by
  have hd : ContDiff ℝ ∞ (deriv Φ) := by
    simpa [Function.iterate_one] using ContDiff.iterate_deriv 1 hΦ
  rwa [hV] at hd

/-- Exactness of `magneticPotentialForm`: when `deriv Φ₁ = V₁` and `deriv Φ₂ = V₂`,
`d(Φ₁(x¹) + Φ₂(x²)) = V₁(x¹) dx¹ + V₂(x²) dx²`. -/
theorem mextDerivₗ_gaugeScalarForm_eq_magneticPotentialForm
    {V₁ V₂ : ℝ → ℝ} (Φ₁ Φ₂ : ℝ → ℝ) (hΦ₁ : ContDiff ℝ ∞ Φ₁) (hΦ₂ : ContDiff ℝ ∞ Φ₂)
    (hV₁ : deriv Φ₁ = V₁) (hV₂ : deriv Φ₂ = V₂) :
    TauCeti.mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 0 (gaugeScalarForm Φ₁ Φ₂ hΦ₁ hΦ₂) =
      magneticPotentialForm V₁ V₂
        (by rw [← hV₁]; simpa [Function.iterate_one] using ContDiff.iterate_deriv 1 hΦ₁)
        (by rw [← hV₂]; simpa [Function.iterate_one] using ContDiff.iterate_deriv 1 hΦ₂) := by
  apply TauCeti.SmoothBundleForm.ext; intro q v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv, gaugeScalarForm, TauCeti.mextDerivₗ_zero_apply,
    TauCeti.SmoothForm.ofFunction_apply_zero, magneticPotentialForm_apply]
  dsimp only [Matrix.cons_val_zero]
  let π₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let π₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ Φ₁ (y 0)) (V₁ (q 0) • π₀) q := by
    have h1 : HasDerivAt Φ₁ (V₁ (q 0)) (q 0) :=
      hV₁ ▸ (hΦ₁.differentiable (by simp) (q 0)).hasDerivAt
    exact h1.comp_hasFDerivAt q π₀.hasFDerivAt
  have hd2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ Φ₂ (y 1)) (V₂ (q 1) • π₁) q := by
    have h2 : HasDerivAt Φ₂ (V₂ (q 1)) (q 1) :=
      hV₂ ▸ (hΦ₂.differentiable (by simp) (q 1)).hasDerivAt
    exact h2.comp_hasFDerivAt q π₁.hasFDerivAt
  rw [TauCeti.mvfderiv_eq_fderiv_apply]
  change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Φ₁ (y 0) + Φ₂ (y 1)) q (v 0) = _
  rw [(hd1.fun_add hd2).fderiv, NormedSpace.fromTangentSpace_apply]
  rfl

/-- Forward map of the Riemannian lifted gauge transformation:
`(x¹, x², u, p₁, p₂, p_u) ↦ (x¹, x², u - Φ₁(x¹) - Φ₂(x²), p₁ + V₁(x¹) p_u, p₂ + V₂(x²) p_u, p_u)`.
-/
def riemannianGaugeMap (V₁ V₂ Φ₁ Φ₂ : ℝ → ℝ) (x : PhaseSpace 3) : PhaseSpace 3 :=
  (WithLp.toLp 2 ![x.1 0, x.1 1, x.1 2 - Φ₁ (x.1 0) - Φ₂ (x.1 1)],
    WithLp.toLp 2 ![x.2 0 + V₁ (x.1 0) * x.2 2, x.2 1 + V₂ (x.1 1) * x.2 2, x.2 2])

/-- Inverse map of the Riemannian lifted gauge transformation:
`(Q₁, Q₂, Q₃, P₁, P₂, P₃) ↦ (Q₁, Q₂, Q₃ + Φ₁(Q₁) + Φ₂(Q₂), P₁ - V₁(Q₁) P₃, P₂ - V₂(Q₂) P₃, P₃)`.
-/
def riemannianGaugeInvMap (V₁ V₂ Φ₁ Φ₂ : ℝ → ℝ) (X : PhaseSpace 3) : PhaseSpace 3 :=
  (WithLp.toLp 2 ![X.1 0, X.1 1, X.1 2 + Φ₁ (X.1 0) + Φ₂ (X.1 1)],
    WithLp.toLp 2 ![X.2 0 - V₁ (X.1 0) * X.2 2, X.2 1 - V₂ (X.1 1) * X.2 2, X.2 2])

/-- `riemannianGaugeInvMap` is a left inverse to `riemannianGaugeMap`. -/
@[simp]
theorem riemannianGaugeInvMap_riemannianGaugeMap (V₁ V₂ Φ₁ Φ₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    riemannianGaugeInvMap V₁ V₂ Φ₁ Φ₂ (riemannianGaugeMap V₁ V₂ Φ₁ Φ₂ x) = x := by
  ext i <;> fin_cases i <;> simp [riemannianGaugeMap, riemannianGaugeInvMap]; ring

/-- `riemannianGaugeInvMap` is a right inverse to `riemannianGaugeMap`. -/
@[simp]
theorem riemannianGaugeMap_riemannianGaugeInvMap (V₁ V₂ Φ₁ Φ₂ : ℝ → ℝ) (X : PhaseSpace 3) :
    riemannianGaugeMap V₁ V₂ Φ₁ Φ₂ (riemannianGaugeInvMap V₁ V₂ Φ₁ Φ₂ X) = X := by
  ext i <;> fin_cases i <;> simp [riemannianGaugeMap, riemannianGaugeInvMap]; ring

private theorem contDiff_toLp3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₀ g₁ g₂ : E → ℝ} (h₀ : ContDiff ℝ ∞ g₀) (h₁ : ContDiff ℝ ∞ g₁) (h₂ : ContDiff ℝ ∞ g₂) :
    ContDiff ℝ ∞ (fun x ↦ (WithLp.toLp 2 ![g₀ x, g₁ x, g₂ x] : EuclideanSpace ℝ (Fin 3))) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

private theorem contDiff_riemannianGaugeMap {V₁ V₂ Φ₁ Φ₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ ∞ V₁) (hV₂ : ContDiff ℝ ∞ V₂)
    (hΦ₁ : ContDiff ℝ ∞ Φ₁) (hΦ₂ : ContDiff ℝ ∞ Φ₂) :
    ContDiff ℝ ∞ (riemannianGaugeMap V₁ V₂ Φ₁ Φ₂) :=
  ContDiff.prodMk
    (contDiff_toLp3 (contDiff_qCoord 0) (contDiff_qCoord 1)
      (((contDiff_qCoord 2).sub (hΦ₁.comp (contDiff_qCoord 0))).sub
        (hΦ₂.comp (contDiff_qCoord 1))))
    (contDiff_toLp3
      ((contDiff_pCoord 0).add ((hV₁.comp (contDiff_qCoord 0)).mul (contDiff_pCoord 2)))
      ((contDiff_pCoord 1).add ((hV₂.comp (contDiff_qCoord 1)).mul (contDiff_pCoord 2)))
      (contDiff_pCoord 2))

/-- **Riemannian Lifted Gauge Transformation** as a smooth diffeomorphism of `PhaseSpace 3`. -/
def riemannianGaugeEquiv {V₁ V₂ : ℝ → ℝ} (Φ₁ Φ₂ : ℝ → ℝ)
    (hΦ₁ : ContDiff ℝ ∞ Φ₁) (hΦ₂ : ContDiff ℝ ∞ Φ₂)
    (hV₁ : deriv Φ₁ = V₁) (hV₂ : deriv Φ₂ = V₂) :
    PhaseSpace 3 ≃ₘ^∞⟮𝓘(ℝ, PhaseSpace 3), 𝓘(ℝ, PhaseSpace 3)⟯ PhaseSpace 3 where
  toFun := riemannianGaugeMap V₁ V₂ Φ₁ Φ₂
  invFun := riemannianGaugeInvMap V₁ V₂ Φ₁ Φ₂
  left_inv := riemannianGaugeInvMap_riemannianGaugeMap V₁ V₂ Φ₁ Φ₂
  right_inv := riemannianGaugeMap_riemannianGaugeInvMap V₁ V₂ Φ₁ Φ₂
  contMDiff_toFun := contMDiff_iff_contDiff.mpr <|
    contDiff_riemannianGaugeMap (contDiff_of_deriv_eq hΦ₁ hV₁)
      (contDiff_of_deriv_eq hΦ₂ hV₂) hΦ₁ hΦ₂
  contMDiff_invFun := by
    change ContMDiff _ _ ∞ (riemannianGaugeInvMap V₁ V₂ Φ₁ Φ₂)
    have heq : riemannianGaugeInvMap V₁ V₂ Φ₁ Φ₂ = riemannianGaugeMap (-V₁) (-V₂) (-Φ₁) (-Φ₂) := by
      ext x i <;> fin_cases i <;>
        simp [riemannianGaugeInvMap, riemannianGaugeMap, sub_eq_add_neg]
    rw [heq]
    exact contMDiff_iff_contDiff.mpr <|
      contDiff_riemannianGaugeMap (contDiff_of_deriv_eq hΦ₁ hV₁).neg
        (contDiff_of_deriv_eq hΦ₂ hV₂).neg hΦ₁.neg hΦ₂.neg

/-- Pointwise evaluation of `riemannianGaugeEquiv`. -/
@[simp]
theorem riemannianGaugeEquiv_apply {V₁ V₂ : ℝ → ℝ} (Φ₁ Φ₂ : ℝ → ℝ)
    (hΦ₁ : ContDiff ℝ ∞ Φ₁) (hΦ₂ : ContDiff ℝ ∞ Φ₂)
    (hV₁ : deriv Φ₁ = V₁) (hV₂ : deriv Φ₂ = V₂) (x : PhaseSpace 3) :
    riemannianGaugeEquiv Φ₁ Φ₂ hΦ₁ hΦ₂ hV₁ hV₂ x = riemannianGaugeMap V₁ V₂ Φ₁ Φ₂ x := by rfl

/-- Pointwise evaluation of `(riemannianGaugeEquiv ...).symm`. -/
@[simp]
theorem riemannianGaugeEquiv_symm_apply {V₁ V₂ : ℝ → ℝ} (Φ₁ Φ₂ : ℝ → ℝ)
    (hΦ₁ : ContDiff ℝ ∞ Φ₁) (hΦ₂ : ContDiff ℝ ∞ Φ₂)
    (hV₁ : deriv Φ₁ = V₁) (hV₂ : deriv Φ₂ = V₂) (X : PhaseSpace 3) :
    (riemannianGaugeEquiv Φ₁ Φ₂ hΦ₁ hΦ₂ hV₁ hV₂).symm X = riemannianGaugeInvMap V₁ V₂ Φ₁ Φ₂ X := by
  rfl

private theorem hasFDerivAt_toLp3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₀ g₁ g₂ : E → ℝ} {L₀ L₁ L₂ : E →L[ℝ] ℝ} {x : E}
    (h₀ : HasFDerivAt g₀ L₀ x) (h₁ : HasFDerivAt g₁ L₁ x) (h₂ : HasFDerivAt g₂ L₂ x) :
    HasFDerivAt (fun y ↦ (WithLp.toLp 2 ![g₀ y, g₁ y, g₂ y] : EuclideanSpace ℝ (Fin 3)))
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![L₀, L₁, L₂])) x := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x
    (hasFDerivAt_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

private theorem fderiv_riemannianGaugeMap_apply {V₁ V₂ Φ₁ Φ₂ : ℝ → ℝ}
    (hΦ₁ : ContDiff ℝ ∞ Φ₁) (hΦ₂ : ContDiff ℝ ∞ Φ₂)
    (hV₁ : deriv Φ₁ = V₁) (hV₂ : deriv Φ₂ = V₂) (x u : PhaseSpace 3) :
    fderiv ℝ (riemannianGaugeMap V₁ V₂ Φ₁ Φ₂) x u =
      (WithLp.toLp 2 ![u.1 0, u.1 1, u.1 2 - V₁ (x.1 0) * u.1 0 - V₂ (x.1 1) * u.1 1],
        WithLp.toLp 2
          ![u.2 0 + (deriv V₁ (x.1 0) * u.1 0) * x.2 2 + V₁ (x.1 0) * u.2 2,
            u.2 1 + (deriv V₂ (x.1 1) * u.1 1) * x.2 2 + V₂ (x.1 1) * u.2 2, u.2 2]) := by
  let qL : Fin 3 → PhaseSpace 3 →L[ℝ] ℝ :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)
  let pL : Fin 3 → PhaseSpace 3 →L[ℝ] ℝ :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _)
  have hΦ₁d : HasDerivAt Φ₁ (V₁ (x.1 0)) (x.1 0) :=
    hV₁ ▸ (hΦ₁.differentiable (by simp) (x.1 0)).hasDerivAt
  have hΦ₂d : HasDerivAt Φ₂ (V₂ (x.1 1)) (x.1 1) :=
    hV₂ ▸ (hΦ₂.differentiable (by simp) (x.1 1)).hasDerivAt
  have hV₁d : HasDerivAt V₁ (deriv V₁ (x.1 0)) (x.1 0) :=
    ((contDiff_of_deriv_eq hΦ₁ hV₁).differentiable (by simp) (x.1 0)).hasDerivAt
  have hV₂d : HasDerivAt V₂ (deriv V₂ (x.1 1)) (x.1 1) :=
    ((contDiff_of_deriv_eq hΦ₂ hV₂).differentiable (by simp) (x.1 1)).hasDerivAt
  have hprod : HasFDerivAt (riemannianGaugeMap V₁ V₂ Φ₁ Φ₂) _ x :=
    (hasFDerivAt_toLp3 (qL 0).hasFDerivAt (qL 1).hasFDerivAt
      (((qL 2).hasFDerivAt.sub (hΦ₁d.comp_hasFDerivAt x (qL 0).hasFDerivAt)).sub
        (hΦ₂d.comp_hasFDerivAt x (qL 1).hasFDerivAt))).prodMk
    (hasFDerivAt_toLp3
      ((pL 0).hasFDerivAt.add
        ((hV₁d.comp_hasFDerivAt x (qL 0).hasFDerivAt).mul (pL 2).hasFDerivAt))
      ((pL 1).hasFDerivAt.add
        ((hV₂d.comp_hasFDerivAt x (qL 1).hasFDerivAt).mul (pL 2).hasFDerivAt))
      (pL 2).hasFDerivAt)
  rw [hprod.fderiv]
  ext i <;> fin_cases i <;> simp [qL, pL] <;> ring

/-- **Riemannian Lifted Gauge Symplectomorphism Theorem** (`stdOmega 3`):
pulling back the canonical symplectic form `stdOmega 3` along `riemannianGaugeEquiv` yields
`stdOmega 3`. -/
theorem mpullback_riemannianGaugeEquiv_stdOmega {V₁ V₂ : ℝ → ℝ} (Φ₁ Φ₂ : ℝ → ℝ)
    (hΦ₁ : ContDiff ℝ ∞ Φ₁) (hΦ₂ : ContDiff ℝ ∞ Φ₂)
    (hV₁ : deriv Φ₁ = V₁) (hV₂ : deriv Φ₂ = V₂) :
    TauCeti.SmoothForm.mpullback (riemannianGaugeEquiv Φ₁ Φ₂ hΦ₁ hΦ₂ hV₁ hV₂)
      (riemannianGaugeEquiv Φ₁ Φ₂ hΦ₁ hΦ₂ hV₁ hV₂).contMDiff (stdOmega 3) = stdOmega 3 := by
  apply TauCeti.SmoothBundleForm.ext_eval₂; intro x v w
  rw [TauCeti.SmoothForm.eval₂_mpullback, stdOmega_def,
    TauCeti.SymplecticForm.eval₂_constSmooth_mfderiv_eq,
    TauCeti.SymplecticForm.fromTangentSpace_constSmooth_apply]
  have hmv (z : TangentSpace 𝓘(ℝ, PhaseSpace 3) x) :
      mvfderiv 𝓘(ℝ, PhaseSpace 3) (riemannianGaugeEquiv Φ₁ Φ₂ hΦ₁ hΦ₂ hV₁ hV₂) x z =
        fderiv ℝ (riemannianGaugeMap V₁ V₂ Φ₁ Φ₂) x (NormedSpace.fromTangentSpace x z) := by
    rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_eq_fderiv]; rfl
  rw [hmv v, hmv w]
  set u := NormedSpace.fromTangentSpace x v
  set u' := NormedSpace.fromTangentSpace x w
  rw [fderiv_riemannianGaugeMap_apply hΦ₁ hΦ₂ hV₁ hV₂ x u,
    fderiv_riemannianGaugeMap_apply hΦ₁ hΦ₂ hV₁ hV₂ x u',
    TauCeti.stdSymplecticForm_apply, TauCeti.stdSymplecticForm_apply]
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- **Riemannian Lifted Gauge Symplectomorphism Theorem** (`paperOmega 3`):
pulling back `paperOmega 3 = -stdOmega 3` along `riemannianGaugeEquiv` yields `paperOmega 3`. -/
theorem mpullback_riemannianGaugeEquiv_paperOmega {V₁ V₂ : ℝ → ℝ} (Φ₁ Φ₂ : ℝ → ℝ)
    (hΦ₁ : ContDiff ℝ ∞ Φ₁) (hΦ₂ : ContDiff ℝ ∞ Φ₂)
    (hV₁ : deriv Φ₁ = V₁) (hV₂ : deriv Φ₂ = V₂) :
    TauCeti.SmoothForm.mpullback (riemannianGaugeEquiv Φ₁ Φ₂ hΦ₁ hΦ₂ hV₁ hV₂)
      (riemannianGaugeEquiv Φ₁ Φ₂ hΦ₁ hΦ₂ hV₁ hV₂).contMDiff (paperOmega 3) = paperOmega 3 := by
  rw [paperOmega_def, map_neg, mpullback_riemannianGaugeEquiv_stdOmega Φ₁ Φ₂ hΦ₁ hΦ₂ hV₁ hV₂]

/-- The nonmagnetic 3D geodesic Hamiltonian
`(1 / 2) * (P₁² + P₂² + (1 - V₁(Q₁)² - V₂(Q₂)²) P₃²)` in the gauge-transformed Darboux
coordinates `(Q, P)`. -/
def nonmagneticGeodesicH₁ (V₁ V₂ : ℝ → ℝ) (X : PhaseSpace 3) : ℝ :=
  (1 / 2) *
    ((X.2 0) ^ 2 + (X.2 1) ^ 2 + (1 - V₁ (X.1 0) ^ 2 - V₂ (X.1 1) ^ 2) * (X.2 2) ^ 2)

/-- Unfolding lemma for `nonmagneticGeodesicH₁`. -/
theorem nonmagneticGeodesicH₁_def (V₁ V₂ : ℝ → ℝ) (X : PhaseSpace 3) :
    nonmagneticGeodesicH₁ V₁ V₂ X =
      (1 / 2) *
        ((X.2 0) ^ 2 + (X.2 1) ^ 2 + (1 - V₁ (X.1 0) ^ 2 - V₂ (X.1 1) ^ 2) * (X.2 2) ^ 2) := by
  rfl

/-- Pulling back `nonmagneticGeodesicH₁` along `riemannianGaugeEquiv` recovers `H̃₁`. -/
theorem nonmagneticGeodesicH₁_riemannianGaugeEquiv {V₁ V₂ : ℝ → ℝ} (Φ₁ Φ₂ : ℝ → ℝ)
    (hΦ₁ : ContDiff ℝ ∞ Φ₁) (hΦ₂ : ContDiff ℝ ∞ Φ₂)
    (hV₁ : deriv Φ₁ = V₁) (hV₂ : deriv Φ₂ = V₂) (x : PhaseSpace 3) :
    nonmagneticGeodesicH₁ V₁ V₂ (riemannianGaugeEquiv Φ₁ Φ₂ hΦ₁ hΦ₂ hV₁ hV₂ x) =
      tildeGeodesic3DHamiltonians V₁ V₂ x 0 := by
  rw [tildeGeodesic3DHamiltonians_zero_eq_gaugeCovariant]
  simp [nonmagneticGeodesicH₁_def, riemannianGaugeMap]

/-- Functional pullback identity `nonmagneticGeodesicH₁ ∘ riemannianGaugeEquiv = H̃₁`. -/
theorem nonmagneticGeodesicH₁_comp_riemannianGaugeEquiv {V₁ V₂ : ℝ → ℝ} (Φ₁ Φ₂ : ℝ → ℝ)
    (hΦ₁ : ContDiff ℝ ∞ Φ₁) (hΦ₂ : ContDiff ℝ ∞ Φ₂)
    (hV₁ : deriv Φ₁ = V₁) (hV₂ : deriv Φ₂ = V₂) :
    nonmagneticGeodesicH₁ V₁ V₂ ∘ riemannianGaugeEquiv Φ₁ Φ₂ hΦ₁ hΦ₂ hV₁ hV₂ =
      fun x ↦ tildeGeodesic3DHamiltonians V₁ V₂ x 0 :=
  funext (nonmagneticGeodesicH₁_riemannianGaugeEquiv Φ₁ Φ₂ hΦ₁ hΦ₂ hV₁ hV₂)

/-- Generalized force `-∂H̃₁/∂Q₁ = V₁(Q₁) V₁'(Q₁) P₃²` in the nonmagnetic frame, free of
`(P₁, P₂)`-dependent magnetic terms. -/
theorem neg_pderivQ_nonmagneticGeodesicH₁_zero {V₁ V₂ : ℝ → ℝ} {X : PhaseSpace 3}
    (hV₁ : DifferentiableAt ℝ V₁ (X.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (X.1 1)) :
    -pderivQ 0 (nonmagneticGeodesicH₁ V₁ V₂) X =
      V₁ (X.1 0) * deriv V₁ (X.1 0) * (X.2 2) ^ 2 := by
  let q0 : PhaseSpace 3 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).comp (ContinuousLinearMap.fst ℝ _ _)
  let q1 : PhaseSpace 3 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).comp (ContinuousLinearMap.fst ℝ _ _)
  let pL : Fin 3 → PhaseSpace 3 →L[ℝ] ℝ :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _)
  have h1 := hV₁.hasDerivAt.comp_hasFDerivAt X q0.hasFDerivAt
  have h2 := hV₂.hasDerivAt.comp_hasFDerivAt X q1.hasFDerivAt
  have hd : HasFDerivAt (nonmagneticGeodesicH₁ V₁ V₂) _ X :=
    ((((pL 0).hasFDerivAt.pow 2).add ((pL 1).hasFDerivAt.pow 2)).add
      ((((hasFDerivAt_const (1 : ℝ) X).sub (h1.pow 2)).sub (h2.pow 2)).mul
        ((pL 2).hasFDerivAt.pow 2))).const_mul (1 / 2 : ℝ)
  rw [pderivQ_def, hd.fderiv]
  simp [q0, q1, pL, qBasisVec_def]; ring

/-! ### 3. Iterated 4D geodesic Stäckel lift -/

/-- Fourth column `(-W₁(x¹) p₁, -W₂(x²) p₂, -W₃(u₁))` of the 4D iterated geodesic Stäckel lift. -/
def geodesicLift4DCol (W₁ W₂ W₃ : ℝ → ℝ) : Fin 3 → ℝ → ℝ → ℝ :=
  Fin.cases (fun q p ↦ -(W₁ q * p))
    (Fin.cases (fun q p ↦ -(W₂ q * p)) (fun _ q _ ↦ -W₃ q))

/-- The iterated 4D geodesic Stäckel lift matrix `ℒ^{(4)}(q, p)` constructed as
`stackelLiftMatrix (geodesicLift3DMatrix V₁ V₂) (geodesicLift4DCol W₁ W₂ W₃) 1`. -/
def geodesicLift4DMatrix (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) : PhaseSpace 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  stackelLiftMatrix (geodesicLift3DMatrix V₁ V₂) (geodesicLift4DCol W₁ W₂ W₃) (fun _ _ ↦ 1)

/-- Unfolding lemma for `geodesicLift4DMatrix`. -/
theorem geodesicLift4DMatrix_def (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) :
    geodesicLift4DMatrix V₁ V₂ W₁ W₂ W₃ =
      stackelLiftMatrix (geodesicLift3DMatrix V₁ V₂) (geodesicLift4DCol W₁ W₂ W₃)
        (fun _ _ ↦ 1) := by rfl

/-- Determinant of `geodesicLift4DMatrix`. -/
@[simp]
theorem det_geodesicLift4DMatrix (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) (x : PhaseSpace 4) :
    (geodesicLift4DMatrix V₁ V₂ W₁ W₂ W₃ x).det = -(1 / 2) := by
  rw [geodesicLift4DMatrix_def, det_stackelLiftMatrix, det_geodesicLift3DMatrix]; norm_num

/-- `geodesicLift4DMatrix` is row-separated on `PhaseSpace 4`. -/
theorem isRowSeparated_geodesicLift4DMatrix (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) :
    IsRowSeparated (geodesicLift4DMatrix V₁ V₂ W₁ W₂ W₃) :=
  isRowSeparated_stackelLiftMatrix (isRowSeparated_geodesicLift3DMatrix V₁ V₂) _ _

/-- The Stäckel vector `(p₁² / 2, p₂² / 2, p_{u₁}, p_{u₂})` for the 4D geodesic Stäckel lift. -/
def geodesicLift4DVec (x : PhaseSpace 4) : Fin 4 → ℝ :=
  ![(x.2 0) ^ 2 / 2, (x.2 1) ^ 2 / 2, x.2 2, x.2 3]

/-- Unfolding lemma for `geodesicLift4DVec`. -/
theorem geodesicLift4DVec_def (x : PhaseSpace 4) :
    geodesicLift4DVec x = ![(x.2 0) ^ 2 / 2, (x.2 1) ^ 2 / 2, x.2 2, x.2 3] := by rfl

/-- `geodesicLift4DVec` is a separated Stäckel vector on `PhaseSpace 4`. -/
theorem isSeparatedVec_geodesicLift4DVec : IsSeparatedVec geodesicLift4DVec := by
  rw [isSeparatedVec_iff]
  intro i x y _ hp
  fin_cases i <;> simp_all [geodesicLift4DVec_def]

/-- The rescaled 4D geodesic Hamiltonians `(H₁, H₂, H₃, H₄)` obtained from
`stackelHamiltonians (geodesicLift4DMatrix V₁ V₂ W₁ W₂ W₃) geodesicLift4DVec` by scaling the
second component by `1 / 2` and squaring the third and fourth components with factor `1 / 2`. -/
def geodesicLift4DHamiltonians (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) (x : PhaseSpace 4) : Fin 4 → ℝ :=
  let raw := stackelHamiltonians (geodesicLift4DMatrix V₁ V₂ W₁ W₂ W₃) geodesicLift4DVec x
  ![raw 0, (1 / 2) * raw 1, (1 / 2) * (raw 2) ^ 2, (1 / 2) * (raw 3) ^ 2]

/-- Unfolding lemma for `geodesicLift4DHamiltonians`. -/
theorem geodesicLift4DHamiltonians_def (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) (x : PhaseSpace 4) :
    geodesicLift4DHamiltonians V₁ V₂ W₁ W₂ W₃ x =
      let raw := stackelHamiltonians (geodesicLift4DMatrix V₁ V₂ W₁ W₂ W₃) geodesicLift4DVec x
      ![raw 0, (1 / 2) * raw 1, (1 / 2) * (raw 2) ^ 2, (1 / 2) * (raw 3) ^ 2] := by rfl

private theorem geodesicLift4DMatrix_eq_explicit (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) (x : PhaseSpace 4) :
    geodesicLift4DMatrix V₁ V₂ W₁ W₂ W₃ x =
      !![0, 1 / 2, -(V₁ (x.1 0) * x.2 0), -(W₁ (x.1 0) * x.2 0);
         1, -(1 / 2), -(V₂ (x.1 1) * x.2 1), -(W₂ (x.1 1) * x.2 1);
         0, 0, 1, -W₃ (x.1 2);
         0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [geodesicLift4DMatrix_def, geodesicLift3DMatrix_def, stackelLiftMatrix_def,
      cartStackelBase2D_def, geodesicLift4DCol] <;> rfl

private theorem raw_geodesicLift4D (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) (x : PhaseSpace 4) :
    stackelHamiltonians (geodesicLift4DMatrix V₁ V₂ W₁ W₂ W₃) geodesicLift4DVec x 0 =
        (1 / 2) * ((x.2 0) ^ 2 + (x.2 1) ^ 2) +
          V₁ (x.1 0) * x.2 0 * x.2 2 + V₂ (x.1 1) * x.2 1 * x.2 2 +
          (W₁ (x.1 0) + V₁ (x.1 0) * W₃ (x.1 2)) * x.2 0 * x.2 3 +
          (W₂ (x.1 1) + V₂ (x.1 1) * W₃ (x.1 2)) * x.2 1 * x.2 3 ∧
      stackelHamiltonians (geodesicLift4DMatrix V₁ V₂ W₁ W₂ W₃) geodesicLift4DVec x 1 =
        (x.2 0) ^ 2 + 2 * V₁ (x.1 0) * x.2 0 * x.2 2 +
          2 * (W₁ (x.1 0) + V₁ (x.1 0) * W₃ (x.1 2)) * x.2 0 * x.2 3 ∧
      stackelHamiltonians (geodesicLift4DMatrix V₁ V₂ W₁ W₂ W₃) geodesicLift4DVec x 2 =
        x.2 2 + W₃ (x.1 2) * x.2 3 ∧
      stackelHamiltonians (geodesicLift4DMatrix V₁ V₂ W₁ W₂ W₃) geodesicLift4DVec x 3 =
        x.2 3 := by
  have hdet : (geodesicLift4DMatrix V₁ V₂ W₁ W₂ W₃ x).det ≠ 0 := by simp
  let H : Fin 4 → ℝ :=
    stackelHamiltonians (geodesicLift4DMatrix V₁ V₂ W₁ W₂ W₃) geodesicLift4DVec x
  have eq0 : ∑ j : Fin 4, geodesicLift4DMatrix V₁ V₂ W₁ W₂ W₃ x 0 j * H j =
      geodesicLift4DVec x 0 := sum_mul_stackelHamiltonians _ geodesicLift4DVec x hdet 0
  have eq1 : ∑ j : Fin 4, geodesicLift4DMatrix V₁ V₂ W₁ W₂ W₃ x 1 j * H j =
      geodesicLift4DVec x 1 := sum_mul_stackelHamiltonians _ geodesicLift4DVec x hdet 1
  have eq2 : ∑ j : Fin 4, geodesicLift4DMatrix V₁ V₂ W₁ W₂ W₃ x 2 j * H j =
      geodesicLift4DVec x 2 := sum_mul_stackelHamiltonians _ geodesicLift4DVec x hdet 2
  have eq3 : ∑ j : Fin 4, geodesicLift4DMatrix V₁ V₂ W₁ W₂ W₃ x 3 j * H j =
      geodesicLift4DVec x 3 := sum_mul_stackelHamiltonians _ geodesicLift4DVec x hdet 3
  rw [geodesicLift4DMatrix_eq_explicit, geodesicLift4DVec_def] at eq0 eq1 eq2 eq3
  simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, zero_mul, one_mul, zero_add, add_zero] at eq0 eq1 eq2 eq3
  change H 0 = _ ∧ H 1 = _ ∧ H 2 = _ ∧ H 3 = _
  have hr3 : H 3 = x.2 3 := by linarith
  rw [hr3] at eq2
  have hr2 : H 2 = x.2 2 + W₃ (x.1 2) * x.2 3 := by linarith
  rw [hr2, hr3] at eq0 eq1
  refine ⟨by linear_combination eq1 + eq0, by linear_combination 2 * eq0, hr2, hr3⟩

/-- Explicit formula for the first 4D iterated geodesic Hamiltonian `H₁`. -/
@[simp]
theorem geodesicLift4DHamiltonians_zero (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) (x : PhaseSpace 4) :
    geodesicLift4DHamiltonians V₁ V₂ W₁ W₂ W₃ x 0 =
      (1 / 2) * ((x.2 0) ^ 2 + (x.2 1) ^ 2) +
        V₁ (x.1 0) * x.2 0 * x.2 2 + V₂ (x.1 1) * x.2 1 * x.2 2 +
        (W₁ (x.1 0) + V₁ (x.1 0) * W₃ (x.1 2)) * x.2 0 * x.2 3 +
        (W₂ (x.1 1) + V₂ (x.1 1) * W₃ (x.1 2)) * x.2 1 * x.2 3 := by
  rw [geodesicLift4DHamiltonians_def, Matrix.cons_val_zero]
  exact (raw_geodesicLift4D V₁ V₂ W₁ W₂ W₃ x).1

/-- Explicit formula for the second 4D iterated geodesic Hamiltonian `H₂`. -/
@[simp]
theorem geodesicLift4DHamiltonians_one (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) (x : PhaseSpace 4) :
    geodesicLift4DHamiltonians V₁ V₂ W₁ W₂ W₃ x 1 =
      (1 / 2) * (x.2 0) ^ 2 + V₁ (x.1 0) * x.2 0 * x.2 2 +
        (W₁ (x.1 0) + V₁ (x.1 0) * W₃ (x.1 2)) * x.2 0 * x.2 3 := by
  rw [geodesicLift4DHamiltonians_def, Matrix.cons_val_one, Matrix.cons_val_zero,
    (raw_geodesicLift4D V₁ V₂ W₁ W₂ W₃ x).2.1]
  ring

/-- Explicit formula for the third 4D iterated geodesic Hamiltonian `H₃`. -/
@[simp]
theorem geodesicLift4DHamiltonians_two (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) (x : PhaseSpace 4) :
    geodesicLift4DHamiltonians V₁ V₂ W₁ W₂ W₃ x 2 =
      (1 / 2) * (x.2 2 + W₃ (x.1 2) * x.2 3) ^ 2 := by
  rw [geodesicLift4DHamiltonians_def]
  change (1 / 2) *
    (stackelHamiltonians (geodesicLift4DMatrix V₁ V₂ W₁ W₂ W₃) geodesicLift4DVec x 2) ^ 2 = _
  rw [(raw_geodesicLift4D V₁ V₂ W₁ W₂ W₃ x).2.2.1]

/-- Explicit formula for the fourth 4D iterated geodesic Hamiltonian `H₄`. -/
@[simp]
theorem geodesicLift4DHamiltonians_three (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) (x : PhaseSpace 4) :
    geodesicLift4DHamiltonians V₁ V₂ W₁ W₂ W₃ x 3 = (1 / 2) * (x.2 3) ^ 2 := by
  rw [geodesicLift4DHamiltonians_def]
  change (1 / 2) *
    (stackelHamiltonians (geodesicLift4DMatrix V₁ V₂ W₁ W₂ W₃) geodesicLift4DVec x 3) ^ 2 = _
  rw [(raw_geodesicLift4D V₁ V₂ W₁ W₂ W₃ x).2.2.2]

/-- All four 4D iterated geodesic Hamiltonians `(H₁, H₂, H₃, H₄)` are homogeneous of degree `2`
in the momenta. -/
theorem geodesicLift4DHamiltonians_smul_snd (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) (x : PhaseSpace 4)
    (c : ℝ) (j : Fin 4) :
    geodesicLift4DHamiltonians V₁ V₂ W₁ W₂ W₃ (x.1, c • x.2) j =
      c ^ 2 * geodesicLift4DHamiltonians V₁ V₂ W₁ W₂ W₃ x j := by
  fin_cases j <;> dsimp only <;> simp <;> ring

private theorem differentiableAt_geodesicLift4DMatrix {V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ} {x : PhaseSpace 4}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (hW₁ : DifferentiableAt ℝ W₁ (x.1 0)) (hW₂ : DifferentiableAt ℝ W₂ (x.1 1))
    (hW₃ : DifferentiableAt ℝ W₃ (x.1 2)) (i j : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ geodesicLift4DMatrix V₁ V₂ W₁ W₂ W₃ y i j) x := by
  have hV₁' : DifferentiableAt ℝ V₁ ((dropLastPhase x).1 0) := by
    rw [dropLastPhase_fst_apply]; exact hV₁
  have hV₂' : DifferentiableAt ℝ V₂ ((dropLastPhase x).1 1) := by
    rw [dropLastPhase_fst_apply]; exact hV₂
  refine differentiableAt_stackelLiftMatrix
    (differentiableAt_geodesicLift3DMatrix hV₁' hV₂') (fun k ↦ ?_)
    (differentiableAt_const (c := (1 : ℝ))) i j
  fin_cases k <;> dsimp only [geodesicLift4DCol, Fin.cases_zero, Fin.cases_succ]
  · exact ((hW₁.comp x (differentiableAt_qCoord 0 x)).mul (differentiableAt_pCoord 0 x)).neg
  · exact ((hW₂.comp x (differentiableAt_qCoord 1 x)).mul (differentiableAt_pCoord 1 x)).neg
  · exact (hW₃.comp x (differentiableAt_qCoord 2 x)).neg

private theorem differentiableAt_geodesicLift4DVec (x : PhaseSpace 4) (i : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ geodesicLift4DVec y i) x := by
  fin_cases i
  · have h : (fun y ↦ geodesicLift4DVec y 0) = fun y ↦ (y.2 0) ^ 2 * (1 / 2 : ℝ) :=
      funext fun y ↦ by rw [geodesicLift4DVec_def]; simp [div_eq_mul_inv]
    change DifferentiableAt ℝ (fun y ↦ geodesicLift4DVec y 0) x
    rw [h]
    exact ((differentiableAt_pCoord 0 x).pow 2).mul_const (1 / 2 : ℝ)
  · have h : (fun y ↦ geodesicLift4DVec y 1) = fun y ↦ (y.2 1) ^ 2 * (1 / 2 : ℝ) :=
      funext fun y ↦ by rw [geodesicLift4DVec_def]; simp [div_eq_mul_inv]
    change DifferentiableAt ℝ (fun y ↦ geodesicLift4DVec y 1) x
    rw [h]
    exact ((differentiableAt_pCoord 1 x).pow 2).mul_const (1 / 2 : ℝ)
  · have h : (fun y ↦ geodesicLift4DVec y 2) = fun y ↦ y.2 2 :=
      funext fun y ↦ by rw [geodesicLift4DVec_def]; rfl
    change DifferentiableAt ℝ (fun y ↦ geodesicLift4DVec y 2) x
    rw [h]
    exact differentiableAt_pCoord 2 x
  · have h : (fun y ↦ geodesicLift4DVec y 3) = fun y ↦ y.2 3 :=
      funext fun y ↦ by rw [geodesicLift4DVec_def]; rfl
    change DifferentiableAt ℝ (fun y ↦ geodesicLift4DVec y 3) x
    rw [h]
    exact differentiableAt_pCoord 3 x

private def geodesicLift4DScale : Fin 4 → ℝ → ℝ :=
  ![id, fun t ↦ (1 / 2) * t, fun t ↦ (1 / 2) * t ^ 2, fun t ↦ (1 / 2) * t ^ 2]

private theorem geodesicLift4DHamiltonians_eq_scale (V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ) (x : PhaseSpace 4)
    (a : Fin 4) :
    geodesicLift4DHamiltonians V₁ V₂ W₁ W₂ W₃ x a =
      geodesicLift4DScale a
        (stackelHamiltonians (geodesicLift4DMatrix V₁ V₂ W₁ W₂ W₃) geodesicLift4DVec x a) := by
  rw [geodesicLift4DHamiltonians_def]
  fin_cases a <;> rfl

private theorem differentiableAt_geodesicLift4DScale (a : Fin 4) (t : ℝ) :
    DifferentiableAt ℝ (geodesicLift4DScale a) t := by
  fin_cases a <;> dsimp only [geodesicLift4DScale, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_fin_one]
  · exact differentiableAt_id
  · exact differentiableAt_id.const_mul (1 / 2)
  · exact (differentiableAt_id.pow 2).const_mul (1 / 2)
  · exact (differentiableAt_id.pow 2).const_mul (1 / 2)

/-- **Mutual Involution of the 4D Iterated Geodesic Stäckel Lift** (`stdOmega 4`):
`(H₁, H₂, H₃, H₄)` commute pairwise under the canonical Poisson bracket. -/
theorem poissonBracket_stdOmega_geodesicLift4DHamiltonians_eq_zero
    {V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ} {x : PhaseSpace 4}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (hW₁ : DifferentiableAt ℝ W₁ (x.1 0)) (hW₂ : DifferentiableAt ℝ W₂ (x.1 1))
    (hW₃ : DifferentiableAt ℝ W₃ (x.1 2)) (a b : Fin 4) :
    (stdOmega 4).poissonBracket
      (fun y ↦ geodesicLift4DHamiltonians V₁ V₂ W₁ W₂ W₃ y a)
      (fun y ↦ geodesicLift4DHamiltonians V₁ V₂ W₁ W₂ W₃ y b) x = 0 := by
  simp only [geodesicLift4DHamiltonians_eq_scale]
  have hS := differentiableAt_geodesicLift4DMatrix hV₁ hV₂ hW₁ hW₂ hW₃
  have hf := differentiableAt_geodesicLift4DVec x
  have hdet : (geodesicLift4DMatrix V₁ V₂ W₁ W₂ W₃ x).det ≠ 0 := by simp
  rw [poissonBracket_stdOmega_comp (differentiableAt_geodesicLift4DScale a _)
    (differentiableAt_geodesicLift4DScale b _)
    (differentiableAt_stackelHamiltonians hS hf hdet a)
    (differentiableAt_stackelHamiltonians hS hf hdet b),
    poissonBracket_stackelHamiltonians_eq_zero
      (isRowSeparated_geodesicLift4DMatrix V₁ V₂ W₁ W₂ W₃)
      isSeparatedVec_geodesicLift4DVec hS hf hdet a b,
    mul_zero]

/-- **Mutual Involution of the 4D Iterated Geodesic Stäckel Lift** (`paperOmega 4`). -/
theorem poissonBracket_paperOmega_geodesicLift4DHamiltonians_eq_zero
    {V₁ V₂ W₁ W₂ W₃ : ℝ → ℝ} {x : PhaseSpace 4}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (hW₁ : DifferentiableAt ℝ W₁ (x.1 0)) (hW₂ : DifferentiableAt ℝ W₂ (x.1 1))
    (hW₃ : DifferentiableAt ℝ W₃ (x.1 2)) (a b : Fin 4) :
    (paperOmega 4).poissonBracket
      (fun y ↦ geodesicLift4DHamiltonians V₁ V₂ W₁ W₂ W₃ y a)
      (fun y ↦ geodesicLift4DHamiltonians V₁ V₂ W₁ W₂ W₃ y b) x = 0 := by
  rw [poissonBracket_paperOmega_eq_zero_iff]
  exact poissonBracket_stdOmega_geodesicLift4DHamiltonians_eq_zero hV₁ hV₂ hW₁ hW₂ hW₃ a b

/-! ### 4. General `(n + 1)`-step iterative geodesic Stäckel lift in arbitrary dimension -/

/-- A graded geodesic Stäckel system on `PhaseSpace n` with row/column momentum homogeneity flags
`isQuad : Fin n → Bool` (`true` for degree `2`, `false` for degree `1`), capturing arbitrary
multi-step iterations of the geodesic Stäckel lift. -/
structure IsGradedGeodesicSystem {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (f : PhaseSpace n → Fin n → ℝ) (isQuad : Fin n → Bool) : Prop where
  rowSep : IsRowSeparated S
  vecSep : IsSeparatedVec f
  det_smul : ∀ (x : PhaseSpace n) (c : ℝ), (S x).det ≠ 0 → (S (x.1, c • x.2)).det ≠ 0
  vec_homog : ∀ (x : PhaseSpace n) (c : ℝ) (i : Fin n),
    f (x.1, c • x.2) i = c ^ (if isQuad i then 2 else 1) * f x i
  mat_homog : ∀ (x : PhaseSpace n) (c : ℝ) (i j : Fin n),
    S (x.1, c • x.2) i j * c ^ (if isQuad j then 2 else 1) =
      c ^ (if isQuad i then 2 else 1) * S x i j

/-- Extended Stäckel vector `(f_0, ..., f_{n-1}, p_{n+1})` for a geodesic lift step. -/
def geodesicStepVec {n : ℕ} (f : PhaseSpace n → Fin n → ℝ) (x : PhaseSpace (n + 1)) :
    Fin (n + 1) → ℝ :=
  Fin.lastCases (lastP x) (fun i ↦ f (dropLastPhase x) i)

/-- Iterative lifting matrix for a graded geodesic system: rows with quadratic Stäckel functions
receive `-W_i(q^i) p_i`, while rows with linear Stäckel functions receive `-W_i(q^i)`. -/
def gradedGeodesicLiftMatrix {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (isQuad : Fin n → Bool) (W : Fin n → ℝ → ℝ) :
    PhaseSpace (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  stackelLiftMatrix S (fun i q p ↦ if isQuad i then -(W i q * p) else -W i q) (fun _ _ ↦ 1)

/-- Extended homogeneity flags `(isQuad_0, ..., isQuad_{n-1}, false)` after one geodesic lift. -/
def gradedGeodesicNextFlags {n : ℕ} (isQuad : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.lastCases false isQuad

/-- Degree-2 homogeneous geodesic Hamiltonians associated with any graded geodesic Stäckel system,
obtained by squaring the degree-1 raw Stäckel integrals with factor `1 / 2`. -/
def gradedGeodesicHamiltonians {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (f : PhaseSpace n → Fin n → ℝ) (isQuad : Fin n → Bool) (x : PhaseSpace n) (j : Fin n) : ℝ :=
  let raw := stackelHamiltonians S f x j
  if isQuad j then raw else (1 / 2) * raw ^ 2

/-- Momentum-linear geodesic Stäckel lift matrix on `PhaseSpace (n + 1)` with last column
`col i q p = -W i q * p` and corner entry `1`. -/
def geodesicMomLiftMatrix {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (W : Fin n → ℝ → ℝ) : PhaseSpace (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  gradedGeodesicLiftMatrix S (fun _ ↦ true) W

/-- Geodesic Hamiltonians of `geodesicMomLiftMatrix`: the first `n` raw Stäckel integrals together
with `(1 / 2) * H_{n+1}²`. -/
def geodesicMomLiftHamiltonians {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (W : Fin n → ℝ → ℝ) (f : PhaseSpace n → Fin n → ℝ) (x : PhaseSpace (n + 1)) :
    Fin (n + 1) → ℝ :=
  gradedGeodesicHamiltonians (geodesicMomLiftMatrix S W) (geodesicStepVec f)
    (gradedGeodesicNextFlags fun _ ↦ true) x

/-- `geodesicStepVec` preserves `IsSeparatedVec`. -/
theorem isSeparatedVec_geodesicStepVec {n : ℕ} {f : PhaseSpace n → Fin n → ℝ}
    (hf : IsSeparatedVec f) : IsSeparatedVec (geodesicStepVec f) := by
  rw [isSeparatedVec_iff]; intro i x y hq hp
  cases i using Fin.lastCases with
  | last => simp [geodesicStepVec, hp]
  | cast i' =>
    simp only [geodesicStepVec, Fin.lastCases_castSucc]
    exact isSeparatedVec_iff.mp hf i' (dropLastPhase x) (dropLastPhase y)
      (by simpa using hq) (by simpa using hp)

/-- **Iterative Geodesic Lift Preservation Theorem**: applying `gradedGeodesicLiftMatrix` and
`geodesicStepVec` to any graded geodesic Stäckel system produces an `(n + 1)`-dimensional graded
geodesic Stäckel system with identical determinant. -/
theorem IsGradedGeodesicSystem.step {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} {f : PhaseSpace n → Fin n → ℝ}
    {isQuad : Fin n → Bool} (h : IsGradedGeodesicSystem S f isQuad) (W : Fin n → ℝ → ℝ) :
    IsGradedGeodesicSystem (gradedGeodesicLiftMatrix S isQuad W) (geodesicStepVec f)
      (gradedGeodesicNextFlags isQuad) where
  rowSep := isRowSeparated_stackelLiftMatrix h.rowSep _ _
  vecSep := isSeparatedVec_geodesicStepVec h.vecSep
  det_smul x c hdet := by
    rw [gradedGeodesicLiftMatrix, det_stackelLiftMatrix, one_mul] at hdet ⊢
    have hdrop : dropLastPhase (x.1, c • x.2) = ((dropLastPhase x).1, c • (dropLastPhase x).2) := by
      ext i <;> simp [dropLastPhase_def]
    rw [hdrop]; exact h.det_smul (dropLastPhase x) c hdet
  vec_homog x c i := by
    refine Fin.lastCases (by simp [geodesicStepVec, gradedGeodesicNextFlags]) (fun i' ↦ ?_) i
    have hdrop : dropLastPhase (x.1, c • x.2) = ((dropLastPhase x).1, c • (dropLastPhase x).2) := by
      ext k <;> simp [dropLastPhase_def]
    simp only [geodesicStepVec, gradedGeodesicNextFlags, Fin.lastCases_castSucc, hdrop]
    exact h.vec_homog (dropLastPhase x) c i'
  mat_homog x c i j := by
    have hdrop : dropLastPhase (x.1, c • x.2) = ((dropLastPhase x).1, c • (dropLastPhase x).2) := by
      ext k <;> simp [dropLastPhase_def]
    refine Fin.lastCases ?_ ?_ i
    · refine Fin.lastCases (by simp [gradedGeodesicLiftMatrix, gradedGeodesicNextFlags])
        (fun _ ↦ by simp [gradedGeodesicLiftMatrix]) j
    · intro i'
      refine Fin.lastCases ?_ ?_ j
      · simp only [gradedGeodesicLiftMatrix, gradedGeodesicNextFlags, Fin.lastCases_last,
          Fin.lastCases_castSucc, stackelLiftMatrix_castSucc_last, PiLp.smul_apply, smul_eq_mul]
        cases isQuad i' <;> simp <;> ring
      · intro j'
        simp only [gradedGeodesicLiftMatrix, gradedGeodesicNextFlags, Fin.lastCases_castSucc,
          stackelLiftMatrix_castSucc_castSucc, hdrop]
        exact h.mat_homog (dropLastPhase x) c i' j'

/-- **General Iterative Geodesic Homogeneity Theorem**: in every dimension `n`, all `n` integrals
`gradedGeodesicHamiltonians S f isQuad` of a graded geodesic Stäckel system are homogeneous of
degree `2` in the momenta wherever `det (S x) ≠ 0`. -/
theorem IsGradedGeodesicSystem.gradedGeodesicHamiltonians_smul_snd {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} {f : PhaseSpace n → Fin n → ℝ}
    {isQuad : Fin n → Bool} (h : IsGradedGeodesicSystem S f isQuad)
    (x : PhaseSpace n) (hdet : (S x).det ≠ 0) (c : ℝ) (j : Fin n) :
    gradedGeodesicHamiltonians S f isQuad (x.1, c • x.2) j =
      c ^ 2 * gradedGeodesicHamiltonians S f isQuad x j := by
  have hdet' : (S (x.1, c • x.2)).det ≠ 0 := h.det_smul x c hdet
  have hsys : S (x.1, c • x.2) *ᵥ
      (fun k ↦ c ^ (if isQuad k then 2 else 1) * stackelHamiltonians S f x k) =
      f (x.1, c • x.2) := by
    ext i; simp only [Matrix.mulVec, dotProduct]
    have hrow : ∑ k : Fin n,
        S (x.1, c • x.2) i k * (c ^ (if isQuad k then 2 else 1) * stackelHamiltonians S f x k) =
        c ^ (if isQuad i then 2 else 1) * ∑ k : Fin n, S x i k * stackelHamiltonians S f x k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, h.mat_homog x c i k, mul_assoc]
    rw [hrow, sum_mul_stackelHamiltonians S f x hdet i, h.vec_homog x c i]
  have hraw : stackelHamiltonians S f (x.1, c • x.2) j =
      c ^ (if isQuad j then 2 else 1) * stackelHamiltonians S f x j := by
    have hmul := congrFun (congrArg ((S (x.1, c • x.2))⁻¹ *ᵥ ·) hsys) j
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hdet'),
      Matrix.one_mulVec, ← stackelHamiltonians_def] at hmul
    exact hmul.symm
  simp only [gradedGeodesicHamiltonians, hraw]; cases isQuad j <;> simp; ring

/-- **General Iterative Geodesic Involution Theorem**: in every dimension `n`, all `n` degree-2
homogeneous geodesic Hamiltonians `gradedGeodesicHamiltonians S f isQuad` are pairwise in
involution with respect to both `stdOmega n` and `paperOmega n` wherever `det (S x) ≠ 0`. -/
theorem IsGradedGeodesicSystem.poissonBracket_gradedGeodesicHamiltonians_eq_zero {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} {f : PhaseSpace n → Fin n → ℝ}
    {isQuad : Fin n → Bool} (h : IsGradedGeodesicSystem S f isQuad) {x : PhaseSpace n}
    (hS_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) x)
    (hf_diff : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x)
    (hdet : (S x).det ≠ 0) (a b : Fin n) :
    (stdOmega n).poissonBracket
        (fun y ↦ gradedGeodesicHamiltonians S f isQuad y a)
        (fun y ↦ gradedGeodesicHamiltonians S f isQuad y b) x = 0 ∧
      (paperOmega n).poissonBracket
        (fun y ↦ gradedGeodesicHamiltonians S f isQuad y a)
        (fun y ↦ gradedGeodesicHamiltonians S f isQuad y b) x = 0 := by
  let scale : Fin n → ℝ → ℝ := fun k t ↦ if isQuad k then t else (1 / 2) * t ^ 2
  have hscale : ∀ (k : Fin n) (t : ℝ), DifferentiableAt ℝ (scale k) t := fun k t ↦ by
    dsimp [scale]; split_ifs
    · exact differentiableAt_id
    · exact (differentiableAt_id.pow 2).const_mul (1 / 2)
  have hstd : (stdOmega n).poissonBracket
      (fun y ↦ scale a (stackelHamiltonians S f y a))
      (fun y ↦ scale b (stackelHamiltonians S f y b)) x = 0 := by
    rw [poissonBracket_stdOmega_comp (hscale a _) (hscale b _)
      (differentiableAt_stackelHamiltonians hS_diff hf_diff hdet a)
      (differentiableAt_stackelHamiltonians hS_diff hf_diff hdet b),
      poissonBracket_stackelHamiltonians_eq_zero h.rowSep h.vecSep hS_diff hf_diff hdet a b,
      mul_zero]
  exact ⟨hstd, (poissonBracket_paperOmega_eq_zero_iff _ _ x).mpr hstd⟩

/-- Every classical configuration-only Stäckel matrix `S` with quadratic-momentum Stäckel vector
`f` forms a base `IsGradedGeodesicSystem` with `isQuad = fun _ ↦ true`. -/
theorem IsConfigRowSeparated.isGradedGeodesicSystem {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} (hS : IsConfigRowSeparated S)
    {f : PhaseSpace n → Fin n → ℝ} (hf_sep : IsSeparatedVec f)
    (hf_hom : ∀ (x : PhaseSpace n) (c : ℝ) (i : Fin n), f (x.1, c • x.2) i = c ^ 2 * f x i) :
    IsGradedGeodesicSystem S f (fun _ ↦ true) where
  rowSep := hS.isRowSeparated
  vecSep := hf_sep
  det_smul x c hdet := by
    have heq : S (x.1, c • x.2) = S x := by
      ext i j
      exact isConfigRowSeparated_iff.mp hS i j _ _ rfl
    rwa [heq]
  vec_homog x c i := by simpa using hf_hom x c i
  mat_homog x c i j := by
    have heq := isConfigRowSeparated_iff.mp hS i j (x.1, c • x.2) x rfl
    simp [heq, mul_comm]

/-- Single-step momentum-linear geodesic lift `geodesicMomLiftMatrix S W` preserves row
separability, degree-2 momentum homogeneity, and mutual involution. -/
theorem geodesicMomLift_homog_and_involution {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} (hS : IsConfigRowSeparated S)
    (W : Fin n → ℝ → ℝ) {f : PhaseSpace n → Fin n → ℝ} (hf_sep : IsSeparatedVec f)
    (hf_hom : ∀ (x : PhaseSpace n) (c : ℝ) (i : Fin n), f (x.1, c • x.2) i = c ^ 2 * f x i)
    {x : PhaseSpace (n + 1)}
    (hS_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) (dropLastPhase x))
    (hW_diff : ∀ i, DifferentiableAt ℝ (W i) (x.1 i.castSucc))
    (hf_diff : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) (dropLastPhase x))
    (hdet : (S (dropLastPhase x)).det ≠ 0) :
    IsRowSeparated (geodesicMomLiftMatrix S W) ∧
      (∀ (c : ℝ) (j : Fin (n + 1)),
        geodesicMomLiftHamiltonians S W f (x.1, c • x.2) j =
          c ^ 2 * geodesicMomLiftHamiltonians S W f x j) ∧
      (∀ a b : Fin (n + 1),
        (stdOmega (n + 1)).poissonBracket
            (fun y ↦ geodesicMomLiftHamiltonians S W f y a)
            (fun y ↦ geodesicMomLiftHamiltonians S W f y b) x = 0 ∧
          (paperOmega (n + 1)).poissonBracket
            (fun y ↦ geodesicMomLiftHamiltonians S W f y a)
            (fun y ↦ geodesicMomLiftHamiltonians S W f y b) x = 0) := by
  have hstep := (hS.isGradedGeodesicSystem hf_sep hf_hom).step W
  have hdetL : (geodesicMomLiftMatrix S W x).det ≠ 0 := by
    simpa [geodesicMomLiftMatrix, gradedGeodesicLiftMatrix, det_stackelLiftMatrix] using hdet
  have hL_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ geodesicMomLiftMatrix S W y i j) x :=
    differentiableAt_stackelLiftMatrix hS_diff
      (fun i ↦ (((hW_diff i).comp x (differentiableAt_qCoord i.castSucc x)).mul
        (differentiableAt_pCoord i.castSucc x)).neg)
      (differentiableAt_const (c := (1 : ℝ)))
  have hfL_diff : ∀ i, DifferentiableAt ℝ (fun y ↦ geodesicStepVec f y i) x := fun i ↦ by
    cases i using Fin.lastCases with
    | last =>
      have h : (fun y ↦ geodesicStepVec f y (Fin.last n)) = fun y ↦ y.2 (Fin.last n) :=
        funext fun y ↦ by simp [geodesicStepVec]
      rw [h]
      exact differentiableAt_pCoord (Fin.last n) x
    | cast i' =>
      have h : (fun y ↦ geodesicStepVec f y i'.castSucc) = (fun y ↦ f y i') ∘ dropLastPhase :=
        funext fun y ↦ by simp [geodesicStepVec]
      rw [h]
      exact (hf_diff i').comp x (differentiable_dropLastPhase x)
  exact ⟨hstep.rowSep, hstep.gradedGeodesicHamiltonians_smul_snd x hdetL,
    hstep.poissonBracket_gradedGeodesicHamiltonians_eq_zero hL_diff hfL_diff hdetL⟩

end Papers.arxiv_2509_19950
