module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Makin, "On a necessary condition
   of convergence of spectral expansions corresponding to the Dirac operators",
   arXiv:2506.17102, https://arxiv.org/abs/2506.17102v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2506_17102.Operator
public import Papers.arxiv_2506_17102.BiorthogonalBasis

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Two-Point Boundary Conditions and Concrete Non-Selfadjoint Dirac BVP (Remark 1)

This module formalizes Remark 1 (equation `(31)`) of Alexander Makin, *"On a necessary condition of
convergence of spectral expansions corresponding to the Dirac operators"* (`arXiv:2506.17102v1`),
together with a concrete non-selfadjoint Dirac boundary value problem on $(0, \pi)$ whose root
system satisfies all four hypotheses of Theorem 1:

* General two-point boundary conditions `(31)`,
  $U_j(\mathbf{y}) = a_{j1} y_1(0) + a_{j2} y_2(0) + a_{j3} y_1(\pi) + a_{j4} y_2(\pi) = 0$
  ($j = 1, 2$), formulated both on pointwise functions (`boundaryForm1`, `boundaryForm2`) and
  on $D(\mathbb{L}) \subset W_1^1[0, \pi] \oplus W_1^1[0, \pi]$ (`domainBoundaryForm1`,
  `domainBoundaryForm2`), along with BVP eigenfunctions (`IsTwoPointBvpEigenfunction`) and
  associated functions (`IsTwoPointBvpAssociatedFunction`).
* The concrete non-selfadjoint Dirac problem on $(0, \pi)$ with $P(x) = 0$, $Q(x) = -i$
  (`bvpPotP`, `bvpPotQ`) and boundary conditions $y_2(0) = 0$, $2\pi y_1(0) - y_2(\pi) = 0$
  (`bvpBoundaryConds`), whose characteristic function is $\Delta(\lambda) = \sin(\pi\lambda) -
  2\pi\lambda$ (`bvpCharDet`).
* Complete spectral analysis of this BVP: exact eigenvalue and eigenfunction characterization,
  simplicity of all roots and absence of associated functions, explicit biorthogonal adjoint
  eigenfunctions of $\mathbb{L}^*$, asymptotic root localization with $|\mathrm{Im}\,\lambda_n|
  \to \infty$, and minimality and biorthogonality of the eigenfunction system in $\mathbb{H}$.

## Main declarations

* `TwoPointBoundaryConds`, `boundaryForm1`, `boundaryForm2`, `domainBoundaryForm1`,
  `domainBoundaryForm2`, `SatisfiesTwoPointBoundaryConds`, `IsTwoPointBvpEigenfunction`,
  `IsTwoPointBvpAssociatedFunctionOfOrder`, `IsTwoPointBvpAssociatedFunction`: two-point boundary
  conditions `(31)` and BVP root functions.
* `bvpPotP`, `bvpPotQ`, `bvpBoundaryConds`, `bvpCharDet`, `bvpEigenFun`, `bvpEigenVec`,
  `isTwoPointBvpEigenfunction_bvp_iff`, `bvp_charDet_root_ne_two_cos`: concrete non-selfadjoint
  Dirac BVP and its eigenvalue/eigenfunction characterization.
* `bvpAdjointBoundaryConds`, `bvpAdjointEigenFunRaw`, `bvpAdjointEigenVecRaw`,
  `diracInner_bvpEigenVec_bvpAdjointEigenVecRaw_self`, `not_isTwoPointBvpAssociatedFunction_bvp`:
  adjoint BVP, biorthogonal pairing, and absence of associated functions.
* `bvpEigenval`, `bvpEigenvec`, `bvpAdjointEigenvec`, `bvpEigenvec_isBiorthogonal`,
  `bvpEigenvec_isMinimal`, `bvpEigenval_limsup_im_eq_top`: eigenvalue enumeration, biorthogonal
  system, and unbounded imaginary parts.

## Source correspondence

* `Makin_arXiv-25.tex`, Section 2, Remark 1 (lines 567–575,
  equation `(31)`): two-point boundary conditions $U_1(\mathbf{y}) = 0$, $U_2(\mathbf{y}) = 0$ for
  the Dirac operator `(1)` satisfying all conditions of Theorem 1.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2506_17102

/-! ### Two-point boundary conditions (Remark 1, equation `(31)`) -/

/-- Coefficients $(a_{jk})_{1 \le j \le 2,\, 1 \le k \le 4} \in \mathbb{C}^8$ of two-point
boundary conditions `(31)` on $[0, \pi]$. -/
@[ext]
structure TwoPointBoundaryConds : Type where
  /-- Coefficient $a_{11}$ of $y_1(0)$ in $U_1(\mathbf{y})$. -/
  a₁₁ : ℂ
  /-- Coefficient $a_{12}$ of $y_2(0)$ in $U_1(\mathbf{y})$. -/
  a₁₂ : ℂ
  /-- Coefficient $a_{13}$ of $y_1(\pi)$ in $U_1(\mathbf{y})$. -/
  a₁₃ : ℂ
  /-- Coefficient $a_{14}$ of $y_2(\pi)$ in $U_1(\mathbf{y})$. -/
  a₁₄ : ℂ
  /-- Coefficient $a_{21}$ of $y_1(0)$ in $U_2(\mathbf{y})$. -/
  a₂₁ : ℂ
  /-- Coefficient $a_{22}$ of $y_2(0)$ in $U_2(\mathbf{y})$. -/
  a₂₂ : ℂ
  /-- Coefficient $a_{23}$ of $y_1(\pi)$ in $U_2(\mathbf{y})$. -/
  a₂₃ : ℂ
  /-- Coefficient $a_{24}$ of $y_2(\pi)$ in $U_2(\mathbf{y})$. -/
  a₂₄ : ℂ

/-- First boundary functional $U_1(\mathbf{y}) = a_{11}y_1(0) + a_{12}y_2(0) + a_{13}y_1(\pi) +
a_{14}y_2(\pi)$ on pointwise functions $\mathbf{y} : \mathrm{Fin}\,2 \to \mathbb{R} \to \mathbb{C}$
(equation `(31)`). -/
@[expose] def boundaryForm1 (bc : TwoPointBoundaryConds) (y : Fin 2 → ℝ → ℂ) : ℂ :=
  bc.a₁₁ * y 0 0 + bc.a₁₂ * y 1 0 + bc.a₁₃ * y 0 Real.pi + bc.a₁₄ * y 1 Real.pi

/-- Second boundary functional $U_2(\mathbf{y}) = a_{21}y_1(0) + a_{22}y_2(0) + a_{23}y_1(\pi) +
a_{24}y_2(\pi)$ on pointwise functions $\mathbf{y} : \mathrm{Fin}\,2 \to \mathbb{R} \to \mathbb{C}$
(equation `(31)`). -/
@[expose] def boundaryForm2 (bc : TwoPointBoundaryConds) (y : Fin 2 → ℝ → ℂ) : ℂ :=
  bc.a₂₁ * y 0 0 + bc.a₂₂ * y 1 0 + bc.a₂₃ * y 0 Real.pi + bc.a₂₄ * y 1 Real.pi

@[simp] theorem boundaryForm1_apply (bc : TwoPointBoundaryConds) (y : Fin 2 → ℝ → ℂ) :
    boundaryForm1 bc y =
      bc.a₁₁ * y 0 0 + bc.a₁₂ * y 1 0 + bc.a₁₃ * y 0 Real.pi + bc.a₁₄ * y 1 Real.pi := rfl

@[simp] theorem boundaryForm2_apply (bc : TwoPointBoundaryConds) (y : Fin 2 → ℝ → ℂ) :
    boundaryForm2 bc y =
      bc.a₂₁ * y 0 0 + bc.a₂₂ * y 1 0 + bc.a₂₃ * y 0 Real.pi + bc.a₂₄ * y 1 Real.pi := rfl

theorem boundaryForm1_zero (bc : TwoPointBoundaryConds) :
    boundaryForm1 bc (fun _ _ ↦ 0) = 0 := by simp [boundaryForm1]

theorem boundaryForm2_zero (bc : TwoPointBoundaryConds) :
    boundaryForm2 bc (fun _ _ ↦ 0) = 0 := by simp [boundaryForm2]

/-- First boundary form $U_1(\mathbf{y})$ via $W_1^1[0, \pi]$ traces for
$\mathbf{y} \in D(\mathbb{L})$. -/
@[expose] def domainBoundaryForm1 {P Q : ℝ → ℂ} (bc : TwoPointBoundaryConds) {y : DiracHilbert}
    (hy : y ∈ (diracMaximalOp P Q).domain) : ℂ :=
  bc.a₁₁ * traceZero (memW11_of_mem_diracMaximalOp_domain hy 0) +
    bc.a₁₂ * traceZero (memW11_of_mem_diracMaximalOp_domain hy 1) +
    bc.a₁₃ * tracePi (memW11_of_mem_diracMaximalOp_domain hy 0) +
    bc.a₁₄ * tracePi (memW11_of_mem_diracMaximalOp_domain hy 1)

/-- Second boundary form $U_2(\mathbf{y})$ via $W_1^1[0, \pi]$ traces for
$\mathbf{y} \in D(\mathbb{L})$. -/
@[expose] def domainBoundaryForm2 {P Q : ℝ → ℂ} (bc : TwoPointBoundaryConds) {y : DiracHilbert}
    (hy : y ∈ (diracMaximalOp P Q).domain) : ℂ :=
  bc.a₂₁ * traceZero (memW11_of_mem_diracMaximalOp_domain hy 0) +
    bc.a₂₂ * traceZero (memW11_of_mem_diracMaximalOp_domain hy 1) +
    bc.a₂₃ * tracePi (memW11_of_mem_diracMaximalOp_domain hy 0) +
    bc.a₂₄ * tracePi (memW11_of_mem_diracMaximalOp_domain hy 1)

theorem domainBoundaryForm1_def {P Q : ℝ → ℂ} (bc : TwoPointBoundaryConds) {y : DiracHilbert}
    (hy : y ∈ (diracMaximalOp P Q).domain) :
    domainBoundaryForm1 bc hy =
      bc.a₁₁ * traceZero (memW11_of_mem_diracMaximalOp_domain hy 0) +
        bc.a₁₂ * traceZero (memW11_of_mem_diracMaximalOp_domain hy 1) +
        bc.a₁₃ * tracePi (memW11_of_mem_diracMaximalOp_domain hy 0) +
        bc.a₁₄ * tracePi (memW11_of_mem_diracMaximalOp_domain hy 1) := rfl

theorem domainBoundaryForm2_def {P Q : ℝ → ℂ} (bc : TwoPointBoundaryConds) {y : DiracHilbert}
    (hy : y ∈ (diracMaximalOp P Q).domain) :
    domainBoundaryForm2 bc hy =
      bc.a₂₁ * traceZero (memW11_of_mem_diracMaximalOp_domain hy 0) +
        bc.a₂₂ * traceZero (memW11_of_mem_diracMaximalOp_domain hy 1) +
        bc.a₂₃ * tracePi (memW11_of_mem_diracMaximalOp_domain hy 0) +
        bc.a₂₄ * tracePi (memW11_of_mem_diracMaximalOp_domain hy 1) := rfl

/-- Evaluation of `domainBoundaryForm1` on `ofContinuousOn u huc`. -/
theorem domainBoundaryForm1_ofContinuousOn {P Q : ℝ → ℂ} (bc : TwoPointBoundaryConds)
    {u : Fin 2 → ℝ → ℂ} (huc : ∀ i, ContinuousOn (u i) (Icc 0 Real.pi))
    (hy : ofContinuousOn u huc ∈ (diracMaximalOp P Q).domain) :
    domainBoundaryForm1 bc hy = boundaryForm1 bc u := by
  simp only [domainBoundaryForm1, boundaryForm1,
    traceZero_eq_of_continuousOn _ (huc 0) (coeFn_ofContinuousOn u huc 0),
    traceZero_eq_of_continuousOn _ (huc 1) (coeFn_ofContinuousOn u huc 1),
    tracePi_eq_of_continuousOn _ (huc 0) (coeFn_ofContinuousOn u huc 0),
    tracePi_eq_of_continuousOn _ (huc 1) (coeFn_ofContinuousOn u huc 1)]

/-- Evaluation of `domainBoundaryForm2` on `ofContinuousOn u huc`. -/
theorem domainBoundaryForm2_ofContinuousOn {P Q : ℝ → ℂ} (bc : TwoPointBoundaryConds)
    {u : Fin 2 → ℝ → ℂ} (huc : ∀ i, ContinuousOn (u i) (Icc 0 Real.pi))
    (hy : ofContinuousOn u huc ∈ (diracMaximalOp P Q).domain) :
    domainBoundaryForm2 bc hy = boundaryForm2 bc u := by
  simp only [domainBoundaryForm2, boundaryForm2,
    traceZero_eq_of_continuousOn _ (huc 0) (coeFn_ofContinuousOn u huc 0),
    traceZero_eq_of_continuousOn _ (huc 1) (coeFn_ofContinuousOn u huc 1),
    tracePi_eq_of_continuousOn _ (huc 0) (coeFn_ofContinuousOn u huc 0),
    tracePi_eq_of_continuousOn _ (huc 1) (coeFn_ofContinuousOn u huc 1)]

/-- Domain membership with vanishing two-point boundary forms $U_1(\mathbf{y}) = 0$ and
$U_2(\mathbf{y}) = 0$ (equation `(31)`). -/
def SatisfiesTwoPointBoundaryConds (P Q : ℝ → ℂ) (bc : TwoPointBoundaryConds)
    (y : DiracHilbert) : Prop :=
  ∃ hy : y ∈ (diracMaximalOp P Q).domain,
    domainBoundaryForm1 bc hy = 0 ∧ domainBoundaryForm2 bc hy = 0

theorem satisfiesTwoPointBoundaryConds_iff (P Q : ℝ → ℂ) (bc : TwoPointBoundaryConds)
    (y : DiracHilbert) :
    SatisfiesTwoPointBoundaryConds P Q bc y ↔
      ∃ hy : y ∈ (diracMaximalOp P Q).domain,
        domainBoundaryForm1 bc hy = 0 ∧ domainBoundaryForm2 bc hy = 0 := Iff.rfl

/-- An eigenfunction of the Dirac operator `(1)` with two-point boundary conditions `(31)`:
a nonzero vector $\mathbf{y} \in D(\mathbb{L})$ satisfying $\mathbb{L}\mathbf{y} =
\lambda\mathbf{y}$ and $U_1(\mathbf{y}) = U_2(\mathbf{y}) = 0$. -/
def IsTwoPointBvpEigenfunction (P Q : ℝ → ℂ) (bc : TwoPointBoundaryConds)
    (lam : ℂ) (y : DiracHilbert) : Prop :=
  y ≠ 0 ∧ ∃ hy : y ∈ (diracMaximalOp P Q).domain,
    diracMaximalOp P Q ⟨y, hy⟩ = lam • y ∧
      domainBoundaryForm1 bc hy = 0 ∧ domainBoundaryForm2 bc hy = 0

theorem isTwoPointBvpEigenfunction_iff (P Q : ℝ → ℂ) (bc : TwoPointBoundaryConds)
    (lam : ℂ) (y : DiracHilbert) :
    IsTwoPointBvpEigenfunction P Q bc lam y ↔
      y ≠ 0 ∧ ∃ hy : y ∈ (diracMaximalOp P Q).domain,
        diracMaximalOp P Q ⟨y, hy⟩ = lam • y ∧
          domainBoundaryForm1 bc hy = 0 ∧ domainBoundaryForm2 bc hy = 0 := Iff.rfl

/-- Every two-point BVP eigenfunction is an eigenfunction of $\mathbb{L}$. -/
theorem IsTwoPointBvpEigenfunction.isEigenfunction {P Q : ℝ → ℂ} {bc : TwoPointBoundaryConds}
    {lam : ℂ} {y : DiracHilbert} (h : IsTwoPointBvpEigenfunction P Q bc lam y) :
    IsEigenfunction P Q lam y :=
  ⟨h.1, let ⟨hy, hLy, _, _⟩ := h.2; ⟨hy, hLy⟩⟩

/-- Every two-point BVP eigenfunction satisfies the two-point boundary conditions `(31)`. -/
theorem IsTwoPointBvpEigenfunction.satisfiesBoundaryConds {P Q : ℝ → ℂ}
    {bc : TwoPointBoundaryConds} {lam : ℂ} {y : DiracHilbert}
    (h : IsTwoPointBvpEigenfunction P Q bc lam y) :
    SatisfiesTwoPointBoundaryConds P Q bc y :=
  let ⟨hy, _, h1, h2⟩ := h.2; ⟨hy, h1, h2⟩

/-- Equivalence between `IsTwoPointBvpEigenfunction` and nontrivial AC solutions of `(1)`
satisfying $U_1(\mathbf{u}) = U_2(\mathbf{u}) = 0$. -/
theorem isTwoPointBvpEigenfunction_iff_exists_ac (P Q : ℝ → ℂ) (bc : TwoPointBoundaryConds)
    (lam : ℂ) (y : DiracHilbert) :
    IsTwoPointBvpEigenfunction P Q bc lam y ↔
      ∃ (u : Fin 2 → ℝ → ℂ) (huc : ∀ i, ContinuousOn (u i) (Icc 0 Real.pi)),
        IsDiracACSolution P Q lam u ∧ boundaryForm1 bc u = 0 ∧ boundaryForm2 bc u = 0 ∧
          y = ofContinuousOn u huc ∧ y ≠ 0 := by
  constructor
  · rintro ⟨hy_ne, hy_dom, hLy, hb1, hb2⟩
    obtain ⟨u, huc, hu_ac, rfl⟩ := (isDiracSolution_iff_exists_ac P Q lam y).mp ⟨hy_dom, hLy⟩
    refine ⟨u, huc, hu_ac, ?_, ?_, rfl, hy_ne⟩
    · rwa [domainBoundaryForm1_ofContinuousOn bc huc hy_dom] at hb1
    · rwa [domainBoundaryForm2_ofContinuousOn bc huc hy_dom] at hb2
  · rintro ⟨u, huc, hu_ac, hb1, hb2, rfl, hy_ne⟩
    obtain ⟨hy_dom, hLy⟩ :=
      (isDiracSolution_iff_exists_ac P Q lam (ofContinuousOn u huc)).mpr ⟨u, huc, hu_ac, rfl⟩
    refine ⟨hy_ne, hy_dom, hLy, ?_, ?_⟩
    · rw [domainBoundaryForm1_ofContinuousOn bc huc hy_dom]; exact hb1
    · rw [domainBoundaryForm2_ofContinuousOn bc huc hy_dom]; exact hb2

/-- An associated function of order $l \ge 1$ of the Dirac BVP with two-point boundary conditions
`(31)`. -/
def IsTwoPointBvpAssociatedFunctionOfOrder (P Q : ℝ → ℂ) (bc : TwoPointBoundaryConds)
    (lam : ℂ) (l : ℕ) (y : DiracHilbert) : Prop :=
  1 ≤ l ∧ ∃ chain : ℕ → DiracHilbert,
    chain l = y ∧ IsTwoPointBvpEigenfunction P Q bc lam (chain 0) ∧
      ∀ j < l, ∃ hj : chain (j + 1) ∈ (diracMaximalOp P Q).domain,
        diracMaximalOp P Q ⟨chain (j + 1), hj⟩ = lam • chain (j + 1) + chain j ∧
          domainBoundaryForm1 bc hj = 0 ∧ domainBoundaryForm2 bc hj = 0

theorem isTwoPointBvpAssociatedFunctionOfOrder_iff (P Q : ℝ → ℂ) (bc : TwoPointBoundaryConds)
    (lam : ℂ) (l : ℕ) (y : DiracHilbert) :
    IsTwoPointBvpAssociatedFunctionOfOrder P Q bc lam l y ↔
      1 ≤ l ∧ ∃ chain : ℕ → DiracHilbert,
        chain l = y ∧ IsTwoPointBvpEigenfunction P Q bc lam (chain 0) ∧
          ∀ j < l, ∃ hj : chain (j + 1) ∈ (diracMaximalOp P Q).domain,
            diracMaximalOp P Q ⟨chain (j + 1), hj⟩ = lam • chain (j + 1) + chain j ∧
              domainBoundaryForm1 bc hj = 0 ∧ domainBoundaryForm2 bc hj = 0 := Iff.rfl

/-- An associated function (of some order $l \ge 1$) of the Dirac BVP with two-point boundary
conditions `(31)`. -/
def IsTwoPointBvpAssociatedFunction (P Q : ℝ → ℂ) (bc : TwoPointBoundaryConds)
    (lam : ℂ) (y : DiracHilbert) : Prop :=
  ∃ l, IsTwoPointBvpAssociatedFunctionOfOrder P Q bc lam l y

theorem isTwoPointBvpAssociatedFunction_iff (P Q : ℝ → ℂ) (bc : TwoPointBoundaryConds)
    (lam : ℂ) (y : DiracHilbert) :
    IsTwoPointBvpAssociatedFunction P Q bc lam y ↔
      ∃ l, IsTwoPointBvpAssociatedFunctionOfOrder P Q bc lam l y := Iff.rfl

/-- Every BVP associated function of order $l$ is an associated function of order $l$ of
$\mathbb{L}$. -/
theorem IsTwoPointBvpAssociatedFunctionOfOrder.isAssociatedFunctionOfOrder {P Q : ℝ → ℂ}
    {bc : TwoPointBoundaryConds} {lam : ℂ} {l : ℕ} {y : DiracHilbert}
    (h : IsTwoPointBvpAssociatedFunctionOfOrder P Q bc lam l y) :
    IsAssociatedFunctionOfOrder P Q lam l y := by
  obtain ⟨hl, chain, hchain, h0, hstep⟩ := h
  exact ⟨hl, chain, hchain, h0.isEigenfunction, fun j hj ↦
    let ⟨hdom, hL, _, _⟩ := hstep j hj; ⟨hdom, hL⟩⟩

/-- Every BVP associated function is an associated function of $\mathbb{L}$. -/
theorem IsTwoPointBvpAssociatedFunction.isAssociatedFunction {P Q : ℝ → ℂ}
    {bc : TwoPointBoundaryConds} {lam : ℂ} {y : DiracHilbert}
    (h : IsTwoPointBvpAssociatedFunction P Q bc lam y) :
    IsAssociatedFunction P Q lam y :=
  let ⟨l, hl⟩ := h; ⟨l, hl.isAssociatedFunctionOfOrder⟩

/-- Every BVP associated function is a generalized root function of $\mathbb{L}$. -/
theorem IsTwoPointBvpAssociatedFunction.isRootFunction {P Q : ℝ → ℂ}
    {bc : TwoPointBoundaryConds} {lam : ℂ} {y : DiracHilbert}
    (h : IsTwoPointBvpAssociatedFunction P Q bc lam y) :
    IsRootFunction P Q lam y :=
  Or.inr h.isAssociatedFunction

/-! ### Concrete non-selfadjoint Dirac BVP on $(0, \pi)$ -/

/-- Upper-right potential $P(x) = 0$ of the concrete non-selfadjoint Dirac BVP. -/
@[expose] def bvpPotP : ℝ → ℂ := fun _ ↦ 0

/-- Lower-left potential $Q(x) = -i$ of the concrete non-selfadjoint Dirac BVP. -/
@[expose] def bvpPotQ : ℝ → ℂ := fun _ ↦ -Complex.I

@[simp] theorem bvpPotP_apply (x : ℝ) : bvpPotP x = 0 := rfl
@[simp] theorem bvpPotQ_apply (x : ℝ) : bvpPotQ x = -Complex.I := rfl

/-- Two-point boundary conditions $U_1(\mathbf{y}) = y_2(0) = 0$ and
$U_2(\mathbf{y}) = 2\pi y_1(0) - y_2(\pi) = 0$ on $(0, \pi)$. -/
@[expose] def bvpBoundaryConds : TwoPointBoundaryConds where
  a₁₁ := 0; a₁₂ := 1; a₁₃ := 0; a₁₄ := 0
  a₂₁ := 2 * Real.pi; a₂₂ := 0; a₂₃ := 0; a₂₄ := -1

theorem boundaryForm1_bvpBoundaryConds (y : Fin 2 → ℝ → ℂ) :
    boundaryForm1 bvpBoundaryConds y = y 1 0 := by simp [boundaryForm1, bvpBoundaryConds]

theorem boundaryForm2_bvpBoundaryConds (y : Fin 2 → ℝ → ℂ) :
    boundaryForm2 bvpBoundaryConds y = 2 * Real.pi * y 0 0 - y 1 Real.pi := by
  simp [boundaryForm2, bvpBoundaryConds, sub_eq_add_neg]

/-- Characteristic determinant $\Delta(\lambda) = \sin(\pi\lambda) - 2\pi\lambda$ of the
concrete non-selfadjoint Dirac BVP. -/
@[expose] def bvpCharDet (lam : ℂ) : ℂ :=
  Complex.sin (Real.pi * lam) - 2 * Real.pi * lam

theorem bvpCharDet_def (lam : ℂ) :
    bvpCharDet lam = Complex.sin (Real.pi * lam) - 2 * Real.pi * lam := rfl

private lemma sin_eq_sub_exp (z : ℂ) :
    Complex.sin z =
      (Complex.exp (Complex.I * z) - Complex.exp (-Complex.I * z)) / (2 * Complex.I) := by
  change (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2 = _
  rw [show -z * Complex.I = -Complex.I * z by ring, show z * Complex.I = Complex.I * z by ring]
  field_simp [Complex.I_ne_zero]; ring_nf; simp

private lemma cos_eq_add_exp (z : ℂ) :
    Complex.cos z = (Complex.exp (Complex.I * z) + Complex.exp (-Complex.I * z)) / 2 := by
  change (Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2 = _
  congr 1; congr 1 <;> congr 1 <;> ring

private lemma intervalIntegrable_lin_pot {pot u_a u_b : ℝ → ℂ} (c d : ℂ)
    (hpot : IntegrableOn pot (Ioo 0 Real.pi))
    (ha : ContinuousOn u_a (Icc 0 Real.pi)) (hb : ContinuousOn u_b (Icc 0 Real.pi))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) Real.pi) :
    IntervalIntegrable (fun s ↦ c * u_a s + d * pot s * u_b s) volume 0 x := by
  have hsub := uIcc_subset_Icc (left_mem_Icc.mpr Real.pi_pos.le) hx
  rw [intervalIntegrable_iff]
  refine IntegrableOn.mono_set ?_ (uIoc_subset_uIcc.trans hsub)
  have hpot' : IntegrableOn pot (Icc 0 Real.pi) := by
    simpa [IntegrableOn, diracMeasure_eq_restrict_Icc] using hpot
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  refine ((continuousOn_const.mul ha).integrableOn_Icc).add
    (((hpot'.const_mul d).norm.mul_const (max M 0)).mono'
      ((hpot'.const_mul d).aestronglyMeasurable.mul
        (hb.aestronglyMeasurable measurableSet_Icc)) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma isDiracACSolution_of_hasDerivAt {P Q : ℝ → ℂ} {lam : ℂ}
    (hP : IntegrableOn P (Ioo 0 Real.pi)) (hQ : IntegrableOn Q (Ioo 0 Real.pi))
    {u : Fin 2 → ℝ → ℂ} (hcont : ∀ i, ContinuousOn (u i) (Icc 0 Real.pi))
    (hd0 : ∀ x ∈ Icc (0 : ℝ) Real.pi,
      HasDerivAt (u 0) (Complex.I * lam * u 0 x - Complex.I * P x * u 1 x) x)
    (hd1 : ∀ x ∈ Icc (0 : ℝ) Real.pi,
      HasDerivAt (u 1) (-Complex.I * lam * u 1 x + Complex.I * Q x * u 0 x) x) :
    IsDiracACSolution P Q lam u := by
  rw [isDiracACSolution_iff_integral hP hQ]
  refine ⟨hcont, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hsub := uIcc_subset_Icc (left_mem_Icc.mpr Real.pi_pos.le) hx
    have hint : IntervalIntegrable
        (fun s ↦ Complex.I * lam * u 0 s - Complex.I * P s * u 1 s) volume 0 x := by
      simpa [sub_eq_add_neg, neg_mul] using
        intervalIntegrable_lin_pot (Complex.I * lam) (-Complex.I) hP (hcont 0) (hcont 1) hx
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hd0 t (hsub ht)) hint]; ring
  · have hsub := uIcc_subset_Icc (left_mem_Icc.mpr Real.pi_pos.le) hx
    have hint := intervalIntegrable_lin_pot (-Complex.I * lam) Complex.I hQ (hcont 1) (hcont 0) hx
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hd1 t (hsub ht)) hint]; ring

/-- Canonical pointwise eigenfunction candidate
$\mathbf{y}_\lambda(x) = \mathrm{col}(e^{i\lambda x}, \sin(\lambda x) / \lambda)$
for $\lambda \ne 0$. -/
@[expose] def bvpEigenFun (lam : ℂ) : Fin 2 → ℝ → ℂ
  | 0, x => Complex.exp (Complex.I * lam * x)
  | 1, x => Complex.sin (lam * x) / lam

@[simp] theorem bvpEigenFun_zero_apply (lam : ℂ) (x : ℝ) :
    bvpEigenFun lam 0 x = Complex.exp (Complex.I * lam * x) := rfl

@[simp] theorem bvpEigenFun_one_apply (lam : ℂ) (x : ℝ) :
    bvpEigenFun lam 1 x = Complex.sin (lam * x) / lam := rfl

private lemma continuous_bvpEigenFun (lam : ℂ) (i : Fin 2) : Continuous (bvpEigenFun lam i) := by
  fin_cases i <;> (unfold bvpEigenFun; fun_prop)

/-- Continuity of `bvpEigenFun lam` on $[0, \pi]$. -/
theorem continuousOn_bvpEigenFun (lam : ℂ) (i : Fin 2) :
    ContinuousOn (bvpEigenFun lam i) (Icc 0 Real.pi) :=
  (continuous_bvpEigenFun lam i).continuousOn

/-- Canonical Hilbert-space eigenfunction candidate $\mathbf{y}_\lambda \in \mathbb{H}$. -/
@[expose] def bvpEigenVec (lam : ℂ) : DiracHilbert :=
  ofContinuousOn (bvpEigenFun lam) (continuousOn_bvpEigenFun lam)

/-- Every `bvpEigenVec lam` is nonzero in $\mathbb{H}$ since $y_{\lambda,1}(0) = 1 \ne 0$. -/
theorem bvpEigenVec_ne_zero (lam : ℂ) : bvpEigenVec lam ≠ 0 := by
  intro h0
  have hpt := (ofContinuousOn_eq_zero_iff (continuousOn_bvpEigenFun lam)).mp h0 0 0
    (left_mem_Icc.mpr Real.pi_pos.le)
  simp [bvpEigenFun] at hpt

private lemma hasDerivAt_exp_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t)) (c * Complex.exp (c * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
  refine ((Complex.hasDerivAt_exp (c * (x : ℂ))).comp x h1).congr_deriv ?_
  change Complex.exp (c * (x : ℂ)) * c = c * Complex.exp (c * (x : ℂ)); ring

private lemma hasDerivAt_bvpEigenFun_one (lam : ℂ) (hlam : lam ≠ 0) (x : ℝ) :
    HasDerivAt (bvpEigenFun lam 1) (Complex.cos (lam * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ lam * (t : ℂ)) lam x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul lam
  refine (((Complex.hasDerivAt_sin (lam * (x : ℂ))).comp x h1).div_const lam).congr_deriv ?_
  change Complex.cos (lam * (x : ℂ)) * lam / lam = Complex.cos (lam * (x : ℂ)); field_simp [hlam]

/-- For every $\lambda \ne 0$, `bvpEigenFun lam` is an AC solution of `(1)` with $P = 0, Q = -i$. -/
theorem bvpEigenFun_isDiracACSolution {lam : ℂ} (hlam : lam ≠ 0) :
    IsDiracACSolution bvpPotP bvpPotQ lam (bvpEigenFun lam) := by
  refine isDiracACSolution_of_hasDerivAt (P := bvpPotP) (Q := bvpPotQ) (lam := lam)
    (integrableOn_const (by simp)) (integrableOn_const (by simp))
    (continuousOn_bvpEigenFun lam) (fun x _ ↦ ?_) (fun x _ ↦ ?_)
  · refine (hasDerivAt_exp_mul (Complex.I * lam) x).congr_deriv ?_
    simp only [bvpPotP_apply, bvpEigenFun_zero_apply]; ring
  · refine (hasDerivAt_bvpEigenFun_one lam hlam x).congr_deriv ?_
    simp only [bvpPotQ_apply, bvpEigenFun_zero_apply, bvpEigenFun_one_apply]
    rw [cos_eq_add_exp, sin_eq_sub_exp]; field_simp [hlam]; ring_nf; simp; ring

private def bvpFundSol2 (lam : ℂ) : Fin 2 → ℝ → ℂ
  | 0, _ => 0
  | 1, x => Complex.exp (-Complex.I * lam * x)

private lemma bvpFundSol2_isDiracACSolution (lam : ℂ) :
    IsDiracACSolution bvpPotP bvpPotQ lam (bvpFundSol2 lam) := by
  refine isDiracACSolution_of_hasDerivAt (P := bvpPotP) (Q := bvpPotQ) (lam := lam)
    (integrableOn_const (by simp)) (integrableOn_const (by simp))
    (fun i ↦ by fin_cases i <;> (unfold bvpFundSol2; fun_prop))
    (fun x _ ↦ ?_) (fun x _ ↦ ?_)
  · refine (hasDerivAt_const x (0 : ℂ)).congr_deriv ?_; simp [bvpFundSol2]
  · refine (hasDerivAt_exp_mul (-Complex.I * lam) x).congr_deriv ?_; simp [bvpFundSol2]

private def bvpZeroFundSol1 : Fin 2 → ℝ → ℂ
  | 0, _ => 1
  | 1, x => (x : ℂ)

private lemma bvpZeroFundSol1_isDiracACSolution :
    IsDiracACSolution bvpPotP bvpPotQ 0 bvpZeroFundSol1 := by
  refine isDiracACSolution_of_hasDerivAt (P := bvpPotP) (Q := bvpPotQ) (lam := 0)
    (integrableOn_const (by simp)) (integrableOn_const (by simp))
    (fun i ↦ by fin_cases i <;> (unfold bvpZeroFundSol1; fun_prop))
    (fun x _ ↦ ?_) (fun x _ ↦ ?_)
  · refine (hasDerivAt_const x (1 : ℂ)).congr_deriv ?_; simp [bvpZeroFundSol1]
  · refine (Complex.ofRealCLM.hasDerivAt (x := x)).congr_deriv ?_
    simp [bvpZeroFundSol1]

/-- Whenever $\lambda \ne 0$ and $\sin(\pi\lambda) = 2\pi\lambda$, `bvpEigenVec lam` is an
eigenfunction of the concrete non-selfadjoint Dirac BVP. -/
theorem bvpEigenVec_isTwoPointBvpEigenfunction {lam : ℂ} (hlam : lam ≠ 0)
    (hdet : bvpCharDet lam = 0) :
    IsTwoPointBvpEigenfunction bvpPotP bvpPotQ bvpBoundaryConds lam (bvpEigenVec lam) := by
  refine (isTwoPointBvpEigenfunction_iff_exists_ac _ _ _ _ _).mpr
    ⟨bvpEigenFun lam, continuousOn_bvpEigenFun lam, bvpEigenFun_isDiracACSolution hlam,
      ?_, ?_, rfl, bvpEigenVec_ne_zero lam⟩
  · simp [bvpBoundaryConds, bvpEigenFun]
  · simp only [boundaryForm2_bvpBoundaryConds, bvpEigenFun_zero_apply, bvpEigenFun_one_apply,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hsin : Complex.sin (lam * Real.pi) = 2 * Real.pi * lam := by
      rw [mul_comm lam (Real.pi : ℂ)]; exact sub_eq_zero.mp hdet
    rw [hsin, mul_div_cancel_right₀ _ hlam, sub_self]

/-- Complete characterization of eigenvalues and eigenfunctions of the concrete non-selfadjoint
Dirac BVP on $(0, \pi)$: $\lambda \in \mathbb{C}$ is an eigenvalue if and only if $\lambda \ne 0$
and $\sin(\pi\lambda) = 2\pi\lambda$, with one-dimensional eigenspace spanned by
`bvpEigenVec lam`. -/
theorem isTwoPointBvpEigenfunction_bvp_iff (lam : ℂ) (y : DiracHilbert) :
    IsTwoPointBvpEigenfunction bvpPotP bvpPotQ bvpBoundaryConds lam y ↔
      lam ≠ 0 ∧ bvpCharDet lam = 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ y = c • bvpEigenVec lam := by
  constructor
  · intro hy
    obtain ⟨u, huc, hu_ac, hb1, hb2, rfl, hy_ne⟩ :=
      (isTwoPointBvpEigenfunction_iff_exists_ac _ _ _ _ _).mp hy
    rw [boundaryForm1_bvpBoundaryConds] at hb1
    rw [boundaryForm2_bvpBoundaryConds] at hb2
    by_cases hlam : lam = 0
    · subst hlam; exfalso
      obtain ⟨c₁, c₂, hcomb⟩ :=
        bvpZeroFundSol1_isDiracACSolution.exists_linear_comb_of_wronskian_ne_zero
          (bvpFundSol2_isDiracACSolution 0) hu_ac (left_mem_Icc.mpr Real.pi_pos.le)
          (by simp [bvpZeroFundSol1, bvpFundSol2])
      have hc2 : c₂ = 0 := by
        have h0 := hcomb 1 0 (left_mem_Icc.mpr Real.pi_pos.le)
        simp [bvpZeroFundSol1, bvpFundSol2, hb1] at h0; exact h0.symm
      have hc1 : c₁ = 0 := by
        have h0' : u 0 0 = c₁ := by
          simpa [bvpZeroFundSol1, bvpFundSol2, hc2] using
            hcomb 0 0 (left_mem_Icc.mpr Real.pi_pos.le)
        have hpi' : u 1 Real.pi = c₁ * Real.pi := by
          simpa [bvpZeroFundSol1, bvpFundSol2, hc2] using
            hcomb 1 Real.pi (right_mem_Icc.mpr Real.pi_pos.le)
        rw [h0', hpi'] at hb2
        have hmul : (Real.pi : ℂ) * c₁ = 0 := by linear_combination hb2
        exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      exact hy_ne ((ofContinuousOn_eq_zero_iff huc).mpr fun i x hx ↦ by
        simp [hcomb i x hx, hc1, hc2])
    · obtain ⟨c₁, c₂, hcomb⟩ :=
        (bvpEigenFun_isDiracACSolution hlam).exists_linear_comb_of_wronskian_ne_zero
          (bvpFundSol2_isDiracACSolution lam) hu_ac (left_mem_Icc.mpr Real.pi_pos.le)
          (by simp [bvpEigenFun, bvpFundSol2])
      have hc2 : c₂ = 0 := by
        have h0 := hcomb 1 0 (left_mem_Icc.mpr Real.pi_pos.le)
        simp [bvpEigenFun, bvpFundSol2, hb1] at h0; exact h0.symm
      have hc1_ne : c₁ ≠ 0 := fun hc1 ↦ hy_ne ((ofContinuousOn_eq_zero_iff huc).mpr fun i x hx ↦ by
        simp [hcomb i x hx, hc1, hc2])
      have h0' : u 0 0 = c₁ := by
        simpa [bvpEigenFun, bvpFundSol2, hc2] using hcomb 0 0 (left_mem_Icc.mpr Real.pi_pos.le)
      have hpi' : u 1 Real.pi = c₁ * (Complex.sin (lam * Real.pi) / lam) := by
        simpa [bvpEigenFun, bvpFundSol2, hc2] using
          hcomb 1 Real.pi (right_mem_Icc.mpr Real.pi_pos.le)
      rw [h0', hpi'] at hb2
      have hfactor : c₁ * (2 * Real.pi - Complex.sin (lam * Real.pi) / lam) = 0 := by
        linear_combination hb2
      have hquot : 2 * Real.pi - Complex.sin (lam * Real.pi) / lam = 0 :=
        (mul_eq_zero.mp hfactor).resolve_left hc1_ne
      have hdet : bvpCharDet lam = 0 := by
        rw [bvpCharDet_def]
        have hsin : Complex.sin (lam * Real.pi) = 2 * Real.pi * lam := by
          rw [← mul_div_cancel_right₀ (Complex.sin (lam * Real.pi)) hlam, sub_eq_zero.mp hquot]
          ring
        rw [mul_comm (Real.pi : ℂ) lam, hsin, sub_self]
      refine ⟨hlam, hdet, c₁, hc1_ne, ?_⟩
      rw [bvpEigenVec, ← ofContinuousOn_smul]
      exact ofContinuousOn_congr huc _ fun i x hx ↦ by simp [hcomb i x hx, hc2]
  · rintro ⟨hlam, hdet, c, hc, rfl⟩
    refine (isTwoPointBvpEigenfunction_iff_exists_ac _ _ _ _ _).mpr
      ⟨fun i x ↦ c * bvpEigenFun lam i x,
        fun i ↦ continuousOn_const.mul (continuousOn_bvpEigenFun lam i),
        ?_, ?_, ?_, (ofContinuousOn_smul c (continuousOn_bvpEigenFun lam)).symm,
        smul_ne_zero hc (bvpEigenVec_ne_zero lam)⟩
    · simpa using (bvpEigenFun_isDiracACSolution hlam).linear_comb c 0
        (bvpEigenFun_isDiracACSolution hlam)
    · simp [bvpBoundaryConds, bvpEigenFun]
    · simp only [boundaryForm2, bvpBoundaryConds, bvpEigenFun_zero_apply, bvpEigenFun_one_apply,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_mul, add_zero]
      have hsin : Complex.sin (lam * Real.pi) = 2 * Real.pi * lam := by
        rw [mul_comm lam (Real.pi : ℂ)]; exact sub_eq_zero.mp hdet
      rw [hsin, mul_div_cancel_right₀ _ hlam]; ring

/-- Simplicity of every root of $\Delta(\lambda) = \sin(\pi\lambda) - 2\pi\lambda$:
$\cos(\pi\lambda) \ne 2$, so $\Delta'(\lambda) = \pi(\cos(\pi\lambda) - 2) \ne 0$. -/
theorem bvp_charDet_root_ne_two_cos {lam : ℂ} (hdet : bvpCharDet lam = 0) :
    Complex.cos (Real.pi * lam) ≠ 2 := by
  intro hcos
  have hpyth := Complex.sin_sq_add_cos_sq (Real.pi * lam)
  rw [sub_eq_zero.mp hdet, hcos] at hpyth
  have hsq : (2 * Real.pi * lam) ^ 2 = -3 := by linear_combination hpyth
  have h3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hI3 : (Complex.I * ((Real.sqrt 3 : ℂ) / 2)) ^ 2 = -3 / 4 := by
    calc (Complex.I * ((Real.sqrt 3 : ℂ) / 2)) ^ 2
        = Complex.I ^ 2 * ((Real.sqrt 3 : ℂ)) ^ 2 / 4 := by ring
      _ = -3 / 4 := by rw [Complex.I_sq, h3]; ring
  have hprod : (Real.pi * lam - Complex.I * (Real.sqrt 3 / 2)) *
      (Real.pi * lam + Complex.I * (Real.sqrt 3 / 2)) = 0 := by
    calc _ = ((2 * Real.pi * lam) ^ 2 + 3) / 4 := by linear_combination -hI3
      _ = 0 := by rw [hsq]; ring
  have hcosh_lt : Real.cosh (Real.sqrt 3 / 2) < 2 := by
    have hs3 : Real.sqrt 3 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hexp1 : Real.exp (Real.sqrt 3 / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    have hexp2 : Real.exp (-(Real.sqrt 3 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := Real.sqrt_nonneg 3; linarith)
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [Real.cosh_eq]; linarith
  have hcast : ((Real.sqrt 3 : ℂ) / 2) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by push_cast; ring
  rcases mul_eq_zero.mp hprod with h1 | h2
  · have hp := sub_eq_zero.mp h1
    rw [hp, hcast, mul_comm Complex.I, Complex.cos_mul_I, ← Complex.ofReal_cosh,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num] at hcos
    exact absurd (Complex.ofReal_inj.mp hcos) hcosh_lt.ne
  · have hp := eq_neg_of_add_eq_zero_left h2
    rw [hp, hcast, Complex.cos_neg, mul_comm Complex.I, Complex.cos_mul_I, ← Complex.ofReal_cosh,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num] at hcos
    exact absurd (Complex.ofReal_inj.mp hcos) hcosh_lt.ne

/-! ### Adjoint BVP, biorthogonal adjoint eigenfunctions, and zero associated functions -/

/-- Formally adjoint two-point boundary conditions $U_1^*(\mathbf{z}) = z_1(\pi) = 0$ and
$U_2^*(\mathbf{z}) = z_1(0) + 2\pi z_2(\pi) = 0$ on $[0, \pi]$. -/
@[expose] def bvpAdjointBoundaryConds : TwoPointBoundaryConds where
  a₁₁ := 0
  a₁₂ := 0
  a₁₃ := 1
  a₁₄ := 0
  a₂₁ := 1
  a₂₂ := 0
  a₂₃ := 0
  a₂₄ := 2 * Real.pi

/-- Unnormalized adjoint eigenfunction candidate
$\tilde{\mathbf{z}}_\lambda(x) = \mathrm{col}(\sin(\bar{\lambda}(\pi - x)) / \bar{\lambda},
-e^{i\bar{\lambda}(\pi - x)})$ for $\lambda \ne 0$. -/
@[expose] def bvpAdjointEigenFunRaw (lam : ℂ) : Fin 2 → ℝ → ℂ
  | 0, x => Complex.sin (star lam * (Real.pi - x)) / star lam
  | 1, x => -Complex.exp (Complex.I * star lam * (Real.pi - x))

@[simp] theorem bvpAdjointEigenFunRaw_zero_apply (lam : ℂ) (x : ℝ) :
    bvpAdjointEigenFunRaw lam 0 x = Complex.sin (star lam * (Real.pi - x)) / star lam := rfl

@[simp] theorem bvpAdjointEigenFunRaw_one_apply (lam : ℂ) (x : ℝ) :
    bvpAdjointEigenFunRaw lam 1 x = -Complex.exp (Complex.I * star lam * (Real.pi - x)) := rfl

/-- Continuity of `bvpAdjointEigenFunRaw lam` on $[0, \pi]$. -/
theorem continuousOn_bvpAdjointEigenFunRaw (lam : ℂ) (i : Fin 2) :
    ContinuousOn (bvpAdjointEigenFunRaw lam i) (Icc 0 Real.pi) := by
  fin_cases i <;> (unfold bvpAdjointEigenFunRaw; fun_prop)

/-- Unnormalized adjoint eigenfunction $\tilde{\mathbf{z}}_\lambda \in \mathbb{H}$. -/
@[expose] def bvpAdjointEigenVecRaw (lam : ℂ) : DiracHilbert :=
  ofContinuousOn (bvpAdjointEigenFunRaw lam) (continuousOn_bvpAdjointEigenFunRaw lam)

theorem bvpAdjointEigenVecRaw_ne_zero (lam : ℂ) : bvpAdjointEigenVecRaw lam ≠ 0 := by
  intro h0
  have hpt := (ofContinuousOn_eq_zero_iff (continuousOn_bvpAdjointEigenFunRaw lam)).mp h0 1
    Real.pi (right_mem_Icc.mpr Real.pi_pos.le)
  simp [bvpAdjointEigenFunRaw] at hpt

private lemma hasDerivAt_bvpAdjointEigenFunRaw_zero (lam : ℂ) (hlam : lam ≠ 0) (x : ℝ) :
    HasDerivAt (bvpAdjointEigenFunRaw lam 0) (-Complex.cos (star lam * (Real.pi - x))) x := by
  have hstar : star lam ≠ 0 := star_ne_zero.mpr hlam
  have h1 : HasDerivAt (fun t : ℝ ↦ star lam * ((Real.pi : ℂ) - t)) (-star lam) x := by
    have hsub : HasDerivAt (fun t : ℝ ↦ (Real.pi : ℂ) - t) (-1) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_sub (Real.pi : ℂ)
    simpa using hsub.const_mul (star lam)
  have h2 := ((Complex.hasDerivAt_sin (star lam * ((Real.pi : ℂ) - x))).comp x h1).div_const
    (star lam)
  refine h2.congr_deriv ?_
  change Complex.cos (star lam * ((Real.pi : ℂ) - x)) * -star lam / star lam =
    -Complex.cos (star lam * ((Real.pi : ℂ) - x))
  field_simp [hstar]

private lemma hasDerivAt_bvpAdjointEigenFunRaw_one (lam : ℂ) (x : ℝ) :
    HasDerivAt (bvpAdjointEigenFunRaw lam 1)
      (Complex.I * star lam * Complex.exp (Complex.I * star lam * (Real.pi - x))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * star lam * ((Real.pi : ℂ) - t))
      (-(Complex.I * star lam)) x := by
    have hsub : HasDerivAt (fun t : ℝ ↦ (Real.pi : ℂ) - t) (-1) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_sub (Real.pi : ℂ)
    simpa using hsub.const_mul (Complex.I * star lam)
  have h2 := ((Complex.hasDerivAt_exp (Complex.I * star lam * ((Real.pi : ℂ) - x))).comp x h1).neg
  refine h2.congr_deriv ?_
  change -(Complex.exp (Complex.I * star lam * ((Real.pi : ℂ) - x)) * -(Complex.I * star lam)) =
    Complex.I * star lam * Complex.exp (Complex.I * star lam * ((Real.pi : ℂ) - x))
  ring

/-- For every nonzero root $\lambda$ of $\Delta(\lambda) = 0$, `bvpAdjointEigenVecRaw lam` is an
eigenfunction of the formally adjoint Dirac BVP at $\bar{\lambda}$. -/
theorem bvpAdjointEigenVecRaw_isTwoPointBvpEigenfunction {lam : ℂ} (hlam : lam ≠ 0)
    (hdet : bvpCharDet lam = 0) :
    IsTwoPointBvpEigenfunction (star ∘ bvpPotQ) (star ∘ bvpPotP) bvpAdjointBoundaryConds
      (star lam) (bvpAdjointEigenVecRaw lam) := by
  have hstar : star lam ≠ 0 := star_ne_zero.mpr hlam
  refine (isTwoPointBvpEigenfunction_iff_exists_ac _ _ _ _ _).mpr
    ⟨bvpAdjointEigenFunRaw lam, continuousOn_bvpAdjointEigenFunRaw lam, ?_, ?_, ?_, rfl,
      bvpAdjointEigenVecRaw_ne_zero lam⟩
  · have hcontQ : Continuous (star ∘ bvpPotQ) := by unfold bvpPotQ; fun_prop
    have hcontP : Continuous (star ∘ bvpPotP) := by unfold bvpPotP; fun_prop
    refine isDiracACSolution_of_hasDerivAt (P := star ∘ bvpPotQ) (Q := star ∘ bvpPotP)
      (lam := star lam)
      (hcontQ.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hcontP.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (continuousOn_bvpAdjointEigenFunRaw lam) (fun x _ ↦ ?_) (fun x _ ↦ ?_)
    · refine (hasDerivAt_bvpAdjointEigenFunRaw_zero lam hlam x).congr_deriv ?_
      have hQstar : (star ∘ bvpPotQ) x = Complex.I := by
        simp [bvpPotQ, Complex.conj_I]
      rw [hQstar]
      simp only [bvpAdjointEigenFunRaw_zero_apply, bvpAdjointEigenFunRaw_one_apply]
      rw [cos_eq_add_exp, sin_eq_sub_exp]
      field_simp [hstar]
      ring_nf
      simp
      ring
    · refine (hasDerivAt_bvpAdjointEigenFunRaw_one lam x).congr_deriv ?_
      have hPstar : (star ∘ bvpPotP) x = 0 := by simp [bvpPotP]
      rw [hPstar]
      simp only [bvpAdjointEigenFunRaw_one_apply]; ring
  · simp [boundaryForm1, bvpAdjointBoundaryConds, bvpAdjointEigenFunRaw]
  · simp only [boundaryForm2, bvpAdjointBoundaryConds, bvpAdjointEigenFunRaw_zero_apply,
      bvpAdjointEigenFunRaw_one_apply, Complex.ofReal_zero, sub_zero, sub_self, mul_zero,
      Complex.exp_zero, mul_neg, mul_one, zero_mul, add_zero]
    have hsin : Complex.sin (star lam * Real.pi) = 2 * Real.pi * star lam := by
      have hconj := congrArg (starRingEnd ℂ) hdet
      simp only [bvpCharDet, map_sub, map_mul, map_zero, map_ofNat, Complex.conj_ofReal,
        ← Complex.sin_conj, ← Complex.star_def] at hconj
      rw [mul_comm (star lam) (Real.pi : ℂ)]
      exact sub_eq_zero.mp hconj
    rw [hsin, mul_div_cancel_right₀ _ hstar]
    ring

private lemma sin_star_eq_of_bvpCharDet_eq_zero {lam : ℂ} (hdet : bvpCharDet lam = 0) :
    Complex.sin (star lam * Real.pi) = 2 * Real.pi * star lam := by
  have hconj := congrArg (starRingEnd ℂ) hdet
  simp only [bvpCharDet, map_sub, map_mul, map_zero, map_ofNat, Complex.conj_ofReal,
    ← Complex.sin_conj, ← Complex.star_def] at hconj
  rw [mul_comm (star lam) (Real.pi : ℂ)]
  exact sub_eq_zero.mp hconj

private lemma traceZero_bvpEigenVec {P Q : ℝ → ℂ} {lam : ℂ}
    (hy : bvpEigenVec lam ∈ (diracMaximalOp P Q).domain) (i : Fin 2) :
    traceZero (memW11_of_mem_diracMaximalOp_domain hy i) = bvpEigenFun lam i 0 :=
  traceZero_eq_of_continuousOn _ (continuousOn_bvpEigenFun lam i)
    (coeFn_ofContinuousOn (bvpEigenFun lam) (continuousOn_bvpEigenFun lam) i)

private lemma tracePi_bvpEigenVec {P Q : ℝ → ℂ} {lam : ℂ}
    (hy : bvpEigenVec lam ∈ (diracMaximalOp P Q).domain) (i : Fin 2) :
    tracePi (memW11_of_mem_diracMaximalOp_domain hy i) = bvpEigenFun lam i Real.pi :=
  tracePi_eq_of_continuousOn _ (continuousOn_bvpEigenFun lam i)
    (coeFn_ofContinuousOn (bvpEigenFun lam) (continuousOn_bvpEigenFun lam) i)

private lemma traceZero_bvpAdjointEigenVecRaw {P Q : ℝ → ℂ} {lam : ℂ}
    (hz : bvpAdjointEigenVecRaw lam ∈ (diracMaximalOp P Q).domain) (i : Fin 2) :
    traceZero (memW11_of_mem_diracMaximalOp_domain hz i) = bvpAdjointEigenFunRaw lam i 0 :=
  traceZero_eq_of_continuousOn _ (continuousOn_bvpAdjointEigenFunRaw lam i)
    (coeFn_ofContinuousOn (bvpAdjointEigenFunRaw lam) (continuousOn_bvpAdjointEigenFunRaw lam) i)

private lemma tracePi_bvpAdjointEigenVecRaw {P Q : ℝ → ℂ} {lam : ℂ}
    (hz : bvpAdjointEigenVecRaw lam ∈ (diracMaximalOp P Q).domain) (i : Fin 2) :
    tracePi (memW11_of_mem_diracMaximalOp_domain hz i) = bvpAdjointEigenFunRaw lam i Real.pi :=
  tracePi_eq_of_continuousOn _ (continuousOn_bvpAdjointEigenFunRaw lam i)
    (coeFn_ofContinuousOn (bvpAdjointEigenFunRaw lam) (continuousOn_bvpAdjointEigenFunRaw lam) i)

/-- Off-diagonal biorthogonality $\langle \mathbf{y}_\lambda, \tilde{\mathbf{z}}_\mu \rangle = 0$
for distinct nonzero roots $\lambda \ne \mu$ of $\Delta(\lambda) = 0$, derived from Lagrange's
identity. -/
theorem diracInner_bvpEigenVec_bvpAdjointEigenVecRaw_of_ne {lam mu : ℂ}
    (hlam : lam ≠ 0) (hdet_lam : bvpCharDet lam = 0)
    (hmu : mu ≠ 0) (hdet_mu : bvpCharDet mu = 0) (hne : lam ≠ mu) :
    diracInner (bvpEigenVec lam) (bvpAdjointEigenVecRaw mu) = 0 := by
  obtain ⟨hy_dom, hLy⟩ := (bvpEigenVec_isTwoPointBvpEigenfunction hlam hdet_lam).isEigenfunction.2
  obtain ⟨hz_dom, hLz⟩ :=
    (bvpAdjointEigenVecRaw_isTwoPointBvpEigenfunction hmu hdet_mu).isEigenfunction.2
  have hlag := dirac_lagrange_identity (P := bvpPotP) (Q := bvpPotQ) hy_dom hz_dom
  dsimp only at hlag
  rw [hLy, hLz, diracInner_smul_left, diracInner_smul_right, star_star,
    tracePi_bvpEigenVec hy_dom 0, tracePi_bvpEigenVec hy_dom 1,
    traceZero_bvpEigenVec hy_dom 0, traceZero_bvpEigenVec hy_dom 1,
    tracePi_bvpAdjointEigenVecRaw hz_dom 0, tracePi_bvpAdjointEigenVecRaw hz_dom 1,
    traceZero_bvpAdjointEigenVecRaw hz_dom 0, traceZero_bvpAdjointEigenVecRaw hz_dom 1] at hlag
  have hsin_lam : Complex.sin (lam * Real.pi) = 2 * Real.pi * lam := by
    rw [mul_comm lam (Real.pi : ℂ)]; exact sub_eq_zero.mp hdet_lam
  have hstar_mu : star mu ≠ 0 := star_ne_zero.mpr hmu
  simp only [bvpEigenFun_zero_apply, bvpEigenFun_one_apply,
    bvpAdjointEigenFunRaw_zero_apply, bvpAdjointEigenFunRaw_one_apply,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.sin_zero, zero_div,
    sub_self, sub_zero, hsin_lam, sin_star_eq_of_bvpCharDet_eq_zero hdet_mu,
    mul_div_cancel_right₀ _ hlam, mul_div_cancel_right₀ _ hstar_mu] at hlag
  have hprod : (lam - mu) * diracInner (bvpEigenVec lam) (bvpAdjointEigenVecRaw mu) = 0 := by
    calc (lam - mu) * diracInner (bvpEigenVec lam) (bvpAdjointEigenVecRaw mu)
        = lam * diracInner (bvpEigenVec lam) (bvpAdjointEigenVecRaw mu) -
            mu * diracInner (bvpEigenVec lam) (bvpAdjointEigenVecRaw mu) := by ring
      _ = 0 := by rw [hlag]; simp [Complex.conj_ofReal]
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne)

/-- Exact diagonal pairing $\langle \mathbf{y}_\lambda, \tilde{\mathbf{z}}_\lambda \rangle =
\frac{i\pi(2 - \cos(\pi\lambda))}{\lambda} \ne 0$ at any nonzero root $\lambda$ of
$\Delta(\lambda) = 0$. -/
theorem diracInner_bvpEigenVec_bvpAdjointEigenVecRaw_self {lam : ℂ} (hlam : lam ≠ 0)
    (hdet : bvpCharDet lam = 0) :
    diracInner (bvpEigenVec lam) (bvpAdjointEigenVecRaw lam) =
      Complex.I * Real.pi * (2 - Complex.cos (Real.pi * lam)) / lam ∧
      diracInner (bvpEigenVec lam) (bvpAdjointEigenVecRaw lam) ≠ 0 := by
  rw [bvpEigenVec, bvpAdjointEigenVecRaw, diracInner_ofContinuousOn]
  have hid : ∀ x : ℝ,
      bvpEigenFun lam 0 x * star (bvpAdjointEigenFunRaw lam 0 x) +
        bvpEigenFun lam 1 x * star (bvpAdjointEigenFunRaw lam 1 x) =
      (Complex.cos (Real.pi * lam) - Complex.exp (Complex.I * lam * (2 * (x : ℂ) - Real.pi))) /
        (Complex.I * lam) := by
    intro x
    simp only [bvpEigenFun_zero_apply, bvpEigenFun_one_apply,
      bvpAdjointEigenFunRaw_zero_apply, bvpAdjointEigenFunRaw_one_apply,
      star_div₀, star_neg, Complex.star_def, ← Complex.sin_conj, ← Complex.exp_conj,
      map_mul, map_sub, starRingEnd_self_apply, Complex.conj_ofReal, Complex.conj_I]
    rw [sin_eq_sub_exp, sin_eq_sub_exp, cos_eq_add_exp,
      show Complex.I * (lam * ((Real.pi : ℂ) - x)) =
          Complex.I * lam * ((Real.pi : ℂ) - x) by ring,
      show -Complex.I * (lam * ((Real.pi : ℂ) - x)) =
          -(Complex.I * lam * ((Real.pi : ℂ) - x)) by ring,
      show Complex.I * (lam * (x : ℂ)) = Complex.I * lam * (x : ℂ) by ring,
      show -Complex.I * (lam * (x : ℂ)) = -(Complex.I * lam * (x : ℂ)) by ring]
    have h1 : Complex.exp (Complex.I * lam * (x : ℂ)) *
        (Complex.exp (Complex.I * lam * ((Real.pi : ℂ) - x)) -
          Complex.exp (-(Complex.I * lam * ((Real.pi : ℂ) - x)))) =
        Complex.exp (Complex.I * lam * (Real.pi : ℂ)) -
          Complex.exp (Complex.I * lam * (2 * (x : ℂ) - Real.pi)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]; congr 2 <;> ring
    have h2 : (Complex.exp (Complex.I * lam * (x : ℂ)) -
          Complex.exp (-(Complex.I * lam * (x : ℂ)))) *
        Complex.exp (-(Complex.I * lam * ((Real.pi : ℂ) - x))) =
        Complex.exp (Complex.I * lam * (2 * (x : ℂ) - Real.pi)) -
          Complex.exp (-(Complex.I * lam * (Real.pi : ℂ))) := by
      rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]; congr 2 <;> ring
    field_simp [hlam, Complex.I_ne_zero]
    rw [h1, mul_comm (Complex.exp (-(Complex.I * lam * ((Real.pi : ℂ) - x)))), h2]; ring_nf
  simp_rw [hid]
  have h2Ilam : 2 * Complex.I * lam ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hlam
  have hprim : ∀ x ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt
        (fun t : ℝ ↦ (Complex.cos (Real.pi * lam) * (t : ℂ) -
          Complex.exp (Complex.I * lam * (2 * (t : ℂ) - Real.pi)) / (2 * Complex.I * lam)) /
          (Complex.I * lam))
        ((Complex.cos (Real.pi * lam) -
          Complex.exp (Complex.I * lam * (2 * (x : ℂ) - Real.pi))) / (Complex.I * lam)) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.cos (Real.pi * lam) * (t : ℂ))
        (Complex.cos (Real.pi * lam)) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.cos (Real.pi * lam))
    have hexp_arg : HasDerivAt (fun t : ℝ ↦ Complex.I * lam * (2 * (t : ℂ) - Real.pi))
        (2 * Complex.I * lam) x := by
      have h2t : HasDerivAt (fun t : ℝ ↦ 2 * (t : ℂ) - Real.pi) 2 x := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul 2).sub_const (Real.pi : ℂ)
      convert h2t.const_mul (Complex.I * lam) using 1; ring
    have hexp := ((Complex.hasDerivAt_exp (Complex.I * lam * (2 * (x : ℂ) - Real.pi))).comp
      x hexp_arg).div_const (2 * Complex.I * lam)
    refine ((hlin.sub hexp).div_const (Complex.I * lam)).congr_deriv ?_
    change (Complex.cos (Real.pi * lam) -
      Complex.exp (Complex.I * lam * (2 * (x : ℂ) - Real.pi)) * (2 * Complex.I * lam) /
        (2 * Complex.I * lam)) / (Complex.I * lam) = _
    rw [mul_div_cancel_right₀ _ h2Ilam]
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ (Complex.cos (Real.pi * lam) -
        Complex.exp (Complex.I * lam * (2 * (x : ℂ) - Real.pi))) / (Complex.I * lam))
      volume 0 Real.pi :=
    (by fun_prop : Continuous fun x : ℝ ↦ (Complex.cos (Real.pi * lam) -
      Complex.exp (Complex.I * lam * (2 * (x : ℂ) - Real.pi))) /
        (Complex.I * lam)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint]
  have hexp_diff :
      Complex.exp (Complex.I * lam * (2 * (Real.pi : ℂ) - Real.pi)) -
        Complex.exp (Complex.I * lam * (2 * ((0 : ℝ) : ℂ) - Real.pi)) =
      2 * Complex.I * Complex.sin (Real.pi * lam) := by
    rw [sin_eq_sub_exp,
      show Complex.I * lam * (2 * (Real.pi : ℂ) - Real.pi) = Complex.I * ((Real.pi : ℂ) * lam) by
        ring,
      show Complex.I * lam * (2 * ((0 : ℝ) : ℂ) - Real.pi) = -Complex.I * ((Real.pi : ℂ) * lam) by
        simp; ring]
    field_simp [Complex.I_ne_zero]
  have heval :
      (Complex.cos (Real.pi * lam) * (Real.pi : ℂ) -
        Complex.exp (Complex.I * lam * (2 * (Real.pi : ℂ) - Real.pi)) / (2 * Complex.I * lam)) /
        (Complex.I * lam) -
      (Complex.cos (Real.pi * lam) * ((0 : ℝ) : ℂ) -
        Complex.exp (Complex.I * lam * (2 * ((0 : ℝ) : ℂ) - Real.pi)) / (2 * Complex.I * lam)) /
        (Complex.I * lam) =
      Complex.I * Real.pi * (2 - Complex.cos (Real.pi * lam)) / lam := by
    have hsub_div :
        Complex.exp (Complex.I * lam * (2 * (Real.pi : ℂ) - Real.pi)) / (2 * Complex.I * lam) -
        Complex.exp (Complex.I * lam * (2 * ((0 : ℝ) : ℂ) - Real.pi)) / (2 * Complex.I * lam) =
        2 * Real.pi := by
      rw [← sub_div, hexp_diff, sub_eq_zero.mp hdet]; field_simp [hlam, Complex.I_ne_zero]
    rw [← sub_div]
    have hnum :
        (Complex.cos (Real.pi * lam) * (Real.pi : ℂ) -
          Complex.exp (Complex.I * lam * (2 * (Real.pi : ℂ) - Real.pi)) / (2 * Complex.I * lam)) -
        (Complex.cos (Real.pi * lam) * ((0 : ℝ) : ℂ) -
          Complex.exp (Complex.I * lam * (2 * ((0 : ℝ) : ℂ) - Real.pi)) / (2 * Complex.I * lam)) =
        (Real.pi : ℂ) * (Complex.cos (Real.pi * lam) - 2) := by
      rw [show (2 : ℂ) * ((0 : ℝ) : ℂ) - (Real.pi : ℂ) = -(Real.pi : ℂ) by simp] at hsub_div ⊢
      simp only [Complex.ofReal_zero, mul_zero, zero_sub]; linear_combination -hsub_div
    rw [hnum]; field_simp [hlam, Complex.I_ne_zero]; simp [Complex.I_sq]
  refine ⟨heval, ?_⟩
  rw [heval]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    (sub_ne_zero.mpr (bvp_charDet_root_ne_two_cos hdet).symm)) hlam

/-- The concrete non-selfadjoint Dirac BVP has **zero** associated functions for every
$\lambda \in \mathbb{C}$. -/
theorem not_isTwoPointBvpAssociatedFunction_bvp (lam : ℂ) (w : DiracHilbert) :
    ¬ IsTwoPointBvpAssociatedFunction bvpPotP bvpPotQ bvpBoundaryConds lam w := by
  rintro ⟨l, hl1, chain, rfl, h0, hstep⟩
  obtain ⟨hlam, hdet, c, hc, hchain0⟩ := (isTwoPointBvpEigenfunction_bvp_iff lam (chain 0)).mp h0
  obtain ⟨hdom1, hL1, hb1_1, hb2_1⟩ := hstep 0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hl1)
  obtain ⟨hz_dom, hLz⟩ :=
    (bvpAdjointEigenVecRaw_isTwoPointBvpEigenfunction hlam hdet).isEigenfunction.2
  have hlag := dirac_lagrange_identity (P := bvpPotP) (Q := bvpPotQ) hdom1 hz_dom
  dsimp only at hlag
  rw [hL1, hLz, diracInner_add_left, diracInner_smul_left, diracInner_smul_right, star_star,
    tracePi_bvpAdjointEigenVecRaw hz_dom 0, tracePi_bvpAdjointEigenVecRaw hz_dom 1,
    traceZero_bvpAdjointEigenVecRaw hz_dom 0, traceZero_bvpAdjointEigenVecRaw hz_dom 1] at hlag
  simp only [bvpAdjointEigenFunRaw_zero_apply, bvpAdjointEigenFunRaw_one_apply,
    Complex.ofReal_zero, sub_self, sub_zero, mul_zero, Complex.sin_zero, zero_div,
    Complex.exp_zero, sin_star_eq_of_bvpCharDet_eq_zero hdet,
    mul_div_cancel_right₀ _ (star_ne_zero.mpr hlam)] at hlag
  rw [domainBoundaryForm1_def, bvpBoundaryConds] at hb1_1
  rw [domainBoundaryForm2_def, bvpBoundaryConds] at hb2_1
  simp only [zero_mul, one_mul, zero_add, add_zero] at hb1_1 hb2_1
  have hrhs_zero :
      (-Complex.I * tracePi (memW11_of_mem_diracMaximalOp_domain hdom1 0) * star (0 : ℂ) +
        Complex.I * tracePi (memW11_of_mem_diracMaximalOp_domain hdom1 1) * star (-1 : ℂ)) -
      (-Complex.I * traceZero (memW11_of_mem_diracMaximalOp_domain hdom1 0) *
          star ((2 : ℂ) * (Real.pi : ℂ)) +
        Complex.I * traceZero (memW11_of_mem_diracMaximalOp_domain hdom1 1) *
          star (-Complex.exp (Complex.I * star lam * Real.pi))) = 0 := by
    rw [hb1_1, show tracePi (memW11_of_mem_diracMaximalOp_domain hdom1 1) =
      2 * Real.pi * traceZero (memW11_of_mem_diracMaximalOp_domain hdom1 0) by
        linear_combination -hb2_1]
    simp; ring
  rw [hrhs_zero] at hlag
  have hinner0 : diracInner (chain 0) (bvpAdjointEigenVecRaw lam) = 0 := by linear_combination hlag
  rw [hchain0, diracInner_smul_left] at hinner0
  exact (diracInner_bvpEigenVec_bvpAdjointEigenVecRaw_self hlam hdet).2
    ((mul_eq_zero.mp hinner0).resolve_left hc)

/-! ### Asymptotic roots, eigenvalue enumeration, and normalized biorthogonal systems -/

private def asympRe (k : ℕ) : ℝ :=
  2 * ((k + 200 : ℕ) : ℝ) + 1 / 2

private def asympIm (k : ℕ) : ℝ :=
  Real.log (4 * Real.pi * asympRe k) / Real.pi

private def asympCenter (k : ℕ) : ℂ :=
  (asympRe k : ℂ) + (asympIm k : ℂ) * Complex.I

private lemma asymp_bounds (k : ℕ) :
    400 ≤ asympRe k ∧ 0 < asympIm k ∧ asympIm k / asympRe k ≤ 1 / 7 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  have hk : (200 : ℝ) ≤ ((k + 200 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 200 k
  have hR : 400 ≤ asympRe k := by unfold asympRe; linarith
  have hpos : 0 < 4 * Real.pi * asympRe k := by positivity
  have him_pos : 0 < asympIm k := div_pos (Real.log_pos (by nlinarith)) Real.pi_pos
  have hlog_sq : Real.log (4 * Real.pi * asympRe k) =
      2 * Real.log (Real.sqrt (4 * Real.pi * asympRe k)) := by
    linarith [Real.log_sqrt hpos.le]
  have hlog_le : Real.log (4 * Real.pi * asympRe k) ≤ 2 * Real.sqrt (4 * Real.pi * asympRe k) := by
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos)]
  have hsqrt_le : Real.sqrt (4 * Real.pi * asympRe k) ≤ 4 * Real.sqrt (asympRe k) := by
    calc Real.sqrt (4 * Real.pi * asympRe k)
        ≤ Real.sqrt (16 * asympRe k) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 4 * Real.sqrt (asympRe k) := by
        rw [show (16 : ℝ) * asympRe k = 4 ^ 2 * asympRe k by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hsqrtR : (20 : ℝ) ≤ Real.sqrt (asympRe k) := by
    rw [show (20 : ℝ) = Real.sqrt (20 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have him_le : asympIm k ≤ 8 * Real.sqrt (asympRe k) / 3 := by
    unfold asympIm; rw [div_le_div_iff₀ Real.pi_pos (by norm_num : (0 : ℝ) < 3)]; nlinarith
  have hsq : Real.sqrt (asympRe k) * Real.sqrt (asympRe k) = asympRe k :=
    Real.mul_self_sqrt (by linarith)
  refine ⟨hR, him_pos, ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 7)]
  nlinarith

private def asympStepInner (k : ℕ) (δ : ℂ) : ℂ :=
  Complex.I * ((asympIm k : ℂ) / (asympRe k : ℂ)) + δ / (asympRe k : ℂ) -
    Complex.exp (Complex.I * Real.pi * (asympCenter k + δ)) /
      (4 * Real.pi * Complex.I * (asympRe k : ℂ))

private def asympStep (k : ℕ) (δ : ℂ) : ℂ :=
  (Complex.I / Real.pi) * Complex.log (1 + asympStepInner k δ)

private lemma norm_exp_asymp_le (k : ℕ) {δ : ℂ} (hδ : δ ∈ Metric.closedBall (0 : ℂ) (1 / 4)) :
    ‖Complex.exp (Complex.I * Real.pi * (asympCenter k + δ))‖ ≤ 3 := by
  rw [mem_closedBall_zero_iff] at hδ
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  have hre : (Complex.I * Real.pi * (asympCenter k + δ)).re ≤ 1 := by
    have hre' : (Complex.I * Real.pi * (asympCenter k + δ)).re =
        -Real.pi * (asympIm k + δ.im) := by simp [asympCenter]
    have him_ge : -(1 / 4 : ℝ) ≤ δ.im := by linarith [(abs_le.mp (Complex.abs_im_le_norm δ)).1]
    have him_k := (asymp_bounds k).2.1.le
    rw [hre']; nlinarith [Real.pi_pos]
  rw [Complex.norm_exp]
  exact (Real.exp_le_exp.mpr hre).trans (le_trans Real.exp_one_lt_d9.le (by norm_num))

private lemma norm_asympDenom_ge (k : ℕ) :
    (4800 : ℝ) ≤ ‖4 * Real.pi * Complex.I * (asympRe k : ℂ)‖ := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hR := (asymp_bounds k).1
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (by linarith)]
  nlinarith

private lemma norm_asympStepInner_le (k : ℕ) {δ : ℂ} (hδ : δ ∈ Metric.closedBall (0 : ℂ) (1 / 4)) :
    ‖asympStepInner k δ‖ ≤ 1 / 6 := by
  obtain ⟨hR, him_pos, hdiv⟩ := asymp_bounds k
  have hδ' : ‖δ‖ ≤ 1 / 4 := mem_closedBall_zero_iff.mp hδ
  have h1 : ‖Complex.I * ((asympIm k : ℂ) / (asympRe k : ℂ))‖ ≤ 1 / 7 := by
    rw [norm_mul, Complex.norm_I, one_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg him_pos.le, Real.norm_of_nonneg (by linarith)]
    exact hdiv
  have h2 : ‖δ / (asympRe k : ℂ)‖ ≤ 1 / 1600 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 1600)]
    linarith
  have h3 : ‖Complex.exp (Complex.I * Real.pi * (asympCenter k + δ)) /
      (4 * Real.pi * Complex.I * (asympRe k : ℂ))‖ ≤ 1 / 1600 := by
    rw [norm_div]
    calc _ ≤ 3 / 4800 :=
          div_le_div₀ (by norm_num) (norm_exp_asymp_le k hδ) (by norm_num) (norm_asympDenom_ge k)
      _ = 1 / 1600 := by norm_num
  unfold asympStepInner
  linarith [norm_sub_le (Complex.I * ((asympIm k : ℂ) / (asympRe k : ℂ)) + δ / (asympRe k : ℂ))
      (Complex.exp (Complex.I * Real.pi * (asympCenter k + δ)) /
        (4 * Real.pi * Complex.I * (asympRe k : ℂ))),
    norm_add_le (Complex.I * ((asympIm k : ℂ) / (asympRe k : ℂ))) (δ / (asympRe k : ℂ))]

private lemma one_add_mem_slitPlane_of_norm_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 6) :
    1 + u ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  have hre : -(1 / 6 : ℝ) ≤ u.re := by linarith [(abs_le.mp (Complex.abs_re_le_norm u)).1]
  simp; linarith

private lemma norm_log_one_add_sub_le {u₁ u₂ : ℂ} (hu₁ : ‖u₁‖ ≤ 1 / 6) (hu₂ : ‖u₂‖ ≤ 1 / 6) :
    ‖Complex.log (1 + u₁) - Complex.log (1 + u₂)‖ ≤ (6 / 5) * ‖u₁ - u₂‖ := by
  refine (convex_closedBall (0 : ℂ) (1 / 6)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w : ℂ ↦ Complex.log (1 + w)) (f' := fun u : ℂ ↦ (1 + u)⁻¹)
    (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    (mem_closedBall_zero_iff.mpr hu₂) (mem_closedBall_zero_iff.mpr hu₁)
  · have h1 : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 u := (hasDerivAt_id u).const_add 1
    have hslit := one_add_mem_slitPlane_of_norm_le (mem_closedBall_zero_iff.mp hu)
    exact (((Complex.hasDerivAt_log hslit).comp u h1).congr_deriv (mul_one _)).hasDerivWithinAt
  · rw [mem_closedBall_zero_iff] at hu
    have hre : -(1 / 6 : ℝ) ≤ u.re := by linarith [(abs_le.mp (Complex.abs_re_le_norm u)).1]
    have hnorm_ge : (5 / 6 : ℝ) ≤ ‖1 + u‖ :=
      (by simp; linarith : (5 / 6 : ℝ) ≤ (1 + u).re).trans
        ((le_abs_self _).trans (Complex.abs_re_le_norm (1 + u)))
    rw [norm_inv]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)

private lemma asympStep_mem_closedBall (k : ℕ) {δ : ℂ}
    (hδ : δ ∈ Metric.closedBall (0 : ℂ) (1 / 4)) :
    asympStep k δ ∈ Metric.closedBall (0 : ℂ) (1 / 4) := by
  rw [mem_closedBall_zero_iff]
  have hu := norm_asympStepInner_le k hδ
  have hlog : ‖Complex.log (1 + asympStepInner k δ)‖ ≤ 1 / 5 := by
    have h := norm_log_one_add_sub_le hu (by simp : ‖(0 : ℂ)‖ ≤ 1 / 6)
    simp only [add_zero, Complex.log_one, sub_zero] at h; linarith
  unfold asympStep
  rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc 1 / Real.pi * ‖Complex.log (1 + asympStepInner k δ)‖
      ≤ (1 / 3) * (1 / 5) :=
        mul_le_mul (one_div_le_one_div_of_le (by norm_num) Real.pi_gt_three.le) hlog
          (norm_nonneg _) (by norm_num)
    _ ≤ 1 / 4 := by norm_num

private lemma dist_asympStep_le (k : ℕ) {δ₁ δ₂ : ℂ}
    (hδ₁ : δ₁ ∈ Metric.closedBall (0 : ℂ) (1 / 4))
    (hδ₂ : δ₂ ∈ Metric.closedBall (0 : ℂ) (1 / 4)) :
    dist (asympStep k δ₁) (asympStep k δ₂) ≤ (1 / 500 : ℝ≥0) * dist δ₁ δ₂ := by
  rw [dist_eq_norm, dist_eq_norm]
  have hR := (asymp_bounds k).1
  have hexp_lip :
      ‖Complex.exp (Complex.I * Real.pi * (asympCenter k + δ₁)) -
        Complex.exp (Complex.I * Real.pi * (asympCenter k + δ₂))‖ ≤ 12 * ‖δ₁ - δ₂‖ := by
    refine (convex_closedBall (0 : ℂ) (1 / 4)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun w : ℂ ↦ Complex.exp (Complex.I * Real.pi * (asympCenter k + w)))
      (f' := fun δ : ℂ ↦ Complex.exp (Complex.I * Real.pi * (asympCenter k + δ)) *
        (Complex.I * Real.pi))
      (fun δ _ ↦ ?_) (fun δ hδ ↦ ?_) hδ₂ hδ₁
    · have h1 : HasDerivAt (fun w : ℂ ↦ Complex.I * Real.pi * (asympCenter k + w))
          (Complex.I * Real.pi) δ := by
        simpa using ((hasDerivAt_id δ).const_add (asympCenter k)).const_mul (Complex.I * Real.pi)
      exact ((Complex.hasDerivAt_exp _).comp δ h1).hasDerivWithinAt
    · have hexp3 := norm_exp_asymp_le k hδ; have hpi4 := Real.pi_le_four
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, one_mul]
      nlinarith [norm_nonneg (Complex.exp (Complex.I * Real.pi * (asympCenter k + δ)))]
  have hinner_lip : ‖asympStepInner k δ₁ - asympStepInner k δ₂‖ ≤ (1 / 200) * ‖δ₁ - δ₂‖ := by
    have hdiff : asympStepInner k δ₁ - asympStepInner k δ₂ =
        (δ₁ - δ₂) / (asympRe k : ℂ) -
          (Complex.exp (Complex.I * Real.pi * (asympCenter k + δ₁)) -
            Complex.exp (Complex.I * Real.pi * (asympCenter k + δ₂))) /
            (4 * Real.pi * Complex.I * (asympRe k : ℂ)) := by unfold asympStepInner; ring
    rw [hdiff]
    have ht1 : ‖(δ₁ - δ₂) / (asympRe k : ℂ)‖ ≤ (1 / 400) * ‖δ₁ - δ₂‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith), div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ (by norm_num) (by linarith))
        (norm_nonneg _)
    have ht2 : ‖(Complex.exp (Complex.I * Real.pi * (asympCenter k + δ₁)) -
          Complex.exp (Complex.I * Real.pi * (asympCenter k + δ₂))) /
        (4 * Real.pi * Complex.I * (asympRe k : ℂ))‖ ≤ (12 / 4800) * ‖δ₁ - δ₂‖ := by
      rw [norm_div]
      calc _ ≤ (12 * ‖δ₁ - δ₂‖) / 4800 :=
            div_le_div₀ (by positivity) hexp_lip (by norm_num) (norm_asympDenom_ge k)
        _ = (12 / 4800) * ‖δ₁ - δ₂‖ := by ring
    linarith [norm_sub_le ((δ₁ - δ₂) / (asympRe k : ℂ))
      ((Complex.exp (Complex.I * Real.pi * (asympCenter k + δ₁)) -
        Complex.exp (Complex.I * Real.pi * (asympCenter k + δ₂))) /
        (4 * Real.pi * Complex.I * (asympRe k : ℂ)))]
  unfold asympStep
  rw [← mul_sub, norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hlog := norm_log_one_add_sub_le (norm_asympStepInner_le k hδ₁) (norm_asympStepInner_le k hδ₂)
  calc 1 / Real.pi * ‖Complex.log (1 + asympStepInner k δ₁) -
        Complex.log (1 + asympStepInner k δ₂)‖
      ≤ (1 / 3) * ((6 / 5) * ((1 / 200) * ‖δ₁ - δ₂‖)) :=
        mul_le_mul (one_div_le_one_div_of_le (by norm_num) Real.pi_gt_three.le)
          (hlog.trans (mul_le_mul_of_nonneg_left hinner_lip (by norm_num)))
          (norm_nonneg _) (by norm_num)
    _ = ((1 / 500 : ℝ≥0) : ℝ) * ‖δ₁ - δ₂‖ := by
      simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]; ring

private def asympStepMap (k : ℕ) :
    Metric.closedBall (0 : ℂ) (1 / 4) → Metric.closedBall (0 : ℂ) (1 / 4) :=
  fun δ ↦ ⟨asympStep k δ.1, asympStep_mem_closedBall k δ.2⟩

private lemma contractingWith_asympStepMap (k : ℕ) :
    ContractingWith (1 / 500 : ℝ≥0) (asympStepMap k) := by
  refine ⟨by norm_num, fun δ₁ δ₂ ↦ ?_⟩
  rw [edist_dist, edist_dist]
  exact (ENNReal.ofReal_le_ofReal (dist_asympStep_le k δ₁.2 δ₂.2)).trans_eq (by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal]; rfl)

private instance : Nonempty (Metric.closedBall (0 : ℂ) (1 / 4)) :=
  ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩⟩

private instance : CompleteSpace (Metric.closedBall (0 : ℂ) (1 / 4)) :=
  Metric.isClosed_closedBall.completeSpace_coe

/-- Explicit asymptotic root $\lambda_k^{\mathrm{asymp}} \approx 2(k + 200) + \frac{1}{2} +
\frac{i}{\pi}\log(4\pi(2(k + 200) + \frac{1}{2}))$ of $\sin(\pi\lambda) = 2\pi\lambda$ obtained
as the unique contraction fixed point in $\overline{B}(0, 1/4)$. -/
def bvpAsympRoot (k : ℕ) : ℂ :=
  asympCenter k +
    (ContractingWith.fixedPoint (asympStepMap k) (contractingWith_asympStepMap k)).1

private lemma bvpAsympRoot_props (k : ℕ) :
    bvpCharDet (bvpAsympRoot k) = 0 ∧
      asympRe k - 1 / 4 ≤ (bvpAsympRoot k).re ∧
      (bvpAsympRoot k).re ≤ asympRe k + 1 / 4 ∧
      asympIm k - 1 / 4 ≤ (bvpAsympRoot k).im := by
  set δ := (ContractingWith.fixedPoint (asympStepMap k) (contractingWith_asympStepMap k)).1
  have hδ_mem : δ ∈ Metric.closedBall (0 : ℂ) (1 / 4) :=
    (ContractingWith.fixedPoint (asympStepMap k) (contractingWith_asympStepMap k)).2
  have hδ : ‖δ‖ ≤ 1 / 4 := mem_closedBall_zero_iff.mp hδ_mem
  have hfix : asympStep k δ = δ :=
    congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt (contractingWith_asympStepMap k))
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlog : Complex.log (1 + asympStepInner k δ) = -Complex.I * Real.pi * δ := by
    have hmul := congrArg (fun z : ℂ ↦ -Complex.I * Real.pi * z) hfix
    unfold asympStep at hmul
    calc Complex.log (1 + asympStepInner k δ)
        = -Complex.I * Real.pi *
            ((Complex.I / Real.pi) * Complex.log (1 + asympStepInner k δ)) := by
          field_simp [hpi_ne]; simp [Complex.I_sq]
      _ = -Complex.I * Real.pi * δ := hmul
  have hexp_δ : Complex.exp (-Complex.I * Real.pi * δ) = 1 + asympStepInner k δ := by
    rw [← hlog, Complex.exp_log (Complex.slitPlane_ne_zero
      (one_add_mem_slitPlane_of_norm_le (norm_asympStepInner_le k hδ_mem)))]
  have hexp_center :
      Complex.exp (-Complex.I * Real.pi * asympCenter k) =
        -4 * Real.pi * Complex.I * (asympRe k : ℂ) := by
    have hsplit : -Complex.I * Real.pi * asympCenter k =
        (-(2 * ((k + 200 : ℕ) : ℂ) * Real.pi * Complex.I) - Real.pi / 2 * Complex.I) +
          (Real.log (4 * Real.pi * asympRe k) : ℂ) := by
      unfold asympCenter asympIm asympRe; push_cast; field_simp [hpi_ne]; ring_nf
      simp [Complex.I_sq]
    rw [hsplit, Complex.exp_add, Complex.exp_sub, Complex.exp_neg]
    have h2pi : Complex.exp (2 * ((k + 200 : ℕ) : ℂ) * Real.pi * Complex.I) = 1 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using Complex.exp_nat_mul_two_pi_mul_I (k + 200)
    have hlog_pos : 0 < 4 * Real.pi * asympRe k := by have := (asymp_bounds k).1; positivity
    rw [h2pi, inv_one, Complex.exp_pi_div_two_mul_I, ← Complex.ofReal_exp, Real.exp_log hlog_pos]
    push_cast; field_simp [Complex.I_ne_zero]; simp [Complex.I_sq]
  have hR_ne : (asympRe k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [(asymp_bounds k).1])
  have h4_ne : 4 * (Real.pi : ℂ) * Complex.I * (asympRe k : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi_ne) Complex.I_ne_zero) hR_ne
  have hexp_neg : Complex.exp (-Complex.I * (Real.pi * (asympCenter k + δ))) =
      (-4 * Real.pi * Complex.I * (asympRe k : ℂ)) * (1 + asympStepInner k δ) := by
    have harg : -Complex.I * (Real.pi * (asympCenter k + δ)) =
        -Complex.I * Real.pi * asympCenter k + -Complex.I * Real.pi * δ := by ring
    rw [harg, Complex.exp_add, hexp_center, hexp_δ]
  have hexp_pos : Complex.exp (Complex.I * (Real.pi * (asympCenter k + δ))) =
      Complex.exp (Complex.I * Real.pi * (asympCenter k + δ)) := by congr 1; ring
  have hdet : bvpCharDet (bvpAsympRoot k) = 0 := by
    rw [bvpCharDet_def, bvpAsympRoot, sin_eq_sub_exp, hexp_pos, hexp_neg]
    unfold asympStepInner asympCenter; field_simp [Complex.I_ne_zero, h4_ne]; ring
  have hre_δ := abs_le.mp ((Complex.abs_re_le_norm δ).trans hδ)
  have him_δ := abs_le.mp ((Complex.abs_im_le_norm δ).trans hδ)
  have hre : (bvpAsympRoot k).re = asympRe k + δ.re := by simp [bvpAsympRoot, asympCenter, δ]
  have him : (bvpAsympRoot k).im = asympIm k + δ.im := by simp [bvpAsympRoot, asympCenter, δ]
  exact ⟨hdet, by linarith, by linarith, by linarith⟩

theorem bvpCharDet_bvpAsympRoot (k : ℕ) : bvpCharDet (bvpAsympRoot k) = 0 :=
  (bvpAsympRoot_props k).1

theorem bvpAsympRoot_ne_zero (k : ℕ) : bvpAsympRoot k ≠ 0 := by
  intro h0; have hre := (bvpAsympRoot_props k).2.1; rw [h0, Complex.zero_re] at hre
  linarith [(asymp_bounds k).1]

theorem bvpAsympRoot_injective : Function.Injective bvpAsympRoot := by
  intro k₁ k₂ heq; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := (bvpAsympRoot_props k₁).2.2.1; have h2 := (bvpAsympRoot_props k₂).2.1
    have hk : (k₁ + 1 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hgap : asympRe k₁ + 2 ≤ asympRe k₂ := by unfold asympRe; push_cast; linarith
    rw [heq] at h1; linarith
  · have h1 := (bvpAsympRoot_props k₂).2.2.1; have h2 := (bvpAsympRoot_props k₁).2.1
    have hk : (k₂ + 1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hgap : asympRe k₂ + 2 ≤ asympRe k₁ := by unfold asympRe; push_cast; linarith
    rw [heq] at h2; linarith

/-- The set of all nonzero eigenvalues `{λ ∈ ℂ | λ ≠ 0 ∧ Δ(λ) = 0}` of the concrete BVP. -/
def bvpNonzeroRoots : Set ℂ :=
  {lam : ℂ | lam ≠ 0 ∧ bvpCharDet lam = 0}

theorem bvpNonzeroRoots_infinite : bvpNonzeroRoots.Infinite := by
  refine (Set.infinite_range_of_injective bvpAsympRoot_injective).mono ?_
  rintro _ ⟨k, rfl⟩; exact ⟨bvpAsympRoot_ne_zero k, bvpCharDet_bvpAsympRoot k⟩

theorem bvpNonzeroRoots_countable : bvpNonzeroRoots.Countable := by
  by_contra hunc
  have huniv : bvpNonzeroRoots = ⋃ n : ℕ, bvpNonzeroRoots ∩ Metric.closedBall (0 : ℂ) n := by
    ext z; rw [Set.mem_iUnion]
    refine ⟨fun hz ↦ ⟨⌈‖z‖⌉₊, hz, ?_⟩, fun ⟨_, hz, _⟩ ↦ hz⟩
    rw [Metric.mem_closedBall, dist_zero_right]; exact Nat.le_ceil _
  have hex : ∃ n : ℕ, ¬ (bvpNonzeroRoots ∩ Metric.closedBall (0 : ℂ) n).Countable := by
    by_contra hall; push Not at hall; exact hunc (huniv ▸ Set.countable_iUnion hall)
  obtain ⟨n, hn⟩ := hex
  have hinf : (bvpNonzeroRoots ∩ Metric.closedBall (0 : ℂ) n).Infinite :=
    fun hfin ↦ hn hfin.countable
  obtain ⟨z₀, _, hacc⟩ := hinf.exists_accPt_of_subset_isCompact
    (isCompact_closedBall (0 : ℂ) n) inter_subset_right
  have hana : AnalyticOnNhd ℂ bvpCharDet Set.univ := fun z _ ↦
    (by unfold bvpCharDet; fun_prop : Differentiable ℂ bvpCharDet).analyticAt z
  have hclos : z₀ ∈ closure ({z | bvpCharDet z = 0} \ {z₀}) := by
    rw [mem_closure_iff_nhdsWithin_neBot]
    have hacc' : AccPt z₀ (Filter.principal {z | bvpCharDet z = 0}) :=
      hacc.mono (Filter.principal_mono.mpr fun z hz ↦ hz.1.2)
    simpa [AccPt, ClusterPt, nhdsWithin, Set.sdiff_eq, Filter.inf_principal,
      inf_assoc, inf_comm] using hacc'
  have hhalf :=
    hana.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_univ (mem_univ z₀) hclos
      (mem_univ (1 / 2 : ℂ))
  simp only [bvpCharDet, Pi.zero_apply] at hhalf
  have hsin_half : Complex.sin ((Real.pi : ℂ) * (1 / 2 : ℂ)) = 1 := by
    rw [show (Real.pi : ℂ) * (1 / 2 : ℂ) = (Real.pi : ℂ) / 2 by ring, Complex.sin_pi_div_two]
  rw [hsin_half] at hhalf
  have hreal : (1 : ℝ) - 2 * Real.pi * (1 / 2) = 0 :=
    Complex.ofReal_inj.mp (by push_cast at hhalf ⊢; exact hhalf)
  linarith [Real.pi_gt_three]

/-- Bijection between `ℕ` and the countably infinite set of nonzero eigenvalues of the BVP. -/
def bvpRootEquiv : ℕ ≃ bvpNonzeroRoots := by
  have : Countable bvpNonzeroRoots := bvpNonzeroRoots_countable.to_subtype
  have : Infinite bvpNonzeroRoots := bvpNonzeroRoots_infinite.to_subtype
  let ι := Classical.choose (Countable.exists_injective_nat bvpNonzeroRoots)
  have hι : Function.Injective ι :=
    Classical.choose_spec (Countable.exists_injective_nat bvpNonzeroRoots)
  have hinf : (Set.range ι).Infinite := Set.infinite_range_of_injective hι
  have : Infinite (Set.range ι) := hinf.to_subtype
  exact (Nat.Subtype.orderIsoOfNat (Set.range ι)).toEquiv.trans (Equiv.ofInjective ι hι).symm

/-- Complete enumeration `(λ_n)_{n ∈ ℕ}` of all eigenvalues of the concrete non-selfadjoint
Dirac BVP. -/
def bvpEigenval (n : ℕ) : ℂ :=
  (bvpRootEquiv n).1

theorem bvpEigenval_injective : Function.Injective bvpEigenval :=
  Subtype.val_injective.comp bvpRootEquiv.injective

theorem bvpEigenval_ne_zero (n : ℕ) : bvpEigenval n ≠ 0 :=
  (bvpRootEquiv n).2.1

theorem bvpCharDet_bvpEigenval (n : ℕ) : bvpCharDet (bvpEigenval n) = 0 :=
  (bvpRootEquiv n).2.2

theorem exists_bvpEigenval_eq {lam : ℂ} (hlam : lam ≠ 0) (hdet : bvpCharDet lam = 0) :
    ∃ n : ℕ, bvpEigenval n = lam :=
  ⟨bvpRootEquiv.symm ⟨lam, hlam, hdet⟩,
    congrArg Subtype.val (bvpRootEquiv.apply_symm_apply ⟨lam, hlam, hdet⟩)⟩

theorem bvpEigenval_frequently_im_ge (M : ℝ) :
    ∃ᶠ n in atTop, M ≤ |Complex.im (bvpEigenval n)| := by
  rw [Filter.frequently_atTop]
  intro N
  let K := max N (Nat.ceil (Real.exp (Real.pi * (max M 0 + 1))))
  let emb : ℕ → ℕ := fun k ↦ bvpRootEquiv.symm
    ⟨bvpAsympRoot k, bvpAsympRoot_ne_zero k, bvpCharDet_bvpAsympRoot k⟩
  have hemb_inj : Function.Injective emb := fun k₁ k₂ h ↦ bvpAsympRoot_injective <| by
    have h' := congrArg (fun x ↦ (bvpRootEquiv x).1) h; simpa [emb] using h'
  have hex : ∃ k ∈ Finset.Icc K (K + N), N ≤ emb k := by
    by_contra hall; push Not at hall
    have hsub : Finset.image emb (Finset.Icc K (K + N)) ⊆ Finset.range N := by
      intro x hx; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (hall k hk)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hemb_inj, Nat.card_Icc, Finset.card_range] at hcard
    omega
  obtain ⟨k, hk, hkN⟩ := hex
  refine ⟨emb k, hkN, ?_⟩
  rw [show bvpEigenval (emb k) = bvpAsympRoot k from
    congrArg Subtype.val (bvpRootEquiv.apply_symm_apply _)]
  have hK_le : Real.exp (Real.pi * (max M 0 + 1)) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans ((Nat.cast_le.mpr (le_max_right _ _)).trans
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).1))
  have hR : (k : ℝ) ≤ 4 * Real.pi * asympRe k := by
    have hpi := Real.pi_gt_three; have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    unfold asympRe; push_cast; nlinarith
  have hlog : Real.pi * (max M 0 + 1) ≤ Real.log (4 * Real.pi * asympRe k) := by
    rw [← Real.log_exp (Real.pi * (max M 0 + 1))]
    exact Real.log_le_log (Real.exp_pos _) (hK_le.trans hR)
  have him : max M 0 + 1 ≤ asympIm k := by
    unfold asympIm; rw [le_div_iff₀ Real.pi_pos]; linarith
  have him_ge : M ≤ (bvpAsympRoot k).im := by
    linarith [(bvpAsympRoot_props k).2.2.2, le_max_left M 0]
  exact him_ge.trans (le_abs_self _)

theorem bvpEigenval_limsup_im_eq_top :
    Filter.limsup (fun n ↦ ((|Complex.im (bvpEigenval n)| : ℝ) : EReal)) atTop = ⊤ := by
  rw [Filter.limsup_eq, eq_top_iff, le_sInf_iff]
  intro b hb
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
  rcases eq_top_or_lt_top b with rfl | hlt
  · exact le_rfl
  · exfalso
    have h0 : ((0 : ℝ) : EReal) ≤ b :=
      le_trans (EReal.coe_le_coe_iff.mpr (abs_nonneg _)) (hN N le_rfl)
    have hb_coe : (b.toReal : EReal) = b :=
      EReal.coe_toReal hlt.ne (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) h0)
    obtain ⟨n, hnN, hnM⟩ :=
      (Filter.frequently_atTop.mp (bvpEigenval_frequently_im_ge (b.toReal + 1))) N
    have hle := hN n hnN
    rw [← hb_coe, EReal.coe_le_coe_iff] at hle
    linarith

/-- Enumerated eigenfunctions $\mathbf{y}_n = \mathbf{y}_{\lambda_n}$ of the concrete
non-selfadjoint Dirac BVP. -/
@[expose] def bvpEigenvec (n : ℕ) : DiracHilbert :=
  bvpEigenVec (bvpEigenval n)

theorem bvpEigenvec_def (n : ℕ) : bvpEigenvec n = bvpEigenVec (bvpEigenval n) := rfl

/-- Normalized biorthogonal adjoint eigenfunctions
$\mathbf{z}_n = (\overline{\langle \mathbf{y}_n, \tilde{\mathbf{z}}_n \rangle})^{-1}
\tilde{\mathbf{z}}_n$ of $\mathbb{L}^*$. -/
@[expose] def bvpAdjointEigenvec (n : ℕ) : DiracHilbert :=
  (star (diracInner (bvpEigenvec n) (bvpAdjointEigenVecRaw (bvpEigenval n))))⁻¹ •
    bvpAdjointEigenVecRaw (bvpEigenval n)

theorem bvpAdjointEigenvec_def (n : ℕ) :
    bvpAdjointEigenvec n =
      (star (diracInner (bvpEigenvec n) (bvpAdjointEigenVecRaw (bvpEigenval n))))⁻¹ •
        bvpAdjointEigenVecRaw (bvpEigenval n) := rfl

/-! ### Minimality, biorthogonality, and root-function verification -/

/-- Every enumerated vector `bvpEigenvec n` is an eigenfunction of $\mathbb{L}$ at
`bvpEigenval n`. -/
theorem bvpEigenvec_isEigenfunction (n : ℕ) :
    IsEigenfunction bvpPotP bvpPotQ (bvpEigenval n) (bvpEigenvec n) :=
  (bvpEigenVec_isTwoPointBvpEigenfunction
    (bvpEigenval_ne_zero n) (bvpCharDet_bvpEigenval n)).isEigenfunction

/-- Every enumerated vector `bvpEigenvec n` satisfies the two-point boundary conditions `(31)`. -/
theorem bvpEigenvec_satisfiesBoundaryConds (n : ℕ) :
    SatisfiesTwoPointBoundaryConds bvpPotP bvpPotQ bvpBoundaryConds (bvpEigenvec n) :=
  (bvpEigenVec_isTwoPointBvpEigenfunction
    (bvpEigenval_ne_zero n) (bvpCharDet_bvpEigenval n)).satisfiesBoundaryConds

/-- Every normalized vector `bvpAdjointEigenvec n` is an eigenfunction of $\mathbb{L}^*$ at
$\overline{\lambda_n}$. -/
theorem bvpAdjointEigenvec_isAdjointEigenfunction (n : ℕ) :
    IsAdjointEigenfunction bvpPotP bvpPotQ (bvpEigenval n) (bvpAdjointEigenvec n) := by
  have hraw := (bvpAdjointEigenVecRaw_isTwoPointBvpEigenfunction
    (bvpEigenval_ne_zero n) (bvpCharDet_bvpEigenval n)).isEigenfunction
  let c : ℂ :=
    (star (diracInner (bvpEigenvec n) (bvpAdjointEigenVecRaw (bvpEigenval n))))⁻¹
  have hc : c ≠ 0 :=
    inv_ne_zero (star_ne_zero.mpr
      (diracInner_bvpEigenVec_bvpAdjointEigenVecRaw_self
        (bvpEigenval_ne_zero n) (bvpCharDet_bvpEigenval n)).2)
  obtain ⟨hdom, hL⟩ := hraw.2
  let A := diracFormalAdjointOp bvpPotP bvpPotQ
  have hdom' : bvpAdjointEigenvec n ∈ A.domain := by
    rw [bvpAdjointEigenvec_def]
    exact A.domain.smul_mem c hdom
  refine ⟨by rw [bvpAdjointEigenvec_def]; exact smul_ne_zero hc hraw.1, hdom', ?_⟩
  have hsub : (⟨bvpAdjointEigenvec n, hdom'⟩ : A.domain) =
      c • (⟨bvpAdjointEigenVecRaw (bvpEigenval n), hdom⟩ : A.domain) :=
    Subtype.ext (bvpAdjointEigenvec_def n)
  rw [hsub, A.map_smul, hL, smul_smul, mul_comm c (star (bvpEigenval n)), ← smul_smul,
    ← bvpAdjointEigenvec_def n]

/-- The systems $\{\mathbf{y}_n\}_{n \in \mathbb{N}}$ and $\{\mathbf{z}_n\}_{n \in \mathbb{N}}$
are biorthogonal in $\mathbb{H}$. -/
theorem bvpEigenvec_isBiorthogonal :
    IsBiorthogonalSystem bvpEigenvec bvpAdjointEigenvec := by
  rw [isBiorthogonalSystem_def]
  intro m n
  rw [bvpAdjointEigenvec_def, diracInner_smul_right, star_inv₀, star_star]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    exact inv_mul_cancel₀ (diracInner_bvpEigenVec_bvpAdjointEigenVecRaw_self
      (bvpEigenval_ne_zero m) (bvpCharDet_bvpEigenval m)).2
  · simp only [hmn, ↓reduceIte]
    rw [bvpEigenvec_def m, diracInner_bvpEigenVec_bvpAdjointEigenVecRaw_of_ne
      (bvpEigenval_ne_zero m) (bvpCharDet_bvpEigenval m)
      (bvpEigenval_ne_zero n) (bvpCharDet_bvpEigenval n) (bvpEigenval_injective.ne hmn),
      mul_zero]

/-- The eigenfunction system $\{\mathbf{y}_n\}_{n \in \mathbb{N}}$ is minimal in $\mathbb{H}$. -/
theorem bvpEigenvec_isMinimal : IsMinimalSystem bvpEigenvec :=
  IsMinimalSystem.of_biorthogonal bvpEigenvec_isBiorthogonal

end Papers.arxiv_2506_17102
