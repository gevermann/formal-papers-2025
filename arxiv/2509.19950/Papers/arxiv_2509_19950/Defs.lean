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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.Geometry.Symplectic.StandardCompatible

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
import TauCeti.Geometry.Symplectic.Manifold.Opens
import TauCeti.Geometry.Symplectic.Manifold.Rescale

/-!
# Core Definitions for Darboux Phase Space and Generalized Stäckel Involution

This module sets up the canonical Darboux phase-space model, symplectic forms, generalized
(momentum-dependent) Stäckel matrices and vectors, partial-derivative proportionality, and the
general involution and Hamilton–Jacobi separation theorems under standard Lean axioms.

## Main declarations

* `PhaseSpace`, `qCoord`, `pCoord`, `qBasisVec`, `pBasisVec`, `pderivQ`, `pderivP`: canonical
  Darboux phase space `ℝⁿ × ℝⁿ` with coordinate basis and partial derivatives.
* `stdOmega`, `paperOmega`, `stdOmegaOn`, `paperOmegaOn`: canonical symplectic form
  `∑ dq^i ∧ dp_i`, sign-reversed convention `∑ dp_i ∧ dq^i = -stdOmega`, and restrictions to open
  subsets, together with `poissonBracket_stdOmega_eq_sum`.
* `IsRowSeparated`, `IsConfigRowSeparated`, `IsSeparatedVec`, `stackelHamiltonians`: generalized
  momentum-dependent Stäckel matrices, Stäckel vectors, and Arnold–Kozlov–Neishtadt Hamiltonians.
* `pderivQ_stackelHamiltonians`, `pderivP_stackelHamiltonians`: partial-derivative proportionality
  for generalized momentum-dependent Stäckel systems.
* `poissonBracket_stackelHamiltonians_eq_zero`: mutual involution of generalized Stäckel
  Hamiltonians.
* `hamiltonJacobi_iff_separation`: equivalence between the time-independent Hamilton–Jacobi
  equations and the separated system.

## Source correspondence

* Kubů and Tempesta, *Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation*
  (`arXiv:2509.19950v4`): Section `\ref{sec:3}`, `\ref{eq:SM}`, `\ref{AKN}`, `\ref{eq:5.10}`,
  and `\ref{rmk momentum dep}`.
-/

public section

noncomputable section

open scoped Manifold ContDiff InnerProductSpace Gradient Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2509_19950
/-! ### 1. Canonical Darboux phase space and symplectic forms -/

/-- The canonical `2n`-dimensional Darboux phase space `T*ℝⁿ ≅ ℝⁿ × ℝⁿ` with position coordinates
`q = x.1` and conjugate momenta `p = x.2`. -/
abbrev PhaseSpace (n : ℕ) :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-- The `i`-th configuration coordinate `q^i` on `PhaseSpace n`. -/
def qCoord {n : ℕ} (i : Fin n) (x : PhaseSpace n) : ℝ :=
  x.1 i

/-- The `i`-th momentum coordinate `p_i` on `PhaseSpace n`. -/
def pCoord {n : ℕ} (i : Fin n) (x : PhaseSpace n) : ℝ :=
  x.2 i

/-- Unfolding lemma for `qCoord`. -/
theorem qCoord_def {n : ℕ} (i : Fin n) : qCoord i = fun x : PhaseSpace n ↦ x.1 i := by rfl

/-- Unfolding lemma for `pCoord`. -/
theorem pCoord_def {n : ℕ} (i : Fin n) : pCoord i = fun x : PhaseSpace n ↦ x.2 i := by rfl

/-- Pointwise evaluation of `qCoord`. -/
@[simp]
theorem qCoord_apply {n : ℕ} (i : Fin n) (x : PhaseSpace n) : qCoord i x = x.1 i := by rfl

/-- Pointwise evaluation of `pCoord`. -/
@[simp]
theorem pCoord_apply {n : ℕ} (i : Fin n) (x : PhaseSpace n) : pCoord i x = x.2 i := by rfl

/-- The `i`-th configuration coordinate basis vector `∂/∂q^i` in `PhaseSpace n`. -/
def qBasisVec {n : ℕ} (i : Fin n) : PhaseSpace n :=
  (EuclideanSpace.single i (1 : ℝ), 0)

/-- The `i`-th momentum coordinate basis vector `∂/∂p_i` in `PhaseSpace n`. -/
def pBasisVec {n : ℕ} (i : Fin n) : PhaseSpace n :=
  (0, EuclideanSpace.single i (1 : ℝ))

/-- Unfolding lemma for `qBasisVec`. -/
theorem qBasisVec_def {n : ℕ} (i : Fin n) :
    qBasisVec i = (EuclideanSpace.single i (1 : ℝ), 0) := by rfl

/-- Unfolding lemma for `pBasisVec`. -/
theorem pBasisVec_def {n : ℕ} (i : Fin n) :
    pBasisVec i = (0, EuclideanSpace.single i (1 : ℝ)) := by rfl

/-- First component of `qBasisVec`. -/
@[simp]
theorem qBasisVec_fst {n : ℕ} (i : Fin n) :
    (qBasisVec i).1 = EuclideanSpace.single i (1 : ℝ) := by rfl

/-- Second component of `qBasisVec`. -/
@[simp]
theorem qBasisVec_snd {n : ℕ} (i : Fin n) : (qBasisVec i).2 = 0 := by rfl

/-- First component of `pBasisVec`. -/
@[simp]
theorem pBasisVec_fst {n : ℕ} (i : Fin n) : (pBasisVec i).1 = 0 := by rfl

/-- Second component of `pBasisVec`. -/
@[simp]
theorem pBasisVec_snd {n : ℕ} (i : Fin n) :
    (pBasisVec i).2 = EuclideanSpace.single i (1 : ℝ) := by rfl

/-- Coordinate decomposition of a vector in `PhaseSpace n` in the Darboux basis. -/
theorem phaseSpace_eq_sum_basis {n : ℕ} (v : PhaseSpace n) :
    v = ∑ i : Fin n, (v.1 i • qBasisVec i + v.2 i • pBasisVec i) := by
  ext i <;> simp [qBasisVec_def, pBasisVec_def, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]

/-- Partial derivative `∂F / ∂q^i` of a real-valued function on `PhaseSpace n`. -/
def pderivQ {n : ℕ} (i : Fin n) (F : PhaseSpace n → ℝ) (x : PhaseSpace n) : ℝ :=
  fderiv ℝ F x (qBasisVec i)

/-- Partial derivative `∂F / ∂p_i` of a real-valued function on `PhaseSpace n`. -/
def pderivP {n : ℕ} (i : Fin n) (F : PhaseSpace n → ℝ) (x : PhaseSpace n) : ℝ :=
  fderiv ℝ F x (pBasisVec i)

/-- Unfolding lemma for `pderivQ`. -/
theorem pderivQ_def {n : ℕ} (i : Fin n) (F : PhaseSpace n → ℝ) (x : PhaseSpace n) :
    pderivQ i F x = fderiv ℝ F x (qBasisVec i) := by rfl

/-- Unfolding lemma for `pderivP`. -/
theorem pderivP_def {n : ℕ} (i : Fin n) (F : PhaseSpace n → ℝ) (x : PhaseSpace n) :
    pderivP i F x = fderiv ℝ F x (pBasisVec i) := by rfl

/-- The partial derivative `∂/∂q^i` of a constant function vanishes. -/
@[simp]
theorem pderivQ_const {n : ℕ} (i : Fin n) (c : ℝ) (x : PhaseSpace n) :
    pderivQ i (fun _ ↦ c) x = 0 := by
  simp [pderivQ_def]

/-- The partial derivative `∂/∂p_i` of a constant function vanishes. -/
@[simp]
theorem pderivP_const {n : ℕ} (i : Fin n) (c : ℝ) (x : PhaseSpace n) :
    pderivP i (fun _ ↦ c) x = 0 := by
  simp [pderivP_def]

/-- Additivity of `pderivQ`. -/
theorem pderivQ_add {n : ℕ} (i : Fin n) {F G : PhaseSpace n → ℝ} {x : PhaseSpace n}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    pderivQ i (fun y ↦ F y + G y) x = pderivQ i F x + pderivQ i G x := by
  simp [pderivQ_def, fderiv_fun_add hF hG]

/-- Additivity of `pderivP`. -/
theorem pderivP_add {n : ℕ} (i : Fin n) {F G : PhaseSpace n → ℝ} {x : PhaseSpace n}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    pderivP i (fun y ↦ F y + G y) x = pderivP i F x + pderivP i G x := by
  simp [pderivP_def, fderiv_fun_add hF hG]

/-- Subtractivity of `pderivQ`. -/
theorem pderivQ_sub {n : ℕ} (i : Fin n) {F G : PhaseSpace n → ℝ} {x : PhaseSpace n}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    pderivQ i (fun y ↦ F y - G y) x = pderivQ i F x - pderivQ i G x := by
  simp [pderivQ_def, fderiv_fun_sub hF hG]

/-- Subtractivity of `pderivP`. -/
theorem pderivP_sub {n : ℕ} (i : Fin n) {F G : PhaseSpace n → ℝ} {x : PhaseSpace n}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    pderivP i (fun y ↦ F y - G y) x = pderivP i F x - pderivP i G x := by
  simp [pderivP_def, fderiv_fun_sub hF hG]

/-- Negation rule for `pderivQ`. -/
@[simp]
theorem pderivQ_neg {n : ℕ} (i : Fin n) (F : PhaseSpace n → ℝ) (x : PhaseSpace n) :
    pderivQ i (fun y ↦ -F y) x = -pderivQ i F x := by
  simp [pderivQ_def]

/-- Negation rule for `pderivP`. -/
@[simp]
theorem pderivP_neg {n : ℕ} (i : Fin n) (F : PhaseSpace n → ℝ) (x : PhaseSpace n) :
    pderivP i (fun y ↦ -F y) x = -pderivP i F x := by
  simp [pderivP_def]

/-- Constant scalar multiplication rule for `pderivQ`. -/
theorem pderivQ_const_mul {n : ℕ} (i : Fin n) (c : ℝ) {F : PhaseSpace n → ℝ}
    {x : PhaseSpace n} (hF : DifferentiableAt ℝ F x) :
    pderivQ i (fun y ↦ c * F y) x = c * pderivQ i F x := by
  simp [pderivQ_def, fderiv_const_mul hF]

/-- Constant scalar multiplication rule for `pderivP`. -/
theorem pderivP_const_mul {n : ℕ} (i : Fin n) (c : ℝ) {F : PhaseSpace n → ℝ}
    {x : PhaseSpace n} (hF : DifferentiableAt ℝ F x) :
    pderivP i (fun y ↦ c * F y) x = c * pderivP i F x := by
  simp [pderivP_def, fderiv_const_mul hF]

/-- Product rule for `pderivQ`. -/
theorem pderivQ_mul {n : ℕ} (i : Fin n) {F G : PhaseSpace n → ℝ} {x : PhaseSpace n}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    pderivQ i (fun y ↦ F y * G y) x = pderivQ i F x * G x + F x * pderivQ i G x := by
  simp [pderivQ_def, fderiv_fun_mul hF hG, mul_comm (G x), add_comm]

/-- Product rule for `pderivP`. -/
theorem pderivP_mul {n : ℕ} (i : Fin n) {F G : PhaseSpace n → ℝ} {x : PhaseSpace n}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    pderivP i (fun y ↦ F y * G y) x = pderivP i F x * G x + F x * pderivP i G x := by
  simp [pderivP_def, fderiv_fun_mul hF hG, mul_comm (G x), add_comm]

/-- Finite sum rule for `pderivQ`. -/
theorem pderivQ_sum {n : ℕ} {ι : Type*} (s : Finset ι) (i : Fin n)
    {F : ι → PhaseSpace n → ℝ} {x : PhaseSpace n}
    (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) x) :
    pderivQ i (fun y ↦ ∑ k ∈ s, F k y) x = ∑ k ∈ s, pderivQ i (F k) x := by
  simp [pderivQ_def, fderiv_fun_sum hF]

/-- Finite sum rule for `pderivP`. -/
theorem pderivP_sum {n : ℕ} {ι : Type*} (s : Finset ι) (i : Fin n)
    {F : ι → PhaseSpace n → ℝ} {x : PhaseSpace n}
    (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) x) :
    pderivP i (fun y ↦ ∑ k ∈ s, F k y) x = ∑ k ∈ s, pderivP i (F k) x := by
  simp [pderivP_def, fderiv_fun_sum hF]

private theorem fderiv_apply_eq_zero_of_const_along {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → ℝ} {x v : E} (h : ∀ t : ℝ, F (x + t • v) = F x) :
    fderiv ℝ F x v = 0 := by
  by_cases hF : DifferentiableAt ℝ F x
  · have hline : HasFDerivAt (fun t : ℝ ↦ x + t • v)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight v) (0 : ℝ) :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const v).const_add x
    have hF0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • v) := by
      simpa using hF.hasFDerivAt
    have hcomp : HasFDerivAt (fun t : ℝ ↦ F (x + t • v))
        ((fderiv ℝ F x).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight v)) (0 : ℝ) :=
      hF0.comp (0 : ℝ) hline
    have hconst : HasFDerivAt (fun t : ℝ ↦ F (x + t • v)) (0 : ℝ →L[ℝ] ℝ) (0 : ℝ) := by
      simpa only [h] using hasFDerivAt_const (𝕜 := ℝ) (F x) (0 : ℝ)
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (hcomp.unique hconst)
  · simp [fderiv_zero_of_not_differentiableAt hF]

/-- If `F` is constant along the `q^r`-direction at `x`, then `∂F/∂q^r (x) = 0`. -/
theorem pderivQ_eq_zero_of_const_along {n : ℕ} {r : Fin n} {F : PhaseSpace n → ℝ}
    {x : PhaseSpace n} (h : ∀ t : ℝ, F (x + t • qBasisVec r) = F x) :
    pderivQ r F x = 0 :=
  fderiv_apply_eq_zero_of_const_along h

/-- If `F` is constant along the `p_r`-direction at `x`, then `∂F/∂p_r (x) = 0`. -/
theorem pderivP_eq_zero_of_const_along {n : ℕ} {r : Fin n} {F : PhaseSpace n → ℝ}
    {x : PhaseSpace n} (h : ∀ t : ℝ, F (x + t • pBasisVec r) = F x) :
    pderivP r F x = 0 :=
  fderiv_apply_eq_zero_of_const_along h

/-- The `q^i` coordinate function has `∂q^j / ∂q^i = δ_{ij}`. -/
@[simp]
theorem pderivQ_qCoord {n : ℕ} (i j : Fin n) (x : PhaseSpace n) :
    pderivQ i (qCoord j) x = if j = i then 1 else 0 := by
  let L : PhaseSpace n →L[ℝ] ℝ :=
    (EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ _ _)
  have hL : (qCoord j) = L := rfl
  rw [pderivQ_def, hL, L.fderiv]
  simp [L, qBasisVec_def, PiLp.single_apply]

/-- The `p_j` coordinate function has `∂p_j / ∂q^i = 0`. -/
@[simp]
theorem pderivQ_pCoord {n : ℕ} (i j : Fin n) (x : PhaseSpace n) :
    pderivQ i (pCoord j) x = 0 := by
  let L : PhaseSpace n →L[ℝ] ℝ :=
    (EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ _ _)
  have hL : (pCoord j) = L := rfl
  rw [pderivQ_def, hL, L.fderiv]
  simp [L, qBasisVec_def]

/-- The `q^j` coordinate function has `∂q^j / ∂p_i = 0`. -/
@[simp]
theorem pderivP_qCoord {n : ℕ} (i j : Fin n) (x : PhaseSpace n) :
    pderivP i (qCoord j) x = 0 := by
  let L : PhaseSpace n →L[ℝ] ℝ :=
    (EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ _ _)
  have hL : (qCoord j) = L := rfl
  rw [pderivP_def, hL, L.fderiv]
  simp [L, pBasisVec_def]

/-- The `p_j` coordinate function has `∂p_j / ∂p_i = δ_{ij}`. -/
@[simp]
theorem pderivP_pCoord {n : ℕ} (i j : Fin n) (x : PhaseSpace n) :
    pderivP i (pCoord j) x = if j = i then 1 else 0 := by
  let L : PhaseSpace n →L[ℝ] ℝ :=
    (EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ _ _)
  have hL : (pCoord j) = L := rfl
  rw [pderivP_def, hL, L.fderiv]
  simp [L, pBasisVec_def, PiLp.single_apply]

/-- The `i`-th coordinate of the Euclidean gradient `∇W(q)` equals the directional derivative
`∂W/∂q^i`. -/
theorem gradient_apply_eq_pderiv {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradient W q i = fderiv ℝ W q (EuclideanSpace.single i (1 : ℝ)) := by
  rw [← inner_gradient_left (𝕜 := ℝ) (f := W) (x := q) (y := EuclideanSpace.single i (1 : ℝ)),
    PiLp.inner_apply]
  simp

/-- The standard canonical symplectic two-form `ω₀ = ∑ dq^i ∧ dp_i` on `PhaseSpace n`. -/
def stdOmega (n : ℕ) : TauCeti.SmoothTwoForm 𝓘(ℝ, PhaseSpace n) (PhaseSpace n) :=
  (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth

/-- Unfolding lemma for `stdOmega`. -/
theorem stdOmega_def (n : ℕ) :
    stdOmega n = (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth := by rfl

/-- The paper's sign convention `ω = ∑ dp_i ∧ dq^i = -stdOmega n` on `PhaseSpace n`. -/
def paperOmega (n : ℕ) : TauCeti.SmoothTwoForm 𝓘(ℝ, PhaseSpace n) (PhaseSpace n) :=
  -stdOmega n

/-- Unfolding lemma for `paperOmega`. -/
theorem paperOmega_def (n : ℕ) : paperOmega n = -stdOmega n := by rfl

/-- `stdOmega n` is a symplectic form on `PhaseSpace n`. -/
theorem isSymplectic_stdOmega (n : ℕ) : (stdOmega n).IsSymplectic :=
  TauCeti.SymplecticForm.isSymplectic_constSmooth _

/-- `paperOmega n` is a symplectic form on `PhaseSpace n`. -/
theorem isSymplectic_paperOmega (n : ℕ) : (paperOmega n).IsSymplectic :=
  TauCeti.SmoothTwoForm.isSymplectic_neg_iff.2 (isSymplectic_stdOmega n)

private theorem hasFDerivAt_phaseSpace_coprod {n : ℕ} {F : PhaseSpace n → ℝ}
    {x : PhaseSpace n} (hF : DifferentiableAt ℝ F x) :
    HasFDerivAt F
      ((innerSL ℝ (WithLp.toLp 2 fun i : Fin n ↦ pderivQ i F x)).coprod
        (innerSL ℝ (WithLp.toLp 2 fun i : Fin n ↦ pderivP i F x))) x := by
  convert hF.hasFDerivAt using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  conv_rhs => rw [phaseSpace_eq_sum_basis v]
  rw [map_sum]
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, map_add, map_smul, smul_eq_mul,
    Finset.sum_add_distrib, pderivQ_def, pderivP_def]

/-- Coordinate formula for the canonical Poisson bracket with respect to `stdOmega n`:
`{F, G} = ∑ i, (∂F/∂q^i * ∂G/∂p_i - ∂F/∂p_i * ∂G/∂q^i)`. -/
theorem poissonBracket_stdOmega_eq_sum {n : ℕ} {F G : PhaseSpace n → ℝ} {x : PhaseSpace n}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    (stdOmega n).poissonBracket F G x =
      ∑ i : Fin n, (pderivQ i F x * pderivP i G x - pderivP i F x * pderivQ i G x) := by
  rw [stdOmega_def, TauCeti.SymplecticForm.poissonBracket_constSmooth]
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_phaseSpace_coprod hF)
    (hasFDerivAt_phaseSpace_coprod hG)]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem poissonBracket_neg_form {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (F G : M → ℝ) (x : M) :
    (-σ).poissonBracket F G x = -σ.poissonBracket F G x := by
  rw [(TauCeti.SmoothTwoForm.isNondegenerate_neg_iff.2 hσ).poissonBracket_eq_mvfderiv,
    hσ.poissonBracket_eq_mvfderiv, show (-σ) = (-1 : ℝ) • σ from (neg_one_smul ℝ σ).symm,
    hσ.hamiltonianVectorField_smul (by norm_num), Pi.smul_apply, inv_neg, inv_one, neg_one_smul,
    map_neg]

/-- The Poisson bracket with respect to `paperOmega n = -stdOmega n` is the negative of the
`stdOmega n` Poisson bracket. -/
theorem poissonBracket_paperOmega_eq_neg {n : ℕ} (F G : PhaseSpace n → ℝ) (x : PhaseSpace n) :
    (paperOmega n).poissonBracket F G x = -(stdOmega n).poissonBracket F G x :=
  poissonBracket_neg_form (isSymplectic_stdOmega n).isNondegenerate F G x

/-- Involution `{F, G} = 0` is identical for `paperOmega n` and `stdOmega n`. -/
@[simp]
theorem poissonBracket_paperOmega_eq_zero_iff {n : ℕ} (F G : PhaseSpace n → ℝ)
    (x : PhaseSpace n) :
    (paperOmega n).poissonBracket F G x = 0 ↔ (stdOmega n).poissonBracket F G x = 0 := by
  rw [poissonBracket_paperOmega_eq_neg, neg_eq_zero]

/-- Restriction of the standard symplectic form `stdOmega n` to an open subset
`U ⊆ PhaseSpace n`. -/
def stdOmegaOn {n : ℕ} (U : TopologicalSpace.Opens (PhaseSpace n)) :
    TauCeti.SmoothTwoForm 𝓘(ℝ, PhaseSpace n) U :=
  TauCeti.SmoothForm.mpullback (Subtype.val : U → PhaseSpace n) contMDiff_subtype_val (stdOmega n)

/-- Unfolding lemma for `stdOmegaOn`. -/
theorem stdOmegaOn_def {n : ℕ} (U : TopologicalSpace.Opens (PhaseSpace n)) :
    stdOmegaOn U =
      TauCeti.SmoothForm.mpullback (Subtype.val : U → PhaseSpace n) contMDiff_subtype_val
        (stdOmega n) := by rfl

/-- `stdOmegaOn U` is a symplectic form on every open subset `U ⊆ PhaseSpace n`. -/
theorem isSymplectic_stdOmegaOn {n : ℕ} (U : TopologicalSpace.Opens (PhaseSpace n)) :
    (stdOmegaOn U).IsSymplectic :=
  (isSymplectic_stdOmega n).mpullback_subtype_val U

/-- Restriction of `paperOmega n` to an open subset `U ⊆ PhaseSpace n`. -/
def paperOmegaOn {n : ℕ} (U : TopologicalSpace.Opens (PhaseSpace n)) :
    TauCeti.SmoothTwoForm 𝓘(ℝ, PhaseSpace n) U :=
  -stdOmegaOn U

/-- Unfolding lemma for `paperOmegaOn`. -/
theorem paperOmegaOn_def {n : ℕ} (U : TopologicalSpace.Opens (PhaseSpace n)) :
    paperOmegaOn U = -stdOmegaOn U := by rfl

/-- `paperOmegaOn U` is a symplectic form on every open subset `U ⊆ PhaseSpace n`. -/
theorem isSymplectic_paperOmegaOn {n : ℕ} (U : TopologicalSpace.Opens (PhaseSpace n)) :
    (paperOmegaOn U).IsSymplectic :=
  TauCeti.SmoothTwoForm.isSymplectic_neg_iff.2 (isSymplectic_stdOmegaOn U)

/-- On any open subset `U ⊆ PhaseSpace n`, the Poisson bracket of restricted differentiable
functions agrees with the ambient Poisson bracket for `stdOmega n`. -/
theorem poissonBracket_stdOmegaOn_eq {n : ℕ} (U : TopologicalSpace.Opens (PhaseSpace n))
    {F G : PhaseSpace n → ℝ} {x : U}
    (hF : DifferentiableAt ℝ F x.1) (hG : DifferentiableAt ℝ G x.1) :
    (stdOmegaOn U).poissonBracket (F ∘ Subtype.val) (G ∘ Subtype.val) x =
      (stdOmega n).poissonBracket F G x.1 := by
  have hsurj : Function.Surjective
      (mfderiv 𝓘(ℝ, PhaseSpace n) 𝓘(ℝ, PhaseSpace n) (Subtype.val : U → PhaseSpace n) x) := by
    rw [TauCeti.Manifold.mfderiv_subtype_val]
    exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace n)) x).surjective
  exact (isSymplectic_stdOmegaOn U).isNondegenerate.poissonBracket_comp
    (isSymplectic_stdOmega n).isNondegenerate contMDiff_subtype_val rfl hsurj
    (mdifferentiableAt_iff_differentiableAt.2 hF)
    (mdifferentiableAt_iff_differentiableAt.2 hG)

/-- The Poisson bracket for `paperOmegaOn U` is the negative of the `stdOmegaOn U` bracket. -/
theorem poissonBracket_paperOmegaOn_eq_neg {n : ℕ} (U : TopologicalSpace.Opens (PhaseSpace n))
    (F G : U → ℝ) (x : U) :
    (paperOmegaOn U).poissonBracket F G x = -(stdOmegaOn U).poissonBracket F G x :=
  poissonBracket_neg_form (isSymplectic_stdOmegaOn U).isNondegenerate F G x

/-- Involution on an open subset `U ⊆ PhaseSpace n` is identical for `paperOmegaOn U` and
`stdOmegaOn U`. -/
@[simp]
theorem poissonBracket_paperOmegaOn_eq_zero_iff {n : ℕ}
    (U : TopologicalSpace.Opens (PhaseSpace n)) (F G : U → ℝ) (x : U) :
    (paperOmegaOn U).poissonBracket F G x = 0 ↔ (stdOmegaOn U).poissonBracket F G x = 0 := by
  rw [poissonBracket_paperOmegaOn_eq_neg, neg_eq_zero]

/-! ### 2. Generalized Stäckel matrices, Stäckel vectors, and Stäckel lifts -/

/-- A matrix-valued function `S : PhaseSpace n → Mₙ(ℝ)` is *row-separated* (a generalized
momentum-dependent Stäckel matrix) if every entry of row `i` depends only on the conjugate pair
`(q^i, p_i)`. -/
def IsRowSeparated {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (i j : Fin n) (x y : PhaseSpace n), x.1 i = y.1 i → x.2 i = y.2 i → S x i j = S y i j

/-- Characterization of `IsRowSeparated`. -/
@[simp]
theorem isRowSeparated_iff {n : ℕ} {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} :
    IsRowSeparated S ↔
      ∀ (i j : Fin n) (x y : PhaseSpace n), x.1 i = y.1 i → x.2 i = y.2 i → S x i j = S y i j :=
  Iff.rfl

/-- A matrix-valued function `S : PhaseSpace n → Mₙ(ℝ)` is *configuration row-separated* (a
classical Stäckel matrix) if every entry of row `i` depends only on `q^i`. -/
def IsConfigRowSeparated {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (i j : Fin n) (x y : PhaseSpace n), x.1 i = y.1 i → S x i j = S y i j

/-- Characterization of `IsConfigRowSeparated`. -/
@[simp]
theorem isConfigRowSeparated_iff {n : ℕ} {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} :
    IsConfigRowSeparated S ↔
      ∀ (i j : Fin n) (x y : PhaseSpace n), x.1 i = y.1 i → S x i j = S y i j :=
  Iff.rfl

/-- Every classical (configuration-only) Stäckel matrix is row-separated. -/
theorem IsConfigRowSeparated.isRowSeparated {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} (hS : IsConfigRowSeparated S) :
    IsRowSeparated S :=
  fun i j x y hq _ ↦ hS i j x y hq

/-- A vector-valued function `f : PhaseSpace n → Fin n → ℝ` is a *generalized Stäckel vector*
if each component `f · i` depends only on `(q^i, p_i)`. -/
def IsSeparatedVec {n : ℕ} (f : PhaseSpace n → Fin n → ℝ) : Prop :=
  ∀ (i : Fin n) (x y : PhaseSpace n), x.1 i = y.1 i → x.2 i = y.2 i → f x i = f y i

/-- Characterization of `IsSeparatedVec`. -/
@[simp]
theorem isSeparatedVec_iff {n : ℕ} {f : PhaseSpace n → Fin n → ℝ} :
    IsSeparatedVec f ↔
      ∀ (i : Fin n) (x y : PhaseSpace n), x.1 i = y.1 i → x.2 i = y.2 i → f x i = f y i :=
  Iff.rfl

/-- Off-diagonal `q^r`-derivatives of a row-separated matrix vanish. -/
theorem IsRowSeparated.pderivQ_eq_zero {n : ℕ} {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ}
    (hS : IsRowSeparated S) {r i : Fin n} (hri : r ≠ i) (j : Fin n) (x : PhaseSpace n) :
    pderivQ r (fun y ↦ S y i j) x = 0 := by
  refine pderivQ_eq_zero_of_const_along fun t ↦ hS i j (x + t • qBasisVec r) x ?_ ?_
  · simp [qBasisVec_def, Ne.symm hri]
  · simp [qBasisVec_def]

/-- Off-diagonal `p_r`-derivatives of a row-separated matrix vanish. -/
theorem IsRowSeparated.pderivP_eq_zero {n : ℕ} {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ}
    (hS : IsRowSeparated S) {r i : Fin n} (hri : r ≠ i) (j : Fin n) (x : PhaseSpace n) :
    pderivP r (fun y ↦ S y i j) x = 0 := by
  refine pderivP_eq_zero_of_const_along fun t ↦ hS i j (x + t • pBasisVec r) x ?_ ?_
  · simp [pBasisVec_def]
  · simp [pBasisVec_def, Ne.symm hri]

/-- All momentum derivatives of a configuration row-separated matrix vanish. -/
theorem IsConfigRowSeparated.pderivP_eq_zero {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} (hS : IsConfigRowSeparated S)
    (r i j : Fin n) (x : PhaseSpace n) :
    pderivP r (fun y ↦ S y i j) x = 0 :=
  pderivP_eq_zero_of_const_along fun t ↦ hS i j (x + t • pBasisVec r) x (by simp [pBasisVec_def])

/-- Off-diagonal `q^r`-derivatives of a generalized Stäckel vector vanish. -/
theorem IsSeparatedVec.pderivQ_eq_zero {n : ℕ} {f : PhaseSpace n → Fin n → ℝ}
    (hf : IsSeparatedVec f) {r i : Fin n} (hri : r ≠ i) (x : PhaseSpace n) :
    pderivQ r (fun y ↦ f y i) x = 0 := by
  refine pderivQ_eq_zero_of_const_along fun t ↦ hf i (x + t • qBasisVec r) x ?_ ?_
  · simp [qBasisVec_def, Ne.symm hri]
  · simp [qBasisVec_def]

/-- Off-diagonal `p_r`-derivatives of a generalized Stäckel vector vanish. -/
theorem IsSeparatedVec.pderivP_eq_zero {n : ℕ} {f : PhaseSpace n → Fin n → ℝ}
    (hf : IsSeparatedVec f) {r i : Fin n} (hri : r ≠ i) (x : PhaseSpace n) :
    pderivP r (fun y ↦ f y i) x = 0 := by
  refine pderivP_eq_zero_of_const_along fun t ↦ hf i (x + t • pBasisVec r) x ?_ ?_
  · simp [pBasisVec_def]
  · simp [pBasisVec_def, Ne.symm hri]

/-- The Arnold–Kozlov–Neishtadt Stäckel Hamiltonian vector `H = S⁻¹ *ᵥ f` associated with a
matrix `S` and generalized Stäckel vector `f`. -/
def stackelHamiltonians {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (f : PhaseSpace n → Fin n → ℝ) (x : PhaseSpace n) : Fin n → ℝ :=
  (S x)⁻¹.mulVec (f x)

/-- Unfolding lemma for `stackelHamiltonians`. -/
theorem stackelHamiltonians_def {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (f : PhaseSpace n → Fin n → ℝ) (x : PhaseSpace n) :
    stackelHamiltonians S f x = (S x)⁻¹.mulVec (f x) := by rfl

/-- Componentwise expansion of `stackelHamiltonians`. -/
@[simp]
theorem stackelHamiltonians_apply {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (f : PhaseSpace n → Fin n → ℝ) (x : PhaseSpace n) (j : Fin n) :
    stackelHamiltonians S f x j = ∑ k : Fin n, (S x)⁻¹ j k * f x k := by rfl

/-- Multiplying the Stäckel Hamiltonians by `S x` recovers the Stäckel vector `f x` whenever
`det (S x)` is a unit. -/
theorem mulVec_stackelHamiltonians {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (f : PhaseSpace n → Fin n → ℝ) (x : PhaseSpace n) (hdet : IsUnit (S x).det) :
    S x *ᵥ stackelHamiltonians S f x = f x := by
  rw [stackelHamiltonians_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (S x) hdet,
    Matrix.one_mulVec]

/-- Componentwise defining linear system `∑ k, S x i k * H_k(x) = f_i(x)` whenever
`det (S x) ≠ 0`. -/
theorem sum_mul_stackelHamiltonians {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (f : PhaseSpace n → Fin n → ℝ) (x : PhaseSpace n) (hdet : (S x).det ≠ 0) (i : Fin n) :
    ∑ k : Fin n, S x i k * stackelHamiltonians S f x k = f x i :=
  congrFun (mulVec_stackelHamiltonians S f x (IsUnit.mk0 _ hdet)) i

/-- Cofactor / adjugate representation of the Arnold–Kozlov–Neishtadt Stäckel Hamiltonians:
`H_j = (det S)⁻¹ * ∑ k, adj(S)_{jk} * f_k`. -/
theorem stackelHamiltonians_eq_adjugate {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (f : PhaseSpace n → Fin n → ℝ) (x : PhaseSpace n) (_hdet : (S x).det ≠ 0) (j : Fin n) :
    stackelHamiltonians S f x j =
      (S x).det⁻¹ * ∑ k : Fin n, (S x).adjugate j k * f x k := by
  simp only [stackelHamiltonians_apply, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv', Finset.mul_sum, mul_assoc]

/-- Each Stäckel Hamiltonian `H_j` is differentiable at `x` whenever `S` and `f` are entrywise
differentiable at `x` and `det (S x) ≠ 0`. -/
theorem differentiableAt_stackelHamiltonians {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} {f : PhaseSpace n → Fin n → ℝ}
    {x : PhaseSpace n}
    (hS : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) x)
    (hf : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x)
    (hdet : (S x).det ≠ 0) (j : Fin n) :
    DifferentiableAt ℝ (fun y ↦ stackelHamiltonians S f y j) x := by
  have hS_mat : DifferentiableAt ℝ S x :=
    differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun k ↦ hS i k
  have hdet_diff : DifferentiableAt ℝ (fun y ↦ (S y).det) x :=
    Matrix.differentiable_det.differentiableAt.comp x hS_mat
  have heq : (fun y ↦ stackelHamiltonians S f y j) =
      fun y ↦ (S y).det⁻¹ * ∑ k : Fin n, (S y).adjugate j k * f y k := by
    funext y
    simp only [stackelHamiltonians_apply, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv', Finset.mul_sum, mul_assoc]
  rw [heq]
  refine (hdet_diff.inv hdet).mul ?_
  exact DifferentiableAt.fun_sum fun k _ ↦
    (Matrix.differentiableAt_adjugate_apply S x hS j k).mul (hf k)


/-! ### 3. Partial-derivative proportionality, involution, and Hamilton–Jacobi separation -/

private theorem fderiv_stackelHamiltonians_along {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} {f : PhaseSpace n → Fin n → ℝ}
    {x v : PhaseSpace n} {r : Fin n}
    (hS_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) x)
    (hf_diff : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x)
    (hdet : (S x).det ≠ 0)
    (hS_zero : ∀ i, i ≠ r → ∀ k, fderiv ℝ (fun y ↦ S y i k) x v = 0)
    (hf_zero : ∀ i, i ≠ r → fderiv ℝ (fun y ↦ f y i) x v = 0)
    (j : Fin n) :
    fderiv ℝ (fun y ↦ stackelHamiltonians S f y j) x v =
      (S x)⁻¹ j r *
        (fderiv ℝ (fun y ↦ f y r) x v -
          ∑ k : Fin n, fderiv ℝ (fun y ↦ S y r k) x v * stackelHamiltonians S f x k) := by
  have hS_mat : DifferentiableAt ℝ S x :=
    differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun k ↦ hS_diff i k
  have hdet_cont : ContinuousAt (fun y ↦ (S y).det) x :=
    (Matrix.differentiable_det.differentiableAt.comp x hS_mat).continuousAt
  have hev : ∀ᶠ y in nhds x, (S y).det ≠ 0 := hdet_cont.eventually_ne hdet
  have hH_diff : ∀ k, DifferentiableAt ℝ (fun y ↦ stackelHamiltonians S f y k) x :=
    differentiableAt_stackelHamiltonians hS_diff hf_diff hdet
  let dH : Fin n → ℝ := fun k ↦ fderiv ℝ (fun y ↦ stackelHamiltonians S f y k) x v
  let c : ℝ := fderiv ℝ (fun y ↦ f y r) x v -
    ∑ k : Fin n, fderiv ℝ (fun y ↦ S y r k) x v * stackelHamiltonians S f x k
  have hsys : S x *ᵥ dH = Pi.single r c := by
    ext i
    have heq : (fun y ↦ ∑ k : Fin n, S y i k * stackelHamiltonians S f y k) =ᶠ[nhds x]
        fun y ↦ f y i :=
      hev.mono fun y hy ↦ sum_mul_stackelHamiltonians S f y hy i
    have hfd : fderiv ℝ (fun y ↦ ∑ k : Fin n, S y i k * stackelHamiltonians S f y k) x v =
        fderiv ℝ (fun y ↦ f y i) x v :=
      congrArg (fun L : PhaseSpace n →L[ℝ] ℝ ↦ L v) heq.fderiv_eq
    have hprod :
        fderiv ℝ (fun y ↦ ∑ k : Fin n, S y i k * stackelHamiltonians S f y k) x v =
          ∑ k : Fin n,
            (fderiv ℝ (fun y ↦ S y i k) x v * stackelHamiltonians S f x k +
              S x i k * dH k) := by
      have hsum : HasFDerivAt (fun y ↦ ∑ k : Fin n, S y i k * stackelHamiltonians S f y k)
          (∑ k : Fin n,
            (S x i k • fderiv ℝ (fun y ↦ stackelHamiltonians S f y k) x +
              stackelHamiltonians S f x k • fderiv ℝ (fun y ↦ S y i k) x)) x :=
        HasFDerivAt.fun_sum fun k _ ↦ (hS_diff i k).hasFDerivAt.mul (hH_diff k).hasFDerivAt
      rw [hsum.fderiv]
      simp only [dH, sum_apply, add_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hprod, Finset.sum_add_distrib] at hfd
    have hmul : (S x *ᵥ dH) i =
        fderiv ℝ (fun y ↦ f y i) x v -
          ∑ k : Fin n, fderiv ℝ (fun y ↦ S y i k) x v * stackelHamiltonians S f x k := by
      simp only [Matrix.mulVec, dotProduct]
      linarith
    rw [hmul, Pi.single_apply]
    by_cases hir : i = r
    · subst hir
      simp [c]
    · simp only [hir, ite_false, hf_zero i hir]
      have hsz : ∑ k : Fin n, fderiv ℝ (fun y ↦ S y i k) x v * stackelHamiltonians S f x k = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hS_zero i hir k, zero_mul]
      rw [hsz, sub_self]
  have hinv := congrFun (congrArg ((S x)⁻¹ *ᵥ ·) hsys) j
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (S x) (IsUnit.mk0 _ hdet),
    Matrix.one_mulVec] at hinv
  simpa [dH, c, Matrix.mulVec, dotProduct, Pi.single_apply] using hinv

/-- **Partial-derivative proportionality in `q^r`** for a generalized (momentum-dependent) Stäckel
system: for every `j`, `∂H_j/∂q^r` is proportional to `(S⁻¹)_{jr}` with a `j`-independent factor.
-/
theorem pderivQ_stackelHamiltonians {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} {f : PhaseSpace n → Fin n → ℝ}
    {x : PhaseSpace n}
    (hS_sep : IsRowSeparated S) (hf_sep : IsSeparatedVec f)
    (hS_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) x)
    (hf_diff : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x)
    (hdet : (S x).det ≠ 0) (r j : Fin n) :
    pderivQ r (fun y ↦ stackelHamiltonians S f y j) x =
      (S x)⁻¹ j r *
        (pderivQ r (fun y ↦ f y r) x -
          ∑ k : Fin n, pderivQ r (fun y ↦ S y r k) x * stackelHamiltonians S f x k) :=
  fderiv_stackelHamiltonians_along hS_diff hf_diff hdet
    (fun _ hir k ↦ hS_sep.pderivQ_eq_zero (Ne.symm hir) k x)
    (fun _ hir ↦ hf_sep.pderivQ_eq_zero (Ne.symm hir) x) j

/-- **Partial-derivative proportionality in `p_r`** for a generalized (momentum-dependent) Stäckel
system: for every `j`, `∂H_j/∂p_r` is proportional to `(S⁻¹)_{jr}` with a `j`-independent factor.
-/
theorem pderivP_stackelHamiltonians {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} {f : PhaseSpace n → Fin n → ℝ}
    {x : PhaseSpace n}
    (hS_sep : IsRowSeparated S) (hf_sep : IsSeparatedVec f)
    (hS_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) x)
    (hf_diff : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x)
    (hdet : (S x).det ≠ 0) (r j : Fin n) :
    pderivP r (fun y ↦ stackelHamiltonians S f y j) x =
      (S x)⁻¹ j r *
        (pderivP r (fun y ↦ f y r) x -
          ∑ k : Fin n, pderivP r (fun y ↦ S y r k) x * stackelHamiltonians S f x k) :=
  fderiv_stackelHamiltonians_along hS_diff hf_diff hdet
    (fun _ hir k ↦ hS_sep.pderivP_eq_zero (Ne.symm hir) k x)
    (fun _ hir ↦ hf_sep.pderivP_eq_zero (Ne.symm hir) x) j

/-- **Generalized Momentum-Dependent Stäckel Involution Theorem**: the Hamiltonians
`H = S⁻¹ *ᵥ f` defined by any invertible row-separated (possibly momentum-dependent) Stäckel
matrix `S` and generalized Stäckel vector `f` are in mutual involution. -/
theorem poissonBracket_stackelHamiltonians_eq_zero {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} {f : PhaseSpace n → Fin n → ℝ}
    {x : PhaseSpace n}
    (hS_sep : IsRowSeparated S) (hf_sep : IsSeparatedVec f)
    (hS_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) x)
    (hf_diff : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x)
    (hdet : (S x).det ≠ 0) (a b : Fin n) :
    (stdOmega n).poissonBracket
      (fun y ↦ stackelHamiltonians S f y a)
      (fun y ↦ stackelHamiltonians S f y b) x = 0 := by
  rw [poissonBracket_stdOmega_eq_sum
    (differentiableAt_stackelHamiltonians hS_diff hf_diff hdet a)
    (differentiableAt_stackelHamiltonians hS_diff hf_diff hdet b)]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [pderivQ_stackelHamiltonians hS_sep hf_sep hS_diff hf_diff hdet r a,
    pderivP_stackelHamiltonians hS_sep hf_sep hS_diff hf_diff hdet r b,
    pderivP_stackelHamiltonians hS_sep hf_sep hS_diff hf_diff hdet r a,
    pderivQ_stackelHamiltonians hS_sep hf_sep hS_diff hf_diff hdet r b]
  ring

/-- **Hamilton–Jacobi Separation Equivalence**: for an invertible matrix `L`, `W` solves the
time-independent Hamilton–Jacobi system `H_i(q, ∇W(q)) = h_i` if and only if it satisfies the
separated system `f_i(q^i, ∂W/∂q^i) - ∑ j, L_{ij}(q, ∇W(q)) h_j = 0`. -/
theorem hamiltonJacobi_iff_separation {n : ℕ}
    (L : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (f : PhaseSpace n → Fin n → ℝ)
    (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n))
    (h : Fin n → ℝ)
    (hdet : (L (q, gradient W q)).det ≠ 0) :
    stackelHamiltonians L f (q, gradient W q) = h ↔
      ∀ i : Fin n,
        f (q, gradient W q) i - ∑ j : Fin n, L (q, gradient W q) i j * h j = 0 := by
  set x : PhaseSpace n := (q, gradient W q)
  have hu : IsUnit (L x).det := IsUnit.mk0 _ hdet
  constructor
  · intro hHJ i
    have hmul := congrFun (mulVec_stackelHamiltonians L f x hu) i
    rw [hHJ] at hmul
    simp only [Matrix.mulVec, dotProduct] at hmul
    linarith
  · intro hsep
    have hvec : L x *ᵥ h = f x := by
      ext i
      simp only [Matrix.mulVec, dotProduct]
      linarith [hsep i]
    rw [stackelHamiltonians_def, ← hvec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (L x) hu,
      Matrix.one_mulVec]


end Papers.arxiv_2509_19950
