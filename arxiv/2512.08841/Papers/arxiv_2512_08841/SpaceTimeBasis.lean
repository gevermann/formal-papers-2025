module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mukthesh Mahadev, Marc Gerritsma,
   "Space-time discretization for barotropic flow stemming from a multisymplectic variational
   formulation", arXiv:2512.08841 (v1), https://arxiv.org/abs/2512.08841. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.MimeticHistopolant.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.MimeticHistopolant.DeRham
public import PaperLib.NumericalAnalysis.FiniteElement.MimeticHistopolant.DualBasis
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mimetic Reconstructions and $\mathbb{R}^{2+1}$ Space-Time Primal–Dual Spectral Bases

Formalization (under standard Lean axioms) of Sections 3 and 4 of Mukthesh Mahadev and Marc
Gerritsma, *"Space-time discretization for barotropic flow stemming from a multisymplectic
variational formulation"*, `arXiv:2512.08841v1`:

1. **1D & 2D Mimetic Reconstructions, Incidence Matrices, and Dual Bases (Section 3)**:
   - 1D primal nodal (`nodalRecon1D`) and edge histopolant (`edgeRecon1D`) reconstructions,
     Kronecker nodal interpolation, polynomial reproduction, degree elevation from edge space of
     degree $N - 1$ to nodal space of degree $N$, subinterval histopolation, and exact
     differentiation via `FiniteElement.incidence1D`.
   - 2D primal nodal reconstruction (`nodalRecon2D`), coordinate partial derivatives, explicit
     $4 \times 4$ degree-$1$ discrete gradient matrix (`incidence2DGradN1`), and 2D/3D discrete
     de Rham cochain exactness (`discreteCurl2D_discreteGrad2D`, `spaceTimeCurl_spaceTimeGrad`,
     `spaceTimeDiv_spaceTimeCurl`).
   - 1D algebraic dual nodal (`dualNodalRecon1D`) and dual edge (`dualEdgeRecon1D`)
     reconstructions on $[-1, 1]$, $L^2([-1, 1])$ biorthogonality, and dual mass-matrix inversion.
2. **$\mathbb{R}^{2+1}$ Space-Time Tensor-Product Spectral Bases (Section 4)**:
   - Anisotropic $(N, N, N_t)$ index types (`PrimalNodeIdx`, `XiEdgeIdx`, `EtaEdgeIdx`,
     `TauEdgeIdx`, `SpatialNodeIdx`) and tensor-product primal 0-form (`psi0Basis`, `psi0Expand`),
     primal 1-form (`psi1XiBasis`, `psi1EtaBasis`, `psi1TauBasis` and expansions), dual 2-form
     surface (`dualPsi2XiBasis`, `dualPsi2EtaBasis`, `dualPsi2TauBasis` and expansions), and 2D
     spatial boundary (`spatialPrimalBasis`, `spatialDualBasis` and expansions) bases.
   - Reference-element iterated integrals (`spatialRefIntegral`, `spaceTimeRefIntegral`), 3D
     derivative-coboundary identities, primal edge-integral identities, 2D/3D Euclidean
     dot-product biorthogonality pairings, dual-basis partition summation, and 3D temporal degree
     elevation by nodal sampling.

## Source correspondence

- `main.tex`, Section 3:
  `nodalRecon1D`, `edgeRecon1D`, `nodalRecon1D_node`, `nodalRecon1D_const`, `nodalRecon1D_poly`,
  `edgeRecon1D_degree_elevation`, `integral_edgeRecon1D_subinterval`, `hasDerivAt_nodalRecon1D`,
  `deriv_nodalRecon1D`, `nodalRecon2D`, `hasDerivAt_xi_nodalRecon2D`,
  `hasDerivAt_eta_nodalRecon2D`, `incidence2DGradN1`, `incidence2DGradN1_mulVec`,
  `grad_nodalRecon2D_one`, `discreteGrad2D`, `discreteCurl2D`, `discreteCurl2D_discreteGrad2D`,
  `spaceTimeCurl_spaceTimeGrad`, `spaceTimeDiv_spaceTimeCurl`, `dualNodalRecon1D`,
  `dualEdgeRecon1D`, `integral_nodalRecon1D_mul_dualEdgeRecon1D`,
  `integral_edgeRecon1D_mul_dualNodalRecon1D`, `dualEdgeMass1D_eq_inv_nodalMass1D`,
  `dualNodalMass1D_eq_inv_edgeMass1D`, `integral_dualEdgeRecon1D_mul`,
  `integral_dualNodalRecon1D_mul`.
- `main.tex`, Section 4:
  `psi0Basis`, `psi0Expand`, `psi1XiBasis`, `psi1XiExpand`, `psi1EtaBasis`, `psi1EtaExpand`,
  `psi1TauBasis`, `psi1TauExpand`, `dualPsi2XiBasis`, `dualPsi2XiExpand`, `dualPsi2EtaBasis`,
  `dualPsi2EtaExpand`, `dualPsi2TauBasis`, `dualPsi2TauExpand`, `spatialPrimalBasis`,
  `spatialPrimalExpand`, `spatialDualBasis`, `spatialDualExpand`, `spatialRefIntegral`,
  `spaceTimeRefIntegral`, `hasDerivAt_x_psi0Expand`, `hasDerivAt_y_psi0Expand`,
  `hasDerivAt_t_psi0Expand`, `integral_psi1TauExpand_edge`, `integral_psi1XiExpand_edge`,
  `integral_psi1EtaExpand_edge`, `spaceTimeRefIntegral_psi1Tau_mul_dualPsi2Tau`,
  `spaceTimeRefIntegral_deriv_t_psi0_mul_dualPsi2Tau`,
  `spaceTimeRefIntegral_psi1Xi_mul_dualPsi2Xi`, `spaceTimeRefIntegral_psi1Eta_mul_dualPsi2Eta`,
  `spatialRefIntegral_primal_mul_dual`, `spatialRefIntegral_dual_eq_sum`,
  `psi0Expand_sample_psi1TauExpand`.

## Source discrepancies

None in Sections 3 and 4 (`\label{sec:MimeticDiscretization}` and
`\label{sec:SpaceTimeFormulation}`). Note: in Table~\ref{tab:spec_exp_kin} (L788), the sum for
$V_x^h$ prints `k=0` as the lower limit and `h_k(\tau)` as the factor, whereas the neighboring
$V_y^h$ row (L789–790) and the basis definition `\label{sec:SpaceTimeFormulation}` (L695)
specify $k = 1, \dots, N_t$ and the temporal edge basis $e_k(\tau)$, which `psi1TauExpand`
follows for both components.
-/

public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2512_08841

/-! ### Internal Continuity, Summation, and Integration Helpers -/

private lemma poly_eval_continuous (q : ℝ[X]) : Continuous fun x : ℝ ↦ q.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (q.hasDerivAt x).continuousAt

private lemma continuous_sum_univ {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i : ι, Continuous (f i)) : Continuous fun x : ℝ ↦ ∑ i : ι, f i x := by
  suffices ∀ s : Finset ι, Continuous fun x : ℝ ↦ ∑ i ∈ s, f i x from this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    have heq : (fun x : ℝ ↦ ∑ i ∈ s.cons a ha, f i x) = fun x : ℝ ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_cons ha
    rw [heq]
    exact (hf a).add ih

private lemma continuous_sum_mul_eval {ι : Type*} [Fintype ι] (c : ι → ℝ) (Φ : ι → ℝ[X]) :
    Continuous fun x : ℝ ↦ ∑ i : ι, c i * (Φ i).eval x :=
  continuous_sum_univ fun i ↦ continuous_const.mul (poly_eval_continuous (Φ i))

private lemma intervalIntegral_sum_univ {ι : Type*} [Fintype ι] (a b : ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i : ι, Continuous fun x ↦ f i x) :
    ∫ x in a..b, (∑ i : ι, f i x) = ∑ i : ι, ∫ x in a..b, f i x := by
  simpa using intervalIntegral.integral_finsetSum (s := Finset.univ) (f := f)
    fun i _ ↦ (hf i).intervalIntegrable a b

private lemma sum_prod3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α × β × γ → ℝ) : (∑ x : α × β × γ, f x) = ∑ a : α, ∑ b : β, ∑ c : γ, f (a, b, c) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ ↦ Fintype.sum_prod_type _

private lemma sum_prod3_mid {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α × β × γ → ℝ) : (∑ x : α × β × γ, f x) = ∑ b : β, ∑ a : α, ∑ c : γ, f (a, b, c) := by
  rw [sum_prod3, Finset.sum_comm]

private lemma sum_prod3_last {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α × β × γ → ℝ) : (∑ x : α × β × γ, f x) = ∑ c : γ, ∑ a : α, ∑ b : β, f (a, b, c) := by
  rw [sum_prod3]
  trans ∑ a : α, ∑ c : γ, ∑ b : β, f (a, b, c)
  · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  · exact Finset.sum_comm

/-! ### 1D Primal Nodal and Edge Reconstructions -/

/-- One-dimensional primal 0-form (nodal Lagrange) reconstruction on nodes `ξ`. -/
noncomputable def nodalRecon1D {N : ℕ} (ξ : Fin (N + 1) → ℝ) (φ : Fin (N + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin (N + 1), φ i * (FiniteElement.nodalPoly ξ i).eval x

/-- Unapplied definitional unfolding of `nodalRecon1D`. -/
theorem nodalRecon1D_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (φ : Fin (N + 1) → ℝ) :
    nodalRecon1D ξ φ = fun x ↦ ∑ i : Fin (N + 1), φ i * (FiniteElement.nodalPoly ξ i).eval x := by
  rfl

/-- Pointwise evaluation formula for `nodalRecon1D`. -/
@[simp, grind =]
theorem nodalRecon1D_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (φ : Fin (N + 1) → ℝ) (x : ℝ) :
    nodalRecon1D ξ φ x = ∑ i : Fin (N + 1), φ i * (FiniteElement.nodalPoly ξ i).eval x := by rfl

/-- One-dimensional primal 1-form (edge histopolant) reconstruction on nodes `ξ`. -/
noncomputable def edgeRecon1D {N : ℕ} (ξ : Fin (N + 1) → ℝ) (ψ : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin N, ψ i * (FiniteElement.edgePoly ξ i).eval x

/-- Unapplied definitional unfolding of `edgeRecon1D`. -/
theorem edgeRecon1D_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (ψ : Fin N → ℝ) :
    edgeRecon1D ξ ψ = fun x ↦ ∑ i : Fin N, ψ i * (FiniteElement.edgePoly ξ i).eval x := by rfl

/-- Pointwise evaluation formula for `edgeRecon1D`. -/
@[simp, grind =]
theorem edgeRecon1D_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (ψ : Fin N → ℝ) (x : ℝ) :
    edgeRecon1D ξ ψ x = ∑ i : Fin N, ψ i * (FiniteElement.edgePoly ξ i).eval x := by rfl

/-- Kronecker-delta nodal interpolation: evaluating `nodalRecon1D ξ φ` at `ξ j` yields `φ j`. -/
theorem nodalRecon1D_node {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ)
    (φ : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    nodalRecon1D ξ φ (ξ j) = φ j := by
  simp [nodalRecon1D_apply, FiniteElement.nodalPoly_eval hξ]

/-- Partition-of-unity reproduction of constants by `nodalRecon1D`. -/
theorem nodalRecon1D_const {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ) (c x : ℝ) :
    nodalRecon1D ξ (fun _ ↦ c) x = c := by
  rw [nodalRecon1D_apply, ← Finset.mul_sum]
  have hsum : ∑ i : Fin (N + 1), (FiniteElement.nodalPoly ξ i).eval x = 1 := by
    simpa [Polynomial.eval_finsetSum] using
      congrArg (Polynomial.eval x) (FiniteElement.sum_nodalPoly hξ)
  rw [hsum, mul_one]

/-- Exact reproduction of any polynomial `p` of degree at most `N` from its nodal values. -/
theorem nodalRecon1D_poly {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ)
    (p : ℝ[X]) (hp : p.natDegree ≤ N) (x : ℝ) :
    nodalRecon1D ξ (fun i ↦ p.eval (ξ i)) x = p.eval x := by
  have hdeg : p.degree < ((N + 1 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  simpa [nodalRecon1D_apply, Polynomial.eval_finsetSum] using
    congrArg (Polynomial.eval x) (FiniteElement.nodalPoly_reproduce hξ p hdeg)

/-- Polynomial degree elevation from the 1D edge space of degree at most `N - 1` into the 1D
nodal space of degree at most `N` by sampling `edgeRecon1D ξ ψ` at the primal nodes `ξ`. -/
theorem edgeRecon1D_degree_elevation {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (ψ : Fin N → ℝ) (x : ℝ) :
    nodalRecon1D ξ (fun j ↦ edgeRecon1D ξ ψ (ξ j)) x = edgeRecon1D ξ ψ x := by
  let q : ℝ[X] := ∑ i : Fin N, Polynomial.C (ψ i) * FiniteElement.edgePoly ξ i
  have hq_eval : ∀ t : ℝ, q.eval t = edgeRecon1D ξ ψ t := fun t ↦ by
    simp [q, edgeRecon1D_apply, Polynomial.eval_finsetSum]
  have hq_deg : q.natDegree ≤ N := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le N, fun i _ ↦ ?_⟩
    exact Polynomial.natDegree_mul_le.trans
      (by simpa using (FiniteElement.edgePoly_natDegree_le hξ i).trans (Nat.sub_le N 1))
  simpa only [hq_eval] using nodalRecon1D_poly hξ q hq_deg x

/-- Exact subinterval histopolation: `∫_{ξ_j}^{ξ_{j+1}} edgeRecon1D ξ ψ = ψ j`. -/
theorem integral_edgeRecon1D_subinterval {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (ψ : Fin N → ℝ) (j : Fin N) :
    ∫ x in ξ j.castSucc..ξ j.succ, edgeRecon1D ξ ψ x = ψ j := by
  simp only [edgeRecon1D_apply]
  rw [intervalIntegral_sum_univ (ξ j.castSucc) (ξ j.succ)
    (fun i x ↦ ψ i * (FiniteElement.edgePoly ξ i).eval x)
    fun i ↦ continuous_const.mul (poly_eval_continuous (FiniteElement.edgePoly ξ i))]
  simp_rw [intervalIntegral.integral_const_mul, FiniteElement.edgePoly_integral hξ]
  simp

/-- Exact 1D primal differentiation identity (`HasDerivAt` form) via
`FiniteElement.incidence1D`. -/
theorem hasDerivAt_nodalRecon1D {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (φ : Fin (N + 1) → ℝ) (x : ℝ) :
    HasDerivAt (nodalRecon1D ξ φ) (edgeRecon1D ξ (FiniteElement.incidence1D N *ᵥ φ) x) x := by
  let P : ℝ[X] := ∑ i : Fin (N + 1), Polynomial.C (φ i) * FiniteElement.nodalPoly ξ i
  have hP_eval : nodalRecon1D ξ φ = fun t ↦ P.eval t := by
    ext t; simp [P, nodalRecon1D_apply, Polynomial.eval_finsetSum]
  have hP_deriv : P.derivative.eval x = edgeRecon1D ξ (FiniteElement.incidence1D N *ᵥ φ) x := by
    rw [show P = ∑ i : Fin (N + 1), Polynomial.C (φ i) * FiniteElement.nodalPoly ξ i from rfl,
      FiniteElement.derivative_nodal_expansion hξ φ]
    simp [edgeRecon1D_apply, Polynomial.eval_finsetSum]
  rw [hP_eval, ← hP_deriv]
  exact P.hasDerivAt x

/-- Exact 1D primal differentiation identity (`deriv` form). -/
theorem deriv_nodalRecon1D {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (φ : Fin (N + 1) → ℝ) (x : ℝ) :
    deriv (nodalRecon1D ξ φ) x = edgeRecon1D ξ (FiniteElement.incidence1D N *ᵥ φ) x :=
  (hasDerivAt_nodalRecon1D hξ φ x).deriv

/-! ### 2D Nodal Reconstruction, Degree-1 Gradient Matrix, and Discrete De Rham Exactness -/

/-- Two-dimensional primal 0-form (nodal) tensor-product reconstruction on `(ξ, η)`. -/
noncomputable def nodalRecon2D {N : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (φ : Fin (N + 1) × Fin (N + 1) → ℝ) (x y : ℝ) : ℝ :=
  ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
    φ (i, j) * (FiniteElement.nodalPoly ξ i).eval x * (FiniteElement.nodalPoly η j).eval y

/-- Unapplied definitional unfolding of `nodalRecon2D`. -/
theorem nodalRecon2D_def {N : ℕ} (ξ η : Fin (N + 1) → ℝ) (φ : Fin (N + 1) × Fin (N + 1) → ℝ) :
    nodalRecon2D ξ η φ = fun x y ↦ ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      φ (i, j) * (FiniteElement.nodalPoly ξ i).eval x * (FiniteElement.nodalPoly η j).eval y := by
  rfl

/-- Pointwise evaluation formula for `nodalRecon2D`. -/
@[simp, grind =]
theorem nodalRecon2D_apply {N : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (φ : Fin (N + 1) × Fin (N + 1) → ℝ) (x y : ℝ) :
    nodalRecon2D ξ η φ x y = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      φ (i, j) * (FiniteElement.nodalPoly ξ i).eval x * (FiniteElement.nodalPoly η j).eval y := by
  rfl

/-- Kronecker-delta nodal interpolation for `nodalRecon2D` at `(ξ i, η j)`. -/
theorem nodalRecon2D_node {N : ℕ} {ξ η : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (φ : Fin (N + 1) × Fin (N + 1) → ℝ) (i j : Fin (N + 1)) :
    nodalRecon2D ξ η φ (ξ i) (η j) = φ (i, j) := by
  simp [nodalRecon2D_apply, FiniteElement.nodalPoly_eval hξ, FiniteElement.nodalPoly_eval hη]

/-- Partial derivative with respect to the first coordinate `ξ` of `nodalRecon2D`. -/
theorem hasDerivAt_xi_nodalRecon2D {N : ℕ} {ξ η : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (φ : Fin (N + 1) × Fin (N + 1) → ℝ) (x y : ℝ) :
    HasDerivAt (fun s ↦ nodalRecon2D ξ η φ s y)
      (∑ i : Fin N, ∑ j : Fin (N + 1), (φ (i.succ, j) - φ (i.castSucc, j)) *
        (FiniteElement.edgePoly ξ i).eval x * (FiniteElement.nodalPoly η j).eval y) x := by
  let c : Fin (N + 1) → ℝ :=
    fun i ↦ ∑ j : Fin (N + 1), φ (i, j) * (FiniteElement.nodalPoly η j).eval y
  have hfun : (fun s ↦ nodalRecon2D ξ η φ s y) = nodalRecon1D ξ c := by
    ext s; simp only [nodalRecon2D_apply, nodalRecon1D_apply, c, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hval : edgeRecon1D ξ (FiniteElement.incidence1D N *ᵥ c) x =
      ∑ i : Fin N, ∑ j : Fin (N + 1), (φ (i.succ, j) - φ (i.castSucc, j)) *
        (FiniteElement.edgePoly ξ i).eval x * (FiniteElement.nodalPoly η j).eval y := by
    simp only [edgeRecon1D_apply, FiniteElement.incidence1D_mulVec, c, ← Finset.sum_sub_distrib,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun, ← hval]
  exact hasDerivAt_nodalRecon1D hξ c x

/-- Partial derivative with respect to the second coordinate `η` of `nodalRecon2D`. -/
theorem hasDerivAt_eta_nodalRecon2D {N : ℕ} {ξ η : Fin (N + 1) → ℝ}
    (hη : Function.Injective η) (φ : Fin (N + 1) × Fin (N + 1) → ℝ) (x y : ℝ) :
    HasDerivAt (fun s ↦ nodalRecon2D ξ η φ x s)
      (∑ i : Fin (N + 1), ∑ j : Fin N, (φ (i, j.succ) - φ (i, j.castSucc)) *
        (FiniteElement.nodalPoly ξ i).eval x * (FiniteElement.edgePoly η j).eval y) y := by
  let c : Fin (N + 1) → ℝ :=
    fun j ↦ ∑ i : Fin (N + 1), φ (i, j) * (FiniteElement.nodalPoly ξ i).eval x
  have hfun : (fun s ↦ nodalRecon2D ξ η φ x s) = nodalRecon1D η c := by
    ext s; simp only [nodalRecon2D_apply, nodalRecon1D_apply, c, Finset.sum_mul]
    exact Finset.sum_comm
  have hval : edgeRecon1D η (FiniteElement.incidence1D N *ᵥ c) y =
      ∑ i : Fin (N + 1), ∑ j : Fin N, (φ (i, j.succ) - φ (i, j.castSucc)) *
        (FiniteElement.nodalPoly ξ i).eval x * (FiniteElement.edgePoly η j).eval y := by
    simp only [edgeRecon1D_apply, FiniteElement.incidence1D_mulVec, c, ← Finset.sum_sub_distrib,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun, ← hval]
  exact hasDerivAt_nodalRecon1D hη c y

/-- Partial derivative (`deriv` form) with respect to `ξ` of `nodalRecon2D`. -/
theorem deriv_xi_nodalRecon2D {N : ℕ} {ξ η : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (φ : Fin (N + 1) × Fin (N + 1) → ℝ) (x y : ℝ) :
    deriv (fun s ↦ nodalRecon2D ξ η φ s y) x =
      ∑ i : Fin N, ∑ j : Fin (N + 1), (φ (i.succ, j) - φ (i.castSucc, j)) *
        (FiniteElement.edgePoly ξ i).eval x * (FiniteElement.nodalPoly η j).eval y :=
  (hasDerivAt_xi_nodalRecon2D hξ φ x y).deriv

/-- Partial derivative (`deriv` form) with respect to `η` of `nodalRecon2D`. -/
theorem deriv_eta_nodalRecon2D {N : ℕ} {ξ η : Fin (N + 1) → ℝ}
    (hη : Function.Injective η) (φ : Fin (N + 1) × Fin (N + 1) → ℝ) (x y : ℝ) :
    deriv (fun s ↦ nodalRecon2D ξ η φ x s) y =
      ∑ i : Fin (N + 1), ∑ j : Fin N, (φ (i, j.succ) - φ (i, j.castSucc)) *
        (FiniteElement.nodalPoly ξ i).eval x * (FiniteElement.edgePoly η j).eval y :=
  (hasDerivAt_eta_nodalRecon2D hη φ x y).deriv

/-- Explicit $4 \times 4$ 2D discrete gradient incidence matrix $\mathbb{E}^{1,0}$ for `N = 1`. -/
def incidence2DGradN1 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![-1, 1, 0, 0], ![0, 0, -1, 1], ![-1, 0, 1, 0], ![0, -1, 0, 1]]

/-- Unapplied definitional unfolding of `incidence2DGradN1`. -/
theorem incidence2DGradN1_def : incidence2DGradN1 =
    Matrix.of ![![-1, 1, 0, 0], ![0, 0, -1, 1], ![-1, 0, 1, 0], ![0, -1, 0, 1]] := by rfl

/-- Entrywise evaluation formula for `incidence2DGradN1`. -/
@[simp, grind =]
theorem incidence2DGradN1_apply (i j : Fin 4) : incidence2DGradN1 i j =
    ![![-1, 1, 0, 0], ![0, 0, -1, 1], ![-1, 0, 1, 0], ![0, -1, 0, 1]] i j := by rfl

/-- Action of `incidence2DGradN1` on `(φ₀₀, φ₁₀, φ₀₁, φ₁₁)` produces the four edge differences. -/
theorem incidence2DGradN1_mulVec (φ₀₀ φ₁₀ φ₀₁ φ₁₁ : ℝ) :
    incidence2DGradN1 *ᵥ ![φ₀₀, φ₁₀, φ₀₁, φ₁₁] =
      ![φ₁₀ - φ₀₀, φ₁₁ - φ₀₁, φ₀₁ - φ₀₀, φ₁₁ - φ₁₀] := by
  ext i
  rcases i with ⟨_ | _ | _ | _ | n, hn⟩
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring
  · omega

/-- Degree-1 2D gradient reconstruction formula via `incidence2DGradN1`. -/
theorem grad_nodalRecon2D_one {ξ η : Fin 2 → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (φ : Fin 2 × Fin 2 → ℝ) (x y : ℝ) :
    let δφ := incidence2DGradN1 *ᵥ ![φ (0, 0), φ (1, 0), φ (0, 1), φ (1, 1)]
    (deriv (fun s ↦ nodalRecon2D ξ η φ s y) x, deriv (fun s ↦ nodalRecon2D ξ η φ x s) y) =
      (δφ 0 * (FiniteElement.edgePoly ξ 0).eval x * (FiniteElement.nodalPoly η 0).eval y +
         δφ 1 * (FiniteElement.edgePoly ξ 0).eval x * (FiniteElement.nodalPoly η 1).eval y,
       δφ 2 * (FiniteElement.nodalPoly ξ 0).eval x * (FiniteElement.edgePoly η 0).eval y +
         δφ 3 * (FiniteElement.nodalPoly ξ 1).eval x * (FiniteElement.edgePoly η 0).eval y) := by
  dsimp only
  rw [(hasDerivAt_xi_nodalRecon2D hξ φ x y).deriv,
    (hasDerivAt_eta_nodalRecon2D hη φ x y).deriv, incidence2DGradN1_mulVec]
  ext <;> simp [Fin.sum_univ_two]

/-- Two-dimensional discrete gradient coboundary operator $\mathbb{E}^{1,0}$ on an `N × N`
grid. -/
def discreteGrad2D {N : ℕ} (φ : Fin (N + 1) × Fin (N + 1) → ℝ) :
    (Fin N × Fin (N + 1) → ℝ) × (Fin (N + 1) × Fin N → ℝ) :=
  (fun (i, j) ↦ φ (i.succ, j) - φ (i.castSucc, j),
   fun (i, j) ↦ φ (i, j.succ) - φ (i, j.castSucc))

/-- Unapplied definitional unfolding of `discreteGrad2D`. -/
theorem discreteGrad2D_def {N : ℕ} (φ : Fin (N + 1) × Fin (N + 1) → ℝ) : discreteGrad2D φ =
    (fun (i, j) ↦ φ (i.succ, j) - φ (i.castSucc, j),
     fun (i, j) ↦ φ (i, j.succ) - φ (i, j.castSucc)) := by rfl

/-- First-component evaluation of `discreteGrad2D`. -/
@[simp, grind =]
theorem discreteGrad2D_fst_apply {N : ℕ} (φ : Fin (N + 1) × Fin (N + 1) → ℝ)
    (i : Fin N) (j : Fin (N + 1)) :
    (discreteGrad2D φ).1 (i, j) = φ (i.succ, j) - φ (i.castSucc, j) := by rfl

/-- Second-component evaluation of `discreteGrad2D`. -/
@[simp, grind =]
theorem discreteGrad2D_snd_apply {N : ℕ} (φ : Fin (N + 1) × Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) (j : Fin N) :
    (discreteGrad2D φ).2 (i, j) = φ (i, j.succ) - φ (i, j.castSucc) := by rfl

/-- Two-dimensional discrete scalar curl operator $\mathbb{E}^{2,1}$ on an `N × N` grid. -/
def discreteCurl2D {N : ℕ}
    (e : (Fin N × Fin (N + 1) → ℝ) × (Fin (N + 1) × Fin N → ℝ)) : Fin N × Fin N → ℝ :=
  fun (i, j) ↦ (e.2 (i.succ, j) - e.2 (i.castSucc, j)) - (e.1 (i, j.succ) - e.1 (i, j.castSucc))

/-- Unapplied definitional unfolding of `discreteCurl2D`. -/
theorem discreteCurl2D_def {N : ℕ}
    (e : (Fin N × Fin (N + 1) → ℝ) × (Fin (N + 1) × Fin N → ℝ)) : discreteCurl2D e = fun (i, j) ↦
    (e.2 (i.succ, j) - e.2 (i.castSucc, j)) - (e.1 (i, j.succ) - e.1 (i, j.castSucc)) := by rfl

/-- Cellwise evaluation formula for `discreteCurl2D`. -/
@[simp, grind =]
theorem discreteCurl2D_apply {N : ℕ}
    (e : (Fin N × Fin (N + 1) → ℝ) × (Fin (N + 1) × Fin N → ℝ)) (i j : Fin N) :
    discreteCurl2D e (i, j) =
      (e.2 (i.succ, j) - e.2 (i.castSucc, j)) - (e.1 (i, j.succ) - e.1 (i, j.castSucc)) := by rfl

/-- Two-dimensional discrete cochain exactness $\mathbb{E}^{2,1} \mathbb{E}^{1,0} = 0$, wired to
`FiniteElement.tensorCurl_tensorGrad`. -/
theorem discreteCurl2D_discreteGrad2D {N : ℕ} (φ : Fin (N + 1) × Fin (N + 1) → ℝ) :
    discreteCurl2D (discreteGrad2D φ) = 0 := by
  let φ₃ : FiniteElement.Cochain0 N N 0 := fun (i, j, _) ↦ φ (i, j)
  have h := congrArg (fun f ↦ f.2.2) (FiniteElement.tensorCurl_tensorGrad φ₃)
  ext ⟨i, j⟩
  exact congrFun h (i, j, 0)

/-- Three-dimensional space-time discrete curl-of-gradient identity
$\mathbb{E}^{2,1} \mathbb{E}^{1,0} = 0$ on `(N, N, Nt)`. -/
theorem spaceTimeCurl_spaceTimeGrad {N Nt : ℕ} (φ : FiniteElement.Cochain0 N N Nt) :
    FiniteElement.tensorCurl (FiniteElement.tensorGrad φ) = 0 :=
  FiniteElement.tensorCurl_tensorGrad φ

/-- Three-dimensional space-time discrete divergence-of-curl identity
$\mathbb{E}^{3,2} \mathbb{E}^{2,1} = 0$ on `(N, N, Nt)`. -/
theorem spaceTimeDiv_spaceTimeCurl {N Nt : ℕ} (e : FiniteElement.Cochain1 N N Nt) :
    FiniteElement.tensorDiv (FiniteElement.tensorCurl e) = 0 :=
  FiniteElement.tensorDiv_tensorCurl e

/-! ### 1D Algebraic Dual Reconstructions and Mass-Matrix Inversion -/

/-- One-dimensional algebraic dual nodal reconstruction $\tilde{h}(\xi) \beta$ on `[-1, 1]`. -/
noncomputable def dualNodalRecon1D {N : ℕ} (ξ : Fin (N + 1) → ℝ) (β : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin N, β i * (FiniteElement.dualNodalPoly ξ i).eval x

/-- Unapplied definitional unfolding of `dualNodalRecon1D`. -/
theorem dualNodalRecon1D_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (β : Fin N → ℝ) :
    dualNodalRecon1D ξ β = fun x ↦ ∑ i : Fin N, β i * (FiniteElement.dualNodalPoly ξ i).eval x :=
  by rfl

/-- Pointwise evaluation formula for `dualNodalRecon1D`. -/
@[simp, grind =]
theorem dualNodalRecon1D_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (β : Fin N → ℝ) (x : ℝ) :
    dualNodalRecon1D ξ β x = ∑ i : Fin N, β i * (FiniteElement.dualNodalPoly ξ i).eval x := by rfl

/-- One-dimensional algebraic dual edge reconstruction $\tilde{e}(\xi) \alpha$ on `[-1, 1]`. -/
noncomputable def dualEdgeRecon1D {N : ℕ} (ξ : Fin (N + 1) → ℝ)
    (α : Fin (N + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin (N + 1), α i * (FiniteElement.dualEdgePoly ξ i).eval x

/-- Unapplied definitional unfolding of `dualEdgeRecon1D`. -/
theorem dualEdgeRecon1D_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (α : Fin (N + 1) → ℝ) :
    dualEdgeRecon1D ξ α =
      fun x ↦ ∑ i : Fin (N + 1), α i * (FiniteElement.dualEdgePoly ξ i).eval x := by rfl

/-- Pointwise evaluation formula for `dualEdgeRecon1D`. -/
@[simp, grind =]
theorem dualEdgeRecon1D_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (α : Fin (N + 1) → ℝ) (x : ℝ) :
    dualEdgeRecon1D ξ α x = ∑ i : Fin (N + 1), α i * (FiniteElement.dualEdgePoly ξ i).eval x := by
  rfl

/-- Exact metric-free $L^2([-1, 1])$ duality pairing between `nodalRecon1D` and
`dualEdgeRecon1D`. -/
theorem integral_nodalRecon1D_mul_dualEdgeRecon1D {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (φ α : Fin (N + 1) → ℝ) :
    ∫ x in (-1 : ℝ)..1, nodalRecon1D ξ φ x * dualEdgeRecon1D ξ α x = φ ⬝ᵥ α :=
  FiniteElement.integral_nodalExpansion_mul_dualEdgeExpansion hξ φ α

/-- Exact metric-free $L^2([-1, 1])$ duality pairing between `edgeRecon1D` and
`dualNodalRecon1D`. -/
theorem integral_edgeRecon1D_mul_dualNodalRecon1D {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (ψ β : Fin N → ℝ) :
    ∫ x in (-1 : ℝ)..1, edgeRecon1D ξ ψ x * dualNodalRecon1D ξ β x = ψ ⬝ᵥ β :=
  FiniteElement.integral_edgeExpansion_mul_dualNodalExpansion hξ ψ β

/-- Dual edge mass-matrix inversion $\widetilde{\mathbb{M}}^{(0)} = [\mathbb{M}^{(0)}]^{-1}$. -/
theorem dualEdgeMass1D_eq_inv_nodalMass1D {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) :
    FiniteElement.polyMassMatrix (-1) 1 (FiniteElement.dualEdgePoly ξ) =
      (FiniteElement.nodalMass1D ξ)⁻¹ :=
  FiniteElement.polyMassMatrix_dualEdgePoly hξ

/-- Dual nodal mass-matrix inversion $\widetilde{\mathbb{M}}^{(1)} = [\mathbb{M}^{(1)}]^{-1}$. -/
theorem dualNodalMass1D_eq_inv_edgeMass1D {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) :
    FiniteElement.polyMassMatrix (-1) 1 (FiniteElement.dualNodalPoly ξ) =
      (FiniteElement.edgeMass1D ξ)⁻¹ :=
  FiniteElement.polyMassMatrix_dualNodalPoly hξ

/-- Bilinear $L^2([-1, 1])$ inner product of two `dualEdgeRecon1D` expansions via
`(FiniteElement.nodalMass1D ξ)⁻¹`. -/
theorem integral_dualEdgeRecon1D_mul {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (α β : Fin (N + 1) → ℝ) :
    ∫ x in (-1 : ℝ)..1, dualEdgeRecon1D ξ α x * dualEdgeRecon1D ξ β x =
      α ⬝ᵥ ((FiniteElement.nodalMass1D ξ)⁻¹ *ᵥ β) := by
  rw [dualEdgeRecon1D_def, dualEdgeRecon1D_def, ← FiniteElement.dotProduct_mulVec_polyMassMatrix,
    FiniteElement.polyMassMatrix_dualEdgePoly hξ]

/-- Bilinear $L^2([-1, 1])$ inner product of two `dualNodalRecon1D` expansions via
`(FiniteElement.edgeMass1D ξ)⁻¹`. -/
theorem integral_dualNodalRecon1D_mul {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (α β : Fin N → ℝ) :
    ∫ x in (-1 : ℝ)..1, dualNodalRecon1D ξ α x * dualNodalRecon1D ξ β x =
      α ⬝ᵥ ((FiniteElement.edgeMass1D ξ)⁻¹ *ᵥ β) := by
  rw [dualNodalRecon1D_def, dualNodalRecon1D_def,
    ← FiniteElement.dotProduct_mulVec_polyMassMatrix,
    FiniteElement.polyMassMatrix_dualNodalPoly hξ]

/-! ### $\mathbb{R}^{2+1}$ Space-Time Tensor-Product Index Types and Spectral Bases -/

/-- Space-time primal nodal index `(i, j, k)` for spatial degree `N` and temporal degree `Nt`. -/
abbrev PrimalNodeIdx (N Nt : ℕ) : Type := Fin (N + 1) × Fin (N + 1) × Fin (Nt + 1)

/-- Space-time $\xi$-oriented primal edge (and dual $\xi$-normal surface) index. -/
abbrev XiEdgeIdx (N Nt : ℕ) : Type := Fin N × Fin (N + 1) × Fin (Nt + 1)

/-- Space-time $\eta$-oriented primal edge (and dual $\eta$-normal surface) index. -/
abbrev EtaEdgeIdx (N Nt : ℕ) : Type := Fin (N + 1) × Fin N × Fin (Nt + 1)

/-- Space-time $\tau$-oriented primal temporal edge (and dual spatial surface) index. -/
abbrev TauEdgeIdx (N Nt : ℕ) : Type := Fin (N + 1) × Fin (N + 1) × Fin Nt

/-- Two-dimensional spatial nodal (and dual spatial surface trace) index. -/
abbrev SpatialNodeIdx (N : ℕ) : Type := Fin (N + 1) × Fin (N + 1)

/-- Primal 0-form nodal basis function $\Psi_0 = h_i(\xi) h_j(\eta) h_k(\tau)$. -/
noncomputable def psi0Basis {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (idx : PrimalNodeIdx N Nt) (x y t : ℝ) : ℝ :=
  (FiniteElement.nodalPoly ξ idx.1).eval x * (FiniteElement.nodalPoly η idx.2.1).eval y *
    (FiniteElement.nodalPoly τ idx.2.2).eval t

/-- Unapplied definitional unfolding of `psi0Basis`. -/
theorem psi0Basis_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (idx : PrimalNodeIdx N Nt) : psi0Basis ξ η τ idx = fun x y t ↦
      (FiniteElement.nodalPoly ξ idx.1).eval x * (FiniteElement.nodalPoly η idx.2.1).eval y *
        (FiniteElement.nodalPoly τ idx.2.2).eval t := by rfl

/-- Pointwise evaluation formula for `psi0Basis`. -/
@[simp, grind =]
theorem psi0Basis_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (idx : PrimalNodeIdx N Nt) (x y t : ℝ) : psi0Basis ξ η τ idx x y t =
      (FiniteElement.nodalPoly ξ idx.1).eval x * (FiniteElement.nodalPoly η idx.2.1).eval y *
        (FiniteElement.nodalPoly τ idx.2.2).eval t := by rfl

/-- Spectral expansion in the primal nodal basis $\Psi_0$. -/
noncomputable def psi0Expand {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (φ : PrimalNodeIdx N Nt → ℝ) (x y t : ℝ) : ℝ :=
  ∑ idx : PrimalNodeIdx N Nt, φ idx * psi0Basis ξ η τ idx x y t

/-- Unapplied definitional unfolding of `psi0Expand`. -/
theorem psi0Expand_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (φ : PrimalNodeIdx N Nt → ℝ) :
    psi0Expand ξ η τ φ = fun x y t ↦ ∑ idx, φ idx * psi0Basis ξ η τ idx x y t := by rfl

/-- Pointwise evaluation formula for `psi0Expand`. -/
@[simp, grind =]
theorem psi0Expand_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (φ : PrimalNodeIdx N Nt → ℝ) (x y t : ℝ) : psi0Expand ξ η τ φ x y t =
      ∑ idx : PrimalNodeIdx N Nt, φ idx * ((FiniteElement.nodalPoly ξ idx.1).eval x *
        (FiniteElement.nodalPoly η idx.2.1).eval y *
        (FiniteElement.nodalPoly τ idx.2.2).eval t) := by rfl

/-- Primal $\xi$-edge basis function $\Psi_1^\xi = e_i(\xi) h_j(\eta) h_k(\tau)$. -/
noncomputable def psi1XiBasis {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (idx : XiEdgeIdx N Nt) (x y t : ℝ) : ℝ :=
  (FiniteElement.edgePoly ξ idx.1).eval x * (FiniteElement.nodalPoly η idx.2.1).eval y *
    (FiniteElement.nodalPoly τ idx.2.2).eval t

/-- Unapplied definitional unfolding of `psi1XiBasis`. -/
theorem psi1XiBasis_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (idx : XiEdgeIdx N Nt) : psi1XiBasis ξ η τ idx = fun x y t ↦
      (FiniteElement.edgePoly ξ idx.1).eval x * (FiniteElement.nodalPoly η idx.2.1).eval y *
        (FiniteElement.nodalPoly τ idx.2.2).eval t := by rfl

/-- Pointwise evaluation formula for `psi1XiBasis`. -/
@[simp, grind =]
theorem psi1XiBasis_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (idx : XiEdgeIdx N Nt) (x y t : ℝ) : psi1XiBasis ξ η τ idx x y t =
      (FiniteElement.edgePoly ξ idx.1).eval x * (FiniteElement.nodalPoly η idx.2.1).eval y *
        (FiniteElement.nodalPoly τ idx.2.2).eval t := by rfl

/-- Spectral expansion in the primal $\xi$-edge basis $\Psi_1^\xi$. -/
noncomputable def psi1XiExpand {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (F : XiEdgeIdx N Nt → ℝ) (x y t : ℝ) : ℝ :=
  ∑ idx : XiEdgeIdx N Nt, F idx * psi1XiBasis ξ η τ idx x y t

/-- Unapplied definitional unfolding of `psi1XiExpand`. -/
theorem psi1XiExpand_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (F : XiEdgeIdx N Nt → ℝ) :
    psi1XiExpand ξ η τ F = fun x y t ↦ ∑ idx, F idx * psi1XiBasis ξ η τ idx x y t := by rfl

/-- Pointwise evaluation formula for `psi1XiExpand`. -/
@[simp, grind =]
theorem psi1XiExpand_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (F : XiEdgeIdx N Nt → ℝ) (x y t : ℝ) : psi1XiExpand ξ η τ F x y t =
      ∑ idx : XiEdgeIdx N Nt, F idx * ((FiniteElement.edgePoly ξ idx.1).eval x *
        (FiniteElement.nodalPoly η idx.2.1).eval y *
        (FiniteElement.nodalPoly τ idx.2.2).eval t) := by rfl

/-- Primal $\eta$-edge basis function $\Psi_1^\eta = h_i(\xi) e_j(\eta) h_k(\tau)$. -/
noncomputable def psi1EtaBasis {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (idx : EtaEdgeIdx N Nt) (x y t : ℝ) : ℝ :=
  (FiniteElement.nodalPoly ξ idx.1).eval x * (FiniteElement.edgePoly η idx.2.1).eval y *
    (FiniteElement.nodalPoly τ idx.2.2).eval t

/-- Unapplied definitional unfolding of `psi1EtaBasis`. -/
theorem psi1EtaBasis_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (idx : EtaEdgeIdx N Nt) : psi1EtaBasis ξ η τ idx = fun x y t ↦
      (FiniteElement.nodalPoly ξ idx.1).eval x * (FiniteElement.edgePoly η idx.2.1).eval y *
        (FiniteElement.nodalPoly τ idx.2.2).eval t := by rfl

/-- Pointwise evaluation formula for `psi1EtaBasis`. -/
@[simp, grind =]
theorem psi1EtaBasis_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (idx : EtaEdgeIdx N Nt) (x y t : ℝ) : psi1EtaBasis ξ η τ idx x y t =
      (FiniteElement.nodalPoly ξ idx.1).eval x * (FiniteElement.edgePoly η idx.2.1).eval y *
        (FiniteElement.nodalPoly τ idx.2.2).eval t := by rfl

/-- Spectral expansion in the primal $\eta$-edge basis $\Psi_1^\eta$. -/
noncomputable def psi1EtaExpand {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (F : EtaEdgeIdx N Nt → ℝ) (x y t : ℝ) : ℝ :=
  ∑ idx : EtaEdgeIdx N Nt, F idx * psi1EtaBasis ξ η τ idx x y t

/-- Unapplied definitional unfolding of `psi1EtaExpand`. -/
theorem psi1EtaExpand_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (F : EtaEdgeIdx N Nt → ℝ) :
    psi1EtaExpand ξ η τ F = fun x y t ↦ ∑ idx, F idx * psi1EtaBasis ξ η τ idx x y t := by rfl

/-- Pointwise evaluation formula for `psi1EtaExpand`. -/
@[simp, grind =]
theorem psi1EtaExpand_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (F : EtaEdgeIdx N Nt → ℝ) (x y t : ℝ) : psi1EtaExpand ξ η τ F x y t =
      ∑ idx : EtaEdgeIdx N Nt, F idx * ((FiniteElement.nodalPoly ξ idx.1).eval x *
        (FiniteElement.edgePoly η idx.2.1).eval y *
        (FiniteElement.nodalPoly τ idx.2.2).eval t) := by rfl

/-- Primal $\tau$-edge (velocity) basis function $\Psi_1^\tau = h_i(\xi) h_j(\eta) e_k(\tau)$. -/
noncomputable def psi1TauBasis {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (idx : TauEdgeIdx N Nt) (x y t : ℝ) : ℝ :=
  (FiniteElement.nodalPoly ξ idx.1).eval x * (FiniteElement.nodalPoly η idx.2.1).eval y *
    (FiniteElement.edgePoly τ idx.2.2).eval t

/-- Unapplied definitional unfolding of `psi1TauBasis`. -/
theorem psi1TauBasis_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (idx : TauEdgeIdx N Nt) : psi1TauBasis ξ η τ idx = fun x y t ↦
      (FiniteElement.nodalPoly ξ idx.1).eval x * (FiniteElement.nodalPoly η idx.2.1).eval y *
        (FiniteElement.edgePoly τ idx.2.2).eval t := by rfl

/-- Pointwise evaluation formula for `psi1TauBasis`. -/
@[simp, grind =]
theorem psi1TauBasis_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (idx : TauEdgeIdx N Nt) (x y t : ℝ) : psi1TauBasis ξ η τ idx x y t =
      (FiniteElement.nodalPoly ξ idx.1).eval x * (FiniteElement.nodalPoly η idx.2.1).eval y *
        (FiniteElement.edgePoly τ idx.2.2).eval t := by rfl

/-- Spectral expansion in the primal $\tau$-edge basis $\Psi_1^\tau$. -/
noncomputable def psi1TauExpand {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (V : TauEdgeIdx N Nt → ℝ) (x y t : ℝ) : ℝ :=
  ∑ idx : TauEdgeIdx N Nt, V idx * psi1TauBasis ξ η τ idx x y t

/-- Unapplied definitional unfolding of `psi1TauExpand`. -/
theorem psi1TauExpand_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (V : TauEdgeIdx N Nt → ℝ) :
    psi1TauExpand ξ η τ V = fun x y t ↦ ∑ idx, V idx * psi1TauBasis ξ η τ idx x y t := by rfl

/-- Pointwise evaluation formula for `psi1TauExpand`. -/
@[simp, grind =]
theorem psi1TauExpand_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (V : TauEdgeIdx N Nt → ℝ) (x y t : ℝ) : psi1TauExpand ξ η τ V x y t =
      ∑ idx : TauEdgeIdx N Nt, V idx * ((FiniteElement.nodalPoly ξ idx.1).eval x *
        (FiniteElement.nodalPoly η idx.2.1).eval y *
        (FiniteElement.edgePoly τ idx.2.2).eval t) := by rfl

/-- Dual $\xi$-normal surface basis $\widetilde{\Psi}_2^\xi =
\tilde{h}_i(\xi) \tilde{e}_j(\eta) \tilde{e}_k(\tau)$. -/
noncomputable def dualPsi2XiBasis {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (idx : XiEdgeIdx N Nt) (x y t : ℝ) : ℝ :=
  (FiniteElement.dualNodalPoly ξ idx.1).eval x * (FiniteElement.dualEdgePoly η idx.2.1).eval y *
    (FiniteElement.dualEdgePoly τ idx.2.2).eval t

/-- Unapplied definitional unfolding of `dualPsi2XiBasis`. -/
theorem dualPsi2XiBasis_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (idx : XiEdgeIdx N Nt) : dualPsi2XiBasis ξ η τ idx = fun x y t ↦
      (FiniteElement.dualNodalPoly ξ idx.1).eval x *
        (FiniteElement.dualEdgePoly η idx.2.1).eval y *
        (FiniteElement.dualEdgePoly τ idx.2.2).eval t := by rfl

/-- Pointwise evaluation formula for `dualPsi2XiBasis`. -/
@[simp, grind =]
theorem dualPsi2XiBasis_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (idx : XiEdgeIdx N Nt) (x y t : ℝ) : dualPsi2XiBasis ξ η τ idx x y t =
      (FiniteElement.dualNodalPoly ξ idx.1).eval x *
        (FiniteElement.dualEdgePoly η idx.2.1).eval y *
        (FiniteElement.dualEdgePoly τ idx.2.2).eval t := by rfl

/-- Spectral expansion in the dual $\xi$-normal surface basis $\widetilde{\Psi}_2^\xi$. -/
noncomputable def dualPsi2XiExpand {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (P : XiEdgeIdx N Nt → ℝ) (x y t : ℝ) : ℝ :=
  ∑ idx : XiEdgeIdx N Nt, P idx * dualPsi2XiBasis ξ η τ idx x y t

/-- Unapplied definitional unfolding of `dualPsi2XiExpand`. -/
theorem dualPsi2XiExpand_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (P : XiEdgeIdx N Nt → ℝ) :
    dualPsi2XiExpand ξ η τ P = fun x y t ↦ ∑ idx, P idx * dualPsi2XiBasis ξ η τ idx x y t := by
  rfl

/-- Pointwise evaluation formula for `dualPsi2XiExpand`. -/
@[simp, grind =]
theorem dualPsi2XiExpand_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (P : XiEdgeIdx N Nt → ℝ) (x y t : ℝ) : dualPsi2XiExpand ξ η τ P x y t =
      ∑ idx : XiEdgeIdx N Nt, P idx * ((FiniteElement.dualNodalPoly ξ idx.1).eval x *
        (FiniteElement.dualEdgePoly η idx.2.1).eval y *
        (FiniteElement.dualEdgePoly τ idx.2.2).eval t) := by rfl

/-- Dual $\eta$-normal surface basis $\widetilde{\Psi}_2^\eta =
\tilde{e}_i(\xi) \tilde{h}_j(\eta) \tilde{e}_k(\tau)$. -/
noncomputable def dualPsi2EtaBasis {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (idx : EtaEdgeIdx N Nt) (x y t : ℝ) : ℝ :=
  (FiniteElement.dualEdgePoly ξ idx.1).eval x * (FiniteElement.dualNodalPoly η idx.2.1).eval y *
    (FiniteElement.dualEdgePoly τ idx.2.2).eval t

/-- Unapplied definitional unfolding of `dualPsi2EtaBasis`. -/
theorem dualPsi2EtaBasis_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (idx : EtaEdgeIdx N Nt) : dualPsi2EtaBasis ξ η τ idx = fun x y t ↦
      (FiniteElement.dualEdgePoly ξ idx.1).eval x *
        (FiniteElement.dualNodalPoly η idx.2.1).eval y *
        (FiniteElement.dualEdgePoly τ idx.2.2).eval t := by rfl

/-- Pointwise evaluation formula for `dualPsi2EtaBasis`. -/
@[simp, grind =]
theorem dualPsi2EtaBasis_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (idx : EtaEdgeIdx N Nt) (x y t : ℝ) : dualPsi2EtaBasis ξ η τ idx x y t =
      (FiniteElement.dualEdgePoly ξ idx.1).eval x *
        (FiniteElement.dualNodalPoly η idx.2.1).eval y *
        (FiniteElement.dualEdgePoly τ idx.2.2).eval t := by rfl

/-- Spectral expansion in the dual $\eta$-normal surface basis $\widetilde{\Psi}_2^\eta$. -/
noncomputable def dualPsi2EtaExpand {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (P : EtaEdgeIdx N Nt → ℝ) (x y t : ℝ) : ℝ :=
  ∑ idx : EtaEdgeIdx N Nt, P idx * dualPsi2EtaBasis ξ η τ idx x y t

/-- Unapplied definitional unfolding of `dualPsi2EtaExpand`. -/
theorem dualPsi2EtaExpand_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (P : EtaEdgeIdx N Nt → ℝ) :
    dualPsi2EtaExpand ξ η τ P = fun x y t ↦ ∑ idx, P idx * dualPsi2EtaBasis ξ η τ idx x y t := by
  rfl

/-- Pointwise evaluation formula for `dualPsi2EtaExpand`. -/
@[simp, grind =]
theorem dualPsi2EtaExpand_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (P : EtaEdgeIdx N Nt → ℝ) (x y t : ℝ) : dualPsi2EtaExpand ξ η τ P x y t =
      ∑ idx : EtaEdgeIdx N Nt, P idx * ((FiniteElement.dualEdgePoly ξ idx.1).eval x *
        (FiniteElement.dualNodalPoly η idx.2.1).eval y *
        (FiniteElement.dualEdgePoly τ idx.2.2).eval t) := by rfl

/-- Dual $\tau$-normal spatial surface (momentum) basis $\widetilde{\Psi}_2^\tau =
\tilde{e}_i(\xi) \tilde{e}_j(\eta) \tilde{h}_k(\tau)$. -/
noncomputable def dualPsi2TauBasis {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (idx : TauEdgeIdx N Nt) (x y t : ℝ) : ℝ :=
  (FiniteElement.dualEdgePoly ξ idx.1).eval x * (FiniteElement.dualEdgePoly η idx.2.1).eval y *
    (FiniteElement.dualNodalPoly τ idx.2.2).eval t

/-- Unapplied definitional unfolding of `dualPsi2TauBasis`. -/
theorem dualPsi2TauBasis_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (idx : TauEdgeIdx N Nt) : dualPsi2TauBasis ξ η τ idx = fun x y t ↦
      (FiniteElement.dualEdgePoly ξ idx.1).eval x *
        (FiniteElement.dualEdgePoly η idx.2.1).eval y *
        (FiniteElement.dualNodalPoly τ idx.2.2).eval t := by rfl

/-- Pointwise evaluation formula for `dualPsi2TauBasis`. -/
@[simp, grind =]
theorem dualPsi2TauBasis_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (idx : TauEdgeIdx N Nt) (x y t : ℝ) : dualPsi2TauBasis ξ η τ idx x y t =
      (FiniteElement.dualEdgePoly ξ idx.1).eval x *
        (FiniteElement.dualEdgePoly η idx.2.1).eval y *
        (FiniteElement.dualNodalPoly τ idx.2.2).eval t := by rfl

/-- Spectral expansion in the dual $\tau$-normal spatial surface basis
$\widetilde{\Psi}_2^\tau$. -/
noncomputable def dualPsi2TauExpand {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (π : TauEdgeIdx N Nt → ℝ) (x y t : ℝ) : ℝ :=
  ∑ idx : TauEdgeIdx N Nt, π idx * dualPsi2TauBasis ξ η τ idx x y t

/-- Unapplied definitional unfolding of `dualPsi2TauExpand`. -/
theorem dualPsi2TauExpand_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (π : TauEdgeIdx N Nt → ℝ) :
    dualPsi2TauExpand ξ η τ π = fun x y t ↦ ∑ idx, π idx * dualPsi2TauBasis ξ η τ idx x y t := by
  rfl

/-- Pointwise evaluation formula for `dualPsi2TauExpand`. -/
@[simp, grind =]
theorem dualPsi2TauExpand_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (π : TauEdgeIdx N Nt → ℝ) (x y t : ℝ) : dualPsi2TauExpand ξ η τ π x y t =
      ∑ idx : TauEdgeIdx N Nt, π idx * ((FiniteElement.dualEdgePoly ξ idx.1).eval x *
        (FiniteElement.dualEdgePoly η idx.2.1).eval y *
        (FiniteElement.dualNodalPoly τ idx.2.2).eval t) := by rfl

/-- Two-dimensional spatial primal nodal basis function $h_i(\xi) h_j(\eta)$. -/
noncomputable def spatialPrimalBasis {N : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (idx : SpatialNodeIdx N) (x y : ℝ) : ℝ :=
  (FiniteElement.nodalPoly ξ idx.1).eval x * (FiniteElement.nodalPoly η idx.2).eval y

/-- Unapplied definitional unfolding of `spatialPrimalBasis`. -/
theorem spatialPrimalBasis_def {N : ℕ} (ξ η : Fin (N + 1) → ℝ) (idx : SpatialNodeIdx N) :
    spatialPrimalBasis ξ η idx = fun x y ↦
      (FiniteElement.nodalPoly ξ idx.1).eval x *
        (FiniteElement.nodalPoly η idx.2).eval y := by rfl

/-- Pointwise evaluation formula for `spatialPrimalBasis`. -/
@[simp, grind =]
theorem spatialPrimalBasis_apply {N : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (idx : SpatialNodeIdx N) (x y : ℝ) : spatialPrimalBasis ξ η idx x y =
      (FiniteElement.nodalPoly ξ idx.1).eval x *
        (FiniteElement.nodalPoly η idx.2).eval y := by rfl

/-- Spectral expansion in the 2D spatial primal nodal basis. -/
noncomputable def spatialPrimalExpand {N : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (u : SpatialNodeIdx N → ℝ) (x y : ℝ) : ℝ :=
  ∑ idx : SpatialNodeIdx N, u idx * spatialPrimalBasis ξ η idx x y

/-- Unapplied definitional unfolding of `spatialPrimalExpand`. -/
theorem spatialPrimalExpand_def {N : ℕ} (ξ η : Fin (N + 1) → ℝ) (u : SpatialNodeIdx N → ℝ) :
    spatialPrimalExpand ξ η u = fun x y ↦ ∑ idx, u idx * spatialPrimalBasis ξ η idx x y := by rfl

/-- Pointwise evaluation formula for `spatialPrimalExpand`. -/
@[simp, grind =]
theorem spatialPrimalExpand_apply {N : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (u : SpatialNodeIdx N → ℝ) (x y : ℝ) : spatialPrimalExpand ξ η u x y =
      ∑ idx : SpatialNodeIdx N,
        u idx * ((FiniteElement.nodalPoly ξ idx.1).eval x *
          (FiniteElement.nodalPoly η idx.2).eval y) := by rfl

/-- Two-dimensional spatial dual surface basis function $\tilde{e}_i(\xi) \tilde{e}_j(\eta)$. -/
noncomputable def spatialDualBasis {N : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (idx : SpatialNodeIdx N) (x y : ℝ) : ℝ :=
  (FiniteElement.dualEdgePoly ξ idx.1).eval x * (FiniteElement.dualEdgePoly η idx.2).eval y

/-- Unapplied definitional unfolding of `spatialDualBasis`. -/
theorem spatialDualBasis_def {N : ℕ} (ξ η : Fin (N + 1) → ℝ) (idx : SpatialNodeIdx N) :
    spatialDualBasis ξ η idx = fun x y ↦
      (FiniteElement.dualEdgePoly ξ idx.1).eval x *
        (FiniteElement.dualEdgePoly η idx.2).eval y := by rfl

/-- Pointwise evaluation formula for `spatialDualBasis`. -/
@[simp, grind =]
theorem spatialDualBasis_apply {N : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (idx : SpatialNodeIdx N) (x y : ℝ) : spatialDualBasis ξ η idx x y =
      (FiniteElement.dualEdgePoly ξ idx.1).eval x *
        (FiniteElement.dualEdgePoly η idx.2).eval y := by rfl

/-- Spectral expansion in the 2D spatial dual surface basis. -/
noncomputable def spatialDualExpand {N : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (p : SpatialNodeIdx N → ℝ) (x y : ℝ) : ℝ :=
  ∑ idx : SpatialNodeIdx N, p idx * spatialDualBasis ξ η idx x y

/-- Unapplied definitional unfolding of `spatialDualExpand`. -/
theorem spatialDualExpand_def {N : ℕ} (ξ η : Fin (N + 1) → ℝ) (p : SpatialNodeIdx N → ℝ) :
    spatialDualExpand ξ η p = fun x y ↦ ∑ idx, p idx * spatialDualBasis ξ η idx x y := by rfl

/-- Pointwise evaluation formula for `spatialDualExpand`. -/
@[simp, grind =]
theorem spatialDualExpand_apply {N : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (p : SpatialNodeIdx N → ℝ) (x y : ℝ) : spatialDualExpand ξ η p x y =
      ∑ idx : SpatialNodeIdx N,
        p idx * ((FiniteElement.dualEdgePoly ξ idx.1).eval x *
          (FiniteElement.dualEdgePoly η idx.2).eval y) := by rfl

/-! ### Reference-Element Iterated Integrals and Product Factorization -/

/-- Iterated spatial integral over the 2D reference square `[-1, 1]^2`. -/
noncomputable def spatialRefIntegral (g : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, g x y

/-- Unapplied definitional unfolding of `spatialRefIntegral`. -/
theorem spatialRefIntegral_def (g : ℝ → ℝ → ℝ) :
    spatialRefIntegral g = ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, g x y := by rfl

/-- Evaluation formula for `spatialRefIntegral`. -/
@[simp, grind =]
theorem spatialRefIntegral_apply (g : ℝ → ℝ → ℝ) :
    spatialRefIntegral g = ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, g x y := by rfl

/-- Iterated space-time integral over the 3D reference cube `[-1, 1]^3`. -/
noncomputable def spaceTimeRefIntegral (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, f x y t

/-- Unapplied definitional unfolding of `spaceTimeRefIntegral`. -/
theorem spaceTimeRefIntegral_def (f : ℝ → ℝ → ℝ → ℝ) : spaceTimeRefIntegral f =
    ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, f x y t := by rfl

/-- Evaluation formula for `spaceTimeRefIntegral`. -/
@[simp, grind =]
theorem spaceTimeRefIntegral_apply (f : ℝ → ℝ → ℝ → ℝ) : spaceTimeRefIntegral f =
    ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, f x y t := by rfl

/-- Separable product factorization for `spatialRefIntegral`. -/
theorem spatialRefIntegral_mul (fx fy : ℝ → ℝ) :
    spatialRefIntegral (fun x y ↦ fx x * fy y) =
      (∫ x in (-1 : ℝ)..1, fx x) * (∫ y in (-1 : ℝ)..1, fy y) := by
  simp only [spatialRefIntegral_apply, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const]

/-- Separable product factorization for `spaceTimeRefIntegral`. -/
theorem spaceTimeRefIntegral_mul (fx fy ft : ℝ → ℝ) :
    spaceTimeRefIntegral (fun x y t ↦ fx x * fy y * ft t) =
      (∫ x in (-1 : ℝ)..1, fx x) * (∫ y in (-1 : ℝ)..1, fy y) *
        (∫ t in (-1 : ℝ)..1, ft t) := by
  simp only [spaceTimeRefIntegral_apply, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const]

/-! ### 3D Nodal Properties, Derivative–Coboundary Identities, and Edge Integrals -/

/-- Partition-of-unity reproduction of constants by `spatialPrimalExpand`. -/
theorem spatialPrimalExpand_const {N : ℕ} {ξ η : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (c x y : ℝ) :
    spatialPrimalExpand ξ η (fun _ ↦ c) x y = c := by
  rw [spatialPrimalExpand_apply, Fintype.sum_prod_type]
  have hrow : ∀ i : Fin (N + 1),
      (∑ j : Fin (N + 1), c * ((FiniteElement.nodalPoly ξ i).eval x *
        (FiniteElement.nodalPoly η j).eval y)) =
        (c * (FiniteElement.nodalPoly ξ i).eval x) * nodalRecon1D η (fun _ ↦ 1) y := fun i ↦ by
    rw [nodalRecon1D_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hrow, nodalRecon1D_const hη 1 y, mul_one]
  exact nodalRecon1D_const hξ c x

/-- Partition-of-unity reproduction of constants by `psi0Expand`. -/
theorem psi0Expand_const {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (hτ : Function.Injective τ)
    (c x y t : ℝ) :
    psi0Expand ξ η τ (fun _ ↦ c) x y t = c := by
  calc psi0Expand ξ η τ (fun _ ↦ c) x y t
      = spatialPrimalExpand ξ η (fun _ ↦ c) x y := by
        rw [psi0Expand_apply, spatialPrimalExpand_apply, sum_prod3, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have h := nodalRecon1D_const hτ (c * ((FiniteElement.nodalPoly ξ i).eval x *
          (FiniteElement.nodalPoly η j).eval y)) t
        rw [nodalRecon1D_apply] at h
        exact (Finset.sum_congr rfl fun k _ ↦ by ring).trans h
    _ = c := spatialPrimalExpand_const hξ hη c x y

/-- Temporal slice trace of `psi0Expand` at node `τ k` reduces to `spatialPrimalExpand`. -/
theorem psi0Expand_at_tau {N Nt : ℕ} {τ : Fin (Nt + 1) → ℝ} (hτ : Function.Injective τ)
    (ξ η : Fin (N + 1) → ℝ) (φ : PrimalNodeIdx N Nt → ℝ) (k : Fin (Nt + 1)) (x y : ℝ) :
    psi0Expand ξ η τ φ x y (τ k) = spatialPrimalExpand ξ η (fun (i, j) ↦ φ (i, j, k)) x y := by
  rw [psi0Expand_apply, spatialPrimalExpand_apply, sum_prod3, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [FiniteElement.nodalPoly_eval hτ]

/-- Exact `x`-derivative coboundary identity for `psi0Expand` (`HasDerivAt` form). -/
theorem hasDerivAt_x_psi0Expand {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} (hξ : Function.Injective ξ)
    (φ : PrimalNodeIdx N Nt → ℝ) (x y t : ℝ) :
    HasDerivAt (fun s ↦ psi0Expand ξ η τ φ s y t)
      (psi1XiExpand ξ η τ (FiniteElement.tensorGrad φ).1 x y t) x := by
  let c : Fin (N + 1) → ℝ := fun i ↦ ∑ j : Fin (N + 1), ∑ k : Fin (Nt + 1),
    φ (i, j, k) * ((FiniteElement.nodalPoly η j).eval y * (FiniteElement.nodalPoly τ k).eval t)
  have hfun : (fun s ↦ psi0Expand ξ η τ φ s y t) = nodalRecon1D ξ c := by
    ext s
    rw [psi0Expand_apply, nodalRecon1D_apply, sum_prod3]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [c, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hval : edgeRecon1D ξ (FiniteElement.incidence1D N *ᵥ c) x =
      psi1XiExpand ξ η τ (FiniteElement.tensorGrad φ).1 x y t := by
    rw [edgeRecon1D_apply, psi1XiExpand_apply, sum_prod3]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [FiniteElement.incidence1D_mulVec, FiniteElement.tensorGrad_fst_apply, c,
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun, ← hval]
  exact hasDerivAt_nodalRecon1D hξ c x

/-- Exact `x`-derivative coboundary identity for `psi0Expand` (`deriv` form). -/
theorem deriv_x_psi0Expand {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} (hξ : Function.Injective ξ)
    (φ : PrimalNodeIdx N Nt → ℝ) (x y t : ℝ) :
    deriv (fun s ↦ psi0Expand ξ η τ φ s y t) x =
      psi1XiExpand ξ η τ (FiniteElement.tensorGrad φ).1 x y t :=
  (hasDerivAt_x_psi0Expand hξ φ x y t).deriv

/-- Exact `y`-derivative coboundary identity for `psi0Expand` (`HasDerivAt` form). -/
theorem hasDerivAt_y_psi0Expand {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} (hη : Function.Injective η)
    (φ : PrimalNodeIdx N Nt → ℝ) (x y t : ℝ) :
    HasDerivAt (fun s ↦ psi0Expand ξ η τ φ x s t)
      (psi1EtaExpand ξ η τ (FiniteElement.tensorGrad φ).2.1 x y t) y := by
  let c : Fin (N + 1) → ℝ := fun j ↦ ∑ i : Fin (N + 1), ∑ k : Fin (Nt + 1),
    φ (i, j, k) * ((FiniteElement.nodalPoly ξ i).eval x * (FiniteElement.nodalPoly τ k).eval t)
  have hfun : (fun s ↦ psi0Expand ξ η τ φ x s t) = nodalRecon1D η c := by
    ext s
    rw [psi0Expand_apply, nodalRecon1D_apply, sum_prod3_mid]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [c, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hval : edgeRecon1D η (FiniteElement.incidence1D N *ᵥ c) y =
      psi1EtaExpand ξ η τ (FiniteElement.tensorGrad φ).2.1 x y t := by
    rw [edgeRecon1D_apply, psi1EtaExpand_apply, sum_prod3_mid]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [FiniteElement.incidence1D_mulVec, FiniteElement.tensorGrad_snd_fst_apply, c,
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun, ← hval]
  exact hasDerivAt_nodalRecon1D hη c y

/-- Exact `y`-derivative coboundary identity for `psi0Expand` (`deriv` form). -/
theorem deriv_y_psi0Expand {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} (hη : Function.Injective η)
    (φ : PrimalNodeIdx N Nt → ℝ) (x y t : ℝ) :
    deriv (fun s ↦ psi0Expand ξ η τ φ x s t) y =
      psi1EtaExpand ξ η τ (FiniteElement.tensorGrad φ).2.1 x y t :=
  (hasDerivAt_y_psi0Expand hη φ x y t).deriv

/-- Exact `t`-derivative coboundary identity for `psi0Expand` (`HasDerivAt` form). -/
theorem hasDerivAt_t_psi0Expand {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} (hτ : Function.Injective τ)
    (φ : PrimalNodeIdx N Nt → ℝ) (x y t : ℝ) :
    HasDerivAt (fun s ↦ psi0Expand ξ η τ φ x y s)
      (psi1TauExpand ξ η τ (FiniteElement.tensorGrad φ).2.2 x y t) t := by
  let c : Fin (Nt + 1) → ℝ := fun k ↦ ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
    φ (i, j, k) * ((FiniteElement.nodalPoly ξ i).eval x * (FiniteElement.nodalPoly η j).eval y)
  have hfun : (fun s ↦ psi0Expand ξ η τ φ x y s) = nodalRecon1D τ c := by
    ext s
    rw [psi0Expand_apply, nodalRecon1D_apply, sum_prod3_last]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [c, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hval : edgeRecon1D τ (FiniteElement.incidence1D Nt *ᵥ c) t =
      psi1TauExpand ξ η τ (FiniteElement.tensorGrad φ).2.2 x y t := by
    rw [edgeRecon1D_apply, psi1TauExpand_apply, sum_prod3_last]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [FiniteElement.incidence1D_mulVec, FiniteElement.tensorGrad_snd_snd_apply, c,
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun, ← hval]
  exact hasDerivAt_nodalRecon1D hτ c t

/-- Exact `t`-derivative coboundary identity for `psi0Expand` (`deriv` form). -/
theorem deriv_t_psi0Expand {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} (hτ : Function.Injective τ)
    (φ : PrimalNodeIdx N Nt → ℝ) (x y t : ℝ) :
    deriv (fun s ↦ psi0Expand ξ η τ φ x y s) t =
      psi1TauExpand ξ η τ (FiniteElement.tensorGrad φ).2.2 x y t :=
  (hasDerivAt_t_psi0Expand hτ φ x y t).deriv

private lemma psi1TauExpand_node_xy {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (τ : Fin (Nt + 1) → ℝ)
    (V : TauEdgeIdx N Nt → ℝ) (i j : Fin (N + 1)) (s : ℝ) :
    psi1TauExpand ξ η τ V (ξ i) (η j) s = edgeRecon1D τ (fun k ↦ V (i, j, k)) s := by
  rw [psi1TauExpand_apply, edgeRecon1D_apply, sum_prod3]
  simp [FiniteElement.nodalPoly_eval hξ, FiniteElement.nodalPoly_eval hη]

/-- Temporal edge histopolation identity for `psi1TauExpand` along
`(ξ i, η j) × [τ_k, τ_{k+1}]`. -/
theorem integral_psi1TauExpand_edge {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (V : TauEdgeIdx N Nt → ℝ) (i j : Fin (N + 1)) (k : Fin Nt) :
    ∫ s in τ k.castSucc..τ k.succ, psi1TauExpand ξ η τ V (ξ i) (η j) s = V (i, j, k) := by
  simp_rw [psi1TauExpand_node_xy hξ hη τ V i j]
  exact integral_edgeRecon1D_subinterval hτ (fun k' ↦ V (i, j, k')) k

/-- Temporal edge integral of `(tensorGrad φ).2.2` equals
`φ (i, j, k.succ) - φ (i, j, k.castSucc)`. -/
theorem integral_psi1TauExpand_tensorGrad_edge {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (φ : PrimalNodeIdx N Nt → ℝ) (i j : Fin (N + 1)) (k : Fin Nt) :
    ∫ s in τ k.castSucc..τ k.succ,
        psi1TauExpand ξ η τ (FiniteElement.tensorGrad φ).2.2 (ξ i) (η j) s =
      φ (i, j, k.succ) - φ (i, j, k.castSucc) := by
  rw [integral_psi1TauExpand_edge hξ hη hτ]; rfl

/-- Spatial $\xi$-edge histopolation identity for `psi1XiExpand` along
`[ξ_i, ξ_{i+1}] × (η j, τ k)`. -/
theorem integral_psi1XiExpand_edge {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (F : XiEdgeIdx N Nt → ℝ)
    (i : Fin N) (j : Fin (N + 1)) (k : Fin (Nt + 1)) :
    ∫ s in ξ i.castSucc..ξ i.succ, psi1XiExpand ξ η τ F s (η j) (τ k) = F (i, j, k) := by
  have hslice : ∀ s : ℝ, psi1XiExpand ξ η τ F s (η j) (τ k) =
      edgeRecon1D ξ (fun i' ↦ F (i', j, k)) s := fun s ↦ by
    rw [psi1XiExpand_apply, edgeRecon1D_apply, sum_prod3]
    simp [FiniteElement.nodalPoly_eval hη, FiniteElement.nodalPoly_eval hτ]
  simp_rw [hslice]
  exact integral_edgeRecon1D_subinterval hξ (fun i' ↦ F (i', j, k)) i

/-- Spatial $\xi$-edge integral of `(tensorGrad φ).1` equals
`φ (i.succ, j, k) - φ (i.castSucc, j, k)`. -/
theorem integral_psi1XiExpand_tensorGrad_edge {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (φ : PrimalNodeIdx N Nt → ℝ)
    (i : Fin N) (j : Fin (N + 1)) (k : Fin (Nt + 1)) :
    ∫ s in ξ i.castSucc..ξ i.succ,
        psi1XiExpand ξ η τ (FiniteElement.tensorGrad φ).1 s (η j) (τ k) =
      φ (i.succ, j, k) - φ (i.castSucc, j, k) := by
  rw [integral_psi1XiExpand_edge hξ hη hτ]; rfl

/-- Spatial $\eta$-edge histopolation identity for `psi1EtaExpand` along
`ξ i × [η_j, η_{j+1}] × τ k`. -/
theorem integral_psi1EtaExpand_edge {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (F : EtaEdgeIdx N Nt → ℝ)
    (i : Fin (N + 1)) (j : Fin N) (k : Fin (Nt + 1)) :
    ∫ s in η j.castSucc..η j.succ, psi1EtaExpand ξ η τ F (ξ i) s (τ k) = F (i, j, k) := by
  have hslice : ∀ s : ℝ, psi1EtaExpand ξ η τ F (ξ i) s (τ k) =
      edgeRecon1D η (fun j' ↦ F (i, j', k)) s := fun s ↦ by
    rw [psi1EtaExpand_apply, edgeRecon1D_apply, sum_prod3_mid]
    simp [FiniteElement.nodalPoly_eval hξ, FiniteElement.nodalPoly_eval hτ]
  simp_rw [hslice]
  exact integral_edgeRecon1D_subinterval hη (fun j' ↦ F (i, j', k)) j

/-- Spatial $\eta$-edge integral of `(tensorGrad φ).2.1` equals
`φ (i, j.succ, k) - φ (i, j.castSucc, k)`. -/
theorem integral_psi1EtaExpand_tensorGrad_edge {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (φ : PrimalNodeIdx N Nt → ℝ)
    (i : Fin (N + 1)) (j : Fin N) (k : Fin (Nt + 1)) :
    ∫ s in η j.castSucc..η j.succ,
        psi1EtaExpand ξ η τ (FiniteElement.tensorGrad φ).2.1 (ξ i) s (τ k) =
      φ (i, j.succ, k) - φ (i, j.castSucc, k) := by
  rw [integral_psi1EtaExpand_edge hξ hη hτ]; rfl

/-! ### 2D Spatial and 3D Space-Time Biorthogonality and Temporal Degree Elevation -/

private lemma integral_biorthogonal_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {Φ Ψ : ι → ℝ[X]}
    (h : ∀ i j : ι, ∫ x in (-1 : ℝ)..1, (Φ i).eval x * (Ψ j).eval x = if i = j then 1 else 0)
    (α β : ι → ℝ) :
    ∫ x in (-1 : ℝ)..1, (∑ i : ι, α i * (Φ i).eval x) * (∑ j : ι, β j * (Ψ j).eval x) =
      ∑ i : ι, α i * β i := by
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral_sum_univ (-1) 1
    (fun i x ↦ (α i * (Φ i).eval x) * (∑ j : ι, β j * (Ψ j).eval x))
    fun i ↦ (continuous_const.mul (poly_eval_continuous (Φ i))).mul (continuous_sum_mul_eval β Ψ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral_sum_univ (-1) 1
    (fun j x ↦ α i * (Φ i).eval x * (β j * (Ψ j).eval x))
    fun j ↦ (continuous_const.mul (poly_eval_continuous (Φ i))).mul
      (continuous_const.mul (poly_eval_continuous (Ψ j)))]
  have hterm : ∀ j : ι, ∫ x in (-1 : ℝ)..1, α i * (Φ i).eval x * (β j * (Ψ j).eval x) =
      (α i * β j) * (if i = j then 1 else 0) := fun j ↦ by
    have hmul : (fun x : ℝ ↦ α i * (Φ i).eval x * (β j * (Ψ j).eval x)) =
        fun x : ℝ ↦ (α i * β j) * ((Φ i).eval x * (Ψ j).eval x) := by ext x; ring
    rw [hmul, intervalIntegral.integral_const_mul, h i j]
  simp_rw [hterm]
  simp

private lemma spatialRefIntegral_tensor2_biorthogonal {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {Φ₁ Ψ₁ : ι₁ → ℝ[X]} {Φ₂ Ψ₂ : ι₂ → ℝ[X]}
    (h₁ : ∀ i j : ι₁, ∫ x in (-1 : ℝ)..1, (Φ₁ i).eval x * (Ψ₁ j).eval x = if i = j then 1 else 0)
    (h₂ : ∀ i j : ι₂, ∫ y in (-1 : ℝ)..1, (Φ₂ i).eval y * (Ψ₂ j).eval y = if i = j then 1 else 0)
    (u v : ι₁ × ι₂ → ℝ) :
    spatialRefIntegral (fun x y ↦
      (∑ idx : ι₁ × ι₂, u idx * ((Φ₁ idx.1).eval x * (Φ₂ idx.2).eval y)) *
      (∑ idx : ι₁ × ι₂, v idx * ((Ψ₁ idx.1).eval x * (Ψ₂ idx.2).eval y))) = u ⬝ᵥ v := by
  have hdecomp : ∀ (w : ι₁ × ι₂ → ℝ) (A : ι₁ → ℝ[X]) (B : ι₂ → ℝ[X]) (x y : ℝ),
      (∑ idx : ι₁ × ι₂, w idx * ((A idx.1).eval x * (B idx.2).eval y)) =
        ∑ j : ι₂, (∑ i : ι₁, w (i, j) * (A i).eval x) * (B j).eval y := fun w A B x y ↦ by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [spatialRefIntegral_apply]
  simp_rw [hdecomp u Φ₁ Φ₂, hdecomp v Ψ₁ Ψ₂, integral_biorthogonal_sum h₂]
  rw [intervalIntegral_sum_univ (-1) 1
    (fun j x ↦ (∑ i : ι₁, u (i, j) * (Φ₁ i).eval x) * (∑ i : ι₁, v (i, j) * (Ψ₁ i).eval x))
    fun j ↦ (continuous_sum_mul_eval (fun i ↦ u (i, j)) Φ₁).mul
      (continuous_sum_mul_eval (fun i ↦ v (i, j)) Ψ₁)]
  simp_rw [integral_biorthogonal_sum h₁]
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]

private lemma spaceTimeRefIntegral_tensor3_biorthogonal {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    {Φ₁ Ψ₁ : ι₁ → ℝ[X]} {Φ₂ Ψ₂ : ι₂ → ℝ[X]} {Φ₃ Ψ₃ : ι₃ → ℝ[X]}
    (h₁ : ∀ i j : ι₁, ∫ x in (-1 : ℝ)..1, (Φ₁ i).eval x * (Ψ₁ j).eval x = if i = j then 1 else 0)
    (h₂ : ∀ i j : ι₂, ∫ y in (-1 : ℝ)..1, (Φ₂ i).eval y * (Ψ₂ j).eval y = if i = j then 1 else 0)
    (h₃ : ∀ i j : ι₃, ∫ t in (-1 : ℝ)..1, (Φ₃ i).eval t * (Ψ₃ j).eval t = if i = j then 1 else 0)
    (u v : ι₁ × ι₂ × ι₃ → ℝ) :
    spaceTimeRefIntegral (fun x y t ↦
      (∑ idx : ι₁ × ι₂ × ι₃,
        u idx * ((Φ₁ idx.1).eval x * (Φ₂ idx.2.1).eval y * (Φ₃ idx.2.2).eval t)) *
      (∑ idx : ι₁ × ι₂ × ι₃,
        v idx * ((Ψ₁ idx.1).eval x * (Ψ₂ idx.2.1).eval y * (Ψ₃ idx.2.2).eval t))) =
      u ⬝ᵥ v := by
  have h2d : ∀ (w : ι₁ × ι₂ → ℝ) (A : ι₁ → ℝ[X]) (B : ι₂ → ℝ[X]) (x y : ℝ),
      (∑ ij : ι₁ × ι₂, w ij * ((A ij.1).eval x * (B ij.2).eval y)) =
        ∑ j : ι₂, (∑ i : ι₁, w (i, j) * (A i).eval x) * (B j).eval y := fun w A B x y ↦ by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdecomp : ∀ (w : ι₁ × ι₂ × ι₃ → ℝ) (A : ι₁ → ℝ[X]) (B : ι₂ → ℝ[X])
      (D : ι₃ → ℝ[X]) (x y t : ℝ),
      (∑ idx : ι₁ × ι₂ × ι₃,
        w idx * ((A idx.1).eval x * (B idx.2.1).eval y * (D idx.2.2).eval t)) =
        ∑ k : ι₃,
          (∑ ij : ι₁ × ι₂, w (ij.1, ij.2, k) * ((A ij.1).eval x * (B ij.2).eval y)) *
            (D k).eval t := fun w A B D x y t ↦ by
    rw [sum_prod3_last]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcont_y : ∀ (w : ι₁ × ι₂ → ℝ) (A : ι₁ → ℝ[X]) (B : ι₂ → ℝ[X]) (x : ℝ),
      Continuous fun y : ℝ ↦ ∑ ij : ι₁ × ι₂, w ij * ((A ij.1).eval x * (B ij.2).eval y) := by
    intro w A B x
    have heq : (fun y : ℝ ↦ ∑ ij : ι₁ × ι₂, w ij * ((A ij.1).eval x * (B ij.2).eval y)) =
        fun y : ℝ ↦ ∑ j : ι₂, (∑ i : ι₁, w (i, j) * (A i).eval x) * (B j).eval y := by
      ext y; exact h2d w A B x y
    rw [heq]
    exact continuous_sum_mul_eval _ B
  rw [spaceTimeRefIntegral_apply]
  simp_rw [hdecomp u Φ₁ Φ₂ Φ₃, hdecomp v Ψ₁ Ψ₂ Ψ₃, integral_biorthogonal_sum h₃]
  have hy : ∀ x : ℝ,
      (∫ y in (-1 : ℝ)..1, ∑ k : ι₃,
        (∑ ij : ι₁ × ι₂, u (ij.1, ij.2, k) * ((Φ₁ ij.1).eval x * (Φ₂ ij.2).eval y)) *
        (∑ ij : ι₁ × ι₂, v (ij.1, ij.2, k) * ((Ψ₁ ij.1).eval x * (Ψ₂ ij.2).eval y))) =
      ∑ k : ι₃, ∫ y in (-1 : ℝ)..1,
        (∑ ij : ι₁ × ι₂, u (ij.1, ij.2, k) * ((Φ₁ ij.1).eval x * (Φ₂ ij.2).eval y)) *
        (∑ ij : ι₁ × ι₂, v (ij.1, ij.2, k) * ((Ψ₁ ij.1).eval x * (Ψ₂ ij.2).eval y)) := fun x ↦
    intervalIntegral_sum_univ (-1) 1
      (fun k y ↦ (∑ ij : ι₁ × ι₂, u (ij.1, ij.2, k) * ((Φ₁ ij.1).eval x * (Φ₂ ij.2).eval y)) *
        (∑ ij : ι₁ × ι₂, v (ij.1, ij.2, k) * ((Ψ₁ ij.1).eval x * (Ψ₂ ij.2).eval y)))
      fun k ↦ (hcont_y _ Φ₁ Φ₂ x).mul (hcont_y _ Ψ₁ Ψ₂ x)
  simp_rw [hy]
  have hx_cont : ∀ k : ι₃, Continuous fun x : ℝ ↦
      ∫ y in (-1 : ℝ)..1,
        (∑ ij : ι₁ × ι₂, u (ij.1, ij.2, k) * ((Φ₁ ij.1).eval x * (Φ₂ ij.2).eval y)) *
        (∑ ij : ι₁ × ι₂, v (ij.1, ij.2, k) * ((Ψ₁ ij.1).eval x * (Ψ₂ ij.2).eval y)) := by
    intro k
    have heq : (fun x : ℝ ↦ ∫ y in (-1 : ℝ)..1,
        (∑ ij : ι₁ × ι₂, u (ij.1, ij.2, k) * ((Φ₁ ij.1).eval x * (Φ₂ ij.2).eval y)) *
        (∑ ij : ι₁ × ι₂, v (ij.1, ij.2, k) * ((Ψ₁ ij.1).eval x * (Ψ₂ ij.2).eval y))) =
        fun x : ℝ ↦ ∑ j : ι₂,
          (∑ i : ι₁, u (i, j, k) * (Φ₁ i).eval x) *
          (∑ i : ι₁, v (i, j, k) * (Ψ₁ i).eval x) := by
      ext x
      simp_rw [h2d (fun ij ↦ u (ij.1, ij.2, k)) Φ₁ Φ₂ x,
        h2d (fun ij ↦ v (ij.1, ij.2, k)) Ψ₁ Ψ₂ x]
      exact integral_biorthogonal_sum h₂ _ _
    rw [heq]
    exact continuous_sum_univ fun j ↦
      (continuous_sum_mul_eval _ Φ₁).mul (continuous_sum_mul_eval _ Ψ₁)
  rw [intervalIntegral_sum_univ (-1) 1
    (fun k x ↦ ∫ y in (-1 : ℝ)..1,
      (∑ ij : ι₁ × ι₂, u (ij.1, ij.2, k) * ((Φ₁ ij.1).eval x * (Φ₂ ij.2).eval y)) *
      (∑ ij : ι₁ × ι₂, v (ij.1, ij.2, k) * ((Ψ₁ ij.1).eval x * (Ψ₂ ij.2).eval y))) hx_cont]
  simp_rw [← spatialRefIntegral_apply, spatialRefIntegral_tensor2_biorthogonal h₁ h₂]
  rw [dotProduct, sum_prod3_last]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dotProduct, Fintype.sum_prod_type]

/-- Exact Euclidean dot-product pairing on `[-1, 1]^3` between `psi1TauExpand` and
`dualPsi2TauExpand`. -/
theorem spaceTimeRefIntegral_psi1Tau_mul_dualPsi2Tau {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (hτ : Function.Injective τ)
    (V π : TauEdgeIdx N Nt → ℝ) :
    spaceTimeRefIntegral (fun x y t ↦
      psi1TauExpand ξ η τ V x y t * dualPsi2TauExpand ξ η τ π x y t) = V ⬝ᵥ π :=
  spaceTimeRefIntegral_tensor3_biorthogonal
    (FiniteElement.integral_nodalPoly_mul_dualEdgePoly hξ)
    (FiniteElement.integral_nodalPoly_mul_dualEdgePoly hη)
    (FiniteElement.integral_edgePoly_mul_dualNodalPoly hτ) V π

/-- Metric-free temporal derivative duality pairing on `[-1, 1]^3`: pairing `∂_t (psi0Expand φ)`
against `dualPsi2TauExpand π` reduces to `(FiniteElement.tensorGrad φ).2.2 ⬝ᵥ π`. -/
theorem spaceTimeRefIntegral_deriv_t_psi0_mul_dualPsi2Tau {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (hτ : Function.Injective τ)
    (φ : PrimalNodeIdx N Nt → ℝ) (π : TauEdgeIdx N Nt → ℝ) :
    spaceTimeRefIntegral (fun x y t ↦
      deriv (fun s ↦ psi0Expand ξ η τ φ x y s) t * dualPsi2TauExpand ξ η τ π x y t) =
      (FiniteElement.tensorGrad φ).2.2 ⬝ᵥ π := by
  simp_rw [deriv_t_psi0Expand hτ φ]
  exact spaceTimeRefIntegral_psi1Tau_mul_dualPsi2Tau hξ hη hτ _ π

/-- Exact Euclidean dot-product pairing on `[-1, 1]^3` between `psi1XiExpand` and
`dualPsi2XiExpand`. -/
theorem spaceTimeRefIntegral_psi1Xi_mul_dualPsi2Xi {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (hτ : Function.Injective τ)
    (F P : XiEdgeIdx N Nt → ℝ) :
    spaceTimeRefIntegral (fun x y t ↦
      psi1XiExpand ξ η τ F x y t * dualPsi2XiExpand ξ η τ P x y t) = F ⬝ᵥ P :=
  spaceTimeRefIntegral_tensor3_biorthogonal
    (FiniteElement.integral_edgePoly_mul_dualNodalPoly hξ)
    (FiniteElement.integral_nodalPoly_mul_dualEdgePoly hη)
    (FiniteElement.integral_nodalPoly_mul_dualEdgePoly hτ) F P

/-- Exact Euclidean dot-product pairing on `[-1, 1]^3` between `psi1EtaExpand` and
`dualPsi2EtaExpand`. -/
theorem spaceTimeRefIntegral_psi1Eta_mul_dualPsi2Eta {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (hτ : Function.Injective τ)
    (F P : EtaEdgeIdx N Nt → ℝ) :
    spaceTimeRefIntegral (fun x y t ↦
      psi1EtaExpand ξ η τ F x y t * dualPsi2EtaExpand ξ η τ P x y t) = F ⬝ᵥ P :=
  spaceTimeRefIntegral_tensor3_biorthogonal
    (FiniteElement.integral_nodalPoly_mul_dualEdgePoly hξ)
    (FiniteElement.integral_edgePoly_mul_dualNodalPoly hη)
    (FiniteElement.integral_nodalPoly_mul_dualEdgePoly hτ) F P

/-- Exact Euclidean dot-product pairing on `[-1, 1]^2` between `spatialPrimalExpand` and
`spatialDualExpand`. -/
theorem spatialRefIntegral_primal_mul_dual {N : ℕ} {ξ η : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (u p : SpatialNodeIdx N → ℝ) :
    spatialRefIntegral (fun x y ↦
      spatialPrimalExpand ξ η u x y * spatialDualExpand ξ η p x y) = u ⬝ᵥ p :=
  spatialRefIntegral_tensor2_biorthogonal
    (FiniteElement.integral_nodalPoly_mul_dualEdgePoly hξ)
    (FiniteElement.integral_nodalPoly_mul_dualEdgePoly hη) u p

/-- Total spatial integral of `spatialDualExpand ξ η p` over `[-1, 1]^2` equals `∑ idx, p idx`. -/
theorem spatialRefIntegral_dual_eq_sum {N : ℕ} {ξ η : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (p : SpatialNodeIdx N → ℝ) :
    spatialRefIntegral (spatialDualExpand ξ η p) = ∑ idx : SpatialNodeIdx N, p idx := by
  have heq : spatialDualExpand ξ η p =
      fun x y ↦ spatialPrimalExpand ξ η (fun _ ↦ 1) x y * spatialDualExpand ξ η p x y := by
    ext x y; rw [spatialPrimalExpand_const hξ hη 1 x y, one_mul]
  rw [heq, spatialRefIntegral_primal_mul_dual hξ hη]
  simp [dotProduct]

/-- Three-dimensional temporal degree elevation: sampling `psi1TauExpand ξ η τ V` at the primal
space-time nodes `(ξ i, η j, τ k)` and expanding in `psi0Expand` reproduces `psi1TauExpand`
identically. -/
theorem psi0Expand_sample_psi1TauExpand {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (V : TauEdgeIdx N Nt → ℝ) (x y t : ℝ) :
    psi0Expand ξ η τ (fun (i, j, k) ↦ psi1TauExpand ξ η τ V (ξ i) (η j) (τ k)) x y t =
      psi1TauExpand ξ η τ V x y t := by
  rw [psi0Expand_apply, psi1TauExpand_apply, sum_prod3, sum_prod3]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [psi1TauExpand_node_xy hξ hη τ V i j]
  have hlhs :
      (∑ k : Fin (Nt + 1), edgeRecon1D τ (fun k' ↦ V (i, j, k')) (τ k) *
        ((FiniteElement.nodalPoly ξ i).eval x * (FiniteElement.nodalPoly η j).eval y *
          (FiniteElement.nodalPoly τ k).eval t)) =
      ((FiniteElement.nodalPoly ξ i).eval x * (FiniteElement.nodalPoly η j).eval y) *
        nodalRecon1D τ (fun k ↦ edgeRecon1D τ (fun k' ↦ V (i, j, k')) (τ k)) t := by
    rw [nodalRecon1D_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hrhs :
      (∑ k : Fin Nt, V (i, j, k) *
        ((FiniteElement.nodalPoly ξ i).eval x * (FiniteElement.nodalPoly η j).eval y *
          (FiniteElement.edgePoly τ k).eval t)) =
      ((FiniteElement.nodalPoly ξ i).eval x * (FiniteElement.nodalPoly η j).eval y) *
        edgeRecon1D τ (fun k' ↦ V (i, j, k')) t := by
    rw [edgeRecon1D_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlhs, hrhs, edgeRecon1D_degree_elevation hτ]

/-- Canonical Gauss–Lobatto–Legendre specialization confirming joint satisfiability of the
injectivity hypotheses and exact space-time coboundary pairing on `FiniteElement.symmGLLNodes`. -/
theorem symmGLLNodes_spaceTime_pairing (N Nt : ℕ)
    (φ : PrimalNodeIdx N Nt → ℝ) (π : TauEdgeIdx N Nt → ℝ) :
    let ξ := FiniteElement.symmGLLNodes N
    let τ := FiniteElement.symmGLLNodes Nt
    spaceTimeRefIntegral (fun x y t ↦
      deriv (fun s ↦ psi0Expand ξ ξ τ φ x y s) t * dualPsi2TauExpand ξ ξ τ π x y t) =
      (FiniteElement.tensorGrad φ).2.2 ⬝ᵥ π :=
  spaceTimeRefIntegral_deriv_t_psi0_mul_dualPsi2Tau
    (FiniteElement.injective_symmGLLNodes N)
    (FiniteElement.injective_symmGLLNodes N)
    (FiniteElement.injective_symmGLLNodes Nt) φ π

end Papers.arxiv_2512_08841
