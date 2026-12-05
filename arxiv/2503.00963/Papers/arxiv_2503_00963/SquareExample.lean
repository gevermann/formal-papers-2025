module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Mohammadi, Alvise Sommariva, Marco
   Vianello, "Unisolvence of randomized MultiQuadric Kansa collocation for convection-diffusion
   with mixed boundary conditions", arXiv:2503.00963, https://arxiv.org/abs/2503.00963. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.Probability.Density
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2503_00963.OperatorsAndRBF
public import Papers.arxiv_2503_00963.Unisolvence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Topology.Order.OrderClosed
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Planar Unit Square Benchmark, Uniform Collocation Grid, and Trial RMSE

Formalizes the planar unit-square benchmark setup, manufactured reference solution, lexicographic
uniform collocation grid, trial-averaged geometric mean RMSE, and intended-domain instantiation of
almost sure unisolvence from Section 3 of Mohammadi, Sommariva, and Vianello, *Unisolvence of
randomized MultiQuadric Kansa collocation for convection-diffusion with mixed boundary conditions*
(`arXiv:2503.00963`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_00963.unitSquareDomain`, `squareDirichletBoundary`,
  `squareNeumannBoundary`, `squareOutwardNormal`: open unit square $\Omega = (0, 1)^2$ (open,
  connected, bounded), disjoint boundary split $\partial\Omega = \Gamma_1 \cup \Gamma_2$, and
  outward unit normal along $\Gamma_2$.
* `Papers.arxiv_2503_00963.squareRefSol`, `squareRefForcing`, `squareRefBoundaryDatum`: smooth
  manufactured solution $u(x_1, x_2) = \sin(2\pi x_1) + \cos(2\pi x_2)$ with exact $\nabla u$,
  $\Delta u$, $\mathcal{L}u$, $\partial_\nu u$, $\mathcal{B}u$, and classical solution proof.
* `Papers.arxiv_2503_00963.squareInteriorGrid`, `squareBoundaryGrid`, `squareGridPoints`:
  uniform $(m + 1) \times (m + 1)$ grid on $[0, 1]^2$ with $(m - 1)^2$ interior nodes then $4m$
  boundary nodes in lexicographic order.
* `Papers.arxiv_2503_00963.collocationRMSE`, `geometricMeanRMSE`: collocation RMSE and trial
  geometric mean (`geometricMeanRMSE_pow_eq_prod`, `geometricMeanRMSE_eq_ten_rpow_logb`).
* `Papers.arxiv_2503_00963.ae_isUnit_det_kansaMatrix_unitSquare`,
  `perturbedUniform_unisolvence_unitSquare`, `unitSquare_table1_example`: intended-domain
  instantiation of Theorem 1 on $\Omega = (0, 1)^2$ with uniform grid collocation and local uniform
  random perturbation centers.

## Source correspondence

* Section 3, domain and mixed boundary (`main.tex`, lines 201–202,
  209–214): `unitSquareDomain`, `isOpen_unitSquareDomain`, `isConnected_unitSquareDomain`,
  `isBounded_unitSquareDomain`, `squareDirichletBoundary`, `squareNeumannBoundary`,
  `disjoint_squareBoundary`, `closure_unitSquareDomain_eq`, `frontier_unitSquareDomain_eq`,
  `squareOutwardNormal`.
* Section 3, manufactured solution (`main.tex`, lines 215–217):
  `squareRefSol`, `contDiff_squareRefSol`, `gradient_squareRefSol`, `laplacian_squareRefSol`,
  `convectionDiffusionOp_squareRefSol`, `normalDeriv_squareRefSol_eq_zero`,
  `mixedBoundaryOp_squareRefSol_of_mem_dirichlet`, `mixedBoundaryOp_squareRefSol_of_mem_neumann`,
  `squareRefForcing`, `squareRefBoundaryDatum`, `isClassicalConvectionDiffusionSol_squareRefSol`.
* Section 3, uniform grid (`main.tex`, lines 203, 229, 246–253):
  `squareInteriorGrid`, `squareBoundaryGrid`, `squareGridPoints`, `card_squareInteriorGrid`,
  `card_squareBoundaryGrid`, `injective_squareGridPoints`, `range_squareGridPoints`,
  `squareGridPoints_mem_domain`, `squareGridPoints_mem_frontier`,
  `squareGridPoints_interior_lex`, `squareGridPoints_boundary_lex`,
  `exists_squareGridPoints_interior`, `exists_squareGridPoints_dirichlet`,
  `exists_squareGridPoints_neumann`.
* Section 3, RMSE geometric mean (`main.tex`, lines 204–207):
  `collocationRMSE`, `collocationRMSE_nonneg`, `collocationRMSE_self`, `geometricMeanRMSE`,
  `geometricMeanRMSE_pow_eq_prod`, `geometricMeanRMSE_eq_ten_rpow_logb`.
* Section 3, unit-square randomized collocation instantiation
  (`main.tex`, lines 200–217, 246–267):
  `ae_isUnit_det_kansaMatrix_unitSquare`, `perturbedUniform_unisolvence_unitSquare`,
  `unitSquare_table1_example`.

## Formalization Notes

* Section 3 (`main.tex`, lines 204–205) states the metric in prose
  as the geometric mean of trial RMSEs, yet writes $\exp\bigl(\frac{1}{m} \sum_{l=1}^m \log_{10}
  (\mathrm{RMSE}_l)\bigr)$, pairing base-$e$ exponential with base-$10$ logarithm instead of
  $\exp\bigl(\frac{1}{m}\sum_{l=1}^m \ln(\mathrm{RMSE}_l)\bigr)$ or $10^{\frac{1}{m}\sum_{l=1}^m
  \log_{10}(\mathrm{RMSE}_l)}$ (`exp_mean_logb_ten_ne_geometricMeanRMSE`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_00963

open Filter InnerProductSpace Laplacian MeasureTheory ProbabilityTheory Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### Planar Unit Square Domain and Mixed Boundary Splitting -/

section UnitSquare

/-- Open planar unit square domain $\Omega = (0, 1)^2 \subset \mathbb{R}^2$. -/
def unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {P | P.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ P.ofLp 1 ∈ Set.Ioo (0 : ℝ) 1}

theorem unitSquareDomain_def :
    unitSquareDomain = {P : EuclideanSpace ℝ (Fin 2) |
      P.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ P.ofLp 1 ∈ Set.Ioo (0 : ℝ) 1} := by rfl

@[simp, grind =]
theorem mem_unitSquareDomain_iff (P : EuclideanSpace ℝ (Fin 2)) :
    P ∈ unitSquareDomain ↔ P.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ P.ofLp 1 ∈ Set.Ioo (0 : ℝ) 1 := by rfl

private def squarePiOpen : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1

private lemma unitSquareDomain_eq_preimage :
    unitSquareDomain = (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph ⁻¹' squarePiOpen := by
  ext P; simp [squarePiOpen, Fin.forall_fin_two]

/-- The open unit square domain $\Omega = (0, 1)^2$ is open in $\mathbb{R}^2$. -/
theorem isOpen_unitSquareDomain : IsOpen unitSquareDomain := by
  rw [unitSquareDomain_eq_preimage]
  exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.continuous

/-- The open unit square domain $\Omega = (0, 1)^2$ is connected in $\mathbb{R}^2$. -/
theorem isConnected_unitSquareDomain : IsConnected unitSquareDomain := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph
  have hpi : IsConnected squarePiOpen := ⟨⟨fun _ ↦ 1 / 2, fun _ _ ↦ by norm_num⟩,
    isPreconnected_univ_pi fun _ ↦ (isConnected_Ioo zero_lt_one).isPreconnected⟩
  have himg : e.symm '' squarePiOpen = unitSquareDomain := by
    rw [unitSquareDomain_eq_preimage]; ext P
    exact ⟨fun ⟨x, hx, h⟩ ↦ by rwa [Set.mem_preimage, ← h, e.apply_symm_apply],
      fun h ↦ ⟨e P, h, e.symm_apply_apply P⟩⟩
  rw [← himg]; exact hpi.image e.symm e.symm.continuous.continuousOn

/-- The open unit square domain $\Omega = (0, 1)^2$ is bounded in $\mathbb{R}^2$. -/
theorem isBounded_unitSquareDomain : Bornology.IsBounded unitSquareDomain := by
  refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset ?_
  intro P hP; rw [mem_unitSquareDomain_iff, Set.mem_Ioo, Set.mem_Ioo] at hP
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖P‖ ^ 2 < 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [hP.1.1, hP.1.2, hP.2.1, hP.2.2]
  nlinarith [norm_nonneg P]

/-- Dirichlet portion $\Gamma_1 = (\{0, 1\} \times [0, 1]) \subset \partial\Omega$ of the unit
square boundary, carrying the four corners. -/
def squareDirichletBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  {P | (P.ofLp 0 = 0 ∨ P.ofLp 0 = 1) ∧ P.ofLp 1 ∈ Set.Icc (0 : ℝ) 1}

theorem squareDirichletBoundary_def :
    squareDirichletBoundary = {P : EuclideanSpace ℝ (Fin 2) |
      (P.ofLp 0 = 0 ∨ P.ofLp 0 = 1) ∧ P.ofLp 1 ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp, grind =]
theorem mem_squareDirichletBoundary_iff (P : EuclideanSpace ℝ (Fin 2)) :
    P ∈ squareDirichletBoundary ↔
      (P.ofLp 0 = 0 ∨ P.ofLp 0 = 1) ∧ P.ofLp 1 ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Neumann portion $\Gamma_2 = ((0, 1) \times \{0, 1\}) \subset \partial\Omega$ of the unit
square boundary, consisting of the open horizontal edges. -/
def squareNeumannBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  {P | (P.ofLp 1 = 0 ∨ P.ofLp 1 = 1) ∧ P.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1}

theorem squareNeumannBoundary_def :
    squareNeumannBoundary = {P : EuclideanSpace ℝ (Fin 2) |
      (P.ofLp 1 = 0 ∨ P.ofLp 1 = 1) ∧ P.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1} := by rfl

@[simp, grind =]
theorem mem_squareNeumannBoundary_iff (P : EuclideanSpace ℝ (Fin 2)) :
    P ∈ squareNeumannBoundary ↔
      (P.ofLp 1 = 0 ∨ P.ofLp 1 = 1) ∧ P.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1 := by rfl

/-- The Dirichlet boundary $\Gamma_1$ and Neumann boundary $\Gamma_2$ are disjoint. -/
theorem disjoint_squareBoundary : Disjoint squareDirichletBoundary squareNeumannBoundary := by
  rw [Set.disjoint_left]; intro P hD hN
  rw [mem_squareDirichletBoundary_iff] at hD; rw [mem_squareNeumannBoundary_iff, Set.mem_Ioo] at hN
  rcases hD.1 with h0 | h1 <;> linarith [hN.2.1, hN.2.2]

/-- The topological closure of $\Omega = (0, 1)^2$ is the closed unit square $[0, 1]^2$. -/
theorem closure_unitSquareDomain_eq :
    closure unitSquareDomain = {P : EuclideanSpace ℝ (Fin 2) |
      P.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 ∧ P.ofLp 1 ∈ Set.Icc (0 : ℝ) 1} := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph
  rw [unitSquareDomain_eq_preimage, ← e.preimage_closure]
  change e ⁻¹' closure squarePiOpen = _; rw [squarePiOpen, closure_pi_set]
  have hcl : closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 := closure_Ioo zero_ne_one
  ext P; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq, hcl, Fin.forall_fin_two]
  rfl

/-- The topological frontier $\partial\Omega$ of the unit square is $\Gamma_1 \cup \Gamma_2$. -/
theorem frontier_unitSquareDomain_eq :
    frontier unitSquareDomain = squareDirichletBoundary ∪ squareNeumannBoundary := by
  rw [frontier, isOpen_unitSquareDomain.interior_eq, closure_unitSquareDomain_eq]; ext P
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Icc, mem_unitSquareDomain_iff, Set.mem_Ioo,
    Set.mem_union, mem_squareDirichletBoundary_iff, mem_squareNeumannBoundary_iff]
  constructor
  · rintro ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hnot⟩
    rcases eq_or_lt_of_le hx0 with h | hx0'; · exact Or.inl ⟨Or.inl h.symm, hy0, hy1⟩
    rcases eq_or_lt_of_le hx1 with h | hx1'; · exact Or.inl ⟨Or.inr h, hy0, hy1⟩
    right; refine ⟨?_, hx0', hx1'⟩
    rcases eq_or_lt_of_le hy0 with h | hy0'; · exact Or.inl h.symm
    rcases eq_or_lt_of_le hy1 with h | hy1'; · exact Or.inr h
    exact False.elim (hnot ⟨⟨hx0', hx1'⟩, ⟨hy0', hy1'⟩⟩)
  · rintro (⟨hx | hx, hy0, hy1⟩ | ⟨hy | hy, hx0, hx1⟩) <;>
      exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, fun h ↦ by
        linarith [h.1.1, h.1.2, h.2.1, h.2.2]⟩

/-- Outward unit normal vector field $\vec{\nu}$ along the Neumann boundary portion of the unit
square, taking $(0, -1)$ on the bottom edge and $(0, 1)$ on the top edge. -/
def squareOutwardNormal (P : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if P.ofLp 1 ≤ (1 / 2 : ℝ) then !₂[0, -1] else !₂[0, 1]

theorem squareOutwardNormal_def :
    squareOutwardNormal = fun P : EuclideanSpace ℝ (Fin 2) ↦
      if P.ofLp 1 ≤ (1 / 2 : ℝ) then !₂[0, -1] else !₂[0, 1] := by rfl

@[simp, grind =]
theorem squareOutwardNormal_apply (P : EuclideanSpace ℝ (Fin 2)) :
    squareOutwardNormal P = if P.ofLp 1 ≤ (1 / 2 : ℝ) then !₂[0, -1] else !₂[0, 1] := by rfl

/-- On the bottom Neumann edge ($x_2 = 0$), the outward unit normal equals $(0, -1)$. -/
theorem squareOutwardNormal_of_snd_eq_zero {P : EuclideanSpace ℝ (Fin 2)} (hP : P.ofLp 1 = 0) :
    squareOutwardNormal P = !₂[0, -1] := by rw [squareOutwardNormal_apply, hP]; norm_num

/-- On the top Neumann edge ($x_2 = 1$), the outward unit normal equals $(0, 1)$. -/
theorem squareOutwardNormal_of_snd_eq_one {P : EuclideanSpace ℝ (Fin 2)} (hP : P.ofLp 1 = 1) :
    squareOutwardNormal P = !₂[0, 1] := by rw [squareOutwardNormal_apply, hP]; norm_num

/-- The outward normal vector field has unit Euclidean norm on the Neumann boundary. -/
theorem norm_squareOutwardNormal_eq_one :
    ∀ P ∈ squareNeumannBoundary, ‖squareOutwardNormal P‖ = 1 := by
  intro P _; rw [squareOutwardNormal_apply]
  split_ifs <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- The outward normal vector field is nonzero everywhere on the Neumann boundary. -/
theorem squareOutwardNormal_ne_zero :
    ∀ P ∈ squareNeumannBoundary, squareOutwardNormal P ≠ 0 := by
  intro P hP hzero; have hnorm := norm_squareOutwardNormal_eq_one P hP
  rw [hzero, norm_zero] at hnorm; exact zero_ne_one hnorm

end UnitSquare

/-! ### Manufactured Smooth Reference Solution -/

section ReferenceSolution

/-- Manufactured smooth reference solution $u(x_1, x_2) = \sin(2\pi x_1) + \cos(2\pi x_2)$ on
$\mathbb{R}^2$. -/
def squareRefSol (P : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (2 * Real.pi * P.ofLp 0) + Real.cos (2 * Real.pi * P.ofLp 1)

theorem squareRefSol_def :
    squareRefSol = fun P : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (2 * Real.pi * P.ofLp 0) + Real.cos (2 * Real.pi * P.ofLp 1) := by rfl

@[simp, grind =]
theorem squareRefSol_apply (P : EuclideanSpace ℝ (Fin 2)) :
    squareRefSol P = Real.sin (2 * Real.pi * P.ofLp 0) + Real.cos (2 * Real.pi * P.ofLp 1) := by
  rfl

/-- The manufactured reference solution `squareRefSol` is infinitely smooth ($C^\infty$) on
$\mathbb{R}^2$. -/
theorem contDiff_squareRefSol : ContDiff ℝ ⊤ squareRefSol := by
  have hp0 : ContDiff ℝ ⊤ (fun P : EuclideanSpace ℝ (Fin 2) ↦ P.ofLp 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ⊤ (fun P : EuclideanSpace ℝ (Fin 2) ↦ P.ofLp 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  rw [squareRefSol_def]
  exact (Real.contDiff_sin.comp (contDiff_const.mul hp0)).add
    (Real.contDiff_cos.comp (contDiff_const.mul hp1))

private lemma hasGradientAt_proj (i : Fin 2) (P : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun Q : EuclideanSpace ℝ (Fin 2) ↦ Q.ofLp i)
      (EuclideanSpace.single i (1 : ℝ)) P := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.congr_fderiv ?_
  ext w; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

private lemma hasDerivAt_sin_two_pi (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sin (2 * Real.pi * x))
      (2 * Real.pi * Real.cos (2 * Real.pi * t)) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hlin

private lemma hasDerivAt_cos_two_pi (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.cos (2 * Real.pi * x))
      (-(2 * Real.pi * Real.sin (2 * Real.pi * t))) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hlin

/-- Exact gradient of the manufactured reference solution:
$\nabla u(x_1, x_2) = (2\pi \cos(2\pi x_1), -2\pi \sin(2\pi x_2))$. -/
theorem gradient_squareRefSol (P : EuclideanSpace ℝ (Fin 2)) :
    ∇ squareRefSol P = !₂[2 * Real.pi * Real.cos (2 * Real.pi * P.ofLp 0),
      -(2 * Real.pi * Real.sin (2 * Real.pi * P.ofLp 1))] := by
  have h0 := HasDerivAt.comp_hasGradientAt (f := fun t : ℝ ↦ Real.sin (2 * Real.pi * t))
    (g := fun Q : EuclideanSpace ℝ (Fin 2) ↦ Q.ofLp 0)
    (hasDerivAt_sin_two_pi (P.ofLp 0)) (hasGradientAt_proj 0 P)
  have h1 := HasDerivAt.comp_hasGradientAt (f := fun t : ℝ ↦ Real.cos (2 * Real.pi * t))
    (g := fun Q : EuclideanSpace ℝ (Fin 2) ↦ Q.ofLp 1)
    (hasDerivAt_cos_two_pi (P.ofLp 1)) (hasGradientAt_proj 1 P)
  rw [squareRefSol_def]
  change ∇ (((fun t : ℝ ↦ Real.sin (2 * Real.pi * t)) ∘ fun Q ↦ Q.ofLp 0) +
    ((fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) ∘ fun Q ↦ Q.ofLp 1)) P = _
  rw [TauCeti.gradient_add h0.differentiableAt h1.differentiableAt, h0.gradient, h1.gradient]
  ext i; fin_cases i <;> simp

private lemma laplacian_comp_proj {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (i : Fin 2)
    (P : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun Q : EuclideanSpace ℝ (Fin 2) ↦ F (Q.ofLp i)) P = deriv (deriv F) (P.ofLp i) := by
  let qL : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := ⇑qL
  have hcomp := (hF.contDiffAt).laplacian_comp qL.contDiff.contDiffAt (x := P)
  have hgrad : ∇ q P = EuclideanSpace.single i (1 : ℝ) := (hasGradientAt_proj i P).gradient
  have hnorm : ‖∇ q P‖ = 1 := by rw [hgrad, PiLp.norm_single, norm_one]
  have hfderiv : fderiv ℝ q = fun _ ↦ qL := funext fun _ ↦ qL.fderiv
  have hlap : Δ q P = 0 := by simp [TauCeti.laplacian_eq_traceL, hfderiv]
  change Δ (F ∘ q) P = deriv (deriv F) (q P); rw [hcomp, hnorm, hlap]; ring

/-- Exact Laplacian of the manufactured reference solution: $\Delta u(P) = -4\pi^2 u(P)$. -/
theorem laplacian_squareRefSol (P : EuclideanSpace ℝ (Fin 2)) :
    Δ squareRefSol P = -(4 * Real.pi ^ 2) * squareRefSol P := by
  let F₀ : ℝ → ℝ := fun t ↦ Real.sin (2 * Real.pi * t)
  let F₁ : ℝ → ℝ := fun t ↦ Real.cos (2 * Real.pi * t)
  have hF₀ : ContDiff ℝ 2 F₀ := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hF₁ : ContDiff ℝ 2 F₁ := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hddF₀ : deriv (deriv F₀) (P.ofLp 0) =
      -(4 * Real.pi ^ 2) * Real.sin (2 * Real.pi * P.ofLp 0) := by
    rw [show deriv F₀ = fun t ↦ 2 * Real.pi * Real.cos (2 * Real.pi * t) from
        funext fun t ↦ (hasDerivAt_sin_two_pi t).deriv,
      ((hasDerivAt_cos_two_pi (P.ofLp 0)).const_mul (2 * Real.pi)).deriv]; ring
  have hddF₁ : deriv (deriv F₁) (P.ofLp 1) =
      -(4 * Real.pi ^ 2) * Real.cos (2 * Real.pi * P.ofLp 1) := by
    rw [show deriv F₁ = fun t ↦ -(2 * Real.pi * Real.sin (2 * Real.pi * t)) from
        funext fun t ↦ (hasDerivAt_cos_two_pi t).deriv]
    have h := ((hasDerivAt_sin_two_pi (P.ofLp 1)).const_mul (2 * Real.pi)).neg
    have hfun : (-fun y : ℝ ↦ 2 * Real.pi * Real.sin (2 * Real.pi * y)) =
        fun t ↦ -(2 * Real.pi * Real.sin (2 * Real.pi * t)) := rfl
    rw [← hfun, h.deriv]; ring
  have hc0 := hF₀.contDiffAt.comp P (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
  have hc1 := hF₁.contDiffAt.comp P (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
  rw [squareRefSol_def]
  change Δ ((F₀ ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) +
    (F₁ ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) P = _
  rw [hc0.laplacian_add hc1]
  change Δ (fun Q : EuclideanSpace ℝ (Fin 2) ↦ F₀ (Q.ofLp 0)) P +
    Δ (fun Q : EuclideanSpace ℝ (Fin 2) ↦ F₁ (Q.ofLp 1)) P = _
  rw [laplacian_comp_proj hF₀ 0 P, laplacian_comp_proj hF₁ 1 P, hddF₀, hddF₁]
  dsimp only; ring

/-- Action of the stationary convection-diffusion operator on `squareRefSol`. -/
theorem convectionDiffusionOp_squareRefSol
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (P : EuclideanSpace ℝ (Fin 2)) :
    convectionDiffusionOp v squareRefSol P = -(4 * Real.pi ^ 2) * squareRefSol P +
      2 * Real.pi * (Real.cos (2 * Real.pi * P.ofLp 0) * (v P).ofLp 0 -
        Real.sin (2 * Real.pi * P.ofLp 1) * (v P).ofLp 1) := by
  rw [convectionDiffusionOp_apply, laplacian_squareRefSol, gradient_squareRefSol,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
    conj_trivial]; ring

/-- Along the Neumann boundary $\Gamma_2$, the normal derivative of `squareRefSol` vanishes. -/
theorem normalDeriv_squareRefSol_eq_zero {P : EuclideanSpace ℝ (Fin 2)}
    (hP : P ∈ squareNeumannBoundary) :
    normalDeriv squareOutwardNormal squareRefSol P = 0 := by
  rw [normalDeriv_apply, gradient_squareRefSol]; rw [mem_squareNeumannBoundary_iff] at hP
  rcases hP.1 with h0 | h1
  · rw [squareOutwardNormal_of_snd_eq_zero h0, h0]; simp [PiLp.inner_apply, Fin.sum_univ_two]
  · rw [squareOutwardNormal_of_snd_eq_one h1, h1]
    simp [PiLp.inner_apply, Fin.sum_univ_two, Real.sin_two_pi]

/-- Along the Dirichlet boundary $\Gamma_1$, the mixed boundary operator evaluates `squareRefSol`
to $\cos(2\pi x_2)$. -/
theorem mixedBoundaryOp_squareRefSol_of_mem_dirichlet {P : EuclideanSpace ℝ (Fin 2)}
    (hP : P ∈ squareDirichletBoundary) :
    mixedBoundaryOp squareDirichletBoundary squareNeumannBoundary squareOutwardNormal
      squareRefSol P = Real.cos (2 * Real.pi * P.ofLp 1) := by
  rw [mixedBoundaryOp_of_mem_left disjoint_squareBoundary _ _ hP, squareRefSol_apply]
  rw [mem_squareDirichletBoundary_iff] at hP
  rcases hP.1 with h | h <;> simp [h]

/-- Along the Neumann boundary $\Gamma_2$, the mixed boundary operator applied to `squareRefSol`
vanishes identically. -/
theorem mixedBoundaryOp_squareRefSol_of_mem_neumann {P : EuclideanSpace ℝ (Fin 2)}
    (hP : P ∈ squareNeumannBoundary) :
    mixedBoundaryOp squareDirichletBoundary squareNeumannBoundary squareOutwardNormal
      squareRefSol P = 0 := by
  rw [mixedBoundaryOp_of_mem_right disjoint_squareBoundary _ _ hP,
    normalDeriv_squareRefSol_eq_zero hP]

/-- Manufactured interior forcing $f = \mathcal{L} u$ for `squareRefSol` and velocity `v`. -/
def squareRefForcing (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) → ℝ := convectionDiffusionOp v squareRefSol

theorem squareRefForcing_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    squareRefForcing v = convectionDiffusionOp v squareRefSol := by rfl

@[simp, grind =]
theorem squareRefForcing_apply (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (P : EuclideanSpace ℝ (Fin 2)) :
    squareRefForcing v P = convectionDiffusionOp v squareRefSol P := by rfl

/-- Manufactured mixed boundary datum $g = \mathcal{B} u$ associated with `squareRefSol`. -/
def squareRefBoundaryDatum : EuclideanSpace ℝ (Fin 2) → ℝ :=
  mixedBoundaryOp squareDirichletBoundary squareNeumannBoundary squareOutwardNormal squareRefSol

theorem squareRefBoundaryDatum_def :
    squareRefBoundaryDatum = mixedBoundaryOp squareDirichletBoundary squareNeumannBoundary
      squareOutwardNormal squareRefSol := by rfl

@[simp, grind =]
theorem squareRefBoundaryDatum_apply (P : EuclideanSpace ℝ (Fin 2)) :
    squareRefBoundaryDatum P = mixedBoundaryOp squareDirichletBoundary squareNeumannBoundary
      squareOutwardNormal squareRefSol P := by rfl

/-- The manufactured reference function `squareRefSol` is a pointwise classical solution to the
unit-square convection-diffusion boundary value problem. -/
theorem isClassicalConvectionDiffusionSol_squareRefSol
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsClassicalConvectionDiffusionSol unitSquareDomain squareDirichletBoundary
      squareNeumannBoundary v squareOutwardNormal (squareRefForcing v)
      squareRefBoundaryDatum squareRefSol := by
  rw [isClassicalConvectionDiffusionSol_iff]; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

end ReferenceSolution

/-! ### Uniform `(m + 1) × (m + 1)` Collocation Grid on `[0, 1]^2` -/

section UniformGrid

/-- Interior index pairs in `{0, …, m} × {0, …, m}` corresponding to points in $(0, 1)^2$. -/
def squareInteriorGrid (m : ℕ) : Finset (Fin (m + 1) × Fin (m + 1)) :=
  Finset.univ.filter fun p ↦ 0 < (p.1 : ℕ) ∧ (p.1 : ℕ) < m ∧ 0 < (p.2 : ℕ) ∧ (p.2 : ℕ) < m

theorem squareInteriorGrid_def (m : ℕ) :
    squareInteriorGrid m = Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦
      0 < (p.1 : ℕ) ∧ (p.1 : ℕ) < m ∧ 0 < (p.2 : ℕ) ∧ (p.2 : ℕ) < m := by rfl

@[simp, grind =]
theorem mem_squareInteriorGrid_iff {m : ℕ} (p : Fin (m + 1) × Fin (m + 1)) :
    p ∈ squareInteriorGrid m ↔
      0 < (p.1 : ℕ) ∧ (p.1 : ℕ) < m ∧ 0 < (p.2 : ℕ) ∧ (p.2 : ℕ) < m := by
  simp [squareInteriorGrid]

/-- Boundary index pairs in `{0, …, m} × {0, …, m}` complementary to `squareInteriorGrid m`. -/
def squareBoundaryGrid (m : ℕ) : Finset (Fin (m + 1) × Fin (m + 1)) := (squareInteriorGrid m)ᶜ

theorem squareBoundaryGrid_def (m : ℕ) :
    squareBoundaryGrid m = (squareInteriorGrid m)ᶜ := by rfl

@[simp, grind =]
theorem mem_squareBoundaryGrid_iff {m : ℕ} (p : Fin (m + 1) × Fin (m + 1)) :
    p ∈ squareBoundaryGrid m ↔ p ∉ squareInteriorGrid m := by simp [squareBoundaryGrid]

private def squareGridPt (m : ℕ) (p : Fin (m + 1) × Fin (m + 1)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(p.1 : ℝ) / (m : ℝ), (p.2 : ℝ) / (m : ℝ)]

private def squareIntLex (m : ℕ) : Finset (Fin (m + 1) ×ₗ Fin (m + 1)) :=
  (squareInteriorGrid m).map toLex.toEmbedding

private def squareBdryLex (m : ℕ) : Finset (Fin (m + 1) ×ₗ Fin (m + 1)) :=
  (squareBoundaryGrid m).map toLex.toEmbedding

private lemma card_squareInteriorGrid_add (m : ℕ) :
    (squareInteriorGrid m).card + (squareBoundaryGrid m).card = (m + 1) ^ 2 := by
  have hle : (squareInteriorGrid m).card ≤ (m + 1) ^ 2 := by
    simpa [sq] using Finset.card_le_univ (squareInteriorGrid m)
  rw [squareBoundaryGrid, Finset.card_compl]; simp only [Fintype.card_prod, Fintype.card_fin, ← sq]
  omega

private lemma card_squareLex_add (m : ℕ) :
    (squareIntLex m).card + (squareBdryLex m).card = (m + 1) ^ 2 := by
  rw [squareIntLex, squareBdryLex, Finset.card_map, Finset.card_map]
  exact card_squareInteriorGrid_add m

private def squareGridIdx (m : ℕ) (i : Fin ((m + 1) ^ 2)) : Fin (m + 1) × Fin (m + 1) :=
  ofLex <|
    if hi : (i : ℕ) < (squareIntLex m).card then (squareIntLex m).orderEmbOfFin rfl ⟨i, hi⟩
    else (squareBdryLex m).orderEmbOfFin rfl
      ⟨(i : ℕ) - (squareIntLex m).card, by have h := card_squareLex_add m; omega⟩

/-- Uniform $(m + 1) \times (m + 1)$ collocation grid on $[0, 1]^2$, ordered with the $(m - 1)^2$
interior nodes first in lexicographic order, followed by the $4m$ boundary nodes in lexicographic
order. -/
def squareGridPoints (m : ℕ) (i : Fin ((m + 1) ^ 2)) : EuclideanSpace ℝ (Fin 2) :=
  squareGridPt m (squareGridIdx m i)

/-- For $1 \le m$, the interior grid contains exactly $(m - 1)^2$ nodes. -/
theorem card_squareInteriorGrid {m : ℕ} (hm : 1 ≤ m) :
    (squareInteriorGrid m).card = (m - 1) ^ 2 := by
  let f : Fin (m - 1) × Fin (m - 1) → Fin (m + 1) × Fin (m + 1) := fun ab ↦
    (⟨ab.1.1 + 1, by omega⟩, ⟨ab.2.1 + 1, by omega⟩)
  have hf_inj : Function.Injective f := fun x y h ↦ by
    have h1 := congrArg (fun p ↦ (p.1 : ℕ)) h; have h2 := congrArg (fun p ↦ (p.2 : ℕ)) h
    dsimp [f] at h1 h2; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have himg : squareInteriorGrid m = Finset.univ.image f := by
    ext ⟨a, b⟩
    simp only [mem_squareInteriorGrid_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha0, ham, hb0, hbm⟩
      exact ⟨(⟨a.1 - 1, by omega⟩, ⟨b.1 - 1, by omega⟩), by ext <;> simp [f] <;> omega⟩
    · rintro ⟨⟨a', b'⟩, h⟩; simp only [f, Prod.mk.injEq, Fin.ext_iff] at h; omega
  rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, sq]

/-- For $1 \le m$, the boundary grid contains exactly $4m$ nodes. -/
theorem card_squareBoundaryGrid {m : ℕ} (hm : 1 ≤ m) : (squareBoundaryGrid m).card = 4 * m := by
  have hsum := card_squareInteriorGrid_add m; rw [card_squareInteriorGrid hm] at hsum
  zify [hm] at hsum ⊢; linarith

private lemma squareGridIdx_of_lt {m : ℕ} {i : Fin ((m + 1) ^ 2)}
    (hi : (i : ℕ) < (squareIntLex m).card) :
    toLex (squareGridIdx m i) = (squareIntLex m).orderEmbOfFin rfl ⟨i, hi⟩ := by
  simp [squareGridIdx, hi]

private lemma squareGridIdx_of_ge {m : ℕ} {i : Fin ((m + 1) ^ 2)}
    (hi : ¬ (i : ℕ) < (squareIntLex m).card) :
    toLex (squareGridIdx m i) = (squareBdryLex m).orderEmbOfFin rfl
      ⟨(i : ℕ) - (squareIntLex m).card, by have h := card_squareLex_add m; omega⟩ := by
  simp [squareGridIdx, hi]

private lemma not_mem_int_and_bdry {m : ℕ} {x : Fin (m + 1) ×ₗ Fin (m + 1)}
    (h1 : x ∈ squareIntLex m) (h2 : x ∈ squareBdryLex m) : False := by
  simp only [squareIntLex, squareBdryLex, Finset.mem_map, Equiv.coe_toEmbedding] at h1 h2
  rcases h1 with ⟨p₁, hp₁, h1eq⟩; rcases h2 with ⟨p₂, hp₂, h2eq⟩
  have hp : p₁ = p₂ := toLex.injective (h1eq.trans h2eq.symm)
  rw [← hp, mem_squareBoundaryGrid_iff] at hp₂; exact hp₂ hp₁

private lemma injective_squareGridIdx (m : ℕ) : Function.Injective (squareGridIdx m) := by
  intro i₁ i₂ h
  have hlex : toLex (squareGridIdx m i₁) = toLex (squareGridIdx m i₂) := congrArg toLex h
  by_cases h1 : (i₁ : ℕ) < (squareIntLex m).card <;> by_cases h2 : (i₂ : ℕ) < (squareIntLex m).card
  · rw [squareGridIdx_of_lt h1, squareGridIdx_of_lt h2] at hlex
    exact Fin.ext (by simpa [Fin.ext_iff] using
      (Finset.orderEmbOfFin (squareIntLex m) rfl).injective hlex)
  · rw [squareGridIdx_of_lt h1, squareGridIdx_of_ge h2] at hlex
    exact False.elim (not_mem_int_and_bdry
      (hlex ▸ Finset.orderEmbOfFin_mem (squareIntLex m) rfl ⟨i₁, h1⟩)
      (Finset.orderEmbOfFin_mem (squareBdryLex m) rfl ⟨(i₂ : ℕ) - _, _⟩))
  · rw [squareGridIdx_of_ge h1, squareGridIdx_of_lt h2] at hlex
    exact False.elim (not_mem_int_and_bdry
      (hlex.symm ▸ Finset.orderEmbOfFin_mem (squareIntLex m) rfl ⟨i₂, h2⟩)
      (Finset.orderEmbOfFin_mem (squareBdryLex m) rfl ⟨(i₁ : ℕ) - _, _⟩))
  · rw [squareGridIdx_of_ge h1, squareGridIdx_of_ge h2] at hlex
    have heq := (Finset.orderEmbOfFin (squareBdryLex m) rfl).injective hlex
    simp only [Fin.ext_iff] at heq; exact Fin.ext (by omega)

private lemma surjective_squareGridIdx (m : ℕ) : Function.Surjective (squareGridIdx m) :=
  ((Fintype.bijective_iff_injective_and_card (squareGridIdx m)).mpr
    ⟨injective_squareGridIdx m, by simp [sq]⟩).surjective

/-- For $1 \le m$, `squareGridPoints m` is injective. -/
theorem injective_squareGridPoints {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (squareGridPoints m) := by
  intro i₁ i₂ h; have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0 := congrArg (fun P : EuclideanSpace ℝ (Fin 2) ↦ P.ofLp 0) h
  have h1 := congrArg (fun P : EuclideanSpace ℝ (Fin 2) ↦ P.ofLp 1) h
  simp only [squareGridPoints, squareGridPt, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have ha : (((squareGridIdx m i₁).1 : ℕ) : ℝ) = (((squareGridIdx m i₂).1 : ℕ) : ℝ) :=
    mul_right_cancel₀ (inv_ne_zero hm0) (by simpa [div_eq_mul_inv] using h0)
  have hb : (((squareGridIdx m i₁).2 : ℕ) : ℝ) = (((squareGridIdx m i₂).2 : ℕ) : ℝ) :=
    mul_right_cancel₀ (inv_ne_zero hm0) (by simpa [div_eq_mul_inv] using h1)
  exact injective_squareGridIdx m
    (Prod.ext (Fin.ext (Nat.cast_inj.mp ha)) (Fin.ext (Nat.cast_inj.mp hb)))

/-- For $1 \le m$, the range of `squareGridPoints m` is the $(m + 1) \times (m + 1)$ grid on
$[0, 1]^2$. -/
theorem range_squareGridPoints {m : ℕ} (_hm : 1 ≤ m) :
    Set.range (squareGridPoints m) = {P : EuclideanSpace ℝ (Fin 2) |
      ∃ a b : Fin (m + 1), P = !₂[(a : ℝ) / (m : ℝ), (b : ℝ) / (m : ℝ)]} := by
  ext P; constructor
  · rintro ⟨i, rfl⟩; exact ⟨(squareGridIdx m i).1, (squareGridIdx m i).2, rfl⟩
  · rintro ⟨a, b, rfl⟩; obtain ⟨i, hi⟩ := surjective_squareGridIdx m (a, b)
    exact ⟨i, by simp [squareGridPoints, squareGridPt, hi]⟩

private lemma squareGridIdx_mem_interior_iff {m : ℕ} (hm : 1 ≤ m) (i : Fin ((m + 1) ^ 2)) :
    squareGridIdx m i ∈ squareInteriorGrid m ↔ (i : ℕ) < (m - 1) ^ 2 := by
  have hcard : (squareIntLex m).card = (m - 1) ^ 2 := by
    rw [squareIntLex, Finset.card_map, card_squareInteriorGrid hm]
  constructor
  · intro hp; by_contra hi; have hi' : ¬ ((i : ℕ) < (squareIntLex m).card) := by omega
    have hidx : toLex (squareGridIdx m i) ∈ squareBdryLex m := by
      rw [squareGridIdx_of_ge hi']; exact Finset.orderEmbOfFin_mem (squareBdryLex m) rfl _
    exact not_mem_int_and_bdry (Finset.mem_map.mpr ⟨_, hp, rfl⟩) hidx
  · intro hi; have hi' : (i : ℕ) < (squareIntLex m).card := by omega
    have hidx : toLex (squareGridIdx m i) ∈ squareIntLex m := by
      rw [squareGridIdx_of_lt hi']; exact Finset.orderEmbOfFin_mem (squareIntLex m) rfl ⟨i, hi'⟩
    rw [squareIntLex, Finset.mem_map] at hidx; rcases hidx with ⟨q, hq, hq_eq⟩
    simpa [toLex.injective hq_eq] using hq

/-- A grid point lies in $\Omega = (0, 1)^2$ iff its index satisfies $i < (m - 1)^2$. -/
theorem squareGridPoints_mem_domain_iff {m : ℕ} (hm : 1 ≤ m) (i : Fin ((m + 1) ^ 2)) :
    squareGridPoints m i ∈ unitSquareDomain ↔ (i : ℕ) < (m - 1) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← squareGridIdx_mem_interior_iff hm i, mem_squareInteriorGrid_iff]
  simp only [squareGridPoints, squareGridPt, mem_unitSquareDomain_iff, Set.mem_Ioo,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    exact ⟨Nat.cast_pos.mp ((div_pos_iff_of_pos_right hm_pos).mp h0l),
      Nat.cast_lt.mp ((div_lt_one hm_pos).mp h0u),
      Nat.cast_pos.mp ((div_pos_iff_of_pos_right hm_pos).mp h1l),
      Nat.cast_lt.mp ((div_lt_one hm_pos).mp h1u)⟩
  · rintro ⟨ha0, ham, hb0, hbm⟩
    exact ⟨⟨div_pos (Nat.cast_pos.mpr ha0) hm_pos, (div_lt_one hm_pos).mpr (Nat.cast_lt.mpr ham)⟩,
      ⟨div_pos (Nat.cast_pos.mpr hb0) hm_pos, (div_lt_one hm_pos).mpr (Nat.cast_lt.mpr hbm)⟩⟩

/-- Every grid node with index $i < (m - 1)^2$ lies in the open unit square domain $\Omega$. -/
theorem squareGridPoints_mem_domain {m : ℕ} (hm : 2 ≤ m) {i : Fin ((m + 1) ^ 2)}
    (hi : (i : ℕ) < (m - 1) ^ 2) : squareGridPoints m i ∈ unitSquareDomain :=
  (squareGridPoints_mem_domain_iff (by omega) i).mpr hi

/-- Every grid node with index $(m - 1)^2 \le k$ lies on the frontier $\partial\Omega$. -/
theorem squareGridPoints_mem_frontier {m : ℕ} (hm : 2 ≤ m) {k : Fin ((m + 1) ^ 2)}
    (hk : (m - 1) ^ 2 ≤ (k : ℕ)) : squareGridPoints m k ∈ frontier unitSquareDomain := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  rw [frontier, isOpen_unitSquareDomain.interior_eq, closure_unitSquareDomain_eq]
  refine ⟨?_, fun hdom ↦ absurd ((squareGridPoints_mem_domain_iff hm1 k).mp hdom) (not_lt.mpr hk)⟩
  simp only [squareGridPoints, squareGridPt, Set.mem_ofPred_eq, Set.mem_Icc,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have ha : ((squareGridIdx m k).1 : ℕ) ≤ m := Nat.lt_succ_iff.mp (squareGridIdx m k).1.isLt
  have hb : ((squareGridIdx m k).2 : ℕ) ≤ m := Nat.lt_succ_iff.mp (squareGridIdx m k).2.isLt
  exact ⟨⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le, (div_le_one hm_pos).mpr (Nat.cast_le.mpr ha)⟩,
    ⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le, (div_le_one hm_pos).mpr (Nat.cast_le.mpr hb)⟩⟩

private lemma squareGridPoints_lex_of_toLex_lt {m : ℕ} (hm : 1 ≤ m)
    {i₁ i₂ : Fin ((m + 1) ^ 2)} (hlex : toLex (squareGridIdx m i₁) < toLex (squareGridIdx m i₂)) :
    (squareGridPoints m i₁).ofLp 0 < (squareGridPoints m i₂).ofLp 0 ∨
      ((squareGridPoints m i₁).ofLp 0 = (squareGridPoints m i₂).ofLp 0 ∧
        (squareGridPoints m i₁).ofLp 1 < (squareGridPoints m i₂).ofLp 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [Prod.Lex.toLex_lt_toLex] at hlex
  rcases hlex with h0 | ⟨h0, h1⟩
  · left; simpa [squareGridPoints, squareGridPt] using
      div_lt_div_of_pos_right (Nat.cast_lt.mpr h0) hm_pos
  · right; refine ⟨by simp [squareGridPoints, squareGridPt, h0], ?_⟩
    simpa [squareGridPoints, squareGridPt] using
      div_lt_div_of_pos_right (Nat.cast_lt.mpr h1) hm_pos

/-- For $2 \le m$, the interior collocation grid nodes are ordered lexicographically. -/
theorem squareGridPoints_interior_lex {m : ℕ} (hm : 2 ≤ m) {i₁ i₂ : Fin ((m + 1) ^ 2)}
    (hi₁ : (i₁ : ℕ) < (m - 1) ^ 2) (hi₂ : (i₂ : ℕ) < (m - 1) ^ 2) (hlt : i₁ < i₂) :
    (squareGridPoints m i₁).ofLp 0 < (squareGridPoints m i₂).ofLp 0 ∨
      ((squareGridPoints m i₁).ofLp 0 = (squareGridPoints m i₂).ofLp 0 ∧
        (squareGridPoints m i₁).ofLp 1 < (squareGridPoints m i₂).ofLp 1) := by
  have hcard : (squareIntLex m).card = (m - 1) ^ 2 := by
    rw [squareIntLex, Finset.card_map, card_squareInteriorGrid (by omega)]
  have hi₁' : (i₁ : ℕ) < (squareIntLex m).card := by omega
  have hi₂' : (i₂ : ℕ) < (squareIntLex m).card := by omega
  apply squareGridPoints_lex_of_toLex_lt (by omega)
  rw [squareGridIdx_of_lt hi₁', squareGridIdx_of_lt hi₂']
  exact (Finset.orderEmbOfFin (squareIntLex m) rfl).strictMono hlt

/-- For $2 \le m$, the boundary collocation grid nodes are ordered lexicographically. -/
theorem squareGridPoints_boundary_lex {m : ℕ} (hm : 2 ≤ m) {k₁ k₂ : Fin ((m + 1) ^ 2)}
    (hk₁ : (m - 1) ^ 2 ≤ (k₁ : ℕ)) (hk₂ : (m - 1) ^ 2 ≤ (k₂ : ℕ)) (hlt : k₁ < k₂) :
    (squareGridPoints m k₁).ofLp 0 < (squareGridPoints m k₂).ofLp 0 ∨
      ((squareGridPoints m k₁).ofLp 0 = (squareGridPoints m k₂).ofLp 0 ∧
        (squareGridPoints m k₁).ofLp 1 < (squareGridPoints m k₂).ofLp 1) := by
  have hcard : (squareIntLex m).card = (m - 1) ^ 2 := by
    rw [squareIntLex, Finset.card_map, card_squareInteriorGrid (by omega)]
  have hk₁' : ¬ ((k₁ : ℕ) < (squareIntLex m).card) := by omega
  have hk₂' : ¬ ((k₂ : ℕ) < (squareIntLex m).card) := by omega
  apply squareGridPoints_lex_of_toLex_lt (by omega)
  rw [squareGridIdx_of_ge hk₁', squareGridIdx_of_ge hk₂']
  exact (Finset.orderEmbOfFin (squareBdryLex m) rfl).strictMono
    (by change (k₁ : ℕ) - (squareIntLex m).card < (k₂ : ℕ) - (squareIntLex m).card; omega)

/-- Non-degeneracy witness for $2 \le m$: existence of an interior grid node in $\Omega$. -/
theorem exists_squareGridPoints_interior {m : ℕ} (hm : 2 ≤ m) :
    ∃ i : Fin ((m + 1) ^ 2), (i : ℕ) < (m - 1) ^ 2 ∧ squareGridPoints m i ∈ unitSquareDomain := by
  have hpos : 0 < (m - 1) ^ 2 := Nat.pow_pos (by omega)
  exact ⟨⟨0, Nat.pow_pos (by omega)⟩, hpos, squareGridPoints_mem_domain hm hpos⟩

/-- Non-degeneracy witness for $2 \le m$: existence of a boundary grid node on $\Gamma_1$. -/
theorem exists_squareGridPoints_dirichlet {m : ℕ} (hm : 2 ≤ m) :
    ∃ k : Fin ((m + 1) ^ 2),
      (m - 1) ^ 2 ≤ (k : ℕ) ∧ squareGridPoints m k ∈ squareDirichletBoundary := by
  obtain ⟨k, hk⟩ := surjective_squareGridIdx m (0, 0)
  have hk_not : ¬ ((k : ℕ) < (m - 1) ^ 2) := by
    rw [← squareGridIdx_mem_interior_iff (by omega) k, hk, mem_squareInteriorGrid_iff]; simp
  exact ⟨k, not_lt.mp hk_not, by simp [squareGridPoints, squareGridPt, hk]⟩

/-- Non-degeneracy witness for $2 \le m$: existence of a boundary grid node on $\Gamma_2$. -/
theorem exists_squareGridPoints_neumann {m : ℕ} (hm : 2 ≤ m) :
    ∃ k : Fin ((m + 1) ^ 2),
      (m - 1) ^ 2 ≤ (k : ℕ) ∧ squareGridPoints m k ∈ squareNeumannBoundary := by
  let p : Fin (m + 1) × Fin (m + 1) := (⟨1, by omega⟩, ⟨0, by omega⟩)
  obtain ⟨k, hk⟩ := surjective_squareGridIdx m p
  have hk_not : ¬ ((k : ℕ) < (m - 1) ^ 2) := by
    rw [← squareGridIdx_mem_interior_iff (by omega) k, hk, mem_squareInteriorGrid_iff]; simp [p]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_gt : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  refine ⟨k, not_lt.mp hk_not, ?_⟩
  simp only [squareGridPoints, squareGridPt, hk, p, mem_squareNeumannBoundary_iff, Set.mem_Ioo,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, Nat.cast_zero, zero_div]
  exact ⟨Or.inl trivial, div_pos zero_lt_one hm_pos, (div_lt_one hm_pos).mpr hm_gt⟩

end UniformGrid

/-! ### Collocation RMSE and Geometric Mean Across Trials -/

section TrialRMSE

/-- Root mean square collocation error $\sqrt{\sum_j (u_j - \tilde{u}_j)^2 / N}$ between exact
and approximate vectors `u, uApprox : Fin N → ℝ`. -/
def collocationRMSE {N : ℕ} (u uApprox : Fin N → ℝ) : ℝ :=
  √((∑ j, (u j - uApprox j) ^ 2) / (N : ℝ))

theorem collocationRMSE_def {N : ℕ} (u uApprox : Fin N → ℝ) :
    collocationRMSE u uApprox = √((∑ j, (u j - uApprox j) ^ 2) / (N : ℝ)) := by rfl

@[simp, grind =]
theorem collocationRMSE_apply {N : ℕ} (u uApprox : Fin N → ℝ) :
    collocationRMSE u uApprox = √((∑ j, (u j - uApprox j) ^ 2) / (N : ℝ)) := by rfl

/-- The collocation RMSE is always non-negative. -/
theorem collocationRMSE_nonneg {N : ℕ} (u uApprox : Fin N → ℝ) :
    0 ≤ collocationRMSE u uApprox := Real.sqrt_nonneg _

/-- The collocation RMSE between a vector and itself vanishes. -/
theorem collocationRMSE_self {N : ℕ} (u : Fin N → ℝ) :
    collocationRMSE u u = 0 := by simp [collocationRMSE_apply]

/-- For $0 < N$, the collocation RMSE vanishes if and only if the two node vectors agree. -/
theorem collocationRMSE_eq_zero_iff {N : ℕ} (hN : 0 < N) (u uApprox : Fin N → ℝ) :
    collocationRMSE u uApprox = 0 ↔ u = uApprox := by
  have hnonneg : 0 ≤ (∑ j, (u j - uApprox j) ^ 2) / (N : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [collocationRMSE_apply, Real.sqrt_eq_zero hnonneg, div_eq_zero_iff]
  constructor
  · rintro (hsum | hN0)
    · rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (u j - uApprox j))] at hsum
      ext j; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hsum j (Finset.mem_univ j)))
    · exact absurd hN0 hN_pos.ne'
  · rintro rfl; exact Or.inl (by simp)

/-- Geometric mean $\exp\bigl(\frac{1}{m}\sum_{l=1}^m \ln \mathrm{RMSE}_l\bigr)$ over $m$
randomized trials. -/
def geometricMeanRMSE {m N : ℕ} (u : Fin N → ℝ) (uTrials : Fin m → Fin N → ℝ) : ℝ :=
  Real.exp ((1 / (m : ℝ)) * ∑ l, Real.log (collocationRMSE u (uTrials l)))

theorem geometricMeanRMSE_def {m N : ℕ} (u : Fin N → ℝ) (uTrials : Fin m → Fin N → ℝ) :
    geometricMeanRMSE u uTrials =
      Real.exp ((1 / (m : ℝ)) * ∑ l, Real.log (collocationRMSE u (uTrials l))) := by rfl

@[simp, grind =]
theorem geometricMeanRMSE_apply {m N : ℕ} (u : Fin N → ℝ) (uTrials : Fin m → Fin N → ℝ) :
    geometricMeanRMSE u uTrials =
      Real.exp ((1 / (m : ℝ)) * ∑ l, Real.log (collocationRMSE u (uTrials l))) := by rfl

/-- The geometric mean RMSE is strictly positive. -/
theorem geometricMeanRMSE_pos {m N : ℕ} (u : Fin N → ℝ) (uTrials : Fin m → Fin N → ℝ) :
    0 < geometricMeanRMSE u uTrials := Real.exp_pos _

/-- For $0 < m$ and strictly positive trial RMSEs, the $m$-th power of `geometricMeanRMSE` equals
the product of the $m$ trial RMSEs. -/
theorem geometricMeanRMSE_pow_eq_prod {m N : ℕ} (hm : 0 < m) {u : Fin N → ℝ}
    {uTrials : Fin m → Fin N → ℝ} (hpos : ∀ l, 0 < collocationRMSE u (uTrials l)) :
    (geometricMeanRMSE u uTrials) ^ m = ∏ l, collocationRMSE u (uTrials l) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [geometricMeanRMSE_apply, ← Real.exp_nat_mul,
    show (m : ℝ) * ((1 / (m : ℝ)) * ∑ l, Real.log (collocationRMSE u (uTrials l))) =
      ∑ l, Real.log (collocationRMSE u (uTrials l)) by
        rw [← mul_assoc, mul_one_div_cancel hm0, one_mul],
    Real.exp_sum]
  exact Finset.prod_congr rfl fun l _ ↦ Real.exp_log (hpos l)

/-- Equivalent base-$10$ representation
`geometricMeanRMSE u uTrials = 10 ^ ((1 / m) * ∑ l, logb 10 (collocationRMSE u (uTrials l)))`. -/
theorem geometricMeanRMSE_eq_ten_rpow_logb {m N : ℕ} (u : Fin N → ℝ)
    (uTrials : Fin m → Fin N → ℝ) :
    geometricMeanRMSE u uTrials =
      (10 : ℝ) ^ ((1 / (m : ℝ)) * ∑ l, Real.logb 10 (collocationRMSE u (uTrials l))) := by
  have hlog10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num), geometricMeanRMSE_apply]
  congr 1; simp_rw [Finset.mul_sum, Real.logb]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; field_simp

/-- When all $m > 0$ trials have equal strictly positive RMSE $c > 0$, `geometricMeanRMSE`
equals $c$. -/
theorem geometricMeanRMSE_const {m N : ℕ} (hm : 0 < m) {u : Fin N → ℝ}
    {uTrials : Fin m → Fin N → ℝ} {c : ℝ} (hc : 0 < c)
    (hconst : ∀ l, collocationRMSE u (uTrials l) = c) :
    geometricMeanRMSE u uTrials = c := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [geometricMeanRMSE_apply]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hm0, one_mul, Real.exp_log hc]

/-- Witness of the formula discrepancy in the source presentation: pairing base-$e$ exponential with
base-$10$ logarithm gives $\exp(-1) \neq 1/10$ on constant-RMSE trials with value $1/10$, whereas
the genuine geometric mean evaluates to $1/10$. -/
theorem exp_mean_logb_ten_ne_geometricMeanRMSE :
    Real.exp ((1 / (100 : ℝ)) * ∑ _l : Fin 100,
      Real.logb 10 (collocationRMSE (0 : Fin 121 → ℝ) (fun _ ↦ 1 / 10))) ≠
      geometricMeanRMSE (0 : Fin 121 → ℝ) (fun (_ : Fin 100) (_ : Fin 121) ↦ 1 / 10) := by
  have hrmse : collocationRMSE (0 : Fin 121 → ℝ) (fun _ ↦ 1 / 10) = 1 / 10 := by
    rw [collocationRMSE_apply]
    simp only [Pi.zero_apply, zero_sub, neg_sq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [show (121 : ℝ) * (1 / 10 : ℝ) ^ 2 / 121 = (1 / 10 : ℝ) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  have hgm := geometricMeanRMSE_const (m := 100) (N := 121)
    (u := 0) (uTrials := fun _ _ ↦ 1 / 10) (by norm_num) (by norm_num) (fun _ ↦ hrmse)
  have hlogb : Real.logb 10 (1 / 10 : ℝ) = -1 := by
    rw [show (1 / 10 : ℝ) = (10 : ℝ) ^ (-1 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)]
  have hexp_lhs : Real.exp ((1 / (100 : ℝ)) * ∑ _l : Fin 100,
      Real.logb 10 (collocationRMSE (0 : Fin 121 → ℝ) (fun _ ↦ 1 / 10))) = Real.exp (-1) := by
    rw [hrmse, hlogb]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hgm, hexp_lhs]
  have hinv : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
  linarith

end TrialRMSE

/-! ### Intended-Domain Instantiation of Theorem 1 on the Planar Unit Square -/

section SquareUnisolvence

/-- Almost sure nonsingularity of the MultiQuadric Kansa collocation matrix on the planar unit
square $\Omega = (0, 1)^2$ with mixed Dirichlet--Neumann boundary conditions and uniform
$(m + 1) \times (m + 1)$ grid collocation (`m ≥ 2`), for any continuous random center vector
$X$ admitting a probability density function. -/
theorem ae_isUnit_det_kansaMatrix_unitSquare {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (ℙ : MeasureTheory.Measure Ω₀) {m : ℕ} (hm : 2 ≤ m)
    (X : Ω₀ → Fin ((m + 1) ^ 2) → EuclideanSpace ℝ (Fin 2)) [HasPDF X ℙ]
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂ℙ, IsUnit (kansaMatrix v squareDirichletBoundary squareNeumannBoundary
      squareOutwardNormal ε ((m - 1) ^ 2) (squareGridPoints m) (X x)).det := by
  have hinj : Function.Injective (squareGridPoints m) := injective_squareGridPoints (by omega)
  exact ae_isUnit_det_kansaMatrix_of_unitNormal (by omega) ℙ X v squareOutwardNormal hε
    ((m - 1) ^ 2) isOpen_unitSquareDomain disjoint_squareBoundary frontier_unitSquareDomain_eq
    norm_squareOutwardNormal_eq_one
    (fun _ hi ↦ squareGridPoints_mem_domain hm hi)
    (fun _ _ _ _ h ↦ hinj h)
    (fun _ hk ↦ squareGridPoints_mem_frontier hm hk)
    (fun _ _ _ _ h ↦ hinj h)

/-- Almost sure nonsingularity and unique solvability of the MultiQuadric Kansa collocation
system on $\Omega = (0, 1)^2$ under the local uniform perturbation center distribution
`perturbedUniformMeasure (squareGridPoints m) δ` (`m ≥ 2`, `ε > 0`, `δ > 0`). -/
theorem perturbedUniform_unisolvence_unitSquare {m : ℕ} (hm : 2 ≤ m)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    MeasureTheory.IsProbabilityMeasure (perturbedUniformMeasure (squareGridPoints m) δ) ∧
      MeasureTheory.Integrable (perturbedUniformDensity (squareGridPoints m) δ)
        MeasureTheory.volume ∧
      ∀ᵐ C ∂(perturbedUniformMeasure (squareGridPoints m) δ),
        IsUnit (kansaMatrix v squareDirichletBoundary squareNeumannBoundary
          squareOutwardNormal ε ((m - 1) ^ 2) (squareGridPoints m) C).det ∧
        ∀ f g : EuclideanSpace ℝ (Fin 2) → ℝ, ∃! a : Fin ((m + 1) ^ 2) → ℝ,
          (∀ i : Fin ((m + 1) ^ 2), (i : ℕ) < (m - 1) ^ 2 →
            convectionDiffusionOp v (mqTrialFun ε C a) (squareGridPoints m i) =
              f (squareGridPoints m i)) ∧
          (∀ k : Fin ((m + 1) ^ 2), (m - 1) ^ 2 ≤ (k : ℕ) →
            mixedBoundaryOp squareDirichletBoundary squareNeumannBoundary squareOutwardNormal
              (mqTrialFun ε C a) (squareGridPoints m k) = g (squareGridPoints m k)) := by
  have hinj : Function.Injective (squareGridPoints m) := injective_squareGridPoints (by omega)
  obtain ⟨hprob, hint, hae⟩ := perturbedUniform_unisolvence (by omega) v squareOutwardNormal
    hε hδ ((m - 1) ^ 2) isOpen_unitSquareDomain disjoint_squareBoundary
    frontier_unitSquareDomain_eq.subset squareOutwardNormal_ne_zero
    (fun _ hi ↦ squareGridPoints_mem_domain hm hi)
    (fun _ _ _ _ h ↦ hinj h)
    (fun _ hk ↦ squareGridPoints_mem_frontier hm hk)
    (fun _ _ _ _ h ↦ hinj h)
  exact ⟨hprob, hint, hae.mono fun C hC ↦
    ⟨hC, existsUnique_collocation_of_isUnit_det_kansaMatrix hC⟩⟩

/-- Non-degenerate intended-domain sanity check on the Table 1 configuration $N = 441$ ($m = 20$,
$N_I = 361$, $N_B = 80$, $\varepsilon = 2.5$, $\delta = 0.01$, $\vec{v} = (1, 100)$): the domain is
nonempty open connected bounded, interior, Dirichlet, and Neumann grid nodes all coexist, the
manufactured reference function solves the PDE classically, and local uniform random perturbations
yield almost sure unisolvence. -/
theorem unitSquare_table1_example :
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 100]
    (20 + 1) ^ 2 = 441 ∧
      (20 - 1) ^ 2 = 361 ∧
      (∃ i : Fin ((20 + 1) ^ 2), (i : ℕ) < (20 - 1) ^ 2 ∧
        squareGridPoints 20 i ∈ unitSquareDomain) ∧
      (∃ k : Fin ((20 + 1) ^ 2), (20 - 1) ^ 2 ≤ (k : ℕ) ∧
        squareGridPoints 20 k ∈ squareDirichletBoundary) ∧
      (∃ k : Fin ((20 + 1) ^ 2), (20 - 1) ^ 2 ≤ (k : ℕ) ∧
        squareGridPoints 20 k ∈ squareNeumannBoundary) ∧
      IsClassicalConvectionDiffusionSol unitSquareDomain squareDirichletBoundary
        squareNeumannBoundary v squareOutwardNormal (squareRefForcing v)
        squareRefBoundaryDatum squareRefSol ∧
      ∀ᵐ C ∂(perturbedUniformMeasure (squareGridPoints 20) (1 / 100 : ℝ)),
        IsUnit (kansaMatrix v squareDirichletBoundary squareNeumannBoundary
          squareOutwardNormal (5 / 2 : ℝ) ((20 - 1) ^ 2) (squareGridPoints 20) C).det := by
  dsimp only
  refine ⟨by norm_num, by norm_num,
    exists_squareGridPoints_interior (by norm_num),
    exists_squareGridPoints_dirichlet (by norm_num),
    exists_squareGridPoints_neumann (by norm_num),
    isClassicalConvectionDiffusionSol_squareRefSol _, ?_⟩
  exact ((perturbedUniform_unisolvence_unitSquare (m := 20) (ε := (5 / 2 : ℝ))
    (δ := (1 / 100 : ℝ)) (by norm_num) (fun _ ↦ !₂[1, 100]) (by norm_num)
    (by norm_num)).2.2).mono fun _ h ↦ h.1

end SquareUnisolvence

end Papers.arxiv_2503_00963
