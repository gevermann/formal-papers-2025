module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miha Rot, Žiga Vaupotič, Andrej
   Kolar-Požun, Gregor Kosec, "Adaptive hyperviscosity stabilisation for the RBF-FD method in
   solving advection-dominated transport equations", arXiv:2510.18772,
   https://arxiv.org/abs/2510.18772, DOI: https://doi.org/10.1016/j.jcp.2026.114828. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.VoronoiCardinal
public import Papers.arxiv_2510_18772.EvolutionSchemes

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# RBF-FD Spatial Discretization, Dirichlet Enforcement, and PHS Parameter Selection

Formalization of the polyharmonic spline radial-basis-function finite-difference (RBF-FD) spatial
discretization, backward Euler LU linear system, Dirichlet boundary row-and-column modification,
and hybrid advection-hyperviscosity PHS parameter selection from Section 2 (`\label{sec:rbffd}`,
lines 124–236) and Subsection 3.3 (`\label{sec:parametrs}`, lines 448–465) of Miha Rot, Žiga
Vaupotič, Andrej Kolar-Požun, and Gregor Kosec, *Adaptive hyperviscosity stabilisation for the
RBF-FD method in solving advection-dominated transport equations* (`arXiv:2510.18772`):

1. **Scattered-node first-neighbor spacing, polynomial basis dimension, and unisolvency order**:
   `nodeNearestNeighborDist`, `firstNeighborSpacing` ($h = \max_i \min_{j \ne i} \|X_i - X_j\|$),
   homothetic scaling, `polyBasisDim` ($q = \binom{m + d}{m}$), `bayonaRecommendedStencil2D`
   ($n = 2q = (m + 1)(m + 2)$), and Fasshauer's threshold `phsMinMonomialOrder`
   ($\lceil k / 2 \rceil - 1$).
2. **Mass-matrix-free semidiscrete PDE discretization, backward Euler LU system, and Dirichlet
   boundary modification**: nodal Kronecker evaluation from
   `RadialBasis.globalPhsCardinal_evalMatrix_eq_one`, equivalence between the componentwise
   cardinal conservation law and `HasDerivAt u_h (-(D_h *ᵥ u_h t)) t`, backward Euler LU form, and
   `dirichletModifiedMatrix` / `dirichletModifiedRHS` / `dirichletModifiedVec` with interior-system
   and block-determinant invertibility reductions.
3. **Exact odd-PHS regularity thresholds and hybrid parameter selection**:
   `contDiff_polyharmonicKernel_iff_of_odd`, `contDiff_two_mul_polyharmonicKernel_iff_of_odd`
   ($C^{2\alpha} \iff 2\alpha + 1 \le k$), `contDiff_one_polyharmonicKernel_iff_of_odd`
   ($C^1 \iff 3 \le k$), minimality of $k = 3$ for advection and $k = 2\alpha + 1$ for
   hyperviscosity, and hybrid stabilised RBF-FD operator assembly.

## Main declarations

- `Papers.«arxiv-2510.18772».nodeNearestNeighborDist`,
  `Papers.«arxiv-2510.18772».firstNeighborSpacing`,
  `Papers.«arxiv-2510.18772».firstNeighborSpacing_pos_of_injective`,
  `Papers.«arxiv-2510.18772».exists_ne_norm_sub_le_firstNeighborSpacing`,
  `Papers.«arxiv-2510.18772».firstNeighborSpacing_homothety`.
- `Papers.«arxiv-2510.18772».polyBasisDim`, `Papers.«arxiv-2510.18772».bayonaRecommendedStencil2D`,
  `Papers.«arxiv-2510.18772».card_principalLattice_eq_polyBasisDim`,
  `Papers.«arxiv-2510.18772».phsMinMonomialOrder`,
  `Papers.«arxiv-2510.18772».isUnit_phsSaddleMatrix_iff_of_phsMinMonomialOrder_le`.
- `Papers.«arxiv-2510.18772».hasDerivAt_semidiscrete_rbffd_iff`,
  `Papers.«arxiv-2510.18772».one_add_smul_mulVec_eq_iff`,
  `Papers.«arxiv-2510.18772».dirichletModifiedMatrix`,
  `Papers.«arxiv-2510.18772».dirichletModifiedRHS`,
  `Papers.«arxiv-2510.18772».dirichletModifiedVec`,
  `Papers.«arxiv-2510.18772».dirichletModifiedMatrix_mulVec_eq_vec_iff`,
  `Papers.«arxiv-2510.18772».isUnit_dirichletModifiedMatrix_iff`.
- `Papers.«arxiv-2510.18772».contDiff_polyharmonicKernel_iff_of_odd`,
  `Papers.«arxiv-2510.18772».contDiff_two_mul_polyharmonicKernel_iff_of_odd`,
  `Papers.«arxiv-2510.18772».isLeast_odd_contDiff_two_mul_polyharmonicKernel`,
  `Papers.«arxiv-2510.18772».contDiff_one_polyharmonicKernel_iff_of_odd`,
  `Papers.«arxiv-2510.18772».isLeast_odd_contDiff_one_polyharmonicKernel`,
  `Papers.«arxiv-2510.18772».hybridStabilisedDiffMatrix`.

## Source correspondence

- `adaptiveHyperviscosity.tex` (`arXiv:2510.18772`):
  - `\label{sec:rbffd_approx}`, `\label{eq:pointwise_rbf_interp}`, `\label{eq:local_interp_system}`
    (lines 128–187): `nodeNearestNeighborDist`, `firstNeighborSpacing`, `polyBasisDim`,
    `card_principalLattice_eq_polyBasisDim`, `bayonaRecommendedStencil2D`, `phsMinMonomialOrder`,
    `isUnit_phsSaddleMatrix_iff_of_phsMinMonomialOrder_le`.
  - Subsection 2.2, `\label{eq:conservation_law}`, `\label{eq:differentiation_matrix}`,
    `\label{eq:semi_discrete_scheme}`, `\label{eq:implicit_euler}` (lines 188–236):
    `sum_globalPhsCardinal_mul_eq`, `hasDerivAt_semidiscrete_rbffd_iff`,
    `one_add_smul_mulVec_eq_iff`, `implicitEuler_rbffd_step_iff`, `dirichletModifiedMatrix`,
    `dirichletModifiedRHS`, `dirichletModifiedVec`, `dirichletModifiedMatrix_mulVec_eq_rhs_iff`,
    `dirichletModifiedMatrix_mulVec_eq_vec_iff`, `det_dirichletModifiedMatrix`,
    `isUnit_dirichletModifiedMatrix_iff`.
  - `\label{sec:parametrs}` (lines 448–459, 555): `contDiff_polyharmonicKernel_iff_of_odd`,
    `contDiff_two_mul_polyharmonicKernel_iff_of_odd`,
    `isLeast_odd_contDiff_two_mul_polyharmonicKernel`,
    `contDiff_one_polyharmonicKernel_iff_of_odd`, `isLeast_odd_contDiff_one_polyharmonicKernel`,
    `hybridStabilisedDiffMatrix`, `hybrid_biharmonic_parameters_2d`.
-/

public section

namespace Papers.arxiv_2510_18772

open scoped Matrix Topology

/-! ### 1. Mesh Spacing, Polynomial Basis Sizing, and Unisolvency Order -/

section MeshAndBasisSizing

section FirstNeighborSpacing
variable {d : ℕ} {ν : Type*} [Fintype ν] [DecidableEq ν]

private lemma univ_erase_nonempty [Nontrivial ν] (i : ν) : (Finset.univ.erase i).Nonempty := by
  obtain ⟨j, hj⟩ := exists_ne i; exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩

/-- Nearest-neighbor distance $\min_{j \in \nu \setminus \{i\}} \|X_i - X_j\|$ at node `i`
(guarded as `0` when `ν \ {i}` is empty). -/
noncomputable def nodeNearestNeighborDist (X : ν → EuclideanSpace ℝ (Fin d)) (i : ν) : ℝ :=
  if h : (Finset.univ.erase i).Nonempty then
    (Finset.univ.erase i).inf' h fun j ↦ ‖X i - X j‖
  else 0

theorem nodeNearestNeighborDist_def (X : ν → EuclideanSpace ℝ (Fin d)) (i : ν) :
    nodeNearestNeighborDist X i = if h : (Finset.univ.erase i).Nonempty then
      (Finset.univ.erase i).inf' h fun j ↦ ‖X i - X j‖ else 0 := by rfl

/-- `nodeNearestNeighborDist` is nonnegative for every node configuration `X` and index `i`. -/
theorem nodeNearestNeighborDist_nonneg (X : ν → EuclideanSpace ℝ (Fin d)) (i : ν) :
    0 ≤ nodeNearestNeighborDist X i := by
  rw [nodeNearestNeighborDist_def]; split_ifs with h
  · exact Finset.le_inf' h _ fun _ _ ↦ norm_nonneg _
  · exact le_rfl

/-- At every node `i`, `nodeNearestNeighborDist X i` bounds `‖X i - X j‖` below for all `j ≠ i`. -/
theorem nodeNearestNeighborDist_le_of_ne (X : ν → EuclideanSpace ℝ (Fin d)) {i j : ν}
    (hij : j ≠ i) : nodeNearestNeighborDist X i ≤ ‖X i - X j‖ := by
  have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
  have hne : (Finset.univ.erase i).Nonempty := ⟨j, hmem⟩
  rw [nodeNearestNeighborDist_def]; simp only [hne, ↓reduceDIte]; exact Finset.inf'_le _ hmem

/-- Largest first-neighbor distance $h = \max_{i \in \nu} \min_{j \in \nu \setminus \{i\}}
\|X_i - X_j\|$ of a scattered node family `X` (guarded cleanly as `0` when `Subsingleton ν`). -/
noncomputable def firstNeighborSpacing (X : ν → EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h : (Finset.univ : Finset ν).Nonempty then Finset.univ.sup' h (nodeNearestNeighborDist X)
  else 0

theorem firstNeighborSpacing_def (X : ν → EuclideanSpace ℝ (Fin d)) :
    firstNeighborSpacing X = if h : (Finset.univ : Finset ν).Nonempty then
      Finset.univ.sup' h (nodeNearestNeighborDist X) else 0 := by rfl

/-- When `Subsingleton ν`, `firstNeighborSpacing X = 0`. -/
theorem firstNeighborSpacing_of_subsingleton [Subsingleton ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) : firstNeighborSpacing X = 0 := by
  have hzero : ∀ i : ν, nodeNearestNeighborDist X i = 0 := fun i ↦ by
    have hempty : ¬ (Finset.univ.erase i).Nonempty := fun ⟨j, hj⟩ ↦
      (Finset.mem_erase.mp hj).1 (Subsingleton.elim j i)
    rw [nodeNearestNeighborDist_def]; simp [hempty]
  rw [firstNeighborSpacing_def]; split_ifs with h
  · exact le_antisymm (Finset.sup'_le h _ fun i _ ↦ (hzero i).le)
      (by obtain ⟨i₀, hi₀⟩ := h; exact (hzero i₀).symm.le.trans (Finset.le_sup' _ hi₀))
  · rfl

/-- Explicit max-min representation of `firstNeighborSpacing` when every `univ.erase i` is
nonempty. -/
theorem firstNeighborSpacing_eq_sup_inf [Nonempty ν] (X : ν → EuclideanSpace ℝ (Fin d))
    (hne : ∀ i : ν, (Finset.univ.erase i).Nonempty) :
    firstNeighborSpacing X = Finset.univ.sup' Finset.univ_nonempty fun i ↦
      (Finset.univ.erase i).inf' (hne i) fun j ↦ ‖X i - X j‖ := by
  have huniv : (Finset.univ : Finset ν).Nonempty := Finset.univ_nonempty
  rw [firstNeighborSpacing_def]; simp only [huniv, ↓reduceDIte]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ by
    rw [nodeNearestNeighborDist_def]; simp [hne i]

/-- Every node's nearest-neighbor distance is at most `firstNeighborSpacing X`. -/
theorem nodeNearestNeighborDist_le_firstNeighborSpacing (X : ν → EuclideanSpace ℝ (Fin d))
    (i : ν) : nodeNearestNeighborDist X i ≤ firstNeighborSpacing X := by
  have huniv : (Finset.univ : Finset ν).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [firstNeighborSpacing_def]; simp only [huniv, ↓reduceDIte]
  exact Finset.le_sup' (nodeNearestNeighborDist X) (Finset.mem_univ i)

/-- `firstNeighborSpacing X` is nonnegative for every finite node family `X`. -/
theorem firstNeighborSpacing_nonneg (X : ν → EuclideanSpace ℝ (Fin d)) :
    0 ≤ firstNeighborSpacing X := by
  rw [firstNeighborSpacing_def]; split_ifs with h
  · obtain ⟨i, _⟩ := h
    exact (nodeNearestNeighborDist_nonneg X i).trans
      (Finset.le_sup' (nodeNearestNeighborDist X) (Finset.mem_univ i))
  · exact le_rfl

/-- **First-neighbor spacing witness bound**: on `[Nontrivial ν]`, every node `i` has a distinct
node `j ≠ i` within distance `firstNeighborSpacing X`. -/
theorem exists_ne_norm_sub_le_firstNeighborSpacing [Nontrivial ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (i : ν) :
    ∃ j ≠ i, ‖X i - X j‖ ≤ firstNeighborSpacing X := by
  have hne := univ_erase_nonempty (ν := ν) i
  obtain ⟨j, hj, hmin⟩ := Finset.exists_mem_eq_inf' hne fun j ↦ ‖X i - X j‖
  have hval : nodeNearestNeighborDist X i = ‖X i - X j‖ := by
    rw [nodeNearestNeighborDist_def]; simp [hne, hmin]
  exact ⟨j, (Finset.mem_erase.mp hj).1,
    hval.symm.le.trans (nodeNearestNeighborDist_le_firstNeighborSpacing X i)⟩

/-- Upper-bound characterization of `firstNeighborSpacing X` on `[Nontrivial ν]`. -/
theorem firstNeighborSpacing_le_iff [Nontrivial ν] {X : ν → EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    firstNeighborSpacing X ≤ r ↔ ∀ i : ν, ∃ j ≠ i, ‖X i - X j‖ ≤ r := by
  refine ⟨fun hr i ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨j, hji, hj⟩ := exists_ne_norm_sub_le_firstNeighborSpacing X i
    exact ⟨j, hji, hj.trans hr⟩
  · have huniv : (Finset.univ : Finset ν).Nonempty := Finset.univ_nonempty
    rw [firstNeighborSpacing_def]; simp only [huniv, ↓reduceDIte]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    obtain ⟨j, hji, hjr⟩ := h i; exact (nodeNearestNeighborDist_le_of_ne X hji).trans hjr

/-- **Strict positivity of `firstNeighborSpacing`** for injective node families on `[Nontrivial ν]`.
-/
theorem firstNeighborSpacing_pos_of_injective [Nontrivial ν]
    {X : ν → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X) :
    0 < firstNeighborSpacing X := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ν)
  have hne := univ_erase_nonempty (ν := ν) i₀
  have hpos : 0 < nodeNearestNeighborDist X i₀ := by
    rw [nodeNearestNeighborDist_def]; simp only [hne, ↓reduceDIte, Finset.lt_inf'_iff]
    exact fun j hj ↦ norm_sub_pos_iff.mpr fun heq ↦ (Finset.mem_erase.mp hj).1 (hX heq.symm)
  exact hpos.trans_le (nodeNearestNeighborDist_le_firstNeighborSpacing X i₀)

private lemma nodeNearestNeighborDist_homothety (x_c : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (X : ν → EuclideanSpace ℝ (Fin d)) (i : ν) :
    nodeNearestNeighborDist (fun k ↦ x_c + s • X k) i = |s| * nodeNearestNeighborDist X i := by
  rw [nodeNearestNeighborDist_def, nodeNearestNeighborDist_def]; split_ifs with h
  · have hnorm : ∀ j : ν, ‖(x_c + s • X i) - (x_c + s • X j)‖ = |s| * ‖X i - X j‖ := fun j ↦ by
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
    simp_rw [hnorm]; refine le_antisymm ?_ (Finset.le_inf' h _ fun j hj ↦
      mul_le_mul_of_nonneg_left (Finset.inf'_le _ hj) (abs_nonneg s))
    obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_mem_eq_inf' h fun j ↦ ‖X i - X j‖
    exact (Finset.inf'_le _ hj₀).trans_eq (by rw [hmin])
  · simp

/-- **Homothetic dilation scaling of `firstNeighborSpacing`**: under
$X_i \mapsto x_c + s \cdot X_i$, the first-neighbor spacing scales by $|s|$. -/
theorem firstNeighborSpacing_homothety (x_c : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (X : ν → EuclideanSpace ℝ (Fin d)) :
    firstNeighborSpacing (fun i ↦ x_c + s • X i) = |s| * firstNeighborSpacing X := by
  rw [firstNeighborSpacing_def, firstNeighborSpacing_def]; split_ifs with h
  · simp_rw [nodeNearestNeighborDist_homothety x_c s X]
    refine le_antisymm (Finset.sup'_le h _ fun i hi ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' _ hi) (abs_nonneg s)) ?_
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' h (nodeNearestNeighborDist X)
    exact (by rw [hmax] : |s| * Finset.univ.sup' h (nodeNearestNeighborDist X) =
      |s| * nodeNearestNeighborDist X i₀).le.trans
      (Finset.le_sup' (fun i ↦ |s| * nodeNearestNeighborDist X i) hi₀)
  · simp

end FirstNeighborSpacing

/-- Dimension $q = \binom{m + d}{m}$ of the space of $d$-variate polynomials of total degree at
most $m$ augmenting local RBF-FD stencils. -/
def polyBasisDim (d m : ℕ) : ℕ := (m + d).choose m

theorem polyBasisDim_def (d m : ℕ) : polyBasisDim d m = (m + d).choose m := by rfl

/-- Commuted binomial representation `polyBasisDim d m = (d + m).choose m`. -/
theorem polyBasisDim_eq_choose_add (d m : ℕ) : polyBasisDim d m = (d + m).choose m := by
  rw [polyBasisDim_def, Nat.add_comm]

/-- Bridge between `MvPolynomial.PrincipalLattice d m` cardinality and `polyBasisDim d m`. -/
theorem card_principalLattice_eq_polyBasisDim (d m : ℕ) :
    Fintype.card (MvPolynomial.PrincipalLattice d m) = polyBasisDim d m := by
  rw [MvPolynomial.card_principalLattice, polyBasisDim_eq_choose_add]

/-- Bridge between `RadialBasis.euclideanPolySubspace d m` dimension and `polyBasisDim d m`. -/
theorem finrank_euclideanPolySubspace_eq_polyBasisDim (d m : ℕ) :
    Module.finrank ℝ (RadialBasis.euclideanPolySubspace d m) = polyBasisDim d m := by
  rw [RadialBasis.finrank_euclideanPolySubspace, polyBasisDim_eq_choose_add]

/-- Every degree-$m$ unisolvent stencil in $\mathbb{R}^d$ has at least `polyBasisDim d m` nodes. -/
theorem polyBasisDim_le_card_of_isPolyUnisolventOn {d m : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (huni : RadialBasis.IsPolyUnisolventOn d m x) :
    polyBasisDim d m ≤ Fintype.card ι := by
  rw [polyBasisDim_eq_choose_add]; exact RadialBasis.choose_le_card_of_isPolyUnisolventOn huni

/-- Bayona's recommended 2D RBF-FD stencil size $n = 2 q = 2 \binom{m + 2}{m}$. -/
def bayonaRecommendedStencil2D (m : ℕ) : ℕ := 2 * polyBasisDim 2 m

theorem bayonaRecommendedStencil2D_def (m : ℕ) :
    bayonaRecommendedStencil2D m = 2 * polyBasisDim 2 m := by rfl

/-- Exact quadratic closed form `bayonaRecommendedStencil2D m = (m + 1) * (m + 2)`. -/
theorem bayonaRecommendedStencil2D_eq_mul (m : ℕ) :
    bayonaRecommendedStencil2D m = (m + 1) * (m + 2) := by
  rw [bayonaRecommendedStencil2D_def, polyBasisDim_def]
  induction m with
  | zero => decide
  | succ k ih =>
    have hstep : (k + 1 + 2).choose (k + 1) = (k + 2).choose k + (k + 2).choose (k + 1) :=
      Nat.choose_succ_succ (k + 2) k
    rw [hstep, Nat.choose_succ_self_right (k + 1), Nat.mul_add, ih]; ring

/-- Default 2D advection stencil size for quadratic augmentation ($m = 2 \implies n = 12$). -/
@[simp, grind =] theorem bayonaRecommendedStencil2D_two : bayonaRecommendedStencil2D 2 = 12 := by
  decide

/-- Full-order 2D hyperviscosity stencil size for $\alpha = 4$, $m = 8$ ($n = 90$). -/
@[simp, grind =] theorem bayonaRecommendedStencil2D_eight : bayonaRecommendedStencil2D 8 = 90 := by
  decide

/-- Fasshauer's minimal polynomial augmentation degree $\lceil k / 2 \rceil - 1$ (`(k + 1) / 2 - 1`)
ensuring conditional positive-definite saddle-point unisolvency of order-$k$ PHS kernels. -/
def phsMinMonomialOrder (k : ℕ) : ℕ := (k + 1) / 2 - 1

theorem phsMinMonomialOrder_def (k : ℕ) : phsMinMonomialOrder k = (k + 1) / 2 - 1 := by rfl

/-- For odd PHS order $k$, `phsMinMonomialOrder k = k / 2`. -/
theorem phsMinMonomialOrder_of_odd {k : ℕ} (hk : Odd k) : phsMinMonomialOrder k = k / 2 := by
  obtain ⟨m, rfl⟩ := hk; rw [phsMinMonomialOrder_def]; omega

/-- Shankar's odd-PHS pairing $k = 2m + 1$ satisfies `phsMinMonomialOrder (2 * m + 1) = m`. -/
@[simp, grind =] theorem phsMinMonomialOrder_two_mul_add_one (m : ℕ) :
    phsMinMonomialOrder (2 * m + 1) = m := by rw [phsMinMonomialOrder_def]; omega

/-- **Fasshauer odd-PHS saddle-point unisolvency theorem**: for odd $k$, any augmentation degree
$m \ge \mathrm{phsMinMonomialOrder}(k)$, and pairwise distinct stencil nodes `x`,
`RadialBasis.phsSaddleMatrix d k m x` is invertible iff `x` is degree-$m$ polynomially unisolvent.
-/
theorem isUnit_phsSaddleMatrix_iff_of_phsMinMonomialOrder_le {d k m : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (hk : Odd k) (hm : phsMinMonomialOrder k ≤ m)
    {x : ι → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    IsUnit (RadialBasis.phsSaddleMatrix d k m x) ↔ RadialBasis.IsPolyUnisolventOn d m x := by
  rw [phsMinMonomialOrder_of_odd hk] at hm
  exact RadialBasis.isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn (Odd.pos hk) hm hx

end MeshAndBasisSizing

/-! ### 2. Semidiscrete PDE Discretization, Backward Euler LU Form, and Dirichlet Enforcement -/

section SpatialPDEDiscretization

/-- Nodal Kronecker identity $\sum_i \Psi_i(X_j) v_i = v_j$ deduced directly from
`RadialBasis.globalPhsCardinal_evalMatrix_eq_one`. -/
theorem sum_globalPhsCardinal_mul_eq {d k m : ℕ} {ν : Type*} [Fintype ν] [DecidableEq ν]
    {X : ν → EuclideanSpace ℝ (Fin d)} {S : ν → Finset ν} {σ : EuclideanSpace ℝ (Fin d) → ν}
    (hσ : ∀ j, σ (X j) = j) (hS : ∀ j, j ∈ S j)
    (hunit : ∀ j, IsUnit (RadialBasis.phsSaddleMatrix d k m (fun r : S j ↦ X r.1)))
    (v : ν → ℝ) (j : ν) :
    ∑ i : ν, RadialBasis.globalPhsCardinal d k m X S σ i (X j) * v i = v j := by
  have heval := RadialBasis.globalPhsCardinal_evalMatrix_eq_one hσ hS hunit
  have hvec : (Matrix.of fun r i ↦ RadialBasis.globalPhsCardinal d k m X S σ i (X r)) *ᵥ v = v := by
    rw [heval, Matrix.one_mulVec]
  simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply] using congr_fun hvec j

/-- **Mass-matrix-free semidiscrete RBF-FD conservation law**: for pairwise distinct nodes `X`
with unisolvent local stencils containing their centers, the $N$ componentwise cardinal equations
$\partial_t \sum_i \Psi_i(X_j) u_h(t)_i = -\sum_i (\mathcal{L}\Psi_i)(X_j) u_h(t)_i$ are
equivalent to the vector ODE $\partial_t u_h(t) = -D_h u_h(t)$ with
`D_h = RadialBasis.rbffdMatrix d k m X S (RadialBasis.nearestNode X) L`. -/
theorem hasDerivAt_semidiscrete_rbffd_iff {d k m : ℕ} {ν : Type*} [Fintype ν] [Nonempty ν]
    [DecidableEq ν] {X : ν → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    {S : ν → Finset ν} (hS : ∀ j, j ∈ S j)
    (hunit : ∀ j, IsUnit (RadialBasis.phsSaddleMatrix d k m (fun r : S j ↦ X r.1)))
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (u_h : ℝ → ν → ℝ) (t : ℝ) :
    (∀ j : ν, HasDerivAt
      (fun τ ↦ ∑ i : ν,
        RadialBasis.globalPhsCardinal d k m X S (RadialBasis.nearestNode X) i (X j) * u_h τ i)
      (-∑ i : ν,
        L (RadialBasis.globalPhsCardinal d k m X S (RadialBasis.nearestNode X) i) (X j) *
          u_h t i) t) ↔
    HasDerivAt u_h
      (-(RadialBasis.rbffdMatrix d k m X S (RadialBasis.nearestNode X) L *ᵥ u_h t)) t := by
  have hnodal (j : ν) (τ : ℝ) : (∑ i : ν, RadialBasis.globalPhsCardinal d k m X S
      (RadialBasis.nearestNode X) i (X j) * u_h τ i) = u_h τ j :=
    sum_globalPhsCardinal_mul_eq (RadialBasis.nearestNode_node_of_injective hX) hS hunit (u_h τ) j
  have hrhs (j : ν) : (-∑ i : ν, L (RadialBasis.globalPhsCardinal d k m X S
      (RadialBasis.nearestNode X) i) (X j) * u_h t i) =
      (-(RadialBasis.rbffdMatrix d k m X S (RadialBasis.nearestNode X) L *ᵥ u_h t)) j := by
    simp [Matrix.mulVec, dotProduct]
  rw [hasDerivAt_pi]
  exact forall_congr' fun j ↦ by
    rw [show (fun τ ↦ ∑ i : ν,
          RadialBasis.globalPhsCardinal d k m X S (RadialBasis.nearestNode X) i (X j) * u_h τ i) =
        fun τ ↦ u_h τ j from funext (hnodal j), hrhs j]

section BackwardEulerLU
variable {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- Equivalence between the LU linear system $(I + \Delta t \, D_h) u^{n+1} = u^n$ and the
backward Euler update $u^{n+1} = u^n - \Delta t \, D_h u^{n+1}$. -/
theorem one_add_smul_mulVec_eq_iff (Δt : ℝ) (D_h : Matrix ν ν ℝ) (u_next u_curr : ν → ℝ) :
    (1 + Δt • D_h) *ᵥ u_next = u_curr ↔ u_next = u_curr - Δt • (D_h *ᵥ u_next) := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  exact ⟨eq_sub_of_add_eq, add_eq_of_eq_sub⟩

/-- Unstabilised backward Euler propagator identity
`implicitEulerEvolution Δt (-D_h) = (1 + Δt • D_h)⁻¹`. -/
theorem implicitEulerEvolution_neg (Δt : ℝ) (D_h : Matrix ν ν ℝ) :
    implicitEulerEvolution Δt (-D_h) = (1 + Δt • D_h)⁻¹ := by
  rw [implicitEulerEvolution_def, smul_neg, sub_neg_eq_add]

/-- When $I + \Delta t \, D_h$ is nonsingular, $u^{n+1} = u^n - \Delta t \, D_h u^{n+1}$ is
equivalent to $u^{n+1} = \mathrm{implicitEulerEvolution}\,\Delta t\,(-D_h) *ᵥ u^n$. -/
theorem implicitEuler_rbffd_step_iff {Δt : ℝ} {D_h : Matrix ν ν ℝ}
    (hu : IsUnit (1 + Δt • D_h)) (u_next u_curr : ν → ℝ) :
    u_next = u_curr - Δt • (D_h *ᵥ u_next) ↔
      u_next = implicitEulerEvolution Δt (-D_h) *ᵥ u_curr := by
  have hu' : IsUnit (1 - Δt • (-D_h)) := by rwa [smul_neg, sub_neg_eq_add]
  rw [← one_add_smul_mulVec_eq_iff, ← implicitEuler_step_iff hu', Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec, smul_neg, sub_neg_eq_add]

end BackwardEulerLU

section DirichletBoundaryModification
variable {ν : Type*} [DecidableEq ν]

/-- Dirichlet-modified system matrix obtained from `A` by replacing all rows and columns belonging
to the boundary node set `B` with rows and columns of the identity matrix. -/
def dirichletModifiedMatrix (B : Finset ν) (A : Matrix ν ν ℝ) : Matrix ν ν ℝ :=
  Matrix.of fun i j ↦ if i ∈ B ∨ j ∈ B then (if i = j then 1 else 0) else A i j

theorem dirichletModifiedMatrix_def (B : Finset ν) (A : Matrix ν ν ℝ) :
    dirichletModifiedMatrix B A =
      Matrix.of fun i j ↦ if i ∈ B ∨ j ∈ B then (if i = j then 1 else 0) else A i j := by rfl

@[simp, grind =] theorem dirichletModifiedMatrix_apply (B : Finset ν) (A : Matrix ν ν ℝ)
    (i j : ν) : dirichletModifiedMatrix B A i j =
      if i ∈ B ∨ j ∈ B then (if i = j then 1 else 0) else A i j := by rfl

@[simp, grind =] theorem dirichletModifiedMatrix_empty (A : Matrix ν ν ℝ) :
    dirichletModifiedMatrix ∅ A = A := by ext i j; simp

/-- Row-and-column identity replacement preserves matrix symmetry. -/
theorem isSymm_dirichletModifiedMatrix {B : Finset ν} {A : Matrix ν ν ℝ} (hA : A.IsSymm) :
    (dirichletModifiedMatrix B A).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, dirichletModifiedMatrix_apply]
  by_cases h : i ∈ B ∨ j ∈ B
  · have h' : j ∈ B ∨ i ∈ B := h.symm; simp only [h, h', ↓reduceIte, eq_comm]
  · have h' : ¬ (j ∈ B ∨ i ∈ B) := fun hc ↦ h hc.symm
    simp only [h, h', ↓reduceIte]; exact hA.apply i j

/-- Modified right-hand side vector for inhomogeneous Dirichlet boundary data `g` on `B` under
symmetric row-and-column elimination (`g i` on `B`, `b i - ∑ j ∈ B, A i j * g j` off `B`). -/
def dirichletModifiedRHS (B : Finset ν) (A : Matrix ν ν ℝ) (b g : ν → ℝ) : ν → ℝ :=
  fun i ↦ if i ∈ B then g i else b i - ∑ j ∈ B, A i j * g j

theorem dirichletModifiedRHS_def (B : Finset ν) (A : Matrix ν ν ℝ) (b g : ν → ℝ) :
    dirichletModifiedRHS B A b g =
      fun i ↦ if i ∈ B then g i else b i - ∑ j ∈ B, A i j * g j := by rfl

@[simp, grind =] theorem dirichletModifiedRHS_apply (B : Finset ν) (A : Matrix ν ν ℝ)
    (b g : ν → ℝ) (i : ν) :
    dirichletModifiedRHS B A b g i = if i ∈ B then g i else b i - ∑ j ∈ B, A i j * g j := by rfl

/-- Modified right-hand side vector for homogeneous Dirichlet boundary conditions (`0` on `B`,
untouched interior forcing `b i` off `B`). -/
def dirichletModifiedVec (B : Finset ν) (b : ν → ℝ) : ν → ℝ :=
  fun i ↦ if i ∈ B then 0 else b i

theorem dirichletModifiedVec_def (B : Finset ν) (b : ν → ℝ) :
    dirichletModifiedVec B b = fun i ↦ if i ∈ B then 0 else b i := by rfl

@[simp, grind =] theorem dirichletModifiedVec_apply (B : Finset ν) (b : ν → ℝ) (i : ν) :
    dirichletModifiedVec B b i = if i ∈ B then 0 else b i := by rfl

@[simp, grind =] theorem dirichletModifiedRHS_zero (B : Finset ν) (A : Matrix ν ν ℝ) (b : ν → ℝ) :
    dirichletModifiedRHS B A b 0 = dirichletModifiedVec B b := by ext i; simp

section FiniteDirichletSystem
variable [Fintype ν]

private lemma dirichletModifiedMatrix_mulVec_of_mem (B : Finset ν) (A : Matrix ν ν ℝ)
    (u : ν → ℝ) {i : ν} (hi : i ∈ B) :
    (dirichletModifiedMatrix B A *ᵥ u) i = u i := by
  simp only [Matrix.mulVec, dotProduct, dirichletModifiedMatrix_apply, hi, true_or, ↓reduceIte,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]

private lemma dirichletModifiedMatrix_mulVec_of_notMem (B : Finset ν) (A : Matrix ν ν ℝ)
    (u : ν → ℝ) {i : ν} (hi : i ∉ B) :
    (dirichletModifiedMatrix B A *ᵥ u) i = ∑ j ∈ Bᶜ, A i j * u j := by
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_compl_add_sum B]
  have hB : ∑ j ∈ B, dirichletModifiedMatrix B A i j * u j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by have hne : i ≠ j := fun h ↦ hi (h ▸ hj); simp [hj, hne]
  rw [hB, add_zero]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [hi, Finset.mem_compl.mp hj]

/-- **Homogeneous Dirichlet row-and-column system characterization**: solving
`dirichletModifiedMatrix B A *ᵥ u = dirichletModifiedVec B b` enforces `u i = 0` on `B` together
with the exact interior equations `∑ j ∈ Bᶜ, A i j * u j = b i` for all `i ∉ B`. -/
theorem dirichletModifiedMatrix_mulVec_eq_vec_iff (B : Finset ν) (A : Matrix ν ν ℝ)
    (u b : ν → ℝ) :
    dirichletModifiedMatrix B A *ᵥ u = dirichletModifiedVec B b ↔
      (∀ i ∈ B, u i = 0) ∧ ∀ i ∉ B, ∑ j ∈ Bᶜ, A i j * u j = b i := by
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨hB, hint⟩ ↦ ?_⟩
  · have hi_eq := congr_fun h i
    rw [dirichletModifiedMatrix_mulVec_of_mem B A u hi] at hi_eq; simpa [hi] using hi_eq
  · have hi_eq := congr_fun h i
    rw [dirichletModifiedMatrix_mulVec_of_notMem B A u hi] at hi_eq; simpa [hi] using hi_eq
  · ext i; by_cases hi : i ∈ B
    · rw [dirichletModifiedMatrix_mulVec_of_mem B A u hi, hB i hi]; simp [hi]
    · rw [dirichletModifiedMatrix_mulVec_of_notMem B A u hi, hint i hi]; simp [hi]

/-- **Inhomogeneous Dirichlet row-and-column system characterization**: solving
`dirichletModifiedMatrix B A *ᵥ u = dirichletModifiedRHS B A b g` enforces `u i = g i` on `B`
and the exact interior equations `(A *ᵥ u) i = b i` for all `i ∉ B`. -/
theorem dirichletModifiedMatrix_mulVec_eq_rhs_iff (B : Finset ν) (A : Matrix ν ν ℝ)
    (u b g : ν → ℝ) :
    dirichletModifiedMatrix B A *ᵥ u = dirichletModifiedRHS B A b g ↔
      (∀ i ∈ B, u i = g i) ∧ ∀ i ∉ B, (A *ᵥ u) i = b i := by
  refine ⟨fun h ↦ ?_, fun ⟨hB, hint⟩ ↦ ?_⟩
  · have hB : ∀ i ∈ B, u i = g i := fun i hi ↦ by
      have hi_eq := congr_fun h i
      rw [dirichletModifiedMatrix_mulVec_of_mem B A u hi] at hi_eq; simpa [hi] using hi_eq
    refine ⟨hB, fun i hi ↦ ?_⟩
    have hi_eq := congr_fun h i
    rw [dirichletModifiedMatrix_mulVec_of_notMem B A u hi] at hi_eq
    simp only [dirichletModifiedRHS_apply, hi, ↓reduceIte] at hi_eq
    have hsumB : ∑ j ∈ B, A i j * u j = ∑ j ∈ B, A i j * g j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hB j hj]
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_compl_add_sum B, hsumB]; linarith
  · ext i; by_cases hi : i ∈ B
    · rw [dirichletModifiedMatrix_mulVec_of_mem B A u hi, hB i hi]; simp [hi]
    · rw [dirichletModifiedMatrix_mulVec_of_notMem B A u hi]
      simp only [dirichletModifiedRHS_apply, hi, ↓reduceIte]
      have hfull := hint i hi
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_compl_add_sum B] at hfull
      have hsumB : ∑ j ∈ B, A i j * u j = ∑ j ∈ B, A i j * g j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hB j hj]
      linarith

/-- **Block-determinant reduction**: the determinant of `dirichletModifiedMatrix B A` equals the
determinant of the interior principal submatrix of `A` on `{x // x ∉ B}`. -/
theorem det_dirichletModifiedMatrix (B : Finset ν) (A : Matrix ν ν ℝ) :
    (dirichletModifiedMatrix B A).det =
      (A.submatrix (fun i : {x // x ∉ B} ↦ i.1) (fun j : {x // x ∉ B} ↦ j.1)).det := by
  let e : {x // x ∈ B} ⊕ {x // x ∉ B} ≃ ν := Equiv.sumCompl (· ∈ B)
  have hblocks : Matrix.reindex e.symm e.symm (dirichletModifiedMatrix B A) =
      Matrix.fromBlocks (1 : Matrix {x // x ∈ B} {x // x ∈ B} ℝ) 0 0
        (A.submatrix (fun i : {x // x ∉ B} ↦ i.1) (fun j : {x // x ∉ B} ↦ j.1)) := by
    ext r s; cases r with
    | inl i =>
      cases s with
      | inl j =>
        dsimp only [e]; simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          dirichletModifiedMatrix_apply, Equiv.sumCompl_apply_inl, i.2, true_or, ↓reduceIte,
          Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Subtype.ext_iff]
      | inr j =>
        have hne : i.1 ≠ j.1 := fun heq ↦ j.2 (heq ▸ i.2)
        dsimp only [e]; simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          dirichletModifiedMatrix_apply, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr,
          i.2, true_or, hne, ↓reduceIte, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    | inr i =>
      cases s with
      | inl j =>
        have hne : i.1 ≠ j.1 := fun heq ↦ i.2 (heq.symm ▸ j.2)
        dsimp only [e]; simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          dirichletModifiedMatrix_apply, Equiv.sumCompl_apply_inr, Equiv.sumCompl_apply_inl,
          j.2, or_true, hne, ↓reduceIte, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      | inr j =>
        have hnot : ¬ (i.1 ∈ B ∨ j.1 ∈ B) := by simp [i.2, j.2]
        dsimp only [e]; simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          dirichletModifiedMatrix_apply, Equiv.sumCompl_apply_inr, hnot, ↓reduceIte,
          Matrix.fromBlocks_apply₂₂]
  rw [← Matrix.det_reindex_self e.symm (dirichletModifiedMatrix B A), hblocks,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

/-- **Dirichlet invertibility reduction**: `dirichletModifiedMatrix B A` is nonsingular if and only
if the interior principal submatrix of `A` on `{x // x ∉ B}` is nonsingular. -/
theorem isUnit_dirichletModifiedMatrix_iff (B : Finset ν) (A : Matrix ν ν ℝ) :
    IsUnit (dirichletModifiedMatrix B A) ↔
      IsUnit (A.submatrix (fun i : {x // x ∉ B} ↦ i.1) (fun j : {x // x ∉ B} ↦ j.1)) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, det_dirichletModifiedMatrix]

end FiniteDirichletSystem
end DirichletBoundaryModification
end SpatialPDEDiscretization

/-! ### 3. Odd-PHS Regularity Thresholds and Hybrid Parameter Selection -/

section HybridPHSParameters

/-- **Exact global $C^r$ regularity characterization for odd-order polyharmonic kernels**: in
dimension $d \ge 1$, for odd $k$, any $r \in \mathbb{N}$, and any center $y \in \mathbb{R}^d$,
`x ↦ RadialBasis.polyharmonicKernel k x y` is globally $C^r$-smooth iff $r + 1 \le k$. -/
theorem contDiff_polyharmonicKernel_iff_of_odd {d k r : ℕ} (hd : 0 < d) (hk : Odd k)
    (y : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ (r : ℕ) (fun x ↦ RadialBasis.polyharmonicKernel k x y) ↔ r + 1 ≤ k := by
  refine ⟨fun hcont ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hnot
    exact RadialBasis.not_contDiff_polyharmonicKernel_of_odd hd hk y
      (hcont.of_le (Nat.cast_le.mpr (by omega)))
  · exact (RadialBasis.contDiff_polyharmonicKernel_of_odd hk y).of_le (Nat.cast_le.mpr (by omega))

/-- **Exact $2\alpha$-order hyperviscosity regularity threshold**: for $d \ge 1$, odd $k$, any
$\alpha \in \mathbb{N}$, and $y \in \mathbb{R}^d$,
`ContDiff ℝ (2 * α : ℕ) (fun x ↦ RadialBasis.polyharmonicKernel k x y) ↔ 2 * α + 1 ≤ k`. -/
theorem contDiff_two_mul_polyharmonicKernel_iff_of_odd {d k α : ℕ} (hd : 0 < d) (hk : Odd k)
    (y : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ (2 * α : ℕ) (fun x ↦ RadialBasis.polyharmonicKernel k x y) ↔ 2 * α + 1 ≤ k :=
  contDiff_polyharmonicKernel_iff_of_odd hd hk y

/-- **$k = 2\alpha + 1$ is the minimal odd PHS order admitting $C^{2\alpha}$ regularity**
($d \ge 1$). -/
theorem isLeast_odd_contDiff_two_mul_polyharmonicKernel {d α : ℕ} (hd : 0 < d)
    (y : EuclideanSpace ℝ (Fin d)) :
    IsLeast
      {k : ℕ | Odd k ∧ ContDiff ℝ (2 * α : ℕ) (fun x ↦ RadialBasis.polyharmonicKernel k x y)}
      (2 * α + 1) :=
  ⟨⟨⟨α, rfl⟩, (contDiff_two_mul_polyharmonicKernel_iff_of_odd hd ⟨α, rfl⟩ y).mpr le_rfl⟩,
    fun _ ⟨hk, hcont⟩ ↦ (contDiff_two_mul_polyharmonicKernel_iff_of_odd hd hk y).mp hcont⟩

/-- Local PHS cardinal functions at $k = 2\alpha + 1$ are globally $C^{2\alpha}$-smooth. -/
theorem contDiff_phsCardinalBasis_two_mul_add_one {d α deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d)) (j : ι) :
    ContDiff ℝ (2 * α : ℕ) (RadialBasis.phsCardinalBasis d (2 * α + 1) deg x j) := by
  simpa using RadialBasis.contDiff_phsCardinalBasis_of_odd (k := 2 * α + 1) ⟨α, rfl⟩ x j

/-- **Exact first-order advection regularity threshold**: for $d \ge 1$, odd $k$, and
$y \in \mathbb{R}^d$, `x ↦ RadialBasis.polyharmonicKernel k x y` is $C^1$-smooth iff $3 \le k$. -/
theorem contDiff_one_polyharmonicKernel_iff_of_odd {d k : ℕ} (hd : 0 < d) (hk : Odd k)
    (y : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ (1 : ℕ) (fun x ↦ RadialBasis.polyharmonicKernel k x y) ↔ 3 ≤ k := by
  rw [contDiff_polyharmonicKernel_iff_of_odd hd hk y]; obtain ⟨m, rfl⟩ := hk; omega

/-- **$k = 3$ is the minimal odd PHS order admitting $C^1$ regularity** ($d \ge 1$). -/
theorem isLeast_odd_contDiff_one_polyharmonicKernel {d : ℕ} (hd : 0 < d)
    (y : EuclideanSpace ℝ (Fin d)) :
    IsLeast {k : ℕ | Odd k ∧ ContDiff ℝ (1 : ℕ) (fun x ↦ RadialBasis.polyharmonicKernel k x y)}
      3 :=
  ⟨⟨⟨1, rfl⟩, (contDiff_one_polyharmonicKernel_iff_of_odd hd ⟨1, rfl⟩ y).mpr le_rfl⟩,
    fun _ ⟨hk, hcont⟩ ↦ (contDiff_one_polyharmonicKernel_iff_of_odd hd hk y).mp hcont⟩

/-- Hybrid stabilised RBF-FD spatial operator pairing cubic PHS ($k = 3$) with stencil family
`S_adv` and degree `m_adv` for advection against minimal smooth PHS ($k = 2\alpha + 1$) with
stencil family `S_hip` and reduced augmentation degree `m_hip` for hyperviscosity. -/
noncomputable def hybridStabilisedDiffMatrix (d α m_adv m_hip : ℕ) (γ : ℝ)
    {ν : Type*} [Fintype ν] [Nonempty ν] [DecidableEq ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (S_adv S_hip : ν → Finset ν)
    (L_adv L_hip : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)) :
    Matrix ν ν ℝ :=
  stabilisedDiffMatrix α γ
    (RadialBasis.rbffdMatrix d 3 m_adv X S_adv (RadialBasis.nearestNode X) L_adv)
    (RadialBasis.rbffdMatrix d (2 * α + 1) m_hip X S_hip (RadialBasis.nearestNode X) L_hip)

theorem hybridStabilisedDiffMatrix_def (d α m_adv m_hip : ℕ) (γ : ℝ)
    {ν : Type*} [Fintype ν] [Nonempty ν] [DecidableEq ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (S_adv S_hip : ν → Finset ν)
    (L_adv L_hip : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)) :
    hybridStabilisedDiffMatrix d α m_adv m_hip γ X S_adv S_hip L_adv L_hip =
      stabilisedDiffMatrix α γ
        (RadialBasis.rbffdMatrix d 3 m_adv X S_adv (RadialBasis.nearestNode X) L_adv)
        (RadialBasis.rbffdMatrix d (2 * α + 1) m_hip X S_hip (RadialBasis.nearestNode X) L_hip) :=
  by rfl

/-- **Section 3.3 hybrid parameter-selection summary**: for biharmonic hyperviscosity ($\alpha = 2$)
in 2D, the minimal $C^1$ odd PHS order for advection is $3$ (with recommended $m = 2$ stencil size
$12$), while the minimal $C^4$ odd PHS order for hyperviscosity is $5$ with Fasshauer unisolvency
order `phsMinMonomialOrder 5 = 2` (matching the reduced quadratic augmentation $m = 2$). -/
theorem hybrid_biharmonic_parameters_2d (y : EuclideanSpace ℝ (Fin 2)) :
    IsLeast {k : ℕ | Odd k ∧ ContDiff ℝ (1 : ℕ) (fun x ↦ RadialBasis.polyharmonicKernel k x y)} 3 ∧
      IsLeast
        {k : ℕ | Odd k ∧ ContDiff ℝ (4 : ℕ) (fun x ↦ RadialBasis.polyharmonicKernel k x y)} 5 ∧
      phsMinMonomialOrder 5 = 2 ∧ bayonaRecommendedStencil2D 2 = 12 :=
  ⟨isLeast_odd_contDiff_one_polyharmonicKernel (by decide) y,
    by simpa using isLeast_odd_contDiff_two_mul_polyharmonicKernel (α := 2) (by decide) y,
    by decide, by decide⟩

end HybridPHSParameters

end Papers.arxiv_2510_18772
