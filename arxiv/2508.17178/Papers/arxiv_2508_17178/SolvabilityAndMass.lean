module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shipeng Li, Hengfei Ding, "A Relaxed
   Step-Ratio Constraint for Time-Fractional Cahn--Hilliard Equations: Analysis and
   Computation", arXiv:2508.17178, https://arxiv.org/abs/2508.17178v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian
public import Papers.arxiv_2508_17178.SpatialDefs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Spatial Truncation, Unique Solvability, Mass Conservation, and Operator Lemmas

Spatial fourth-order Peano truncation (`eq.3.1`, `eq.3.2`), spectral norm equivalences (`Le.4.1`),
unique nonlinear solvability (`Th.4.2`), discrete mass conservation (`Th.4.3`: Dirichlet
counterexample together with periodic and homogeneous-Neumann repairs), and symmetry/definiteness
operator lemmas (`Le.4.4`) of `arXiv:2508.17178v1` (Sections 3--4.3), all under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2508_17178.compact_avg_second_deriv_within_grid_identity`,
  `Papers.arxiv_2508_17178.abs_compact_avg_second_deriv_within_grid_error_le`,
  `Papers.arxiv_2508_17178.compact_avg_second_deriv_grid_identity`,
  `Papers.arxiv_2508_17178.abs_compact_avg_second_deriv_grid_error_le`,
  `Papers.arxiv_2508_17178.semidiscrete_tfch_spatial_truncation`: fourth-order spatial Peano
  identities and semidiscrete TFCH truncation estimates.
* `Papers.arxiv_2508_17178.compactH1Norm_sq_bounds`,
  `Papers.arxiv_2508_17178.compactAvgOp_gridNorm_sq_bounds`: discrete spectral norm
  equivalences on $\mathring{\mathcal{U}}_h$.
* `Papers.arxiv_2508_17178.existsUnique_tfch_step`,
  `Papers.arxiv_2508_17178.tfch_scheme_unique_solvability`,
  `Papers.arxiv_2508_17178.existsUnique_tfch_scheme_solution`: step-by-step and global unique
  solvability of the nonlinear TFCH scheme.
* `Papers.arxiv_2508_17178.tfch_dirichlet_mass_not_conserved`,
  `Papers.arxiv_2508_17178.periodicCompactAvgMatrix`,
  `Papers.arxiv_2508_17178.periodicSecondDiffMatrix`,
  `Papers.arxiv_2508_17178.IsPeriodicTFCHSchemeSolution`,
  `Papers.arxiv_2508_17178.periodic_tfch_mass_conservation`,
  `Papers.arxiv_2508_17178.neumannSecondDiffVec`,
  `Papers.arxiv_2508_17178.neumannCompactAvgVec`,
  `Papers.arxiv_2508_17178.IsNeumannTFCHSchemeSolution`,
  `Papers.arxiv_2508_17178.neumann_tfch_trapezoidal_mass_conservation`: Dirichlet mass
  non-conservation counterexample and periodic/Neumann mass conservation repairs.
* `Papers.arxiv_2508_17178.compactLaplacianOp_symm`,
  `Papers.arxiv_2508_17178.compactLaplacianOp_neg_semidef`,
  `Papers.arxiv_2508_17178.compactGradNormSq_nonneg`,
  `Papers.arxiv_2508_17178.negCompactLaplacianInvOp_neg_compactLaplacianOp`,
  `Papers.arxiv_2508_17178.neg_compactLaplacianOp_negCompactLaplacianInvOp`,
  `Papers.arxiv_2508_17178.negHInvInner_symm`,
  `Papers.arxiv_2508_17178.negHInvInner_self_nonneg`,
  `Papers.arxiv_2508_17178.negHInvNorm_sq`: symmetry, definiteness, and inverse identities for
  $\mathcal{H}$ and $(-\mathcal{H})^{-1}$.

## Source correspondence

* `JCP.tex` (`arXiv:2508.17178v1`):
  * `\label{eq.3.1}`, `\label{eq.3.2}` (L570--605): spatial compact truncation estimates.
  * `\label{Le.4.1}` (L661--666): discrete $H^1_h$ and $\mathscr{A}$ norm equivalences.
  * `\label{Th.4.2}` (L680--735): unique solvability of the fully discrete nonlinear scheme.
  * `\label{Th.4.3}` (L738--781): discrete volume conservation claim.
  * `\label{Le.4.4}` (L785--810): symmetry and negative semidefiniteness of $\mathcal{H}$.

## Formalization Notes

* In `\label{Th.4.3}` (`arXiv:2508.17178v1`, L738--781), discrete mass is not conserved on the
  homogeneous Dirichlet space $\mathring{\mathcal{U}}_h$, refutation constructed in
  `tfch_dirichlet_mass_not_conserved` at $M = 2, N = 1$. Mass conservation is repaired and
  proved for periodic (`periodic_tfch_mass_conservation`) and homogeneous-Neumann
  (`neumann_tfch_trapezoidal_mass_conservation`) compact-difference TFCH schemes.
* In `\label{Th.4.2}` (L680--735), nonlinear existence uses monotone-operator surjectivity via
  $(-\mathcal{H})^{-1}$ coercivity rather than the source's homogeneous linear-system argument.
-/

public section
namespace Papers.arxiv_2508_17178
open MeasureTheory Set
open scoped ContDiff Matrix

/-! ### 1. Spatial Compact-Difference Truncation -/
private theorem node_nbhd {a b : ℝ} {M : ℕ} (hab : a < b) {i : Fin (M + 1)} (hi1 : 1 ≤ i.1) (hiM
    : i.1 + 1 ≤ M) : spatialNode a b M ⟨i.1 - 1, by omega⟩ = spatialNode a b M i - spatialStep a
    b M ∧ spatialNode a b M ⟨i.1 + 1, by omega⟩ = spatialNode a b M i + spatialStep a b M ∧ a ≤
    spatialNode a b M i - spatialStep a b M ∧ spatialNode a b M i + spatialStep a b M ≤ b := by
  have hM : 0 < M := by omega
  have hc : ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 := by rw [Nat.cast_sub hi1, Nat.cast_one]
  have hi1_r : (1 : ℝ) ≤ i.1 := by exact_mod_cast hi1
  refine ⟨by rw [spatialNode_def, spatialNode_def]; simp only [hc]; ring,
    by rw [spatialNode_def, spatialNode_def]; simp only [Nat.cast_add, Nat.cast_one]; ring,
    by rw [spatialNode_def]; nlinarith [spatialStep_pos hab hM, hi1_r], ?_⟩
  have hi_le := (div_le_one (Nat.cast_pos.mpr hM)).mpr (by exact_mod_cast hiM : (i.1 : ℝ) + 1 ≤ M)
  rw [show spatialNode a b M i + spatialStep a b M = a + (((i.1 : ℝ) + 1) / (M : ℝ)) * (b - a) by
    rw [spatialNode_def, spatialStep_def]; ring]
  nlinarith [mul_le_mul_of_nonneg_right hi_le (sub_nonneg.mpr hab.le)]
/-- Closed-interval Peano-kernel grid identity on $[a, b]$ at interior nodes. -/
theorem compact_avg_second_deriv_within_grid_identity {a b : ℝ} {M : ℕ} (hab : a < b) {i : Fin (M
    + 1)} (hi1 : 1 ≤ i.1) (hiM : i.1 + 1 ≤ M) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 6 g (Icc a b)) :
    compactAvgStencil M (fun j ↦ iteratedDerivWithin 2 g (Icc a b) (spatialNode a b M j)) i =
    secondDiffStencil (spatialStep a b M) M (fun j ↦ g (spatialNode a b M j)) i + ((spatialStep a
    b M) ^ 4 / 360) * ∫ s in (0 : ℝ)..1, (iteratedDerivWithin 6 g (Icc a b) (spatialNode a b M i
    - s * spatialStep a b M) + iteratedDerivWithin 6 g (Icc a b) (spatialNode a b M i + s *
    spatialStep a b M)) * NumericalAnalysis.compactSecondDiffWeight s := by
  obtain ⟨hp, hs, hl, hr⟩ := node_nbhd hab hi1 hiM; rw [compactAvgStencil_def,
    secondDiffStencil_def]; simp only [hi1, hiM, and_self, ↓reduceDIte, hp, hs]; exact
    NumericalAnalysis.compact_second_diff_peano_remainder_within hl hr
    (spatialStep_pos hab (by omega)) hg
/-- Closed-interval sharp $h^4 / 240$ fourth-order compact truncation bound on $[a, b]$. -/
theorem abs_compact_avg_second_deriv_within_grid_error_le {a b M₆ : ℝ} {M : ℕ} (hab : a < b) {i :
    Fin (M + 1)} (hi1 : 1 ≤ i.1) (hiM : i.1 + 1 ≤ M) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 6 g (Icc a
    b)) (hM₆ : ∀ y ∈ Icc (spatialNode a b M i - spatialStep a b M) (spatialNode a b M i +
    spatialStep a b M), |iteratedDerivWithin 6 g (Icc a b) y| ≤ M₆) : |compactAvgStencil M (fun j
    ↦ iteratedDerivWithin 2 g (Icc a b) (spatialNode a b M j)) i - secondDiffStencil (spatialStep
    a b M) M (fun j ↦ g (spatialNode a b M j)) i| ≤ ((spatialStep a b M) ^ 4 / 240) * M₆ := by
  obtain ⟨hp, hs, hl, hr⟩ := node_nbhd hab hi1 hiM; rw [compactAvgStencil_def,
    secondDiffStencil_def]; simp only [hi1, hiM, and_self, ↓reduceDIte, hp, hs]; exact
    NumericalAnalysis.abs_compact_second_diff_error_within_le hl hr
    (spatialStep_pos hab (by omega)) hg hM₆
/-- Global $C^6(\mathbb{R})$ Peano-kernel grid identity at interior nodes $1 \le i \le M - 1$. -/
theorem compact_avg_second_deriv_grid_identity {a b : ℝ} {M : ℕ} (hab : a < b) {i : Fin (M + 1)}
    (hi1 : 1 ≤ i.1) (hiM : i.1 + 1 ≤ M) {g : ℝ → ℝ} (hg : ContDiff ℝ 6 g) : compactAvgStencil M
    (fun j ↦ iteratedDeriv 2 g (spatialNode a b M j)) i = secondDiffStencil (spatialStep a b M) M
    (fun j ↦ g (spatialNode a b M j)) i + ((spatialStep a b M) ^ 4 / 360) * ∫ s in (0 : ℝ)..1,
    (iteratedDeriv 6 g (spatialNode a b M i - s * spatialStep a b M) +
      iteratedDeriv 6 g (spatialNode a b M i + s * spatialStep a b M)) *
      NumericalAnalysis.compactSecondDiffWeight s := by
  obtain ⟨hp, hs, _, _⟩ := node_nbhd hab hi1 hiM; rw [compactAvgStencil_def,
    secondDiffStencil_def]; simp only [hi1, hiM, and_self, ↓reduceDIte, hp, hs]; exact
    NumericalAnalysis.compact_second_diff_peano_remainder (spatialStep_ne_zero hab (by omega)) hg
/-- Global $C^6(\mathbb{R})$ sharp $h^4 / 240$ fourth-order compact truncation bound. -/
theorem abs_compact_avg_second_deriv_grid_error_le {a b M₆ : ℝ} {M : ℕ} (hab : a < b) {i : Fin (M
    + 1)} (hi1 : 1 ≤ i.1) (hiM : i.1 + 1 ≤ M) {g : ℝ → ℝ} (hg : ContDiff ℝ 6 g) (hM₆ : ∀ y ∈ Icc
    (spatialNode a b M i - spatialStep a b M) (spatialNode a b M i + spatialStep a b M),
    |iteratedDeriv 6 g y| ≤ M₆) : |compactAvgStencil M (fun j ↦ iteratedDeriv 2 g (spatialNode a
    b M j)) i - secondDiffStencil (spatialStep a b M) M (fun j ↦ g (spatialNode a b M j)) i| ≤
    ((spatialStep a b M) ^ 4 / 240) * M₆ := by
  obtain ⟨hp, hs, _, _⟩ := node_nbhd hab hi1 hiM; rw [compactAvgStencil_def,
    secondDiffStencil_def]; simp only [hi1, hiM, and_self, ↓reduceDIte, hp, hs]; exact
    NumericalAnalysis.abs_compact_second_diff_error_le (spatialStep_pos hab (by omega)) hg hM₆
/-- Semi-discrete fourth-order spatial truncation estimate for smooth TFCH solutions. -/
theorem semidiscrete_tfch_spatial_truncation {a b α κ ε t M_u M_fu M_v : ℝ} {M : ℕ} (hab : a < b)
    (hκ : 0 ≤ κ) {f : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 6 (fun x ↦ u x t)) (hfu :
    ContDiff ℝ 6 (fun x ↦ f (u x t))) (hv : ContDiff ℝ 6 (fun x ↦ v x t)) (hpde1 : ∀ j : Fin (M +
    1), caputoDeriv α 0 (fun s ↦ u (spatialNode a b M j) s) t = κ * iteratedDeriv 2 (fun x ↦ f (u
    x t)) (spatialNode a b M j) + (κ * ε ^ 2) * iteratedDeriv 2 (fun x ↦ v x t) (spatialNode a b
    M j)) (hpde2 : ∀ j : Fin (M + 1), v (spatialNode a b M j) t = -iteratedDeriv 2 (fun x ↦ u x
    t) (spatialNode a b M j)) {i : Fin (M + 1)} (hi1 : 1 ≤ i.1) (hiM : i.1 + 1 ≤ M) (hM_u : ∀ y ∈
    Icc (spatialNode a b M i - spatialStep a b M) (spatialNode a b M i + spatialStep a b M),
    |iteratedDeriv 6 (fun x ↦ u x t) y| ≤ M_u) (hM_fu : ∀ y ∈ Icc (spatialNode a b M i -
    spatialStep a b M) (spatialNode a b M i + spatialStep a b M), |iteratedDeriv 6 (fun x ↦ f (u
    x t)) y| ≤ M_fu) (hM_v : ∀ y ∈ Icc (spatialNode a b M i - spatialStep a b M) (spatialNode a b
    M i + spatialStep a b M), |iteratedDeriv 6 (fun x ↦ v x t) y| ≤ M_v) : |compactAvgStencil M
    (fun j ↦ caputoDeriv α 0 (fun s ↦ u (spatialNode a b M j) s) t) i - (κ * secondDiffStencil
    (spatialStep a b M) M (fun j ↦ f (u (spatialNode a b M j) t)) i + (κ * ε ^ 2) *
    secondDiffStencil (spatialStep a b M) M (fun j ↦ v (spatialNode a b M j) t) i)| ≤ (κ * M_fu +
    κ * ε ^ 2 * M_v) * (spatialStep a b M) ^ 4 / 240 ∧ |compactAvgStencil M (fun j ↦ v
    (spatialNode a b M j) t) i - (-secondDiffStencil (spatialStep a b M) M (fun j ↦ u
    (spatialNode a b M j) t) i)| ≤ M_u * (spatialStep a b M) ^ 4 / 240 := by
  have h1 := abs_compact_avg_second_deriv_grid_error_le hab hi1 hiM hfu hM_fu; have h2 :=
    abs_compact_avg_second_deriv_grid_error_le hab hi1 hiM hv hM_v; have h3 :=
    abs_compact_avg_second_deriv_grid_error_le hab hi1 hiM hu hM_u
  have hlin (c₁ c₂ : ℝ) (g₁ g₂ : GridVec M) : compactAvgStencil M (fun j ↦ c₁ * g₁ j + c₂ * g₂ j)
    i = c₁ * compactAvgStencil M g₁ i + c₂ * compactAvgStencil M g₂ i := by
    rw [compactAvgStencil_def, compactAvgStencil_def, compactAvgStencil_def]; split_ifs <;> ring
  constructor
  · rw [funext hpde1, hlin, show ∀ c₁ c₂ a₁ a₂ d₁ d₂ : ℝ,
      c₁ * a₁ + c₂ * a₂ - (c₁ * d₁ + c₂ * d₂) = c₁ * (a₁ - d₁) + c₂ * (a₂ - d₂) by intros; ring]
    have hκ2 : 0 ≤ κ * ε ^ 2 := mul_nonneg hκ (sq_nonneg ε); refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hκ, abs_of_nonneg hκ2]; nlinarith
  · rw [funext hpde2, show compactAvgStencil M (fun j ↦ -iteratedDeriv 2 (fun x ↦ u x t)
      (spatialNode a b M j)) i = -compactAvgStencil M (fun j ↦ iteratedDeriv 2 (fun x ↦ u x t)
      (spatialNode a b M j)) i by simpa using hlin (-1) 0 _ (fun _ ↦ 0),
      show ∀ x y : ℝ, |-x - (-y)| = |x - y| from fun x y ↦ by rw [← abs_neg]; ring_nf]; linarith
/-! ### 2. Discrete Compact Norm Equivalences -/
/-- Symmetry of $(u, v) = (v, u)$ on $\mathring{\mathcal{U}}_h$. -/
theorem gridInner_symm {M : ℕ} (h : ℝ) (u v : ZeroBoundaryGridVec M) : gridInner h u v =
    gridInner h v u := by rw [gridInner_def, gridInner_def, dotProduct_comm]
/-- Nonnegativity of $(u, u) \ge 0$ on $\mathring{\mathcal{U}}_h$ for $h \ge 0$. -/
theorem gridInner_self_nonneg {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (u : ZeroBoundaryGridVec M) : 0 ≤
    gridInner h u u := by
  rw [gridInner_def, dotProduct]; exact mul_nonneg hh (Finset.sum_nonneg fun _ _ ↦
    mul_self_nonneg _)
/-- Squared discrete $L^2_h$ norm identity $\|u\|^2 = (u, u)$ for $h \ge 0$. -/
theorem gridNorm_sq {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (u : ZeroBoundaryGridVec M) : (gridNorm h u) ^ 2
    = gridInner h u u := by rw [gridNorm_def, Real.sq_sqrt (gridInner_self_nonneg hh u)]
/-- Squared discrete $H^1_0$ seminorm identity $\|\delta_x u\|^2 = (\delta_x u, \delta_x u)$. -/
theorem diff1Norm_sq {M : ℕ} {h : ℝ} (hh : 0 < h) (u : ZeroBoundaryGridVec M) : (diff1Norm h u) ^
    2 = diff1Inner h u u := by
  rw [diff1Norm_def, Real.sq_sqrt]; rw [diff1Inner_def]; exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
/-- Gradient compact-difference norm equivalence on $\mathring{\mathcal{U}}_h$. -/
theorem compactH1Norm_sq_bounds {M : ℕ} {h : ℝ} (hh : 0 < h) (u : ZeroBoundaryGridVec M) : (2 / 3
    : ℝ) * (diff1Norm h u) ^ 2 ≤ (compactH1Norm h u) ^ 2 ∧ (compactH1Norm h u) ^ 2 ≤ (diff1Norm h
    u) ^ 2 := by
  set w := interiorVecEquiv M u; let L := Matrix.dirichletLaplacian1D (M - 1) h
  have hdiff : diff1Inner h u u = h * dotProduct w (L *ᵥ w) := by
    rw [diff1Inner_eq_gridInner_neg_secondDiffOp hh.ne', gridInner_def, map_neg,
      interiorVecEquiv_secondDiffOp, neg_neg]
  have hcomp : compactH1Inner h u u = h * dotProduct (Matrix.compactAvgMatrix (M - 1) *ᵥ w) (L *ᵥ
    w) := by
    rw [compactH1Inner_def, gridInner_def, interiorVecEquiv_compactAvgOp, map_neg,
      interiorVecEquiv_secondDiffOp, neg_neg]
  have hlow : (2 / 3 : ℝ) * diff1Inner h u u ≤ compactH1Inner h u u := by
    rw [hdiff, hcomp]; nlinarith [Matrix.two_thirds_mul_dotProduct_dirichletLaplacian1D_le (M -
      1) h w]
  have hdiff_nn : 0 ≤ diff1Inner h u u := (by rw [← diff1Norm_sq hh u]; exact sq_nonneg _); rw
    [diff1Norm_sq hh u, compactH1Norm_def, Real.sq_sqrt (le_trans (by positivity) hlow)]; refine
    ⟨hlow, ?_⟩; rw [hdiff, hcomp]; exact mul_le_mul_of_nonneg_left
    (Matrix.dotProduct_compactAvgMatrix_dirichletLaplacian1D_le (M - 1) h w) hh.le
/-- Averaging $L^2_h$ norm equivalence $(1/3)\|u\|^2 \le \|\mathscr{A} u\|^2 \le \|u\|^2$. -/
theorem compactAvgOp_gridNorm_sq_bounds {M : ℕ} {h : ℝ} (hh : 0 < h) (u : ZeroBoundaryGridVec M)
    : (1 / 3 : ℝ) * (gridNorm h u) ^ 2 ≤ (gridNorm h (compactAvgOp M u)) ^ 2 ∧ (gridNorm h
    (compactAvgOp M u)) ^ 2 ≤ (gridNorm h u) ^ 2 := by
  rw [gridNorm_sq hh.le u, gridNorm_sq hh.le (compactAvgOp M u), gridInner_def, gridInner_def,
    interiorVecEquiv_compactAvgOp]; set w := interiorVecEquiv M u
  exact ⟨by nlinarith [Matrix.one_third_mul_dotProduct_le_compactAvgMatrix (M - 1) w],
    mul_le_mul_of_nonneg_left (Matrix.dotProduct_compactAvgMatrix_mulVec_le (M - 1) w) hh.le⟩

/-! ### 3. Unique Solvability of the Nonlinear TFCH Scheme -/
private theorem gamma3_eq {α : ℝ} (hα1 : α < 1) : Real.Gamma (3 - α) = (2 - α) * Real.Gamma (2 -
    α) := by rw [show (3 : ℝ) - α = (2 - α) + 1 by ring, Real.Gamma_add_one (by linarith)]
/-- Closed-form diagonal evaluations $c_0^{(n)}$ and $d_0^{(n)}$ for $\alpha < 1$, $n \ge 1$. -/
theorem kernelC_and_D_zero_eq {N : ℕ} {T : ℝ} (mesh : TemporalMesh N T) {α : ℝ} (hα1 : α < 1) {n
    : ℕ} (hn : 1 ≤ n) : kernelC mesh α n 0 = 1 / (mesh.step n ^ α * Real.Gamma (2 - α)) ∧ kernelD
    mesh α n 0 = α / (mesh.step n ^ α * Real.Gamma (3 - α)) := by
  have hlt : 0 < n := (by omega); have hτ : 0 < mesh.step n := mesh.step_pos hn; have hp1 :
    mesh.step n ^ (1 - α) = mesh.step n / mesh.step n ^ α :=
    (by rw [Real.rpow_sub hτ, Real.rpow_one]); have hp2 : mesh.step n ^ (2 - α) = mesh.step n ^ 2
    / mesh.step n ^ α := (by rw [Real.rpow_sub hτ, Real.rpow_ofNat]); have hΓ2 : Real.Gamma (2 -
    α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'; have h2α : (2 : ℝ) - α ≠ 0 :=
    (by linarith); have hτ_ne : mesh.step n ≠ 0 := hτ.ne'; have hτα_ne : mesh.step n ^ α ≠ 0 :=
    (Real.rpow_pos_of_pos hτ α).ne'
  refine ⟨by rw [kernelC_def]; simp only [hlt, ↓reduceIte, Nat.sub_zero, ← mesh.step_of_one_le hn,
    sub_self, Real.zero_rpow (by linarith : (1 : ℝ) - α ≠ 0), sub_zero, hp1]; field_simp, ?_⟩
  rw [kernelD_def]; simp only [hlt, ↓reduceIte, Nat.sub_zero, ← mesh.step_of_one_le hn, sub_self,
    Real.zero_rpow h2α, Real.zero_rpow (by linarith : (1 : ℝ) - α ≠ 0), sub_zero, add_zero, hp1,
    hp2, gamma3_eq hα1]; field_simp; ring
/-- Strict positivity of $d_1^{(n)} > 0$ for $0 < \alpha < 1$, $n \ge 2$. -/
theorem kernelD_one_pos {N : ℕ} {T : ℝ} (mesh : TemporalMesh N T) {α : ℝ} (hα0 : 0 < α) (hα1 : α
    < 1) {n : ℕ} (hn : 2 ≤ n) : 0 < kernelD mesh α n 1 := by
  rw [kernelD_def]; simp only [show 1 < n by omega, ↓reduceIte, show n - 1 - 1 = n - 2 by omega];
    set a₁ := mesh.t n - mesh.t (n - 1); set b₁ := mesh.t n - mesh.t (n - 2); have ha₁ : 0 < a₁
    := sub_pos.mpr (mesh.strictMono_t (by omega))
  have hδ : mesh.step (n - 1) = b₁ - a₁ := by
    rw [mesh.step_of_one_le (by omega), show n - 1 - 1 = n - 2 by omega]; dsimp [a₁, b₁]; ring
  have hba : a₁ < b₁ := (by linarith [mesh.step_pos (by omega : 1 ≤ n - 1), hδ]); have hΓ2 : 0 <
    Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith); have h2α_pos : 0 < 2 - α :=
    (by linarith)
  have hpos {f f' : ℝ → ℝ} {x : ℝ} (hxa : a₁ < x) (hf0 : f a₁ = 0) (hd : ∀ y > 0, HasDerivAt f
    (f' y) y) (hp : ∀ y > a₁, 0 < f' y) : 0 < f x := by
    have hm : StrictMonoOn f (Icc a₁ x) := strictMonoOn_of_deriv_pos (convex_Icc a₁ x) (fun y hy
      ↦ (hd y (lt_of_lt_of_le ha₁ hy.1)).continuousAt.continuousWithinAt) fun y hy ↦
      (by rw [interior_Icc] at hy; rw [(hd y (lt_trans ha₁ hy.1)).deriv]; exact hp y hy.1); rw [←
      hf0]; exact hm (left_mem_Icc.mpr hxa.le) (right_mem_Icc.mpr hxa.le) hxa
  have hrpow {x : ℝ} (hx : 0 < x) (p : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ p) (p * x ^ (p - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne'); have hsub (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y -
    a₁) 1 x := (hasDerivAt_id x).sub_const a₁; let ψ (x : ℝ) : ℝ := x ^ (1 - α) - a₁ ^ (1 - α) -
    (1 - α) * (x - a₁) * x ^ (-α)
  have hψd (x : ℝ) (hx : 0 < x) : HasDerivAt ψ (α * (1 - α) * (x - a₁) * x ^ (-α - 1)) x := by
    have hd1 := hrpow hx (1 - α); rw [show (1 : ℝ) - α - 1 = -α by ring] at hd1; have hxp : x ^
      (-α) = x * x ^ (-α - 1) := (by congr 1; ring : x ^ (-α) = x ^ (1 + (-α - 1))).trans
      (by rw [Real.rpow_add hx, Real.rpow_one]); exact ((hd1.sub_const _).sub (((hsub
      x).const_mul (1 - α)).mul (hrpow hx (-α)))).congr_deriv (by rw [hxp]; ring)
  have hψp (x : ℝ) (hxa : a₁ < x) : 0 < ψ x := hpos hxa (by dsimp [ψ]; ring) hψd fun y hy ↦
    mul_pos (mul_pos (mul_pos hα0 (by linarith)) (sub_pos.mpr hy)) (Real.rpow_pos_of_pos
    (lt_trans ha₁ hy) _); let φ (x : ℝ) : ℝ := 2 * (x ^ (2 - α) - a₁ ^ (2 - α)) - (2 - α) * (x -
    a₁) * (x ^ (1 - α) + a₁ ^ (1 - α))
  have hφd (x : ℝ) (hx : 0 < x) : HasDerivAt φ ((2 - α) * ψ x) x := by
    have hd1 := hrpow hx (2 - α); rw [show (2 : ℝ) - α - 1 = 1 - α by ring] at hd1; have hd3 :=
      hrpow hx (1 - α); rw [show (1 : ℝ) - α - 1 = -α by ring] at hd3; exact (((hd1.sub_const
      _).const_mul 2).sub (((hsub x).const_mul (2 - α)).mul (hd3.add_const _))).congr_deriv
      (by dsimp [ψ]; ring)
  have hφp : 0 < φ b₁ := hpos hba (by dsimp [φ]; ring) hφd fun y hy ↦ mul_pos h2α_pos (hψp y hy);
    have hδ_pos : 0 < b₁ - a₁ := sub_pos.mpr hba; rw [sub_pos, gamma3_eq hα1, hδ, div_lt_div_iff₀
    (by positivity) (mul_pos (sq_pos_of_pos hδ_pos) (by positivity))]; dsimp [φ] at hφp; linarith
    [mul_pos (show 0 < (b₁ - a₁) * Real.Gamma (2 - α) by positivity) hφp]
/-- Diagonal Caputo L2 kernel lower bound on $B_0^{(n)}$ for $0 < \alpha < 1$, $n \ge 1$. -/
theorem kernelB_zero_ge {N : ℕ} {T : ℝ} (mesh : TemporalMesh N T) {α : ℝ} (hα0 : 0 < α) (hα1 : α
    < 1) {n : ℕ} (hn : 1 ≤ n) : (2 - α + 2 * mesh.ratio n) / ((1 + mesh.ratio n) * Real.Gamma (3
    - α) * mesh.step n ^ α) ≤ kernelB mesh α n 0 := by
  have hΓ2_ne : Real.Gamma (2 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'; have hτ_ne :
    mesh.step n ^ α ≠ 0 := (Real.rpow_pos_of_pos (mesh.step_pos hn) α).ne'; have h2α : (2 : ℝ) -
    α ≠ 0 := (by linarith); obtain ⟨hc0, hd0⟩ := kernelC_and_D_zero_eq mesh hα1 hn
  by_cases hn1 : n = 1
  · subst hn1; rw [kernelB_def]; simp only [zero_lt_one, ↓reduceIte, mesh.ratio_one, mul_zero,
      add_zero, one_mul, hc0, gamma3_eq hα1]; exact le_of_eq (by field_simp)
  · have hn2 : 2 ≤ n := (by omega); rw [kernelB_def]; simp only
      [show 0 < n by omega, Nat.sub_zero, hn1, and_false, ↓reduceIte]; have h1r : (1 : ℝ) +
      mesh.ratio n ≠ 0 := (mesh.one_add_ratio_pos n).ne'; have hbase : kernelC mesh α n 0 +
      (mesh.ratio n / (1 + mesh.ratio n)) * kernelD mesh α n 0 = (2 - α + 2 * mesh.ratio n) / ((1
      + mesh.ratio n) * Real.Gamma (3 - α) * mesh.step n ^ α) :=
      (by rw [hc0, hd0, gamma3_eq hα1]; field_simp; ring); linarith [div_nonneg (kernelD_one_pos
      mesh hα0 hα1 hn2).le (mul_nonneg (mesh.ratio_pos hn2).le (mesh.one_add_ratio_pos n).le)]
private theorem ratio_nonneg {N : ℕ} {T : ℝ} (mesh : TemporalMesh N T) {n : ℕ} (hn : 1 ≤ n) : 0 ≤
    mesh.ratio n := by
  rw [mesh.ratio_def]; split_ifs with h1; · exact le_rfl
  · exact div_nonneg (mesh.step_pos hn).le (mesh.step_pos (by omega)).le
/-- Strict positivity of $B_0^{(n)} > 0$ for $0 < \alpha < 1$, $n \ge 1$. -/
theorem kernelB_zero_pos {N : ℕ} {T : ℝ} (mesh : TemporalMesh N T) {α : ℝ} (hα0 : 0 < α) (hα1 : α
    < 1) {n : ℕ} (hn : 1 ≤ n) : 0 < kernelB mesh α n 0 := by
  have hnum : 0 < 2 - α + 2 * mesh.ratio n := (by linarith [ratio_nonneg mesh hn]); have h1r :=
    mesh.one_add_ratio_pos n; have hΓ3 : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos
    (by linarith); have hτ := Real.rpow_pos_of_pos (mesh.step_pos hn) α; exact lt_of_lt_of_le
    (div_pos hnum (by positivity)) (kernelB_zero_ge mesh hα0 hα1 hn)
/-- Under the maximum step-size condition, $\frac{12 \kappa}{h^2} \le B_0^{(n)}$. -/
theorem twelve_mul_div_sq_le_kernelB_zero {N : ℕ} {T : ℝ} (mesh : TemporalMesh N T) {α κ h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ) (hh : 0 < h) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hstep : mesh.maxStep ≤ (((2 - α + 2 * mesh.ratio n) * h ^ 2) / (12 * κ * (1 + mesh.ratio n)
    * Real.Gamma (3 - α))) ^ (1 / α)) : (12 * κ) / h ^ 2 ≤ kernelB mesh α n 0 := by
  have hnum : 0 < 2 - α + 2 * mesh.ratio n := (by linarith [ratio_nonneg mesh hn1]); have h1r :=
    mesh.one_add_ratio_pos n; have hΓ3 : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos
    (by linarith); set A := ((2 - α + 2 * mesh.ratio n) * h ^ 2) / (12 * κ * (1 + mesh.ratio n) *
    Real.Gamma (3 - α)); have hA : 0 < A := (by dsimp [A]; positivity); have hpow : mesh.step n ^
    α ≤ A := (Real.rpow_le_rpow (mesh.step_pos hn1).le ((mesh.step_le_maxStep hn1 hnN).trans
    hstep) hα0.le).trans_eq
    (by rw [← Real.rpow_mul hA.le, one_div_mul_cancel hα0.ne', Real.rpow_one]); have hτ :=
    Real.rpow_pos_of_pos (mesh.step_pos hn1) α; have hmul :=
    (le_div_iff₀ (by positivity : 0 < 12 * κ * (1 + mesh.ratio n) * Real.Gamma (3 - α))).mp hpow;
    exact ((div_le_div_iff₀ (sq_pos_of_pos hh) (by positivity)).mpr (by nlinarith)).trans
    (kernelB_zero_ge mesh hα0 hα1 hn1)
private noncomputable def stepMap (m : ℕ) (B₀ κ ε h : ℝ) (w : Fin m → ℝ) : Fin m → ℝ := B₀ •
  ((Matrix.compactNegLaplacian1D m h)⁻¹ *ᵥ w) + (κ * ε ^ 2) • (Matrix.compactNegLaplacian1D m h
  *ᵥ w) - κ • w + κ • (fun k ↦ (w k) ^ 3)
private theorem dot_le_inv {m : ℕ} {B₀ κ h : ℝ} (hh : 0 < h) (hκ : 0 < κ) (hB₀ : (12 * κ) / h ^ 2
    ≤ B₀) (w : Fin m → ℝ) : 2 * κ * dotProduct w w ≤ B₀ * dotProduct w
    ((Matrix.compactNegLaplacian1D m h)⁻¹ *ᵥ w) := by
  have hc := Matrix.sq_div_six_mul_dotProduct_le_compactNegLaplacian1D_inv m hh.ne' w; have hww :
    0 ≤ dotProduct w w := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (w k); linarith
    [mul_le_mul_of_nonneg_left hc (le_trans (by positivity) hB₀), mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (sq_pos_of_pos hh)).mp hB₀) hww]
private theorem stepMap_mono {m : ℕ} {B₀ κ ε h : ℝ} (hh : 0 < h) (hκ : 0 < κ) (hB₀ : (12 * κ) / h
    ^ 2 ≤ B₀) (w₁ w₂ : Fin m → ℝ) : κ * dotProduct (w₁ - w₂) (w₁ - w₂) ≤ dotProduct (w₁ - w₂)
    (stepMap m B₀ κ ε h w₁ - stepMap m B₀ κ ε h w₂) := by
  set d := w₁ - w₂; set H_neg := Matrix.compactNegLaplacian1D m h; have h1 := dot_le_inv hh hκ
    hB₀ d
  have h2 : 0 ≤ (κ * ε ^ 2) * dotProduct d (H_neg *ᵥ d) := mul_nonneg (by positivity) (by
    simpa only [star_trivial] using
      (Matrix.posSemidef_compactNegLaplacian1D m h).dotProduct_mulVec_nonneg d)
  have h3 : 0 ≤ κ * dotProduct d (fun k ↦ (w₁ k) ^ 3 - (w₂ k) ^ 3) :=
    mul_nonneg hκ.le (Finset.sum_nonneg fun k _ ↦ by
      change 0 ≤ (w₁ k - w₂ k) * ((w₁ k) ^ 3 - (w₂ k) ^ 3)
      rw [show (w₁ k - w₂ k) * ((w₁ k) ^ 3 - (w₂ k) ^ 3) =
        (w₁ k - w₂ k) ^ 2 * ((w₁ k + w₂ k / 2) ^ 2 + 3 * (w₂ k) ^ 2 / 4) by ring]; positivity)
  have hlin : stepMap m B₀ κ ε h w₁ - stepMap m B₀ κ ε h w₂ = B₀ • (H_neg⁻¹ *ᵥ d) + (κ * ε ^ 2) •
    (H_neg *ᵥ d) - κ • d + κ • (fun k ↦ (w₁ k) ^ 3 - (w₂ k) ^ 3) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub]; ext k; simp only [stepMap, d, H_neg, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hrhs : dotProduct d (stepMap m B₀ κ ε h w₁ - stepMap m B₀ κ ε h w₂) = B₀ * dotProduct d
    (H_neg⁻¹ *ᵥ d) + (κ * ε ^ 2) * dotProduct d (H_neg *ᵥ d) - κ * dotProduct d d + κ *
    dotProduct d (fun k ↦ (w₁ k) ^ 3 - (w₂ k) ^ 3) := by
    rw [hlin, dotProduct_add, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  linarith
private theorem exists_stepMap {m : ℕ} {B₀ κ ε h : ℝ} (hh : 0 < h) (hκ : 0 < κ) (hB₀ : (12 * κ) /
    h ^ 2 ≤ B₀) (q : Fin m → ℝ) : ∃ w : Fin m → ℝ, stepMap m B₀ κ ε h w = q := by
  set S₁ := (Matrix.compactNegLaplacian1D m h)⁻¹; set S₂ := Matrix.compactNegLaplacian1D m h; let
    Φ (w : Fin m → ℝ) : ℝ := (B₀ / 2) * dotProduct w (S₁ *ᵥ w) + (κ * ε ^ 2 / 2) * dotProduct w
    (S₂ *ᵥ w) - (κ / 2) * dotProduct w w + (κ / 4) * (∑ k : Fin m, (w k) ^ 4) - dotProduct q w;
    have hΦ_cont : Continuous Φ :=
    (by dsimp [Φ]; simp only [dotProduct, Matrix.mulVec]; fun_prop)
  have hΦ_coerc (w : Fin m → ℝ) : κ ^ 2 * dotProduct w w - 4 * dotProduct q q ≤ 4 * κ * Φ w := by
    have h1 := dot_le_inv hh hκ hB₀ w
    have h2 : 0 ≤ (κ * ε ^ 2 / 2) * dotProduct w (S₂ *ᵥ w) := mul_nonneg (by positivity) (by
      simpa only [star_trivial] using
        (Matrix.posSemidef_compactNegLaplacian1D m h).dotProduct_mulVec_nonneg w)
    have h4 : 0 ≤ (κ / 4) * (∑ k : Fin m, (w k) ^ 4) := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hqw : 4 * κ * dotProduct q w ≤ κ ^ 2 * dotProduct w w + 4 * dotProduct q q := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum
        fun k _ ↦ (by nlinarith [sq_nonneg (κ * w k - 2 * q k)])
    dsimp [Φ]; nlinarith
  have hQ_nn : 0 ≤ dotProduct q q := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (q k); set R :=
    Real.sqrt ((4 * dotProduct q q + 1) / κ ^ 2); have hR_pos : 0 < R := Real.sqrt_pos.mpr
    (by positivity); have hR_sq : κ ^ 2 * R ^ 2 = 4 * dotProduct q q + 1 :=
    (by rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (sq_pos_of_pos hκ).ne']); let K : Set
    (Fin m → ℝ) := Set.pi univ fun _ ↦ Icc (-R) R; have h0K : (0 : Fin m → ℝ) ∈ K := fun _ _ ↦
    (by simp only [Pi.zero_apply]; exact ⟨by linarith, hR_pos.le⟩); obtain ⟨w₀, _, hw₀_min⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMinOn ⟨0, h0K⟩ hΦ_cont.continuousOn; have
    hw₀_le0 : Φ w₀ ≤ 0 := (hw₀_min h0K).trans_eq (by dsimp [Φ]; simp)
  have hw₀_global (w : Fin m → ℝ) : Φ w₀ ≤ Φ w := by
    by_contra! hlt; have hww_lt : dotProduct w w < R ^ 2 := by
      by_contra! hge; nlinarith [mul_le_mul_of_nonneg_left hge (sq_pos_of_pos hκ).le, hΦ_coerc w]
    have hwK : w ∈ K := fun k _ ↦ by
      have hwk : w k * w k ≤ dotProduct w w := Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w
        j)) (Finset.mem_univ k); exact ⟨by nlinarith, by nlinarith⟩
    have hmin_w : Φ w₀ ≤ Φ w := hw₀_min hwK; linarith
  have hquart0 (a₀ a₁ a₂ a₃ a₄ : ℝ) : HasDerivAt (fun t : ℝ ↦ a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^
    3 + a₄ * t ^ 4) a₁ (0 : ℝ) := by
    have ht : HasDerivAt (fun t : ℝ ↦ t) 1 (0 : ℝ) := hasDerivAt_id (0 : ℝ); exact
      (((((ht.const_mul a₁).const_add a₀).add ((ht.pow 2).const_mul a₂)).add ((ht.pow
      3).const_mul a₃)).add ((ht.pow 4).const_mul a₄)).congr_deriv (by ring)
  refine ⟨w₀, funext fun k ↦ ?_⟩; let e : Fin m → ℝ := Pi.single k 1
  have hquad (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.IsSymm) (t : ℝ) : dotProduct (w₀ + t • e) (S
    *ᵥ (w₀ + t • e)) = dotProduct w₀ (S *ᵥ w₀) + 2 * ((S *ᵥ w₀) k) * t + dotProduct e (S *ᵥ e) *
    t ^ 2 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]; have hc : dotProduct w₀ (S *ᵥ e) = (S *ᵥ w₀) k :=
      (by rw [← hS.dotProduct_mulVec_comm, dotProduct_comm]; simp [e]); rw
      [hc, show dotProduct e (S *ᵥ w₀) = (S *ᵥ w₀) k by simp [e]]; ring
  let c₂ := (B₀ / 2) * dotProduct e (S₁ *ᵥ e) + (κ * ε ^ 2 / 2) * dotProduct e (S₂ *ᵥ e) - (κ /
    2) + (3 * κ / 2) * (w₀ k) ^ 2
  have hg_eq (t : ℝ) : Φ (w₀ + t • e) = Φ w₀ + (stepMap m B₀ κ ε h w₀ k - q k) * t + c₂ * t ^ 2 +
    (κ * w₀ k) * t ^ 3 + (κ / 4) * t ^ 4 := by
    have h1D_id : dotProduct (w₀ + t • e) (w₀ + t • e) = dotProduct w₀ w₀ + 2 * (w₀ k) * t + t ^
      2 := (by simpa [e] using hquad 1 Matrix.isSymm_one t)
    have h1D_quart : (∑ j : Fin m, ((w₀ + t • e) j) ^ 4) = (w₀ k + t) ^ 4 + ∑ j ∈
      Finset.univ.erase k, (w₀ j) ^ 4 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; exact congrArg₂ (· + ·) (by simp [e])
        (Finset.sum_congr rfl fun j hj ↦
        (by simp [e, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]))
    have h1D_lin : dotProduct q (w₀ + t • e) = dotProduct q w₀ + q k * t :=
      (by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; simp [e]; ring); dsimp only [Φ, c₂];
      rw [hquad S₁ (Matrix.isSymm_compactNegLaplacian1D_inv m hh.ne') t, hquad S₂
      (Matrix.isSymm_compactNegLaplacian1D m h) t, h1D_id, h1D_quart, (Finset.add_sum_erase _
      (fun j ↦ (w₀ j) ^ 4) (Finset.mem_univ k)).symm, h1D_lin]; simp only [stepMap, S₁, S₂,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hgd := (hquart0 _ _ _ _ _).congr_of_eventuallyEq (Filter.Eventually.of_forall hg_eq); have
    hgm : IsLocalMin (fun t : ℝ ↦ Φ (w₀ + t • e)) (0 : ℝ) := Filter.Eventually.of_forall fun t ↦
    (by simpa using hw₀_global (w₀ + t • e)); exact sub_eq_zero.mp (hgd.deriv.symm.trans
    hgm.deriv_eq_zero)
/-- Single-step unique solvability of the TFCH system when $12 \kappa / h^2 \le B_0$. -/
theorem existsUnique_tfch_step {M : ℕ} {B₀ κ ε h : ℝ} (hh : 0 < h) (hκ : 0 < κ) (hB₀ : (12 * κ) /
    h ^ 2 ≤ B₀) (rhs : ZeroBoundaryGridVec M) : ∃! uv : ZeroBoundaryGridVec M ×
    ZeroBoundaryGridVec M, compactAvgOp M (B₀ • uv.1) - κ • secondDiffOp M h (mapReactionGrid
    cahnHilliardReaction uv.1) - (κ * ε ^ 2) • secondDiffOp M h uv.2 = rhs ∧ compactAvgOp M uv.2
    = -secondDiffOp M h uv.1 := by
  set e := interiorVecEquiv M; set A := Matrix.compactAvgMatrix (M - 1); set H_neg :=
    Matrix.compactNegLaplacian1D (M - 1) h; have hA_det := (Matrix.isUnit_iff_isUnit_det A).mp
    (Matrix.isUnit_compactAvgMatrix (M - 1)); have hH_det := (Matrix.isUnit_iff_isUnit_det
    H_neg).mp (Matrix.isUnit_compactNegLaplacian1D (M - 1) hh.ne'); have hinv {B : Matrix (Fin (M
    - 1)) (Fin (M - 1)) ℝ} (hB : IsUnit B.det) (x : Fin (M - 1) → ℝ) : B⁻¹ *ᵥ (B *ᵥ x) = x ∧ B *ᵥ
    (B⁻¹ *ᵥ x) = x :=
    ⟨(by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB, Matrix.one_mulVec]),
    (by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec])⟩; set q : Fin
    (M - 1) → ℝ := H_neg⁻¹ *ᵥ (A⁻¹ *ᵥ e rhs)
  have hv_iff (u v : ZeroBoundaryGridVec M) :
      compactAvgOp M v = -secondDiffOp M h u ↔ v = -compactLaplacianOp M h u :=
    ⟨fun hv ↦ by rw [← compactAvgInvOp_compactAvgOp M v, hv, map_neg,
        compactLaplacianOp_eq_inv_secondDiffOp],
     fun hv ↦ by rw [hv, map_neg, compactLaplacianOp_eq_inv_secondDiffOp,
        compactAvgOp_compactAvgInvOp]⟩
  have hmap (u : ZeroBoundaryGridVec M) : H_neg⁻¹ *ᵥ (A⁻¹ *ᵥ e (compactAvgOp M (B₀ • u) - κ •
    secondDiffOp M h (mapReactionGrid cahnHilliardReaction u) - (κ * ε ^ 2) • secondDiffOp M h
    (-compactLaplacianOp M h u))) = stepMap (M - 1) B₀ κ ε h (e u) := by
    rw [map_sub, map_sub, map_smul, map_smul, map_smul, interiorVecEquiv_compactAvgOp, map_smul,
      interiorVecEquiv_secondDiffOp, map_neg, map_neg, interiorVecEquiv_secondDiffOp,
      interiorVecEquiv_compactLaplacianOp]; set w := e u
    have hf : e (mapReactionGrid cahnHilliardReaction u) =
        (fun k ↦ (w k) ^ 3) - w := by ext k; simp [e, w, cahnHilliardReaction_apply]
    have hA_L (x : Fin (M - 1) → ℝ) : A⁻¹ *ᵥ (Matrix.dirichletLaplacian1D (M - 1) h *ᵥ x) =
      Matrix.compactNegLaplacian1D (M - 1) h *ᵥ x :=
      (by rw [Matrix.mulVec_mulVec, ← Matrix.compactNegLaplacian1D_def]); rw [hf,
      Matrix.compactLaplacian1D_def]; simp only [Matrix.mulVec_sub, Matrix.mulVec_neg,
      Matrix.mulVec_smul, Matrix.neg_mulVec, neg_neg]; simp_rw [show ∀ x, A⁻¹ *ᵥ
      (Matrix.compactAvgMatrix (M - 1) *ᵥ x) = x from fun x ↦ (hinv hA_det x).1, hA_L, show ∀ x,
      H_neg⁻¹ *ᵥ (Matrix.compactNegLaplacian1D (M - 1) h *ᵥ x) = x from fun x ↦ (hinv hH_det
      x).1]; ext k; simp only [stepMap, H_neg, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul]; ring
  have hinj {x y : ZeroBoundaryGridVec M} (hxy : H_neg⁻¹ *ᵥ (A⁻¹ *ᵥ e x) = H_neg⁻¹ *ᵥ (A⁻¹ *ᵥ e
    y)) : x = y := by
    have h1 := congrArg (H_neg *ᵥ ·) hxy; rw [(hinv hH_det _).2, (hinv hH_det _).2] at h1; have
      h2 := congrArg (A *ᵥ ·) h1; rw [(hinv hA_det _).2, (hinv hA_det _).2] at h2; exact
      (e).injective h2
  obtain ⟨w₀, hw₀⟩ := exists_stepMap (ε := ε) hh hκ hB₀ q; let u₀ : ZeroBoundaryGridVec M :=
    (e).symm w₀; refine ⟨(u₀, -compactLaplacianOp M h u₀), ⟨hinj
    (by rw [hmap u₀]; dsimp only [u₀]; rw [LinearEquiv.apply_symm_apply, hw₀]), (hv_iff u₀ _).mpr
    rfl⟩, ?_⟩; rintro ⟨u₁, v₁⟩ ⟨heq₁, hv₁⟩; dsimp only at heq₁ hv₁; have hv₁' : v₁ =
    -compactLaplacianOp M h u₁ := (hv_iff u₁ v₁).mp hv₁; have hF₁ : stepMap (M - 1) B₀ κ ε h (e
    u₁) = q := (by rw [← hmap u₁, ← hv₁', heq₁]); have hmon := stepMap_mono (ε := ε) hh hκ hB₀ (e
    u₁) w₀; rw [hF₁, hw₀, sub_self, dotProduct_zero] at hmon; have hsq0 : dotProduct (e u₁ - w₀)
    (e u₁ - w₀) = 0 := le_antisymm (by nlinarith) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg
    _); have hw_eq : e u₁ = w₀ := funext fun k ↦ sub_eq_zero.mp <| mul_self_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp hsq0 k (Finset.mem_univ k);
    have hu₁ : u₁ = u₀ := (by dsimp only [u₀]; rw [← hw_eq, LinearEquiv.symm_apply_apply]); exact
    Prod.ext hu₁ (by rw [hv₁', hu₁])
private noncomputable def histRhs {N M : ℕ} {T : ℝ} (mesh : TemporalMesh N T) (α : ℝ) (u : ℕ →
  ZeroBoundaryGridVec M) (n : ℕ) : ZeroBoundaryGridVec M := compactAvgOp M (kernelB mesh α n 0 •
  u (n - 1) - ∑ k ∈ Finset.Icc 1 (n - 1), kernelB mesh α n (n - k) • backDiff u k)
private theorem histRhs_congr {N M : ℕ} {T : ℝ} (mesh : TemporalMesh N T) (α : ℝ) {u₁ u₂ : ℕ →
    ZeroBoundaryGridVec M} {n : ℕ} (hn : 1 ≤ n) (heq : ∀ j < n, u₁ j = u₂ j) : histRhs mesh α u₁
    n = histRhs mesh α u₂ n := by
  refine congrArg (compactAvgOp M) (by
    rw [heq (n - 1) (by omega)]; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
    rw [backDiff_apply, backDiff_apply, heq k (by omega), heq (k - 1) (by omega)])
private theorem step_iff_rhs {N M : ℕ} {T : ℝ} (mesh : TemporalMesh N T) (α κ ε h : ℝ) (u v : ℕ →
    ZeroBoundaryGridVec M) {n : ℕ} (hn : 1 ≤ n) : (compactAvgOp M (discreteCaputoL2 mesh α u n) =
    κ • secondDiffOp M h (mapReactionGrid cahnHilliardReaction (u n)) + (κ * ε ^ 2) •
    secondDiffOp M h (v n)) ↔ compactAvgOp M (kernelB mesh α n 0 • u n) - κ • secondDiffOp M h
    (mapReactionGrid cahnHilliardReaction (u n)) - (κ * ε ^ 2) • secondDiffOp M h (v n) = histRhs
    mesh α u n := by
  have hsplit : compactAvgOp M (discreteCaputoL2 mesh α u n) = compactAvgOp M (kernelB mesh α n 0
    • u n) - histRhs mesh α u n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [discreteCaputoL2_def, histRhs, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m),
      show m + 1 - 1 = m by omega, show m + 1 - (m + 1) = 0 by omega, backDiff_apply,
      show m + 1 - 1 = m by omega, smul_sub, ← map_sub]; congr 1; abel
  rw [hsplit]; exact ⟨fun h1 ↦ by rw [← sub_eq_zero] at h1 ⊢; convert h1 using 1; abel,
    fun h1 ↦ by rw [← sub_eq_zero] at h1 ⊢; convert h1 using 1; abel⟩
private theorem exists_canon_sol {N M : ℕ} {T : ℝ} (mesh : TemporalMesh N T) {α κ ε h : ℝ} (hα0 :
    0 < α) (hα1 : α < 1) (hκ : 0 < κ) (hh : 0 < h) (hstep : ∀ n, 1 ≤ n → n ≤ N → mesh.maxStep ≤
    (((2 - α + 2 * mesh.ratio n) * h ^ 2) / (12 * κ * (1 + mesh.ratio n) * Real.Gamma (3 - α))) ^
    (1 / α)) (uInit : ZeroBoundaryGridVec M) : ∃ u v : ℕ → ZeroBoundaryGridVec M,
    IsTFCHSchemeSolution mesh α κ ε h uInit u v ∧ v 0 = 0 ∧ ∀ n, N < n → u n = 0 ∧ v n = 0 := by
  have hB₀ (n : ℕ) (hn1 : 1 ≤ n) (hnN : n ≤ N) := twelve_mul_div_sq_le_kernelB_zero mesh hα0 hα1
    hκ hh hn1 hnN (hstep n hn1 hnN)
  have hex (K : ℕ) : K ≤ N → ∃ u v : ℕ → ZeroBoundaryGridVec M, u 0 = uInit ∧ v 0 = 0 ∧ (∀ m, K <
    m → u m = 0 ∧ v m = 0) ∧ ∀ n, 1 ≤ n → n ≤ K → compactAvgOp M (discreteCaputoL2 mesh α u n) =
    κ • secondDiffOp M h (mapReactionGrid cahnHilliardReaction (u n)) + (κ * ε ^ 2) •
    secondDiffOp M h (v n) ∧ compactAvgOp M (v n) = -secondDiffOp M h (u n) := by
    induction K with
    | zero =>
      exact fun _ ↦ ⟨fun m ↦ if m = 0 then uInit else 0, 0, by simp, rfl,
        fun m hm ↦ ⟨by simp [hm.ne'], rfl⟩, fun _ hn1 hn0 ↦ absurd hn1 (by omega)⟩
    | succ K ih =>
      intro hKN; obtain ⟨u, v, hu0, hv0, htail, huv⟩ := ih (by omega); obtain ⟨⟨uNext, vNext⟩,
        ⟨hNext1, hNext2⟩, _⟩ := existsUnique_tfch_step (ε := ε) hh hκ
        (hB₀ (K + 1) (by omega) hKN) (histRhs mesh α u (K + 1)); let u' (m : ℕ) :
        ZeroBoundaryGridVec M := if m = K + 1 then uNext else u m; let v' (m : ℕ) :
        ZeroBoundaryGridVec M := if m = K + 1 then vNext else v m; refine
        ⟨u', v', by simp [u', hu0], by simp [v', hv0], ?_, fun n hn1 hnK1 ↦ ?_⟩
      · exact fun m hm ↦ by simp [u', v', show m ≠ K + 1 by omega, htail m (by omega)]
      · by_cases hn_eq : n = K + 1
        · subst hn_eq; rw [step_iff_rhs mesh α κ ε h u' v' (by omega),
            histRhs_congr mesh α (u₂ := u) (by omega) fun j hj ↦ by
              simp [u', show j ≠ K + 1 by omega]]
          simp only [u', v', ↓reduceIte]; exact ⟨hNext1, hNext2⟩
        · have hnK : n ≤ K := (by omega)
          have hcap : discreteCaputoL2 mesh α u' n = discreteCaputoL2 mesh α u n := by
            rw [discreteCaputoL2_def, discreteCaputoL2_def]; refine Finset.sum_congr rfl fun k hk
              ↦ ?_; have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2; simp
              [u', backDiff_apply, show k ≠ K + 1 by omega, show k - 1 ≠ K + 1 by omega]
          simp only [u', v', hn_eq, ↓reduceIte, hcap]; exact huv n hn1 hnK
  obtain ⟨u, v, hu0, hv0, htail, huv⟩ := hex N le_rfl; refine ⟨u, v, ?_, hv0, htail⟩; rw
    [isTFCHSchemeSolution_iff, isReactionTFCHSchemeSolution_iff]; exact ⟨hu0, huv⟩
/-- Unique solvability of the nonlinear TFCH scheme across $0 \le n \le N$. -/
theorem tfch_scheme_unique_solvability {N M : ℕ} {T : ℝ} (mesh : TemporalMesh N T) {α κ ε h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ) (hh : 0 < h) (hstep : ∀ n, 1 ≤ n → n ≤ N →
    mesh.maxStep ≤ (((2 - α + 2 * mesh.ratio n) * h ^ 2) / (12 * κ * (1 + mesh.ratio n) *
    Real.Gamma (3 - α))) ^ (1 / α)) (uInit : ZeroBoundaryGridVec M) : (∃ u v : ℕ →
    ZeroBoundaryGridVec M, IsTFCHSchemeSolution mesh α κ ε h uInit u v) ∧ (∀ u₁ v₁ u₂ v₂ : ℕ →
    ZeroBoundaryGridVec M, IsTFCHSchemeSolution mesh α κ ε h uInit u₁ v₁ → IsTFCHSchemeSolution
    mesh α κ ε h uInit u₂ v₂ → ∀ n ≤ N, u₁ n = u₂ n ∧ (1 ≤ n → v₁ n = v₂ n)) := by
  obtain ⟨u₀, v₀, hsol₀, _, _⟩ := exists_canon_sol (ε := ε) mesh hα0 hα1 hκ hh hstep uInit;
    refine ⟨⟨u₀, v₀, hsol₀⟩, fun u₁ v₁ u₂ v₂ hsol₁ hsol₂ n ↦ ?_⟩; rw [isTFCHSchemeSolution_iff,
    isReactionTFCHSchemeSolution_iff] at hsol₁ hsol₂
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnN; by_cases hn0 : n = 0
    · subst hn0; exact ⟨hsol₁.1.trans hsol₂.1.symm, fun h1 ↦ absurd h1 (by omega)⟩
    · have hn1 : 1 ≤ n := (by omega); have hB₀ := twelve_mul_div_sq_le_kernelB_zero mesh hα0 hα1
        hκ hh hn1 hnN (hstep n hn1 hnN); obtain ⟨heq₁, hv₁⟩ := hsol₁.2 n hn1 hnN; obtain ⟨heq₂,
        hv₂⟩ := hsol₂.2 n hn1 hnN; rw [step_iff_rhs mesh α κ ε h u₁ v₁ hn1] at heq₁; rw
        [step_iff_rhs mesh α κ ε h u₂ v₂ hn1, histRhs_congr mesh α (u₂ := u₁) hn1 fun j hj ↦
        (ih j hj (by omega)).1.symm] at heq₂; have hp := (existsUnique_tfch_step (ε := ε) hh hκ
        hB₀ (histRhs mesh α u₁ n)).unique (y₁ := (u₁ n, v₁ n)) (y₂ := (u₂ n, v₂ n)) ⟨heq₁, hv₁⟩
        ⟨heq₂, hv₂⟩; exact ⟨congrArg Prod.fst hp, fun _ ↦ congrArg Prod.snd hp⟩
/-- `ExistsUnique` packaging of TFCH unique solvability with canonical zero padding. -/
theorem existsUnique_tfch_scheme_solution {N M : ℕ} {T : ℝ} (mesh : TemporalMesh N T) {α κ ε h :
    ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ) (hh : 0 < h) (hstep : ∀ n, 1 ≤ n → n ≤ N →
    mesh.maxStep ≤ (((2 - α + 2 * mesh.ratio n) * h ^ 2) / (12 * κ * (1 + mesh.ratio n) *
    Real.Gamma (3 - α))) ^ (1 / α)) (uInit : ZeroBoundaryGridVec M) : ∃! uv : (ℕ →
    ZeroBoundaryGridVec M) × (ℕ → ZeroBoundaryGridVec M), IsTFCHSchemeSolution mesh α κ ε h uInit
    uv.1 uv.2 ∧ uv.2 0 = 0 ∧ ∀ n, N < n → uv.1 n = 0 ∧ uv.2 n = 0 := by
  obtain ⟨u₁, v₁, hsol₁, hv₁0, htail₁⟩ := exists_canon_sol (ε := ε) mesh hα0 hα1 hκ hh hstep
    uInit; have huniq := (tfch_scheme_unique_solvability (ε := ε) mesh hα0 hα1 hκ hh hstep
    uInit).2; refine ⟨(u₁, v₁), ⟨hsol₁, hv₁0, htail₁⟩, fun ⟨u₂, v₂⟩ ⟨hsol₂, hv₂0, htail₂⟩ ↦ ?_⟩;
    exact Prod.ext (funext fun n ↦ if hnN : n ≤ N then (huniq u₂ v₂ u₁ v₁ hsol₂ hsol₁ n hnN).1
    else (htail₂ n (by omega)).1.trans (htail₁ n (by omega)).1.symm) (funext fun n ↦ if hn0 : n =
    0 then (by subst hn0; exact hv₂0.trans hv₁0.symm) else if hnN : n ≤ N then (huniq u₂ v₂ u₁ v₁
    hsol₂ hsol₁ n hnN).2 (by omega) else (htail₂ n (by omega)).2.trans
    (htail₁ n (by omega)).2.symm)

/-! ### 4. Discrete Volume Conservation: Dirichlet Counterexample and Repairs -/
/-- Counterexample ($M = 2, N = 1$): Dirichlet TFCH solutions do not conserve mass. -/
theorem tfch_dirichlet_mass_not_conserved :
    let mesh : TemporalMesh 1 1 := cubicTemporalMesh Nat.one_pos zero_lt_one
    let uInit : ZeroBoundaryGridVec 2 := (interiorVecEquiv 2).symm (fun _ ↦ 1)
    let h : ℝ := spatialStep 0 1 2
    (∃ u v : ℕ → ZeroBoundaryGridVec 2, IsTFCHSchemeSolution mesh (1 / 2) (1 / 100) (1 / 10) h
      uInit u v) ∧ ∀ u v : ℕ → ZeroBoundaryGridVec 2, IsTFCHSchemeSolution mesh (1 / 2) (1 / 100)
        (1 / 10) h uInit u v → trapezoidalMass h (u 1).1 ≠ trapezoidalMass h (u 0).1 := by
  intro mesh uInit h; let e := interiorVecEquiv 2
  have hh_eq : h = 1 / 2 := (by change spatialStep 0 1 2 = 1 / 2; rw [spatialStep_def]; norm_num)
  have hstep_1 : mesh.step 1 = 1 := by
    change (cubicTemporalMesh Nat.one_pos zero_lt_one).step 1 = 1
    rw [cubicTemporalMesh_step, cubicMeshStep_def, cubicMeshDenom_def]; norm_num
  have hmax_1 : mesh.maxStep = 1 := le_antisymm
    (mesh.maxStep_le_iff.mpr fun k _ _ ↦ by rw [show k = 1 by omega, hstep_1])
    (hstep_1.symm.trans_le (mesh.step_le_maxStep le_rfl le_rfl))
  have hex : ∃ u v : ℕ → ZeroBoundaryGridVec 2,
      IsTFCHSchemeSolution mesh (1 / 2) (1 / 100) (1 / 10) h uInit u v := by
    refine (tfch_scheme_unique_solvability (ε := 1 / 10) mesh (by norm_num) (by norm_num)
      (by norm_num) (by rw [hh_eq]; norm_num) (fun n _ _ ↦ ?_) uInit).1
    obtain rfl : n = 1 := by omega
    have hΓ : Real.Gamma (3 - (1 / 2 : ℝ)) < 2 := by
      rw [show (3 : ℝ) - 1 / 2 = (1 / 2 + 1) + 1 by ring, Real.Gamma_add_one (by norm_num),
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      linarith [(Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_four])).trans_eq
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2))]
    have hΓ_pos : 0 < Real.Gamma (3 - (1 / 2 : ℝ)) := Real.Gamma_pos_of_pos (by norm_num)
    rw [hmax_1, hh_eq, mesh.ratio_one]
    exact (by norm_num : (1 : ℝ) = 1 ^ (1 / (1 / 2 : ℝ))).trans_le <|
      Real.rpow_le_rpow zero_le_one (by rw [le_div_iff₀ (by positivity)]; linarith) (by norm_num)
  refine ⟨hex, fun u v hsol hmass ↦ ?_⟩; rw [isTFCHSchemeSolution_iff,
    isReactionTFCHSchemeSolution_iff] at hsol; obtain ⟨hu0, hstep_eq⟩ := hsol
  obtain ⟨heq1, heq2⟩ := hstep_eq 1 le_rfl le_rfl
  have htrap (w : ZeroBoundaryGridVec 2) : trapezoidalMass h w.1 = (1 / 2 : ℝ) * e w 0 := by
    rw [trapezoidalMass_def, hh_eq, w.apply_zero, w.apply_last,
      show (∑ k : Fin (2 - 1), w.1 ⟨k.1 + 1, by omega⟩) = e w 0 by
        change (∑ k : Fin 1, w.1 ⟨k.1 + 1, by omega⟩) = interiorVecEquiv 2 w 0
        rw [Fin.sum_univ_one, interiorVecEquiv_apply]]; ring
  rw [htrap (u 1), htrap (u 0), hu0] at hmass
  have hu1_val : e (u 1) 0 = 1 := (by have : e uInit 0 = 1 := (by simp [e, uInit]); linarith)
  have hu1_eq_u0 : u 1 = u 0 := e.injective <| funext fun k ↦ by
    rw [Fin.ext (by omega : k.1 = (0 : Fin (2 - 1)).1), hu0]; simpa [e, uInit] using hu1_val
  have hreac0 : mapReactionGrid cahnHilliardReaction (u 1) = 0 := e.injective <| funext fun k ↦ by
    dsimp [e]; rw [map_zero, Pi.zero_apply, interiorVecEquiv_mapReactionGrid,
      Fin.ext (by omega : k.1 = (0 : Fin (2 - 1)).1), hu1_val, cahnHilliardReaction_apply]
    norm_num
  have hcap0 : discreteCaputoL2 mesh (1 / 2) u 1 = 0 := by
    rw [discreteCaputoL2_def, Finset.Icc_self, Finset.sum_singleton, backDiff_apply, hu1_eq_u0,
      sub_self, smul_zero]
  rw [hcap0, hreac0, map_zero, map_zero, smul_zero, zero_add] at heq1
  have hdir1 (w : ZeroBoundaryGridVec 2) :
      (Matrix.dirichletLaplacian1D 1 h *ᵥ interiorVecEquiv 2 w) 0 = 8 * e w 0 := by
    rw [hh_eq, Matrix.dirichletLaplacian1D_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.poissonTridiag_apply]; simp [e]; ring
  have hv1_0 : e (v 1) 0 = 0 := by
    have h1 := congrFun (congrArg (interiorVecEquiv 2) heq1) 0
    simp only [map_zero, map_smul, interiorVecEquiv_secondDiffOp, Pi.zero_apply, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul] at h1
    change 0 = (1 / 100 * (1 / 10) ^ 2 : ℝ) *
      -((Matrix.dirichletLaplacian1D 1 h *ᵥ interiorVecEquiv 2 (v 1)) 0) at h1
    rw [hdir1] at h1; linarith
  have hc := congrFun (congrArg (interiorVecEquiv 2) heq2) 0
  simp only [interiorVecEquiv_compactAvgOp, map_neg, interiorVecEquiv_secondDiffOp, neg_neg] at hc
  change (Matrix.compactAvgMatrix 1 *ᵥ interiorVecEquiv 2 (v 1)) 0 =
    (Matrix.dirichletLaplacian1D 1 h *ᵥ interiorVecEquiv 2 (u 1)) 0 at hc
  rw [hdir1, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.compactAvgMatrix_apply] at hc
  simp only [↓reduceIte] at hc; change (5 / 6 : ℝ) * e (v 1) 0 = 8 * e (u 1) 0 at hc
  rw [hv1_0, hu1_val] at hc; norm_num at hc
private theorem lin_inv_caputo {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ} {T : ℝ} (mesh :
    TemporalMesh N T) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (L : V →ₗ[ℝ] ℝ) {uInit : V} {u : ℕ → V}
    (hu0 : u 0 = uInit) (hstep : ∀ n, 1 ≤ n → n ≤ N → L (discreteCaputoL2 mesh α u n) = 0) : ∀ n
    ≤ N, L (u n) = L uInit := by
  have hlin (n : ℕ) : discreteCaputoL2 mesh α (fun k ↦ L (u k)) n = L (discreteCaputoL2 mesh α u
    n) := by
    rw [discreteCaputoL2_real_apply, discreteCaputoL2_def, map_sum]; exact Finset.sum_congr rfl
      fun k _ ↦ (by rw [backDiff_apply, backDiff_apply, map_smul, map_sub, smul_eq_mul])
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnN; by_cases hn0 : n = 0
    · subst hn0; exact congrArg L hu0
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0; have hs := (hlin (r + 1)).trans
        (hstep (r + 1) (by omega) hnN); rw [discreteCaputoL2_real_apply, Finset.sum_Icc_succ_top
        (Nat.le_add_left 1 r)] at hs
      have hhist : ∑ k ∈ Finset.Icc 1 r, kernelB mesh α (r + 1) (r + 1 - k) * backDiff (fun j ↦ L
        (u j)) k = 0 := Finset.sum_eq_zero fun k hk ↦ by
          have hkr : k ≤ r := (Finset.mem_Icc.mp hk).2; rw [backDiff_apply, ih k (by omega)
            (by omega), ih (k - 1) (by omega) (by omega), sub_self, mul_zero]
      rw [hhist, zero_add, show r + 1 - (r + 1) = 0 by omega, backDiff_apply,
        show r + 1 - 1 = r by omega] at hs
      rw [sub_eq_zero.mp
        ((mul_eq_zero.mp hs).resolve_left (kernelB_zero_pos mesh hα0 hα1 (by omega)).ne')]; exact
        ih r (by omega) (by omega)
/-- Periodic fourth-order compact averaging matrix $\mathscr{A}_{\mathrm{per}}$ on `ZMod M`. -/
noncomputable def periodicCompactAvgMatrix (M : ℕ) [NeZero M] : Matrix (ZMod M) (ZMod M) ℝ := 1 -
  (1 / 12 : ℝ) • Matrix.periodicLaplacian M
/-- Definitional unfolding of `periodicCompactAvgMatrix`. -/
theorem periodicCompactAvgMatrix_def (M : ℕ) [NeZero M] : periodicCompactAvgMatrix M = 1 - (1 /
  12 : ℝ) • Matrix.periodicLaplacian M := by rfl
/-- Periodic centered second-difference matrix $\delta_{x,\mathrm{per}}^2$ on `ZMod M`. -/
noncomputable def periodicSecondDiffMatrix (M : ℕ) [NeZero M] (h : ℝ) : Matrix (ZMod M) (ZMod M)
  ℝ := -(1 / h ^ 2) • Matrix.periodicLaplacian M
/-- Definitional unfolding of `periodicSecondDiffMatrix`. -/
theorem periodicSecondDiffMatrix_def (M : ℕ) [NeZero M] (h : ℝ) : periodicSecondDiffMatrix M h =
  -(1 / h ^ 2) • Matrix.periodicLaplacian M := by rfl
/-- Solution predicate for the periodic compact-difference TFCH scheme on `ZMod M`. -/
def IsPeriodicTFCHSchemeSolution {N M : ℕ} [NeZero M] {T : ℝ} (mesh : TemporalMesh N T) (α κ ε h
  : ℝ) (uInit : ZMod M → ℝ) (u v : ℕ → ZMod M → ℝ) : Prop := u 0 = uInit ∧ ∀ n, 1 ≤ n → n ≤ N →
  periodicCompactAvgMatrix M *ᵥ discreteCaputoL2 mesh α u n = κ • (periodicSecondDiffMatrix M h
  *ᵥ fun i ↦ cahnHilliardReaction (u n i)) + (κ * ε ^ 2) • (periodicSecondDiffMatrix M h *ᵥ v n)
  ∧ periodicCompactAvgMatrix M *ᵥ v n = -(periodicSecondDiffMatrix M h *ᵥ u n)
/-- Definitional unfolding of `IsPeriodicTFCHSchemeSolution`. -/
theorem isPeriodicTFCHSchemeSolution_iff {N M : ℕ} [NeZero M] {T : ℝ} (mesh : TemporalMesh N T)
  (α κ ε h : ℝ) (uInit : ZMod M → ℝ) (u v : ℕ → ZMod M → ℝ) : IsPeriodicTFCHSchemeSolution mesh α
  κ ε h uInit u v ↔ u 0 = uInit ∧ ∀ n, 1 ≤ n → n ≤ N → periodicCompactAvgMatrix M *ᵥ
  discreteCaputoL2 mesh α u n = κ • (periodicSecondDiffMatrix M h *ᵥ fun i ↦ cahnHilliardReaction
  (u n i)) + (κ * ε ^ 2) • (periodicSecondDiffMatrix M h *ᵥ v n) ∧ periodicCompactAvgMatrix M *ᵥ
  v n = -(periodicSecondDiffMatrix M h *ᵥ u n) := by rfl
/-- Exact discrete mass conservation for periodic compact-difference TFCH solutions. -/
theorem periodic_tfch_mass_conservation {N M : ℕ} [NeZero M] {T : ℝ} (mesh : TemporalMesh N T) {α
    κ ε h : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {uInit : ZMod M → ℝ} {u v : ℕ → ZMod M → ℝ} (hsol :
    IsPeriodicTFCHSchemeSolution mesh α κ ε h uInit u v) : ∀ n, 1 ≤ n → n ≤ N → h * (∑ i : ZMod
    M, u n i) = h * (∑ i : ZMod M, u (n - 1) i) ∧ h * (∑ i : ZMod M, u n i) = h * (∑ i : ZMod M,
    uInit i) := by
  rw [isPeriodicTFCHSchemeSolution_iff] at hsol; let sumLin : (ZMod M → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ ∑ i : ZMod M, w i, map_add' := fun _ _ ↦ Finset.sum_add_distrib,
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  have hsum_avg (w : ZMod M → ℝ) : sumLin (periodicCompactAvgMatrix M *ᵥ w) = sumLin w := by
    change (∑ i : ZMod M, (periodicCompactAvgMatrix M *ᵥ w) i) = ∑ i : ZMod M, w i; rw
      [periodicCompactAvgMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec];
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ←
      Finset.mul_sum, Matrix.sum_periodicLaplacian_mulVec, mul_zero, sub_zero]
  have hsum_diff (w : ZMod M → ℝ) : sumLin (periodicSecondDiffMatrix M h *ᵥ w) = 0 := by
    change (∑ i : ZMod M, (periodicSecondDiffMatrix M h *ᵥ w) i) = 0; rw
      [periodicSecondDiffMatrix_def, Matrix.smul_mulVec]; simp only [Pi.smul_apply, smul_eq_mul,
      ← Finset.mul_sum, Matrix.sum_periodicLaplacian_mulVec, mul_zero]
  have hall := lin_inv_caputo mesh hα0 hα1 sumLin hsol.1 fun n hn1 hnN ↦ by
    rw [← hsum_avg, (hsol.2 n hn1 hnN).1, map_add, map_smul, map_smul, hsum_diff, hsum_diff,
      smul_zero, smul_zero, add_zero]
  exact fun n _ hnN ↦ by
    change h * sumLin (u n) = h * sumLin (u (n - 1)) ∧ h * sumLin (u n) = h * sumLin uInit; rw
      [hall n hnN, hall (n - 1) (by omega)]; exact ⟨rfl, rfl⟩
/-- Homogeneous-Neumann centered second-difference operator on $\mathcal{U}_h$. -/
noncomputable def neumannSecondDiffVec (h : ℝ) (M : ℕ) (w : GridVec M) (i : Fin (M + 1)) : ℝ :=
  -((if i.1 = 0 ∨ i.1 = M then (2 : ℝ) else 1) / h ^ 2) * (Matrix.neumannLaplacian1D (M + 1) *ᵥ
  w) i
/-- Definitional unfolding of `neumannSecondDiffVec`. -/
theorem neumannSecondDiffVec_def (h : ℝ) (M : ℕ) (w : GridVec M) (i : Fin (M + 1)) :
  neumannSecondDiffVec h M w i = -((if i.1 = 0 ∨ i.1 = M then (2 : ℝ) else 1) / h ^ 2) *
  (Matrix.neumannLaplacian1D (M + 1) *ᵥ w) i := by rfl
/-- Homogeneous-Neumann fourth-order compact averaging operator on $\mathcal{U}_h$. -/
noncomputable def neumannCompactAvgVec (M : ℕ) (w : GridVec M) (i : Fin (M + 1)) : ℝ := w i - (1
  / 12 : ℝ) * (if i.1 = 0 ∨ i.1 = M then (2 : ℝ) else 1) * (Matrix.neumannLaplacian1D (M + 1) *ᵥ
  w) i
/-- Definitional unfolding of `neumannCompactAvgVec`. -/
theorem neumannCompactAvgVec_def (M : ℕ) (w : GridVec M) (i : Fin (M + 1)) : neumannCompactAvgVec
  M w i = w i - (1 / 12 : ℝ) * (if i.1 = 0 ∨ i.1 = M then (2 : ℝ) else 1) *
  (Matrix.neumannLaplacian1D (M + 1) *ᵥ w) i := by rfl
/-- Solution predicate for the homogeneous-Neumann compact-difference TFCH scheme. -/
def IsNeumannTFCHSchemeSolution {N M : ℕ} {T : ℝ} (mesh : TemporalMesh N T) (α κ ε h : ℝ) (uInit
  : GridVec M) (u v : ℕ → GridVec M) : Prop := u 0 = uInit ∧ ∀ n, 1 ≤ n → n ≤ N →
  neumannCompactAvgVec M (discreteCaputoL2 mesh α u n) = κ • neumannSecondDiffVec h M (fun i ↦
  cahnHilliardReaction (u n i)) + (κ * ε ^ 2) • neumannSecondDiffVec h M (v n) ∧
  neumannCompactAvgVec M (v n) = -neumannSecondDiffVec h M (u n)
/-- Definitional unfolding of `IsNeumannTFCHSchemeSolution`. -/
theorem isNeumannTFCHSchemeSolution_iff {N M : ℕ} {T : ℝ} (mesh : TemporalMesh N T) (α κ ε h : ℝ)
  (uInit : GridVec M) (u v : ℕ → GridVec M) : IsNeumannTFCHSchemeSolution mesh α κ ε h uInit u v
  ↔ u 0 = uInit ∧ ∀ n, 1 ≤ n → n ≤ N → neumannCompactAvgVec M (discreteCaputoL2 mesh α u n) = κ •
  neumannSecondDiffVec h M (fun i ↦ cahnHilliardReaction (u n i)) + (κ * ε ^ 2) •
  neumannSecondDiffVec h M (v n) ∧ neumannCompactAvgVec M (v n) = -neumannSecondDiffVec h M (u n)
  := by rfl
/-- Exact composite trapezoidal mass conservation for homogeneous-Neumann TFCH solutions. -/
theorem neumann_tfch_trapezoidal_mass_conservation {N M : ℕ} {T : ℝ} (hM : 1 ≤ M) (mesh :
    TemporalMesh N T) {α κ ε h : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {uInit : GridVec M} {u v : ℕ →
    GridVec M} (hsol : IsNeumannTFCHSchemeSolution mesh α κ ε h uInit u v) : ∀ n, 1 ≤ n → n ≤ N →
    trapezoidalMass h (u n) = trapezoidalMass h (u (n - 1)) ∧ trapezoidalMass h (u n) =
    trapezoidalMass h uInit := by
  rw [isNeumannTFCHSchemeSolution_iff] at hsol; let trapLin : GridVec M →ₗ[ℝ] ℝ :=
    { toFun := trapezoidalMass h, map_add' := fun _ _ ↦ by
        simp only [trapezoidalMass_def, Pi.add_apply, Finset.sum_add_distrib]; ring
      map_smul' := fun _ _ ↦ by
        simp only [trapezoidalMass_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          ← Finset.mul_sum]; ring }
  let wLap (w : GridVec M) : GridVec M := fun i ↦ (if i.1 = 0 ∨ i.1 = M then (2 : ℝ) else 1) *
    (Matrix.neumannLaplacian1D (M + 1) *ᵥ w) i
  have htrap_neumann (w : GridVec M) : trapLin (wLap w) = 0 := by
    change trapezoidalMass h (wLap w) = 0; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (by omega : M ≠ 0); set z := Matrix.neumannLaplacian1D (m + 2) *ᵥ w
    have hker : (∑ i : Fin (m + 2), z i) = 0 := by
      rw [show (∑ i : Fin (m + 2), z i) = dotProduct (Function.const _ 1) z by simp [dotProduct],
        ← (Matrix.isSymm_neumannLaplacian1D (m + 2)).dotProduct_mulVec_comm,
        Matrix.neumannLaplacian1D_mulVec_const_eq_zero (m + 2) 1, dotProduct_zero]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc] at hker; have hint :
      (∑ k : Fin (m + 1 - 1), wLap w ⟨k.1 + 1, by omega⟩) = ∑ k : Fin m, z ⟨k.1 + 1, by omega⟩ :=
      Finset.sum_congr rfl fun k _ ↦
      (by have hk := k.isLt; simp [wLap, z, show k.1 ≠ m by omega])
    rw [trapezoidalMass_def, hint, show wLap w 0 = 2 * z 0 by simp [wLap, z],
      show wLap w (Fin.last (m + 1)) = 2 * z (Fin.last (m + 1)) by simp [wLap, z]]
    change z 0 + ((∑ k : Fin m, z ⟨k.1 + 1, by omega⟩) + z (Fin.last (m + 1))) = 0 at hker;
      linarith [congrArg (h * ·) hker]
  have htrap_diff (w : GridVec M) : trapLin (neumannSecondDiffVec h M w) = 0 := by
    rw [show neumannSecondDiffVec h M w = (-(1 / h ^ 2)) • wLap w by
      ext i; rw [neumannSecondDiffVec_def, Pi.smul_apply, smul_eq_mul]; dsimp [wLap]; ring,
      map_smul, htrap_neumann, smul_zero]
  have htrap_avg (w : GridVec M) : trapLin (neumannCompactAvgVec M w) = trapLin w := by
    rw [show neumannCompactAvgVec M w = w - (1 / 12 : ℝ) • wLap w by
      ext i; rw [neumannCompactAvgVec_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      dsimp [wLap]; ring, map_sub, map_smul, htrap_neumann, smul_zero, sub_zero]
  have hall := lin_inv_caputo mesh hα0 hα1 trapLin hsol.1 fun n hn1 hnN ↦ by
    rw [← htrap_avg, (hsol.2 n hn1 hnN).1, map_add, map_smul, map_smul, htrap_diff, htrap_diff,
      smul_zero, smul_zero, add_zero]
  exact fun n _ hnN ↦ ⟨(hall n hnN).trans (hall (n - 1) (by omega)).symm, hall n hnN⟩

/-! ### 5. Symmetry and Definiteness of $\mathcal{H}$ and $(-\mathcal{H})^{-1}$ -/
/-- Symmetry $(\mathcal{H} u, v) = (u, \mathcal{H} v)$ on $\mathring{\mathcal{U}}_h$. -/
theorem compactLaplacianOp_symm {M : ℕ} (h : ℝ) (u v : ZeroBoundaryGridVec M) : gridInner h
    (compactLaplacianOp M h u) v = gridInner h u (compactLaplacianOp M h v) := by
  rw [gridInner_def, gridInner_def, interiorVecEquiv_compactLaplacianOp,
    interiorVecEquiv_compactLaplacianOp, (Matrix.isSymm_compactLaplacian1D (M - 1)
    h).dotProduct_mulVec_comm, dotProduct_comm]
/-- Negative semidefiniteness $(\mathcal{H} u, u) \le 0$ for $h \ge 0$. -/
theorem compactLaplacianOp_neg_semidef {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (u : ZeroBoundaryGridVec M) :
    gridInner h (compactLaplacianOp M h u) u ≤ 0 := by
  rw [gridInner_def, interiorVecEquiv_compactLaplacianOp]; exact mul_nonpos_of_nonneg_of_nonpos
    hh (Matrix.dotProduct_compactLaplacian1D_mulVec_nonpos (M - 1) h (interiorVecEquiv M u))
/-- Nonnegativity of $\|\nabla_h u\|^2 = (-\mathcal{H} u, u) \ge 0$ for $h \ge 0$. -/
theorem compactGradNormSq_nonneg {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (u : ZeroBoundaryGridVec M) : 0 ≤
    compactGradNormSq h u := by
  rw [compactGradNormSq_def, gridInner_def, map_neg, interiorVecEquiv_compactLaplacianOp,
    neg_dotProduct, mul_neg, neg_nonneg, ← interiorVecEquiv_compactLaplacianOp, ← gridInner_def];
    exact compactLaplacianOp_neg_semidef hh u
/-- Left-inverse identity $(-\mathcal{H})^{-1}(-\mathcal{H} u) = u$ for $h \neq 0$. -/
@[simp] theorem negCompactLaplacianInvOp_neg_compactLaplacianOp {M : ℕ} {h : ℝ} (hh : h ≠ 0) (u :
    ZeroBoundaryGridVec M) : negCompactLaplacianInvOp M h (-compactLaplacianOp M h u) = u := by
  apply (interiorVecEquiv M).injective; rw [interiorVecEquiv_negCompactLaplacianInvOp, map_neg,
    interiorVecEquiv_compactLaplacianOp, Matrix.compactLaplacian1D_def, Matrix.neg_mulVec,
    neg_neg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.isUnit_compactNegLaplacian1D (M - 1) hh)), Matrix.one_mulVec]
/-- Right-inverse identity $-\mathcal{H}((-\mathcal{H})^{-1} u) = u$ for $h \neq 0$. -/
@[simp] theorem neg_compactLaplacianOp_negCompactLaplacianInvOp {M : ℕ} {h : ℝ} (hh : h ≠ 0) (u :
    ZeroBoundaryGridVec M) : -compactLaplacianOp M h (negCompactLaplacianInvOp M h u) = u := by
  apply (interiorVecEquiv M).injective; rw [map_neg, interiorVecEquiv_compactLaplacianOp,
    interiorVecEquiv_negCompactLaplacianInvOp, Matrix.compactLaplacian1D_def, Matrix.neg_mulVec,
    neg_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.isUnit_compactNegLaplacian1D (M - 1) hh)), Matrix.one_mulVec]
/-- Symmetry of $(u, v)_{-\mathcal{H}} = (v, u)_{-\mathcal{H}}$ on $\mathring{\mathcal{U}}_h$. -/
theorem negHInvInner_symm {M : ℕ} (h : ℝ) (u v : ZeroBoundaryGridVec M) : negHInvInner h u v =
    negHInvInner h v u := by
  rw [negHInvInner_def, negHInvInner_def, gridInner_def, gridInner_def,
    interiorVecEquiv_negCompactLaplacianInvOp, interiorVecEquiv_negCompactLaplacianInvOp]
  by_cases hh : h = 0; · subst hh; simp
  · rw [← (Matrix.isSymm_compactNegLaplacian1D_inv (M - 1) hh).dotProduct_mulVec_comm,
      dotProduct_comm]
/-- Nonnegativity of $(u, u)_{-\mathcal{H}} \ge 0$ on $\mathring{\mathcal{U}}_h$ for $h > 0$. -/
theorem negHInvInner_self_nonneg {M : ℕ} {h : ℝ} (hh : 0 < h) (u : ZeroBoundaryGridVec M) : 0 ≤
    negHInvInner h u u := by
  rw [negHInvInner_def, gridInner_def, interiorVecEquiv_negCompactLaplacianInvOp]
  have hpd := (Matrix.posDef_compactNegLaplacian1D_inv (M - 1) hh.ne').posSemidef
  exact mul_nonneg hh.le (by simpa only [star_trivial] using hpd.dotProduct_mulVec_nonneg _)
/-- Squared norm identity $\|u\|_{-\mathcal{H}}^2 = (u, u)_{-\mathcal{H}}$ for $h > 0$. -/
theorem negHInvNorm_sq {M : ℕ} {h : ℝ} (hh : 0 < h) (u : ZeroBoundaryGridVec M) : (negHInvNorm h
    u) ^ 2 = negHInvInner h u u := by
  rw [negHInvNorm_def, Real.sq_sqrt (negHInvInner_self_nonneg hh u)]
end Papers.arxiv_2508_17178
