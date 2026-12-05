module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaofeng Cai, Linghui Kong, Dmitri Kuzmin,
   Li Shan, "Asymptotic-preserving conservative semi-Lagrangian discontinuous Galerkin schemes
   for the Vlasov-Poisson system in the quasi-neutral limit", arXiv:2510.15854v1 (submitted
   2025-10-17), https://arxiv.org/abs/2510.15854. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15854.CSLDGScheme
public import Papers.arxiv_2510_15854.APDefs
public import TauCeti.Analysis.Calculus.PeriodicDeriv
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial

/-!
# Stability Analysis of the AP-CSLDG-1 Scheme

$L^2$ stability of the 1D and 1D1V directional $x$-advection CSLDG operator
$\mathcal{S}_{\mathbf{f}}^h$ under periodic boundary conditions, density and momentum moments of
the $v$-advection operator $\mathcal{S}_{\mathbf{E}}^h$, the nonlinear and linearized
semi-discrete $H_{\mathbf{E}}$ systems, genuine `AddCircle` spatial Fourier transform derivation
of $B \hat{U}^{n+1} = A \hat{U}^*$, exact characteristic polynomial factorization of $B^{-1} A$,
and unconditional von Neumann $L^2$ stability for all $\lambda \in \mathbb{R}$ and $\Delta t > 0$.

## Main declarations

- `csldg1d_cell_l2_le`, `csldg1d_global_l2_le`, `tensorPolyDG_sq`, `csldgStepX_phaseL2Norm_le`:
  cellwise, global 1D, and 1D1V phase-space $L^2$ stability of $\mathcal{S}_{\mathbf{f}}^h$.
- `csldgStepV_density_eq_at_gaussNodes`, `csldgStepV_density_eq`,
  `csldgStepV_momentum_identity_with_boundary`, `csldgStepV_momentum_eq_of_boundary_vanish`,
  `csldgStepV_momentum_quotient_eq_zero`: density invariance and momentum balance of
  $\mathcal{S}_{\mathbf{E}}^h$.
- `polytropicMomentumFlux`, `IsNonlinearSemiDiscreteHE`, `IsLinearizedSemiDiscreteHE`,
  `fourierCoeff_periodic_deriv`, `fourierCoeff_periodic_deriv_two`: semi-discrete $H_{\mathbf{E}}$
  systems and exact `AddCircle` Fourier differentiation identities.
- `vonNeumannMatrixB`, `vonNeumannMatrixA`, `linearizedSemiDiscreteHE_fourier_matrix_eq`,
  `det_vonNeumannMatrixB`, `vonNeumannMatrixBInv`, `vonNeumannAmpMatrix`, `vonNeumannEig3`,
  `vonNeumannEig4`, `charpoly_vonNeumannAmpMatrix`, `hasEigenvalue_vonNeumannAmpMatrix_iff`,
  `norm_vonNeumannEig3_eq`, `norm_vonNeumannEig4_eq`, `norm_vonNeumannEig3_lt_one`,
  `norm_vonNeumannEig4_lt_one`, `vonNeumannAmpMatrix_eigenvalue_norm_le_one`: Fourier matrix
  system, explicit inverse, characteristic polynomial, exact eigenvalue moduli, and unconditional
  von Neumann stability.
- `csldgStepX_phaseL2Norm_le_witness`, `isLinearizedSemiDiscreteHE_sinusoid_witness`:
  non-degenerate intended-domain non-vacuity witnesses.

## Source correspondence

- `section4.tex` (`arXiv:2510.15854v1`):
  - Sec. 4.4 Theorem 4.2 ($L^2$ stability of $\mathcal{S}_{\mathbf{f}}^h$, lines 170–193):
    `csldg1d_cell_l2_le`, `csldg1d_global_l2_le`, `tensorPolyDG_sq`, `csldgStepX_phaseL2Norm_le`.
  - Sec. 4.4 Theorem 4.3, moments of $\mathcal{S}_{\mathbf{E}}^h$ (`\eqref{0m}`,
    `\eqref{rhoequality}`, `\eqref{1m}`, lines 214–243): `csldgStepV_density_eq_at_gaussNodes`,
    `csldgStepV_density_eq`, `csldgStepV_momentum_identity_with_boundary`,
    `csldgStepV_momentum_eq_of_boundary_vanish`, `csldgStepV_momentum_quotient_eq_zero`.
  - Sec. 4.4 Theorem 4.3, nonlinear and linearized $H_{\mathbf{E}}$ (`\eqref{nonlinsysHE}`,
    lines 245–265): `polytropicMomentumFlux`, `IsNonlinearSemiDiscreteHE`,
    `IsLinearizedSemiDiscreteHE`.
  - Sec. 4.4 Theorem 4.3, spatial Fourier transform, matrices $B, A$, eigenvalues of $B^{-1} A$,
    and unconditional von Neumann stability (lines 267–326): `fourierCoeff_periodic_deriv`,
    `fourierCoeff_periodic_deriv_two`, `vonNeumannMatrixB`, `vonNeumannMatrixA`,
    `linearizedSemiDiscreteHE_fourier_matrix_eq`, `det_vonNeumannMatrixB`, `vonNeumannMatrixBInv`,
    `vonNeumannMatrixB_mul_inv`, `vonNeumannMatrixBInv_mul`, `vonNeumannAmpMatrix`,
    `vonNeumannAmpMatrix_eq_inv_mul`, `vonNeumannEig3`, `vonNeumannEig4`,
    `charpoly_vonNeumannAmpMatrix`, `hasEigenvalue_vonNeumannAmpMatrix_iff`,
    `norm_vonNeumannEig3_eq`, `norm_vonNeumannEig4_eq`, `norm_vonNeumannEig3_lt_one`,
    `norm_vonNeumannEig4_lt_one`, `vonNeumannAmpMatrix_eigenvalue_norm_le_one`.

## Formalization Notes

Two subtleties in `section4.tex` (lines 236–240 and 255–262) are accounted for explicitly:
1. Shifting $\int_{v_{\min} - a}^{v_{\max} - a} v f^*(v) \, \mathrm{d}v$ for a
   $(v_{\max} - v_{\min})$-periodic $f^*$ produces the boundary flux term
   $-(v_{\max} - v_{\min}) \int_{v_{\max} - a}^{v_{\max}} f^*(v) \, \mathrm{d}v$, which vanishes
   when $f^*$ vanishes on the velocity-boundary strip.
2. Linearizing $p = \rho^\gamma$ about $\rho = 1$ yields $\gamma \, \partial_{xx} \rho^*$ on the
   right-hand side (`section4.tex:262` displays $\gamma = 1$); the formalization retains general
   $\gamma \in \mathbb{R}$ and proves that the eigenvalues of $B^{-1} A$ are independent of
   $\gamma$ and $k$.
-/

public section

noncomputable section

open MeasureTheory Set Matrix
open scoped BigOperators Polynomial

namespace Papers.arxiv_2510_15854

/-! ### Private mesh, adjoint-polynomial, and calculus helpers -/

private lemma sum_intervalIntegral_nodes' {g : ℝ → ℝ} (x : ℕ → ℝ) (N : ℕ)
    (hi : ∀ j < N, IntervalIntegrable g volume (x j) (x (j + 1))) :
    ∑ j : Fin N, ∫ t in x j.val..x (j.val + 1), g t = ∫ t in x 0..x N, g t := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (fun j hj ↦ hi j (Nat.lt_succ_of_lt hj))]
    exact intervalIntegral.integral_add_adjacent_intervals
      (IntervalIntegrable.trans_iterate fun j hj ↦ hi j (Nat.lt_succ_of_lt hj))
      (hi m (Nat.lt_succ_self m))

private lemma uniformMeshNode_le_succ {a b : ℝ} (hab : a ≤ b) (N j : ℕ) :
    FiniteElement.uniformMeshNode a b N j ≤ FiniteElement.uniformMeshNode a b N (j + 1) := by
  rw [FiniteElement.uniformMeshNode_succ]
  have hstep : 0 ≤ (b - a) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
  linarith

private lemma exists_cell_mem_uniformMeshNode {a b x : ℝ} {N : ℕ} (hN : 1 ≤ N) (hx : x ∈ Icc a b) :
    ∃ j : Fin N, x ∈ Icc (FiniteElement.uniformMeshNode a b N j.val)
      (FiniteElement.uniformMeshNode a b N (j.val + 1)) := by
  have haux : ∀ m : ℕ, 1 ≤ m →
      x ∈ Icc (FiniteElement.uniformMeshNode a b N 0) (FiniteElement.uniformMeshNode a b N m) →
      ∃ j : Fin m, x ∈ Icc (FiniteElement.uniformMeshNode a b N j.val)
        (FiniteElement.uniformMeshNode a b N (j.val + 1)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      intro hxm
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · exact ⟨⟨0, Nat.zero_lt_one⟩, hxm⟩
      · by_cases hle : x ≤ FiniteElement.uniformMeshNode a b N r
        · obtain ⟨j, hj⟩ := ih hr ⟨hxm.1, hle⟩
          exact ⟨j.castSucc, hj⟩
        · push Not at hle
          exact ⟨Fin.last r, le_of_lt hle, hxm.2⟩
  apply haux N hN
  rwa [FiniteElement.uniformMeshNode_zero, FiniteElement.uniformMeshNode_last a b hN]

private lemma cellGaussNode_mem_cell {a b : ℝ} (hab : a ≤ b) (N k : ℕ) (j : Fin N)
    (q : Fin (k + 1)) :
    cellGaussNode a b N k j q ∈
      Icc (FiniteElement.uniformMeshNode a b N j.val)
        (FiniteElement.uniformMeshNode a b N (j.val + 1)) := by
  have hstep : 0 ≤ (b - a) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
  have hq := Set.Ioo_subset_Icc_self (Quadrature.gaussLegendreUnitNodes_mem_Ioo k q)
  rw [cellGaussNode_apply, FiniteElement.uniformMeshNode_succ]
  refine ⟨by linarith [mul_nonneg hstep hq.1], ?_⟩
  have hle : ((b - a) / (N : ℝ)) * Quadrature.gaussLegendreUnitNodes k q ≤
      ((b - a) / (N : ℝ)) * 1 := mul_le_mul_of_nonneg_left hq.2 hstep
  linarith

private lemma isAdjointCharTest_poly_shift (a t0 dt : ℝ) (P : ℝ[X]) :
    IsAdjointCharTest (fun _ ↦ a) t0 (t0 + dt)
      (fun x t ↦ P.eval (x + a * (t0 + dt - t))) (fun x ↦ P.eval x) := by
  refine ⟨fun x ↦ by simp, fun x t _ ↦ ?_⟩
  have hx_lin : HasDerivAt (fun y : ℝ ↦ y + a * (t0 + dt - t)) 1 x :=
    (hasDerivAt_id x).add_const (a * (t0 + dt - t))
  have hx_deriv : HasDerivAt (fun y : ℝ ↦ P.eval (y + a * (t0 + dt - t)))
      (P.derivative.eval (x + a * (t0 + dt - t)) * 1) x :=
    HasDerivAt.comp (h₂ := fun y : ℝ ↦ P.eval y) x (P.hasDerivAt _) hx_lin
  have ht_lin : HasDerivAt (fun s : ℝ ↦ x + a * (t0 + dt - s)) (-a) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ t0 + dt - s) (-1) t :=
      (hasDerivAt_id t).const_sub (t0 + dt)
    have h2 := (h1.const_mul a).const_add x
    simpa [mul_neg, mul_one] using h2
  have ht_deriv : HasDerivAt (fun s : ℝ ↦ P.eval (x + a * (t0 + dt - s)))
      (P.derivative.eval (x + a * (t0 + dt - t)) * (-a)) t :=
    HasDerivAt.comp (h₂ := fun y : ℝ ↦ P.eval y) t (P.hasDerivAt _) ht_lin
  refine ⟨hx_deriv.differentiableAt, ht_deriv.differentiableAt, ?_⟩
  rw [hx_deriv.deriv, ht_deriv.deriv]
  ring

private lemma piecewisePolyDG_of_poly (a b : ℝ) (N k : ℕ) {P : ℝ[X]} (hP : P.natDegree ≤ k) :
    PiecewisePolyDG a b N k (fun x ↦ P.eval x) :=
  fun _ ↦ ⟨P, hP, fun _ _ ↦ rfl⟩

private lemma contDiff_one_deriv_of_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : ContDiff ℝ (2 : ℕ) g) : ContDiff ℝ (1 : ℕ) (deriv g) := by
  have h : ContDiff ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) g := by
    simpa only [show ((1 : ℕ) : WithTop ℕ∞) + 1 = ((2 : ℕ) : WithTop ℕ∞) from rfl] using hg
  exact (contDiff_succ_iff_deriv.mp h).2.2

/-! ### Part 1: $L^2$ stability of the directional $x$-advection operator -/

/-- Cellwise $L^2$ stability of the 1D constant-speed CSLDG step: on every mesh cell $I_j$,
$\int_{I_j} |u_{\mathrm{New}}(x)|^2 \, \mathrm{d}x \le
\int_{I_j^*} |u_{\mathrm{Old}}(x)|^2 \, \mathrm{d}x$. -/
theorem csldg1d_cell_l2_le {xL xR : ℝ} {N k : ℕ} (hx : xL ≤ xR) {a t0 dt : ℝ}
    {uOld uNew : ℝ → ℝ} (j : Fin N)
    (huOld_int : IntervalIntegrable uOld volume
      (FiniteElement.uniformMeshNode xL xR N j.val - a * dt)
      (FiniteElement.uniformMeshNode xL xR N (j.val + 1) - a * dt))
    (huOld_sq : IntervalIntegrable (fun x ↦ |uOld x| ^ 2) volume
      (FiniteElement.uniformMeshNode xL xR N j.val - a * dt)
      (FiniteElement.uniformMeshNode xL xR N (j.val + 1) - a * dt))
    (hstep : IsCSLDGStep1D (fun _ ↦ a) xL xR N k t0 (t0 + dt)
      (fun x s τ ↦ x + a * (τ - s)) uOld uNew) :
    ∫ x in (FiniteElement.uniformMeshNode xL xR N j.val)..
      (FiniteElement.uniformMeshNode xL xR N (j.val + 1)), |uNew x| ^ 2 ≤
      ∫ x in (FiniteElement.uniformMeshNode xL xR N j.val - a * dt)..
        (FiniteElement.uniformMeshNode xL xR N (j.val + 1) - a * dt), |uOld x| ^ 2 := by
  set xj := FiniteElement.uniformMeshNode xL xR N j.val
  set xj1 := FiniteElement.uniformMeshNode xL xR N (j.val + 1)
  have hcell_le : xj ≤ xj1 := uniformMeshNode_le_succ hx N j.val
  have hup_le : xj - a * dt ≤ xj1 - a * dt := by linarith
  obtain ⟨P, hPdeg, hPeq⟩ := hstep.1 j
  let Psi : ℝ → ℝ := fun x ↦ P.eval x
  let psi : ℝ → ℝ → ℝ := fun x t ↦ P.eval (x + a * (t0 + dt - t))
  have hweak := hstep.2 j Psi (piecewisePolyDG_of_poly xL xR N k hPdeg) psi
    (isAdjointCharTest_poly_shift a t0 dt P) (fun _ ↦ rfl)
  dsimp only at hweak
  have heq_a : xj + a * (t0 - (t0 + dt)) = xj - a * dt := by ring
  have heq_b : xj1 + a * (t0 - (t0 + dt)) = xj1 - a * dt := by ring
  have heq_psi0 : ∀ x, psi x t0 = P.eval (x + a * dt) := fun x ↦ by
    dsimp [psi]; congr 1; ring
  rw [heq_a, heq_b] at hweak
  simp_rw [heq_psi0] at hweak
  have hlhs_eq : (∫ x in xj..xj1, |uNew x| ^ 2) = ∫ x in xj..xj1, uNew x * Psi x := by
    refine intervalIntegral.integral_congr fun x hxu ↦ ?_
    rw [uIcc_of_le hcell_le] at hxu
    dsimp [Psi]
    rw [← hPeq x hxu, sq_abs, sq]
  have hP_shift_eq : (∫ x in (xj - a * dt)..(xj1 - a * dt), |P.eval (x + a * dt)| ^ 2) =
      ∫ x in xj..xj1, |uNew x| ^ 2 := by
    have htr := intervalIntegral.integral_comp_add_right
      (fun y : ℝ ↦ |P.eval y| ^ 2) (a * dt) (a := xj - a * dt) (b := xj1 - a * dt)
    rw [sub_add_cancel, sub_add_cancel] at htr
    rw [htr]
    refine intervalIntegral.integral_congr fun x hxu ↦ ?_
    rw [uIcc_of_le hcell_le] at hxu
    rw [hPeq x hxu]
  have hP_cont : Continuous fun x : ℝ ↦ P.eval (x + a * dt) :=
    P.continuous.comp (continuous_id.add continuous_const)
  have hint_prod : IntervalIntegrable (fun x ↦ uOld x * P.eval (x + a * dt)) volume
      (xj - a * dt) (xj1 - a * dt) :=
    huOld_int.mul_continuousOn hP_cont.continuousOn
  have hint_Psq : IntervalIntegrable (fun x ↦ |P.eval (x + a * dt)| ^ 2) volume
      (xj - a * dt) (xj1 - a * dt) :=
    (hP_cont.abs.pow 2).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable
      (fun x ↦ (1 / 2 : ℝ) * (|uOld x| ^ 2 + |P.eval (x + a * dt)| ^ 2)) volume
      (xj - a * dt) (xj1 - a * dt) :=
    (huOld_sq.add hint_Psq).const_mul (1 / 2 : ℝ)
  have hmono : (∫ x in (xj - a * dt)..(xj1 - a * dt), uOld x * P.eval (x + a * dt)) ≤
      ∫ x in (xj - a * dt)..(xj1 - a * dt),
        (1 / 2 : ℝ) * (|uOld x| ^ 2 + |P.eval (x + a * dt)| ^ 2) := by
    refine intervalIntegral.integral_mono_on hup_le hint_prod hint_rhs fun x _ ↦ ?_
    nlinarith [sq_abs (uOld x), sq_abs (P.eval (x + a * dt)),
      sq_nonneg (uOld x - P.eval (x + a * dt))]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add huOld_sq hint_Psq,
    hP_shift_eq] at hmono
  linarith

/-- Global periodic $L^2$ stability of the 1D constant-speed CSLDG step over `[xL, xR]`. -/
theorem csldg1d_global_l2_le {xL xR : ℝ} {N k : ℕ} (hx : xL ≤ xR) (hN : 1 ≤ N)
    {a t0 dt : ℝ} {uOld uNew : ℝ → ℝ}
    (huOld_per : Function.Periodic uOld (xR - xL))
    (huOld_int : ∀ c d, IntervalIntegrable uOld volume c d)
    (huOld_sq : ∀ c d, IntervalIntegrable (fun x ↦ |uOld x| ^ 2) volume c d)
    (hstep : IsCSLDGStep1D (fun _ ↦ a) xL xR N k t0 (t0 + dt)
      (fun x s τ ↦ x + a * (τ - s)) uOld uNew) :
    ∫ x in xL..xR, |uNew x| ^ 2 ≤ ∫ x in xL..xR, |uOld x| ^ 2 := by
  set xNode := FiniteElement.uniformMeshNode xL xR N
  have hL : xNode 0 = xL := FiniteElement.uniformMeshNode_zero xL xR N
  have hR : xNode N = xR := FiniteElement.uniformMeshNode_last xL xR hN
  have huNew_cell_int : ∀ j < N,
      IntervalIntegrable (fun x ↦ |uNew x| ^ 2) volume (xNode j) (xNode (j + 1)) := by
    intro j hj
    obtain ⟨P, _, hPeq⟩ := hstep.1 ⟨j, hj⟩
    have hle := uniformMeshNode_le_succ hx N j
    have hcont : ContinuousOn (fun x : ℝ ↦ |P.eval x| ^ 2) (uIcc (xNode j) (xNode (j + 1))) :=
      (by fun_prop : Continuous fun x : ℝ ↦ |P.eval x| ^ 2).continuousOn
    refine (hcont.congr fun x hxu ↦ ?_).intervalIntegrable
    rw [uIcc_of_le hle] at hxu
    rw [hPeq x hxu]
  have hsum_new := sum_intervalIntegral_nodes' xNode N huNew_cell_int
  rw [hL, hR] at hsum_new
  have hsum_old := sum_intervalIntegral_nodes' (fun j ↦ xNode j - a * dt) N
    (fun _ _ ↦ huOld_sq _ _)
  rw [hL, hR] at hsum_old
  have hsq_per : Function.Periodic (fun x ↦ |uOld x| ^ 2) (xR - xL) :=
    huOld_per.comp (fun r : ℝ ↦ |r| ^ 2)
  have hper_int : (∫ x in (xL - a * dt)..(xR - a * dt), |uOld x| ^ 2) =
      ∫ x in xL..xR, |uOld x| ^ 2 := by
    have h1 := hsq_per.intervalIntegral_add_eq (xL - a * dt) xL
    have heq1 : xL - a * dt + (xR - xL) = xR - a * dt := by ring
    have heq2 : xL + (xR - xL) = xR := by ring
    rwa [heq1, heq2] at h1
  calc
    ∫ x in xL..xR, |uNew x| ^ 2
        = ∑ j : Fin N, ∫ x in xNode j.val..xNode (j.val + 1), |uNew x| ^ 2 := hsum_new.symm
    _ ≤ ∑ j : Fin N, ∫ x in (xNode j.val - a * dt)..(xNode (j.val + 1) - a * dt), |uOld x| ^ 2 :=
          Finset.sum_le_sum fun j _ ↦
            csldg1d_cell_l2_le hx j (huOld_int _ _) (huOld_sq _ _) hstep
    _ = ∫ x in (xL - a * dt)..(xR - a * dt), |uOld x| ^ 2 := hsum_old
    _ = ∫ x in xL..xR, |uOld x| ^ 2 := hper_int

/-- The pointwise square `fun x v ↦ |f x v| ^ 2` of a tensor-product DG function of degree at
most `k` belongs to the tensor-product DG space of degree at most `2 * k`. -/
theorem tensorPolyDG_sq {xL xR vMin vMax : ℝ} {Nx Nv k : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : TensorPolyDG xL xR vMin vMax Nx Nv k f) :
    TensorPolyDG xL xR vMin vMax Nx Nv (2 * k) (fun x v ↦ |f x v| ^ 2) := by
  intro j i
  obtain ⟨c, hc⟩ := hf j i
  let cSq : Fin (2 * k + 1) → Fin (2 * k + 1) → ℝ := fun a' b' ↦
    ∑ a₁ : Fin (k + 1), ∑ a₂ : Fin (k + 1), ∑ b₁ : Fin (k + 1), ∑ b₂ : Fin (k + 1),
      if a₁.val + a₂.val = a'.val ∧ b₁.val + b₂.val = b'.val then c a₁ b₁ * c a₂ b₂ else 0
  refine ⟨cSq, fun x hx_m v hv_m ↦ ?_⟩
  dsimp only
  rw [sq_abs, hc x hx_m v hv_m, sq]
  have hprod :
      (∑ a₁ : Fin (k + 1), ∑ b₁ : Fin (k + 1), c a₁ b₁ * x ^ a₁.val * v ^ b₁.val) *
        (∑ a₂ : Fin (k + 1), ∑ b₂ : Fin (k + 1), c a₂ b₂ * x ^ a₂.val * v ^ b₂.val) =
        ∑ a₁ : Fin (k + 1), ∑ a₂ : Fin (k + 1), ∑ b₁ : Fin (k + 1), ∑ b₂ : Fin (k + 1),
          c a₁ b₁ * c a₂ b₂ * x ^ (a₁.val + a₂.val) * v ^ (b₁.val + b₂.val) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
    rw [pow_add, pow_add]; ring
  rw [hprod]
  symm
  have hdist : ∀ a' b' : Fin (2 * k + 1),
      cSq a' b' * x ^ a'.val * v ^ b'.val =
        ∑ a₁ : Fin (k + 1), ∑ a₂ : Fin (k + 1), ∑ b₁ : Fin (k + 1), ∑ b₂ : Fin (k + 1),
          if a₁.val + a₂.val = a'.val ∧ b₁.val + b₂.val = b'.val then
            c a₁ b₁ * c a₂ b₂ * x ^ (a₁.val + a₂.val) * v ^ (b₁.val + b₂.val)
          else 0 := by
    intro a' b'
    dsimp [cSq]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦
      Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
    split_ifs with h
    · rw [h.1, h.2]
    · simp
  simp_rw [hdist]
  have hpull : ∀ (F : Fin (2 * k + 1) → Fin (k + 1) → Fin (k + 1) →
      Fin (k + 1) → Fin (k + 1) → ℝ),
      (∑ t, ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, F t a₁ a₂ b₁ b₂) =
        ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, ∑ t, F t a₁ a₂ b₁ b₂ := fun F ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  calc
    (∑ a' : Fin (2 * k + 1), ∑ b' : Fin (2 * k + 1), ∑ a₁ : Fin (k + 1), ∑ a₂ : Fin (k + 1),
        ∑ b₁ : Fin (k + 1), ∑ b₂ : Fin (k + 1),
          if a₁.val + a₂.val = a'.val ∧ b₁.val + b₂.val = b'.val then
            c a₁ b₁ * c a₂ b₂ * x ^ (a₁.val + a₂.val) * v ^ (b₁.val + b₂.val)
          else 0)
        = ∑ a' : Fin (2 * k + 1), ∑ a₁ : Fin (k + 1), ∑ a₂ : Fin (k + 1),
            ∑ b₁ : Fin (k + 1), ∑ b₂ : Fin (k + 1), ∑ b' : Fin (2 * k + 1),
              if a₁.val + a₂.val = a'.val ∧ b₁.val + b₂.val = b'.val then
                c a₁ b₁ * c a₂ b₂ * x ^ (a₁.val + a₂.val) * v ^ (b₁.val + b₂.val)
              else 0 :=
          Finset.sum_congr rfl fun a' _ ↦ hpull _
    _ = ∑ a₁ : Fin (k + 1), ∑ a₂ : Fin (k + 1), ∑ b₁ : Fin (k + 1), ∑ b₂ : Fin (k + 1),
          ∑ a' : Fin (2 * k + 1), ∑ b' : Fin (2 * k + 1),
            if a₁.val + a₂.val = a'.val ∧ b₁.val + b₂.val = b'.val then
              c a₁ b₁ * c a₂ b₂ * x ^ (a₁.val + a₂.val) * v ^ (b₁.val + b₂.val)
            else 0 := hpull _
    _ = _ := by
          refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦
            Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
          rw [Finset.sum_eq_single (⟨a₁.val + a₂.val, by omega⟩ : Fin (2 * k + 1))]
          · rw [Finset.sum_eq_single (⟨b₁.val + b₂.val, by omega⟩ : Fin (2 * k + 1))]
            · simp
            · intro b' _ hb'
              have hne : b₁.val + b₂.val ≠ b'.val := fun h ↦ hb' (Fin.ext h.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a' _ ha'
            have hne : a₁.val + a₂.val ≠ a'.val := fun h ↦ ha' (Fin.ext h.symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h

/-- Phase-space $L^2(\Omega)$ stability of the directional $x$-advection CSLDG operator
$\mathcal{S}_{\mathbf{f}}^h(\Delta t)$ under spatial periodic boundary conditions:
$\|f_h^*\|_{L^2(\Omega)} \le \|f_h^n\|_{L^2(\Omega)}$. -/
theorem csldgStepX_phaseL2Norm_le {xL xR vMin vMax : ℝ} {Nx Nv k : ℕ}
    (hx : xL ≤ xR) (hv : vMin ≤ vMax) (hNx : 1 ≤ Nx) (hNv : 1 ≤ Nv)
    {t0 dt : ℝ} {fOld fStar : ℝ → ℝ → ℝ}
    (hfOld_dg : TensorPolyDG xL xR vMin vMax Nx Nv k fOld)
    (hfOld_per_x : ∀ v, Function.Periodic (fun x ↦ fOld x v) (xR - xL))
    (hfOld_int : ∀ v a b, IntervalIntegrable (fun x ↦ fOld x v) volume a b)
    (hfOld_sq_int : ∀ v a b, IntervalIntegrable (fun x ↦ |fOld x v| ^ 2) volume a b)
    (hstepX : IsCSLDGStepX xL xR vMin vMax Nx Nv k t0 dt fOld fStar) :
    phaseL2Norm xL xR vMin vMax fStar ≤ phaseL2Norm xL xR vMin vMax fOld := by
  apply phaseL2Norm_le_of_integral_le
  have hfStar_sq := tensorPolyDG_sq hstepX.1
  have hfOld_sq := tensorPolyDG_sq hfOld_dg
  rw [← integral_comm_of_tensorPolyDG hx hv hNx hNv hfStar_sq,
    ← integral_comm_of_tensorPolyDG hx hv hNx hNv hfOld_sq]
  have hdeg_le : 2 * k ≤ 2 * k + 1 := Nat.le_succ (2 * k)
  have hStar_poly : ∀ i : Fin Nv, ∃ P : ℝ[X], P.natDegree ≤ 2 * k + 1 ∧
      ∀ v ∈ Icc (FiniteElement.uniformMeshNode vMin vMax Nv i.val)
        (FiniteElement.uniformMeshNode vMin vMax Nv (i.val + 1)),
        (∫ x in xL..xR, |fStar x v| ^ 2) = P.eval v := fun i ↦ by
    obtain ⟨P, hPdeg, hP⟩ := exists_poly_integral_x_of_tensorPolyDG hx hNx hfStar_sq i
    exact ⟨P, hPdeg.trans hdeg_le, hP⟩
  have hOld_poly : ∀ i : Fin Nv, ∃ P : ℝ[X], P.natDegree ≤ 2 * k + 1 ∧
      ∀ v ∈ Icc (FiniteElement.uniformMeshNode vMin vMax Nv i.val)
        (FiniteElement.uniformMeshNode vMin vMax Nv (i.val + 1)),
        (∫ x in xL..xR, |fOld x v| ^ 2) = P.eval v := fun i ↦ by
    obtain ⟨P, hPdeg, hP⟩ := exists_poly_integral_x_of_tensorPolyDG hx hNx hfOld_sq i
    exact ⟨P, hPdeg.trans hdeg_le, hP⟩
  rw [← sum_cellGauss_eq_integral_of_cellPoly hv hNv hStar_poly,
    ← sum_cellGauss_eq_integral_of_cellPoly hv hNv hOld_poly]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun p _ ↦ ?_
  have hw_nn : 0 ≤ cellGaussWeight vMin vMax Nv k p := by
    rw [cellGaussWeight_apply]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hv) (Nat.cast_nonneg Nv))
      (Quadrature.isPositive_gaussLegendreUnitRule k p).le
  set vip := cellGaussNode vMin vMax Nv k i p
  exact mul_le_mul_of_nonneg_left
    (csldg1d_global_l2_le hx hNx (hfOld_per_x vip) (hfOld_int vip) (hfOld_sq_int vip)
      (hstepX.2 i p))
    hw_nn

/-! ### Part 2: Density and momentum moments of the directional $v$-advection operator -/

/-- Exact electron density preservation of the directional $v$-advection CSLDG operator at every
spatial Gauss–Legendre node $x_{j, q}$ under velocity periodicity. -/
theorem csldgStepV_density_eq_at_gaussNodes {xL xR vMin vMax : ℝ} {Nx Nv k : ℕ}
    (hv : vMin ≤ vMax) (hNv : 1 ≤ Nv) {t0 dt : ℝ} {dphiX : ℝ → ℝ} {fStar fNew : ℝ → ℝ → ℝ}
    (j : Fin Nx) (q : Fin (k + 1))
    (hfStar_per_v : Function.Periodic (fun v ↦ fStar (cellGaussNode xL xR Nx k j q) v)
      (vMax - vMin))
    (hfStar_int_v : ∀ a b, IntervalIntegrable
      (fun v ↦ fStar (cellGaussNode xL xR Nx k j q) v) volume a b)
    (hstepV : IsCSLDGStepV xL xR vMin vMax Nx Nv k t0 dt dphiX fStar fNew) :
    vpDensitySlice fNew vMin vMax (cellGaussNode xL xR Nx k j q) =
      vpDensitySlice fStar vMin vMax (cellGaussNode xL xR Nx k j q) := by
  set xjq := cellGaussNode xL xR Nx k j q
  set vNode := FiniteElement.uniformMeshNode vMin vMax Nv
  have h1d := hstepV.2 j q
  have hL : vNode 0 = vMin := FiniteElement.uniformMeshNode_zero vMin vMax Nv
  have hR : vNode Nv = vMax := FiniteElement.uniformMeshNode_last vMin vMax hNv
  have hfNew_int : ∀ i < Nv,
      IntervalIntegrable (fun v ↦ fNew xjq v) volume (vNode i) (vNode (i + 1)) := by
    intro i hi
    obtain ⟨P, _, hPeq⟩ := h1d.1 ⟨i, hi⟩
    have hle := uniformMeshNode_le_succ hv Nv i
    refine (P.continuous.continuousOn.congr fun v hvu ↦ ?_).intervalIntegrable
    rw [uIcc_of_le hle] at hvu
    exact hPeq v hvu
  have hsum_new := sum_intervalIntegral_nodes' vNode Nv hfNew_int
  rw [hL, hR] at hsum_new
  have hsum_star := sum_intervalIntegral_nodes'
    (fun i ↦ vNode i + dphiX xjq * (t0 - (t0 + dt))) Nv (fun _ _ ↦ hfStar_int_v _ _)
  rw [hL, hR] at hsum_star
  rw [vpDensitySlice_apply, vpDensitySlice_apply, ← hsum_new]
  have hcongr : ∑ i : Fin Nv, ∫ v in vNode i.val..vNode (i.val + 1), fNew xjq v =
      ∑ i : Fin Nv, ∫ v in (vNode i.val + dphiX xjq * (t0 - (t0 + dt)))..
        (vNode (i.val + 1) + dphiX xjq * (t0 - (t0 + dt))), fStar xjq v :=
    Finset.sum_congr rfl fun i _ ↦ csldg1d_local_mass_conservation h1d i
  rw [hcongr, hsum_star]
  have hper := hfStar_per_v.intervalIntegral_add_eq (vMin + dphiX xjq * (t0 - (t0 + dt))) vMin
  have h1 : vMin + dphiX xjq * (t0 - (t0 + dt)) + (vMax - vMin) =
      vMax + dphiX xjq * (t0 - (t0 + dt)) := by ring
  have h2 : vMin + (vMax - vMin) = vMax := by ring
  rwa [h1, h2] at hper

/-- Pointwise electron density preservation across `[xL, xR]` for the directional $v$-advection
CSLDG operator: $\rho^{n+1}(x) = \rho^*(x)$ for every $x \in [x_L, x_R]$. -/
theorem csldgStepV_density_eq {xL xR vMin vMax : ℝ} {Nx Nv k : ℕ}
    (hx : xL < xR) (hv : vMin ≤ vMax) (hNx : 1 ≤ Nx) (hNv : 1 ≤ Nv)
    {t0 dt : ℝ} {dphiX : ℝ → ℝ} {fStar fNew : ℝ → ℝ → ℝ}
    (hfStar_dg : TensorPolyDG xL xR vMin vMax Nx Nv k fStar)
    (hfStar_per_v : ∀ x, Function.Periodic (fun v ↦ fStar x v) (vMax - vMin))
    (hfStar_int_v : ∀ x a b, IntervalIntegrable (fun v ↦ fStar x v) volume a b)
    (hstepV : IsCSLDGStepV xL xR vMin vMax Nx Nv k t0 dt dphiX fStar fNew) :
    ∀ x ∈ Icc xL xR, vpDensitySlice fNew vMin vMax x = vpDensitySlice fStar vMin vMax x := by
  intro x hx_mem
  obtain ⟨j, hj⟩ := exists_cell_mem_uniformMeshNode hNx hx_mem
  obtain ⟨P, hPdeg, hPeq⟩ := exists_poly_integral_v_of_tensorPolyDG hv hNv hstepV.1 j
  obtain ⟨Q, hQdeg, hQeq⟩ := exists_poly_integral_v_of_tensorPolyDG hv hNv hfStar_dg j
  set R : ℝ[X] := P - Q
  have hRdeg : R.natDegree ≤ k :=
    (Polynomial.natDegree_sub_le P Q).trans (max_le hPdeg hQdeg)
  have hR_zero_nodes : ∀ q : Fin (k + 1), R.eval (cellGaussNode xL xR Nx k j q) = 0 := by
    intro q
    have hq_mem := cellGaussNode_mem_cell hx.le Nx k j q
    rw [Polynomial.eval_sub, ← hPeq _ hq_mem, ← hQeq _ hq_mem]
    have heq := csldgStepV_density_eq_at_gaussNodes hv hNv j q
      (hfStar_per_v _) (hfStar_int_v _) hstepV
    simp only [vpDensitySlice_apply] at heq
    rw [heq, sub_self]
  have hR_zero : R = 0 := by
    by_contra hRne
    have hinj : Function.Injective (cellGaussNode xL xR Nx k j) := by
      intro q₁ q₂ hq
      have hdx_pos : 0 < (xR - xL) / (Nx : ℝ) :=
        div_pos (sub_pos.mpr hx) (Nat.cast_pos.mpr (by omega))
      simp only [cellGaussNode_apply] at hq
      have hmul : ((xR - xL) / (Nx : ℝ)) * Quadrature.gaussLegendreUnitNodes k q₁ =
          ((xR - xL) / (Nx : ℝ)) * Quadrature.gaussLegendreUnitNodes k q₂ := by linarith
      exact Quadrature.injective_gaussLegendreUnitNodes k (mul_left_cancel₀ hdx_pos.ne' hmul)
    have hsub : Finset.univ.image (cellGaussNode xL xR Nx k j) ⊆ R.roots.toFinset := by
      intro y hy
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hy
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hRne).mpr (hR_zero_nodes q))
    have hcard_ge : k + 1 ≤ R.roots.toFinset.card := by
      calc
        k + 1 = (Finset.univ.image (cellGaussNode xL xR Nx k j)).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        _ ≤ R.roots.toFinset.card := Finset.card_le_card hsub
    have hcard_le : R.roots.toFinset.card ≤ k :=
      (Multiset.toFinset_card_le R.roots).trans ((Polynomial.card_roots' R).trans hRdeg)
    omega
  rw [vpDensitySlice_apply, vpDensitySlice_apply, hPeq x hj, hQeq x hj, sub_eq_zero.mp hR_zero]

/-- Exact momentum-moment identity for the directional $v$-advection CSLDG operator at every
spatial Gauss–Legendre node $x_{j, q}$ ($1 \le k$), retaining the explicit velocity-boundary
flux term arising from shifting the non-periodic factor $v$ against a
$(v_{\max} - v_{\min})$-periodic distribution $f^*$. -/
theorem csldgStepV_momentum_identity_with_boundary {xL xR vMin vMax : ℝ} {Nx Nv k : ℕ}
    (hk : 1 ≤ k) (hv : vMin ≤ vMax) (hNv : 1 ≤ Nv) {t0 dt : ℝ} {dphiX : ℝ → ℝ}
    {fStar fNew : ℝ → ℝ → ℝ} (j : Fin Nx) (q : Fin (k + 1))
    (hfStar_per_v : Function.Periodic (fun v ↦ fStar (cellGaussNode xL xR Nx k j q) v)
      (vMax - vMin))
    (hfStar_int_v : ∀ a b, IntervalIntegrable
      (fun v ↦ fStar (cellGaussNode xL xR Nx k j q) v) volume a b)
    (hstepV : IsCSLDGStepV xL xR vMin vMax Nx Nv k t0 dt dphiX fStar fNew) :
    let xjq := cellGaussNode xL xR Nx k j q
    let a := dt * dphiX xjq
    vpMomentumSlice fNew vMin vMax xjq =
      vpMomentumSlice fStar vMin vMax xjq + a * vpDensitySlice fStar vMin vMax xjq -
        (vMax - vMin) * ∫ v in (vMax - a)..vMax, fStar xjq v := by
  intro xjq a
  set c := dphiX xjq
  set vNode := FiniteElement.uniformMeshNode vMin vMax Nv
  have h1d := hstepV.2 j q
  have hL : vNode 0 = vMin := FiniteElement.uniformMeshNode_zero vMin vMax Nv
  have hR : vNode Nv = vMax := FiniteElement.uniformMeshNode_last vMin vMax hNv
  have hXdeg : (Polynomial.X : ℝ[X]).natDegree ≤ k := by
    simpa only [Polynomial.natDegree_X] using hk
  have hfStar_vf_int : ∀ p r, IntervalIntegrable (fun v ↦ v * fStar xjq v) volume p r := by
    intro p r
    have h1 := (hfStar_int_v p r).mul_continuousOn continuous_id.continuousOn
    simpa only [id_eq, mul_comm] using h1
  have hcell : ∀ i : Fin Nv,
      (∫ v in vNode i.val..vNode (i.val + 1), v * fNew xjq v) =
        (∫ v in (vNode i.val - a)..(vNode (i.val + 1) - a), v * fStar xjq v) +
        a * (∫ v in (vNode i.val - a)..(vNode (i.val + 1) - a), fStar xjq v) := by
    intro i
    have hweak := h1d.2 i (fun v ↦ (Polynomial.X : ℝ[X]).eval v)
      (piecewisePolyDG_of_poly vMin vMax Nv k hXdeg)
      (fun v t ↦ (Polynomial.X : ℝ[X]).eval (v + c * (t0 + dt - t)))
      (isAdjointCharTest_poly_shift c t0 dt Polynomial.X) (fun _ ↦ rfl)
    dsimp only at hweak
    simp only [Polynomial.eval_X] at hweak
    have heq_l : vNode i.val + c * (t0 - (t0 + dt)) = vNode i.val - a := by dsimp [a, c]; ring
    have heq_r : vNode (i.val + 1) + c * (t0 - (t0 + dt)) = vNode (i.val + 1) - a := by
      dsimp [a, c]; ring
    rw [heq_l, heq_r] at hweak
    have hlhs : (∫ v in vNode i.val..vNode (i.val + 1), v * fNew xjq v) =
        ∫ v in vNode i.val..vNode (i.val + 1), fNew xjq v * v := by simp_rw [mul_comm]
    rw [hlhs, hweak]
    have hfun : (fun v : ℝ ↦ fStar xjq v * (v + c * (t0 + dt - t0))) =
        fun v ↦ v * fStar xjq v + a * fStar xjq v := by ext v; dsimp [a, c]; ring
    rw [hfun, intervalIntegral.integral_add (hfStar_vf_int _ _) ((hfStar_int_v _ _).const_mul a),
      intervalIntegral.integral_const_mul]
  have hfNew_v_int : ∀ i < Nv,
      IntervalIntegrable (fun v ↦ v * fNew xjq v) volume (vNode i) (vNode (i + 1)) := by
    intro i hi
    obtain ⟨P, _, hPeq⟩ := h1d.1 ⟨i, hi⟩
    have hle := uniformMeshNode_le_succ hv Nv i
    have hcont : ContinuousOn (fun v : ℝ ↦ v * P.eval v) (uIcc (vNode i) (vNode (i + 1))) :=
      (by fun_prop : Continuous fun v : ℝ ↦ v * P.eval v).continuousOn
    refine (hcont.congr fun v hvu ↦ ?_).intervalIntegrable
    rw [uIcc_of_le hle] at hvu
    congr 1
    exact hPeq v hvu
  have hsum_new := sum_intervalIntegral_nodes' vNode Nv hfNew_v_int
  rw [hL, hR] at hsum_new
  have hsum_vf := sum_intervalIntegral_nodes' (fun i ↦ vNode i - a) Nv (fun _ _ ↦ hfStar_vf_int _ _)
  rw [hL, hR] at hsum_vf
  have hsum_f := sum_intervalIntegral_nodes' (fun i ↦ vNode i - a) Nv (fun _ _ ↦ hfStar_int_v _ _)
  rw [hL, hR] at hsum_f
  have hsum_total : vpMomentumSlice fNew vMin vMax xjq =
      (∫ v in (vMin - a)..(vMax - a), v * fStar xjq v) +
        a * (∫ v in (vMin - a)..(vMax - a), fStar xjq v) := by
    rw [vpMomentumSlice_apply, ← hsum_new]
    calc
      ∑ i : Fin Nv, ∫ v in vNode i.val..vNode (i.val + 1), v * fNew xjq v
          = ∑ i : Fin Nv,
              ((∫ v in (vNode i.val - a)..(vNode (i.val + 1) - a), v * fStar xjq v) +
                a * (∫ v in (vNode i.val - a)..(vNode (i.val + 1) - a), fStar xjq v)) :=
            Finset.sum_congr rfl fun i _ ↦ hcell i
      _ = (∑ i : Fin Nv, ∫ v in (vNode i.val - a)..(vNode (i.val + 1) - a), v * fStar xjq v) +
            a * (∑ i : Fin Nv, ∫ v in (vNode i.val - a)..(vNode (i.val + 1) - a), fStar xjq v) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := by rw [hsum_vf, hsum_f]
  have hper_f : (∫ v in (vMin - a)..(vMax - a), fStar xjq v) =
      vpDensitySlice fStar vMin vMax xjq := by
    rw [vpDensitySlice_apply]
    have h1 := hfStar_per_v.intervalIntegral_add_eq (vMin - a) vMin
    have heq1 : vMin - a + (vMax - vMin) = vMax - a := by ring
    have heq2 : vMin + (vMax - vMin) = vMax := by ring
    rwa [heq1, heq2] at h1
  have hshift_vf : (∫ v in (vMin - a)..(vMax - a), v * fStar xjq v) =
      vpMomentumSlice fStar vMin vMax xjq -
        (vMax - vMin) * ∫ v in (vMax - a)..vMax, fStar xjq v := by
    set L := vMax - vMin
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (hfStar_vf_int (vMin - a) vMin) (hfStar_vf_int vMin (vMax - a))).symm
    have htr := intervalIntegral.integral_comp_sub_right
      (fun v : ℝ ↦ v * fStar xjq v) L (a := vMax - a) (b := vMax)
    have hsub1 : vMax - a - L = vMin - a := by dsimp [L]; ring
    have hsub2 : vMax - L = vMin := by dsimp [L]; ring
    rw [hsub1, hsub2] at htr
    have hper_sub : ∀ u : ℝ, fStar xjq (u - L) = fStar xjq u := fun u ↦ by
      have h := hfStar_per_v (u - L)
      dsimp only at h
      rw [sub_add_cancel] at h
      exact h.symm
    have hpiece : (∫ v in (vMin - a)..vMin, v * fStar xjq v) =
        (∫ u in (vMax - a)..vMax, u * fStar xjq u) - L * ∫ u in (vMax - a)..vMax, fStar xjq u := by
      rw [← htr]
      have hfun : (fun u : ℝ ↦ (u - L) * fStar xjq (u - L)) =
          fun u ↦ u * fStar xjq u - L * fStar xjq u := by ext u; rw [hper_sub u]; ring
      rw [hfun, intervalIntegral.integral_sub (hfStar_vf_int _ _) ((hfStar_int_v _ _).const_mul L),
        intervalIntegral.integral_const_mul]
    have hsplit2 : (∫ v in vMin..(vMax - a), v * fStar xjq v) +
        (∫ u in (vMax - a)..vMax, u * fStar xjq u) = vpMomentumSlice fStar vMin vMax xjq := by
      rw [vpMomentumSlice_apply]
      exact intervalIntegral.integral_add_adjacent_intervals (hfStar_vf_int _ _)
        (hfStar_vf_int _ _)
    linarith
  rw [hsum_total, hper_f, hshift_vf]
  ring

/-- Momentum update identity for the directional $v$-advection CSLDG operator when the velocity
boundary flux integral vanishes at spatial Gauss–Legendre node $x_{j, q}$. -/
theorem csldgStepV_momentum_eq_of_boundary_vanish {xL xR vMin vMax : ℝ} {Nx Nv k : ℕ}
    (hk : 1 ≤ k) (hv : vMin ≤ vMax) (hNv : 1 ≤ Nv) {t0 dt : ℝ} {dphiX : ℝ → ℝ}
    {fStar fNew : ℝ → ℝ → ℝ} (j : Fin Nx) (q : Fin (k + 1))
    (hfStar_per_v : Function.Periodic (fun v ↦ fStar (cellGaussNode xL xR Nx k j q) v)
      (vMax - vMin))
    (hfStar_int_v : ∀ a b, IntervalIntegrable
      (fun v ↦ fStar (cellGaussNode xL xR Nx k j q) v) volume a b)
    (hstepV : IsCSLDGStepV xL xR vMin vMax Nx Nv k t0 dt dphiX fStar fNew)
    (hbdy : ∫ v in (vMax - dt * dphiX (cellGaussNode xL xR Nx k j q))..vMax,
      fStar (cellGaussNode xL xR Nx k j q) v = 0) :
    let xjq := cellGaussNode xL xR Nx k j q
    vpMomentumSlice fNew vMin vMax xjq =
      vpMomentumSlice fStar vMin vMax xjq +
        dt * dphiX xjq * vpDensitySlice fStar vMin vMax xjq := by
  intro xjq
  have h := csldgStepV_momentum_identity_with_boundary hk hv hNv j q hfStar_per_v hfStar_int_v
    hstepV
  dsimp only at h
  rw [hbdy, mul_zero, sub_zero] at h
  exact h

/-- Difference-quotient form of the momentum update at spatial Gauss–Legendre node $x_{j, q}$
when $\Delta t \ne 0$ and the velocity-boundary flux integral vanishes. -/
theorem csldgStepV_momentum_quotient_eq_zero {xL xR vMin vMax : ℝ} {Nx Nv k : ℕ}
    (hk : 1 ≤ k) (hv : vMin ≤ vMax) (hNv : 1 ≤ Nv) {t0 dt : ℝ} (hdt : dt ≠ 0) {dphiX : ℝ → ℝ}
    {fStar fNew : ℝ → ℝ → ℝ} (j : Fin Nx) (q : Fin (k + 1))
    (hfStar_per_v : Function.Periodic (fun v ↦ fStar (cellGaussNode xL xR Nx k j q) v)
      (vMax - vMin))
    (hfStar_int_v : ∀ a b, IntervalIntegrable
      (fun v ↦ fStar (cellGaussNode xL xR Nx k j q) v) volume a b)
    (hstepV : IsCSLDGStepV xL xR vMin vMax Nx Nv k t0 dt dphiX fStar fNew)
    (hbdy : ∫ v in (vMax - dt * dphiX (cellGaussNode xL xR Nx k j q))..vMax,
      fStar (cellGaussNode xL xR Nx k j q) v = 0) :
    let xjq := cellGaussNode xL xR Nx k j q
    (vpMomentumSlice fNew vMin vMax xjq - vpMomentumSlice fStar vMin vMax xjq) / dt -
      vpDensitySlice fStar vMin vMax xjq * dphiX xjq = 0 := by
  intro xjq
  have h := csldgStepV_momentum_eq_of_boundary_vanish hk hv hNv j q hfStar_per_v hfStar_int_v
    hstepV hbdy
  dsimp only at h
  rw [h]
  field_simp [hdt]
  ring

/-! ### Part 3: Nonlinear and linearized $H_{\mathbf{E}}$ systems and spatial Fourier transform -/

/-- Polytropic momentum-flux closure $S(x) = \rho(x) u(x)^2 + \rho(x)^\gamma$. -/
def polytropicMomentumFlux (gamma : ℝ) (rho u : ℝ → ℝ) (x : ℝ) : ℝ :=
  rho x * u x ^ 2 + (rho x) ^ gamma

theorem polytropicMomentumFlux_def (gamma : ℝ) (rho u : ℝ → ℝ) :
    polytropicMomentumFlux gamma rho u = fun x ↦ rho x * u x ^ 2 + (rho x) ^ gamma := by
  rfl

@[simp, grind =]
theorem polytropicMomentumFlux_apply (gamma : ℝ) (rho u : ℝ → ℝ) (x : ℝ) :
    polytropicMomentumFlux gamma rho u x = rho x * u x ^ 2 + (rho x) ^ gamma := by
  rfl

/-- At zero bulk velocity ($u = 0$), the derivative of the polytropic momentum flux
$r \mapsto r \cdot 0^2 + r^\gamma$ at the steady-state density $r = 1$ equals $\gamma$. -/
theorem hasDerivAt_polytropicMomentumFlux_at_steady (gamma : ℝ) :
    HasDerivAt (fun r : ℝ ↦ r * (0 : ℝ) ^ 2 + r ^ gamma) gamma 1 := by
  have hr : HasDerivAt (fun r : ℝ ↦ r ^ gamma) (gamma * (1 : ℝ) ^ (gamma - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  simpa using hr

/-- Nonlinear semi-discrete $H_{\mathbf{E}}$ system coupling density preservation, momentum update,
and the second-order backward-difference reformulated Poisson equation with momentum flux $S^n$. -/
def IsNonlinearSemiDiscreteHE (lam dt : ℝ)
    (rhoNew rhoStar JNew JStar SPrev phiNew phiN phiPrev : ℝ → ℝ) : Prop :=
  (∀ x, rhoNew x - rhoStar x = 0) ∧
  (∀ x, (JNew x - JStar x) / dt - rhoStar x * deriv phiNew x = 0) ∧
  (∀ x, lam ^ 2 * ((deriv (deriv phiNew) x - 2 * deriv (deriv phiN) x +
      deriv (deriv phiPrev) x) / dt ^ 2) +
      deriv (fun y ↦ rhoStar y * deriv phiNew y) x = deriv (deriv SPrev) x)

theorem isNonlinearSemiDiscreteHE_def (lam dt : ℝ)
    (rhoNew rhoStar JNew JStar SPrev phiNew phiN phiPrev : ℝ → ℝ) :
    IsNonlinearSemiDiscreteHE lam dt rhoNew rhoStar JNew JStar SPrev phiNew phiN phiPrev =
      ((∀ x, rhoNew x - rhoStar x = 0) ∧
        (∀ x, (JNew x - JStar x) / dt - rhoStar x * deriv phiNew x = 0) ∧
        (∀ x, lam ^ 2 * ((deriv (deriv phiNew) x - 2 * deriv (deriv phiN) x +
            deriv (deriv phiPrev) x) / dt ^ 2) +
            deriv (fun y ↦ rhoStar y * deriv phiNew y) x = deriv (deriv SPrev) x)) := by
  rfl

@[simp, grind =]
theorem isNonlinearSemiDiscreteHE_iff (lam dt : ℝ)
    (rhoNew rhoStar JNew JStar SPrev phiNew phiN phiPrev : ℝ → ℝ) :
    IsNonlinearSemiDiscreteHE lam dt rhoNew rhoStar JNew JStar SPrev phiNew phiN phiPrev ↔
      (∀ x, rhoNew x - rhoStar x = 0) ∧
      (∀ x, (JNew x - JStar x) / dt - rhoStar x * deriv phiNew x = 0) ∧
      (∀ x, lam ^ 2 * ((deriv (deriv phiNew) x - 2 * deriv (deriv phiN) x +
          deriv (deriv phiPrev) x) / dt ^ 2) +
          deriv (fun y ↦ rhoStar y * deriv phiNew y) x = deriv (deriv SPrev) x) := by
  rfl

/-- Linearized semi-discrete $H_{\mathbf{E}}$ system about $(\rho = 1, \mathcal{J} = 0,
\partial_x \phi = 0)$ with pressure linearization coefficient $\gamma \in \mathbb{R}$. -/
def IsLinearizedSemiDiscreteHE (lam dt gamma : ℝ)
    (rhoNew rhoStar JNew JStar phiNew phiN phiPrev : ℝ → ℝ) : Prop :=
  (∀ x, rhoNew x - rhoStar x = 0) ∧
  (∀ x, (JNew x - JStar x) / dt - deriv phiNew x = 0) ∧
  (∀ x, lam ^ 2 * ((deriv (deriv phiNew) x - 2 * deriv (deriv phiN) x +
      deriv (deriv phiPrev) x) / dt ^ 2) +
      deriv (deriv phiNew) x = gamma * deriv (deriv rhoStar) x)

theorem isLinearizedSemiDiscreteHE_def (lam dt gamma : ℝ)
    (rhoNew rhoStar JNew JStar phiNew phiN phiPrev : ℝ → ℝ) :
    IsLinearizedSemiDiscreteHE lam dt gamma rhoNew rhoStar JNew JStar phiNew phiN phiPrev =
      ((∀ x, rhoNew x - rhoStar x = 0) ∧
        (∀ x, (JNew x - JStar x) / dt - deriv phiNew x = 0) ∧
        (∀ x, lam ^ 2 * ((deriv (deriv phiNew) x - 2 * deriv (deriv phiN) x +
            deriv (deriv phiPrev) x) / dt ^ 2) +
            deriv (deriv phiNew) x = gamma * deriv (deriv rhoStar) x)) := by
  rfl

@[simp, grind =]
theorem isLinearizedSemiDiscreteHE_iff (lam dt gamma : ℝ)
    (rhoNew rhoStar JNew JStar phiNew phiN phiPrev : ℝ → ℝ) :
    IsLinearizedSemiDiscreteHE lam dt gamma rhoNew rhoStar JNew JStar phiNew phiN phiPrev ↔
      (∀ x, rhoNew x - rhoStar x = 0) ∧
      (∀ x, (JNew x - JStar x) / dt - deriv phiNew x = 0) ∧
      (∀ x, lam ^ 2 * ((deriv (deriv phiNew) x - 2 * deriv (deriv phiN) x +
          deriv (deriv phiPrev) x) / dt ^ 2) +
          deriv (deriv phiNew) x = gamma * deriv (deriv rhoStar) x) := by
  rfl

/-- Spatial Fourier differentiation identity on `AddCircle L`: for any `L`-periodic $C^1$
function $g : \mathbb{R} \to \mathbb{C}$, the $m$-th Fourier coefficient of $g'$ equals
$(2 \pi i m / L) \hat{g}_m$. -/
theorem fourierCoeff_periodic_deriv {L : ℝ} [Fact (0 < L)] {g : ℝ → ℂ}
    (hg_cd : ContDiff ℝ (1 : ℕ) g) (hg_per : Function.Periodic g L) (m : ℤ) :
    fourierCoeff (hg_per.deriv.lift) m =
      (2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) * fourierCoeff (hg_per.lift) m := by
  rw [fourierCoeff_eq_intervalIntegral _ m 0, fourierCoeff_eq_intervalIntegral _ m 0, zero_add]
  simp_rw [Function.Periodic.lift_coe, smul_eq_mul, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_one]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := L)
    (u := fun x : ℝ ↦ fourier (T := L) (-m) x)
    (u' := fun x : ℝ ↦ (-2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) *
      fourier (T := L) (-m) x)
    (v := g) (v' := deriv g)
    (fun x _ ↦ hasDerivAt_fourier_neg L m x)
    (fun x _ ↦ (hg_cd.differentiable (by decide) x).hasDerivAt)
    ((continuous_const.mul ((map_continuous (fourier (T := L) (-m))).comp
      (AddCircle.continuous_mk' _))).intervalIntegrable _ _)
    ((hg_cd.continuous_deriv le_rfl).intervalIntegrable _ _)
  have hL0 : ((L : ℝ) : AddCircle L) = ((0 : ℝ) : AddCircle L) := by simp
  have hgL : g L = g 0 := by simpa using hg_per 0
  rw [hL0, hgL, sub_self, zero_sub] at hibp
  rw [hibp]
  have hmul : (∫ x in (0 : ℝ)..L,
      (-2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) * fourier (T := L) (-m) x * g x) =
      (-2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) *
        ∫ x in (0 : ℝ)..L, fourier (T := L) (-m) x * g x := by
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul _ _
  rw [hmul]
  ring

/-- Second-derivative Fourier identity on `AddCircle L`: for any `L`-periodic $C^2$ function
$g : \mathbb{R} \to \mathbb{C}$, the $m$-th Fourier coefficient of $g''$ equals
$-(2 \pi m / L)^2 \hat{g}_m$. -/
theorem fourierCoeff_periodic_deriv_two {L : ℝ} [Fact (0 < L)] {g : ℝ → ℂ}
    (hg_cd : ContDiff ℝ (2 : ℕ) g) (hg_per : Function.Periodic g L) (m : ℤ) :
    fourierCoeff (hg_per.deriv.deriv.lift) m =
      -((2 * Real.pi * (m : ℂ) / (L : ℂ)) ^ 2) * fourierCoeff (hg_per.lift) m := by
  have hg1 : ContDiff ℝ (1 : ℕ) g := hg_cd.of_le (by decide)
  have hdg1 : ContDiff ℝ (1 : ℕ) (deriv g) := contDiff_one_deriv_of_two hg_cd
  rw [fourierCoeff_periodic_deriv hdg1 hg_per.deriv m, fourierCoeff_periodic_deriv hg1 hg_per m,
    ← mul_assoc]
  congr 1
  calc
    (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (L : ℂ)) *
        (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (L : ℂ))
        = Complex.I ^ 2 * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) ^ 2 := by ring
    _ = -((2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) ^ 2) := by rw [Complex.I_sq]; ring

/-! ### Fourier-mode matrix form, inversion, characteristic polynomial, and eigenvalues -/

/-- Left-hand-side $4 \times 4$ matrix $B(\lambda, \Delta t, k)$ in the Fourier-space update
$B \hat{U}^{n+1} = A \hat{U}^*$. -/
def vonNeumannMatrixB (lam dt k : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j : Fin 4 ↦ match i.val, j.val with
    | 0, 0 => 1 | 1, 1 => 1 | 1, 2 => -Complex.I * (k : ℂ) * (dt : ℂ)
    | 2, 2 => 1 | 2, 3 => -(dt : ℂ) | 3, 2 => (dt : ℂ) | 3, 3 => (lam : ℂ) ^ 2 | _, _ => 0

theorem vonNeumannMatrixB_def (lam dt k : ℝ) :
    vonNeumannMatrixB lam dt k = Matrix.of fun i j : Fin 4 ↦ match i.val, j.val with
      | 0, 0 => 1 | 1, 1 => 1 | 1, 2 => -Complex.I * (k : ℂ) * (dt : ℂ)
      | 2, 2 => 1 | 2, 3 => -(dt : ℂ) | 3, 2 => (dt : ℂ) | 3, 3 => (lam : ℂ) ^ 2 | _, _ => 0 := by
  rfl

@[simp, grind =]
theorem vonNeumannMatrixB_apply (lam dt k : ℝ) (i j : Fin 4) :
    vonNeumannMatrixB lam dt k i j = match i.val, j.val with
      | 0, 0 => 1 | 1, 1 => 1 | 1, 2 => -Complex.I * (k : ℂ) * (dt : ℂ)
      | 2, 2 => 1 | 2, 3 => -(dt : ℂ) | 3, 2 => (dt : ℂ) | 3, 3 => (lam : ℂ) ^ 2 | _, _ => 0 := by
  rfl

/-- Right-hand-side $4 \times 4$ matrix $A(\lambda, \Delta t, \gamma)$ in the Fourier-space
update $B \hat{U}^{n+1} = A \hat{U}^*$. -/
def vonNeumannMatrixA (lam dt gamma : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j : Fin 4 ↦ match i.val, j.val with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1
    | 3, 0 => (gamma : ℂ) * (dt : ℂ) | 3, 3 => (lam : ℂ) ^ 2 | _, _ => 0

theorem vonNeumannMatrixA_def (lam dt gamma : ℝ) :
    vonNeumannMatrixA lam dt gamma = Matrix.of fun i j : Fin 4 ↦ match i.val, j.val with
      | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1
      | 3, 0 => (gamma : ℂ) * (dt : ℂ) | 3, 3 => (lam : ℂ) ^ 2 | _, _ => 0 := by
  rfl

@[simp, grind =]
theorem vonNeumannMatrixA_apply (lam dt gamma : ℝ) (i j : Fin 4) :
    vonNeumannMatrixA lam dt gamma i j = match i.val, j.val with
      | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1
      | 3, 0 => (gamma : ℂ) * (dt : ℂ) | 3, 3 => (lam : ℂ) ^ 2 | _, _ => 0 := by
  rfl

private lemma deriv_ofReal_comp_eq {f : ℝ → ℝ} (hf : ContDiff ℝ (1 : ℕ) f) :
    deriv (Complex.ofReal ∘ f) = Complex.ofReal ∘ deriv f :=
  funext fun x ↦ ((hf.differentiable (by decide) x).hasDerivAt.ofReal_comp).deriv

private lemma deriv_two_ofReal_comp_eq {f : ℝ → ℝ} (hf : ContDiff ℝ (2 : ℕ) f) :
    deriv (deriv (Complex.ofReal ∘ f)) = Complex.ofReal ∘ deriv (deriv f) := by
  rw [deriv_ofReal_comp_eq (hf.of_le (by decide)),
    deriv_ofReal_comp_eq (contDiff_one_deriv_of_two hf)]

private lemma fourierCoeff_ofReal_eq_zero {L : ℝ} [Fact (0 < L)] {g : ℝ → ℂ}
    (hg_per : Function.Periodic g L) (hzero : ∀ x, g x = 0) (m : ℤ) :
    fourierCoeff (hg_per.lift) m = 0 := by
  rw [fourierCoeff_eq_intervalIntegral _ m 0, zero_add]
  have hfun : ∀ x : ℝ, fourier (T := L) (-m) x • hg_per.lift x = 0 := fun x ↦ by
    rw [Function.Periodic.lift_coe, hzero x, smul_zero]
  simp_rw [hfun]
  simp

private lemma fourierCoeff_periodic_add {L : ℝ} [Fact (0 < L)] {f g : ℝ → ℂ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_per : Function.Periodic f L) (hg_per : Function.Periodic g L) (m : ℤ) :
    fourierCoeff ((hf_per.add hg_per).lift) m =
      fourierCoeff (hf_per.lift) m + fourierCoeff (hg_per.lift) m := by
  rw [fourierCoeff_eq_intervalIntegral _ m 0, fourierCoeff_eq_intervalIntegral _ m 0,
    fourierCoeff_eq_intervalIntegral _ m 0, zero_add]
  simp_rw [Function.Periodic.lift_coe, Pi.add_apply, smul_add]
  have hfc : Continuous fun x : ℝ ↦ fourier (T := L) (-m) x • f x :=
    ((map_continuous (fourier (T := L) (-m))).comp (AddCircle.continuous_mk' _)).smul hf_cont
  have hgc : Continuous fun x : ℝ ↦ fourier (T := L) (-m) x • g x :=
    ((map_continuous (fourier (T := L) (-m))).comp (AddCircle.continuous_mk' _)).smul hg_cont
  rw [intervalIntegral.integral_add (hfc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _),
    smul_add]

private lemma fourierCoeff_periodic_sub {L : ℝ} [Fact (0 < L)] {f g : ℝ → ℂ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_per : Function.Periodic f L) (hg_per : Function.Periodic g L) (m : ℤ) :
    fourierCoeff ((hf_per.sub hg_per).lift) m =
      fourierCoeff (hf_per.lift) m - fourierCoeff (hg_per.lift) m := by
  rw [fourierCoeff_eq_intervalIntegral _ m 0, fourierCoeff_eq_intervalIntegral _ m 0,
    fourierCoeff_eq_intervalIntegral _ m 0, zero_add]
  simp_rw [Function.Periodic.lift_coe, Pi.sub_apply, smul_sub]
  have hfc : Continuous fun x : ℝ ↦ fourier (T := L) (-m) x • f x :=
    ((map_continuous (fourier (T := L) (-m))).comp (AddCircle.continuous_mk' _)).smul hf_cont
  have hgc : Continuous fun x : ℝ ↦ fourier (T := L) (-m) x • g x :=
    ((map_continuous (fourier (T := L) (-m))).comp (AddCircle.continuous_mk' _)).smul hg_cont
  rw [intervalIntegral.integral_sub (hfc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _),
    smul_sub]

private lemma fourierCoeff_periodic_const_mul {L : ℝ} [Fact (0 < L)] {f : ℝ → ℂ}
    (c : ℂ) (hf_per : Function.Periodic f L) (m : ℤ) :
    fourierCoeff ((hf_per.comp (fun z ↦ c * z)).lift) m = c * fourierCoeff (hf_per.lift) m := by
  rw [fourierCoeff_eq_intervalIntegral _ m 0, fourierCoeff_eq_intervalIntegral _ m 0, zero_add]
  simp_rw [Function.Periodic.lift_coe, Function.comp_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_one]
  have hfun : (fun x : ℝ ↦ fourier (T := L) (-m) (x : AddCircle L) * (c * f x)) =
      fun x : ℝ ↦ c * (fourier (T := L) (-m) (x : AddCircle L) * f x) := by ext x; ring
  rw [hfun, intervalIntegral.integral_const_mul]
  ring

/-- Spatial Fourier transformation of the linearized semi-discrete $H_{\mathbf{E}}$ system:
for any smooth $L$-periodic solution and any nonzero integer mode $m \ne 0$ with wavenumber
$k = 2 \pi m / L$, the Fourier-coefficient vector satisfies
$B(\lambda, \Delta t, k) \hat{U}^{n+1} = A(\lambda, \Delta t, \gamma) \hat{U}^*$. -/
theorem linearizedSemiDiscreteHE_fourier_matrix_eq {L : ℝ} [hL : Fact (0 < L)]
    {lam dt gamma : ℝ} (hdt : 0 < dt)
    {rhoNew rhoStar JNew JStar phiNew phiN phiPrev : ℝ → ℝ}
    (hrhoStar_cd : ContDiff ℝ (2 : ℕ) rhoStar)
    (hJNew_cd : ContDiff ℝ (2 : ℕ) JNew) (hJStar_cd : ContDiff ℝ (2 : ℕ) JStar)
    (hphiNew_cd : ContDiff ℝ (2 : ℕ) phiNew) (hphiN_cd : ContDiff ℝ (2 : ℕ) phiN)
    (hphiPrev_cd : ContDiff ℝ (2 : ℕ) phiPrev)
    (hrhoNew_per : Function.Periodic rhoNew L) (hrhoStar_per : Function.Periodic rhoStar L)
    (hJNew_per : Function.Periodic JNew L) (hJStar_per : Function.Periodic JStar L)
    (hphiNew_per : Function.Periodic phiNew L) (hphiN_per : Function.Periodic phiN L)
    (hphiPrev_per : Function.Periodic phiPrev L)
    (hlin : IsLinearizedSemiDiscreteHE lam dt gamma rhoNew rhoStar JNew JStar phiNew phiN phiPrev)
    {m : ℤ} (hm : m ≠ 0) :
    let k : ℝ := 2 * Real.pi * (m : ℝ) / L
    let rhoHatNew := fourierCoeff ((hrhoNew_per.comp Complex.ofReal).lift) m
    let rhoHatStar := fourierCoeff ((hrhoStar_per.comp Complex.ofReal).lift) m
    let JHatNew := fourierCoeff ((hJNew_per.comp Complex.ofReal).lift) m
    let JHatStar := fourierCoeff ((hJStar_per.comp Complex.ofReal).lift) m
    let phiHatNew := fourierCoeff ((hphiNew_per.comp Complex.ofReal).lift) m
    let phiHatN := fourierCoeff ((hphiN_per.comp Complex.ofReal).lift) m
    let phiHatPrev := fourierCoeff ((hphiPrev_per.comp Complex.ofReal).lift) m
    let psiHatNew := (phiHatNew - phiHatN) / (dt : ℂ)
    let psiHatN := (phiHatN - phiHatPrev) / (dt : ℂ)
    vonNeumannMatrixB lam dt k *ᵥ ![rhoHatNew, JHatNew, phiHatNew, psiHatNew] =
      vonNeumannMatrixA lam dt gamma *ᵥ ![rhoHatStar, JHatStar, phiHatN, psiHatN] := by
  intro k rhoHatNew rhoHatStar JHatNew JHatStar phiHatNew phiHatN phiHatPrev psiHatNew psiHatN
  have hdtC : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt.ne'
  have hkC : (k : ℂ) = 2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ) := by
    dsimp [k]; push_cast; ring
  have hk_ne : (k : ℂ) ≠ 0 := by
    rw [hkC]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (Int.cast_ne_zero.mpr hm))
      (Complex.ofReal_ne_zero.mpr hL.out.ne')
  have heq1 : rhoHatNew = rhoHatStar := by
    have hfun : (hrhoNew_per.comp Complex.ofReal).lift =
        (hrhoStar_per.comp Complex.ofReal).lift := by
      funext z
      induction z using QuotientAddGroup.induction_on with
      | H x =>
        simp only [Function.Periodic.lift_coe, Function.comp_apply]
        exact congrArg Complex.ofReal (sub_eq_zero.mp (hlin.1 x))
    dsimp [rhoHatNew, rhoHatStar]
    rw [hfun]
  have heq2 : JHatNew - Complex.I * (k : ℂ) * (dt : ℂ) * phiHatNew = JHatStar := by
    have hJNew_c : ContDiff ℝ (2 : ℕ) (Complex.ofReal ∘ JNew) :=
      Complex.ofRealCLM.contDiff.comp hJNew_cd
    have hJStar_c : ContDiff ℝ (2 : ℕ) (Complex.ofReal ∘ JStar) :=
      Complex.ofRealCLM.contDiff.comp hJStar_cd
    have hphiNew_c1 : ContDiff ℝ (1 : ℕ) (Complex.ofReal ∘ phiNew) :=
      (Complex.ofRealCLM.contDiff.comp hphiNew_cd).of_le (by decide)
    have hJ_diff := (hJNew_per.comp Complex.ofReal).sub (hJStar_per.comp Complex.ofReal)
    have hdt_dp := (hphiNew_per.comp Complex.ofReal).deriv.comp (fun z ↦ (dt : ℂ) * z)
    have hzero : ∀ x : ℝ, ((Complex.ofReal ∘ JNew) x - (Complex.ofReal ∘ JStar) x) -
        (dt : ℂ) * deriv (Complex.ofReal ∘ phiNew) x = 0 := fun x ↦ by
      rw [congr_fun (deriv_ofReal_comp_eq (hphiNew_cd.of_le (by decide))) x]
      simp only [Function.comp_apply]
      have hreal : JNew x - JStar x - dt * deriv phiNew x = 0 := by
        have hsub : (JNew x - JStar x) / dt = deriv phiNew x := sub_eq_zero.mp (hlin.2.1 x)
        have hmul := congrArg (· * dt) hsub
        rw [div_mul_cancel₀ _ hdt.ne'] at hmul
        linarith
      exact_mod_cast hreal
    have hfc0 := fourierCoeff_ofReal_eq_zero (hJ_diff.sub hdt_dp) hzero m
    rw [fourierCoeff_periodic_sub (hJNew_c.continuous.sub hJStar_c.continuous)
        (continuous_const.mul (hphiNew_c1.continuous_deriv le_rfl)) hJ_diff hdt_dp m,
      fourierCoeff_periodic_sub hJNew_c.continuous hJStar_c.continuous
        (hJNew_per.comp Complex.ofReal) (hJStar_per.comp Complex.ofReal) m,
      fourierCoeff_periodic_const_mul (dt : ℂ) (hphiNew_per.comp Complex.ofReal).deriv m,
      fourierCoeff_periodic_deriv hphiNew_c1 (hphiNew_per.comp Complex.ofReal) m] at hfc0
    have hcoeff : (dt : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (L : ℂ)) =
        Complex.I * (k : ℂ) * (dt : ℂ) := by rw [hkC]; ring
    dsimp [JHatNew, JHatStar, phiHatNew] at *
    rw [← mul_assoc, hcoeff] at hfc0
    linear_combination hfc0
  have heq3 : phiHatNew - (dt : ℂ) * psiHatNew = phiHatN := by
    dsimp [psiHatNew]; rw [mul_div_cancel₀ _ hdtC]; ring
  have heq4 : (dt : ℂ) * phiHatNew + (lam : ℂ) ^ 2 * psiHatNew =
      (gamma : ℂ) * (dt : ℂ) * rhoHatStar + (lam : ℂ) ^ 2 * psiHatN := by
    have hphiNew_c : ContDiff ℝ (2 : ℕ) (Complex.ofReal ∘ phiNew) :=
      Complex.ofRealCLM.contDiff.comp hphiNew_cd
    have hphiN_c : ContDiff ℝ (2 : ℕ) (Complex.ofReal ∘ phiN) :=
      Complex.ofRealCLM.contDiff.comp hphiN_cd
    have hphiPrev_c : ContDiff ℝ (2 : ℕ) (Complex.ofReal ∘ phiPrev) :=
      Complex.ofRealCLM.contDiff.comp hphiPrev_cd
    have hrhoStar_c : ContDiff ℝ (2 : ℕ) (Complex.ofReal ∘ rhoStar) :=
      Complex.ofRealCLM.contDiff.comp hrhoStar_cd
    have hdd_cont : ∀ {f : ℝ → ℂ}, ContDiff ℝ (2 : ℕ) f → Continuous (deriv (deriv f)) :=
      fun hf ↦ (contDiff_one_deriv_of_two hf).continuous_deriv le_rfl
    set dNew := deriv (deriv (Complex.ofReal ∘ phiNew))
    set dN := deriv (deriv (Complex.ofReal ∘ phiN))
    set dPrev := deriv (deriv (Complex.ofReal ∘ phiPrev))
    set dRho := deriv (deriv (Complex.ofReal ∘ rhoStar))
    have hpNew := (hphiNew_per.comp Complex.ofReal).deriv.deriv
    have hpN := (hphiN_per.comp Complex.ofReal).deriv.deriv
    have hpPrev := (hphiPrev_per.comp Complex.ofReal).deriv.deriv
    have hpRho := (hrhoStar_per.comp Complex.ofReal).deriv.deriv
    set c1 : ℂ := (lam : ℂ) ^ 2 / (dt : ℂ) ^ 2 + 1
    set c2 : ℂ := -2 * (lam : ℂ) ^ 2 / (dt : ℂ) ^ 2
    set c3 : ℂ := (lam : ℂ) ^ 2 / (dt : ℂ) ^ 2
    set c4 : ℂ := -(gamma : ℂ)
    have hzero : ∀ x : ℝ, ((c1 * dNew x + c2 * dN x) + c3 * dPrev x) + c4 * dRho x = 0 := by
      intro x
      dsimp only [dNew, dN, dPrev, dRho]
      rw [congr_fun (deriv_two_ofReal_comp_eq hphiNew_cd) x,
        congr_fun (deriv_two_ofReal_comp_eq hphiN_cd) x,
        congr_fun (deriv_two_ofReal_comp_eq hphiPrev_cd) x,
        congr_fun (deriv_two_ofReal_comp_eq hrhoStar_cd) x]
      simp only [Function.comp_apply]
      have hreal :
          (lam ^ 2 / dt ^ 2 + 1) * deriv (deriv phiNew) x +
            (-2 * lam ^ 2 / dt ^ 2) * deriv (deriv phiN) x +
            (lam ^ 2 / dt ^ 2) * deriv (deriv phiPrev) x +
            (-gamma) * deriv (deriv rhoStar) x = 0 := by
        have h := hlin.2.2 x
        have hdt2 : dt ^ 2 ≠ 0 := pow_ne_zero 2 hdt.ne'
        field_simp [hdt2] at h ⊢; linarith
      have hcastC := congrArg Complex.ofReal hreal
      push_cast at hcastC
      simpa only [c1, c2, c3, c4] using hcastC
    have hp1 := hpNew.comp (fun z ↦ c1 * z)
    have hp2 := hpN.comp (fun z ↦ c2 * z)
    have hp3 := hpPrev.comp (fun z ↦ c3 * z)
    have hp4 := hpRho.comp (fun z ↦ c4 * z)
    have hfc0 := fourierCoeff_ofReal_eq_zero (((hp1.add hp2).add hp3).add hp4) hzero m
    have hc1 : Continuous (fun x ↦ c1 * dNew x) := continuous_const.mul (hdd_cont hphiNew_c)
    have hc2 : Continuous (fun x ↦ c2 * dN x) := continuous_const.mul (hdd_cont hphiN_c)
    have hc3 : Continuous (fun x ↦ c3 * dPrev x) := continuous_const.mul (hdd_cont hphiPrev_c)
    have hc4 : Continuous (fun x ↦ c4 * dRho x) := continuous_const.mul (hdd_cont hrhoStar_c)
    rw [fourierCoeff_periodic_add ((hc1.add hc2).add hc3) hc4 ((hp1.add hp2).add hp3) hp4 m,
      fourierCoeff_periodic_add (hc1.add hc2) hc3 (hp1.add hp2) hp3 m,
      fourierCoeff_periodic_add hc1 hc2 hp1 hp2 m,
      fourierCoeff_periodic_const_mul c1 hpNew m, fourierCoeff_periodic_const_mul c2 hpN m,
      fourierCoeff_periodic_const_mul c3 hpPrev m, fourierCoeff_periodic_const_mul c4 hpRho m,
      fourierCoeff_periodic_deriv_two hphiNew_c (hphiNew_per.comp Complex.ofReal) m,
      fourierCoeff_periodic_deriv_two hphiN_c (hphiN_per.comp Complex.ofReal) m,
      fourierCoeff_periodic_deriv_two hphiPrev_c (hphiPrev_per.comp Complex.ofReal) m,
      fourierCoeff_periodic_deriv_two hrhoStar_c (hrhoStar_per.comp Complex.ofReal) m] at hfc0
    have hfac : -((k : ℂ) ^ 2) *
        (c1 * phiHatNew + c2 * phiHatN + c3 * phiHatPrev + c4 * rhoHatStar) = 0 := by
      dsimp [phiHatNew, phiHatN, phiHatPrev, rhoHatStar]; rw [hkC]; linear_combination hfc0
    have hcomb : c1 * phiHatNew + c2 * phiHatN + c3 * phiHatPrev + c4 * rhoHatStar = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hk_ne))
    dsimp only [psiHatNew, psiHatN, c1, c2, c3, c4] at hcomb ⊢
    have hcomb_dt := congrArg (· * (dt : ℂ)) hcomb
    have hcomb_eq : (dt : ℂ) * phiHatNew + (lam : ℂ) ^ 2 * ((phiHatNew - phiHatN) / (dt : ℂ)) -
        ((gamma : ℂ) * (dt : ℂ) * rhoHatStar +
          (lam : ℂ) ^ 2 * ((phiHatN - phiHatPrev) / (dt : ℂ))) =
        (((lam : ℂ) ^ 2 / (dt : ℂ) ^ 2 + 1) * phiHatNew +
          (-2 * (lam : ℂ) ^ 2 / (dt : ℂ) ^ 2) * phiHatN +
          ((lam : ℂ) ^ 2 / (dt : ℂ) ^ 2) * phiHatPrev +
          -(gamma : ℂ) * rhoHatStar) * (dt : ℂ) := by
      field_simp [hdtC]; ring
    rw [hcomb_dt, zero_mul] at hcomb_eq
    exact sub_eq_zero.mp hcomb_eq
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, heq1]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    linear_combination heq2
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    linear_combination heq3
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    linear_combination heq4

/-- Exact determinant of $B(\lambda, \Delta t, k)$:
$\det B(\lambda, \Delta t, k) = \lambda^2 + \Delta t^2$. -/
theorem det_vonNeumannMatrixB (lam dt k : ℝ) :
    (vonNeumannMatrixB lam dt k).det = (lam : ℂ) ^ 2 + (dt : ℂ) ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    vonNeumannMatrixB_apply, zero_mul, mul_zero, add_zero, pow_zero, one_mul]
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_three, Fin.isValue, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succAbove_zero, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_succ,
    vonNeumannMatrixB_apply, zero_mul, mul_zero, add_zero, pow_zero, one_mul]
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.val_two, Fin.val_succ, vonNeumannMatrixB_apply, Fin.isValue]
  ring

/-- Explicit closed-form inverse $B(\lambda, \Delta t, k)^{-1}$ for $\Delta t > 0$. -/
def vonNeumannMatrixBInv (lam dt k : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let d : ℂ := (lam : ℂ) ^ 2 + (dt : ℂ) ^ 2
  Matrix.of fun i j : Fin 4 ↦ match i.val, j.val with
    | 0, 0 => 1 | 1, 1 => 1
    | 1, 2 => Complex.I * (k : ℂ) * (dt : ℂ) * (lam : ℂ) ^ 2 / d
    | 1, 3 => Complex.I * (k : ℂ) * (dt : ℂ) ^ 2 / d
    | 2, 2 => (lam : ℂ) ^ 2 / d | 2, 3 => (dt : ℂ) / d
    | 3, 2 => -(dt : ℂ) / d | 3, 3 => 1 / d | _, _ => 0

theorem vonNeumannMatrixBInv_def (lam dt k : ℝ) :
    vonNeumannMatrixBInv lam dt k =
      let d : ℂ := (lam : ℂ) ^ 2 + (dt : ℂ) ^ 2
      Matrix.of fun i j : Fin 4 ↦ match i.val, j.val with
        | 0, 0 => 1 | 1, 1 => 1
        | 1, 2 => Complex.I * (k : ℂ) * (dt : ℂ) * (lam : ℂ) ^ 2 / d
        | 1, 3 => Complex.I * (k : ℂ) * (dt : ℂ) ^ 2 / d
        | 2, 2 => (lam : ℂ) ^ 2 / d | 2, 3 => (dt : ℂ) / d
        | 3, 2 => -(dt : ℂ) / d | 3, 3 => 1 / d | _, _ => 0 := by
  rfl

@[simp, grind =]
theorem vonNeumannMatrixBInv_apply (lam dt k : ℝ) (i j : Fin 4) :
    vonNeumannMatrixBInv lam dt k i j = match i.val, j.val with
      | 0, 0 => 1 | 1, 1 => 1
      | 1, 2 => Complex.I * (k : ℂ) * (dt : ℂ) * (lam : ℂ) ^ 2 / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2)
      | 1, 3 => Complex.I * (k : ℂ) * (dt : ℂ) ^ 2 / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2)
      | 2, 2 => (lam : ℂ) ^ 2 / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2)
      | 2, 3 => (dt : ℂ) / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2)
      | 3, 2 => -(dt : ℂ) / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2)
      | 3, 3 => 1 / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2) | _, _ => 0 := by
  rfl

private lemma denom_complex_ne_zero {lam dt : ℝ} (hdt : 0 < dt) :
    (lam : ℂ) ^ 2 + (dt : ℂ) ^ 2 ≠ 0 := by
  have hr : 0 < lam ^ 2 + dt ^ 2 := by positivity
  have hcast : ((lam ^ 2 + dt ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast at hcast
  exact hcast

/-- Right-inverse identity $B B^{-1} = I$ for $\Delta t > 0$. -/
theorem vonNeumannMatrixB_mul_inv {lam dt k : ℝ} (hdt : 0 < dt) :
    vonNeumannMatrixB lam dt k * vonNeumannMatrixBInv lam dt k = 1 := by
  have hd := denom_complex_ne_zero (lam := lam) hdt
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp [hd] <;> ring

/-- Left-inverse identity $B^{-1} B = I$ for $\Delta t > 0$. -/
theorem vonNeumannMatrixBInv_mul {lam dt k : ℝ} (hdt : 0 < dt) :
    vonNeumannMatrixBInv lam dt k * vonNeumannMatrixB lam dt k = 1 := by
  have hd := denom_complex_ne_zero (lam := lam) hdt
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp [hd] <;> ring

/-- Amplification matrix $G(\lambda, \Delta t, k, \gamma) = B^{-1} A$ of the linearized
semi-discrete $H_{\mathbf{E}}$ update. -/
def vonNeumannAmpMatrix (lam dt k gamma : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  vonNeumannMatrixBInv lam dt k * vonNeumannMatrixA lam dt gamma

theorem vonNeumannAmpMatrix_def (lam dt k gamma : ℝ) :
    vonNeumannAmpMatrix lam dt k gamma =
      vonNeumannMatrixBInv lam dt k * vonNeumannMatrixA lam dt gamma := by
  rfl

@[simp, grind =]
theorem vonNeumannAmpMatrix_apply (lam dt k gamma : ℝ) (i j : Fin 4) :
    vonNeumannAmpMatrix lam dt k gamma i j =
      (vonNeumannMatrixBInv lam dt k * vonNeumannMatrixA lam dt gamma) i j := by
  rfl

/-- Agreement of `vonNeumannAmpMatrix` with the canonical matrix inverse product
`(vonNeumannMatrixB lam dt k)⁻¹ * vonNeumannMatrixA lam dt gamma` for $\Delta t > 0$. -/
theorem vonNeumannAmpMatrix_eq_inv_mul {lam dt k gamma : ℝ} (hdt : 0 < dt) :
    vonNeumannAmpMatrix lam dt k gamma =
      (vonNeumannMatrixB lam dt k)⁻¹ * vonNeumannMatrixA lam dt gamma := by
  rw [vonNeumannAmpMatrix_def, Matrix.inv_eq_right_inv (vonNeumannMatrixB_mul_inv hdt)]

/-- Complex amplification eigenvalue
$\mu_3(\lambda, \Delta t) = \frac{\lambda^2 + i \lambda \Delta t}{\lambda^2 + \Delta t^2}$. -/
def vonNeumannEig3 (lam dt : ℝ) : ℂ :=
  ((lam : ℂ) ^ 2 + Complex.I * (lam : ℂ) * (dt : ℂ)) / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2)

theorem vonNeumannEig3_def (lam dt : ℝ) :
    vonNeumannEig3 lam dt =
      ((lam : ℂ) ^ 2 + Complex.I * (lam : ℂ) * (dt : ℂ)) /
        ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2) := by
  rfl

@[simp, grind =]
theorem vonNeumannEig3_apply (lam dt : ℝ) :
    vonNeumannEig3 lam dt =
      ((lam : ℂ) ^ 2 + Complex.I * (lam : ℂ) * (dt : ℂ)) /
        ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2) := by
  rfl

/-- Complex conjugate amplification eigenvalue
$\mu_4(\lambda, \Delta t) = \frac{\lambda^2 - i \lambda \Delta t}{\lambda^2 + \Delta t^2}$. -/
def vonNeumannEig4 (lam dt : ℝ) : ℂ :=
  ((lam : ℂ) ^ 2 - Complex.I * (lam : ℂ) * (dt : ℂ)) / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2)

theorem vonNeumannEig4_def (lam dt : ℝ) :
    vonNeumannEig4 lam dt =
      ((lam : ℂ) ^ 2 - Complex.I * (lam : ℂ) * (dt : ℂ)) /
        ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2) := by
  rfl

@[simp, grind =]
theorem vonNeumannEig4_apply (lam dt : ℝ) :
    vonNeumannEig4 lam dt =
      ((lam : ℂ) ^ 2 - Complex.I * (lam : ℂ) * (dt : ℂ)) /
        ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2) := by
  rfl

/-- Exact factorization of the characteristic polynomial of the amplification matrix $B^{-1} A$
for $\Delta t > 0$: its roots are $1$ (multiplicity $2$), $\mu_3$, and $\mu_4$, independent of the
wavenumber $k$ and pressure exponent $\gamma$. -/
theorem charpoly_vonNeumannAmpMatrix {lam dt k gamma : ℝ} (hdt : 0 < dt) :
    (vonNeumannAmpMatrix lam dt k gamma).charpoly =
      (Polynomial.X - 1) ^ 2 *
        (Polynomial.X - Polynomial.C (vonNeumannEig3 lam dt)) *
        (Polynomial.X - Polynomial.C (vonNeumannEig4 lam dt)) := by
  have hd := denom_complex_ne_zero (lam := lam) hdt
  set M := vonNeumannAmpMatrix lam dt k gamma
  have hM0 : ∀ j : Fin 4, M 0 j = if j = 0 then 1 else 0 := fun j ↦ by
    fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four]
  have hM1 : ∀ i : Fin 4, M i 1 = if i = 1 then 1 else 0 := fun i ↦ by
    fin_cases i <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four]
  have hM22 : M 2 2 = (lam : ℂ) ^ 2 / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2) := by
    simp [M, Matrix.mul_apply, Fin.sum_univ_four]
  have hM23 : M 2 3 = (dt : ℂ) * (lam : ℂ) ^ 2 / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2) := by
    simp [M, Matrix.mul_apply, Fin.sum_univ_four]; ring
  have hM32 : M 3 2 = -(dt : ℂ) / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2) := by
    simp [M, Matrix.mul_apply, Fin.sum_univ_four]
  have hM33 : M 3 3 = (lam : ℂ) ^ 2 / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2) := by
    simp [M, Matrix.mul_apply, Fin.sum_univ_four]; ring
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  have hstep1 : ∑ j : Fin 4, (-1 : ℂ[X]) ^ (j : ℕ) * M.charmatrix 0 j *
      (M.charmatrix.submatrix Fin.succ j.succAbove).det =
      (Polynomial.X - 1) * (M.charmatrix.submatrix Fin.succ (Fin.succAbove 0)).det := by
    rw [Fin.sum_univ_four]
    simp [hM0]
  rw [hstep1, Matrix.det_succ_column_zero]
  have hstep2 : ∑ i : Fin 3, (-1 : ℂ[X]) ^ (i : ℕ) *
      M.charmatrix.submatrix Fin.succ (Fin.succAbove 0) i 0 *
      ((M.charmatrix.submatrix Fin.succ (Fin.succAbove 0)).submatrix i.succAbove Fin.succ).det =
      (Polynomial.X - 1) *
        ((M.charmatrix.submatrix Fin.succ (Fin.succAbove 0)).submatrix
          (Fin.succAbove 0) Fin.succ).det := by
    rw [Fin.sum_univ_three]
    simp [hM1]
  rw [hstep2, Matrix.det_fin_two]
  have h22 : ((M.charmatrix.submatrix Fin.succ (Fin.succAbove 0)).submatrix
      (Fin.succAbove 0) Fin.succ) 0 0 =
      Polynomial.X - Polynomial.C ((lam : ℂ) ^ 2 / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2)) := by
    change M.charmatrix 2 2 = _
    rw [Matrix.charmatrix_apply_eq, hM22]
  have h23 : ((M.charmatrix.submatrix Fin.succ (Fin.succAbove 0)).submatrix
      (Fin.succAbove 0) Fin.succ) 0 1 =
      -Polynomial.C ((dt : ℂ) * (lam : ℂ) ^ 2 / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2)) := by
    change M.charmatrix 2 3 = _
    rw [Matrix.charmatrix_apply_ne M (2 : Fin 4) (3 : Fin 4) (by decide), hM23]
  have h32 : ((M.charmatrix.submatrix Fin.succ (Fin.succAbove 0)).submatrix
      (Fin.succAbove 0) Fin.succ) 1 0 =
      -Polynomial.C (-(dt : ℂ) / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2)) := by
    change M.charmatrix 3 2 = _
    rw [Matrix.charmatrix_apply_ne M (3 : Fin 4) (2 : Fin 4) (by decide), hM32]
  have h33 : ((M.charmatrix.submatrix Fin.succ (Fin.succAbove 0)).submatrix
      (Fin.succAbove 0) Fin.succ) 1 1 =
      Polynomial.X - Polynomial.C ((lam : ℂ) ^ 2 / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2)) := by
    change M.charmatrix 3 3 = _
    rw [Matrix.charmatrix_apply_eq, hM33]
  rw [h22, h23, h32, h33]
  set e3 := vonNeumannEig3 lam dt
  set e4 := vonNeumannEig4 lam dt
  have hsum : e3 + e4 = 2 * ((lam : ℂ) ^ 2 / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2)) := by
    dsimp [e3, e4, vonNeumannEig3, vonNeumannEig4]; field_simp [hd]; ring
  have hprod : e3 * e4 =
      ((lam : ℂ) ^ 2 / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2)) ^ 2 -
        ((dt : ℂ) * (lam : ℂ) ^ 2 / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2)) *
          (-(dt : ℂ) / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2)) := by
    dsimp [e3, e4, vonNeumannEig3, vonNeumannEig4]
    field_simp [hd]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hC_sum : Polynomial.C (e3 + e4) =
      2 * Polynomial.C ((lam : ℂ) ^ 2 / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2)) := by
    rw [hsum, map_mul, map_ofNat]
  have hC_prod : Polynomial.C (e3 * e4) =
      Polynomial.C ((lam : ℂ) ^ 2 / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2)) ^ 2 -
        Polynomial.C ((dt : ℂ) * (lam : ℂ) ^ 2 / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2)) *
          Polynomial.C (-(dt : ℂ) / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2)) := by
    rw [hprod, map_sub, map_pow, map_mul]
  have hquad :
      (Polynomial.X - Polynomial.C ((lam : ℂ) ^ 2 / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2))) *
          (Polynomial.X - Polynomial.C ((lam : ℂ) ^ 2 / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2))) -
        -Polynomial.C ((dt : ℂ) * (lam : ℂ) ^ 2 / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2)) *
          -Polynomial.C (-(dt : ℂ) / ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2)) =
      (Polynomial.X - Polynomial.C e3) * (Polynomial.X - Polynomial.C e4) := by
    have h1 : (Polynomial.X - Polynomial.C e3) * (Polynomial.X - Polynomial.C e4) =
        Polynomial.X ^ 2 - Polynomial.C (e3 + e4) * Polynomial.X + Polynomial.C (e3 * e4) := by
      rw [map_add, map_mul]; ring
    rw [h1, hC_sum, hC_prod]; ring
  rw [hquad]; ring

/-- Complete characterization of the complex eigenvalues of the amplification matrix $B^{-1} A$
for $\Delta t > 0$: $\mu$ is an eigenvalue if and only if $\mu \in \{1, \mu_3, \mu_4\}$. -/
theorem hasEigenvalue_vonNeumannAmpMatrix_iff {lam dt k gamma : ℝ} (hdt : 0 < dt) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (vonNeumannAmpMatrix lam dt k gamma)) μ ↔
      μ = 1 ∨ μ = vonNeumannEig3 lam dt ∨ μ = vonNeumannEig4 lam dt := by
  set M := vonNeumannAmpMatrix lam dt k gamma
  have hscal : ∀ v : Fin 4 → ℂ, (Matrix.scalar (Fin 4) μ) *ᵥ v = μ • v := fun v ↦ by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
  have hchar : Module.End.HasEigenvalue (Matrix.toLin' M) μ ↔ M.charpoly.eval μ = 0 := by
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff, Matrix.eval_charpoly,
      ← Matrix.exists_mulVec_eq_zero_iff]
    constructor
    · rintro ⟨v, hv_mem, hv_ne⟩
      refine ⟨v, hv_ne, ?_⟩
      rw [Module.End.mem_eigenspace_iff] at hv_mem
      have hmul : M *ᵥ v = μ • v := by simpa [Matrix.toLin'_apply] using hv_mem
      rw [Matrix.sub_mulVec, hscal v, hmul, sub_self]
    · rintro ⟨v, hv_ne, hv_zero⟩
      refine ⟨v, ?_, hv_ne⟩
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      rw [Matrix.sub_mulVec, hscal v, sub_eq_zero] at hv_zero
      exact hv_zero.symm
  rw [hchar, charpoly_vonNeumannAmpMatrix hdt]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0),
    sub_eq_zero, or_assoc]

/-- Exact modulus formula for the eigenvalue $\mu_3(\lambda, \Delta t)$ when $\Delta t > 0$. -/
theorem norm_vonNeumannEig3_eq {lam dt : ℝ} (hdt : 0 < dt) :
    ‖vonNeumannEig3 lam dt‖ =
      Real.sqrt ((lam ^ 4 + lam ^ 2 * dt ^ 2) /
        (lam ^ 4 + 2 * lam ^ 2 * dt ^ 2 + dt ^ 4)) := by
  have hd_pos : 0 < lam ^ 2 + dt ^ 2 := by positivity
  rw [vonNeumannEig3_apply, norm_div]
  have hden_eq : (lam : ℂ) ^ 2 + (dt : ℂ) ^ 2 = ((lam ^ 2 + dt ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hden_norm : ‖(lam : ℂ) ^ 2 + (dt : ℂ) ^ 2‖ = lam ^ 2 + dt ^ 2 := by
    rw [hden_eq, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
  have hnum_sq : Complex.normSq ((lam : ℂ) ^ 2 + Complex.I * (lam : ℂ) * (dt : ℂ)) =
      lam ^ 4 + lam ^ 2 * dt ^ 2 := by
    have hre : ((lam : ℂ) ^ 2 + Complex.I * (lam : ℂ) * (dt : ℂ)).re = lam ^ 2 := by simp [sq]
    have him : ((lam : ℂ) ^ 2 + Complex.I * (lam : ℂ) * (dt : ℂ)).im = lam * dt := by simp [sq]
    rw [Complex.normSq_apply, hre, him]; ring
  rw [hden_norm, Complex.norm_def, hnum_sq, ← Real.sqrt_sq hd_pos.le,
    ← Real.sqrt_div (by positivity)]
  congr 2; ring

/-- Exact modulus formula for the eigenvalue $\mu_4(\lambda, \Delta t)$ when $\Delta t > 0$. -/
theorem norm_vonNeumannEig4_eq {lam dt : ℝ} (hdt : 0 < dt) :
    ‖vonNeumannEig4 lam dt‖ =
      Real.sqrt ((lam ^ 4 + lam ^ 2 * dt ^ 2) /
        (lam ^ 4 + 2 * lam ^ 2 * dt ^ 2 + dt ^ 4)) := by
  have hconj : vonNeumannEig4 lam dt = starRingEnd ℂ (vonNeumannEig3 lam dt) := by
    simp [vonNeumannEig3_apply, vonNeumannEig4_apply, sub_eq_add_neg]
  rw [hconj, Complex.norm_conj, norm_vonNeumannEig3_eq hdt]

/-- Strict contraction $|\mu_3(\lambda, \Delta t)| < 1$ for every $\lambda \in \mathbb{R}$ and
$\Delta t > 0$. -/
theorem norm_vonNeumannEig3_lt_one {lam dt : ℝ} (hdt : 0 < dt) :
    ‖vonNeumannEig3 lam dt‖ < 1 := by
  rw [norm_vonNeumannEig3_eq hdt]
  have hden : 0 < lam ^ 4 + 2 * lam ^ 2 * dt ^ 2 + dt ^ 4 := by positivity
  have hlt : (lam ^ 4 + lam ^ 2 * dt ^ 2) / (lam ^ 4 + 2 * lam ^ 2 * dt ^ 2 + dt ^ 4) < 1 := by
    rw [div_lt_one hden]
    nlinarith [sq_nonneg (lam * dt), sq_pos_of_pos hdt, sq_pos_of_pos (sq_pos_of_pos hdt)]
  calc
    Real.sqrt ((lam ^ 4 + lam ^ 2 * dt ^ 2) / (lam ^ 4 + 2 * lam ^ 2 * dt ^ 2 + dt ^ 4))
        < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) hlt
    _ = 1 := Real.sqrt_one

/-- Strict contraction $|\mu_4(\lambda, \Delta t)| < 1$ for every $\lambda \in \mathbb{R}$ and
$\Delta t > 0$. -/
theorem norm_vonNeumannEig4_lt_one {lam dt : ℝ} (hdt : 0 < dt) :
    ‖vonNeumannEig4 lam dt‖ < 1 := by
  rw [norm_vonNeumannEig4_eq hdt, ← norm_vonNeumannEig3_eq hdt]
  exact norm_vonNeumannEig3_lt_one hdt

/-- Unconditional von Neumann $L^2$ stability of the linearized semi-discrete $H_{\mathbf{E}}$
update: for every Debye length $\lambda \in \mathbb{R}$, time step $\Delta t > 0$, wavenumber
$k \in \mathbb{R}$, and pressure coefficient $\gamma \in \mathbb{R}$, every eigenvalue $\mu$ of
the amplification matrix $B^{-1} A$ satisfies $|\mu| \le 1$. -/
theorem vonNeumannAmpMatrix_eigenvalue_norm_le_one {lam dt k gamma : ℝ} (hdt : 0 < dt) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (vonNeumannAmpMatrix lam dt k gamma)) μ) :
    ‖μ‖ ≤ 1 := by
  rcases (hasEigenvalue_vonNeumannAmpMatrix_iff hdt μ).mp hμ with rfl | rfl | rfl
  · simp
  · exact (norm_vonNeumannEig3_lt_one hdt).le
  · exact (norm_vonNeumannEig4_lt_one hdt).le

/-! ### Non-degenerate intended-domain non-vacuity witnesses -/

/-- Non-constant phase-space non-vacuity witness for $L^2$ stability of the directional
$x$-advection operator on a multi-cell mesh ($N_x = 4, N_v = 4, k = 2$) with velocity-dependent
profile $f(x, v) = 1 + v^2$. -/
theorem csldgStepX_phaseL2Norm_le_witness (t0 dt : ℝ) :
    let f : ℝ → ℝ → ℝ := fun _ v ↦ 1 + v ^ 2
    TensorPolyDG 0 (2 * Real.pi) (-5) 5 4 4 2 f ∧
      IsCSLDGStepX 0 (2 * Real.pi) (-5) 5 4 4 2 t0 dt f f ∧
      phaseL2Norm 0 (2 * Real.pi) (-5) 5 f ≤ phaseL2Norm 0 (2 * Real.pi) (-5) 5 f := by
  intro f
  have hdg : TensorPolyDG 0 (2 * Real.pi) (-5) 5 4 4 2 f := by
    intro _ _
    refine ⟨fun a b ↦ if a.val = 0 ∧ (b.val = 0 ∨ b.val = 2) then 1 else 0, fun x _ v _ ↦ ?_⟩
    simp [f, Fin.sum_univ_three]
  have hstep : IsCSLDGStepX 0 (2 * Real.pi) (-5) 5 4 4 2 t0 dt f f := by
    refine ⟨hdg, fun i p ↦ ?_⟩
    set vip := cellGaussNode (-5) 5 4 2 i p
    exact isCSLDGStep1D_const_speed_const_profile vip 0 (2 * Real.pi) (1 + vip ^ 2) 4 2 t0
      (t0 + dt)
  refine ⟨hdg, hstep, csldgStepX_phaseL2Norm_le (by positivity) (by norm_num) (by decide)
    (by decide) hdg (fun _ _ ↦ rfl) (fun _ _ _ ↦ continuous_const.intervalIntegrable _ _)
    (fun _ _ _ ↦ (continuous_const.abs.pow 2).intervalIntegrable _ _) hstep⟩

/-- Non-degenerate sinusoidal intended-domain witness for the linearized semi-discrete
$H_{\mathbf{E}}$ system, its spatial Fourier matrix reduction at mode $m = 1$, and unconditional
von Neumann stability ($\lambda = 1, \Delta t = 1, \gamma = 1, L = 2\pi$). -/
theorem isLinearizedSemiDiscreteHE_sinusoid_witness :
    let rhoNew : ℝ → ℝ := fun x ↦ 2 * Real.cos x
    let rhoStar : ℝ → ℝ := fun x ↦ 2 * Real.cos x
    let JNew : ℝ → ℝ := fun x ↦ -Real.sin x
    let JStar : ℝ → ℝ := fun _ ↦ 0
    let phiNew : ℝ → ℝ := fun x ↦ Real.cos x
    let phiN : ℝ → ℝ := fun _ ↦ 0
    let phiPrev : ℝ → ℝ := fun _ ↦ 0
    IsLinearizedSemiDiscreteHE 1 1 1 rhoNew rhoStar JNew JStar phiNew phiN phiPrev ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (vonNeumannAmpMatrix 1 1 1 1)) μ →
        ‖μ‖ ≤ 1) := by
  intro rhoNew rhoStar JNew JStar phiNew phiN phiPrev
  refine ⟨⟨fun x ↦ by simp [rhoNew, rhoStar], fun x ↦ ?_, fun x ↦ ?_⟩,
    fun μ hμ ↦ vonNeumannAmpMatrix_eigenvalue_norm_le_one one_pos hμ⟩
  · have hd : deriv phiNew x = -Real.sin x := (Real.hasDerivAt_cos x).deriv
    simp [JNew, JStar, hd]
  · have hd_cos : deriv phiNew = fun y ↦ -Real.sin y := funext fun y ↦ (Real.hasDerivAt_cos y).deriv
    have hdd_cos : deriv (deriv phiNew) x = -Real.cos x := by
      rw [hd_cos]; exact (Real.hasDerivAt_sin x).neg.deriv
    have hd_rho : deriv rhoStar = fun y ↦ -(2 * Real.sin y) := funext fun y ↦ by
      simp [rhoStar, mul_neg]
    have hdd_rho : deriv (deriv rhoStar) x = -(2 * Real.cos x) := by
      rw [hd_rho]; exact ((Real.hasDerivAt_sin x).const_mul 2).neg.deriv
    have hdd0 : deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) x = 0 := by simp
    dsimp only [phiN, phiPrev]
    rw [hdd_cos, hdd_rho, hdd0]; ring

end Papers.arxiv_2510_15854

end
