module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wisdom Kwame Attipoe, Andreas Kleefeld,
   Emmanuel Asante-Asamani, "A fourth-order exponential time differencing scheme with real and
   distinct poles rational approximation for solving non-linear reaction-diffusion systems",
   arXiv:2507.01245 (v1), https://arxiv.org/abs/2507.01245v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2507_01245.SpatialStencils

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Normed

/-!
# Continuous PDE Foundations and Model Problems for ETDRK4RDP (`arxiv-2507.01245`)

Continuous semilinear ODE / Duhamel foundations from Section 1 and the exact model problems,
boundary-condition checks, Jacobian stability calculations, and empirical order-of-convergence
theory from Section 4 of Attipoe, Kleefeld, and Asante-Asamani, *A fourth-order exponential time
differencing scheme with real and distinct poles rational approximation for solving non-linear
reaction-diffusion systems* (`arXiv:2507.01245v1`).

## Main declarations

- `duhamel_neg_iff`, `duhamel_neg_interior_iff`, `duhamel_neg_global_iff`,
  `duhamel_neg_iff_witness`: Duhamel variation-of-constants equivalence for
  $dU/dt + A U = F(U, t)$ bridged via
  `NumericalAnalysis.isSemilinearMatrixODESolution_iff_duhamel`.
- `eq1_3_sign_erratum_counterexample`: explicit scalar matrix counterexample showing that
  the printed positive-exponent sign in Eq. (1.3) disagrees with the exact solution of
  $dU/dt + A U = F(U, t)$.
- `exactSol41`, `hasDerivAt_exactSol41_t`, `hasDerivAt_exactSol41_xx`, `hasDerivAt_exactSol41_yy`,
  `exactSol41_satisfies_pde`, `exactSol41_initial`, `exactSol41_dirichlet_bc_x`,
  `exactSol41_dirichlet_bc_y`, `meshStep_dirichlet41`, `exactSol41_dirichlet_grid_bdy`:
  Section 4.1 Dirichlet reaction-diffusion model problem `\label{Dirichlet}`.
- `exactSol41_neumann_bc_x`, `exactSol41_neumann_bc_y`, `exactSol41_odd_derivs_bc_x`,
  `exactSol41_odd_derivs_bc_y`, `meshStep_neumann42`, `exactSol41_neumann_grid_bdy`: Section 4.2
  Neumann boundary conditions and vanishing odd-order derivatives `\label{Neumann}`.
- `michaelisMentenReaction`, `michaelisMentenReaction_nonpos`,
  `neg_one_lt_michaelisMentenReaction`, `hasDerivAt_michaelisMentenReaction`,
  `abs_michaelisMentenReaction_sub_le`, `mismatched_initial_boundary`,
  `mismatched_initial_boundary_witness`: Section 4.3 Michaelis–Menten enzyme kinetics model
  `\label{mismatched}`.
- `brusselatorReaction`, `brusselatorA`, `brusselatorB`, `brusselatorEps`, `brusselatorInitU`,
  `brusselatorInitV`, `brusselator_unique_equilibrium`, `brusselatorJacobian`,
  `hasDerivAt_brusselatorReaction_partials`, `brusselatorJacobian_trace_at_eq`,
  `brusselatorJacobian_det_at_eq`, `brusselatorJacobian_trace_paper`,
  `brusselatorJacobian_det_paper`: Section 4.4 2D Brusselator system, equilibrium uniqueness,
  and linear stability invariants.
- `empiricalOrder`, `empiricalOrder_exact_power`, `empiricalOrder_tendsto`,
  `empiricalOrder_ref_tendsto`: Section 4 empirical order-of-convergence formulas for
  exact-solution and grid-refinement studies.

## Source correspondence

- `ETDRK4RDP_Scheme_Paper.tex` (`arXiv:2507.01245v1`):
  - Section 1, Eqs. `\eqref{eqn1.2}`–`\eqref{eqn1.3}`: `duhamel_neg_iff`,
    `eq1_3_sign_erratum_counterexample`.
  - Section 4, empirical convergence rate formulas: `empiricalOrder`,
    `empiricalOrder_exact_power`, `empiricalOrder_tendsto`, `empiricalOrder_ref_tendsto`.
  - Section 4.1: `exactSol41` and its PDE/initial/Dirichlet lemmas.
  - Section 4.2: `exactSol41_neumann_bc_x`, `exactSol41_neumann_bc_y`,
    `exactSol41_odd_derivs_bc_x`, `exactSol41_odd_derivs_bc_y`.
  - Section 4.3: `michaelisMentenReaction` and `mismatched_initial_boundary`.
  - Section 4.4: Brusselator parameters, reaction map, equilibrium, and Jacobian lemmas.

## Formalization Notes

- In Eq. `\eqref{eqn1.3}` (Section 1, line 113 of `ETDRK4RDP_Scheme_Paper.tex`), the printed
  Duhamel formula for `dU/dt + A U = F(U(t), t)` writes `\mathrm{e}^{A(t - t_0)}` and
  `\mathrm{e}^{A(t - \tau)}` instead of `\mathrm{e}^{-A(t - t_0)}` and
  `\mathrm{e}^{-A(t - \tau)}`. Formalized with `-A` in `duhamel_neg_iff` and refuted as printed
  in `eq1_3_sign_erratum_counterexample`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix Topology

namespace Papers.arxiv_2507_01245

/-! ### Section 1: Duhamel's Principle for `dU/dt + A U = F(U, t)` and Sign Erratum -/

section Duhamel

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem exp_smul_mul_exp_smul (M : Matrix ι ι ℝ) (a b : ℝ) :
    NormedSpace.exp (a • M) * NormedSpace.exp (b • M) = NormedSpace.exp ((a + b) • M) := by
  rw [add_smul]
  exact (Matrix.exp_add_of_commute (a • M) (b • M)
    (((Commute.refl M).smul_left a).smul_right b)).symm

private theorem exp_smul_mulVec_intervalIntegral (M : Matrix ι ι ℝ) (c a b : ℝ)
    {f : ℝ → ι → ℝ} (hf : IntervalIntegrable f volume a b) :
    NormedSpace.exp (c • M) *ᵥ (∫ s in a..b, f s) =
      ∫ s in a..b, NormedSpace.exp (c • M) *ᵥ f s := by
  let T : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    { toLinearMap := Matrix.mulVecLin (NormedSpace.exp (c • M))
      cont := continuous_pi fun i ↦
        continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_apply l) }
  exact (T.intervalIntegral_comp_comm hf).symm

private theorem continuous_exp_smul_mulVec (M : Matrix ι ι ℝ) {g : ℝ → ι → ℝ} (hg : Continuous g) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • M) *ᵥ g s := by
  open scoped Matrix.Norms.Operator in
  have hexp : Continuous fun s : ℝ ↦ NormedSpace.exp (s • M) :=
    (differentiable_exp_smul_const ℝ M).continuous
  exact continuous_pi fun i ↦
    continuous_finsetSum _ fun l _ ↦ (hexp.matrix_elem i l).mul ((continuous_apply l).comp hg)

private theorem hasDerivWithinAt_exp_smul_mulVec_apply (M : Matrix ι ι ℝ)
    {g : ℝ → ι → ℝ} {g' : ι → ℝ} {s : Set ℝ} {t₀ t : ℝ}
    (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun r : ℝ ↦ NormedSpace.exp ((r - t₀) • M) *ᵥ g r)
      (M *ᵥ (NormedSpace.exp ((t - t₀) • M) *ᵥ g t) +
        NormedSpace.exp ((t - t₀) • M) *ᵥ g') s t := by
  open scoped Matrix.Norms.Operator in
  have hA : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M))
      (M * NormedSpace.exp ((t - t₀) • M)) (t - t₀) :=
    hasDerivAt_exp_smul_const' M (t - t₀)
  rw [hasDerivWithinAt_pi] at hg ⊢
  intro i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  have hsum : HasDerivWithinAt
      (fun r : ℝ ↦ ∑ j : ι, NormedSpace.exp ((r - t₀) • M) i j * g r j)
      (∑ j : ι, ((M * NormedSpace.exp ((t - t₀) • M)) i j * g t j +
        NormedSpace.exp ((t - t₀) • M) i j * g' j)) s t := by
    refine HasDerivWithinAt.fun_sum fun j _ ↦ ?_
    have hij0 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M) i j)
        ((M * NormedSpace.exp ((t - t₀) • M)) i j) (t - t₀) := by
      open scoped Matrix.Norms.Operator in
      let e : Matrix ι ι ℝ →L[ℝ] ℝ :=
        { toLinearMap :=
            { toFun := fun N ↦ N i j
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          cont := continuous_id.matrix_elem i j }
      exact e.hasFDerivAt.comp_hasDerivAt (t - t₀) hA
    have hij : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((r - t₀) • M) i j)
        ((M * NormedSpace.exp ((t - t₀) • M)) i j) t := by
      have hc := hij0.comp t ((hasDerivAt_id t).sub_const t₀)
      simpa only [Function.comp_def, id_eq, mul_one] using hc
    exact hij.hasDerivWithinAt.mul (hg j)
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  congr 1
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private lemma clamp_mem_Icc {t₀ T : ℝ} (ht₀T : t₀ ≤ T) (t : ℝ) :
    max t₀ (min t T) ∈ Set.Icc t₀ T :=
  ⟨le_max_left _ _, max_le ht₀T (min_le_right _ _)⟩

private lemma clamp_eq_self {t₀ T t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    max t₀ (min t T) = t := by
  rw [min_eq_left ht.2, max_eq_right ht.1]

private lemma continuous_exp_sub_smul_mulVec (M : Matrix ι ι ℝ) (c : ℝ) {h : ℝ → ι → ℝ}
    (hh : Continuous h) :
    Continuous fun r : ℝ ↦ NormedSpace.exp ((c - r) • M) *ᵥ h r := by
  have h1 : Continuous fun r : ℝ ↦ NormedSpace.exp ((c - r) • M) := by
    open scoped Matrix.Norms.Operator in
    exact (differentiable_exp_smul_const ℝ M).continuous.comp (continuous_const.sub continuous_id)
  exact continuous_pi fun i ↦ continuous_finsetSum _ fun l _ ↦
    (h1.matrix_elem i l).mul ((continuous_apply l).comp hh)

private lemma clamp_duhamel_auxiliary (A : Matrix ι ι ℝ) (U₀ : ι → ℝ)
    {g : ℝ → ι → ℝ} (hg : Continuous g) (t₀ : ℝ) :
    let V : ℝ → ι → ℝ := fun t ↦
      NormedSpace.exp (-(t - t₀) • A) *ᵥ U₀ +
        ∫ τ in t₀..t, NormedSpace.exp (-(t - τ) • A) *ᵥ g τ
    V t₀ = U₀ ∧ Continuous V ∧ ∀ t : ℝ, HasDerivAt V (-(A *ᵥ V t) + g t) t := by
  intro V
  let v : ℝ → ι → ℝ := fun s ↦ V (t₀ + s)
  let N : ℝ → (ι → ℝ) → (ι → ℝ) := fun s _ ↦ g (t₀ + s)
  have hadd : Continuous fun s : ℝ ↦ t₀ + s := continuous_const.add continuous_id
  have hN_cont : Continuous fun s : ℝ ↦ N s (v s) := hg.comp hadd
  have hv_eq : ∀ s : ℝ, v s = NormedSpace.exp (s • (-A)) *ᵥ U₀ +
      ∫ σ in (0 : ℝ)..s, NormedSpace.exp ((s - σ) • (-A)) *ᵥ g (t₀ + σ) := fun s ↦ by
    dsimp only [v, V]
    have hshift := intervalIntegral.integral_comp_add_left
      (fun τ : ℝ ↦ NormedSpace.exp (-((t₀ + s) - τ) • A) *ᵥ g τ) t₀ (a := 0) (b := s)
    simp only [add_zero] at hshift
    rw [← hshift]
    congr 1
    · rw [add_sub_cancel_left, neg_smul, smul_neg]
    · refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      rw [show t₀ + s - (t₀ + σ) = s - σ by ring, neg_smul, smul_neg]
  have hv_cont : Continuous v := by
    let integrand : ℝ → ι → ℝ := fun σ ↦ NormedSpace.exp ((-σ) • (-A)) *ᵥ g (t₀ + σ)
    have hint_eq : integrand = fun σ ↦ NormedSpace.exp (σ • A) *ᵥ g (t₀ + σ) := by
      ext σ i; simp [integrand, neg_smul, smul_neg]
    have hint_cont : Continuous integrand := hint_eq ▸ continuous_exp_smul_mulVec A (hg.comp hadd)
    have hprim_cont : Continuous fun s : ℝ ↦ ∫ σ in (0 : ℝ)..s, integrand σ :=
      continuous_iff_continuousAt.2 fun s ↦ (intervalIntegral.integral_hasDerivAt_right
        (hint_cont.intervalIntegrable 0 s) (hint_cont.stronglyMeasurableAtFilter volume (𝓝 s))
        hint_cont.continuousAt).continuousAt
    have hv_prod : v = fun s : ℝ ↦
        NormedSpace.exp (s • (-A)) *ᵥ (U₀ + ∫ σ in (0 : ℝ)..s, integrand σ) := by
      ext s i
      rw [hv_eq s, Matrix.mulVec_add,
        exp_smul_mulVec_intervalIntegral (-A) s 0 s (hint_cont.intervalIntegrable 0 s)]
      have hcongr : ∫ σ in (0 : ℝ)..s, NormedSpace.exp ((s - σ) • (-A)) *ᵥ g (t₀ + σ) =
          ∫ σ in (0 : ℝ)..s, NormedSpace.exp (s • (-A)) *ᵥ integrand σ :=
        intervalIntegral.integral_congr fun σ _ ↦ by
          dsimp only [integrand]
          rw [Matrix.mulVec_mulVec, exp_smul_mul_exp_smul, ← sub_eq_add_neg]
      rw [hcongr]
    rw [hv_prod]
    exact continuous_exp_smul_mulVec (-A) (continuous_const.add hprim_cont)
  have hv_duh : ∀ t' τ : ℝ, v (t' + τ) = NormedSpace.exp (τ • (-A)) *ᵥ v t' +
      ∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • (-A)) *ᵥ N (t' + s) (v (t' + s)) := by
    intro t' τ
    rw [hv_eq (t' + τ), hv_eq t', Matrix.mulVec_add, Matrix.mulVec_mulVec,
      exp_smul_mul_exp_smul, add_comm τ t']
    have hg_shift : Continuous fun s : ℝ ↦ g (t₀ + s) := hg.comp hadd
    have hint_cont := continuous_exp_sub_smul_mulVec (-A) (t' + τ) hg_shift
    have hint_t' := continuous_exp_sub_smul_mulVec (-A) t' hg_shift
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hint_cont.intervalIntegrable (μ := volume) 0 t')
      (hint_cont.intervalIntegrable (μ := volume) t' (t' + τ))).symm
    have hfirst : NormedSpace.exp (τ • (-A)) *ᵥ
        (∫ σ in (0 : ℝ)..t', NormedSpace.exp ((t' - σ) • (-A)) *ᵥ g (t₀ + σ)) =
        ∫ σ in (0 : ℝ)..t', NormedSpace.exp ((t' + τ - σ) • (-A)) *ᵥ g (t₀ + σ) := by
      rw [exp_smul_mulVec_intervalIntegral (-A) τ 0 t' (hint_t'.intervalIntegrable 0 t')]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      rw [Matrix.mulVec_mulVec, exp_smul_mul_exp_smul, show τ + (t' - σ) = t' + τ - σ by ring]
    have hsecond : ∫ r in t'..(t' + τ),
        NormedSpace.exp ((t' + τ - r) • (-A)) *ᵥ g (t₀ + r) =
        ∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • (-A)) *ᵥ N (t' + s) (v (t' + s)) := by
      have hshift := intervalIntegral.integral_comp_add_left
        (fun r : ℝ ↦ NormedSpace.exp ((t' + τ - r) • (-A)) *ᵥ g (t₀ + r)) t' (a := 0) (b := τ)
      simp only [add_zero] at hshift
      rw [← hshift]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [N, show t' + τ - (t' + s) = τ - s by ring]
    rw [hsplit, hfirst, hsecond, add_assoc]
  have hv_sol : NumericalAnalysis.IsSemilinearMatrixODESolution (-A) N v :=
    (NumericalAnalysis.isSemilinearMatrixODESolution_iff_duhamel hN_cont).mpr ⟨hv_cont, hv_duh⟩
  have hV_eq : V = fun x ↦ v (x - t₀) := by ext x i; simp [v]
  refine ⟨by simp [V], hV_eq ▸ hv_cont.comp (continuous_id.sub continuous_const), fun t ↦ ?_⟩
  have hv_deriv := (hv_sol (t - t₀)).scomp t ((hasDerivAt_id t).sub_const t₀)
  simp only [Function.comp_def, id_eq, add_sub_cancel, one_smul, Matrix.neg_mulVec, N] at hv_deriv
  rw [hV_eq]; simpa [v] using hv_deriv

private noncomputable def clampedDuhamel (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ))
    (U₀ : ι → ℝ) (t₀ T : ℝ) (U : ℝ → ι → ℝ) (t : ℝ) : ι → ℝ :=
  NormedSpace.exp (-(t - t₀) • A) *ᵥ U₀ +
    ∫ τ in t₀..t, NormedSpace.exp (-(t - τ) • A) *ᵥ
      F (U (max t₀ (min τ T))) (max t₀ (min τ T))

private lemma clampedDuhamel_spec (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ)) (U₀ : ι → ℝ)
    {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {U : ℝ → (ι → ℝ)}
    (hF : ContinuousOn (fun t ↦ F (U t) t) (Set.Icc t₀ T)) :
    let V := clampedDuhamel A F U₀ t₀ T U
    V t₀ = U₀ ∧ Continuous V ∧
      (∀ t : ℝ, HasDerivAt V
        (-(A *ᵥ V t) + F (U (max t₀ (min t T))) (max t₀ (min t T))) t) ∧
      ∀ t ∈ Set.Icc t₀ T,
        V t = NormedSpace.exp (-(t - t₀) • A) *ᵥ U₀ +
          ∫ τ in t₀..t, NormedSpace.exp (-(t - τ) • A) *ᵥ F (U τ) τ := by
  let g : ℝ → ι → ℝ := fun t ↦ F (U (max t₀ (min t T))) (max t₀ (min t T))
  have hg_cont : Continuous g := hF.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const)) (clamp_mem_Icc ht₀T)
  have haux := clamp_duhamel_auxiliary A U₀ hg_cont t₀
  refine ⟨haux.1, haux.2.1, haux.2.2, fun t ht ↦ ?_⟩
  rw [clampedDuhamel]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτ_mem : τ ∈ Set.Icc t₀ T :=
    Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr ht₀T) ht hτ
  simp [clamp_eq_self hτ_mem]

private lemma W_eq_zero_imp_U_eq_V {A : Matrix ι ι ℝ} {U V : ℝ → ι → ℝ} {t₀ t : ℝ}
    (hW : NormedSpace.exp ((t - t₀) • A) *ᵥ (U t - V t) = 0) : U t = V t := by
  have hmul := congrArg (fun v : ι → ℝ ↦ NormedSpace.exp (-(t - t₀) • A) *ᵥ v) hW
  rw [Matrix.mulVec_mulVec, exp_smul_mul_exp_smul, neg_add_cancel, zero_smul,
    NormedSpace.exp_zero, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
  exact sub_eq_zero.mp hmul

/-- Duhamel's variation-of-constants equivalence on `[t₀, T]` for the semilinear ODE system
`dU/dt + A U = F(U, t)` (`Eqs. (1.2)–(1.3)` with the corrected `-A` sign in the matrix
exponentials).

Because `U` is only constrained on the closed interval `Set.Icc t₀ T`, the differential equation
on `[t₀, T]` is formulated intrinsically via `HasDerivWithinAt` on `Set.Icc t₀ T` (which agrees
with `HasDerivAt` on the open interior `Set.Ioo t₀ T`, see `duhamel_neg_interior_iff`). -/
theorem duhamel_neg_iff (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ)) (U₀ : ι → ℝ)
    {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {U : ℝ → (ι → ℝ)}
    (hF : ContinuousOn (fun t ↦ F (U t) t) (Set.Icc t₀ T)) :
    (U t₀ = U₀ ∧ ContinuousOn U (Set.Icc t₀ T) ∧
      ∀ t ∈ Set.Icc t₀ T,
        HasDerivWithinAt U (-(A *ᵥ U t) + F (U t) t) (Set.Icc t₀ T) t) ↔
    (ContinuousOn U (Set.Icc t₀ T) ∧
      ∀ t ∈ Set.Icc t₀ T,
        U t = NormedSpace.exp (-(t - t₀) • A) *ᵥ U₀ +
          ∫ τ in t₀..t, NormedSpace.exp (-(t - τ) • A) *ᵥ F (U τ) τ) := by
  obtain ⟨hV_t0, _, hV_deriv, hV_eq_F⟩ := clampedDuhamel_spec A F U₀ ht₀T hF
  set V := clampedDuhamel A F U₀ t₀ T U
  constructor
  · rintro ⟨hU0, hU_cont, hU_deriv⟩
    refine ⟨hU_cont, fun t ht ↦ ?_⟩
    rw [← hV_eq_F t ht]
    let W : ℝ → ι → ℝ := fun r ↦ NormedSpace.exp ((r - t₀) • A) *ᵥ (U r - V r)
    have hW_deriv : ∀ r ∈ Set.Icc t₀ T, HasDerivWithinAt W 0 (Set.Icc t₀ T) r := fun r hr ↦ by
      have hdiff : HasDerivWithinAt (fun s ↦ U s - V s) (-(A *ᵥ (U r - V r))) (Set.Icc t₀ T) r := by
        refine ((hU_deriv r hr).sub (hV_deriv r).hasDerivWithinAt).congr_deriv ?_
        rw [clamp_eq_self hr, Matrix.mulVec_sub]; abel
      refine (hasDerivWithinAt_exp_smul_mulVec_apply A hdiff).congr_deriv ?_
      have hcomm : A * NormedSpace.exp ((r - t₀) • A) = NormedSpace.exp ((r - t₀) • A) * A :=
        ((Commute.refl A).smul_right (r - t₀)).exp_right
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, Matrix.mulVec_neg, add_neg_cancel]
    have hW_bound : ∀ r ∈ Set.Icc t₀ T, ‖(0 : ι → ℝ)‖ ≤ 0 := fun _ _ ↦ le_rfl.trans (by simp)
    have hW_dist := (convex_Icc t₀ T).norm_image_sub_le_of_norm_hasDerivWithin_le
      hW_deriv hW_bound (Set.left_mem_Icc.mpr ht₀T) ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hW_dist
    exact W_eq_zero_imp_U_eq_V (hW_dist.trans (by simp [W, hU0, hV_t0]))
  · rintro ⟨hU_cont, hU_duh⟩
    have hUV : Set.EqOn U V (Set.Icc t₀ T) := fun t ht ↦ (hU_duh t ht).trans (hV_eq_F t ht).symm
    refine ⟨(hUV (Set.left_mem_Icc.mpr ht₀T)).trans hV_t0, hU_cont, fun t ht ↦ ?_⟩
    refine (((hV_deriv t).hasDerivWithinAt).congr hUV (hUV ht)).congr_deriv ?_
    rw [← hUV ht, clamp_eq_self ht]

/-- Interior `HasDerivAt` variant of `duhamel_neg_iff` on `[t₀, T]`: continuity on `[t₀, T]` and
the Duhamel formula on `[t₀, T]` are equivalent to `U t₀ = U₀`, continuity on `[t₀, T]`, and
solving `dU/dt + A U = F(U, t)` in the two-sided `HasDerivAt` sense on the open interior
`Set.Ioo t₀ T`. -/
theorem duhamel_neg_interior_iff (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ)) (U₀ : ι → ℝ)
    {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {U : ℝ → (ι → ℝ)}
    (hF : ContinuousOn (fun t ↦ F (U t) t) (Set.Icc t₀ T)) :
    (U t₀ = U₀ ∧ ContinuousOn U (Set.Icc t₀ T) ∧
      ∀ t ∈ Set.Ioo t₀ T, HasDerivAt U (-(A *ᵥ U t) + F (U t) t) t) ↔
    (ContinuousOn U (Set.Icc t₀ T) ∧
      ∀ t ∈ Set.Icc t₀ T,
        U t = NormedSpace.exp (-(t - t₀) • A) *ᵥ U₀ +
          ∫ τ in t₀..t, NormedSpace.exp (-(t - τ) • A) *ᵥ F (U τ) τ) := by
  obtain ⟨hV_t0, hV_cont, hV_deriv, hV_eq_F⟩ := clampedDuhamel_spec A F U₀ ht₀T hF
  set V := clampedDuhamel A F U₀ t₀ T U
  constructor
  · rintro ⟨hU0, hU_cont, hU_deriv⟩
    refine ⟨hU_cont, fun t ht ↦ ?_⟩
    rw [← hV_eq_F t ht]
    rcases eq_or_lt_of_le ht₀T with rfl | hlt
    · rw [le_antisymm ht.2 ht.1, hU0, hV_t0]
    · let W : ℝ → ι → ℝ := fun r ↦ NormedSpace.exp ((r - t₀) • A) *ᵥ (U r - V r)
      have hW_cont : ContinuousOn W (Set.Icc t₀ T) := by
        open scoped Matrix.Norms.Operator in
        have hexp : Continuous fun r : ℝ ↦ NormedSpace.exp ((r - t₀) • A) :=
          (differentiable_exp_smul_const ℝ A).continuous.comp (continuous_id.sub continuous_const)
        refine continuousOn_pi.2 fun i ↦ continuousOn_finsetSum _ fun l _ ↦ ?_
        exact (hexp.matrix_elem i l).continuousOn.mul
          ((continuous_apply l).comp_continuousOn (hU_cont.sub hV_cont.continuousOn))
      have hW_deriv : ∀ r ∈ Set.Ioo t₀ T, HasDerivAt W 0 r := fun r hr ↦ by
        have hdiff : HasDerivAt (fun s ↦ U s - V s) (-(A *ᵥ (U r - V r))) r := by
          refine ((hU_deriv r hr).sub (hV_deriv r)).congr_deriv ?_
          rw [clamp_eq_self (Set.Ioo_subset_Icc_self hr), Matrix.mulVec_sub]; abel
        have hW_r := hasDerivWithinAt_exp_smul_mulVec_apply (s := Set.univ) (t₀ := t₀) A
          hdiff.hasDerivWithinAt
        rw [hasDerivWithinAt_univ] at hW_r
        have hcomm : A * NormedSpace.exp ((r - t₀) • A) = NormedSpace.exp ((r - t₀) • A) * A :=
          ((Commute.refl A).smul_right (r - t₀)).exp_right
        refine hW_r.congr_deriv ?_
        rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, Matrix.mulVec_neg, add_neg_cancel]
      obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
        (convex_Ioo t₀ T).isPreconnected
        (fun r hr ↦ (hW_deriv r hr).differentiableAt.differentiableWithinAt)
        fun r hr ↦ (hW_deriv r hr).deriv
      have hW_eq_c : ∀ r ∈ Set.Icc t₀ T, W r = c := fun r hr ↦ by
        have hmem_cl : r ∈ closure (Set.Ioo t₀ T) := by rw [closure_Ioo (ne_of_lt hlt)]; exact hr
        have hlim_ioo : Tendsto W (𝓝[Set.Ioo t₀ T] r) (𝓝 (W r)) :=
          (hW_cont.continuousWithinAt hr).mono_left (nhdsWithin_mono r Set.Ioo_subset_Icc_self)
        have hlim_const : Tendsto W (𝓝[Set.Ioo t₀ T] r) (𝓝 c) :=
          tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hc s hs).symm)
        have hne : NeBot (𝓝[Set.Ioo t₀ T] r) := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
        exact tendsto_nhds_unique hlim_ioo hlim_const
      have hW_t : W t = 0 := by
        rw [hW_eq_c t ht, ← hW_eq_c t₀ (Set.left_mem_Icc.mpr ht₀T)]
        simp [W, hU0, hV_t0]
      exact W_eq_zero_imp_U_eq_V hW_t
  · rintro ⟨hU_cont, hU_duh⟩
    have hUV : Set.EqOn U V (Set.Icc t₀ T) := fun t ht ↦ (hU_duh t ht).trans (hV_eq_F t ht).symm
    refine ⟨(hUV (Set.left_mem_Icc.mpr ht₀T)).trans hV_t0, hU_cont, fun t ht ↦ ?_⟩
    have hev : U =ᶠ[𝓝 t] V :=
      Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦ hUV hr
    refine ((hV_deriv t).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [← hUV (Set.Ioo_subset_Icc_self ht), clamp_eq_self (Set.Ioo_subset_Icc_self ht)]

/-- Global Duhamel variation-of-constants equivalence on $\mathbb{R}$ for `dU/dt + A U = F(U, t)`
with initial time `t₀ : ℝ`, proved directly by shifting time `s ↦ t₀ + s` in
`NumericalAnalysis.isSemilinearMatrixODESolution_iff_duhamel` with `-A`. -/
theorem duhamel_neg_global_iff (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ)) (U₀ : ι → ℝ)
    (t₀ : ℝ) {U : ℝ → (ι → ℝ)} (hF : Continuous fun t ↦ F (U t) t) :
    (U t₀ = U₀ ∧ ∀ t : ℝ, HasDerivAt U (-(A *ᵥ U t) + F (U t) t) t) ↔
    (Continuous U ∧
      ∀ t : ℝ, U t = NormedSpace.exp (-(t - t₀) • A) *ᵥ U₀ +
        ∫ τ in t₀..t, NormedSpace.exp (-(t - τ) • A) *ᵥ F (U τ) τ) := by
  let u : ℝ → ι → ℝ := fun s ↦ U (t₀ + s)
  let N : ℝ → (ι → ℝ) → (ι → ℝ) := fun s v ↦ F v (t₀ + s)
  have hN : Continuous fun s ↦ N s (u s) := hF.comp (continuous_const.add continuous_id)
  have hbridge := NumericalAnalysis.isSemilinearMatrixODESolution_iff_duhamel
    (L := -A) (N := N) (u := u) hN
  constructor
  · rintro ⟨hU0, hU_deriv⟩
    have hu_sol : NumericalAnalysis.IsSemilinearMatrixODESolution (-A) N u := fun s ↦ by
      have h := (hU_deriv (t₀ + s)).scomp s ((hasDerivAt_id s).const_add t₀)
      simpa only [Function.comp_def, id_eq, one_smul, Matrix.neg_mulVec, N] using h
    obtain ⟨hu_cont, hu_duh⟩ := hbridge.mp hu_sol
    have hU_cont : Continuous U := by
      have hU_eq : U = fun t ↦ u (t - t₀) := by ext t i; simp [u]
      rw [hU_eq]
      exact hu_cont.comp (continuous_id.sub continuous_const)
    refine ⟨hU_cont, fun t ↦ ?_⟩
    have ht := hu_duh 0 (t - t₀)
    simp only [u, add_zero, zero_add, add_sub_cancel, hU0] at ht
    rw [ht]
    congr 1
    · rw [neg_smul, smul_neg]
    · have hshift := intervalIntegral.integral_comp_add_left
        (fun τ : ℝ ↦ NormedSpace.exp (-(t - τ) • A) *ᵥ F (U τ) τ) t₀ (a := 0) (b := t - t₀)
      simp only [add_zero, add_sub_cancel] at hshift
      rw [← hshift]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [show t - (t₀ + s) = (t - t₀) - s by ring, neg_smul, smul_neg]
  · rintro ⟨_, hU_duh⟩
    have hU0 : U t₀ = U₀ := by simpa using hU_duh t₀
    let V : ℝ → ι → ℝ := fun t ↦
      NormedSpace.exp (-(t - t₀) • A) *ᵥ U₀ +
        ∫ τ in t₀..t, NormedSpace.exp (-(t - τ) • A) *ᵥ F (U τ) τ
    have hV_deriv : ∀ t : ℝ, HasDerivAt V (-(A *ᵥ V t) + F (U t) t) t :=
      (clamp_duhamel_auxiliary A U₀ hF t₀).2.2
    have hUV : U = V := by
      ext t i; exact congr_fun (hU_duh t) i
    refine ⟨hU0, fun t ↦ ?_⟩
    refine ((hV_deriv t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ congr_fun hUV r)).congr_deriv ?_
    rw [hUV]

end

/-- Counterexample to the positive-exponent sign printed in Eq. (1.3) of
`ETDRK4RDP_Scheme_Paper.tex`: for `ι = Fin 1`, `A = 1`, `F = 0`, `t₀ = 0`, and `U₀ = 1`,
`U t = fun _ ↦ Real.exp (-t)` solves `dU/dt + A U = F(U, t)` with `U 0 = U₀`, yet
`U 1 ≠ NormedSpace.exp ((1 - 0) • A) *ᵥ U₀ + ∫ τ in 0..1, ...`. -/
theorem eq1_3_sign_erratum_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun _ _ ↦ 0
    let U₀ : Fin 1 → ℝ := fun _ ↦ 1
    let U : ℝ → (Fin 1 → ℝ) := fun t _ ↦ Real.exp (-t)
    U 0 = U₀ ∧
      (∀ t : ℝ, HasDerivAt U (-(A *ᵥ U t) + F (U t) t) t) ∧
      U 1 ≠ NormedSpace.exp (((1 : ℝ) - 0) • A) *ᵥ U₀ +
        ∫ τ in (0 : ℝ)..1, NormedSpace.exp (((1 : ℝ) - τ) • A) *ᵥ F (U τ) τ := by
  intro A F U₀ U
  refine ⟨by ext i; simp [U, U₀], fun t ↦ ?_, fun heq ↦ ?_⟩
  · rw [hasDerivAt_pi]; intro i
    simp only [A, F, Matrix.one_mulVec, add_zero, U]
    simpa [Function.comp_def, mul_neg_one, neg_mul] using
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  · have h0 := congr_fun heq 0
    simp only [F, Matrix.mulVec_zero, intervalIntegral.integral_zero, add_zero] at h0
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ (1 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j; simp
    have hr : (NormedSpace.exp (((1 : ℝ) - 0) • A) *ᵥ U₀) 0 = Real.exp 1 := by
      dsimp only [A]
      rw [sub_zero, one_smul, h1, Matrix.exp_diagonal, Matrix.mulVec_diagonal, Pi.coe_exp,
        ← Real.exp_eq_exp_ℝ]
      simp [U₀]
    rw [hr] at h0
    exact (Real.exp_strictMono (by norm_num : (-1 : ℝ) < 1)).ne h0

/-- Non-degenerate witness for `duhamel_neg_iff` on `ι = Fin 1`, `A = 1`, `F = 0`, `t₀ = 0`,
`T = 1`, `U₀ = 1`, and `U t = fun _ ↦ Real.exp (-t)`, verifying `U 1 ≠ 0` and both sides of the
variation-of-constants equivalence. -/
theorem duhamel_neg_iff_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun _ _ ↦ 0
    let U₀ : Fin 1 → ℝ := fun _ ↦ 1
    let U : ℝ → (Fin 1 → ℝ) := fun t _ ↦ Real.exp (-t)
    U 1 ≠ 0 ∧
      (U 0 = U₀ ∧ ContinuousOn U (Set.Icc 0 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt U (-(A *ᵥ U t) + F (U t) t) (Set.Icc 0 1) t) ∧
      (ContinuousOn U (Set.Icc 0 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          U t = NormedSpace.exp (-(t - 0) • A) *ᵥ U₀ +
            ∫ τ in (0 : ℝ)..t, NormedSpace.exp (-(t - τ) • A) *ᵥ F (U τ) τ) := by
  intro A F U₀ U
  have hne : U 1 ≠ 0 := fun h ↦ Real.exp_ne_zero (-1) (congr_fun h 0)
  have hU0 : U 0 = U₀ := by ext i; simp [U, U₀]
  have hU_cont : ContinuousOn U (Set.Icc 0 1) :=
    (continuous_pi fun _ ↦ Real.continuous_exp.comp continuous_neg).continuousOn
  have hU_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt U (-(A *ᵥ U t) + F (U t) t) (Set.Icc 0 1) t := by
    intro t _
    refine HasDerivAt.hasDerivWithinAt ?_
    rw [hasDerivAt_pi]
    intro i
    simp only [A, F, Matrix.one_mulVec, add_zero, U]
    simpa [Function.comp_def, mul_neg_one, neg_mul] using
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  have hF : ContinuousOn (fun t ↦ F (U t) t) (Set.Icc (0 : ℝ) 1) := continuousOn_const
  exact ⟨hne, ⟨hU0, hU_cont, hU_deriv⟩,
    (duhamel_neg_iff A F U₀ zero_le_one hF).mp ⟨hU0, hU_cont, hU_deriv⟩⟩

end Duhamel

/-! ### Section 4.1: Dirichlet Model Problem -/

section DirichletModel

/-- Exact solution $u(x, y, t) = \mathrm{e}^{-3t}\cos(x)\cos(y)$ for the Section 4.1 Dirichlet
and Section 4.2 Neumann model problems. -/
noncomputable def exactSol41 (x y t : ℝ) : ℝ :=
  Real.exp (-3 * t) * Real.cos x * Real.cos y

/-- Definitional unfolding of `exactSol41`. -/
theorem exactSol41_def (x y t : ℝ) :
    exactSol41 x y t = Real.exp (-3 * t) * Real.cos x * Real.cos y := rfl

/-- Initial condition at $t = 0$: $u(x, y, 0) = \cos(x)\cos(y)$. -/
@[simp, grind =]
theorem exactSol41_initial (x y : ℝ) :
    exactSol41 x y 0 = Real.cos x * Real.cos y := by
  simp [exactSol41_def]

/-- Time derivative of `exactSol41`: $\partial_t u(x, y, t) = -3 u(x, y, t)$. -/
theorem hasDerivAt_exactSol41_t (x y t : ℝ) :
    HasDerivAt (fun τ ↦ exactSol41 x y τ) (-3 * exactSol41 x y t) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-3 * τ)) (-3 * Real.exp (-3 * t)) t := by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_exp (-3 * t)).comp t ((hasDerivAt_id t).const_mul (-3))
  refine ((h1.mul_const (Real.cos x)).mul_const (Real.cos y)).congr_deriv ?_
  rw [exactSol41_def]; ring

/-- First spatial $x$-derivative of `exactSol41`. -/
theorem hasDerivAt_exactSol41_x (x y t : ℝ) :
    HasDerivAt (fun ξ ↦ exactSol41 ξ y t)
      (-(Real.exp (-3 * t) * Real.sin x * Real.cos y)) x := by
  refine (((Real.hasDerivAt_cos x).const_mul (Real.exp (-3 * t))).mul_const
    (Real.cos y)).congr_deriv ?_
  ring

/-- Second spatial $x$-derivative of `exactSol41`: $\partial_{xx} u(x, y, t) = -u(x, y, t)$. -/
theorem hasDerivAt_exactSol41_xx (x y t : ℝ) :
    HasDerivAt (fun ξ ↦ deriv (fun ζ ↦ exactSol41 ζ y t) ξ) (-exactSol41 x y t) x := by
  have hderiv : (fun ξ ↦ deriv (fun ζ ↦ exactSol41 ζ y t) ξ) =
      fun ξ ↦ -(Real.exp (-3 * t) * Real.sin ξ * Real.cos y) := by
    ext ξ; exact (hasDerivAt_exactSol41_x ξ y t).deriv
  rw [hderiv]
  exact (((Real.hasDerivAt_sin x).const_mul (Real.exp (-3 * t))).mul_const (Real.cos y)).neg

/-- First spatial $y$-derivative of `exactSol41`. -/
theorem hasDerivAt_exactSol41_y (x y t : ℝ) :
    HasDerivAt (fun η ↦ exactSol41 x η t)
      (-(Real.exp (-3 * t) * Real.cos x * Real.sin y)) y := by
  refine ((Real.hasDerivAt_cos y).const_mul (Real.exp (-3 * t) * Real.cos x)).congr_deriv ?_
  ring

/-- Second spatial $y$-derivative of `exactSol41`: $\partial_{yy} u(x, y, t) = -u(x, y, t)$. -/
theorem hasDerivAt_exactSol41_yy (x y t : ℝ) :
    HasDerivAt (fun η ↦ deriv (fun ζ ↦ exactSol41 x ζ t) η) (-exactSol41 x y t) y := by
  have hderiv : (fun η ↦ deriv (fun ζ ↦ exactSol41 x ζ t) η) =
      fun η ↦ -(Real.exp (-3 * t) * Real.cos x * Real.sin η) := by
    ext η; exact (hasDerivAt_exactSol41_y x η t).deriv
  rw [hderiv]
  exact ((Real.hasDerivAt_sin y).const_mul (Real.exp (-3 * t) * Real.cos x)).neg

/-- Verification that `exactSol41` satisfies $\partial_t u = \partial_{xx} u + \partial_{yy} u - u$
everywhere on $\mathbb{R}^3$. -/
theorem exactSol41_satisfies_pde (x y t : ℝ) :
    deriv (fun τ ↦ exactSol41 x y τ) t =
      iteratedDeriv 2 (fun ξ ↦ exactSol41 ξ y t) x +
        iteratedDeriv 2 (fun η ↦ exactSol41 x η t) y - exactSol41 x y t := by
  rw [(hasDerivAt_exactSol41_t x y t).deriv, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_exactSol41_xx x y t).deriv,
    (hasDerivAt_exactSol41_yy x y t).deriv]
  ring

/-- Homogeneous Dirichlet boundary condition in $x$ at $x = \pm \pi / 2$. -/
theorem exactSol41_dirichlet_bc_x (y t : ℝ) :
    exactSol41 (-Real.pi / 2) y t = 0 ∧ exactSol41 (Real.pi / 2) y t = 0 := by
  simp [exactSol41_def, neg_div]

/-- Homogeneous Dirichlet boundary condition in $y$ at $y = \pm \pi / 2$. -/
theorem exactSol41_dirichlet_bc_y (x t : ℝ) :
    exactSol41 x (-Real.pi / 2) t = 0 ∧ exactSol41 x (Real.pi / 2) t = 0 := by
  simp [exactSol41_def, neg_div]

/-- Mesh step size $h = \pi / (m + 1)$ on $[-\pi/2, \pi/2]$ for the Section 4.1 Dirichlet
model problem. -/
theorem meshStep_dirichlet41 (m : ℕ) :
    meshStep (-Real.pi / 2) (Real.pi / 2) m = Real.pi / ((m : ℝ) + 1) := by
  rw [meshStep_def]
  ring

/-- Homogeneous Dirichlet boundary condition for `exactSol41` at the spatial grid endpoints
$x_0 = -\pi/2$ and $x_{m+1} = \pi/2$ in Section 4.1. -/
theorem exactSol41_dirichlet_grid_bdy (m : ℕ) (y t : ℝ) :
    exactSol41 (gridNode (-Real.pi / 2) (Real.pi / 2) m 0) y t = 0 ∧
      exactSol41 (gridNode (-Real.pi / 2) (Real.pi / 2) m ((m : ℤ) + 1)) y t = 0 := by
  rw [gridNode_zero, gridNode_last]
  exact exactSol41_dirichlet_bc_x y t

end DirichletModel

/-! ### Section 4.2: Neumann Model Problem -/

section NeumannModel

/-- Homogeneous Neumann boundary condition in $x$ at $x = \pm \pi$. -/
theorem exactSol41_neumann_bc_x (y t : ℝ) :
    deriv (fun ξ ↦ exactSol41 ξ y t) (-Real.pi) = 0 ∧
      deriv (fun ξ ↦ exactSol41 ξ y t) Real.pi = 0 := by
  rw [(hasDerivAt_exactSol41_x (-Real.pi) y t).deriv, (hasDerivAt_exactSol41_x Real.pi y t).deriv]
  simp

/-- Homogeneous Neumann boundary condition in $y$ at $y = \pm \pi$. -/
theorem exactSol41_neumann_bc_y (x t : ℝ) :
    deriv (fun η ↦ exactSol41 x η t) (-Real.pi) = 0 ∧
      deriv (fun η ↦ exactSol41 x η t) Real.pi = 0 := by
  rw [(hasDerivAt_exactSol41_y x (-Real.pi) t).deriv, (hasDerivAt_exactSol41_y x Real.pi t).deriv]
  simp

private lemma iteratedDeriv_cos_formula :
    ∀ k : ℕ, (iteratedDeriv (2 * k) Real.cos = fun x ↦ (-1 : ℝ) ^ k * Real.cos x) ∧
      (iteratedDeriv (2 * k + 1) Real.cos = fun x ↦ (-1 : ℝ) ^ (k + 1) * Real.sin x)
  | 0 => ⟨by ext x; simp [iteratedDeriv_zero], by ext x; simp [iteratedDeriv_one, Real.deriv_cos]⟩
  | k + 1 => by
    have ih := iteratedDeriv_cos_formula k
    have heven : iteratedDeriv (2 * (k + 1)) Real.cos =
        fun x ↦ (-1 : ℝ) ^ (k + 1) * Real.cos x := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, iteratedDeriv_succ, ih.2]
      ext x; simp [((Real.hasDerivAt_sin x).const_mul ((-1 : ℝ) ^ (k + 1))).deriv]
    have hodd : iteratedDeriv (2 * (k + 1) + 1) Real.cos =
        fun x ↦ (-1 : ℝ) ^ ((k + 1) + 1) * Real.sin x := by
      rw [iteratedDeriv_succ, heven]
      ext x; rw [((Real.hasDerivAt_cos x).const_mul ((-1 : ℝ) ^ (k + 1))).deriv]; simp [pow_succ]
    exact ⟨heven, hodd⟩

/-- Vanishing of the third and fifth spatial $x$-derivatives of `exactSol41` at the Neumann
boundary points $x = \pm \pi$. -/
theorem exactSol41_odd_derivs_bc_x (y t : ℝ) :
    iteratedDeriv 3 (fun ξ ↦ exactSol41 ξ y t) (-Real.pi) = 0 ∧
      iteratedDeriv 3 (fun ξ ↦ exactSol41 ξ y t) Real.pi = 0 ∧
      iteratedDeriv 5 (fun ξ ↦ exactSol41 ξ y t) (-Real.pi) = 0 ∧
      iteratedDeriv 5 (fun ξ ↦ exactSol41 ξ y t) Real.pi = 0 := by
  have hfun : (fun ξ ↦ exactSol41 ξ y t) =
      fun ξ ↦ (Real.exp (-3 * t) * Real.cos y) * Real.cos ξ := by
    ext ξ; rw [exactSol41_def]; ring
  have hodd (k : ℕ) (x : ℝ) :
      iteratedDeriv (2 * k + 1) (fun ξ ↦ (Real.exp (-3 * t) * Real.cos y) * Real.cos ξ) x =
        (Real.exp (-3 * t) * Real.cos y) * ((-1 : ℝ) ^ (k + 1) * Real.sin x) := by
    rw [iteratedDeriv_const_mul_field, (iteratedDeriv_cos_formula k).2]
  rw [hfun]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (3 : ℕ) = 2 * 1 + 1 by norm_num, hodd 1 (-Real.pi)]; simp
  · rw [show (3 : ℕ) = 2 * 1 + 1 by norm_num, hodd 1 Real.pi]; simp
  · rw [show (5 : ℕ) = 2 * 2 + 1 by norm_num, hodd 2 (-Real.pi)]; simp
  · rw [show (5 : ℕ) = 2 * 2 + 1 by norm_num, hodd 2 Real.pi]; simp

/-- Vanishing of the third and fifth spatial $y$-derivatives of `exactSol41` at the Neumann
boundary points $y = \pm \pi$. -/
theorem exactSol41_odd_derivs_bc_y (x t : ℝ) :
    iteratedDeriv 3 (fun η ↦ exactSol41 x η t) (-Real.pi) = 0 ∧
      iteratedDeriv 3 (fun η ↦ exactSol41 x η t) Real.pi = 0 ∧
      iteratedDeriv 5 (fun η ↦ exactSol41 x η t) (-Real.pi) = 0 ∧
      iteratedDeriv 5 (fun η ↦ exactSol41 x η t) Real.pi = 0 := by
  have hfun : (fun η ↦ exactSol41 x η t) =
      fun η ↦ (Real.exp (-3 * t) * Real.cos x) * Real.cos η := by
    ext η; rw [exactSol41_def]
  have hodd (k : ℕ) (y : ℝ) :
      iteratedDeriv (2 * k + 1) (fun η ↦ (Real.exp (-3 * t) * Real.cos x) * Real.cos η) y =
        (Real.exp (-3 * t) * Real.cos x) * ((-1 : ℝ) ^ (k + 1) * Real.sin y) := by
    rw [iteratedDeriv_const_mul_field, (iteratedDeriv_cos_formula k).2]
  rw [hfun]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (3 : ℕ) = 2 * 1 + 1 by norm_num, hodd 1 (-Real.pi)]; simp
  · rw [show (3 : ℕ) = 2 * 1 + 1 by norm_num, hodd 1 Real.pi]; simp
  · rw [show (5 : ℕ) = 2 * 2 + 1 by norm_num, hodd 2 (-Real.pi)]; simp
  · rw [show (5 : ℕ) = 2 * 2 + 1 by norm_num, hodd 2 Real.pi]; simp

/-- Mesh step size $h = 2\pi / (m + 1)$ on $[-\pi, \pi]$ for the Section 4.2 Neumann model
problem. -/
theorem meshStep_neumann42 (m : ℕ) :
    meshStep (-Real.pi) Real.pi m = 2 * Real.pi / ((m : ℝ) + 1) := by
  rw [meshStep_def]
  ring

/-- Homogeneous Neumann boundary condition for `exactSol41` at the spatial grid endpoints
$x_0 = -\pi$ and $x_{m+1} = \pi$ in Section 4.2. -/
theorem exactSol41_neumann_grid_bdy (m : ℕ) (y t : ℝ) :
    deriv (fun ξ ↦ exactSol41 ξ y t) (gridNode (-Real.pi) Real.pi m 0) = 0 ∧
      deriv (fun ξ ↦ exactSol41 ξ y t) (gridNode (-Real.pi) Real.pi m ((m : ℤ) + 1)) = 0 := by
  rw [gridNode_zero, gridNode_last]
  exact exactSol41_neumann_bc_x y t

end NeumannModel

/-! ### Section 4.3: Michaelis–Menten Enzyme Kinetics -/

section MichaelisMenten

/-- Nonlinear Michaelis–Menten reaction term $f(u) = -\frac{u}{1 + u}$ from Section 4.3. -/
noncomputable def michaelisMentenReaction (u : ℝ) : ℝ := -(u / (1 + u))

/-- Definitional unfolding of `michaelisMentenReaction`. -/
theorem michaelisMentenReaction_def (u : ℝ) :
    michaelisMentenReaction u = -(u / (1 + u)) := rfl

/-- Evaluation of `michaelisMentenReaction` at $0$. -/
@[simp, grind =]
theorem michaelisMentenReaction_zero : michaelisMentenReaction 0 = 0 := by
  simp [michaelisMentenReaction_def]

/-- Non-positivity of `michaelisMentenReaction` on $[0, \infty)$. -/
theorem michaelisMentenReaction_nonpos {u : ℝ} (hu : 0 ≤ u) :
    michaelisMentenReaction u ≤ 0 :=
  neg_nonpos.mpr (div_nonneg hu (by linarith))

/-- Strict lower bound $-1 < -\frac{u}{1 + u}$ for $u \ge 0$. -/
theorem neg_one_lt_michaelisMentenReaction {u : ℝ} (hu : 0 ≤ u) :
    -1 < michaelisMentenReaction u := by
  rw [michaelisMentenReaction_def, neg_lt_neg_iff, div_lt_one (by linarith)]; linarith

/-- Derivative of `michaelisMentenReaction` away from $u = -1$:
$f'(u) = -\frac{1}{(1 + u)^2}$. -/
theorem hasDerivAt_michaelisMentenReaction {u : ℝ} (hu : u ≠ -1) :
    HasDerivAt michaelisMentenReaction (-1 / (1 + u) ^ 2) u := by
  have h1u : 1 + u ≠ 0 := fun h ↦ hu (by linarith)
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by simpa using (hasDerivAt_id u).const_add 1
  have hneg : HasDerivAt michaelisMentenReaction (-((1 * (1 + u) - u * 1) / (1 + u) ^ 2)) u :=
    ((hasDerivAt_id u).div hden h1u).neg
  refine hneg.congr_deriv ?_; ring

/-- Global 1-Lipschitz bound for `michaelisMentenReaction` on $[0, \infty)$. -/
theorem abs_michaelisMentenReaction_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |michaelisMentenReaction u - michaelisMentenReaction v| ≤ |u - v| := by
  have hprod : (1 : ℝ) ≤ (1 + u) * (1 + v) := by nlinarith
  have hdiff : michaelisMentenReaction u - michaelisMentenReaction v =
      (v - u) / ((1 + u) * (1 + v)) := by
    rw [michaelisMentenReaction_def, michaelisMentenReaction_def]
    field_simp [show 1 + u ≠ 0 by linarith, show 1 + v ≠ 0 by linarith]; ring
  rw [hdiff, abs_div, abs_of_pos (show 0 < (1 + u) * (1 + v) by positivity), abs_sub_comm]
  exact div_le_self (abs_nonneg (u - v)) hprod

/-- Mismatched initial and Dirichlet boundary data for Section 4.3:
any trajectory `u x y t` equal to $1$ at $t = 0$ on $[0, 1]^2$ and satisfying homogeneous
Dirichlet boundary conditions $u = 0$ on $\partial([0, 1]^2)$ for $t > 0$ fails to be
right-continuous in time at $t = 0$ at every boundary point $(x, y) \in \partial([0, 1]^2)$. -/
theorem mismatched_initial_boundary {u : ℝ → ℝ → ℝ → ℝ}
    (hinit : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, u x y 0 = 1)
    (hbc : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1) → ∀ t > 0, u x y t = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1) →
        ¬ ContinuousWithinAt (fun t ↦ u x y t) (Set.Ici 0) 0 := by
  intro x hx y hy hbdry hcont
  have hlim1 : Tendsto (fun t ↦ u x y t) (𝓝[>] 0) (𝓝 1) := by
    have h1 := hcont.tendsto.mono_left (nhdsWithin_mono (0 : ℝ) Set.Ioi_subset_Ici_self)
    simpa [hinit x hx y hy] using h1
  have hlim0 : Tendsto (fun t ↦ u x y t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hbc x hx y hy hbdry t ht).symm)
  exact zero_ne_one (tendsto_nhds_unique hlim0 hlim1)

/-- Concrete non-vacuity witness for `mismatched_initial_boundary`: the indicator trajectory
`u x y t := if t = 0 then 1 else 0` satisfies both the initial condition and the homogeneous
Dirichlet boundary condition for $t > 0$, and fails right-continuity at $t = 0$ at $(0, 0)$. -/
theorem mismatched_initial_boundary_witness :
    let u : ℝ → ℝ → ℝ → ℝ := fun _ _ t ↦ if t = 0 then 1 else 0
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, u x y 0 = 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        (x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1) → ∀ t > 0, u x y t = 0) ∧
      ¬ ContinuousWithinAt (fun t ↦ u 0 0 t) (Set.Ici 0) 0 := by
  intro u
  have hinit : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, u x y 0 = 1 :=
    fun _ _ _ _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hbc : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1) → ∀ t > 0, u x y t = 0 :=
    fun _ _ _ _ _ t ht ↦ ite_eq_right_iff.mpr fun ht0 ↦ absurd ht0 (ne_of_gt ht)
  exact ⟨hinit, hbc, mismatched_initial_boundary hinit hbc 0 (Set.left_mem_Icc.mpr zero_le_one)
    0 (Set.left_mem_Icc.mpr zero_le_one) (Or.inl rfl)⟩

end MichaelisMenten

/-! ### Section 4.4: 2D Brusselator Reaction-Diffusion System -/

section Brusselator

/-- Nonlinear reaction vector field of the Brusselator model:
$f(u, v) = (A + u^2 v - (B + 1) u,\; B u - u^2 v)$. -/
def brusselatorReaction (A B u v : ℝ) : ℝ × ℝ :=
  (A + u ^ 2 * v - (B + 1) * u, B * u - u ^ 2 * v)

/-- Definitional unfolding of `brusselatorReaction`. -/
theorem brusselatorReaction_def (A B u v : ℝ) :
    brusselatorReaction A B u v = (A + u ^ 2 * v - (B + 1) * u, B * u - u ^ 2 * v) := rfl

/-- First component of `brusselatorReaction`. -/
@[simp, grind =]
theorem brusselatorReaction_fst (A B u v : ℝ) :
    (brusselatorReaction A B u v).1 = A + u ^ 2 * v - (B + 1) * u := rfl

/-- Second component of `brusselatorReaction`. -/
@[simp, grind =]
theorem brusselatorReaction_snd (A B u v : ℝ) :
    (brusselatorReaction A B u v).2 = B * u - u ^ 2 * v := rfl

/-- Chemical inflow parameter $A = 1$ used in Section 4.4. -/
def brusselatorA : ℝ := 1

/-- Definitional unfolding of `brusselatorA`. -/
theorem brusselatorA_def : brusselatorA = 1 := rfl

/-- Chemical parameter $B = 3.4$ used in Section 4.4. -/
noncomputable def brusselatorB : ℝ := 34 / 10

/-- Definitional unfolding of `brusselatorB`. -/
theorem brusselatorB_def : brusselatorB = 34 / 10 := rfl

/-- Diffusion coefficient $\epsilon_1 = \epsilon_2 = 2 \cdot 10^{-3}$ used in Section 4.4. -/
noncomputable def brusselatorEps : ℝ := 2 / 1000

/-- Definitional unfolding of `brusselatorEps`. -/
theorem brusselatorEps_def : brusselatorEps = 2 / 1000 := rfl

/-- Initial concentration $u(x, y, 0) = \frac{1}{2} + y$ in Section 4.4. -/
noncomputable def brusselatorInitU (_x y : ℝ) : ℝ := 1 / 2 + y

/-- Definitional unfolding of `brusselatorInitU`. -/
theorem brusselatorInitU_def (x y : ℝ) : brusselatorInitU x y = 1 / 2 + y := rfl

/-- Initial concentration $v(x, y, 0) = 1 + 5x$ in Section 4.4. -/
def brusselatorInitV (x _y : ℝ) : ℝ := 1 + 5 * x

/-- Definitional unfolding of `brusselatorInitV`. -/
theorem brusselatorInitV_def (x y : ℝ) : brusselatorInitV x y = 1 + 5 * x := rfl

/-- Uniqueness of the Brusselator reaction equilibrium: for $A \ne 0$,
$(A + u^2 v - (B + 1) u,\; B u - u^2 v) = (0, 0)$ if and only if $u = A$ and $v = B / A$. -/
theorem brusselator_unique_equilibrium {A : ℝ} (hA : A ≠ 0) (B u v : ℝ) :
    brusselatorReaction A B u v = (0, 0) ↔ u = A ∧ v = B / A := by
  rw [Prod.ext_iff, brusselatorReaction_fst, brusselatorReaction_snd]
  constructor
  · rintro ⟨h1, h2⟩
    have hu : u = A := by linarith
    refine ⟨hu, ?_⟩
    rcases hu with rfl
    have hprod : u * (B - u * v) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with rfl | hbv
    · exact absurd rfl hA
    · exact (eq_div_iff hA).mpr (by linarith)
  · rintro ⟨rfl, rfl⟩
    field_simp [hA]
    constructor <;> ring

/-- Jacobian matrix $D_{(u,v)} f(u, v)$ of the Brusselator reaction vector field at $(u, v)$. -/
def brusselatorJacobian (B u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 2 * u * v - (B + 1)
    | 0, 1 => u ^ 2
    | 1, 0 => B - 2 * u * v
    | _, _ => -(u ^ 2)

/-- Definitional unfolding of `brusselatorJacobian`. -/
theorem brusselatorJacobian_def (B u v : ℝ) :
    brusselatorJacobian B u v =
      Matrix.of fun i j ↦ match i.1, j.1 with
        | 0, 0 => 2 * u * v - (B + 1)
        | 0, 1 => u ^ 2
        | 1, 0 => B - 2 * u * v
        | _, _ => -(u ^ 2) := rfl

/-- Top-left entry of `brusselatorJacobian`. -/
@[simp, grind =]
theorem brusselatorJacobian_zero_zero (B u v : ℝ) :
    brusselatorJacobian B u v 0 0 = 2 * u * v - (B + 1) := rfl

/-- Top-right entry of `brusselatorJacobian`. -/
@[simp, grind =]
theorem brusselatorJacobian_zero_one (B u v : ℝ) :
    brusselatorJacobian B u v 0 1 = u ^ 2 := rfl

/-- Bottom-left entry of `brusselatorJacobian`. -/
@[simp, grind =]
theorem brusselatorJacobian_one_zero (B u v : ℝ) :
    brusselatorJacobian B u v 1 0 = B - 2 * u * v := rfl

/-- Bottom-right entry of `brusselatorJacobian`. -/
@[simp, grind =]
theorem brusselatorJacobian_one_one (B u v : ℝ) :
    brusselatorJacobian B u v 1 1 = -(u ^ 2) := rfl

/-- Each entry of `brusselatorJacobian B u v` is the exact partial derivative of
`brusselatorReaction A B` with respect to $u$ or $v$ at $(u, v)$. -/
theorem hasDerivAt_brusselatorReaction_partials (A B u v : ℝ) :
    HasDerivAt (fun x ↦ (brusselatorReaction A B x v).1) (brusselatorJacobian B u v 0 0) u ∧
      HasDerivAt (fun y ↦ (brusselatorReaction A B u y).1) (brusselatorJacobian B u v 0 1) v ∧
      HasDerivAt (fun x ↦ (brusselatorReaction A B x v).2) (brusselatorJacobian B u v 1 0) u ∧
      HasDerivAt (fun y ↦ (brusselatorReaction A B u y).2) (brusselatorJacobian B u v 1 1) v := by
  have hu2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u ^ (2 - 1)) u := hasDerivAt_pow 2 u
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun x : ℝ ↦ A + x ^ 2 * v - (B + 1) * x)
        (2 * u * v - (B + 1)) u := by
      have h := (((hu2.mul_const v).const_add A).sub ((hasDerivAt_id u).const_mul (B + 1)))
      refine h.congr_deriv ?_
      ring
    simpa [brusselatorReaction_fst, brusselatorJacobian_zero_zero] using h1
  · have h2 : HasDerivAt (fun y : ℝ ↦ A + u ^ 2 * y - (B + 1) * u) (u ^ 2) v := by
      have h := (((hasDerivAt_id v).const_mul (u ^ 2)).const_add A).sub_const ((B + 1) * u)
      refine h.congr_deriv ?_
      ring
    simpa [brusselatorReaction_fst, brusselatorJacobian_zero_one] using h2
  · have h3 : HasDerivAt (fun x : ℝ ↦ B * x - x ^ 2 * v) (B - 2 * u * v) u := by
      have h := ((hasDerivAt_id u).const_mul B).sub (hu2.mul_const v)
      refine h.congr_deriv ?_
      ring
    simpa [brusselatorReaction_snd, brusselatorJacobian_one_zero] using h3
  · have h4 : HasDerivAt (fun y : ℝ ↦ B * u - u ^ 2 * y) (-(u ^ 2)) v := by
      have h := ((hasDerivAt_id v).const_mul (u ^ 2)).const_sub (B * u)
      refine h.congr_deriv ?_
      ring
    simpa [brusselatorReaction_snd, brusselatorJacobian_one_one] using h4

/-- Trace of the Brusselator Jacobian at the unique equilibrium $(A, B / A)$:
$\mathrm{tr}(J(A, B / A)) = B - 1 - A^2$ for $A \ne 0$. -/
theorem brusselatorJacobian_trace_at_eq {A : ℝ} (hA : A ≠ 0) (B : ℝ) :
    (brusselatorJacobian B A (B / A)).trace = B - 1 - A ^ 2 := by
  rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply,
    brusselatorJacobian_zero_zero, brusselatorJacobian_one_one]
  field_simp [hA]
  ring

/-- Determinant of the Brusselator Jacobian at the unique equilibrium $(A, B / A)$:
$\det(J(A, B / A)) = A^2$ for $A \ne 0$. -/
theorem brusselatorJacobian_det_at_eq {A : ℝ} (hA : A ≠ 0) (B : ℝ) :
    (brusselatorJacobian B A (B / A)).det = A ^ 2 := by
  rw [Matrix.det_fin_two, brusselatorJacobian_zero_zero, brusselatorJacobian_zero_one,
    brusselatorJacobian_one_zero, brusselatorJacobian_one_one]
  field_simp [hA]
  ring

/-- For the Section 4.4 parameters `(brusselatorA, brusselatorB) = (1, 3.4)`, the trace of the
Jacobian at equilibrium equals `7 / 5 > 0` (Hopf-unstable regime $B > 1 + A^2$). -/
theorem brusselatorJacobian_trace_paper :
    (brusselatorJacobian brusselatorB brusselatorA
      (brusselatorB / brusselatorA)).trace = 7 / 5 ∧
      0 < (brusselatorJacobian brusselatorB brusselatorA
        (brusselatorB / brusselatorA)).trace := by
  have htr := brusselatorJacobian_trace_at_eq
    (by norm_num [brusselatorA_def] : brusselatorA ≠ 0) brusselatorB
  rw [htr, brusselatorA_def, brusselatorB_def]
  norm_num

/-- For the Section 4.4 parameters `(brusselatorA, brusselatorB) = (1, 3.4)`, the determinant of
the Jacobian at equilibrium equals `1 > 0`. -/
theorem brusselatorJacobian_det_paper :
    (brusselatorJacobian brusselatorB brusselatorA
      (brusselatorB / brusselatorA)).det = 1 ∧
      0 < (brusselatorJacobian brusselatorB brusselatorA
        (brusselatorB / brusselatorA)).det := by
  have hdet := brusselatorJacobian_det_at_eq
    (by norm_num [brusselatorA_def] : brusselatorA ≠ 0) brusselatorB
  rw [hdet, brusselatorA_def]
  norm_num

end Brusselator

/-! ### Section 4: Empirical Order of Convergence -/

section EmpiricalOrder

/-- Empirical order of convergence $p = \frac{\log(E(k) / E(k/2))}{\log 2}$ from Section 4. -/
noncomputable def empiricalOrder (E_k E_half : ℝ) : ℝ :=
  Real.log (E_k / E_half) / Real.log 2

/-- Definitional unfolding of `empiricalOrder`. -/
theorem empiricalOrder_def (E_k E_half : ℝ) :
    empiricalOrder E_k E_half = Real.log (E_k / E_half) / Real.log 2 := rfl

/-- When the two error values coincide, `empiricalOrder x x = 0`. -/
@[simp, grind =]
theorem empiricalOrder_self (x : ℝ) : empiricalOrder x x = 0 := by
  by_cases hx : x = 0
  · subst hx; simp [empiricalOrder_def]
  · simp [empiricalOrder_def, hx]

/-- `empiricalOrder` vanishes when the coarser error is $0$. -/
@[simp, grind =]
theorem empiricalOrder_zero_left (x : ℝ) : empiricalOrder 0 x = 0 := by
  simp [empiricalOrder_def]

/-- `empiricalOrder` vanishes when the finer error is $0$. -/
@[simp, grind =]
theorem empiricalOrder_zero_right (x : ℝ) : empiricalOrder x 0 = 0 := by
  simp [empiricalOrder_def]

private lemma log_two_ne_zero : Real.log 2 ≠ 0 :=
  (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

private lemma tendsto_half_nhdsGT :
    Tendsto (fun k : ℝ ↦ k / 2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Tendsto (fun k : ℝ ↦ k / 2) (𝓝 0) (𝓝 0) := by
      simpa [Function.comp_def] using
        (continuous_id.div_const (2 : ℝ)).continuousAt (x := 0) |>.tendsto
    exact h.mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun k hk ↦ half_pos hk

/-- Exact power law recovery: for $C > 0$, $k > 0$, and $p \in \mathbb{N}$,
`empiricalOrder (C * k ^ p) (C * (k / 2) ^ p) = p`. -/
theorem empiricalOrder_exact_power {C k : ℝ} (hC : 0 < C) (hk : 0 < k) (p : ℕ) :
    empiricalOrder (C * k ^ p) (C * (k / 2) ^ p) = (p : ℝ) := by
  rw [empiricalOrder_def]
  have hratio : (C * k ^ p) / (C * (k / 2) ^ p) = (2 : ℝ) ^ p := by
    rw [div_pow]
    field_simp [hC.ne', hk.ne']
  rw [hratio, Real.log_pow, mul_div_cancel_right₀ _ log_two_ne_zero]

/-- Asymptotic order recovery for exact-solution errors: if $E(k) / (C k^p) \to 1$ as
$k \to 0^+$, then `empiricalOrder (E k) (E (k / 2))` converges to `p` as $k \to 0^+$. -/
theorem empiricalOrder_tendsto {C : ℝ} (hC : 0 < C) (p : ℕ) {E : ℝ → ℝ}
    (hE : Tendsto (fun k : ℝ ↦ E k / (C * k ^ p)) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun k : ℝ ↦ empiricalOrder (E k) (E (k / 2))) (𝓝[>] 0) (𝓝 (p : ℝ)) := by
  have hE_half : Tendsto (fun k : ℝ ↦ E (k / 2) / (C * (k / 2) ^ p)) (𝓝[>] 0) (𝓝 1) :=
    hE.comp tendsto_half_nhdsGT
  have hquot : Tendsto
      (fun k : ℝ ↦ (E k / (C * k ^ p)) / (E (k / 2) / (C * (k / 2) ^ p)) * (2 : ℝ) ^ p)
      (𝓝[>] 0) (𝓝 ((1 / 1) * (2 : ℝ) ^ p)) :=
    (hE.div hE_half one_ne_zero).mul_const ((2 : ℝ) ^ p)
  simp only [div_one, one_mul] at hquot
  have hev_nz : ∀ᶠ k : ℝ in 𝓝[>] 0, E (k / 2) / (C * (k / 2) ^ p) ≠ 0 :=
    hE_half.eventually_ne one_ne_zero
  have hev_pos : ∀ᶠ k : ℝ in 𝓝[>] 0, (0 : ℝ) < k :=
    eventually_nhdsWithin_of_forall fun _ hk ↦ hk
  have hratio : Tendsto (fun k : ℝ ↦ E k / E (k / 2)) (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ p)) := by
    refine hquot.congr' ?_
    filter_upwards [hev_nz, hev_pos] with k hnz hk
    have hE2_nz : E (k / 2) ≠ 0 := fun h0 ↦ hnz (by simp [h0])
    rw [div_pow]
    field_simp [hC.ne', hk.ne', hE2_nz]
  have hlog : Tendsto (fun k : ℝ ↦ Real.log (E k / E (k / 2))) (𝓝[>] 0)
      (𝓝 (Real.log ((2 : ℝ) ^ p))) :=
    (Real.continuousAt_log (pow_ne_zero p (by norm_num : (2 : ℝ) ≠ 0))).tendsto.comp hratio
  have hdiv := hlog.div_const (Real.log 2)
  rw [Real.log_pow, mul_div_cancel_right₀ _ log_two_ne_zero] at hdiv
  simpa only [empiricalOrder_def] using hdiv

/-- Asymptotic order recovery for reference-solution differences: if
$(k^p)^{-1} (U_{\mathrm{ref}}(k) - u_{\mathrm{exact}}) \to c \ne 0$ as $k \to 0^+$ with $p > 0$,
then `empiricalOrder ‖U_ref k - U_ref (k / 2)‖ ‖U_ref (k / 2) - U_ref (k / 4)‖` converges to
`p` as $k \to 0^+$. -/
theorem empiricalOrder_ref_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U_ref : ℝ → E} {u_exact c : E} (hc : c ≠ 0) {p : ℕ} (hp : 0 < p)
    (hU : Tendsto (fun k : ℝ ↦ (k ^ p)⁻¹ • (U_ref k - u_exact)) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun k : ℝ ↦ empiricalOrder ‖U_ref k - U_ref (k / 2)‖ ‖U_ref (k / 2) - U_ref (k / 4)‖)
      (𝓝[>] 0) (𝓝 (p : ℝ)) := by
  let r : ℝ → E := fun k ↦ (k ^ p)⁻¹ • (U_ref k - u_exact)
  have hr_half : Tendsto (fun k : ℝ ↦ r (k / 2)) (𝓝[>] 0) (𝓝 c) :=
    hU.comp tendsto_half_nhdsGT
  have hdiff_lim : Tendsto (fun k : ℝ ↦ r k - ((1 / 2 : ℝ) ^ p) • r (k / 2)) (𝓝[>] 0)
      (𝓝 (c - ((1 / 2 : ℝ) ^ p) • c)) :=
    hU.sub (hr_half.const_smul ((1 / 2 : ℝ) ^ p))
  have hscale : c - ((1 / 2 : ℝ) ^ p) • c = (1 - (1 / 2 : ℝ) ^ p) • c := by
    rw [sub_smul, one_smul]
  rw [hscale] at hdiff_lim
  have hcoeff_pos : 0 < 1 - (1 / 2 : ℝ) ^ p :=
    sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hp.ne')
  let C : ℝ := (1 - (1 / 2 : ℝ) ^ p) * ‖c‖
  have hC_pos : 0 < C := mul_pos hcoeff_pos (norm_pos_iff.mpr hc)
  have hnorm_lim : Tendsto (fun k : ℝ ↦ ‖r k - ((1 / 2 : ℝ) ^ p) • r (k / 2)‖) (𝓝[>] 0) (𝓝 C) := by
    have h := hdiff_lim.norm
    rwa [norm_smul, Real.norm_of_nonneg hcoeff_pos.le] at h
  have hdiv_lim : Tendsto (fun k : ℝ ↦ ‖r k - ((1 / 2 : ℝ) ^ p) • r (k / 2)‖ / C)
      (𝓝[>] 0) (𝓝 1) := by
    have h := hnorm_lim.div_const C
    rwa [div_self hC_pos.ne'] at h
  have hE_lim : Tendsto (fun k : ℝ ↦ ‖U_ref k - U_ref (k / 2)‖ / (C * k ^ p)) (𝓝[>] 0) (𝓝 1) := by
    refine hdiv_lim.congr' (eventually_nhdsWithin_of_forall fun k hk ↦ ?_)
    have hkp_pos : 0 < k ^ p := pow_pos hk p
    have hkp_ne : k ^ p ≠ 0 := hkp_pos.ne'
    have hk2p_ne : (k / 2) ^ p ≠ 0 := pow_ne_zero p (half_pos hk).ne'
    have hvec : U_ref k - U_ref (k / 2) = k ^ p • (r k - ((1 / 2 : ℝ) ^ p) • r (k / 2)) := by
      dsimp only [r]
      rw [smul_sub, smul_inv_smul₀ hkp_ne, smul_smul, ← mul_pow,
        show k * (1 / 2 : ℝ) = k / 2 by ring, smul_inv_smul₀ hk2p_ne]
      abel
    dsimp only
    rw [hvec, norm_smul, Real.norm_of_nonneg hkp_pos.le]
    field_simp [hC_pos.ne', hkp_ne]
  exact (empiricalOrder_tendsto hC_pos p hE_lim).congr fun k ↦ by
    rw [show (k / 2) / 2 = k / 4 by ring]

end EmpiricalOrder

end Papers.arxiv_2507_01245
