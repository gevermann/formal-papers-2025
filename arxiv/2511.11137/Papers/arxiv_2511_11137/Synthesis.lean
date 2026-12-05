module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Auroy, Pavlos Protopapas, "One-Shot
   Transfer Learning for Nonlinear PDEs with Perturbative PINNs", arXiv:2511.11137 (v1),
   https://arxiv.org/abs/2511.11137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11137.CanonicalPDEs
public import Papers.arxiv_2511_11137.GeneralPerturbativeTransfer
public import Papers.arxiv_2511_11137.InitialProfiles
public import Papers.arxiv_2511_11137.OneShotTransfer
public import Papers.arxiv_2511_11137.OperatorPerturbation
public import Papers.arxiv_2511_11137.PerturbativePDE

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Perturbative One-Shot Transfer Synthesis

This module synthesizes the perturbative polynomial PDE expansion (`PerturbativePDE`), smooth
logistic benchmark profiles (`InitialProfiles`), multi-head PINN closed-form one-shot transfer
learning (`OneShotTransfer`), general derivative-trace perturbative transfer
(`GeneralPerturbativeTransfer`), frozen-operator linear perturbation (`OperatorPerturbation`), and
canonical KPP--Fisher and cubic wave PDE families (`CanonicalPDEs`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.11137».kppPolyLatent` and
  `Papers.«arxiv-2511.11137».kppFisher_perturbative_oneShot_exact_recovery`: concrete
  two-dimensional smooth latent basis on which recursive perturbative one-shot transfer has a
  positive-definite nonsingular normal matrix, uniquely minimizes the stagewise collocation losses
  at orders $0$ and $1$, recovers `kppPolyMode D_diff j` identically on all of $\mathbb{R}^2$,
  collapses to a single linear readout, preserves the quadratic initial profile, and satisfies the
  quantitative $O(|\varepsilon|^2)$ KPP--Fisher PDE residual bound on $[0, 2] \times [0, 1]$.
* `Papers.«arxiv-2511.11137».stagewisePerturbativeLoss` and
  `Papers.«arxiv-2511.11137».deepTanhPINN_kppFirstExample_and_various_transfer`: joint multi-task
  synthesis connecting `canonicalDeepTanhPINN K`, `kppLinearOp D_diff`, `kppFirstExampleData`
  (with repaired smooth profile `kppInitialProfile20`), and `kppVariousData` through a single
  task-invariant positive-definite normal matrix $M$ across all perturbation orders $0 \le j \le p$.
* `Papers.«arxiv-2511.11137».waveCauchyDirichletTraces`,
  `Papers.«arxiv-2511.11137».deepTanhPINN_cubicWave_velocityTrace_transfer`, and
  `Papers.«arxiv-2511.11137».deepTanhPINN_cubicWave_perturbative_velocityTrace_transfer`:
  Cauchy--Dirichlet derivative-trace and multi-order perturbative one-shot transfer synthesis for
  `canonicalDeepTanhPINN K` on the cubic perturbed wave equation ($c = 1$, $\varepsilon = 3 / 4$)
  with initial displacement $u(x, 0) = 0$ and unit initial velocity $\partial_t u(x, 0) = 1$.
* `Papers.«arxiv-2511.11137».waveSpacetimeLatent` and
  `Papers.«arxiv-2511.11137».cubicWave_perturbative_oneShot_exact_recovery`: concrete
  two-dimensional smooth latent basis with velocity-trace conditions recovering `waveSpacetimeMode`
  identically on $\mathbb{R}^2$ with exact Cauchy data preservation and quantitative
  $O(|\varepsilon|^2)$ cubic wave residual bounds at $\varepsilon = 3 / 4$.
* `Papers.«arxiv-2511.11137».kppFisher_operatorPerturbation_and_canonicalKPP_synthesis`: joint
  synthesis connecting canonical `TauCeti.PDE.IsFisherKPP` classification and spreading speeds
  (with sharpness for $n_1 \ge 2$) to the frozen-operator varying-diffusivity KPP--Fisher hierarchy.

## Source correspondence

* Sections 2.1--2.3, Sections 3--4, and Appendix (`arXiv:2511.11137v1`): end-to-end integration of
  perturbative PDE hierarchies, closed-form matrix inversion reuse across perturbation orders and
  boundary/forcing tasks, KPP--Fisher reaction--diffusion benchmarks, frozen-operator diffusivity
  perturbation, and wave initial-velocity derivative traces.
-/

@[expose] public section
noncomputable section
open scoped ContDiff Matrix

namespace Papers.arxiv_2511_11137

/-! ### 1. Exact Perturbative One-Shot Recovery for the KPP--Fisher Hierarchy -/

/-- Smooth two-dimensional latent feature map pairing the zeroth- and first-order polynomial
KPP--Fisher hierarchy modes `(kppPolyMode D_diff 0, kppPolyMode D_diff 1)`. -/
def kppPolyLatent (D_diff : ℝ) (x t : ℝ) : Fin 2 → ℝ :=
  ![kppPolyMode D_diff 0 x t, kppPolyMode D_diff 1 x t]

theorem kppPolyLatent_def (D_diff : ℝ) :
    kppPolyLatent D_diff = fun x t ↦ ![kppPolyMode D_diff 0 x t, kppPolyMode D_diff 1 x t] := rfl

@[simp, grind =] theorem kppPolyLatent_zero (D_diff x t : ℝ) :
    kppPolyLatent D_diff x t 0 = x * (2 - x) := rfl

@[simp, grind =] theorem kppPolyLatent_one (D_diff x t : ℝ) :
    kppPolyLatent D_diff x t 1 = kppPolyMode D_diff 1 x t := rfl

/-- Every coordinate of `kppPolyLatent D_diff` is $C^k$ (including $k = \top$) on $\mathbb{R}^2$. -/
theorem contDiff_kppPolyLatent (D_diff : ℝ) (k : ℕ∞ω) (q : Fin 2) :
    ContDiff ℝ k (Function.uncurry (fun x t ↦ kppPolyLatent D_diff x t q)) := by
  fin_cases q
  · exact contDiff_kppPolyMode D_diff 0 k
  · exact contDiff_kppPolyMode D_diff 1 k

private lemma kppPolyMode_in_span_kppPolyLatent (D_diff : ℝ) :
    ∀ j ≤ 1, ∃ W_j : Fin 2 → ℝ, kppPolyMode D_diff j = headOutput (kppPolyLatent D_diff) W_j := by
  intro j hj; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · exact ⟨![1, 0], by ext x t; simp [headOutput_apply, dotProduct, Fin.sum_univ_two]⟩
  · exact ⟨![0, 1], by ext x t; simp [headOutput_apply, dotProduct, Fin.sum_univ_two]⟩

/-- Positive definiteness and invertibility of the KPP--Fisher `transferMatrix` on
`kppPolyLatent D_diff` with interior collocation point `(1 / 2, 1 / 2)`, initial point `1`, and
homogeneous boundary collocation time `0` at `x = 0` and `x = 2`. -/
theorem posDef_transferMatrix_kppPolyLatent (D_diff : ℝ) :
    let M := transferMatrix 1 1 1
      (pdeDesignMatrix (kppLinearOp D_diff) (kppPolyLatent D_diff) ![(1 / 2, 1 / 2)])
      (icDesignMatrix (kppPolyLatent D_diff) ![1])
      (bcDesignMatrix (kppPolyLatent D_diff) 0 ![0])
      (bcDesignMatrix (kppPolyLatent D_diff) 2 ![0])
    M.PosDef ∧ IsUnit M.det := by
  have hsol := isPerturbativeHierarchySol_iff.mp (isPerturbativeHierarchySol_kppPolyMode D_diff)
  have heval1 : (kppLinearOp D_diff).eval (kppPolyMode D_diff 1) (1 / 2) (1 / 2) = 3 / 16 := by
    rw [hsol.2.2 1 le_rfl le_rfl (1 / 2) (1 / 2) trivial, pertForcing_one, kppPolyMode_zero]
    change -polyPerturbation (1 + 1) (kppPolyCoeff 1 1) ((1 / 2 : ℝ) * (2 - 1 / 2)) = 3 / 16
    rw [polyPerturbation_kppPolyCoeff]; norm_num
  have hpd : (transferMatrix 1 1 1
      (pdeDesignMatrix (kppLinearOp D_diff) (kppPolyLatent D_diff) ![(1 / 2, 1 / 2)])
      (icDesignMatrix (kppPolyLatent D_diff) ![1])
      (bcDesignMatrix (kppPolyLatent D_diff) 0 ![0])
      (bcDesignMatrix (kppPolyLatent D_diff) 2 ![0])).PosDef := by
    rw [posDef_transferMatrix_iff zero_lt_one zero_lt_one zero_lt_one]; intro v hD h0 _ _
    have hic := congrFun h0 0
    simp only [icDesignMatrix_mulVec_apply, headOutput_apply, Matrix.cons_val_zero, dotProduct,
      Fin.sum_univ_two, Fin.isValue, kppPolyLatent_zero, kppPolyLatent_one, kppPolyMode_one,
      Pi.zero_apply] at hic
    have hv0 : v 0 = 0 := by linarith
    have hpde := congrFun hD 0
    rw [pdeDesignMatrix_mulVec_apply (kppLinearOp D_diff) (contDiff_kppPolyLatent D_diff (2 : ℕ)),
      eval_headOutput (kppLinearOp D_diff) (contDiff_kppPolyLatent D_diff (2 : ℕ))] at hpde
    simp only [Matrix.cons_val_zero, dotProduct, Fin.sum_univ_two, Fin.isValue, hv0, mul_zero,
      zero_add, Pi.zero_apply] at hpde
    have hlat1 : (fun y s ↦ kppPolyLatent D_diff y s 1) = kppPolyMode D_diff 1 := rfl
    rw [hlat1, heval1] at hpde
    have hv1 : v 1 = 0 := by linarith
    ext q; fin_cases q
    · exact hv0
    · exact hv1
  exact ⟨hpd, isUnit_det_transferMatrix_of_posDef hpd⟩

/-- End-to-end KPP--Fisher perturbative one-shot exact recovery theorem: for every diffusivity
`D_diff > 0` and benchmark coupling `ε = kppFirstExampleData.eps = 1 / 2`, the perturbation
specification holds, the transfer matrix on `kppPolyLatent D_diff` is positive definite and
nonsingular, `perturbativeOneShotWeights` uniquely minimizes the stagewise collocation losses at
orders `0` and `1`, `perturbativeOneShotSol` recovers `kppPolyMode D_diff j` identically on all of
`ℝ × ℝ` for `j ≤ 1`, the truncated expansion collapses to a single linear readout, preserves the
quadratic initial condition `x * (2 - x)` at `t = 0`, and satisfies the quantitative `O(|ε|^2)`
KPP--Fisher PDE residual bound on `[0, 2] × [0, 1]`. -/
theorem kppFisher_perturbative_oneShot_exact_recovery {D_diff : ℝ} (hD : 0 < D_diff) :
    let ε := kppFirstExampleData.eps; let H := kppPolyLatent D_diff
    let pts_pde : Fin 1 → ℝ × ℝ := ![(1 / 2, 1 / 2)]; let pts_ic : Fin 1 → ℝ := ![1]
    let pts_bcL : Fin 1 → ℝ := ![0]; let pts_bcR : Fin 1 → ℝ := ![0]
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 2 * D_diff; let g : ℝ → ℝ := fun x ↦ x * (2 - x)
    let D_H := pdeDesignMatrix (kppLinearOp D_diff) H pts_pde
    let H_0 := icDesignMatrix H pts_ic
    let H_L := bcDesignMatrix H 0 pts_bcL; let H_R := bcDesignMatrix H 2 pts_bcR
    let M := transferMatrix 1 1 1 D_H H_0 H_L H_R
    let W_os := perturbativeOneShotWeights 1 1 1 (kppLinearOp D_diff) 2 (kppPolyCoeff 1 1)
      0 2 H pts_pde pts_ic pts_bcL pts_bcR f g 0 0
    let u_os := perturbativeOneShotSol 1 1 1 (kppLinearOp D_diff) 2 (kppPolyCoeff 1 1)
      0 2 H pts_pde pts_ic pts_bcL pts_bcR f g 0 0
    let W_total := ∑ j ∈ Finset.range 2, ε ^ j • W_os j
    IsAbsBoundedPerturbationSpec 2 (kppPolyCoeff 1 1) ε ∧ M.PosDef ∧ IsUnit M.det ∧
      (∀ W : Fin 2 → ℝ, W ≠ W_os 0 →
        transferLoss 1 1 1 D_H H_0 H_L H_R (fun i ↦ f (pts_pde i).1 (pts_pde i).2)
            (fun i ↦ g (pts_ic i)) 0 0 (W_os 0) <
          transferLoss 1 1 1 D_H H_0 H_L H_R (fun i ↦ f (pts_pde i).1 (pts_pde i).2)
            (fun i ↦ g (pts_ic i)) 0 0 W) ∧
      (∀ W : Fin 2 → ℝ, W ≠ W_os 1 →
        let f_1 : Fin 1 → ℝ := fun i ↦
          pertForcing 2 1 1 (kppPolyCoeff 1 1) u_os (pts_pde i).1 (pts_pde i).2
        transferLoss 1 1 1 D_H H_0 H_L H_R f_1 0 0 0 (W_os 1) <
          transferLoss 1 1 1 D_H H_0 H_L H_R f_1 0 0 0 W) ∧
      (∀ j ≤ 1, u_os j = kppPolyMode D_diff j) ∧
      (∀ x t : ℝ, truncExpansion 1 ε u_os x t = headOutput H W_total x t) ∧
      (∀ x : ℝ, truncExpansion 1 ε u_os x 0 = x * (2 - x)) ∧
      (∀ x t : ℝ, x ∈ Set.Icc 0 2 → t ∈ Set.Icc 0 1 →
        |kppFisherResidual D_diff 1 1 ε f (truncExpansion 1 ε u_os) x t| ≤
          |ε| ^ 2 * pertRemainderBound 2 1 1 (1 + 5 * D_diff + 4 * D_diff ^ 2) (1 / 2)) := by
  intro ε H pts_pde pts_ic pts_bcL pts_bcR f g D_H H_0 H_L H_R M W_os u_os W_total
  rcases posDef_transferMatrix_kppPolyLatent D_diff with ⟨hM_pd, hM_det⟩
  have hrec : ∀ j ≤ 1, u_os j = kppPolyMode D_diff j :=
    perturbativeOneShotSol_eq_of_latent_hierarchy zero_le_one zero_le_one zero_le_one
      (contDiff_kppPolyLatent D_diff (2 : ℕ)) hM_pd (isPerturbativeHierarchySol_kppPolyMode D_diff)
      (fun i ↦ by fin_cases i; simp [g]) (fun i ↦ by fin_cases i; simp)
      (fun i ↦ by fin_cases i; simp)
      (fun j hj1 hjp ↦ by
        obtain rfl : j = 1 := by omega
        exact ⟨fun i ↦ by fin_cases i; simp, fun i ↦ by fin_cases i; simp,
          fun i ↦ by fin_cases i; simp⟩)
      (kppPolyMode_in_span_kppPolyLatent D_diff)
  have htrunc_eq : truncExpansion 1 ε u_os = truncExpansion 1 ε (kppPolyMode D_diff) := by
    ext x t; rw [truncExpansion_apply, truncExpansion_apply]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [hrec j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  refine ⟨isAbsBoundedPerturbationSpec_kppFirstExample.1, hM_pd, hM_det,
    fun W hne ↦ transferLoss_perturbativeOneShotWeights_zero_lt 2 (kppPolyCoeff 1 1) hM_pd
      f g 0 0 hne,
    fun W hne ↦ transferLoss_perturbativeOneShotWeights_lt_of_pos 2 1 (kppPolyCoeff 1 1) hM_pd
      f g 0 0 le_rfl le_rfl hne,
    hrec,
    fun x t ↦ truncExpansion_perturbativeOneShotSol_eq_headOutput 1 1 1 (kppLinearOp D_diff)
      2 1 (kppPolyCoeff 1 1) ε 0 2 H pts_pde pts_ic pts_bcL pts_bcR f g 0 0 x t,
    fun x ↦ htrunc_eq ▸ truncExpansion_kppPolyMode_at_zero D_diff ε x,
    fun x t hx ht ↦ htrunc_eq ▸ abs_kppFisherResidual_kppPolyMode_le hD
      (by rw [show ε = kppFirstExampleData.eps from rfl, kppFirstExampleData_eps]; norm_num) hx ht⟩

/-! ### 2. Multi-Task Deep `Real.tanh` PINN Transfer Across KPP--Fisher Benchmarks -/

/-- Stagewise collocation transfer loss at perturbation order `j` for a `PDEInstanceData` task:
order `0` penalizes `(forcing, ic, bcLeft, bcRight)` residuals, and orders `j ≥ 1` penalize
homogeneous IC/BC residuals with recursive forcing `pertForcing m p j P` evaluated on
`perturbativeOneShotSol`. -/
def stagewisePerturbativeLoss {ι_pde ι_ic ι_bcL ι_bcR : Type*}
    [Fintype ι_pde] [Fintype ι_ic] [Fintype ι_bcL] [Fintype ι_bcR]
    {n r : ℕ} (w_pde w_ic w_bc : ℝ) (D : LinearPDEOp n) (m p : ℕ) (P : ℕ → ℝ)
    (xL xR : ℝ) (H : ℝ → ℝ → (Fin r → ℝ))
    (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bcL : ι_bcL → ℝ) (pts_bcR : ι_bcR → ℝ)
    (data : PDEInstanceData) (j : ℕ) (W : Fin r → ℝ) : ℝ :=
  let D_H := pdeDesignMatrix D H pts_pde; let H_0 := icDesignMatrix H pts_ic
  let H_L := bcDesignMatrix H xL pts_bcL; let H_R := bcDesignMatrix H xR pts_bcR
  if j = 0 then
    transferLoss w_pde w_ic w_bc D_H H_0 H_L H_R
      (fun i ↦ data.forcing (pts_pde i).1 (pts_pde i).2) (fun i ↦ data.ic (pts_ic i))
      (fun i ↦ data.bcLeft (pts_bcL i)) (fun i ↦ data.bcRight (pts_bcR i)) W
  else
    let f_j : ι_pde → ℝ := fun i ↦ pertForcing m p j P
      (perturbativeOneShotSol w_pde w_ic w_bc D m P xL xR H pts_pde pts_ic pts_bcL pts_bcR
        data.forcing data.ic data.bcLeft data.bcRight) (pts_pde i).1 (pts_pde i).2
    transferLoss w_pde w_ic w_bc D_H H_0 H_L H_R f_j 0 0 0 W

@[simp, grind =] theorem stagewisePerturbativeLoss_zero {ι_pde ι_ic ι_bcL ι_bcR : Type*}
    [Fintype ι_pde] [Fintype ι_ic] [Fintype ι_bcL] [Fintype ι_bcR]
    {n r : ℕ} (w_pde w_ic w_bc : ℝ) (D : LinearPDEOp n) (m p : ℕ) (P : ℕ → ℝ)
    (xL xR : ℝ) (H : ℝ → ℝ → (Fin r → ℝ))
    (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bcL : ι_bcL → ℝ) (pts_bcR : ι_bcR → ℝ)
    (data : PDEInstanceData) (W : Fin r → ℝ) :
    stagewisePerturbativeLoss w_pde w_ic w_bc D m p P xL xR H
        pts_pde pts_ic pts_bcL pts_bcR data 0 W =
      transferLoss w_pde w_ic w_bc (pdeDesignMatrix D H pts_pde) (icDesignMatrix H pts_ic)
        (bcDesignMatrix H xL pts_bcL) (bcDesignMatrix H xR pts_bcR)
        (fun i ↦ data.forcing (pts_pde i).1 (pts_pde i).2) (fun i ↦ data.ic (pts_ic i))
        (fun i ↦ data.bcLeft (pts_bcL i)) (fun i ↦ data.bcRight (pts_bcR i)) W := rfl

@[grind =] theorem stagewisePerturbativeLoss_of_pos {ι_pde ι_ic ι_bcL ι_bcR : Type*}
    [Fintype ι_pde] [Fintype ι_ic] [Fintype ι_bcL] [Fintype ι_bcR]
    {n r : ℕ} (w_pde w_ic w_bc : ℝ) (D : LinearPDEOp n) (m p : ℕ) (P : ℕ → ℝ)
    (xL xR : ℝ) (H : ℝ → ℝ → (Fin r → ℝ))
    (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bcL : ι_bcL → ℝ) (pts_bcR : ι_bcR → ℝ)
    (data : PDEInstanceData) {j : ℕ} (hj : 1 ≤ j) (W : Fin r → ℝ) :
    stagewisePerturbativeLoss w_pde w_ic w_bc D m p P xL xR H
        pts_pde pts_ic pts_bcL pts_bcR data j W =
      transferLoss w_pde w_ic w_bc (pdeDesignMatrix D H pts_pde) (icDesignMatrix H pts_ic)
        (bcDesignMatrix H xL pts_bcL) (bcDesignMatrix H xR pts_bcR)
        (fun i ↦ pertForcing m p j P (perturbativeOneShotSol w_pde w_ic w_bc D m P xL xR H
          pts_pde pts_ic pts_bcL pts_bcR data.forcing data.ic data.bcLeft data.bcRight)
          (pts_pde i).1 (pts_pde i).2) 0 0 0 W := by
  unfold stagewisePerturbativeLoss; exact ite_eq_right (by omega)

/-- Under positive definiteness of the shared `transferMatrix`, `perturbativeOneShotWeights` is the
unique strict global minimizer of `stagewisePerturbativeLoss` at every order `0 ≤ j ≤ p`. -/
theorem stagewisePerturbativeLoss_perturbativeOneShotWeights_lt {ι_pde ι_ic ι_bcL ι_bcR : Type*}
    [Fintype ι_pde] [Fintype ι_ic] [Fintype ι_bcL] [Fintype ι_bcR]
    {n r : ℕ} {w_pde w_ic w_bc : ℝ} {D : LinearPDEOp n} (m p : ℕ) (P : ℕ → ℝ)
    {xL xR : ℝ} {H : ℝ → ℝ → (Fin r → ℝ)}
    {pts_pde : ι_pde → ℝ × ℝ} {pts_ic : ι_ic → ℝ} {pts_bcL : ι_bcL → ℝ} {pts_bcR : ι_bcR → ℝ}
    (hM : (transferMatrix w_pde w_ic w_bc (pdeDesignMatrix D H pts_pde) (icDesignMatrix H pts_ic)
      (bcDesignMatrix H xL pts_bcL) (bcDesignMatrix H xR pts_bcR)).PosDef)
    (data : PDEInstanceData) {j : ℕ} (hjp : j ≤ p) {W : Fin r → ℝ}
    (hne : W ≠ perturbativeOneShotWeights w_pde w_ic w_bc D m P xL xR H
      pts_pde pts_ic pts_bcL pts_bcR data.forcing data.ic data.bcLeft data.bcRight j) :
    stagewisePerturbativeLoss w_pde w_ic w_bc D m p P xL xR H
        pts_pde pts_ic pts_bcL pts_bcR data j
        (perturbativeOneShotWeights w_pde w_ic w_bc D m P xL xR H
          pts_pde pts_ic pts_bcL pts_bcR data.forcing data.ic data.bcLeft data.bcRight j) <
      stagewisePerturbativeLoss w_pde w_ic w_bc D m p P xL xR H
        pts_pde pts_ic pts_bcL pts_bcR data j W := by
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · exact transferLoss_perturbativeOneShotWeights_zero_lt m P hM
      data.forcing data.ic data.bcLeft data.bcRight hne
  · rw [stagewisePerturbativeLoss_of_pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj1,
      stagewisePerturbativeLoss_of_pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj1]
    exact transferLoss_perturbativeOneShotWeights_lt_of_pos m p P hM
      data.forcing data.ic data.bcLeft data.bcRight hj1 hjp hne

private lemma tanh_pos_of_pos' {z : ℝ} (hz : 0 < z) : 0 < Real.tanh z := by
  rw [Real.tanh_eq_sinh_div_cosh]; refine div_pos ?_ (Real.cosh_pos z)
  rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -z < z)]

private lemma canonicalDeepTanhPINN_latentMap_at_zero (K : ℕ) (x : ℝ) :
    (canonicalDeepTanhPINN K).latentMap x 0 = ![Real.tanh (Real.tanh x), Real.tanh 1] := by
  ext q; rw [MultiHeadPINN.latentMap_apply]
  change Real.tanh ((NeuralNetwork.ANN.mk 2 2
    (NeuralNetwork.ANNChain.cons (⟨1, 0⟩ : NeuralNetwork.AffineLayer 2 2)
      (NeuralNetwork.ANNChain.single (⟨1, ![0, 1]⟩ : NeuralNetwork.AffineLayer 2 2)))).realizeAt
    Real.tanh rfl rfl ![x, 0] q) = _
  simp only [NeuralNetwork.ANN.realizeAt_rfl, NeuralNetwork.ANN.realize_mk,
    NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_apply, Matrix.one_mulVec]
  fin_cases q <;> simp [Real.tanh_zero]

/-- Multi-task KPP--Fisher benchmark transfer theorem: for any head count `K ≥ 1`, truncation order
`p`, diffusivity `D_diff`, interior/boundary collocation grids, and positive weights, the deep
`Real.tanh`-activated `canonicalDeepTanhPINN K` has smooth output heads and positive-definite
nonsingular `transferMatrix` `M` on `pts_ic = ![0, 1]`, shared identically across
`kppFirstExampleData` (with repaired smooth initial profile `kppInitialProfile20` satisfying
`0 < kppInitialProfile20 x < 1` and `kppInitialProfile20 2 < 1 / 1000`) and `kppVariousData`,
yielding unique strict global minimizers `perturbativeOneShotWeights` at every perturbation order
`0 ≤ j ≤ p` for both benchmark tasks simultaneously. -/
theorem deepTanhPINN_kppFirstExample_and_various_transfer
    {ι_pde ι_bcL ι_bcR : Type*} [Fintype ι_pde] [Fintype ι_bcL] [Fintype ι_bcR]
    {K : ℕ} (hK : 1 ≤ K) (p : ℕ) (D_diff : ℝ)
    (pts_pde : ι_pde → ℝ × ℝ) (pts_bcL : ι_bcL → ℝ) (pts_bcR : ι_bcR → ℝ)
    {w_pde w_ic w_bc : ℝ} (hwp : 0 < w_pde) (hwi : 0 < w_ic) (hwb : 0 < w_bc) :
    let net := canonicalDeepTanhPINN K; let pts_ic : Fin 2 → ℝ := ![0, 1]
    let D_H := pdeDesignMatrix (kppLinearOp D_diff) net.latentMap pts_pde
    let H_0 := icDesignMatrix net.latentMap pts_ic
    let H_L := bcDesignMatrix net.latentMap 0 pts_bcL
    let H_R := bcDesignMatrix net.latentMap 2 pts_bcR
    let M := transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R
    let W_first := perturbativeOneShotWeights w_pde w_ic w_bc (kppLinearOp D_diff)
      2 (kppPolyCoeff 1 1) 0 2 net.latentMap pts_pde pts_ic pts_bcL pts_bcR
      kppFirstExampleData.forcing kppFirstExampleData.ic
      kppFirstExampleData.bcLeft kppFirstExampleData.bcRight
    let W_various := perturbativeOneShotWeights w_pde w_ic w_bc (kppLinearOp D_diff)
      3 (kppPolyCoeff 2 1) 0 2 net.latentMap pts_pde pts_ic pts_bcL pts_bcR
      kppVariousData.forcing kppVariousData.ic
      kppVariousData.bcLeft kppVariousData.bcRight
    net.activation = Real.tanh ∧ net.body.hiddenLength = 1 ∧ net.body.HasPosDims ∧
      ContDiff ℝ ⊤ (Function.uncurry (net.evalHead ⟨0, hK⟩)) ∧
      kppFirstExampleData.ic = kppInitialProfile20 ∧
      (∀ x : ℝ, 0 < kppInitialProfile20 x ∧ kppInitialProfile20 x < 1) ∧
      kppInitialProfile20 2 < 1 / 1000 ∧
      IsAbsBoundedPerturbationSpec 2 (kppPolyCoeff 1 1) kppFirstExampleData.eps ∧
      IsAbsBoundedPerturbationSpec 3 (kppPolyCoeff 2 1) kppVariousData.eps ∧
      M.PosDef ∧ IsUnit M.det ∧
      (∀ j ≤ p,
        (∀ W : Fin 2 → ℝ, W ≠ W_first j →
          stagewisePerturbativeLoss w_pde w_ic w_bc (kppLinearOp D_diff) 2 p (kppPolyCoeff 1 1)
              0 2 net.latentMap pts_pde pts_ic pts_bcL pts_bcR kppFirstExampleData j (W_first j) <
            stagewisePerturbativeLoss w_pde w_ic w_bc (kppLinearOp D_diff) 2 p (kppPolyCoeff 1 1)
              0 2 net.latentMap pts_pde pts_ic pts_bcL pts_bcR kppFirstExampleData j W) ∧
        (∀ W : Fin 2 → ℝ, W ≠ W_various j →
          stagewisePerturbativeLoss w_pde w_ic w_bc (kppLinearOp D_diff) 3 p (kppPolyCoeff 2 1)
              0 2 net.latentMap pts_pde pts_ic pts_bcL pts_bcR kppVariousData j (W_various j) <
            stagewisePerturbativeLoss w_pde w_ic w_bc (kppLinearOp D_diff) 3 p (kppPolyCoeff 2 1)
              0 2 net.latentMap pts_pde pts_ic pts_bcL pts_bcR kppVariousData j W)) := by
  intro net pts_ic D_H H_0 H_L H_R M W_first W_various
  have ht1 : (0 : ℝ) < Real.tanh 1 := tanh_pos_of_pos' zero_lt_one
  have htt1 : (0 : ℝ) < Real.tanh (Real.tanh 1) := tanh_pos_of_pos' ht1
  have hpos_dims : net.body.HasPosDims := by change ∀ d ∈ ([2, 2, 2] : List ℕ), 0 < d; decide
  have hM_pd : M.PosDef := by
    rw [posDef_transferMatrix_iff hwp hwi hwb]; intro v _ h0 _ _
    have hr0 := congrFun h0 0; have hr1 := congrFun h0 1
    simp only [H_0, pts_ic, net, icDesignMatrix_mulVec_apply, headOutput_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, canonicalDeepTanhPINN_latentMap_at_zero,
      Fin.sum_univ_two, dotProduct, Pi.zero_apply, Real.tanh_zero, zero_mul, zero_add] at hr0 hr1
    have hv1 : v 1 = 0 := (mul_eq_zero.mp hr0).resolve_left ht1.ne'
    rw [hv1, mul_zero, add_zero] at hr1
    have hv0 : v 0 = 0 := (mul_eq_zero.mp hr1).resolve_left htt1.ne'
    ext q; fin_cases q
    · exact hv0
    · exact hv1
  exact ⟨rfl, rfl, hpos_dims, net.contDiff_evalHead_of_tanh rfl ⟨0, hK⟩,
    kppFirstExampleData_ic, kppInitialProfile20_pos_and_lt_one, kppInitialProfile20_at_two_lt,
    isAbsBoundedPerturbationSpec_kppFirstExample.1, isAbsBoundedPerturbationSpec_kppVarious.1,
    hM_pd, isUnit_det_transferMatrix_of_posDef hM_pd, fun j hjp ↦
      ⟨fun W hne ↦ stagewisePerturbativeLoss_perturbativeOneShotWeights_lt 2 p (kppPolyCoeff 1 1)
        hM_pd kppFirstExampleData hjp hne,
       fun W hne ↦ stagewisePerturbativeLoss_perturbativeOneShotWeights_lt 3 p (kppPolyCoeff 2 1)
        hM_pd kppVariousData hjp hne⟩⟩

/-! ### 3. Cubic Wave Cauchy--Dirichlet Velocity-Trace One-Shot Transfer -/

/-- Four-component Cauchy--Dirichlet trace family on $[0, 2] \times [0, \infty)$ for the perturbed
wave equation:
* index `0`: homogeneous initial displacement $u(x_i, 0) = 0$ on `![(0, 0), (1, 0)]`,
* index `1`: unit initial velocity $\partial_t u(x_i, 0) = 1$ via
  `DerivativeTraceCondition.velocityIC 1 ![0, 1] (fun _ ↦ 1)`,
* index `2`: left Dirichlet trace $u(0, t_i) = b_L(t_i)$ at $x = 0$,
* index `3`: right Dirichlet trace $u(2, t_i) = b_R(t_i)$ at $x = 2$. -/
def waveCauchyDirichletTraces (pts_bcL pts_bcR bL bR : Fin 2 → ℝ) :
    Fin 4 → DerivativeTraceCondition (Fin 2)
  | 0 => ⟨(0, 0), 1, ![(0, 0), (1, 0)], 0⟩
  | 1 => DerivativeTraceCondition.velocityIC 1 ![0, 1] (fun _ ↦ 1)
  | 2 => ⟨(0, 0), 1, fun i ↦ (0, pts_bcL i), bL⟩
  | 3 => ⟨(0, 0), 1, fun i ↦ (2, pts_bcR i), bR⟩

@[simp, grind =] theorem waveCauchyDirichletTraces_zero (pts_bcL pts_bcR bL bR : Fin 2 → ℝ) :
    waveCauchyDirichletTraces pts_bcL pts_bcR bL bR 0 = ⟨(0, 0), 1, ![(0, 0), (1, 0)], 0⟩ := rfl

@[simp, grind =] theorem waveCauchyDirichletTraces_one (pts_bcL pts_bcR bL bR : Fin 2 → ℝ) :
    waveCauchyDirichletTraces pts_bcL pts_bcR bL bR 1 =
      DerivativeTraceCondition.velocityIC 1 ![0, 1] (fun _ ↦ 1) := rfl

@[simp, grind =] theorem waveCauchyDirichletTraces_two (pts_bcL pts_bcR bL bR : Fin 2 → ℝ) :
    waveCauchyDirichletTraces pts_bcL pts_bcR bL bR 2 =
      ⟨(0, 0), 1, fun i ↦ (0, pts_bcL i), bL⟩ := rfl

@[simp, grind =] theorem waveCauchyDirichletTraces_three (pts_bcL pts_bcR bL bR : Fin 2 → ℝ) :
    waveCauchyDirichletTraces pts_bcL pts_bcR bL bR 3 =
      ⟨(0, 0), 1, fun i ↦ (2, pts_bcR i), bR⟩ := rfl

/-- Every component of `waveCauchyDirichletTraces` carries unit collocation weight. -/
theorem waveCauchyDirichletTraces_weight (pts_bcL pts_bcR bL bR : Fin 2 → ℝ) (s : Fin 4) :
    (waveCauchyDirichletTraces pts_bcL pts_bcR bL bR s).weight = 1 := by fin_cases s <;> rfl

/-- Every component of `waveCauchyDirichletTraces` has total derivative order at most `2`. -/
theorem waveCauchyDirichletTraces_order_le (pts_bcL pts_bcR bL bR : Fin 2 → ℝ) (s : Fin 4) :
    (waveCauchyDirichletTraces pts_bcL pts_bcR bL bR s).order.1 +
      (waveCauchyDirichletTraces pts_bcL pts_bcR bL bR s).order.2 ≤ 2 := by
  fin_cases s
  · change (0 : ℕ) + 0 ≤ 2; decide
  · change (0 : ℕ) + 1 ≤ 2; decide
  · change (0 : ℕ) + 0 ≤ 2; decide
  · change (0 : ℕ) + 0 ≤ 2; decide

/-- End-to-end cubic wave Cauchy--Dirichlet velocity-trace transfer theorem: for
`canonicalDeepTanhPINN K` (`K ≥ 1`), d'Alembert operator `waveLinearOp 1`, cubic perturbation
`cubicWavePolyCoeff` at `ε = 3 / 4`, and `waveCauchyDirichletTraces` combining homogeneous
displacement IC, unit initial velocity `∂_t u(x, 0) = 1`, and left/right Dirichlet BCs at
`x = 0, 2`, the perturbation specification holds, `generalTransferLoss` decomposes into the PDE
residual sum plus all four derivative-trace losses, `generalTransferMatrix` is positive definite
and nonsingular, and `generalOneShotWeights` is the unique strict global minimizer of
`generalTransferLoss`. -/
theorem deepTanhPINN_cubicWave_velocityTrace_transfer
    {ι_pde : Type*} [Fintype ι_pde] {K : ℕ} (hK : 1 ≤ K)
    (pts_pde : ι_pde → ℝ × ℝ) (pts_bcL pts_bcR bL bR : Fin 2 → ℝ) (f : ℝ → ℝ → ℝ)
    {w_pde : ℝ} (hwp : 0 < w_pde) :
    let net := canonicalDeepTanhPINN K
    let cond := waveCauchyDirichletTraces pts_bcL pts_bcR bL bR
    let w_tr : Fin 4 → ℝ := fun s ↦ (cond s).weight
    let D_H := pdeDesignMatrix (waveLinearOp 1) net.latentMap pts_pde
    let T_H : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ (cond s).designMatrix net.latentMap
    let f_vec : ι_pde → ℝ := fun i ↦ f (pts_pde i).1 (pts_pde i).2
    let y_tr : Fin 4 → Fin 2 → ℝ := fun s ↦ (cond s).target
    let M_gen := generalTransferMatrix w_pde w_tr D_H T_H
    let W_star := generalOneShotWeights w_pde w_tr D_H T_H f_vec y_tr
    ContDiff ℝ ⊤ (Function.uncurry (net.evalHead ⟨0, hK⟩)) ∧
      IsAbsBoundedPerturbationSpec 3 cubicWavePolyCoeff (3 / 4) ∧
      (∀ x : ℝ, truncExpansion 1 (3 / 4) waveCauchyMode x 0 = 0 ∧
        deriv (fun s ↦ truncExpansion 1 (3 / 4) waveCauchyMode x s) 0 = 1) ∧
      M_gen.PosDef ∧ IsUnit M_gen.det ∧
      (∀ W : Fin 2 → ℝ,
        generalTransferLoss w_pde w_tr D_H T_H f_vec y_tr W =
          w_pde * (∑ i : ι_pde, ((waveLinearOp 1).eval (headOutput net.latentMap W)
              (pts_pde i).1 (pts_pde i).2 - f (pts_pde i).1 (pts_pde i).2) ^ 2) +
            ∑ s : Fin 4, (cond s).loss (headOutput net.latentMap W)) ∧
      (∀ W : Fin 2 → ℝ,
        (cond 1).loss (headOutput net.latentMap W) =
          1 * ∑ i : Fin 2, (deriv (fun s ↦ headOutput net.latentMap W (![0, 1] i) s) 0 - 1) ^ 2) ∧
      (∀ W : Fin 2 → ℝ, W ≠ W_star →
        generalTransferLoss w_pde w_tr D_H T_H f_vec y_tr W_star <
          generalTransferLoss w_pde w_tr D_H T_H f_vec y_tr W) ∧
      (∀ W : Fin 2 → ℝ,
        IsMinOn (generalTransferLoss w_pde w_tr D_H T_H f_vec y_tr) Set.univ W ↔ W = W_star) := by
  intro net cond w_tr D_H T_H f_vec y_tr M_gen W_star
  have ht1 : (0 : ℝ) < Real.tanh 1 := tanh_pos_of_pos' zero_lt_one
  have htt1 : (0 : ℝ) < Real.tanh (Real.tanh 1) := tanh_pos_of_pos' ht1
  have hwtr : ∀ s : Fin 4, 0 < w_tr s := fun s ↦ by
    change 0 < (waveCauchyDirichletTraces pts_bcL pts_bcR bL bR s).weight
    rw [waveCauchyDirichletTraces_weight]; exact zero_lt_one
  have hM_pd : M_gen.PosDef := by
    rw [posDef_generalTransferMatrix_iff hwp hwtr]; intro v _ hT
    have hr0 := congrFun (hT 0) 0; have hr1 := congrFun (hT 0) 1
    simp only [T_H, cond, net, waveCauchyDirichletTraces_zero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, DerivativeTraceCondition.designMatrix_apply, partialDeriv2D_zero_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, canonicalDeepTanhPINN_latentMap_at_zero,
      Pi.zero_apply, Real.tanh_zero, zero_mul, zero_add] at hr0 hr1
    have hv1 : v 1 = 0 := (mul_eq_zero.mp hr0).resolve_left ht1.ne'
    rw [hv1, mul_zero, add_zero] at hr1
    have hv0 : v 0 = 0 := (mul_eq_zero.mp hr1).resolve_left htt1.ne'
    ext q; fin_cases q
    · exact hv0
    · exact hv1
  refine ⟨net.contDiff_evalHead_of_tanh rfl ⟨0, hK⟩,
    isAbsBoundedPerturbationSpec_cubicWave_benchmark.1,
    truncExpansion_waveCauchyMode_initial_data (3 / 4), hM_pd,
    isUnit_det_generalTransferMatrix_of_posDef hM_pd,
    fun W ↦ generalTransferLoss_eq_pde_add_trace_losses w_pde (waveLinearOp 1)
      (net.contDiff_latentMap_coord_of_tanh rfl) pts_pde f cond
      (waveCauchyDirichletTraces_order_le pts_bcL pts_bcR bL bR) W,
    fun W ↦ DerivativeTraceCondition.loss_velocityIC 1 ![0, 1] (fun _ ↦ 1)
      (headOutput net.latentMap W),
    fun W hne ↦ generalTransferLoss_generalOneShotWeights_lt hM_pd f_vec y_tr hne,
    fun W ↦ isMinOn_generalTransferLoss_iff_eq_generalOneShotWeights hM_pd f_vec y_tr W⟩

/-- Multi-order perturbative velocity-trace one-shot transfer theorem for `canonicalDeepTanhPINN K`
on the unforced cubic wave equation ($c = 1$, $\varepsilon = 3 / 4$, homogeneous Dirichlet BCs and
unit initial velocity $\partial_t u(x, 0) = 1$): the single positive-definite normal matrix
$M_{\mathrm{gen}}$ and its inverse $M_{\mathrm{gen}}^{-1}$ are reused across all orders
$0 \le j \le p$, achieving unique strict global minimization of the stagewise multi-trace transfer
loss at order $0$ and every order $1 \le j \le p$, while collapsing the order-$p$ truncated
expansion to a single linear readout. -/
theorem deepTanhPINN_cubicWave_perturbative_velocityTrace_transfer
    {ι_pde : Type*} [Fintype ι_pde] {K : ℕ} (hK : 1 ≤ K) (p : ℕ)
    (pts_pde : ι_pde → ℝ × ℝ) (pts_bcL pts_bcR : Fin 2 → ℝ)
    {w_pde : ℝ} (hwp : 0 < w_pde) :
    let net := canonicalDeepTanhPINN K
    let cond := waveCauchyDirichletTraces pts_bcL pts_bcR 0 0
    let w_tr : Fin 4 → ℝ := fun s ↦ (cond s).weight
    let D_H := pdeDesignMatrix (waveLinearOp 1) net.latentMap pts_pde
    let T_H : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ (cond s).designMatrix net.latentMap
    let M_gen := generalTransferMatrix w_pde w_tr D_H T_H
    let W_os := generalPerturbativeOneShotWeights w_pde (waveLinearOp 1) 3 cubicWavePolyCoeff
      net.latentMap pts_pde cond 0
    let u_os := generalPerturbativeOneShotSol w_pde (waveLinearOp 1) 3 cubicWavePolyCoeff
      net.latentMap pts_pde cond 0
    M_gen.PosDef ∧ IsUnit M_gen.det ∧
      (∀ W : Fin 2 → ℝ, W ≠ W_os 0 →
        generalTransferLoss w_pde w_tr D_H T_H 0 (fun s ↦ (cond s).target) (W_os 0) <
          generalTransferLoss w_pde w_tr D_H T_H 0 (fun s ↦ (cond s).target) W) ∧
      (∀ j, 1 ≤ j → j ≤ p →
        let f_j : ι_pde → ℝ := fun i ↦
          pertForcing 3 p j cubicWavePolyCoeff u_os (pts_pde i).1 (pts_pde i).2
        W_os j = generalOneShotWeights w_pde w_tr D_H T_H f_j (fun _ _ ↦ 0) ∧
        ∀ W : Fin 2 → ℝ, W ≠ W_os j →
          generalTransferLoss w_pde w_tr D_H T_H f_j (fun _ _ ↦ 0) (W_os j) <
            generalTransferLoss w_pde w_tr D_H T_H f_j (fun _ _ ↦ 0) W) ∧
      (∀ x t : ℝ, truncExpansion p (3 / 4) u_os x t =
        headOutput net.latentMap (∑ j ∈ Finset.range (p + 1), (3 / 4 : ℝ) ^ j • W_os j) x t) := by
  intro net cond w_tr D_H T_H M_gen W_os u_os
  rcases deepTanhPINN_cubicWave_velocityTrace_transfer hK pts_pde pts_bcL pts_bcR 0 0 0 hwp with
    ⟨_, _, _, hM_pd, hM_det, _⟩
  refine ⟨hM_pd, hM_det,
    fun W hne ↦ generalTransferLoss_generalPerturbativeOneShotWeights_zero_lt 3
      cubicWavePolyCoeff hM_pd 0 hne,
    fun j hj1 hjp ↦ ⟨generalPerturbativeOneShotWeights_eq_generalOneShotWeights_of_pos w_pde
        (waveLinearOp 1) 3 p cubicWavePolyCoeff net.latentMap pts_pde cond 0 hj1 hjp,
      fun W hne ↦ generalTransferLoss_generalPerturbativeOneShotWeights_lt_of_pos 3 p
        cubicWavePolyCoeff hM_pd 0 hj1 hjp hne⟩,
    fun x t ↦ truncExpansion_generalPerturbativeOneShotSol_eq_headOutput w_pde (waveLinearOp 1)
      3 p cubicWavePolyCoeff (3 / 4) net.latentMap pts_pde cond 0 x t⟩

/-! ### 4. Exact Perturbative One-Shot Recovery for the Cubic Wave Hierarchy -/

/-- Smooth two-dimensional latent feature map pairing the zeroth- and first-order space-time
cubic wave hierarchy modes `(waveSpacetimeMode 0, waveSpacetimeMode 1)`. -/
def waveSpacetimeLatent (x t : ℝ) : Fin 2 → ℝ :=
  ![waveSpacetimeMode 0 x t, waveSpacetimeMode 1 x t]

theorem waveSpacetimeLatent_def :
    waveSpacetimeLatent = fun x t ↦ ![waveSpacetimeMode 0 x t, waveSpacetimeMode 1 x t] := rfl

@[simp, grind =] theorem waveSpacetimeLatent_zero (x t : ℝ) :
    waveSpacetimeLatent x t 0 = x * t := rfl

@[simp, grind =] theorem waveSpacetimeLatent_one (x t : ℝ) :
    waveSpacetimeLatent x t 1 = waveSpacetimeMode 1 x t := rfl

/-- Every coordinate of `waveSpacetimeLatent` is $C^k$ (including $k = \top$) on $\mathbb{R}^2$. -/
theorem contDiff_waveSpacetimeLatent (k : ℕ∞ω) (q : Fin 2) :
    ContDiff ℝ k (Function.uncurry (fun x t ↦ waveSpacetimeLatent x t q)) := by
  fin_cases q
  · exact contDiff_waveSpacetimeMode 0 k
  · exact contDiff_waveSpacetimeMode 1 k

private lemma waveSpacetimeMode_in_span_waveSpacetimeLatent :
    ∀ j ≤ 1, ∃ W_j : Fin 2 → ℝ, waveSpacetimeMode j = headOutput waveSpacetimeLatent W_j := by
  intro j hj
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · exact ⟨![1, 0], by ext x t; simp [headOutput_apply, dotProduct, Fin.sum_univ_two]⟩
  · exact ⟨![0, 1], by ext x t; simp [headOutput_apply, dotProduct, Fin.sum_univ_two]⟩

/-- End-to-end cubic wave perturbative one-shot exact recovery theorem on `waveSpacetimeLatent`
with initial displacement `u(x, 0) = 0`, initial velocity `∂_t u(x, 0) = x`, and interior
collocation point `(1, 1)`: the general multi-trace normal matrix is positive definite and
nonsingular, `generalPerturbativeOneShotWeights` uniquely minimizes the stagewise multi-trace
losses at orders `0` and `1`, `generalPerturbativeOneShotSol` recovers `waveSpacetimeMode j`
identically on all of `ℝ × ℝ` for `j ≤ 1`, the order-`1` expansion at `ε = 3 / 4` collapses to a
single linear readout, preserves `u^{[1]}(x, 0) = 0` and `∂_t u^{[1]}(x, 0) = x`, and satisfies
the quantitative `O(|ε|²)` cubic wave PDE residual bounds on `[0, 2] × [0, 1]`. -/
theorem cubicWave_perturbative_oneShot_exact_recovery :
    let pts_pde : Fin 1 → ℝ × ℝ := ![(1, 1)]
    let cond : Fin 2 → DerivativeTraceCondition (Fin 1) :=
      ![⟨(0, 0), 1, ![(1, 0)], 0⟩, DerivativeTraceCondition.velocityIC 1 ![1] ![1]]
    let w_tr : Fin 2 → ℝ := fun s ↦ (cond s).weight
    let D_H := pdeDesignMatrix (waveLinearOp 1) waveSpacetimeLatent pts_pde
    let T_H : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun s ↦ (cond s).designMatrix waveSpacetimeLatent
    let M_gen := generalTransferMatrix 1 w_tr D_H T_H
    let W_os := generalPerturbativeOneShotWeights 1 (waveLinearOp 1) 3 cubicWavePolyCoeff
      waveSpacetimeLatent pts_pde cond 0
    let u_os := generalPerturbativeOneShotSol 1 (waveLinearOp 1) 3 cubicWavePolyCoeff
      waveSpacetimeLatent pts_pde cond 0
    let W_total := ∑ j ∈ Finset.range 2, (3 / 4 : ℝ) ^ j • W_os j
    M_gen.PosDef ∧ IsUnit M_gen.det ∧
      (∀ W : Fin 2 → ℝ, W ≠ W_os 0 →
        generalTransferLoss 1 w_tr D_H T_H 0 (fun s ↦ (cond s).target) (W_os 0) <
          generalTransferLoss 1 w_tr D_H T_H 0 (fun s ↦ (cond s).target) W) ∧
      (∀ W : Fin 2 → ℝ, W ≠ W_os 1 →
        let f_1 : Fin 1 → ℝ := fun i ↦
          pertForcing 3 1 1 cubicWavePolyCoeff u_os (pts_pde i).1 (pts_pde i).2
        generalTransferLoss 1 w_tr D_H T_H f_1 (fun _ _ ↦ 0) (W_os 1) <
          generalTransferLoss 1 w_tr D_H T_H f_1 (fun _ _ ↦ 0) W) ∧
      (∀ j ≤ 1, u_os j = waveSpacetimeMode j) ∧
      (∀ x t : ℝ, truncExpansion 1 (3 / 4) u_os x t =
        headOutput waveSpacetimeLatent W_total x t) ∧
      (∀ x : ℝ, truncExpansion 1 (3 / 4) u_os x 0 = 0 ∧
        deriv (fun s ↦ truncExpansion 1 (3 / 4) u_os x s) 0 = x) ∧
      (∀ x t : ℝ, x ∈ Set.Icc 0 2 → t ∈ Set.Icc 0 1 →
        |cubicWaveResidual 1 (3 / 4) 0 (truncExpansion 1 (3 / 4) u_os) x t| ≤
          (3 / 4 : ℝ) ^ 2 * pertRemainderBound 3 1 1 2 (3 / 4) ∧
        |cubicWaveResidual 1 (3 / 4) 0 (truncExpansion 1 (3 / 4) u_os) x t| ≤ 765 / 16) := by
  intro pts_pde cond w_tr D_H T_H M_gen W_os u_os W_total
  have hsol := isPerturbativeHierarchySol_iff.mp isPerturbativeHierarchySol_waveSpacetimeMode
  have hdt0 : deriv (fun s ↦ waveSpacetimeMode 0 1 s) 0 = 1 := by
    simp [waveSpacetimeMode_zero]
  have hdt1 : deriv (fun s ↦ waveSpacetimeMode 1 1 s) 0 = 0 :=
    (waveSpacetimeMode_initial_data 0 1).2.1
  have heval0 : (waveLinearOp 1).eval (waveSpacetimeMode 0) 1 1 = 0 := hsol.2.1 1 1 trivial
  have heval1 : (waveLinearOp 1).eval (waveSpacetimeMode 1) 1 1 = -(5 / 6) := by
    rw [hsol.2.2 1 le_rfl le_rfl 1 1 trivial, pertForcing_one, polyPerturbation_cubicWave,
      waveSpacetimeMode_zero]
    norm_num
  have hwtr_pos : ∀ s : Fin 2, 0 < w_tr s := fun s ↦ by
    fin_cases s <;> exact zero_lt_one
  have hord : ∀ s : Fin 2, (cond s).order.1 + (cond s).order.2 ≤ 2 := fun s ↦ by
    fin_cases s
    · change (0 : ℕ) + 0 ≤ 2; decide
    · change (0 : ℕ) + 1 ≤ 2; decide
  have hM_pd : M_gen.PosDef := by
    rw [posDef_generalTransferMatrix_iff zero_lt_one hwtr_pos]
    intro v hD hT
    have hvel := congrFun (hT 1) 0
    simp only [T_H, cond, DerivativeTraceCondition.velocityIC_order,
      DerivativeTraceCondition.velocityIC_pts, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, DerivativeTraceCondition.designMatrix_apply, partialDeriv2D_zero_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at hvel
    have hlat0 : (fun y s ↦ waveSpacetimeLatent y s 0) = waveSpacetimeMode 0 := rfl
    have hlat1 : (fun y s ↦ waveSpacetimeLatent y s 1) = waveSpacetimeMode 1 := rfl
    change deriv (fun s ↦ waveSpacetimeMode 0 1 s) 0 * v 0 +
      deriv (fun s ↦ waveSpacetimeMode 1 1 s) 0 * v 1 = 0 at hvel
    rw [hdt0, hdt1] at hvel
    have hv0 : v 0 = 0 := by linarith
    have hpde := congrFun hD 0
    rw [pdeDesignMatrix_mulVec_apply (waveLinearOp 1) (contDiff_waveSpacetimeLatent (2 : ℕ)),
      eval_headOutput (waveLinearOp 1) (contDiff_waveSpacetimeLatent (2 : ℕ))] at hpde
    simp only [pts_pde, Matrix.cons_val_zero, dotProduct, Fin.sum_univ_two, Fin.isValue,
      hlat0, hlat1, heval0, heval1, hv0, mul_zero, zero_add, Pi.zero_apply] at hpde
    have hv1 : v 1 = 0 := by linarith
    ext q; fin_cases q
    · exact hv0
    · exact hv1
  have hrec : ∀ j ≤ 1, u_os j = waveSpacetimeMode j :=
    generalPerturbativeOneShotSol_eq_of_latent_hierarchy zero_le_one
      (contDiff_waveSpacetimeLatent (2 : ℕ)) (fun s ↦ (hwtr_pos s).le) hord hM_pd
      isPerturbativeHierarchySol_waveSpacetimeMode
      (fun s i ↦ by
        fin_cases s <;> fin_cases i
        · simp [cond, partialDeriv2D_zero_zero, waveSpacetimeMode_zero]
        · change partialDeriv2D (0, 1) (waveSpacetimeMode 0) 1 0 = 1
          rw [partialDeriv2D_zero_one]; exact hdt0)
      (fun j hj1 hjp s i ↦ by
        obtain rfl : j = 1 := by omega
        fin_cases s <;> fin_cases i
        · simp [cond, partialDeriv2D_zero_zero, waveSpacetimeMode_one]
        · change partialDeriv2D (0, 1) (waveSpacetimeMode 1) 1 0 = 0
          rw [partialDeriv2D_zero_one]; exact hdt1)
      waveSpacetimeMode_in_span_waveSpacetimeLatent
  have htrunc_eq : truncExpansion 1 (3 / 4) u_os = truncExpansion 1 (3 / 4) waveSpacetimeMode := by
    ext x t; rw [truncExpansion_apply, truncExpansion_apply]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [hrec j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  refine ⟨hM_pd, isUnit_det_generalTransferMatrix_of_posDef hM_pd,
    fun W hne ↦ generalTransferLoss_generalPerturbativeOneShotWeights_zero_lt 3
      cubicWavePolyCoeff hM_pd 0 hne,
    fun W hne ↦ generalTransferLoss_generalPerturbativeOneShotWeights_lt_of_pos 3 1
      cubicWavePolyCoeff hM_pd 0 le_rfl le_rfl hne,
    hrec,
    fun x t ↦ truncExpansion_generalPerturbativeOneShotSol_eq_headOutput 1 (waveLinearOp 1)
      3 1 cubicWavePolyCoeff (3 / 4) waveSpacetimeLatent pts_pde cond 0 x t,
    fun x ↦ htrunc_eq ▸ ⟨(waveSpacetimeMode_initial_data (3 / 4) x).2.2.1,
      (waveSpacetimeMode_initial_data (3 / 4) x).2.2.2⟩,
    fun x t hx ht ↦ htrunc_eq ▸ abs_cubicWaveResidual_waveSpacetimeMode_at_three_quarters hx ht⟩

/-! ### 5. Canonical Fisher--KPP Bridge and Frozen-Operator Diffusivity-Perturbation Synthesis -/

/-- Joint synthesis connecting the canonical `TauCeti.PDE.IsFisherKPP` classification and minimal
traveling-wave spreading speeds `TauCeti.PDE.kppMinimalSpeed` across the paper's benchmark
exponents — confirming `IsFisherKPP` for $(n_1, n_2) \in \{(1, 1), (1, 10)\}$ and proving
sharpness `¬ IsFisherKPP` for the superlinear $(10, 1)$ and $(2, 1)$ benchmarks — with the
frozen-operator varying-diffusivity KPP--Fisher hierarchy `kppDiffPertMode δD`, initial-profile
preservation, and quantitative $O(|\varepsilon|^2)$ shifted-diffusivity residual bound. -/
theorem kppFisher_operatorPerturbation_and_canonicalKPP_synthesis (δD : ℝ) :
    TauCeti.PDE.IsFisherKPP (kppReaction 1 1 (1 / 2)) ∧
      TauCeti.PDE.kppMinimalSpeed (kppReaction 1 1 (1 / 2)) = 2 * Real.sqrt (1 / 2) ∧
      TauCeti.PDE.IsFisherKPP (kppReaction 1 10 (1 / 10)) ∧
      TauCeti.PDE.kppMinimalSpeed (kppReaction 1 10 (1 / 10)) = 2 * Real.sqrt (1 / 10) ∧
      ¬ TauCeti.PDE.IsFisherKPP (kppReaction 10 1 (1 / 10)) ∧
      ¬ TauCeti.PDE.IsFisherKPP (kppReaction 2 1 (3 / 10)) ∧
      IsOpPertHierarchySol (kppLinearOp 1) (diffusivityPertOp δD) 2 1 (kppPolyCoeff 1 1)
        0 (kppDiffPertMode δD) Set.univ ∧
      (∀ ε x : ℝ, truncExpansion 1 ε (kppDiffPertMode δD) x 0 = Real.sin x) ∧
      (∀ {ε ε₀ x t : ℝ}, |ε| ≤ ε₀ →
        (x, t) ∈ Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1 →
        |kppFisherResidual (1 + ε * δD) 1 1 ε 0 (truncExpansion 1 ε (kppDiffPertMode δD)) x t| ≤
          |ε| ^ 2 * (|δD| * (1 + |1 - δD|) + pertRemainderBound 2 1 1 (1 + |1 - δD|) ε₀)) :=
  ⟨isFisherKPP_kppReaction le_rfl (by norm_num),
   kppMinimalSpeed_kppReaction le_rfl (1 / 2),
   isFisherKPP_kppReaction (by decide) (by norm_num),
   kppMinimalSpeed_kppReaction (by decide) (1 / 10),
   not_isFisherKPP_kppReaction_of_two_le (by decide) 1 (1 / 10),
   not_isFisherKPP_kppReaction_of_two_le le_rfl 1 (3 / 10),
   isOpPertHierarchySol_kppDiffPertMode δD,
   truncExpansion_kppDiffPertMode_at_zero δD,
   fun hε hxt ↦ abs_kppFisherResidual_kppDiffPertMode_le hε hxt⟩

end Papers.arxiv_2511_11137

end
