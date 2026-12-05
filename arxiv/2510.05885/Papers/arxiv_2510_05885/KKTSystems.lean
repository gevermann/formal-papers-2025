module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexis Montoison, François Pacaud, Michael Saunders, Sungho Shin, and Dominique Orban,
"MadNCL: A GPU Implementation of Algorithm NCL for Large-Scale, Degenerate Nonlinear Programs",
arXiv:2510.05885, https://arxiv.org/abs/2510.05885.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.AugmentedLagrangian.SlackFormulation
public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import Papers.arxiv_2510_05885.Formulation
public import Papers.arxiv_2510_05885.SaddleInertia

import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# NCL KKT Conditions, Algorithm MadNCL Updates, NCO Reformulation, and KKT Reductions

Formalization of the NCL Lagrangian and KKT optimality conditions, outer-loop multiplier/penalty
updates, inner IPM barrier homotopy and Algorithm 1 (`MadNCL`) parameter/extrapolation updates,
NCO-to-NLP slack reformulation, and the KKT linear-system reduction chain (`K₃ → K₂ → K₂ᵣ →
K₁ → K₁ₛ`) from Sections 2–3 of Montoison, Pacaud, Saunders, Shin, and Orban
(*MadNCL: A GPU Implementation of Algorithm NCL for Large-Scale, Degenerate Nonlinear Programs*,
`arXiv:2510.05885`):

1. **NCL Lagrangian, KKT optimality, outer loop, and Algorithm 1 (`Section 2`)**:
   - NCL Lagrangian `nclLagrangian` (`\eqref{eq:lagrangianncl}`) coinciding with
     `nclProgram.lagrangian`, five-block KKT system `IsNCLKKTPoint` (`\eqref{eq:kktncl}`),
     equivalence `isKKTPoint_nclProgram_iff` with `Optimization.NonlinearProgram.IsKKTPoint`,
     and exact recovery `isKKTPoint_nlpProgram_of_isNCLKKTPoint_zero` of an original NLP KKT point
     when `r = 0`.
   - Outer-loop update `almOuterUpdate` (`\eqref{eq:auglagupdate}`) and agreement
     `almOuterUpdate_eq_of_ncl_con` with Algorithm 1 (`y_{k+1} = y_k + ρ_k r_{k+1}`).
   - Inner IPM barrier residual `nclBarrierResidual` (`\eqref{eq:kktnclipm}`), limit equivalence
     `nclBarrierResidual_zero_eq_zero_iff_isNCLKKTPoint` at `μ_k = 0`, and Algorithm 1
     (`\label{algo:nclipm}`) extrapolation acceptance test and geometric/superlinear `μ_k` update.
2. **NCO-to-NLP slack reformulation (`Section 3.1`)**:
   - Feasible set `ncoFeasibleSet` and slack lift `ncoToNlpObj`, `ncoToNlpCon` (`x = (t, s)`),
     with exact feasibility (`mem_ncoFeasibleSet_iff_exists_slack`), global minimizer
     (`isMinOn_nco_iff_nlp`), and local minimizer (`isLocalMinOn_nco_iff_nlp`) equivalences.
3. **KKT linear-system reductions, block `LDL^T` identities, and Proposition 3.1 (`Section 3`)**:
   - Equivalence `k3SystemSol_iff_k2unreg` between the 5-block Newton system `(K₃)`
     (`\eqref{eq:K3}`) and the symmetrized system `\eqref{eq:K2unreg}` via `\eqref{eq:K3_blocks}`.
   - Explicit block `LDL^T` factorizations `k2Matrix_perm_eq_ldlt` (`\eqref{eq:ldlk2}`) and
     `k2rMatrix_swap_eq_ldlt` (`\eqref{eq:ldlk2r}`).
   - Exact linear-system equivalences `k2System_iff_k2rSystem` (`\eqref{eq:K2}` ↔ `\eqref{eq:K2r}`
     via `\eqref{eq:K2-elimination}`) and `k2rSystem_iff_k1System` (`\eqref{eq:K2r}` ↔
     `\eqref{eq:K1}` via `\eqref{eq:K1-elimination}`).
   - **Proposition 3.1** (`k1PrimeSystem_iff_k1sSystem`): exact Schur elimination of `Δs` from
     `\eqref{eq:K1'}` to `\eqref{eq:K1s}` (with the exact $(\Sigma_s + \hat{\rho}_k I)^{-1}$
     factor on $r_s$), asymptotic limits `tendsto_omegaReg_diag_atTop` and
     `tendsto_omegaReg_diag_zero` of `Ω_k`, a compiling counterexample
     `proposition_3_1_printed_rhs_counterexample` to the unscaled RHS printed in `\eqref{eq:K1s}`,
     and a concrete `Fin 2` KKT reduction witness `exists_kkt_reduction_witness_fin2`.

## Main declarations

- **NCL KKT & Algorithm 1**: `Papers.«arxiv-2510.05885».nclLagrangian`,
  `Papers.«arxiv-2510.05885».nclLagrangian_eq_program_lagrangian`,
  `Papers.«arxiv-2510.05885».IsNCLKKTPoint`,
  `Papers.«arxiv-2510.05885».isKKTPoint_nclProgram_iff`,
  `Papers.«arxiv-2510.05885».isKKTPoint_nlpProgram_of_isNCLKKTPoint_zero`,
  `Papers.«arxiv-2510.05885».almOuterUpdate`,
  `Papers.«arxiv-2510.05885».almOuterUpdate_eq_of_ncl_con`,
  `Papers.«arxiv-2510.05885».nclBarrierResidual`,
  `Papers.«arxiv-2510.05885».nclBarrierResidual_zero_eq_zero_iff_isNCLKKTPoint`,
  `Papers.«arxiv-2510.05885».madnclNextMu`, `Papers.«arxiv-2510.05885».madnclNextEta`,
  `Papers.«arxiv-2510.05885».madnclNextOmega`,
  `Papers.«arxiv-2510.05885».madnclExtrapolationAccepted`,
  `Papers.«arxiv-2510.05885».madnclNextMu_pos`,
  `Papers.«arxiv-2510.05885».madnclNextMu_le_linear`,
  `Papers.«arxiv-2510.05885».madnclNextMu_eq_rpow_of_le_one`.
- **NCO-to-NLP reformulation**: `Papers.«arxiv-2510.05885».ncoFeasibleSet`,
  `Papers.«arxiv-2510.05885».ncoToNlpObj`, `Papers.«arxiv-2510.05885».ncoToNlpCon`,
  `Papers.«arxiv-2510.05885».mem_ncoFeasibleSet_iff_exists_slack`,
  `Papers.«arxiv-2510.05885».isMinOn_nco_iff_nlp`,
  `Papers.«arxiv-2510.05885».isLocalMinOn_nco_iff_nlp`.
- **KKT reductions & Proposition 3.1**: `Papers.«arxiv-2510.05885».sigmaDiag`,
  `Papers.«arxiv-2510.05885».k3SystemSol`, `Papers.«arxiv-2510.05885».k3SystemSol_iff_k2unreg`,
  `Papers.«arxiv-2510.05885».k2PermMatrix`, `Papers.«arxiv-2510.05885».k2Matrix_perm_eq_ldlt`,
  `Papers.«arxiv-2510.05885».k2rSwapMatrix`, `Papers.«arxiv-2510.05885».k2rMatrix_swap_eq_ldlt`,
  `Papers.«arxiv-2510.05885».k2System_iff_k2rSystem`,
  `Papers.«arxiv-2510.05885».k2rSystem_iff_k1System`,
  `Papers.«arxiv-2510.05885».k2rSystem_iff_k1System_of_grad`,
  `Papers.«arxiv-2510.05885».k1PrimeSystem_iff_k1sSystem`,
  `Papers.«arxiv-2510.05885».tendsto_omegaReg_diag_atTop`,
  `Papers.«arxiv-2510.05885».tendsto_omegaReg_diag_zero`,
  `Papers.«arxiv-2510.05885».proposition_3_1_printed_rhs_counterexample`,
  `Papers.«arxiv-2510.05885».exists_kkt_reduction_witness_fin2`.

## Source correspondence

Anchored to `arxiv.tex`:
- Section 2.1 (`\label{sec:ncl:outer}`, `\eqref{eq:auglagupdate}`, lines 301–319):
  `almOuterUpdate`, `almOuterUpdate_eq_of_ncl_con`.
- Section 2.2 (`\label{sec:ncl:inner}`, `\eqref{eq:lagrangianncl}`, `\eqref{eq:kktncl}`,
  lines 320–347): `nclLagrangian`, `nclLagrangian_eq_program_lagrangian`, `IsNCLKKTPoint`,
  `isKKTPoint_nclProgram_iff`, `isKKTPoint_nlpProgram_of_isNCLKKTPoint_zero`.
- Section 2.3 (`\label{sec:ncl:madncl}`, Algorithm `\label{algo:nclipm}`, `\eqref{eq:kktnclipm}`,
  `\eqref{eq:ncl:extrapolation}`, lines 348–451): `nclBarrierResidual`,
  `nclBarrierResidual_zero_eq_zero_iff_isNCLKKTPoint`, `madnclNextMu`, `madnclNextEta`,
  `madnclNextOmega`, `madnclExtrapolationAccepted`, `madnclNextMu_pos`, `madnclNextMu_le_linear`,
  `madnclNextMu_eq_rpow_of_le`.
- Section 3.1–3.3 (`\eqref{eq:K3}`, `\eqref{eq:K3_blocks}`, `\eqref{eq:K2unreg}`,
  `\eqref{eq:ldlk2}`, `\eqref{eq:K2}`, `\eqref{eq:K2-elimination}`, `\eqref{eq:K2r}`,
  `\eqref{eq:ldlk2r}`, `\eqref{eq:K1}`, `\eqref{eq:K1-elimination}`, Proposition 3.1
  `\eqref{eq:K1'}`/`\eqref{eq:K1s}`, lines 461–790): `ncoFeasibleSet`, `ncoToNlpObj`,
  `ncoToNlpCon`, `mem_ncoFeasibleSet_iff_exists_slack`, `isMinOn_nco_iff_nlp`,
  `isLocalMinOn_nco_iff_nlp`, `sigmaDiag`, `k3SystemSol`, `k3SystemSol_iff_k2unreg`,
  `k2PermMatrix`, `k2Matrix_perm_eq_ldlt`, `k2rSwapMatrix`, `k2rMatrix_swap_eq_ldlt`,
  `k2System_iff_k2rSystem`, `k2rSystem_iff_k1System`, `k2rSystem_iff_k1System_of_grad`,
  `k1PrimeSystem_iff_k1sSystem`, `tendsto_omegaReg_diag_atTop`, `tendsto_omegaReg_diag_zero`,
  `proposition_3_1_printed_rhs_counterexample`, `exists_kkt_reduction_witness_fin2`.

## Formalization notes

See `README.md#formalization-notes` for the missing $(\Sigma_s + \hat{\rho}_k I)^{-1}$ factor
in the right-hand side of Proposition 3.1 (`\eqref{eq:K1s}`).
-/

@[expose] public section

noncomputable section

open Filter Set Matrix
open scoped Topology

namespace Papers.arxiv_2510_05885

/-! ### 1. NCL Lagrangian, KKT Optimality Conditions, and Algorithm 1 Updates -/

section NCLOptimalityAndAlgorithm

section LagrangianAndKKT
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Lagrangian `L(x, r, y, z_l, z_u)` for subproblem `\NCk` (`\eqref{eq:lagrangianncl}`). -/
def nclLagrangian (φ : (ι → ℝ) → ℝ) (c : (ι → ℝ) → (κ → ℝ))
    (yk : κ → ℝ) (ρk : ℝ) (ℓ u : ι → ℝ)
    (x : ι → ℝ) (r : κ → ℝ) (y : κ → ℝ) (zl zu : ι → ℝ) : ℝ :=
  φ x + yk ⬝ᵥ r + (ρk / 2) * (r ⬝ᵥ r) - y ⬝ᵥ (c x + r) - zl ⬝ᵥ (x - ℓ) - zu ⬝ᵥ (u - x)

/-- Definitional unfolding of `Papers.«arxiv-2510.05885».nclLagrangian`. -/
lemma nclLagrangian_def (φ : (ι → ℝ) → ℝ) (c : (ι → ℝ) → (κ → ℝ))
    (yk : κ → ℝ) (ρk : ℝ) (ℓ u : ι → ℝ) :
    nclLagrangian φ c yk ρk ℓ u = fun x r y zl zu ↦
      φ x + yk ⬝ᵥ r + (ρk / 2) * (r ⬝ᵥ r) - y ⬝ᵥ (c x + r) - zl ⬝ᵥ (x - ℓ) - zu ⬝ᵥ (u - x) :=
  rfl

@[simp, grind =] lemma nclLagrangian_apply (φ : (ι → ℝ) → ℝ) (c : (ι → ℝ) → (κ → ℝ))
    (yk : κ → ℝ) (ρk : ℝ) (ℓ u : ι → ℝ)
    (x : ι → ℝ) (r : κ → ℝ) (y : κ → ℝ) (zl zu : ι → ℝ) :
    nclLagrangian φ c yk ρk ℓ u x r y zl zu =
      φ x + yk ⬝ᵥ r + (ρk / 2) * (r ⬝ᵥ r) - y ⬝ᵥ (c x + r) - zl ⬝ᵥ (x - ℓ) - zu ⬝ᵥ (u - x) :=
  rfl

/-- `nclLagrangian` agrees identically with `(nclProgram φ c yk ρk ℓ u).lagrangian`. -/
theorem nclLagrangian_eq_program_lagrangian (φ : (ι → ℝ) → ℝ) (c : (ι → ℝ) → (κ → ℝ))
    (yk : κ → ℝ) (ρk : ℝ) (ℓ u : ι → ℝ)
    (x : ι → ℝ) (r : κ → ℝ) (y : κ → ℝ) (zl zu : ι → ℝ) :
    (nclProgram φ c yk ρk ℓ u).lagrangian (x, r) y (Sum.elim zl zu) =
      nclLagrangian φ c yk ρk ℓ u x r y zl zu := by
  simp only [Optimization.NonlinearProgram.lagrangian_apply, nclProgram_obj, nclObjective_apply,
    nclProgram_eqCon, nclProgram_ineqCon_inl, nclProgram_ineqCon_inr, nclLagrangian_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, dotProduct, Pi.add_apply, Pi.sub_apply]
  ring

/-- Five-block KKT conditions (`\eqref{eq:kktncl}`) for the `\NCk` subproblem. -/
def IsNCLKKTPoint (φ : (ι → ℝ) → ℝ) (c : (ι → ℝ) → (κ → ℝ))
    (yk : κ → ℝ) (ρk : ℝ) (ℓ u : ι → ℝ)
    (x : ι → ℝ) (r : κ → ℝ) (y : κ → ℝ) (zl zu : ι → ℝ) : Prop :=
  (fderiv ℝ φ x - (∑ j, y j • fderiv ℝ (fun v ↦ c v j) x) -
    (∑ i, (zl i - zu i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) = 0) ∧
  (yk + ρk • r - y = 0) ∧
  (c x + r = 0) ∧
  (∀ i, 0 ≤ x i - ℓ i ∧ 0 ≤ zl i ∧ zl i * (x i - ℓ i) = 0) ∧
  (∀ i, 0 ≤ u i - x i ∧ 0 ≤ zu i ∧ zu i * (u i - x i) = 0)

/-- Definitional unfolding of `Papers.«arxiv-2510.05885».IsNCLKKTPoint`. -/
lemma isNCLKKTPoint_def (φ : (ι → ℝ) → ℝ) (c : (ι → ℝ) → (κ → ℝ))
    (yk : κ → ℝ) (ρk : ℝ) (ℓ u : ι → ℝ)
    (x : ι → ℝ) (r : κ → ℝ) (y : κ → ℝ) (zl zu : ι → ℝ) :
    IsNCLKKTPoint φ c yk ρk ℓ u x r y zl zu =
      ((fderiv ℝ φ x - (∑ j, y j • fderiv ℝ (fun v ↦ c v j) x) -
        (∑ i, (zl i - zu i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) = 0) ∧
       (yk + ρk • r - y = 0) ∧
       (c x + r = 0) ∧
       (∀ i, 0 ≤ x i - ℓ i ∧ 0 ≤ zl i ∧ zl i * (x i - ℓ i) = 0) ∧
       (∀ i, 0 ≤ u i - x i ∧ 0 ≤ zu i ∧ zu i * (u i - x i) = 0)) :=
  rfl

omit [Fintype ι] in
private lemma hasFDerivAt_nclProgram_obj [Finite ι] (φ : (ι → ℝ) → ℝ) (yk : κ → ℝ) (ρk : ℝ)
    {x : ι → ℝ} (r : κ → ℝ) {f' : StrongDual ℝ (ι → ℝ)} (hf : HasFDerivAt φ f' x) :
    HasFDerivAt (fun p : (ι → ℝ) × (κ → ℝ) ↦ nclObjective φ yk ρk p.1 p.2)
      (f'.comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ)) +
        (∑ j : κ, (yk j + ρk * r j) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp
            (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ))))) (x, r) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hfst_p : HasFDerivAt (Prod.fst : (ι → ℝ) × (κ → ℝ) → (ι → ℝ))
      (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ)) (x, r) :=
    (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ)).hasFDerivAt
  have h1 : HasFDerivAt (fun p : (ι → ℝ) × (κ → ℝ) ↦ φ p.1)
      (f'.comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ))) (x, r) :=
    hf.comp (x, r) hfst_p
  have hproj : ∀ j : κ, HasFDerivAt (fun p : (ι → ℝ) × (κ → ℝ) ↦ p.2 j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp
        (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ))) (x, r) := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ))).hasFDerivAt
  have h2 : HasFDerivAt (fun p : (ι → ℝ) × (κ → ℝ) ↦ yk ⬝ᵥ p.2)
      (∑ j : κ, yk j • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp
        (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ)))) (x, r) := by
    simpa only [dotProduct] using HasFDerivAt.fun_sum fun j _ ↦ (hproj j).const_mul (yk j)
  have h3 : HasFDerivAt (fun p : (ι → ℝ) × (κ → ℝ) ↦ (ρk / 2) * (p.2 ⬝ᵥ p.2))
      (∑ j : κ, (ρk * r j) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp
        (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ)))) (x, r) := by
    have hsq : HasFDerivAt (fun p : (ι → ℝ) × (κ → ℝ) ↦ ∑ j : κ, p.2 j * p.2 j)
        (∑ j : κ, (r j + r j) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp
          (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ)))) (x, r) := by
      simpa only [add_smul] using HasFDerivAt.fun_sum fun j _ ↦ (hproj j).fun_mul (hproj j)
    have hmul := hsq.const_mul (ρk / 2)
    have hsum_eq : (ρk / 2) •
        (∑ j : κ, (r j + r j) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp
          (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ)))) =
        ∑ j : κ, (ρk * r j) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp
          (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ))) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul]
      congr 1
      ring
    simpa only [dotProduct, hsum_eq] using hmul
  have htot := (h1.add h2).add h3
  have hlin : (f'.comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ)) +
      ∑ j : κ, yk j • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp
        (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ)))) +
      ∑ j : κ, (ρk * r j) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp
        (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ))) =
      f'.comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ)) +
        ∑ j : κ, (yk j + ρk * r j) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp
            (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ))) := by
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ (add_smul _ _ _).symm
  simp only [nclObjective_apply]
  rw [← hlin]
  exact htot

/-- Exact equivalence between `nclProgram.IsKKTPoint` and the five-block NCL KKT system
`\eqref{eq:kktncl}` (`IsNCLKKTPoint`). -/
theorem isKKTPoint_nclProgram_iff (φ : (ι → ℝ) → ℝ) {c : (ι → ℝ) → (κ → ℝ)}
    (yk : κ → ℝ) (ρk : ℝ) (ℓ u : ι → ℝ) {x : ι → ℝ} (r : κ → ℝ) (y : κ → ℝ) (zl zu : ι → ℝ)
    (hf : DifferentiableAt ℝ φ x) (hc : ∀ j, DifferentiableAt ℝ (fun v ↦ c v j) x) :
    (nclProgram φ c yk ρk ℓ u).IsKKTPoint (x, r) y (Sum.elim zl zu) ↔
      IsNCLKKTPoint φ c yk ρk ℓ u x r y zl zu := by
  classical
  let P := nclProgram φ c yk ρk ℓ u
  rw [P.isKKTPoint_iff, isFeasible_nclProgram_iff, mem_nclFeasibleSet_iff, isNCLKKTPoint_def]
  have hobj_fd : fderiv ℝ P.obj (x, r) =
      (fderiv ℝ φ x).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ)) +
        ∑ j : κ, (yk j + ρk * r j) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp
            (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ))) :=
    (hasFDerivAt_nclProgram_obj φ yk ρk r hf.hasFDerivAt).fderiv
  have heq_fd : ∀ j : κ, fderiv ℝ (P.eqCon j) (x, r) =
      (fderiv ℝ (fun v ↦ c v j) x).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ)) +
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp
          (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ)) := fun j ↦ by
    have h1 := (hc j).hasFDerivAt.comp (x, r)
      (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ)).hasFDerivAt
    have h2 : HasFDerivAt (fun p : (ι → ℝ) × (κ → ℝ) ↦ p.2 j)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp
          (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ))) (x, r) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp
        (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ))).hasFDerivAt
    exact (h1.add h2).fderiv
  have hineq_inl : ∀ i : ι, fderiv ℝ (P.ineqCon (Sum.inl i)) (x, r) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ)) := fun i ↦
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ))).hasFDerivAt.sub_const (ℓ i)).fderiv
  have hineq_inr : ∀ i : ι, fderiv ℝ (P.ineqCon (Sum.inr i)) (x, r) =
      -((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ))) := fun i ↦
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ))).hasFDerivAt.const_sub (u i)).fderiv
  have hstat_iff :
      (fderiv ℝ P.obj (x, r) - (∑ j : κ, y j • fderiv ℝ (P.eqCon j) (x, r)) -
        (∑ s : ι ⊕ ι, Sum.elim zl zu s • fderiv ℝ (P.ineqCon s) (x, r)) = 0) ↔
      (fderiv ℝ φ x - (∑ j, y j • fderiv ℝ (fun v ↦ c v j) x) -
        (∑ i, (zl i - zu i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) = 0) ∧
      (yk + ρk • r - y = 0) := by
    constructor
    · intro hstat
      refine ⟨?_, ?_⟩
      · ext dx
        have hval := congr_arg (fun L : StrongDual ℝ ((ι → ℝ) × (κ → ℝ)) ↦ L (dx, 0)) hstat
        simp [hobj_fd, heq_fd, hineq_inl, hineq_inr, Fintype.sum_sum_type, sub_mul,
          Finset.sum_sub_distrib] at hval ⊢
        linarith
      · ext k
        have hval := congr_arg (fun L : StrongDual ℝ ((ι → ℝ) × (κ → ℝ)) ↦
          L (0, Pi.single k (1 : ℝ))) hstat
        simp [hobj_fd, heq_fd, hineq_inl, hineq_inr, Fintype.sum_sum_type,
          Pi.single_apply] at hval ⊢
        linarith
    · rintro ⟨hxstat, hrstat⟩
      apply ContinuousLinearMap.ext
      rintro ⟨dx, dr⟩
      have hxval : (fderiv ℝ φ x) dx - (∑ j, y j * (fderiv ℝ (fun v ↦ c v j) x) dx) -
          (∑ i, zl i * dx i - ∑ i, zu i * dx i) = 0 := by
        simpa [sub_mul, Finset.sum_sub_distrib] using
          congr_arg (fun L : StrongDual ℝ (ι → ℝ) ↦ L dx) hxstat
      have hrval : ∑ j : κ, (yk j + ρk * r j - y j) * dr j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hj := congr_fun hrstat j
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
          rw [hj, zero_mul]
      have hsum_r : (∑ j : κ, (yk j + ρk * r j) * dr j) - (∑ j : κ, y j * dr j) =
          ∑ j : κ, (yk j + ρk * r j - y j) * dr j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      suffices hgoal :
          (fderiv ℝ φ x) dx + (∑ j, (yk j + ρk * r j) * dr j) -
            ((∑ j, y j * (fderiv ℝ (fun v ↦ c v j) x) dx) + (∑ j, y j * dr j)) -
            (∑ i, zl i * dx i + -∑ i, zu i * dx i) = 0 by
        simpa [hobj_fd, heq_fd, hineq_inl, hineq_inr, Fintype.sum_sum_type, Finset.sum_add_distrib]
      linarith
  constructor
  · rintro ⟨⟨hbox, hcr⟩, hnn, hcompl, hstat⟩
    obtain ⟨hxstat, hrstat⟩ := hstat_iff.mp hstat
    refine ⟨hxstat, hrstat, hcr, fun i ↦ ?_, fun i ↦ ?_⟩
    · exact ⟨sub_nonneg.mpr (hbox.1 i), by simpa using hnn (.inl i),
        by simpa [P] using hcompl (.inl i)⟩
    · exact ⟨sub_nonneg.mpr (hbox.2 i), by simpa using hnn (.inr i),
        by simpa [P] using hcompl (.inr i)⟩
  · rintro ⟨hxstat, hrstat, hcr, hl, hu⟩
    refine ⟨⟨⟨fun i ↦ sub_nonneg.mp (hl i).1, fun i ↦ sub_nonneg.mp (hu i).1⟩, hcr⟩,
      fun s ↦ ?_, fun s ↦ ?_, hstat_iff.mpr ⟨hxstat, hrstat⟩⟩
    · rcases s with i | i <;> [exact (hl i).2.1; exact (hu i).2.1]
    · rcases s with i | i <;> [exact (hl i).2.2; exact (hu i).2.2]

/-- Exact recovery of an original NLP KKT point: when `(x, r = 0, y, z_l, z_u)` satisfies the NCL
KKT conditions `\eqref{eq:kktncl}`, `y = y_k` and `(x, y, z_l, z_u)` is a KKT point of
`nlpProgram φ c ℓ u`. -/
theorem isKKTPoint_nlpProgram_of_isNCLKKTPoint_zero (φ : (ι → ℝ) → ℝ) (c : (ι → ℝ) → (κ → ℝ))
    (yk : κ → ℝ) (ρk : ℝ) (ℓ u : ι → ℝ) {x : ι → ℝ} {y : κ → ℝ} {zl zu : ι → ℝ}
    (hkkt : IsNCLKKTPoint φ c yk ρk ℓ u x 0 y zl zu) :
    y = yk ∧ (nlpProgram φ c ℓ u).IsKKTPoint x y (Sum.elim zl zu) := by
  classical
  obtain ⟨hxstat, hrstat, hcr, hl, hu⟩ := hkkt
  have hy_eq : y = yk := by
    rw [smul_zero, add_zero, sub_eq_zero] at hrstat
    exact hrstat.symm
  have hcx : c x = 0 := by simpa only [add_zero] using hcr
  have heq_fn : ∀ j : κ, (nlpProgram φ c ℓ u).eqCon j = fun v ↦ c v j := fun j ↦
    funext fun v ↦ nlpProgram_eqCon φ c ℓ u j v
  have hineq_inl : ∀ i : ι, fderiv ℝ ((nlpProgram φ c ℓ u).ineqCon (Sum.inl i)) x =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.sub_const
      (ℓ i)).fderiv
  have hineq_inr : ∀ i : ι, fderiv ℝ ((nlpProgram φ c ℓ u).ineqCon (Sum.inr i)) x =
      -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.const_sub
      (u i)).fderiv
  refine ⟨hy_eq, ?_⟩
  rw [Optimization.NonlinearProgram.isKKTPoint_iff, isFeasible_nlpProgram_iff,
    mem_nlpFeasibleSet_iff]
  refine ⟨⟨⟨fun i ↦ sub_nonneg.mp (hl i).1, fun i ↦ sub_nonneg.mp (hu i).1⟩, hcx⟩,
    fun s ↦ ?_, fun s ↦ ?_, ?_⟩
  · rcases s with i | i <;> [exact (hl i).2.1; exact (hu i).2.1]
  · rcases s with i | i <;> [exact (hl i).2.2; exact (hu i).2.2]
  · ext dx
    have hxval := congr_arg (fun L : StrongDual ℝ (ι → ℝ) ↦ L dx) hxstat
    simp [sub_mul, Finset.sum_sub_distrib] at hxval
    simp [nlpProgram_obj, heq_fn, hineq_inl, hineq_inr, Fintype.sum_sum_type]
    linarith

end LagrangianAndKKT

section OuterLoopAndIPM
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Augmented Lagrangian outer-loop update rule `\eqref{eq:auglagupdate}`: updates multipliers
`y_{k+1} = y_k - ρ_k c(x_{k+1})` when `‖c(x_{k+1})‖_∞ ≤ η_k`, and otherwise scales the penalty
parameter `ρ_{k+1} = 10 ρ_k`. -/
def almOuterUpdate (yk : κ → ℝ) (ρk ηk : ℝ) (cx : κ → ℝ) : (κ → ℝ) × ℝ :=
  if ‖cx‖ ≤ ηk then (yk - ρk • cx, ρk) else (yk, 10 * ρk)

/-- Definitional unfolding of `Papers.«arxiv-2510.05885».almOuterUpdate`. -/
lemma almOuterUpdate_def (yk : κ → ℝ) (ρk ηk : ℝ) (cx : κ → ℝ) :
    almOuterUpdate yk ρk ηk cx =
      if ‖cx‖ ≤ ηk then (yk - ρk • cx, ρk) else (yk, 10 * ρk) :=
  rfl

/-- On the NCL constraint manifold `c(x_{k+1}) + r_{k+1} = 0`, the outer update
`\eqref{eq:auglagupdate}` matches Algorithm 1 (`y_{k+1} = y_k + ρ_k r_{k+1}` when
`‖r_{k+1}‖_∞ ≤ η_k`). -/
theorem almOuterUpdate_eq_of_ncl_con (yk : κ → ℝ) (ρk ηk : ℝ) {cx r : κ → ℝ}
    (hcr : cx + r = 0) :
    almOuterUpdate yk ρk ηk cx =
      if ‖r‖ ≤ ηk then (yk + ρk • r, ρk) else (yk, 10 * ρk) := by
  have hcx : cx = -r := eq_neg_of_add_eq_zero_left hcr
  rw [almOuterUpdate_def, hcx, norm_neg, smul_neg, sub_neg_eq_add]

/-- Inner IPM homotopy barrier residual `F(w, ρ_k, y_k, μ_k)` from `\eqref{eq:kktnclipm}`. -/
def nclBarrierResidual (φ : (ι → ℝ) → ℝ) (c : (ι → ℝ) → (κ → ℝ))
    (yk : κ → ℝ) (ρk μk : ℝ) (ℓ u : ι → ℝ)
    (x : ι → ℝ) (r : κ → ℝ) (y : κ → ℝ) (zl zu : ι → ℝ) :
    StrongDual ℝ (ι → ℝ) × (κ → ℝ) × (κ → ℝ) × (ι → ℝ) × (ι → ℝ) :=
  (fderiv ℝ φ x - (∑ j, y j • fderiv ℝ (fun v ↦ c v j) x) -
      (∑ i, (zl i - zu i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i),
   yk + ρk • r - y,
   c x + r,
   fun i ↦ zl i * (x i - ℓ i) - μk,
   fun i ↦ zu i * (u i - x i) - μk)

/-- At `μ_k = 0` with `x ∈ Set.Icc ℓ u` and `0 ≤ z_l, z_u`, vanishing of `nclBarrierResidual`
`\eqref{eq:kktnclipm}` is equivalent to the NCL KKT conditions `IsNCLKKTPoint`
`\eqref{eq:kktncl}`. -/
theorem nclBarrierResidual_zero_eq_zero_iff_isNCLKKTPoint (φ : (ι → ℝ) → ℝ)
    (c : (ι → ℝ) → (κ → ℝ)) (yk : κ → ℝ) (ρk : ℝ) {ℓ u x zl zu : ι → ℝ}
    (hbox : x ∈ Set.Icc ℓ u) (hzl : ∀ i, 0 ≤ zl i) (hzu : ∀ i, 0 ≤ zu i)
    (r y : κ → ℝ) :
    nclBarrierResidual φ c yk ρk 0 ℓ u x r y zl zu = 0 ↔
      IsNCLKKTPoint φ c yk ρk ℓ u x r y zl zu := by
  simp only [nclBarrierResidual, Prod.mk_eq_zero, sub_zero, isNCLKKTPoint_def]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, fun i ↦ ⟨sub_nonneg.mpr (hbox.1 i), hzl i, congr_fun h4 i⟩,
      fun i ↦ ⟨sub_nonneg.mpr (hbox.2 i), hzu i, congr_fun h5 i⟩⟩
  · rintro ⟨h1, h2, h3, hl, hu⟩
    exact ⟨h1, h2, h3, funext fun i ↦ (hl i).2.2, funext fun i ↦ (hu i).2.2⟩

/-- Algorithm 1 (`\label{algo:nclipm}`) barrier parameter update
`μ_{k+1} = min { μ_k ^ τ, μ_fac * μ_k }`. -/
def madnclNextMu (τ μFac μk : ℝ) : ℝ :=
  min (μk ^ τ) (μFac * μk)

/-- Algorithm 1 (`\label{algo:nclipm}`) primal feasibility tolerance update
`η_{k+1} = min { μ_{k+1} ^ 1.1, 0.1 * μ_k }`. -/
def madnclNextEta (μk μNext : ℝ) : ℝ :=
  min (μNext ^ ((11 : ℝ) / 10)) ((1 / 10 : ℝ) * μk)

/-- Algorithm 1 (`\label{algo:nclipm}`) dual/inner tolerance update
`ω_{k+1} = 100 * μ_{k+1} ^ (1 + γ)`. -/
def madnclNextOmega (γ μNext : ℝ) : ℝ :=
  100 * μNext ^ (1 + γ)

/-- Algorithm 1 (`\label{algo:nclipm}`) extrapolation step acceptance criterion
`‖F_k(w_k^+)‖_∞ ≤ θ ‖F_k(w_k)‖_∞ + 10 α_k^{0.2} μ_k`. -/
def madnclExtrapolationAccepted (θ αk μk fCurrNorm fNextNorm : ℝ) : Prop :=
  fNextNorm ≤ θ * fCurrNorm + 10 * αk ^ ((1 : ℝ) / 5) * μk

/-- `madnclNextMu` remains strictly positive whenever `0 < μ_k` and `0 < μ_fac`. -/
theorem madnclNextMu_pos (τ : ℝ) {μFac μk : ℝ} (hFac : 0 < μFac) (hμ : 0 < μk) :
    0 < madnclNextMu τ μFac μk :=
  lt_min (Real.rpow_pos_of_pos hμ τ) (mul_pos hFac hμ)

/-- `madnclNextMu` achieves at least a linear contraction factor `μ_fac`. -/
theorem madnclNextMu_le_linear (τ μFac μk : ℝ) :
    madnclNextMu τ μFac μk ≤ μFac * μk :=
  min_le_right _ _

/-- In the asymptotic regime `0 < μ_k ≤ 1` with `μ_k ^ (τ - 1) ≤ μ_fac`, `madnclNextMu` switches
to the superlinear `μ_k ^ τ` update. -/
theorem madnclNextMu_eq_rpow_of_le {τ μFac μk : ℝ} (hμ : 0 < μk)
    (hpow : μk ^ (τ - 1) ≤ μFac) :
    madnclNextMu τ μFac μk = μk ^ τ := by
  have hle : μk ^ τ ≤ μFac * μk := by
    calc μk ^ τ = μk ^ ((τ - 1) + 1) := by ring_nf
      _ = μk ^ (τ - 1) * μk := Real.rpow_add_one hμ.ne' (τ - 1)
      _ ≤ μFac * μk := mul_le_mul_of_nonneg_right hpow hμ.le
  exact min_eq_left hle

end OuterLoopAndIPM

end NCLOptimalityAndAlgorithm

/-! ### 2. NCO-to-NLP Slack Reformulation (Section 3.1) -/

section NCOToNLP
variable {ιt κE κI : Type*}

/-- Feasible set of the Nonlinear Constrained Optimization (`NCO`) problem with separate equality
constraints `c_E(t) = 0`, ranged inequality constraints `ℓ_s ≤ c_I(t) ≤ u_s`, and variable bounds
`ℓ_t ≤ t ≤ u_t`. -/
def ncoFeasibleSet (cE : (ιt → ℝ) → (κE → ℝ)) (cI : (ιt → ℝ) → (κI → ℝ))
    (ℓt ut : ιt → ℝ) (ℓs us : κI → ℝ) : Set (ιt → ℝ) :=
  {t | t ∈ Set.Icc ℓt ut ∧ cE t = 0 ∧ cI t ∈ Set.Icc ℓs us}

/-- Lifted NLP objective `φ(t, s) = f(t)` on `(ιt ⊕ κI) → ℝ` for the NCO-to-NLP reformulation
(`Section 3.1`). -/
def ncoToNlpObj (f : (ιt → ℝ) → ℝ) (x : (ιt ⊕ κI) → ℝ) : ℝ :=
  f (x ∘ Sum.inl)

/-- Lifted NLP equality constraints `c(t, s) = [c_E(t); c_I(t) - s]` on `(ιt ⊕ κI) → ℝ`
(`Section 3.1`). -/
def ncoToNlpCon (cE : (ιt → ℝ) → (κE → ℝ)) (cI : (ιt → ℝ) → (κI → ℝ))
    (x : (ιt ⊕ κI) → ℝ) : κE ⊕ κI → ℝ :=
  Sum.elim (cE (x ∘ Sum.inl)) (cI (x ∘ Sum.inl) - x ∘ Sum.inr)

/-- NCO feasibility is equivalent to existence of slack variables `s ∈ [ℓ_s, u_s]` solving
`ncoToNlpCon cE cI (Sum.elim t s) = 0`. -/
theorem mem_ncoFeasibleSet_iff_exists_slack (cE : (ιt → ℝ) → (κE → ℝ))
    (cI : (ιt → ℝ) → (κI → ℝ)) (ℓt ut : ιt → ℝ) (ℓs us : κI → ℝ) (t : ιt → ℝ) :
    t ∈ ncoFeasibleSet cE cI ℓt ut ℓs us ↔
      ∃ s : κI → ℝ,
        Sum.elim t s ∈ nlpFeasibleSet (ncoToNlpCon cE cI) (Sum.elim ℓt ℓs) (Sum.elim ut us) := by
  constructor
  · rintro ⟨ht, hcE, hcI⟩
    refine ⟨cI t, ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩⟩
    · rcases i with i | j
      · exact ht.1 i
      · exact hcI.1 j
    · rcases i with i | j
      · exact ht.2 i
      · exact hcI.2 j
    · ext (i | j) <;> simp [ncoToNlpCon, hcE]
  · rintro ⟨s, ⟨hl, hu⟩, hcon⟩
    have hcE : cE t = 0 := funext fun i ↦ by
      have hi := congr_fun hcon (.inl i)
      simpa [ncoToNlpCon] using hi
    have hs : s = cI t := (sub_eq_zero.mp (funext fun j ↦ by
      have hj := congr_fun hcon (.inr j)
      simpa [ncoToNlpCon] using hj)).symm
    exact ⟨⟨fun i ↦ hl (.inl i), fun i ↦ hu (.inl i)⟩, hcE,
      ⟨fun j ↦ hs ▸ hl (.inr j), fun j ↦ hs ▸ hu (.inr j)⟩⟩

/-- Global minimizer equivalence between NCO and its slack-lifted NLP reformulation. -/
theorem isMinOn_nco_iff_nlp (f : (ιt → ℝ) → ℝ) (cE : (ιt → ℝ) → (κE → ℝ))
    (cI : (ιt → ℝ) → (κI → ℝ)) (ℓt ut : ιt → ℝ) (ℓs us : κI → ℝ) {t : ιt → ℝ} :
    IsMinOn f (ncoFeasibleSet cE cI ℓt ut ℓs us) t ↔
      IsMinOn (ncoToNlpObj f)
        (nlpFeasibleSet (ncoToNlpCon cE cI) (Sum.elim ℓt ℓs) (Sum.elim ut us))
        (Sum.elim t (cI t)) := by
  constructor
  · intro hmin x hx
    have hx_eq : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
      ext (i | j) <;> rfl
    have ht' : (x ∘ Sum.inl) ∈ ncoFeasibleSet cE cI ℓt ut ℓs us :=
      (mem_ncoFeasibleSet_iff_exists_slack cE cI ℓt ut ℓs us (x ∘ Sum.inl)).mpr
        ⟨x ∘ Sum.inr, hx_eq.symm ▸ hx⟩
    exact hmin ht'
  · intro hmin t' ht'
    obtain ⟨s', hs'⟩ := (mem_ncoFeasibleSet_iff_exists_slack cE cI ℓt ut ℓs us t').mp ht'
    exact hmin hs'

/-- Local minimizer equivalence between NCO and its slack-lifted NLP reformulation when `cI` is
continuous at `t`. -/
theorem isLocalMinOn_nco_iff_nlp (f : (ιt → ℝ) → ℝ) (cE : (ιt → ℝ) → (κE → ℝ))
    {cI : (ιt → ℝ) → (κI → ℝ)} (ℓt ut : ιt → ℝ) (ℓs us : κI → ℝ) {t : ιt → ℝ}
    (hcI : ContinuousAt cI t) :
    IsLocalMinOn f (ncoFeasibleSet cE cI ℓt ut ℓs us) t ↔
      IsLocalMinOn (ncoToNlpObj f)
        (nlpFeasibleSet (ncoToNlpCon cE cI) (Sum.elim ℓt ℓs) (Sum.elim ut us))
        (Sum.elim t (cI t)) := by
  constructor
  · intro hloc
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hloc ⊢
    have hcont : ContinuousAt (fun x : (ιt ⊕ κI) → ℝ ↦ x ∘ Sum.inl) (Sum.elim t (cI t)) :=
      (continuous_pi fun i : ιt ↦ continuous_apply (Sum.inl i)).continuousAt
    have hpull := hcont.tendsto.eventually hloc
    filter_upwards [hpull] with x hx hx_feas
    have hx_eq : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
      ext (i | j) <;> rfl
    have ht' : (x ∘ Sum.inl) ∈ ncoFeasibleSet cE cI ℓt ut ℓs us :=
      (mem_ncoFeasibleSet_iff_exists_slack cE cI ℓt ut ℓs us (x ∘ Sum.inl)).mpr
        ⟨x ∘ Sum.inr, hx_eq.symm ▸ hx_feas⟩
    exact hx ht'
  · intro hloc
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hloc ⊢
    have hcont : ContinuousAt (fun t' : ιt → ℝ ↦ Sum.elim t' (cI t')) t := by
      refine continuousAt_pi.mpr fun idx ↦ ?_
      rcases idx with i | j
      · exact (continuous_apply i).continuousAt
      · exact (continuous_apply j).continuousAt.comp hcI
    have hpull := hcont.tendsto.eventually hloc
    filter_upwards [hpull] with t' ht' ht'_feas
    obtain ⟨s', hs'⟩ := (mem_ncoFeasibleSet_iff_exists_slack cE cI ℓt ut ℓs us t').mp ht'_feas
    have hs_eq : s' = cI t' := (sub_eq_zero.mp (funext fun j ↦ by
      simpa [ncoToNlpCon] using congr_fun hs'.2 (.inr j))).symm
    exact ht' (hs_eq ▸ hs')

end NCOToNLP

/-! ### 3. KKT Linear System Reductions, Block `LDL^T`, and Proposition 3.1 -/

section KKTLinearSystems

section K3ToK2Unreg
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Diagonal barrier Hessian contribution `Σ = (X - L)^{-1} Z_l + (U - X)^{-1} Z_u`. -/
def sigmaDiag (x ℓ u zl zu : ι → ℝ) : ι → ℝ :=
  fun i ↦ zl i / (x i - ℓ i) + zu i / (u i - x i)

/-- Five-block unsymmetric Newton linear system `(K₃)` (`\eqref{eq:K3}`). -/
def k3SystemSol (H : Matrix ι ι ℝ) (J : Matrix κ ι ℝ) (ρk : ℝ)
    (x ℓ u zl zu : ι → ℝ) (μk : ℝ)
    (rhsX : ι → ℝ) (rhsR rhsC : κ → ℝ)
    (Δx : ι → ℝ) (Δr Δy : κ → ℝ) (Δzl Δzu : ι → ℝ) : Prop :=
  (H *ᵥ Δx - Jᵀ *ᵥ Δy - Δzl + Δzu = -rhsX) ∧
  (ρk • Δr - Δy = -rhsR) ∧
  (J *ᵥ Δx + Δr = -rhsC) ∧
  (∀ i, zl i * Δx i + (x i - ℓ i) * Δzl i = -(zl i * (x i - ℓ i) - μk)) ∧
  (∀ i, -zu i * Δx i + (u i - x i) * Δzu i = -(zu i * (u i - x i) - μk))

/-- **Elimination of bound multipliers (`\eqref{eq:K3}` ↔ `\eqref{eq:K2unreg}`)**: for strictly
interior `x` (`x_i - ℓ_i ≠ 0`, `u_i - x_i ≠ 0`), `(Δx, Δr, Δy, Δz_l, Δz_u)` solves `(K₃)`
(`\eqref{eq:K3}`) if and only if `(Δx, Δr, -Δy)` solves the symmetrized `3 × 3` system
`\eqref{eq:K2unreg}` with `Ĥ = H + diag(Σ)` and `Δz_l, Δz_u` are given by
`\eqref{eq:K3_blocks}`. -/
theorem k3SystemSol_iff_k2unreg (H : Matrix ι ι ℝ) (J : Matrix κ ι ℝ) (ρk : ℝ)
    {x ℓ u : ι → ℝ} (hxl : ∀ i, x i - ℓ i ≠ 0) (hux : ∀ i, u i - x i ≠ 0)
    (zl zu : ι → ℝ) (μk : ℝ) (rhsX : ι → ℝ) (rhsR rhsC : κ → ℝ)
    (Δx : ι → ℝ) (Δr Δy : κ → ℝ) (Δzl Δzu : ι → ℝ) :
    k3SystemSol H J ρk x ℓ u zl zu μk rhsX rhsR rhsC Δx Δr Δy Δzl Δzu ↔
      (k2Matrix (H + diagonal (sigmaDiag x ℓ u zl zu)) J 0 ρk *ᵥ vec3 Δx Δr (-Δy) =
        vec3 (-(rhsX + fun i ↦ (zl i * (x i - ℓ i) - μk) / (x i - ℓ i) -
            (zu i * (u i - x i) - μk) / (u i - x i)))
          (-rhsR) (-rhsC)) ∧
      (Δzl = fun i ↦ -((zl i * Δx i - μk) / (x i - ℓ i)) - zl i) ∧
      (Δzu = fun i ↦ ((zu i * Δx i + μk) / (u i - x i)) - zu i) := by
  have hzl_iff :
      (∀ i, zl i * Δx i + (x i - ℓ i) * Δzl i = -(zl i * (x i - ℓ i) - μk)) ↔
      (Δzl = fun i ↦ -((zl i * Δx i - μk) / (x i - ℓ i)) - zl i) := by
    refine ⟨fun h ↦ funext fun i ↦ ?_, fun h i ↦ ?_⟩
    · have hi := h i
      have hli := hxl i
      field_simp [hli]
      linarith
    · rw [h]
      have hli := hxl i
      dsimp only
      field_simp [hli]
      ring
  have hzu_iff :
      (∀ i, -zu i * Δx i + (u i - x i) * Δzu i = -(zu i * (u i - x i) - μk)) ↔
      (Δzu = fun i ↦ ((zu i * Δx i + μk) / (u i - x i)) - zu i) := by
    refine ⟨fun h ↦ funext fun i ↦ ?_, fun h i ↦ ?_⟩
    · have hi := h i
      have hui := hux i
      field_simp [hui]
      linarith
    · rw [h]
      have hui := hux i
      dsimp only
      field_simp [hui]
      ring
  rw [k3SystemSol, hzl_iff, hzu_iff]
  constructor
  · rintro ⟨h1, h2, h3, rfl, rfl⟩
    refine ⟨?_, rfl, rfl⟩
    ext ((i | k) | k)
    · have h1i := congr_fun h1 i
      have hli := hxl i
      have hui := hux i
      simp only [k2Matrix_def, fromBlocks3_def, fromBlocks_mulVec, Matrix.fromRows_mulVec,
        vec3_def, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl, add_mulVec,
        mulVec_diagonal, sigmaDiag, mulVec_neg, zero_smul, zero_mulVec, zero_add,
        Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at h1i ⊢
      field_simp [hli, hui] at h1i ⊢
      linarith
    · have h2k := congr_fun h2 k
      simpa [k2Matrix_def, fromBlocks3_def, fromBlocks_mulVec, Matrix.fromRows_mulVec,
        vec3_def, Sum.elim_comp_inl, Sum.elim_comp_inr, smul_mulVec, Matrix.one_mulVec,
        zero_mulVec, neg_mulVec, sub_eq_add_neg] using h2k
    · have h3k := congr_fun h3 k
      simpa [k2Matrix_def, fromBlocks3_def, fromBlocks_mulVec, Matrix.fromCols_mulVec,
        vec3_def, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, Matrix.one_mulVec] using h3k
  · rintro ⟨hk2, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, rfl, rfl⟩
    · ext i
      have hk2i := congr_fun hk2 (.inl (.inl i))
      have hli := hxl i
      have hui := hux i
      simp only [k2Matrix_def, fromBlocks3_def, fromBlocks_mulVec, Matrix.fromRows_mulVec,
        vec3_def, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl, add_mulVec,
        mulVec_diagonal, sigmaDiag, mulVec_neg, zero_smul, zero_mulVec, zero_add,
        Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hk2i ⊢
      field_simp [hli, hui] at hk2i ⊢
      linarith
    · ext k
      have hk2k := congr_fun hk2 (.inl (.inr k))
      simpa [k2Matrix_def, fromBlocks3_def, fromBlocks_mulVec, Matrix.fromRows_mulVec,
        vec3_def, Sum.elim_comp_inl, Sum.elim_comp_inr, smul_mulVec, Matrix.one_mulVec,
        zero_mulVec, neg_mulVec, sub_eq_add_neg] using hk2k
    · ext k
      have hk2k := congr_fun hk2 (.inr k)
      simpa [k2Matrix_def, fromBlocks3_def, fromBlocks_mulVec, Matrix.fromCols_mulVec,
        vec3_def, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, Matrix.one_mulVec] using hk2k

end K3ToK2Unreg

section BlockLDLT
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Block permutation matrix `P = [[0, 0, I], [I, 0, 0], [0, I, 0]]` used in `\eqref{eq:ldlk2}`. -/
def k2PermMatrix : Matrix ((ι ⊕ κ) ⊕ κ) ((κ ⊕ κ) ⊕ ι) ℝ :=
  fromBlocks3 0 0 1 1 0 0 0 1 0

private theorem fromBlocks_mul_fromRows_helper {α β γ δ ε : Type*}
    [Fintype γ] [Fintype δ]
    (A : Matrix α γ ℝ) (B : Matrix α δ ℝ) (C : Matrix β γ ℝ) (D : Matrix β δ ℝ)
    (E : Matrix γ ε ℝ) (F : Matrix δ ε ℝ) :
    fromBlocks A B C D * fromRows E F = fromRows (A * E + B * F) (C * E + D * F) := by
  ext (i | j) k <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

private theorem fromCols_mul_fromBlocks_helper {α β γ δ ε : Type*}
    [Fintype β] [Fintype γ]
    (A : Matrix α β ℝ) (B : Matrix α γ ℝ)
    (C : Matrix β δ ℝ) (D : Matrix β ε ℝ) (E : Matrix γ δ ℝ) (F : Matrix γ ε ℝ) :
    fromCols A B * fromBlocks C D E F = fromCols (A * C + B * E) (A * D + B * F) := by
  ext i (j | k) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- **Block `LDL^T` decomposition of `K₂` (`\eqref{eq:ldlk2}`)**: for `ρHat ≠ 0` and
`θ = ρHat⁻¹`, `Pᵀ * K₂ * P = L * diag(ρHat I, -θ I, K₁) * Lᵀ`. -/
theorem k2Matrix_perm_eq_ldlt (Hhat : Matrix ι ι ℝ) (J : Matrix κ ι ℝ) (δ : ℝ)
    {ρHat : ℝ} (hρ : ρHat ≠ 0) :
    let θ := ρHat⁻¹
    let L : Matrix ((κ ⊕ κ) ⊕ ι) ((κ ⊕ κ) ⊕ ι) ℝ :=
      fromBlocks3 1 0 0 (θ • 1) 1 0 0 (-(ρHat • Jᵀ)) 1
    let D : Matrix ((κ ⊕ κ) ⊕ ι) ((κ ⊕ κ) ⊕ ι) ℝ :=
      fromBlocks3 (ρHat • 1) 0 0 0 (-(θ • 1)) 0 0 0 (k1Matrix Hhat J δ ρHat)
    (k2PermMatrix (ι := ι) (κ := κ))ᵀ * k2Matrix Hhat J δ ρHat *
        (k2PermMatrix (ι := ι) (κ := κ)) =
      L * D * Lᵀ := by
  dsimp only
  set A : Matrix ι ι ℝ := Hhat + δ • 1
  set θ : ℝ := ρHat⁻¹
  have hθρ : θ * ρHat = 1 := inv_mul_cancel₀ hρ
  have hρθ : ρHat * θ = 1 := mul_inv_cancel₀ hρ
  have hPt : (k2PermMatrix (ι := ι) (κ := κ))ᵀ =
      fromBlocks (fromBlocks 0 1 0 0) (fromRows 0 1) (fromCols 1 0) 0 := by
    ext ((a | b) | i) ((c | d) | j) <;>
      simp [k2PermMatrix, fromBlocks3_def, Matrix.one_apply, eq_comm]
  have hk2 : k2Matrix Hhat J δ ρHat =
      fromBlocks (fromBlocks A 0 0 (ρHat • 1)) (fromRows Jᵀ 1) (fromCols J 1) 0 := by
    simp only [k2Matrix_def, fromBlocks3_def, A]
  have hP : k2PermMatrix (ι := ι) (κ := κ) =
      fromBlocks (fromBlocks 0 0 1 0) (fromRows 1 0) (fromCols 0 1) 0 := by
    simp only [k2PermMatrix, fromBlocks3_def]
  have hPtK2 : (k2PermMatrix (ι := ι) (κ := κ))ᵀ * k2Matrix Hhat J δ ρHat =
      fromBlocks (fromBlocks 0 (ρHat • 1) J 1) (fromRows 1 0) (fromCols A 0) Jᵀ := by
    rw [hPt, hk2, fromBlocks_multiply, fromBlocks_multiply, fromRows_mul_fromCols,
      fromBlocks_mul_fromRows_helper, fromCols_mul_fromBlocks_helper, fromCols_mul_fromRows]
    congr 1
    · ext (a | b) (i | k) <;> simp
    · simp only [Matrix.zero_mul, Matrix.one_mul, Matrix.mul_zero, add_zero, zero_add]
    · simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    · simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  have hLHS : (k2PermMatrix (ι := ι) (κ := κ))ᵀ * k2Matrix Hhat J δ ρHat *
      (k2PermMatrix (ι := ι) (κ := κ)) =
      fromBlocks (fromBlocks (ρHat • 1) 1 1 0) (fromRows 0 J) (fromCols 0 Jᵀ) A := by
    rw [hPtK2, hP, fromBlocks_multiply, fromBlocks_multiply, fromRows_mul_fromCols,
      fromBlocks_mul_fromRows_helper, fromCols_mul_fromBlocks_helper, fromCols_mul_fromRows]
    congr 1
    · simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add, fromBlocks_add]
    · simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
    · ext i (j | k) <;> simp [fromCols, Matrix.mul_apply, Matrix.one_apply]
    · simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
  set L3 : Matrix ((κ ⊕ κ) ⊕ ι) ((κ ⊕ κ) ⊕ ι) ℝ :=
    fromBlocks3 (1 : Matrix κ κ ℝ) 0 0 (θ • (1 : Matrix κ κ ℝ))
      (1 : Matrix κ κ ℝ) 0 0 (-(ρHat • Jᵀ)) (1 : Matrix ι ι ℝ)
  set D3 : Matrix ((κ ⊕ κ) ⊕ ι) ((κ ⊕ κ) ⊕ ι) ℝ :=
    fromBlocks3 (ρHat • (1 : Matrix κ κ ℝ)) 0 0 0
      (-(θ • (1 : Matrix κ κ ℝ))) 0 0 0 (k1Matrix Hhat J δ ρHat)
  have hRHS : L3 * D3 * L3ᵀ =
      fromBlocks
        (fromBlocks (ρHat • (1 : Matrix κ κ ℝ)) (1 : Matrix κ κ ℝ) (1 : Matrix κ κ ℝ) 0)
        (fromRows 0 J) (fromCols 0 Jᵀ) A := by
    ext ((a | b) | i) ((c | d) | j)
    · simp [L3, D3, fromBlocks, fromRows, fromCols, Matrix.mul_apply, Matrix.one_apply]
    · by_cases had : a = d
      · subst had
        suffices h : ρHat * θ = 1 by
          simpa [L3, D3, fromBlocks, fromRows, fromCols, Matrix.mul_apply, Matrix.one_apply]
        exact hρθ
      · simp [L3, D3, fromBlocks, fromRows, fromCols, Matrix.mul_apply, Matrix.one_apply, had]
    · simp [L3, D3, fromBlocks, fromRows, fromCols, Matrix.mul_apply, Matrix.one_apply]; rfl
    · by_cases hbc : b = c
      · subst hbc
        suffices h : θ * ρHat = 1 by
          simpa [L3, D3, fromBlocks, fromRows, fromCols, Matrix.mul_apply, Matrix.one_apply]
        exact hθρ
      · simp [L3, D3, fromBlocks, fromRows, fromCols, Matrix.mul_apply, Matrix.one_apply, hbc]
    · by_cases hbd : b = d
      · subst hbd
        suffices h : θ * ρHat * θ + -θ = 0 by
          simpa [L3, D3, fromBlocks, fromRows, fromCols, Matrix.mul_apply, Matrix.one_apply]
        calc θ * ρHat * θ + -θ = 1 * θ + -θ := by rw [hθρ]
          _ = 0 := by ring
      · simp [L3, D3, fromBlocks, fromRows, fromCols, Matrix.mul_apply, Matrix.one_apply, hbd]
    · suffices h : θ * (ρHat * J b j) = ((0 : Matrix κ ι ℝ) ⊕ᵥ J) (Sum.inr b) j by
        simpa [L3, D3, fromBlocks, fromRows, fromCols, Matrix.mul_apply, Matrix.one_apply]
      rw [← mul_assoc, hθρ, one_mul]; rfl
    · simp [L3, D3, fromBlocks, fromRows, fromCols, Matrix.mul_apply, Matrix.one_apply]
    · suffices h : ρHat * J d i * θ = J d i by
        simpa [L3, D3, fromBlocks, fromRows, fromCols, Matrix.mul_apply, Matrix.one_apply]
      rw [mul_right_comm, hρθ, one_mul]
    · suffices h :
          -∑ x : κ, ρHat * J x i * θ * (ρHat * J x j) +
            ((Hhat i j + if i = j then δ else 0) + ∑ x : κ, ρHat * (J x i * J x j)) =
          Hhat i j + if i = j then δ else 0 by
        simpa [L3, D3, fromBlocks, fromRows, fromCols, Matrix.mul_apply, Matrix.one_apply,
          k1Matrix_def, A, Finset.mul_sum]
      have hsum : ∑ x : κ, ρHat * J x i * θ * (ρHat * J x j) =
          ∑ x : κ, ρHat * (J x i * J x j) :=
        Finset.sum_congr rfl fun x _ ↦ by
          calc ρHat * J x i * θ * (ρHat * J x j)
              = (ρHat * θ) * (ρHat * (J x i * J x j)) := by ring
            _ = ρHat * (J x i * J x j) := by rw [hρθ, one_mul]
      linarith
  change _ = L3 * D3 * L3ᵀ
  rw [hLHS, hRHS]

/-- Backward-identity block permutation `W = [[0, I], [I, 0]]` used in `\eqref{eq:ldlk2r}`. -/
def k2rSwapMatrix : Matrix (κ ⊕ ι) (ι ⊕ κ) ℝ :=
  fromBlocks 0 1 1 0

/-- **Block `LDL^T` decomposition of `K₂ᵣ` (`\eqref{eq:ldlk2r}`)**: for `ρHat ≠ 0` and
`θ = ρHat⁻¹`, `W * K₂ᵣ * Wᵀ = L * diag(-θ I, K₁) * Lᵀ`. -/
theorem k2rMatrix_swap_eq_ldlt (Hhat : Matrix ι ι ℝ) (J : Matrix κ ι ℝ) (δ : ℝ)
    {ρHat : ℝ} (hρ : ρHat ≠ 0) :
    let θ := ρHat⁻¹
    let L : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ := fromBlocks 1 0 (-(ρHat • Jᵀ)) 1
    let D : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ := fromBlocks (-(θ • 1)) 0 0 (k1Matrix Hhat J δ ρHat)
    (k2rSwapMatrix (ι := ι) (κ := κ)) * k2rMatrix Hhat J δ ρHat⁻¹ *
        (k2rSwapMatrix (ι := ι) (κ := κ))ᵀ =
      L * D * Lᵀ := by
  dsimp only
  set A : Matrix ι ι ℝ := Hhat + δ • 1
  set θ : ℝ := ρHat⁻¹
  have hθρ : θ * ρHat = 1 := inv_mul_cancel₀ hρ
  have hρθ : ρHat * θ = 1 := mul_inv_cancel₀ hρ
  have hW : (k2rSwapMatrix (ι := ι) (κ := κ)) =
      fromBlocks (0 : Matrix κ ι ℝ) (1 : Matrix κ κ ℝ) (1 : Matrix ι ι ℝ) (0 : Matrix ι κ ℝ) := rfl
  have hWt : (k2rSwapMatrix (ι := ι) (κ := κ))ᵀ =
      fromBlocks (0 : Matrix ι κ ℝ) (1 : Matrix ι ι ℝ) (1 : Matrix κ κ ℝ) (0 : Matrix κ ι ℝ) := by
    ext (i | a) (b | j) <;> simp [k2rSwapMatrix, Matrix.one_apply, eq_comm]
  have hk2r : k2rMatrix Hhat J δ θ = fromBlocks A Jᵀ J (-(θ • (1 : Matrix κ κ ℝ))) := by
    simp only [k2rMatrix_def, stabilizedSaddleMatrix_def, A]
  have hLHS : (k2rSwapMatrix (ι := ι) (κ := κ)) * k2rMatrix Hhat J δ θ *
      (k2rSwapMatrix (ι := ι) (κ := κ))ᵀ =
      fromBlocks (-(θ • (1 : Matrix κ κ ℝ))) J Jᵀ A := by
    rw [hWt, hW, hk2r]
    ext (a | i) (b | j) <;> simp [Matrix.mul_apply, Matrix.one_apply]
  have hLt : (fromBlocks (1 : Matrix κ κ ℝ) 0 (-(ρHat • Jᵀ)) (1 : Matrix ι ι ℝ))ᵀ =
      fromBlocks 1 (-(ρHat • J)) 0 1 := by
    simp only [fromBlocks_transpose, transpose_one, transpose_zero, transpose_smul,
      transpose_neg, transpose_transpose]
  have hRHS : fromBlocks (1 : Matrix κ κ ℝ) 0 (-(ρHat • Jᵀ)) (1 : Matrix ι ι ℝ) *
      fromBlocks (-(θ • (1 : Matrix κ κ ℝ))) 0 0 (k1Matrix Hhat J δ ρHat) *
      (fromBlocks (1 : Matrix κ κ ℝ) 0 (-(ρHat • Jᵀ)) (1 : Matrix ι ι ℝ))ᵀ =
      fromBlocks (-(θ • (1 : Matrix κ κ ℝ))) J Jᵀ A := by
    rw [hLt, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
    have h_l21 : -(ρHat • Jᵀ) * -(θ • (1 : Matrix κ κ ℝ)) = Jᵀ := by
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, smul_smul, hρθ, one_smul]
    refine ⟨by simp, ?_, by simp [h_l21], ?_⟩
    · simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hρθ]
    · simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one, h_l21,
        Matrix.mul_neg, Matrix.mul_smul, k1Matrix_def, A]
      abel
  rw [hLHS, hRHS]

end BlockLDLT

section K2ToK2rToK1
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Reduction from `(K₂)` (`\eqref{eq:K2}`) to stabilized `(K₂ᵣ)` (`\eqref{eq:K2r}`)**:
for `ρHat ≠ 0` and `θ = ρHat⁻¹`, `(Δx, Δr, -Δy)` solves `(K₂)` if and only if `(Δx, -Δy)` solves
`(K₂ᵣ)` and `Δr = θ • (Δy - y_k + y) - r` (`\eqref{eq:K2-elimination}`). -/
theorem k2System_iff_k2rSystem (Hhat : Matrix ι ι ℝ) (J : Matrix κ ι ℝ) (δ : ℝ)
    {ρHat : ℝ} (hρ : ρHat ≠ 0) (yk r y c : κ → ℝ) (rx : ι → ℝ)
    (Δx : ι → ℝ) (Δr Δy : κ → ℝ) :
    (k2Matrix Hhat J δ ρHat *ᵥ vec3 Δx Δr (-Δy) =
      vec3 (-rx) (-(yk + ρHat • r - y)) (-(c + r))) ↔
    (k2rMatrix Hhat J δ ρHat⁻¹ *ᵥ Sum.elim Δx (-Δy) =
      Sum.elim (-rx) (-(c - ρHat⁻¹ • (yk - y)))) ∧
    (Δr = ρHat⁻¹ • (Δy - yk + y) - r) := by
  have hr_iff :
      (ρHat • Δr + (-Δy) = -(yk + ρHat • r - y)) ↔
      (Δr = ρHat⁻¹ • (Δy - yk + y) - r) := by
    refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ funext fun k ↦ ?_⟩
    · have hk := congr_fun h k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.sub_apply] at hk ⊢
      field_simp [hρ]
      linarith
    · rw [h]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.sub_apply]
      field_simp [hρ]
      ring
  constructor
  · intro hk2
    have h1 : (Hhat + δ • 1) *ᵥ Δx + Jᵀ *ᵥ (-Δy) = -rx := by
      ext i
      have hk2i := congr_fun hk2 (Sum.inl (Sum.inl i))
      simpa [k2Matrix_def, fromBlocks3_def, fromBlocks_mulVec, Matrix.fromRows_mulVec,
        vec3_def, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec] using hk2i
    have h2 : ρHat • Δr + (-Δy) = -(yk + ρHat • r - y) := by
      ext k
      have hk2k := congr_fun hk2 (Sum.inl (Sum.inr k))
      simpa [k2Matrix_def, fromBlocks3_def, fromBlocks_mulVec, Matrix.fromRows_mulVec,
        vec3_def, Sum.elim_comp_inl, Sum.elim_comp_inr, smul_mulVec, Matrix.one_mulVec,
        zero_mulVec, neg_mulVec, sub_eq_add_neg] using hk2k
    have h3 : J *ᵥ Δx + Δr = -(c + r) := by
      ext k
      have hk2k := congr_fun hk2 (Sum.inr k)
      simpa [k2Matrix_def, fromBlocks3_def, fromBlocks_mulVec, Matrix.fromCols_mulVec,
        vec3_def, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec, zero_mulVec] using hk2k
    obtain rfl := hr_iff.mp h2
    refine ⟨?_, rfl⟩
    ext (i | k)
    · simpa [k2rMatrix_def, stabilizedSaddleMatrix_def, fromBlocks_mulVec] using congr_fun h1 i
    · have h3k := congr_fun h3 k
      simp only [k2rMatrix_def, stabilizedSaddleMatrix_def, fromBlocks_mulVec, Sum.elim_inr,
        Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec, smul_mulVec, Matrix.one_mulVec,
        Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h3k ⊢
      linarith
  · rintro ⟨hk2r, rfl⟩
    have h1 : (Hhat + δ • 1) *ᵥ Δx + Jᵀ *ᵥ (-Δy) = -rx := by
      ext i
      have hk2ri := congr_fun hk2r (Sum.inl i)
      simpa [k2rMatrix_def, stabilizedSaddleMatrix_def, fromBlocks_mulVec] using hk2ri
    have h3 : J *ᵥ Δx - (ρHat⁻¹ • 1) *ᵥ (-Δy) = -(c - ρHat⁻¹ • (yk - y)) := by
      ext k
      have hk2rk := congr_fun hk2r (Sum.inr k)
      simpa [k2rMatrix_def, stabilizedSaddleMatrix_def, fromBlocks_mulVec, neg_mulVec,
        sub_eq_add_neg] using hk2rk
    have h2 := hr_iff.mpr rfl
    ext ((i | k) | k)
    · simpa [k2Matrix_def, fromBlocks3_def, fromBlocks_mulVec, Matrix.fromRows_mulVec,
        vec3_def, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec] using congr_fun h1 i
    · simpa [k2Matrix_def, fromBlocks3_def, fromBlocks_mulVec, Matrix.fromRows_mulVec,
        vec3_def, Sum.elim_comp_inl, Sum.elim_comp_inr, smul_mulVec, Matrix.one_mulVec,
        zero_mulVec, neg_mulVec] using congr_fun h2 k
    · have h3k := congr_fun h3 k
      have hgoal : (k2Matrix Hhat J δ ρHat *ᵥ vec3 Δx (ρHat⁻¹ • (Δy - yk + y) - r) (-Δy)) (.inr k) =
          (J *ᵥ Δx) k + (ρHat⁻¹ * (Δy k - yk k + y k) - r k) := by
        simp [k2Matrix_def, fromBlocks3_def, fromBlocks_mulVec, Matrix.fromCols_mulVec,
          vec3_def, Matrix.one_mulVec]
        ring
      have hrhs : (vec3 (-rx) (-(yk + ρHat • r - y)) (-(c + r))) (.inr k) = -(c k + r k) := by
        simp
      simp only [smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.neg_apply] at h3k
      rw [hgoal, hrhs]
      linarith

/-- **Reduction from stabilized `(K₂ᵣ)` (`\eqref{eq:K2r}`) to condensed `(K₁)` (`\eqref{eq:K1}`)**:
for `ρHat ≠ 0` and `θ = ρHat⁻¹`, `(Δx, -Δy)` solves `(K₂ᵣ)` with top residual `-rx` if and only
if `Δx` solves `(K₁)` with right-hand side `Jᵀ *ᵥ (y_k - y - ρHat • c) - rx` and
`Δy = -ρHat • (J *ᵥ Δx + c) + y_k - y` (`\eqref{eq:K1-elimination}`). -/
theorem k2rSystem_iff_k1System (Hhat : Matrix ι ι ℝ) (J : Matrix κ ι ℝ) (δ : ℝ)
    {ρHat : ℝ} (hρ : ρHat ≠ 0) (yk y c : κ → ℝ) (rx : ι → ℝ)
    (Δx : ι → ℝ) (Δy : κ → ℝ) :
    (k2rMatrix Hhat J δ ρHat⁻¹ *ᵥ Sum.elim Δx (-Δy) =
      Sum.elim (-rx) (-(c - ρHat⁻¹ • (yk - y)))) ↔
    (k1Matrix Hhat J δ ρHat *ᵥ Δx = Jᵀ *ᵥ (yk - y - ρHat • c) - rx) ∧
    (Δy = -(ρHat • (J *ᵥ Δx + c)) + yk - y) := by
  have hy_iff :
      (J *ᵥ Δx - (ρHat⁻¹ • (1 : Matrix κ κ ℝ)) *ᵥ (-Δy) = -(c - ρHat⁻¹ • (yk - y))) ↔
      (Δy = -(ρHat • (J *ᵥ Δx + c)) + yk - y) := by
    refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ funext fun k ↦ ?_⟩
    · have hk := congr_fun h k
      simp only [smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.neg_apply, Pi.add_apply] at hk ⊢
      field_simp [hρ] at hk ⊢
      linarith
    · rw [h]
      simp only [smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.neg_apply, Pi.add_apply]
      field_simp [hρ]
      ring
  constructor
  · intro hk2r
    have h1 : (Hhat + δ • 1) *ᵥ Δx + Jᵀ *ᵥ (-Δy) = -rx := by
      ext i
      have hk2ri := congr_fun hk2r (Sum.inl i)
      simpa [k2rMatrix_def, stabilizedSaddleMatrix_def, fromBlocks_mulVec] using hk2ri
    have h2 : J *ᵥ Δx - (ρHat⁻¹ • (1 : Matrix κ κ ℝ)) *ᵥ (-Δy) = -(c - ρHat⁻¹ • (yk - y)) := by
      ext k
      have hk2rk := congr_fun hk2r (Sum.inr k)
      simpa [k2rMatrix_def, stabilizedSaddleMatrix_def, fromBlocks_mulVec, neg_mulVec,
        sub_eq_add_neg] using hk2rk
    obtain rfl := hy_iff.mp h2
    refine ⟨?_, rfl⟩
    have harg : -(-(ρHat • (J *ᵥ Δx + c)) + yk - y) =
        ρHat • (J *ᵥ Δx) - (yk - y - ρHat • c) := by
      ext k; simp; ring
    rw [harg, mulVec_sub, mulVec_smul] at h1
    ext i
    have h1i := congr_fun h1 i
    simp only [k1Matrix_def, add_mulVec, smul_mulVec, mulVec_mulVec, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at h1i ⊢
    linarith
  · rintro ⟨hk1, rfl⟩
    have h2 := hy_iff.mpr rfl
    ext (i | k)
    · have hk1i := congr_fun hk1 i
      have harg : -(-(ρHat • (J *ᵥ Δx + c)) + yk - y) =
          ρHat • (J *ᵥ Δx) - (yk - y - ρHat • c) := by
        ext j; simp; ring
      have hvec : Jᵀ *ᵥ (-(-(ρHat • (J *ᵥ Δx + c)) + yk - y)) =
          ρHat • ((Jᵀ * J) *ᵥ Δx) - Jᵀ *ᵥ (yk - y - ρHat • c) := by
        rw [harg, mulVec_sub, mulVec_smul, ← mulVec_mulVec]
      simp only [k2rMatrix_def, stabilizedSaddleMatrix_def, fromBlocks_mulVec, Sum.elim_inl,
        Sum.elim_comp_inl, Sum.elim_comp_inr, hvec, k1Matrix_def, add_mulVec, smul_mulVec,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hk1i ⊢
      linarith
    · have h2k := congr_fun h2 k
      simpa [k2rMatrix_def, stabilizedSaddleMatrix_def, fromBlocks_mulVec, neg_mulVec,
        sub_eq_add_neg] using h2k

/-- **Verbatim `(K₁)` right-hand side (`\eqref{eq:K1}`)**: when `rx = rx₀ - Jᵀ *ᵥ y` is the
Lagrangian gradient residual from `\eqref{eq:K2r}`, `Jᵀ *ᵥ (y_k - y - ρHat • c) - rx` simplifies
identically to `Jᵀ *ᵥ (y_k - ρHat • c) - rx₀`. -/
theorem k2rSystem_iff_k1System_of_grad (Hhat : Matrix ι ι ℝ) (J : Matrix κ ι ℝ) (δ : ℝ)
    {ρHat : ℝ} (hρ : ρHat ≠ 0) (yk y c : κ → ℝ) (rx₀ : ι → ℝ)
    (Δx : ι → ℝ) (Δy : κ → ℝ) :
    (k2rMatrix Hhat J δ ρHat⁻¹ *ᵥ Sum.elim Δx (-Δy) =
      Sum.elim (-(rx₀ - Jᵀ *ᵥ y)) (-(c - ρHat⁻¹ • (yk - y)))) ↔
    (k1Matrix Hhat J δ ρHat *ᵥ Δx = Jᵀ *ᵥ (yk - ρHat • c) - rx₀) ∧
    (Δy = -(ρHat • (J *ᵥ Δx + c)) + yk - y) := by
  rw [k2rSystem_iff_k1System Hhat J δ hρ yk y c (rx₀ - Jᵀ *ᵥ y) Δx Δy]
  have hrhs : Jᵀ *ᵥ (yk - y - ρHat • c) - (rx₀ - Jᵀ *ᵥ y) = Jᵀ *ᵥ (yk - ρHat • c) - rx₀ := by
    have hsplit : yk - y - ρHat • c = (yk - ρHat • c) - y := sub_right_comm yk y (ρHat • c)
    rw [hsplit, mulVec_sub]
    abel
  rw [hrhs]

end K2ToK2rToK1

section Proposition31AndAsymptotics
variable {ιt κE κI : Type*} [Fintype ιt] [DecidableEq ιt]
  [Fintype κE] [Fintype κI] [DecidableEq κI]

/-- **Proposition 3.1 (`\eqref{eq:K1'}` ↔ `\eqref{eq:K1s}`, repaired RHS)**:
when `∀ j, σ_s j + ρHat ≠ 0`, `(Δt, Δs)` solves the block NCO condensed system `\eqref{eq:K1'}`
if and only if `Δt` solves the reduced Schur system `k1sRegMatrix W_t J_E J_I σ_t σ_s 0 ρHat *ᵥ Δt =
r_t + ρHat • (J_Iᵀ *ᵥ ((diagonal σ_s + ρHat • 1)⁻¹ *ᵥ r_s))` and
`Δs = (diagonal σ_s + ρHat • 1)⁻¹ *ᵥ (ρHat • (J_I *ᵥ Δt) + r_s)`. -/
theorem k1PrimeSystem_iff_k1sSystem (Wt : Matrix ιt ιt ℝ) (JE : Matrix κE ιt ℝ)
    (JI : Matrix κI ιt ℝ) (σt : ιt → ℝ) {σs : κI → ℝ} {ρHat : ℝ}
    (hne : ∀ j : κI, σs j + ρHat ≠ 0) (rt : ιt → ℝ) (rs : κI → ℝ)
    (Δt : ιt → ℝ) (Δs : κI → ℝ) :
    let Kt : Matrix ιt ιt ℝ :=
      Wt + ρHat • (JEᵀ * JE) + ρHat • (JIᵀ * JI) + diagonal σt
    let D : Matrix κI κI ℝ := diagonal σs + ρHat • 1
    (fromBlocks Kt (-(ρHat • JIᵀ)) (-(ρHat • JI)) D *ᵥ Sum.elim Δt Δs = Sum.elim rt rs) ↔
    (k1sRegMatrix Wt JE JI σt σs 0 ρHat *ᵥ Δt =
      rt + ρHat • (JIᵀ *ᵥ (D⁻¹ *ᵥ rs))) ∧
    (Δs = D⁻¹ *ᵥ (ρHat • (JI *ᵥ Δt) + rs)) := by
  dsimp only
  let Kt : Matrix ιt ιt ℝ :=
    Wt + ρHat • (JEᵀ * JE) + ρHat • (JIᵀ * JI) + diagonal σt
  let D : Matrix κI κI ℝ := diagonal σs + ρHat • 1
  have hD_eq : D = diagonal (fun j ↦ σs j + ρHat) := by
    ext a b
    by_cases hab : a = b <;> simp [D, hab]
  have hDinv : D⁻¹ = diagonal (fun j ↦ (σs j + ρHat)⁻¹) := by
    refine inv_eq_right_inv ?_
    rw [hD_eq, diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab; simp [Matrix.one_apply_eq, hne a]
    · simp [Matrix.one_apply_ne hab, hab]
  have hDinv_mul : ∀ v : κI → ℝ, (D⁻¹ *ᵥ v) = fun j ↦ (σs j + ρHat)⁻¹ * v j := fun v ↦ by
    funext j
    rw [hDinv, mulVec_diagonal]
  have h_one_sub : (1 : Matrix κI κI ℝ) - ρHat • D⁻¹ = omegaReg σs 0 ρHat := by
    rw [hDinv, omegaReg_def]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
        diagonal_apply_eq, add_zero]
      have hna := hne a
      field_simp [hna]
      ring
    · simp [Matrix.sub_apply, Matrix.one_apply_ne hab, hab]
  have h_schur_vec :
      Kt *ᵥ Δt + (-(ρHat • JIᵀ)) *ᵥ (D⁻¹ *ᵥ (ρHat • (JI *ᵥ Δt) + rs)) =
        k1sRegMatrix Wt JE JI σt σs 0 ρHat *ᵥ Δt - ρHat • (JIᵀ *ᵥ (D⁻¹ *ᵥ rs)) := by
    have hsplit : D⁻¹ *ᵥ (ρHat • (JI *ᵥ Δt) + rs) =
        ρHat • (D⁻¹ *ᵥ (JI *ᵥ Δt)) + D⁻¹ *ᵥ rs := by
      rw [mulVec_add, mulVec_smul]
    have hterm2 : (-(ρHat • JIᵀ)) *ᵥ (D⁻¹ *ᵥ (ρHat • (JI *ᵥ Δt) + rs)) =
        -(ρHat • (JIᵀ *ᵥ ((ρHat • D⁻¹) *ᵥ (JI *ᵥ Δt)))) - ρHat • (JIᵀ *ᵥ (D⁻¹ *ᵥ rs)) := by
      rw [hsplit, neg_mulVec, smul_mulVec, mulVec_add, mulVec_smul, smul_mulVec, smul_add,
        neg_add, sub_eq_add_neg, mulVec_smul]
    have hcomb : ρHat • ((JIᵀ * JI) *ᵥ Δt) -
        ρHat • (JIᵀ *ᵥ ((ρHat • D⁻¹) *ᵥ (JI *ᵥ Δt))) =
        ρHat • ((JIᵀ * omegaReg σs 0 ρHat * JI) *ᵥ Δt) := by
      calc ρHat • ((JIᵀ * JI) *ᵥ Δt) - ρHat • (JIᵀ *ᵥ ((ρHat • D⁻¹) *ᵥ (JI *ᵥ Δt)))
          = ρHat • ((JIᵀ * JI) *ᵥ Δt - (JIᵀ * (ρHat • D⁻¹ * JI)) *ᵥ Δt) := by
              rw [smul_sub, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
        _ = ρHat • ((JIᵀ * omegaReg σs 0 ρHat * JI) *ᵥ Δt) := by
              rw [← h_one_sub, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
                sub_mulVec]
    calc Kt *ᵥ Δt + (-(ρHat • JIᵀ)) *ᵥ (D⁻¹ *ᵥ (ρHat • (JI *ᵥ Δt) + rs))
        = (Wt *ᵥ Δt + ρHat • ((JEᵀ * JE) *ᵥ Δt) + diagonal σt *ᵥ Δt) +
            (ρHat • ((JIᵀ * JI) *ᵥ Δt) - ρHat • (JIᵀ *ᵥ ((ρHat • D⁻¹) *ᵥ (JI *ᵥ Δt)))) -
            ρHat • (JIᵀ *ᵥ (D⁻¹ *ᵥ rs)) := by
          rw [hterm2]
          simp only [Kt, add_mulVec, smul_mulVec]
          abel
      _ = (Wt *ᵥ Δt + ρHat • ((JEᵀ * JE) *ᵥ Δt) + diagonal σt *ᵥ Δt) +
            ρHat • ((JIᵀ * omegaReg σs 0 ρHat * JI) *ᵥ Δt) -
            ρHat • (JIᵀ *ᵥ (D⁻¹ *ᵥ rs)) := by
          rw [hcomb]
      _ = k1sRegMatrix Wt JE JI σt σs 0 ρHat *ᵥ Δt - ρHat • (JIᵀ *ᵥ (D⁻¹ *ᵥ rs)) := by
          simp only [k1sRegMatrix_def, zero_smul, add_zero, add_mulVec, smul_mulVec]
          abel
  have hs_iff :
      (-(ρHat • JI) *ᵥ Δt + D *ᵥ Δs = rs) ↔
      (Δs = D⁻¹ *ᵥ (ρHat • (JI *ᵥ Δt) + rs)) := by
    refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ funext fun j ↦ ?_⟩
    · have hj := congr_fun h j
      simp only [hD_eq, Matrix.mulVec_diagonal, neg_mulVec, smul_mulVec,
        Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hj
      rw [hDinv_mul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hnj := hne j
      field_simp [hnj]
      linarith
    · rw [h, hDinv_mul]
      simp only [hD_eq, Matrix.mulVec_diagonal, neg_mulVec, smul_mulVec,
        Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      have hnj := hne j
      field_simp [hnj]
      ring
  constructor
  · intro hk1p
    have h1 : Kt *ᵥ Δt + (-(ρHat • JIᵀ)) *ᵥ Δs = rt := by
      ext i
      have hk1pi := congr_fun hk1p (Sum.inl i)
      simpa [fromBlocks_mulVec] using hk1pi
    have h2 : (-(ρHat • JI)) *ᵥ Δt + D *ᵥ Δs = rs := by
      ext j
      have hk1pj := congr_fun hk1p (Sum.inr j)
      simpa [fromBlocks_mulVec] using hk1pj
    obtain rfl := hs_iff.mp h2
    refine ⟨?_, rfl⟩
    rw [h_schur_vec, sub_eq_iff_eq_add] at h1
    exact h1
  · rintro ⟨hk1s, rfl⟩
    have h2 := hs_iff.mpr rfl
    have h1 : Kt *ᵥ Δt + (-(ρHat • JIᵀ)) *ᵥ (D⁻¹ *ᵥ (ρHat • (JI *ᵥ Δt) + rs)) = rt := by
      rw [h_schur_vec, sub_eq_iff_eq_add]
      exact hk1s
    ext (i | j)
    · simpa [fromBlocks_mulVec] using congr_fun h1 i
    · simpa [fromBlocks_mulVec] using congr_fun h2 j

/-- **Asymptotic limit of `Ω_k` for active inequality constraints (`Section 3.3`)**: for fixed
`ρHat > 0` and `δ = 0`, as `s → +∞`, `(Ω_k)_{jj} = s / (s + ρHat) → 1`. -/
theorem tendsto_omegaReg_diag_atTop {ρHat : ℝ} (hρ : 0 < ρHat) :
    Tendsto (fun s : ℝ ↦ omegaReg (fun _ : Unit ↦ s) 0 ρHat () ()) atTop (𝓝 1) := by
  have hadd : Tendsto (fun s : ℝ ↦ s + ρHat) atTop atTop :=
    tendsto_atTop_add_const_right atTop ρHat tendsto_id
  have hdiv : Tendsto (fun s : ℝ ↦ ρHat / (s + ρHat)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hadd
  have hsub : Tendsto (fun s : ℝ ↦ 1 - ρHat / (s + ρHat)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hdiv
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  simp only [omegaReg_apply_eq, add_zero]
  have hne : s + ρHat ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- **Asymptotic limit of `Ω_k` for inactive inequality constraints (`Section 3.3`)**: for fixed
`ρHat ≠ 0` and `δ = 0`, as `s → 0`, `(Ω_k)_{jj} = s / (s + ρHat) → 0`. -/
theorem tendsto_omegaReg_diag_zero {ρHat : ℝ} (hρ : ρHat ≠ 0) :
    Tendsto (fun s : ℝ ↦ omegaReg (fun _ : Unit ↦ s) 0 ρHat () ()) (𝓝 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun s : ℝ ↦ s / (s + ρHat)) 0 :=
    continuousAt_id.div (continuousAt_id.add continuousAt_const) (by simpa using hρ)
  have h0 : (0 : ℝ) / (0 + ρHat) = 0 := by simp
  simpa only [omegaReg_apply_eq, add_zero, h0] using hcont.tendsto

/-- **Counterexample to the unscaled right-hand side printed in Proposition 3.1
(`\eqref{eq:K1s}`)**: for `n = 1`, `m_E = 0`, `m_I = 1`, `W_t = 0`, `Σ_t = 0`, `J_I = [1]`,
`ρHat = 1`, `Σ_s = [1]`, `r_t = [0]`, and `r_s = [2]`, the unique solution to `\eqref{eq:K1'}` is
`(Δt, Δs) = (2, 2)`, which does not satisfy the printed right-hand side
`r_t + ρHat • (J_Iᵀ *ᵥ r_s) = [2]`. -/
theorem proposition_3_1_printed_rhs_counterexample :
    ∃ (Wt : Matrix (Fin 1) (Fin 1) ℝ) (JE : Matrix Empty (Fin 1) ℝ)
      (JI : Matrix (Fin 1) (Fin 1) ℝ) (σt σs : Fin 1 → ℝ) (ρHat : ℝ)
      (rt rs Δt Δs : Fin 1 → ℝ),
      0 < ρHat ∧ (∀ j, 0 < σs j) ∧
      (fromBlocks (Wt + ρHat • (JEᵀ * JE) + ρHat • (JIᵀ * JI) + diagonal σt)
          (-(ρHat • JIᵀ)) (-(ρHat • JI)) (diagonal σs + ρHat • 1) *ᵥ
        Sum.elim Δt Δs = Sum.elim rt rs) ∧
      k1sRegMatrix Wt JE JI σt σs 0 ρHat *ᵥ Δt ≠ rt + ρHat • (JIᵀ *ᵥ rs) := by
  refine ⟨0, 0, 1, 0, fun _ ↦ 1, 1, 0, fun _ ↦ 2, fun _ ↦ 2, fun _ ↦ 2,
    zero_lt_one, fun _ ↦ zero_lt_one, ?_, ?_⟩
  · ext (i | j) <;> [fin_cases i; fin_cases j]
    · simp [Matrix.mulVec, dotProduct]
    · simp [Matrix.mulVec, dotProduct]; norm_num
  · intro h
    have h0 := congr_fun h 0
    simp [k1sRegMatrix_def, omegaReg_def, Matrix.mulVec, dotProduct] at h0

/-- **Non-vacuity witness for the complete `K₃ → K₂ → K₂ᵣ → K₁` Newton reduction chain on
`Fin 2` / `Fin 1`**: concrete primal-dual Newton step solving `(K₃)` and every reduced KKT
system `(K₂)`, `(K₂ᵣ)`, and `(K₁)`. -/
theorem exists_kkt_reduction_witness_fin2 :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (J : Matrix (Fin 1) (Fin 2) ℝ)
      (x ℓ u zl zu : Fin 2 → ℝ)
      (Δx : Fin 2 → ℝ) (Δr Δy : Fin 1 → ℝ) (Δzl Δzu : Fin 2 → ℝ),
      H.IsSymm ∧ (∀ i, ℓ i < x i ∧ x i < u i) ∧
      k3SystemSol H J 1 x ℓ u zl zu 1 (![1, 1]) 0 0 Δx Δr Δy Δzl Δzu ∧
      (k2Matrix (H + diagonal (sigmaDiag x ℓ u zl zu)) J 0 1 *ᵥ vec3 Δx Δr (-Δy) =
        vec3 (![-1, -1]) 0 0) ∧
      (k2rMatrix (H + diagonal (sigmaDiag x ℓ u zl zu)) J 0 1 *ᵥ Sum.elim Δx (-Δy) =
        Sum.elim (![-1, -1]) 0) ∧
      (k1Matrix (H + diagonal (sigmaDiag x ℓ u zl zu)) J 0 1 *ᵥ Δx = ![-1, -1]) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let J : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let x : Fin 2 → ℝ := 0
  let ℓ : Fin 2 → ℝ := fun _ ↦ -1
  let u : Fin 2 → ℝ := fun _ ↦ 1
  let zl : Fin 2 → ℝ := fun _ ↦ 1
  let zu : Fin 2 → ℝ := fun _ ↦ 1
  let yk : Fin 1 → ℝ := 0
  let r : Fin 1 → ℝ := 0
  let y : Fin 1 → ℝ := 0
  let c : Fin 1 → ℝ := 0
  let Δx : Fin 2 → ℝ := fun _ ↦ (-1 : ℝ) / 5
  let Δr : Fin 1 → ℝ := fun _ ↦ (2 : ℝ) / 5
  let Δy : Fin 1 → ℝ := fun _ ↦ (2 : ℝ) / 5
  let Δzl : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 5
  let Δzu : Fin 2 → ℝ := fun _ ↦ (-1 : ℝ) / 5
  have hxl : ∀ i : Fin 2, x i - ℓ i ≠ 0 := fun i ↦ by fin_cases i <;> simp [x, ℓ]
  have hux : ∀ i : Fin 2, u i - x i ≠ 0 := fun i ↦ by fin_cases i <;> simp [x, u]
  have hk2 : k2Matrix (H + diagonal (sigmaDiag x ℓ u zl zu)) J 0 1 *ᵥ vec3 Δx Δr (-Δy) =
      vec3 (-((![1, 1] : Fin 2 → ℝ) + fun i ↦ (zl i * (x i - ℓ i) - 1) / (x i - ℓ i) -
          (zu i * (u i - x i) - 1) / (u i - x i))) (-0) (-0) := by
    ext ((i | k) | k) <;> [fin_cases i; fin_cases k; fin_cases k] <;>
      simp [H, J, x, ℓ, u, zl, zu, Δx, Δr, Δy, k2Matrix_def, fromBlocks3_def,
        vec3_def, sigmaDiag, Matrix.mulVec, dotProduct, Matrix.one_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.vecHead, Matrix.vecTail] <;> norm_num
  have hk3 : k3SystemSol H J 1 x ℓ u zl zu 1 (![1, 1]) 0 0 Δx Δr Δy Δzl Δzu := by
    rw [k3SystemSol_iff_k2unreg H J 1 hxl hux zl zu 1 (![1, 1]) 0 0 Δx Δr Δy Δzl Δzu]
    refine ⟨hk2, funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;> [fin_cases i; fin_cases i] <;>
      simp [x, ℓ, u, zl, zu, Δx, Δzl, Δzu] <;> norm_num
  have hk2_clean : k2Matrix (H + diagonal (sigmaDiag x ℓ u zl zu)) J 0 1 *ᵥ vec3 Δx Δr (-Δy) =
      vec3 (![-1, -1]) 0 0 := by
    rw [hk2]
    congr 1
    · ext i
      fin_cases i <;>
        simp [x, ℓ, u, zl, zu, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.vecHead, Matrix.vecTail]
    · simp
    · simp
  have hk2r : k2rMatrix (H + diagonal (sigmaDiag x ℓ u zl zu)) J 0 1 *ᵥ Sum.elim Δx (-Δy) =
      Sum.elim (![-1, -1]) 0 := by
    have h := (k2System_iff_k2rSystem (H + diagonal (sigmaDiag x ℓ u zl zu)) J 0 one_ne_zero
      yk r y c (![1, 1]) Δx Δr Δy).mp (by simpa [yk, r, y, c] using hk2_clean)
    simpa [yk, y, c] using h.1
  have hk1 : k1Matrix (H + diagonal (sigmaDiag x ℓ u zl zu)) J 0 1 *ᵥ Δx = ![-1, -1] := by
    have h := (k2rSystem_iff_k1System (H + diagonal (sigmaDiag x ℓ u zl zu)) J 0 one_ne_zero
      yk y c (![1, 1]) Δx Δy).mp (by simpa [yk, y, c] using hk2r)
    simpa [yk, y, c] using h.1
  exact ⟨H, J, x, ℓ, u, zl, zu, Δx, Δr, Δy, Δzl, Δzu,
    isSymm_one, fun i ↦ by fin_cases i <;> simp [x, ℓ, u],
    hk3, hk2_clean, hk2r, hk1⟩

end Proposition31AndAsymptotics

end KKTLinearSystems

end Papers.arxiv_2510_05885
