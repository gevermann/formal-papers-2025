module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarissa Astuto, "Standard versus
   Asymptotic Preserving Time Discretizations for the Poisson-Nernst-Planck System in the
   Quasi-Neutral Limit", arXiv:2511.07964, https://arxiv.org/abs/2511.07964. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07964.Parameters
public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# IMEX Runge–Kutta Schemes, Asymptotic Preserving QNL Limit, and Standard Decoupled Scheme

Formalizes Section 3.2 (`lines 363–574`) of Clarissa Astuto, *"Standard versus Asymptotic
Preserving Time Discretizations for the Poisson-Nernst-Planck System in the Quasi-Neutral Limit"*
(`arXiv:2511.07964`), using standard Lean axioms:

- **General $s$-stage IMEX-RK DAE stepping (`lines 417–445`)**: singular QNL mass operators
  `qnlMassOp` and `qnlLimitMassOp`, nonlinear semi-implicit QNL flux operators `qnlOperator` and
  `qnlLimitOperator`, linearized frozen-drift operator `qnlLimitFrozenDriftOp`, distinct explicit
  and implicit stage-flux equations `IsImexFluxStageSolution` (`eq_imex_QE`, `eq_imex_QI`) and
  step update `IsImexFluxStepUpdate` (`eq_imex_Q_bi`), together with the additive-splitting
  characterizations `isDAEStageSolution_iff_additive_flux` and `isImexFluxStepUpdate_odeStageOut`
  linking `IMEXButcherTableau.IsDAEStageSolution` and `IMEXButcherTableau.odeStageOut`.
- **Asymptotic Preserving (AP) quasi-neutral limit (`lines 364–379`, `417–428`, `449`)**:
  `qnl_imex_ap_constraint_preservation` (invertible implicit diagonal / Type I tableaux) and
  `qnl_imex_ap_constraint_preservation_of_firstColZero` (zero-subdiagonal-first-column /
  ARS-padded Type II tableaux) for the full nonlinear semi-implicit stage-flux system with
  distinct `(qE, qI)`, showing that stiff accuracy automatically enforces both discrete
  quasi-neutral algebraic constraints at the updated state `qI (Fin.last _)` independently of
  whether the initial data is well-prepared; and
  `qnl_imex_ap_constraint_preservation_of_isDAEStageSolution` for the additive DAE splitting with
  frozen-drift implicit operator `qnlLimitFrozenDriftOp` and arbitrary nonlinear explicit
  differential operator `N`, showing that invertible implicit diagonal entries enforce both
  algebraic constraints at the final internal stage `X (Fin.last s)` without requiring stiff
  accuracy (coinciding with the step update when `T.IsStifflyAccurate`, and applying to internal
  stages rather than the quadrature readout on non-stiffly-accurate tableaux such as
  `IMEX-H(2,2,2)`).
- **Six concrete IMEX-RK Butcher tableaux I1–I6 (`lines 451–555`) and non-stationary witnesses**:
  `imexH222Tableau`, `imexSA222Tableau`, `ck332Tableau`, `imexSSP2332Tableau`,
  `imexSSP3433Tableau`, and `siImex443Tableau` on canonical `IMEXButcherTableau s`, together with
  their DIRK–explicit, node-consistency, stiff-accuracy, order, $A$-stability, $L$-stability,
  decimal residual properties, and concrete ill-prepared-data non-stationary AP witnesses
  (`exists_nonstationary_qnl_imex_ap_solution`,
  `exists_nonstationary_qnl_imex_ap_solution_of_firstColZero`,
  `exists_nonstationary_qnl_imex_dae_ap_solution`).
- **Standard decoupled time discretization (`lines 557–573`)**: `IsDecoupledStandardStep` and its
  equivalence `isDecoupledStandardStep_iff_linearSystem` with the decoupled linear systems.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_07964

open scoped Matrix Topology

/-! ### 1. General $s$-Stage IMEX-RK DAE Stepping for the Vectorial QNL System -/

section QnlDaeStepping

variable {V Q Φ : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Q] [Module ℝ Q]
  [AddCommGroup Φ] [Module ℝ Φ]

/-- Singular block mass operator $\mathbb{B}_\varepsilon(\mathcal{C}, \mathcal{Q}, \Phi) =
(B_V \mathcal{C}, \varepsilon B_Q \mathcal{Q}, 0)$ on `V × Q × Φ` for the QNL vectorial
formulation (`eq:vectorial2`). -/
def qnlMassOp (B_V : V →ₗ[ℝ] V) (B_Q : Q →ₗ[ℝ] Q) (eps : ℝ) :
    (V × Q × Φ) →ₗ[ℝ] (V × Q × Φ) where
  toFun x := (B_V x.1, eps • B_Q x.2.1, 0)
  map_add' x y := by ext <;> simp [smul_add]
  map_smul' r x := by
    ext
    · simp
    · simp only [Prod.smul_snd, Prod.smul_fst, map_smul, RingHom.id_apply, smul_comm r eps]
    · simp

/-- Definitional characterization of `qnlMassOp`. -/
theorem qnlMassOp_def (B_V : V →ₗ[ℝ] V) (B_Q : Q →ₗ[ℝ] Q) (eps : ℝ) (x : V × Q × Φ) :
    qnlMassOp B_V B_Q eps x = (B_V x.1, eps • B_Q x.2.1, 0) :=
  rfl

@[simp, grind =]
theorem qnlMassOp_apply (B_V : V →ₗ[ℝ] V) (B_Q : Q →ₗ[ℝ] Q) (eps : ℝ) (x : V × Q × Φ) :
    qnlMassOp B_V B_Q eps x = (B_V x.1, eps • B_Q x.2.1, 0) :=
  rfl

/-- Limiting singular mass operator $\mathbb{B}_0(\mathcal{C}, \mathcal{Q}, \Phi) =
(B_V \mathcal{C}, 0, 0)$ at $\varepsilon = 0$. -/
def qnlLimitMassOp (B_V : V →ₗ[ℝ] V) : (V × Q × Φ) →ₗ[ℝ] (V × Q × Φ) where
  toFun x := (B_V x.1, 0, 0)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

/-- Definitional characterization of `qnlLimitMassOp`. -/
theorem qnlLimitMassOp_def (B_V : V →ₗ[ℝ] V) (x : V × Q × Φ) :
    qnlLimitMassOp B_V x = (B_V x.1, 0, 0) :=
  rfl

@[simp, grind =]
theorem qnlLimitMassOp_apply (B_V : V →ₗ[ℝ] V) (x : V × Q × Φ) :
    qnlLimitMassOp B_V x = (B_V x.1, 0, 0) :=
  rfl

@[simp, grind =]
theorem qnlMassOp_zero_eq_qnlLimitMassOp (B_V : V →ₗ[ℝ] V) (B_Q : Q →ₗ[ℝ] Q) :
    qnlMassOp (Φ := Φ) B_V B_Q 0 = qnlLimitMassOp B_V := by
  ext x <;> simp

/-- Semi-discrete QNL right-hand side operator $\Theta_\varepsilon[\mathbf{Q}_E]\mathbf{Q}_I$ from
`eq:vectorial2` (`lines 422–428`), with explicit drift state
$\mathbf{Q}_E = (\mathcal{C}_E, \mathcal{Q}_E, \Phi_E)$ and implicit state
$\mathbf{Q}_I = (\mathcal{C}_I, \mathcal{Q}_I, \Phi_I)$. -/
def qnlOperator (coeff : AdimPnpCoeff) (ι : Q →ₗ[ℝ] V) (L_VC : V →ₗ[ℝ] V) (L_VQ : Q →ₗ[ℝ] V)
    (L_QC : V →ₗ[ℝ] Q) (L_QQ : Q →ₗ[ℝ] Q) (L_Phi : Φ →ₗ[ℝ] Φ) (B_Phi : Q →ₗ[ℝ] Φ)
    (H_V : V → Φ →ₗ[ℝ] V) (H_Q : V → Φ →ₗ[ℝ] Q) (eps : ℝ) (qE qI : V × Q × Φ) : V × Q × Φ :=
  (-(coeff.dTilde • L_VC qI.1 + (eps * coeff.dHat) • L_VQ qI.2.1 +
      H_V (coeff.dHat • qE.1 + (coeff.dTilde * eps) • ι qE.2.1) qI.2.2),
   -(coeff.dHat • L_QC qI.1 + (eps * coeff.dTilde) • L_QQ qI.2.1 +
      H_Q (coeff.dTilde • qE.1 + (coeff.dHat * eps) • ι qE.2.1) qI.2.2),
   -B_Phi qI.2.1 + L_Phi qI.2.2)

/-- Limiting QNL right-hand side operator $\Theta_0[\mathbf{Q}_E]\mathbf{Q}_I$ at
$\varepsilon = 0$. -/
def qnlLimitOperator (coeff : AdimPnpCoeff) (L_VC : V →ₗ[ℝ] V) (L_QC : V →ₗ[ℝ] Q)
    (L_Phi : Φ →ₗ[ℝ] Φ) (B_Phi : Q →ₗ[ℝ] Φ) (H_V : V → Φ →ₗ[ℝ] V) (H_Q : V → Φ →ₗ[ℝ] Q)
    (qE qI : V × Q × Φ) : V × Q × Φ :=
  (-(coeff.dTilde • L_VC qI.1 + H_V (coeff.dHat • qE.1) qI.2.2),
   -(coeff.dHat • L_QC qI.1 + H_Q (coeff.dTilde • qE.1) qI.2.2),
   -B_Phi qI.2.1 + L_Phi qI.2.2)

@[simp, grind =]
theorem qnlOperator_zero_eq_qnlLimitOperator (coeff : AdimPnpCoeff) (ι : Q →ₗ[ℝ] V)
    (L_VC : V →ₗ[ℝ] V) (L_VQ : Q →ₗ[ℝ] V) (L_QC : V →ₗ[ℝ] Q) (L_QQ : Q →ₗ[ℝ] Q)
    (L_Phi : Φ →ₗ[ℝ] Φ) (B_Phi : Q →ₗ[ℝ] Φ) (H_V : V → Φ →ₗ[ℝ] V) (H_Q : V → Φ →ₗ[ℝ] Q)
    (qE qI : V × Q × Φ) :
    qnlOperator coeff ι L_VC L_VQ L_QC L_QQ L_Phi B_Phi H_V H_Q 0 qE qI =
      qnlLimitOperator coeff L_VC L_QC L_Phi B_Phi H_V H_Q qE qI := by
  ext <;> simp [qnlOperator, qnlLimitOperator]

/-- Linearized (frozen-drift) limiting QNL operator $\mathbf{Q} \mapsto
\Theta_0[(c_{\mathrm{ref}}, 0, 0)]\mathbf{Q}$ obtained by freezing the explicit drift
concentration in `qnlLimitOperator` at a fixed background concentration `c_ref : V`. -/
def qnlLimitFrozenDriftOp (coeff : AdimPnpCoeff) (L_VC : V →ₗ[ℝ] V) (L_QC : V →ₗ[ℝ] Q)
    (L_Phi : Φ →ₗ[ℝ] Φ) (B_Phi : Q →ₗ[ℝ] Φ) (H_V : V → Φ →ₗ[ℝ] V) (H_Q : V → Φ →ₗ[ℝ] Q)
    (c_ref : V) : (V × Q × Φ) →ₗ[ℝ] (V × Q × Φ) where
  toFun v := qnlLimitOperator coeff L_VC L_QC L_Phi B_Phi H_V H_Q (c_ref, 0, 0) v
  map_add' x y := by
    ext <;> simp only [qnlLimitOperator, Prod.fst_add, Prod.snd_add, map_add, smul_add, neg_add] <;>
      abel
  map_smul' r x := by
    ext
    · simp only [qnlLimitOperator, Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply,
        smul_neg, smul_add, smul_comm r coeff.dTilde]
    · simp only [qnlLimitOperator, Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply,
        smul_neg, smul_add, smul_comm r coeff.dHat]
    · simp only [qnlLimitOperator, Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply,
        smul_add, smul_neg]

/-- Definitional characterization of `qnlLimitFrozenDriftOp`. -/
theorem qnlLimitFrozenDriftOp_def (coeff : AdimPnpCoeff) (L_VC : V →ₗ[ℝ] V) (L_QC : V →ₗ[ℝ] Q)
    (L_Phi : Φ →ₗ[ℝ] Φ) (B_Phi : Q →ₗ[ℝ] Φ) (H_V : V → Φ →ₗ[ℝ] V) (H_Q : V → Φ →ₗ[ℝ] Q)
    (c_ref : V) (v : V × Q × Φ) :
    qnlLimitFrozenDriftOp coeff L_VC L_QC L_Phi B_Phi H_V H_Q c_ref v =
      qnlLimitOperator coeff L_VC L_QC L_Phi B_Phi H_V H_Q (c_ref, 0, 0) v :=
  rfl

@[simp, grind =]
theorem qnlLimitFrozenDriftOp_apply (coeff : AdimPnpCoeff) (L_VC : V →ₗ[ℝ] V) (L_QC : V →ₗ[ℝ] Q)
    (L_Phi : Φ →ₗ[ℝ] Φ) (B_Phi : Q →ₗ[ℝ] Φ) (H_V : V → Φ →ₗ[ℝ] V) (H_Q : V → Φ →ₗ[ℝ] Q)
    (c_ref : V) (v : V × Q × Φ) :
    qnlLimitFrozenDriftOp coeff L_VC L_QC L_Phi B_Phi H_V H_Q c_ref v =
      qnlLimitOperator coeff L_VC L_QC L_Phi B_Phi H_V H_Q (c_ref, 0, 0) v :=
  rfl

end QnlDaeStepping

section ImexFluxStages

variable {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Stage-flux system (`eq_imex_QE`, `eq_imex_QI`, `lines 435–439`) for an $s$-stage IMEX-RK
scheme: explicit stage fluxes $\mathbf{Q}_E^i$ satisfy
$\mathbb{B}\mathbf{Q}_E^i = \mathbb{B}\mathbf{Q}^n + \Delta t \sum_{j < i} \widetilde{a}_{ij}
\Theta(\mathbf{Q}_E^j)\mathbf{Q}_I^j$ and implicit stage fluxes $\mathbf{Q}_I^i$ satisfy
$\mathbb{B}\mathbf{Q}_I^i = \mathbb{B}\mathbf{Q}^n + \Delta t \sum_{j \le i} a_{ij}
\Theta(\mathbf{Q}_E^j)\mathbf{Q}_I^j$. -/
def IsImexFluxStageSolution (T : IMEXButcherTableau s) (M : E →ₗ[ℝ] E) (Θ : E → E → E)
    (dt : ℝ) (q₀ : E) (qE qI : Fin s → E) : Prop :=
  ∀ i : Fin s,
    M (qE i) = M q₀ +
      dt • ∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j • Θ (qE j) (qI j) ∧
    M (qI i) = M q₀ +
      dt • ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j • Θ (qE j) (qI j)

/-- Definitional characterization of `IsImexFluxStageSolution`. -/
theorem isImexFluxStageSolution_def (T : IMEXButcherTableau s) (M : E →ₗ[ℝ] E) (Θ : E → E → E)
    (dt : ℝ) (q₀ : E) (qE qI : Fin s → E) :
    IsImexFluxStageSolution T M Θ dt q₀ qE qI =
      ∀ i : Fin s,
        M (qE i) = M q₀ +
          dt • ∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j • Θ (qE j) (qI j) ∧
        M (qI i) = M q₀ +
          dt • ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j • Θ (qE j) (qI j) :=
  rfl

@[simp, grind =]
theorem isImexFluxStageSolution_iff {T : IMEXButcherTableau s} {M : E →ₗ[ℝ] E} {Θ : E → E → E}
    {dt : ℝ} {q₀ : E} {qE qI : Fin s → E} :
    IsImexFluxStageSolution T M Θ dt q₀ qE qI ↔
      ∀ i : Fin s,
        M (qE i) = M q₀ +
          dt • ∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j • Θ (qE j) (qI j) ∧
        M (qI i) = M q₀ +
          dt • ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j • Θ (qE j) (qI j) :=
  Iff.rfl

/-- Quadrature step update (`eq_imex_Q_bi`, `lines 443–445`) computing $\mathbf{Q}^{n+1}$ from
stage fluxes $(\mathbf{Q}_E^i, \mathbf{Q}_I^i)$ via
$\mathbb{B}\mathbf{Q}^{n+1} = \mathbb{B}\mathbf{Q}^n + \Delta t \sum_{i=1}^s b(i)
\Theta(\mathbf{Q}_E^i)\mathbf{Q}_I^i$. -/
def IsImexFluxStepUpdate (T : IMEXButcherTableau s) (M : E →ₗ[ℝ] E) (Θ : E → E → E)
    (dt : ℝ) (q₀ : E) (qE qI : Fin s → E) (qNext : E) : Prop :=
  M qNext = M q₀ + dt • ∑ i : Fin s, T.implicit.weights i • Θ (qE i) (qI i)

/-- Definitional characterization of `IsImexFluxStepUpdate`. -/
theorem isImexFluxStepUpdate_def (T : IMEXButcherTableau s) (M : E →ₗ[ℝ] E) (Θ : E → E → E)
    (dt : ℝ) (q₀ : E) (qE qI : Fin s → E) (qNext : E) :
    IsImexFluxStepUpdate T M Θ dt q₀ qE qI qNext =
      (M qNext = M q₀ + dt • ∑ i : Fin s, T.implicit.weights i • Θ (qE i) (qI i)) :=
  rfl

@[simp, grind =]
theorem isImexFluxStepUpdate_iff {T : IMEXButcherTableau s} {M : E →ₗ[ℝ] E} {Θ : E → E → E}
    {dt : ℝ} {q₀ : E} {qE qI : Fin s → E} {qNext : E} :
    IsImexFluxStepUpdate T M Θ dt q₀ qE qI qNext ↔
      M qNext = M q₀ + dt • ∑ i : Fin s, T.implicit.weights i • Θ (qE i) (qI i) :=
  Iff.rfl

/-- At the first stage $i = 0$, the explicit stage flux satisfies $\mathbb{B}\mathbf{Q}_E^0 =
\mathbb{B}\mathbf{Q}^n$, consistent with setting $\mathbf{Q}_E^1 = \mathbf{Q}^n$ (`line 431`). -/
theorem IsImexFluxStageSolution.mass_stage_zero_eq {T : IMEXButcherTableau (s + 1)}
    {M : E →ₗ[ℝ] E} {Θ : E → E → E} {dt : ℝ} {q₀ : E} {qE qI : Fin (s + 1) → E}
    (h : IsImexFluxStageSolution T M Θ dt q₀ qE qI) :
    M (qE 0) = M q₀ := by
  have h0 := (h 0).1
  simp only [Fin.not_lt_zero, Finset.filter_false, Finset.sum_empty, smul_zero, add_zero] at h0
  exact h0

private lemma sum_filter_lt_eq_univ_of_isExplicit {T : ButcherTableau s}
    (hE : T.IsExplicit) (i : Fin s) (g : Fin s → E) :
    (∑ j ∈ Finset.univ.filter (· < i), T.matrix i j • g j) = ∑ j : Fin s, T.matrix i j • g j := by
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  have hle : i ≤ j := le_of_not_gt fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  rw [hE i j hle, zero_smul]

private lemma sum_filter_le_eq_univ_of_isDiagonallyImplicit {T : ButcherTableau s}
    (hDI : T.IsDiagonallyImplicit) (i : Fin s) (g : Fin s → E) :
    (∑ j ∈ Finset.univ.filter (· ≤ i), T.matrix i j • g j) = ∑ j : Fin s, T.matrix i j • g j := by
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  have hlt : i < j := lt_of_not_ge fun hle ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
  rw [hDI i j hlt, zero_smul]

/-- For a DIRK–explicit IMEX tableau, the triangular sums in `IsImexFluxStageSolution` are
equivalent to full sums over `j : Fin s`. -/
theorem isImexFluxStageSolution_iff_univ_of_isDIRKExplicit {T : IMEXButcherTableau s}
    (hDIRK : T.IsDIRKExplicit) (M : E →ₗ[ℝ] E) (Θ : E → E → E) (dt : ℝ) (q₀ : E)
    (qE qI : Fin s → E) :
    IsImexFluxStageSolution T M Θ dt q₀ qE qI ↔
      ∀ i : Fin s,
        M (qE i) = M q₀ + dt • ∑ j : Fin s, T.explicit.matrix i j • Θ (qE j) (qI j) ∧
        M (qI i) = M q₀ + dt • ∑ j : Fin s, T.implicit.matrix i j • Θ (qE j) (qI j) := by
  refine forall_congr' fun i ↦ ?_
  rw [sum_filter_lt_eq_univ_of_isExplicit hDIRK.2 i,
    sum_filter_le_eq_univ_of_isDiagonallyImplicit hDIRK.1 i]

/-- **Additive flux form of `IMEXButcherTableau.IsDAEStageSolution`**: for an additively split
DAE $\mathbb{B}\dot{\mathbf{Q}} = L \mathbf{Q} + N(\mathbf{Q})$ with linear stiff operator $L$
and explicit (possibly nonlinear) non-stiff operator $N$, a stage tuple `X` solves
`T.IsDAEStageSolution` if and only if each stage satisfies the additive flux identity
$\mathbb{B}\mathbf{Q}^i = \mathbb{B}\mathbf{Q}^n + \Delta t \sum_j a_{ij} L\mathbf{Q}^j +
\Delta t \sum_j \widetilde{a}_{ij} N(\mathbf{Q}^j)$. By contrast, the full nonlinear
semi-implicit QNL discretization (`eq_imex_QE`, `eq_imex_QI`) couples distinct explicit and
implicit stage tuples `(qE, qI)` via `IsImexFluxStageSolution`. -/
theorem isDAEStageSolution_iff_additive_flux (T : IMEXButcherTableau s) (M L : E →ₗ[ℝ] E)
    (N : E → E) (dt : ℝ) (q₀ : E) (X : Fin s → E) :
    T.IsDAEStageSolution M L N dt q₀ X ↔
      ∀ i : Fin s, M (X i) = M q₀ +
        dt • ∑ j : Fin s, T.implicit.matrix i j • L (X j) +
        dt • ∑ j : Fin s, T.explicit.matrix i j • N (X j) := by
  rw [IMEXButcherTableau.isDAEStageSolution_iff]
  refine forall_congr' fun i ↦ ?_
  rw [sub_eq_iff_eq_add, add_right_comm]

/-- **Bridge between `IMEXButcherTableau.odeStageOut` and `IsImexFluxStepUpdate` (`eq_imex_Q_bi`)**:
when `T.implicit.weights = T.explicit.weights` and $\Theta(u, v) = L v + N u$, the ODE stage
readout `qNext = T.odeStageOut L N dt q₀ X` satisfies `IsImexFluxStepUpdate` for `M = LinearMap.id`
with `qE = qI = X`. -/
theorem isImexFluxStepUpdate_odeStageOut {T : IMEXButcherTableau s}
    (hw : T.implicit.weights = T.explicit.weights) (L : E →ₗ[ℝ] E) (N : E → E) (dt : ℝ)
    (q₀ : E) (X : Fin s → E) :
    IsImexFluxStepUpdate T LinearMap.id (fun u v ↦ L v + N u) dt q₀ X X
      (T.odeStageOut L N dt q₀ X) := by
  rw [isImexFluxStepUpdate_iff, LinearMap.id_apply, LinearMap.id_apply,
    IMEXButcherTableau.odeStageOut_apply]
  simp_rw [hw, smul_add, Finset.sum_add_distrib, smul_add, add_assoc]

/-- For a stiffly accurate implicit tableau (`T.implicit.IsStifflyAccurate`), the final implicit
stage `qNext = qI (Fin.last s)` satisfies `IsImexFluxStepUpdate` (`eq_imex_Q_bi`). -/
theorem isImexFluxStepUpdate_last_of_isStifflyAccurate {T : IMEXButcherTableau (s + 1)}
    (hDIRK : T.IsDIRKExplicit) (hSA : T.implicit.IsStifflyAccurate) (M : E →ₗ[ℝ] E)
    (Θ : E → E → E) (dt : ℝ) (q₀ : E) {qE qI : Fin (s + 1) → E}
    (hX : IsImexFluxStageSolution T M Θ dt q₀ qE qI) :
    IsImexFluxStepUpdate T M Θ dt q₀ qE qI (qI (Fin.last s)) := by
  rw [isImexFluxStepUpdate_iff,
    ((isImexFluxStageSolution_iff_univ_of_isDIRKExplicit hDIRK M Θ dt q₀ qE qI).mp hX
      (Fin.last s)).2]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hSA j]

end ImexFluxStages

/-! ### 2. Asymptotic Preserving (AP) Quasi-Neutral Limit Theorem (`lines 364–379`, `417–428`) -/

section AsymptoticPreservingQnl

variable {s : ℕ} {V Q Φ : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Q] [Module ℝ Q]
  [AddCommGroup Φ] [Module ℝ Φ]

/-- Stagewise weighted algebraic residual sum for the limiting QNL system (`eq:vectorial2` at
$\varepsilon = 0$): for any stage solution at `dt ≠ 0`, both the $\mathcal{Q}$-equation residual
and the $\Phi$-equation residual vanish when weighted by row $i$ of the implicit Butcher matrix. -/
theorem qnl_imex_stage_algebraic_sum_eq_zero {T : IMEXButcherTableau s}
    (hDIRK : T.IsDIRKExplicit) {coeff : AdimPnpCoeff} {B_V : V →ₗ[ℝ] V} {L_VC : V →ₗ[ℝ] V}
    {L_QC : V →ₗ[ℝ] Q} {L_Phi : Φ →ₗ[ℝ] Φ} {B_Phi : Q →ₗ[ℝ] Φ} {H_V : V → Φ →ₗ[ℝ] V}
    {H_Q : V → Φ →ₗ[ℝ] Q} {dt : ℝ} (hdt : dt ≠ 0) {q₀ : V × Q × Φ}
    {qE qI : Fin s → V × Q × Φ}
    (hX : IsImexFluxStageSolution T (qnlLimitMassOp B_V)
      (qnlLimitOperator coeff L_VC L_QC L_Phi B_Phi H_V H_Q) dt q₀ qE qI) (i : Fin s) :
    (∑ j : Fin s, T.implicit.matrix i j •
      (coeff.dHat • L_QC (qI j).1 + H_Q (coeff.dTilde • (qE j).1) (qI j).2.2)) = 0 ∧
    (∑ j : Fin s, T.implicit.matrix i j • (L_Phi (qI j).2.2 - B_Phi (qI j).2.1)) = 0 := by
  have hi :=
    ((isImexFluxStageSolution_iff_univ_of_isDIRKExplicit hDIRK _ _ dt q₀ qE qI).mp hX i).2
  have h21 := congrArg (fun x : V × Q × Φ ↦ x.2.1) hi
  have h22 := congrArg (fun x : V × Q × Φ ↦ x.2.2) hi
  simp only [qnlLimitMassOp_apply, Prod.fst_add, Prod.snd_add, Prod.smul_snd, Prod.smul_fst,
    Prod.snd_sum, Prod.fst_sum, zero_add] at h21 h22
  constructor
  · have hs : dt • ∑ j : Fin s, T.implicit.matrix i j •
        (coeff.dHat • L_QC (qI j).1 + H_Q (coeff.dTilde • (qE j).1) (qI j).2.2) = 0 := by
      have hneg : -(dt • ∑ j : Fin s, T.implicit.matrix i j •
          (coeff.dHat • L_QC (qI j).1 + H_Q (coeff.dTilde • (qE j).1) (qI j).2.2)) = 0 := by
        simpa only [qnlLimitOperator, smul_neg, Finset.sum_neg_distrib, neg_neg] using h21.symm
      exact neg_eq_zero.mp hneg
    exact (smul_eq_zero.mp hs).resolve_left hdt
  · have hs : dt • ∑ j : Fin s, T.implicit.matrix i j •
        (L_Phi (qI j).2.2 - B_Phi (qI j).2.1) = 0 := by
      simpa only [qnlLimitOperator, sub_eq_neg_add] using h22.symm
    exact (smul_eq_zero.mp hs).resolve_left hdt

private lemma eq_zero_of_lower_triangular_sum_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : ButcherTableau s} (hDI : T.IsDiagonallyImplicit) (hdiag : ∀ i : Fin s, T.matrix i i ≠ 0)
    {r : Fin s → E} (hsum : ∀ i : Fin s, (∑ j : Fin s, T.matrix i j • r j) = 0) (i : Fin s) :
    r i = 0 := by
  obtain ⟨k, hk⟩ := i
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let m : Fin s := ⟨k, hk⟩
    have hm := hsum m
    rw [← sum_filter_le_eq_univ_of_isDiagonallyImplicit hDI m] at hm
    have hpart : Finset.univ.filter (· ≤ m) = insert m (Finset.univ.filter (· < m)) := by
      ext j; simp [le_iff_eq_or_lt]
    rw [hpart, Finset.sum_insert (by simp), Finset.sum_eq_zero fun j hj ↦ by
      rw [ih j.1 (Finset.mem_filter.mp hj).2 j.2, smul_zero], add_zero] at hm
    exact (smul_eq_zero.mp hm).resolve_left (hdiag m)

/-- Stagewise algebraic constraint enforcement when all implicit diagonal entries are nonzero. -/
theorem qnl_imex_stage_algebraic_eq_zero_of_diag_ne_zero {T : IMEXButcherTableau s}
    (hDIRK : T.IsDIRKExplicit) (hdiag : ∀ i : Fin s, T.implicit.matrix i i ≠ 0)
    {coeff : AdimPnpCoeff} {B_V : V →ₗ[ℝ] V} {L_VC : V →ₗ[ℝ] V} {L_QC : V →ₗ[ℝ] Q}
    {L_Phi : Φ →ₗ[ℝ] Φ} {B_Phi : Q →ₗ[ℝ] Φ} {H_V : V → Φ →ₗ[ℝ] V} {H_Q : V → Φ →ₗ[ℝ] Q}
    {dt : ℝ} (hdt : dt ≠ 0) {q₀ : V × Q × Φ} {qE qI : Fin s → V × Q × Φ}
    (hX : IsImexFluxStageSolution T (qnlLimitMassOp B_V)
      (qnlLimitOperator coeff L_VC L_QC L_Phi B_Phi H_V H_Q) dt q₀ qE qI) (i : Fin s) :
    coeff.dHat • L_QC (qI i).1 + H_Q (coeff.dTilde • (qE i).1) (qI i).2.2 = 0 ∧
      L_Phi (qI i).2.2 = B_Phi (qI i).2.1 :=
  ⟨eq_zero_of_lower_triangular_sum_eq_zero hDIRK.1 hdiag
      (fun m ↦ (qnl_imex_stage_algebraic_sum_eq_zero hDIRK hdt hX m).1) i,
    sub_eq_zero.mp (eq_zero_of_lower_triangular_sum_eq_zero hDIRK.1 hdiag
      (fun m ↦ (qnl_imex_stage_algebraic_sum_eq_zero hDIRK hdt hX m).2) i)⟩

/-- Stagewise algebraic constraint enforcement for zero-subdiagonal-first-column IMEX tableaux
(covering ARS-padded Type II tableaux with $a_{0,0} = 0$ as well as Type I tableaux like
`SI-IMEX(4,4,3)` where $a_{i+1, 0} = 0$ and $a_{i+1, i+1} \neq 0$ for all $i \in \mathrm{Fin}\, s$).
-/
theorem qnl_imex_stage_succ_algebraic_eq_zero_of_firstColZero {T : IMEXButcherTableau (s + 1)}
    (hDIRK : T.IsDIRKExplicit) (hcol0 : ∀ i : Fin s, T.implicit.matrix i.succ 0 = 0)
    (hdiag : ∀ i : Fin s, T.implicit.matrix i.succ i.succ ≠ 0)
    {coeff : AdimPnpCoeff} {B_V : V →ₗ[ℝ] V} {L_VC : V →ₗ[ℝ] V} {L_QC : V →ₗ[ℝ] Q}
    {L_Phi : Φ →ₗ[ℝ] Φ} {B_Phi : Q →ₗ[ℝ] Φ} {H_V : V → Φ →ₗ[ℝ] V} {H_Q : V → Φ →ₗ[ℝ] Q}
    {dt : ℝ} (hdt : dt ≠ 0) {q₀ : V × Q × Φ} {qE qI : Fin (s + 1) → V × Q × Φ}
    (hX : IsImexFluxStageSolution T (qnlLimitMassOp B_V)
      (qnlLimitOperator coeff L_VC L_QC L_Phi B_Phi H_V H_Q) dt q₀ qE qI) (i : Fin s) :
    coeff.dHat • L_QC (qI i.succ).1 + H_Q (coeff.dTilde • (qE i.succ).1) (qI i.succ).2.2 = 0 ∧
      L_Phi (qI i.succ).2.2 = B_Phi (qI i.succ).2.1 := by
  let rQ : Fin (s + 1) → Q := fun j ↦
    coeff.dHat • L_QC (qI j).1 + H_Q (coeff.dTilde • (qE j).1) (qI j).2.2
  let rPhi : Fin (s + 1) → Φ := fun j ↦ L_Phi (qI j).2.2 - B_Phi (qI j).2.1
  have hrQ : ∀ i : Fin s, rQ i.succ = 0 := by
    intro idx
    obtain ⟨m, hm⟩ := idx
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      let k : Fin s := ⟨m, hm⟩
      have hsum : (∑ j : Fin (s + 1), T.implicit.matrix k.succ j • rQ j) = 0 :=
        (qnl_imex_stage_algebraic_sum_eq_zero hDIRK hdt hX k.succ).1
      rw [← sum_filter_le_eq_univ_of_isDiagonallyImplicit hDIRK.1 k.succ] at hsum
      have hpart : Finset.univ.filter (· ≤ k.succ) =
          insert k.succ (Finset.univ.filter (· < k.succ)) := by
        ext j; simp [le_iff_eq_or_lt]
      rw [hpart, Finset.sum_insert (by simp), Finset.sum_eq_zero fun j hj ↦ by
        cases j using Fin.cases with
        | zero => rw [hcol0 k, zero_smul]
        | succ r => rw [ih r.1 (Nat.lt_of_succ_lt_succ (Finset.mem_filter.mp hj).2) r.2,
            smul_zero], add_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_left (hdiag k)
  have hrPhi : ∀ i : Fin s, rPhi i.succ = 0 := by
    intro idx
    obtain ⟨m, hm⟩ := idx
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      let k : Fin s := ⟨m, hm⟩
      have hsum : (∑ j : Fin (s + 1), T.implicit.matrix k.succ j • rPhi j) = 0 :=
        (qnl_imex_stage_algebraic_sum_eq_zero hDIRK hdt hX k.succ).2
      rw [← sum_filter_le_eq_univ_of_isDiagonallyImplicit hDIRK.1 k.succ] at hsum
      have hpart : Finset.univ.filter (· ≤ k.succ) =
          insert k.succ (Finset.univ.filter (· < k.succ)) := by
        ext j; simp [le_iff_eq_or_lt]
      rw [hpart, Finset.sum_insert (by simp), Finset.sum_eq_zero fun j hj ↦ by
        cases j using Fin.cases with
        | zero => rw [hcol0 k, zero_smul]
        | succ r => rw [ih r.1 (Nat.lt_of_succ_lt_succ (Finset.mem_filter.mp hj).2) r.2,
            smul_zero], add_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_left (hdiag k)
  exact ⟨hrQ i, sub_eq_zero.mp (hrPhi i)⟩

/-- **Asymptotic Preserving (AP) Quasi-Neutral Limit Theorem (Invertible-Diagonal / Type I Case)**:
for the QNL vectorial system (`eq:vectorial2`) at $\varepsilon = 0$, whenever `T.IsDIRKExplicit`,
`dt ≠ 0`, `T.implicit.IsStifflyAccurate`, and all implicit diagonal entries $a_{ii} \neq 0$, any
semi-implicit stage-flux solution `(qE, qI)` of `IsImexFluxStageSolution` (`eq_imex_QE`,
`eq_imex_QI`) has stiffly accurate step output `Q_next = qI (Fin.last s)` satisfying
`IsImexFluxStepUpdate` and automatically enforcing both discrete quasi-neutral algebraic
constraints $\widehat{D} L_Q \mathcal{C}_I^s + H_Q[\widetilde{D}\mathcal{C}_E^s]\Phi_I^s = 0$ and
$L_\Phi \Phi_I^s = B_\Phi \mathcal{Q}_I^s$ at `Q_next` paired with `Q_exp = qE (Fin.last s)`,
**independently of whether the initial data $(\mathcal{C}^n, \mathcal{Q}^n, \Phi^n)$ is
well-prepared**. -/
theorem qnl_imex_ap_constraint_preservation {T : IMEXButcherTableau (s + 1)}
    (hDIRK : T.IsDIRKExplicit) {dt : ℝ} (hdt : dt ≠ 0) (hSA : T.implicit.IsStifflyAccurate)
    (hDiag : ∀ i : Fin (s + 1), T.implicit.matrix i i ≠ 0)
    {coeff : AdimPnpCoeff} {B_V : V →ₗ[ℝ] V} {L_VC : V →ₗ[ℝ] V} {L_QC : V →ₗ[ℝ] Q}
    {L_Phi : Φ →ₗ[ℝ] Φ} {B_Phi : Q →ₗ[ℝ] Φ} {H_V : V → Φ →ₗ[ℝ] V} {H_Q : V → Φ →ₗ[ℝ] Q}
    {q₀ : V × Q × Φ} {qE qI : Fin (s + 1) → V × Q × Φ}
    (hX : IsImexFluxStageSolution T (qnlLimitMassOp B_V)
      (qnlLimitOperator coeff L_VC L_QC L_Phi B_Phi H_V H_Q) dt q₀ qE qI) :
    let Q_next := qI (Fin.last s)
    let Q_exp := qE (Fin.last s)
    IsImexFluxStepUpdate T (qnlLimitMassOp B_V)
      (qnlLimitOperator coeff L_VC L_QC L_Phi B_Phi H_V H_Q) dt q₀ qE qI Q_next ∧
    coeff.dHat • L_QC Q_next.1 + H_Q (coeff.dTilde • Q_exp.1) Q_next.2.2 = 0 ∧
    L_Phi Q_next.2.2 = B_Phi Q_next.2.1 :=
  ⟨isImexFluxStepUpdate_last_of_isStifflyAccurate hDIRK hSA _ _ dt q₀ hX,
    qnl_imex_stage_algebraic_eq_zero_of_diag_ne_zero hDIRK hDiag hdt hX (Fin.last s)⟩

/-- **Asymptotic Preserving (AP) Quasi-Neutral Limit Theorem (Zero-First-Column / ARS Type II
Case)**: for an `(s + 2)`-stage IMEX-RK tableau with zero subdiagonal first column
$a_{i+1,0} = 0$ and nonzero trailing diagonal $a_{i+1,i+1} \neq 0$ (covering ARS-padded Type II
tableaux with $a_{0,0} = 0$ as well as `SI-IMEX(4,4,3)`), stiff accuracy of the implicit tableau
ensures that for any semi-implicit stage-flux solution `(qE, qI)` of `IsImexFluxStageSolution`
(`eq_imex_QE`, `eq_imex_QI`), the step output `Q_next = qI (Fin.last (s + 1))` satisfies
`IsImexFluxStepUpdate` and enforces both discrete quasi-neutral algebraic constraints paired with
`Q_exp = qE (Fin.last (s + 1))` for arbitrary initial data `q₀`. -/
theorem qnl_imex_ap_constraint_preservation_of_firstColZero {T : IMEXButcherTableau (s + 2)}
    (hDIRK : T.IsDIRKExplicit) {dt : ℝ} (hdt : dt ≠ 0) (hSA : T.implicit.IsStifflyAccurate)
    (hcol0 : ∀ i : Fin (s + 1), T.implicit.matrix i.succ 0 = 0)
    (hdiag : ∀ i : Fin (s + 1), T.implicit.matrix i.succ i.succ ≠ 0)
    {coeff : AdimPnpCoeff} {B_V : V →ₗ[ℝ] V} {L_VC : V →ₗ[ℝ] V} {L_QC : V →ₗ[ℝ] Q}
    {L_Phi : Φ →ₗ[ℝ] Φ} {B_Phi : Q →ₗ[ℝ] Φ} {H_V : V → Φ →ₗ[ℝ] V} {H_Q : V → Φ →ₗ[ℝ] Q}
    {q₀ : V × Q × Φ} {qE qI : Fin (s + 2) → V × Q × Φ}
    (hX : IsImexFluxStageSolution T (qnlLimitMassOp B_V)
      (qnlLimitOperator coeff L_VC L_QC L_Phi B_Phi H_V H_Q) dt q₀ qE qI) :
    let Q_next := qI (Fin.last (s + 1))
    let Q_exp := qE (Fin.last (s + 1))
    IsImexFluxStepUpdate T (qnlLimitMassOp B_V)
      (qnlLimitOperator coeff L_VC L_QC L_Phi B_Phi H_V H_Q) dt q₀ qE qI Q_next ∧
    coeff.dHat • L_QC Q_next.1 + H_Q (coeff.dTilde • Q_exp.1) Q_next.2.2 = 0 ∧
    L_Phi Q_next.2.2 = B_Phi Q_next.2.1 :=
  ⟨isImexFluxStepUpdate_last_of_isStifflyAccurate hDIRK hSA _ _ dt q₀ hX,
    qnl_imex_stage_succ_algebraic_eq_zero_of_firstColZero hDIRK hcol0 hdiag hdt hX (Fin.last s)⟩

/-- **Final-Stage Algebraic Constraint Enforcement for Additive DAE Splitting
(`IMEXButcherTableau.IsDAEStageSolution`)**: because `IMEXButcherTableau.IsDAEStageSolution`
models an additive stiff/non-stiff splitting $\mathbb{B}_0 \dot{\mathbf{Q}} = L \mathbf{Q} +
N(\mathbf{Q})$ with a linear stiff operator $L$, it applies to the frozen-drift limiting QNL
operator `L = qnlLimitFrozenDriftOp ... c_ref` paired with an arbitrary nonlinear explicit
differential operator `N` acting solely on the concentration equation
(`(N u).2.1 = 0 ∧ (N u).2.2 = 0`, such as the exact nonlinear drift correction). Without assuming
stiff accuracy, invertible implicit diagonal entries enforce both discrete quasi-neutral algebraic
constraints at the final internal stage `X_last = X (Fin.last s)` for arbitrary initial data `q₀`
(coinciding with the step update $\mathbf{Q}^{n+1}$ when `T.IsStifflyAccurate`, whereas on
non-stiffly-accurate tableaux such as `IMEX-H(2,2,2)` it applies to internal stages rather than
the quadrature step readout). The full nonlinear semi-implicit system (`eq_imex`) with distinct
`(qE, qI)` stage fluxes and stiffly accurate step output is covered by
`qnl_imex_ap_constraint_preservation` and
`qnl_imex_ap_constraint_preservation_of_firstColZero`. -/
theorem qnl_imex_ap_constraint_preservation_of_isDAEStageSolution {T : IMEXButcherTableau (s + 1)}
    (hDIRK : T.IsDIRKExplicit) {dt : ℝ} (hdt : dt ≠ 0)
    (hDiag : ∀ i : Fin (s + 1), T.implicit.matrix i i ≠ 0)
    {coeff : AdimPnpCoeff} {B_V : V →ₗ[ℝ] V} {L_VC : V →ₗ[ℝ] V} {L_QC : V →ₗ[ℝ] Q}
    {L_Phi : Φ →ₗ[ℝ] Φ} {B_Phi : Q →ₗ[ℝ] Φ} {H_V : V → Φ →ₗ[ℝ] V} {H_Q : V → Φ →ₗ[ℝ] Q}
    {c_ref : V} {N : (V × Q × Φ) → (V × Q × Φ)}
    (hNalg : ∀ u, (N u).2.1 = 0 ∧ (N u).2.2 = 0)
    {q₀ : V × Q × Φ} {X : Fin (s + 1) → V × Q × Φ}
    (hDAE : T.IsDAEStageSolution (qnlLimitMassOp B_V)
      (qnlLimitFrozenDriftOp coeff L_VC L_QC L_Phi B_Phi H_V H_Q c_ref) N dt q₀ X) :
    let X_last := X (Fin.last s)
    coeff.dHat • L_QC X_last.1 + H_Q (coeff.dTilde • c_ref) X_last.2.2 = 0 ∧
    L_Phi X_last.2.2 = B_Phi X_last.2.1 := by
  have hadd := (isDAEStageSolution_iff_additive_flux T (qnlLimitMassOp B_V)
    (qnlLimitFrozenDriftOp coeff L_VC L_QC L_Phi B_Phi H_V H_Q c_ref) N dt q₀ X).mp hDAE
  have hAlgSum : ∀ i : Fin (s + 1),
      (∑ j : Fin (s + 1), T.implicit.matrix i j •
        (coeff.dHat • L_QC (X j).1 + H_Q (coeff.dTilde • c_ref) (X j).2.2)) = 0 ∧
      (∑ j : Fin (s + 1), T.implicit.matrix i j • (L_Phi (X j).2.2 - B_Phi (X j).2.1)) = 0 := by
    intro i
    have hi := hadd i
    have h21 := congrArg (fun x : V × Q × Φ ↦ x.2.1) hi
    have h22 := congrArg (fun x : V × Q × Φ ↦ x.2.2) hi
    simp only [qnlLimitMassOp_apply, qnlLimitFrozenDriftOp_apply, qnlLimitOperator,
      Prod.fst_add, Prod.snd_add, Prod.smul_snd, Prod.smul_fst,
      Prod.snd_sum, Prod.fst_sum, hNalg, Finset.sum_const_zero, smul_zero, add_zero,
      zero_add] at h21 h22
    constructor
    · have hs : dt • ∑ j : Fin (s + 1), T.implicit.matrix i j •
          (coeff.dHat • L_QC (X j).1 + H_Q (coeff.dTilde • c_ref) (X j).2.2) = 0 := by
        have hneg : -(dt • ∑ j : Fin (s + 1), T.implicit.matrix i j •
            (coeff.dHat • L_QC (X j).1 + H_Q (coeff.dTilde • c_ref) (X j).2.2)) = 0 := by
          simpa only [smul_neg, Finset.sum_neg_distrib, neg_neg] using h21.symm
        exact neg_eq_zero.mp hneg
      exact (smul_eq_zero.mp hs).resolve_left hdt
    · have hs : dt • ∑ j : Fin (s + 1), T.implicit.matrix i j •
          (L_Phi (X j).2.2 - B_Phi (X j).2.1) = 0 := by
        simpa only [sub_eq_neg_add] using h22.symm
      exact (smul_eq_zero.mp hs).resolve_left hdt
  exact ⟨eq_zero_of_lower_triangular_sum_eq_zero hDIRK.1 hDiag (fun m ↦ (hAlgSum m).1) (Fin.last s),
    sub_eq_zero.mp
      (eq_zero_of_lower_triangular_sum_eq_zero hDIRK.1 hDiag (fun m ↦ (hAlgSum m).2) (Fin.last s))⟩

end AsymptoticPreservingQnl

/-! ### 3. Concrete IMEX-RK Butcher Tableaux I1–I6 (`lines 451–555`) -/

section ConcreteTableaux

/-! #### I1: `IMEX-H(2,2,2)` (`lines 451–466`) -/

/-- The 2-stage second-order SDIRK IMEX-RK tableau `IMEX-H(2,2,2)` (`lines 451–466`) pairing
Heun's explicit method with the 2-stage diagonal midpoint implicit method. -/
def imexH222Tableau : IMEXButcherTableau 2 where
  implicit :=
    { matrix := Matrix.of fun i j ↦ if i = j then 1 / 2 else 0
      weights := fun _ ↦ 1 / 2
      nodes := fun _ ↦ 1 / 2 }
  explicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with | 1, 0 => 1 | _, _ => 0
      weights := fun _ ↦ 1 / 2
      nodes := fun i ↦ match i.1 with | 0 => 0 | _ => 1 }

theorem imexH222Tableau_isDIRKExplicit : imexH222Tableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;> fin_cases i <;> fin_cases j <;>
    simp_all [imexH222Tableau]

theorem imexH222Tableau_implicit_isNodeConsistent : imexH222Tableau.implicit.IsNodeConsistent := by
  intro i; fin_cases i <;> simp [imexH222Tableau]

theorem imexH222Tableau_explicit_isNodeConsistent : imexH222Tableau.explicit.IsNodeConsistent := by
  intro i; fin_cases i <;> simp [Fin.sum_univ_two, imexH222Tableau]

theorem imexH222Tableau_isIMEXOrderTwo : imexH222Tableau.IsIMEXOrderTwo := by
  rw [IMEXButcherTableau.isIMEXOrderTwo_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_two]
  norm_num [imexH222Tableau]

theorem imexH222Tableau_not_implicit_isStifflyAccurate :
    ¬ imexH222Tableau.implicit.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]
  intro h
  have h0 := h 0
  norm_num [imexH222Tableau] at h0

/-- Determinant of the stability pencil of `imexH222Tableau.implicit`:
`det(I_2 - z A) = (1 - z/2)^2`. -/
theorem imexH222Tableau_implicit_stabilityPencil_det (z : ℂ) :
    (imexH222Tableau.implicit.stabilityPencil z).det = (1 - z / 2) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [imexH222Tableau, sq]
  ring

/-- Explicit `(1, 1)`-Padé stability function `R(z) = (1 + z / 2) / (1 - z / 2)` for
`imexH222Tableau.implicit` at `z ≠ 2`. -/
theorem imexH222Tableau_implicit_stabilityFunction {z : ℂ} (hz : z ≠ 2) :
    imexH222Tableau.implicit.stabilityFunction z = (1 + z / 2) / (1 - z / 2) := by
  have h12 : 1 - z / 2 ≠ 0 := fun h0 ↦ hz (by linear_combination -2 * h0)
  have hdet : (imexH222Tableau.implicit.stabilityPencil z).det ≠ 0 := by
    rw [imexH222Tableau_implicit_stabilityPencil_det]
    exact pow_ne_zero 2 h12
  rw [imexH222Tableau.implicit.stabilityFunction_eq_det_div hdet,
    imexH222Tableau_implicit_stabilityPencil_det, Matrix.det_fin_two]
  simp only [Matrix.add_apply, ButcherTableau.stabilityPencil_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.one_apply, ButcherTableau.complexWeights_apply, smul_eq_mul,
    imexH222Tableau]
  norm_num
  field_simp [h12]
  ring

/-- The implicit part of `IMEX-H(2,2,2)` is $A$-stable (`line 465`). -/
theorem imexH222Tableau_implicit_isAStable : imexH222Tableau.implicit.IsAStable := by
  intro z hz
  have h12 : 1 - z / 2 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  have hdet : (imexH222Tableau.implicit.stabilityPencil z).det ≠ 0 := by
    rw [imexH222Tableau_implicit_stabilityPencil_det]
    exact pow_ne_zero 2 h12
  refine ⟨hdet, ?_⟩
  have hz2 : z ≠ 2 := fun h ↦ by subst h; norm_num at hz
  rw [imexH222Tableau_implicit_stabilityFunction hz2, norm_div, div_le_one (norm_pos_iff.mpr h12)]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
    Complex.add_im, Complex.sub_im, Complex.one_im, Complex.div_ofNat_im]
  nlinarith

/-! #### I2: `IMEX-SA(2,2,2)` (`lines 467–481`) -/

/-- Stiffly accurate L-stable parameter $\gamma = (2 - \sqrt{2}) / 2$ (`lines 481, 483`). -/
def saGamma : ℝ :=
  (2 - Real.sqrt 2) / 2

theorem saGamma_sq : saGamma ^ 2 - 2 * saGamma + 1 / 2 = 0 := by
  rw [saGamma]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linarith [show ((2 - Real.sqrt 2) / 2) ^ 2 = 1 - Real.sqrt 2 + Real.sqrt 2 ^ 2 / 4 by ring]

theorem saGamma_pos : 0 < saGamma := by
  rw [saGamma]
  have hlt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem saGamma_lt_one : saGamma < 1 := by
  rw [saGamma]
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- The 2-stage stiffly accurate IMEX-RK tableau `IMEX-SA(2,2,2)` (`lines 467–481`) with
$\gamma = (2 - \sqrt{2}) / 2$. -/
def imexSA222Tableau : IMEXButcherTableau 2 where
  implicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with
        | 0, 0 => saGamma | 1, 0 => 1 - saGamma | 1, 1 => saGamma | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 1 - saGamma | _ => saGamma
      nodes := fun i ↦ match i.1 with | 0 => saGamma | _ => 1 }
  explicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with | 1, 0 => 1 / (2 * saGamma) | _, _ => 0
      weights := fun _ ↦ 1 / 2
      nodes := fun i ↦ match i.1 with | 0 => 0 | _ => 1 }

theorem imexSA222Tableau_isDIRKExplicit : imexSA222Tableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;> fin_cases i <;> fin_cases j <;>
    simp_all [imexSA222Tableau]

theorem imexSA222Tableau_implicit_isNodeConsistent :
    imexSA222Tableau.implicit.IsNodeConsistent := by
  intro i; fin_cases i <;> simp [Fin.sum_univ_two, imexSA222Tableau]

theorem imexSA222Tableau_implicit_isStifflyAccurate :
    imexSA222Tableau.implicit.IsStifflyAccurate := by
  intro j; fin_cases j <;> rfl

theorem imexSA222Tableau_implicit_isOrderTwo : imexSA222Tableau.implicit.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, imexSA222Tableau]
  constructor
  · ring
  · linear_combination -saGamma_sq

theorem imexSA222Tableau_explicit_isOrderTwo : imexSA222Tableau.explicit.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_two]
  norm_num [imexSA222Tableau]

theorem imexSA222Tableau_isIMEXOrderOne : imexSA222Tableau.IsIMEXOrderOne :=
  ⟨imexSA222Tableau_implicit_isOrderTwo.isOrderOne,
    imexSA222Tableau_explicit_isOrderTwo.isOrderOne⟩

/-- Determinant of the stability pencil of `imexSA222Tableau.implicit`:
`det(I_2 - z A) = (1 - γ z)^2`. -/
theorem imexSA222Tableau_implicit_stabilityPencil_det (z : ℂ) :
    (imexSA222Tableau.implicit.stabilityPencil z).det = (1 - (saGamma : ℂ) * z) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [imexSA222Tableau, sq]
  ring

/-- Rational stability function `R(z) = (1 + (1 - 2γ) z) / (1 - γ z)^2` for
`imexSA222Tableau.implicit` on the closed left half-plane `z.re ≤ 0`. -/
theorem imexSA222Tableau_implicit_stabilityFunction {z : ℂ} (hz : z.re ≤ 0) :
    imexSA222Tableau.implicit.stabilityFunction z =
      (1 + (1 - 2 * (saGamma : ℂ)) * z) / (1 - (saGamma : ℂ) * z) ^ 2 := by
  have hg_pos := saGamma_pos
  have h1g : 1 - (saGamma : ℂ) * z ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp at hre
    nlinarith
  have hdet : (imexSA222Tableau.implicit.stabilityPencil z).det ≠ 0 := by
    rw [imexSA222Tableau_implicit_stabilityPencil_det]
    exact pow_ne_zero 2 h1g
  rw [imexSA222Tableau.implicit.stabilityFunction_eq_det_div hdet,
    imexSA222Tableau_implicit_stabilityPencil_det, Matrix.det_fin_two]
  simp only [Matrix.add_apply, ButcherTableau.stabilityPencil_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.one_apply, ButcherTableau.complexWeights_apply, smul_eq_mul,
    imexSA222Tableau]
  norm_num
  congr 1
  ring

/-- The implicit part of `IMEX-SA(2,2,2)` is $A$-stable (`line 468`). -/
theorem imexSA222Tableau_implicit_isAStable : imexSA222Tableau.implicit.IsAStable := by
  intro z hz
  have hg_pos := saGamma_pos
  have hg_sq := saGamma_sq
  have h1g : 1 - (saGamma : ℂ) * z ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp at hre
    nlinarith
  have hdet : (imexSA222Tableau.implicit.stabilityPencil z).det ≠ 0 := by
    rw [imexSA222Tableau_implicit_stabilityPencil_det]
    exact pow_ne_zero 2 h1g
  refine ⟨hdet, ?_⟩
  rw [imexSA222Tableau_implicit_stabilityFunction hz, norm_div,
    div_le_one (norm_pos_iff.mpr (pow_ne_zero 2 h1g)),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, sq, Complex.normSq_mul, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.one_im,
    Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
  have hdiff :
      ((1 - saGamma * z.re - 0 * z.im) * (1 - saGamma * z.re - 0 * z.im) +
        (0 - (saGamma * z.im + 0 * z.re)) * (0 - (saGamma * z.im + 0 * z.re))) *
      ((1 - saGamma * z.re - 0 * z.im) * (1 - saGamma * z.re - 0 * z.im) +
        (0 - (saGamma * z.im + 0 * z.re)) * (0 - (saGamma * z.im + 0 * z.re))) -
      ((1 + ((1 - 2 * saGamma) * z.re - (0 - 2 * 0) * z.im)) *
          (1 + ((1 - 2 * saGamma) * z.re - (0 - 2 * 0) * z.im)) +
        (0 + ((1 - 2 * saGamma) * z.im + (0 - 2 * 0) * z.re)) *
          (0 + ((1 - 2 * saGamma) * z.im + (0 - 2 * 0) * z.re))) =
      -2 * z.re + 4 * saGamma ^ 2 * z.re ^ 2 -
        4 * saGamma ^ 3 * z.re * (z.re ^ 2 + z.im ^ 2) +
        saGamma ^ 4 * (z.re ^ 2 + z.im ^ 2) ^ 2 -
        2 * (saGamma ^ 2 - 2 * saGamma + 1 / 2) * (z.re ^ 2 + z.im ^ 2) := by
    ring
  rw [hg_sq] at hdiff
  have hnonneg : 0 ≤ -2 * z.re + 4 * saGamma ^ 2 * z.re ^ 2 -
      4 * saGamma ^ 3 * z.re * (z.re ^ 2 + z.im ^ 2) +
      saGamma ^ 4 * (z.re ^ 2 + z.im ^ 2) ^ 2 := by
    have h1 : 0 ≤ -2 * z.re := by linarith
    have h2 : 0 ≤ 4 * saGamma ^ 2 * z.re ^ 2 := by positivity
    have h3 : 0 ≤ -4 * saGamma ^ 3 * z.re * (z.re ^ 2 + z.im ^ 2) := by
      have : 0 ≤ (-z.re) * (4 * saGamma ^ 3 * (z.re ^ 2 + z.im ^ 2)) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    have h4 : 0 ≤ saGamma ^ 4 * (z.re ^ 2 + z.im ^ 2) ^ 2 := by positivity
    linarith
  linarith

/-- The implicit part of `IMEX-SA(2,2,2)` is $L$-stable (`lines 468, 481`). -/
theorem imexSA222Tableau_implicit_isLStable : imexSA222Tableau.implicit.IsLStable := by
  refine ⟨imexSA222Tableau_implicit_isAStable,
    imexSA222Tableau.implicit.tendsto_stabilityFunction_cobounded_zero ?_
      ⟨Fin.last 1, imexSA222Tableau_implicit_isStifflyAccurate⟩⟩
  rw [Matrix.det_fin_two]
  simp only [imexSA222Tableau, Matrix.of_apply, Fin.val_zero, Fin.val_one, zero_mul, sub_zero]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero saGamma_pos.ne' saGamma_pos.ne')

/-! #### I3: `CK(3,3,2)` (`lines 482–497`) -/

/-- The 3-stage globally stiffly accurate (GSA) Carpenter–Kennedy IMEX-RK tableau `CK(3,3,2)`
(`lines 482–497`) with $\gamma = (2 - \sqrt{2}) / 2$. -/
def ck332Tableau : IMEXButcherTableau 3 where
  implicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 0 => 2 / 3 - saGamma | 1, 1 => saGamma
        | 2, 0 => 1 / 4 - saGamma / 2 | 2, 1 => 3 / 4 - 3 * saGamma / 2 | 2, 2 => saGamma
        | _, _ => 0
      weights := fun i ↦ match i.1 with
        | 0 => 1 / 4 - saGamma / 2 | 1 => 3 / 4 - 3 * saGamma / 2 | _ => saGamma
      nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 2 / 3 | _ => 1 }
  explicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 0 => 2 / 3 | 2, 0 => 1 / 4 | 2, 1 => 3 / 4 | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 1 / 4 | 1 => 3 / 4 | _ => 0
      nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 2 / 3 | _ => 1 }

theorem ck332Tableau_isDIRKExplicit : ck332Tableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;> fin_cases i <;> fin_cases j <;>
    simp_all [ck332Tableau]

theorem ck332Tableau_hasSharedNodes : ck332Tableau.HasSharedNodes := rfl

theorem ck332Tableau_isStifflyAccurate : ck332Tableau.IsStifflyAccurate := by
  rw [IMEXButcherTableau.isStifflyAccurate_iff, ButcherTableau.isStifflyAccurate_iff,
    ButcherTableau.isStifflyAccurate_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> rfl

theorem ck332Tableau_explicit_isNodeConsistent : ck332Tableau.explicit.IsNodeConsistent := by
  intro i
  fin_cases i <;>
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, ck332Tableau,
      Matrix.of_apply] <;>
    norm_num

theorem ck332Tableau_explicit_isOrderTwo : ck332Tableau.explicit.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, ck332Tableau]
  norm_num

/-- Exact row sums `(0, 2/3, 1 - γ)` and weight sum `1 - γ` of the printed `CK(3,3,2)` implicit
tableau (`lines 491–496`). -/
theorem ck332Tableau_implicit_sums :
    (∑ j : Fin 3, ck332Tableau.implicit.matrix 0 j = 0) ∧
    (∑ j : Fin 3, ck332Tableau.implicit.matrix 1 j = 2 / 3) ∧
    (∑ j : Fin 3, ck332Tableau.implicit.matrix 2 j = 1 - saGamma) ∧
    (∑ i : Fin 3, ck332Tableau.implicit.weights i = 1 - saGamma) ∧
    (∑ i : Fin 3, ck332Tableau.implicit.weights i * ck332Tableau.implicit.nodes i = 1 / 2) := by
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, ck332Tableau,
    Matrix.of_apply]
  refine ⟨by norm_num, by ring, by ring, by ring, by ring⟩

theorem ck332Tableau_implicit_stabilityPencil_det (z : ℂ) :
    (ck332Tableau.implicit.stabilityPencil z).det = (1 - (saGamma : ℂ) * z) ^ 2 := by
  rw [Matrix.det_fin_three]
  simp [ck332Tableau, sq]
  ring

/-! #### I4: `IMEX-SSP2(3,3,2)` (`lines 499–514`) -/

/-- The 3-stage second-order IMEX-RK tableau `IMEX-SSP2(3,3,2)` (`lines 499–514`). -/
def imexSSP2332Tableau : IMEXButcherTableau 3 where
  implicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with
        | 0, 0 => 1 / 4 | 1, 1 => 1 / 4
        | 2, 0 => 1 / 3 | 2, 1 => 1 / 3 | 2, 2 => 1 / 3 | _, _ => 0
      weights := fun _ ↦ 1 / 3
      nodes := fun i ↦ match i.1 with | 0 => 1 / 4 | 1 => 1 / 4 | _ => 1 }
  explicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 0 => 1 / 2 | 2, 0 => 1 / 2 | 2, 1 => 1 / 2 | _, _ => 0
      weights := fun _ ↦ 1 / 3
      nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | _ => 1 }

theorem imexSSP2332Tableau_isDIRKExplicit : imexSSP2332Tableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;> fin_cases i <;> fin_cases j <;>
    simp_all [imexSSP2332Tableau]

theorem imexSSP2332Tableau_implicit_isNodeConsistent :
    imexSSP2332Tableau.implicit.IsNodeConsistent := by
  intro i
  fin_cases i <;>
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, imexSSP2332Tableau,
      Matrix.of_apply] <;>
    norm_num

theorem imexSSP2332Tableau_explicit_isNodeConsistent :
    imexSSP2332Tableau.explicit.IsNodeConsistent := by
  intro i
  fin_cases i <;>
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, imexSSP2332Tableau,
      Matrix.of_apply] <;>
    norm_num

theorem imexSSP2332Tableau_implicit_isStifflyAccurate :
    imexSSP2332Tableau.implicit.IsStifflyAccurate := by
  intro j; fin_cases j <;> rfl

theorem imexSSP2332Tableau_isIMEXOrderTwo : imexSSP2332Tableau.IsIMEXOrderTwo := by
  rw [IMEXButcherTableau.isIMEXOrderTwo_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, imexSSP2332Tableau]
  norm_num

/-- Determinant of the stability pencil of `imexSSP2332Tableau.implicit`:
`det(I_3 - z A) = (1 - z/4)^2 (1 - z/3)`. -/
theorem imexSSP2332Tableau_implicit_stabilityPencil_det (z : ℂ) :
    (imexSSP2332Tableau.implicit.stabilityPencil z).det = (1 - z / 4) ^ 2 * (1 - z / 3) := by
  rw [Matrix.det_fin_three]
  simp [imexSSP2332Tableau, sq]
  ring

/-- Rational stability function `R(z) = (1 + z / 6 - 5 z^2 / 48) / ((1 - z / 4)^2 (1 - z / 3))` for
`imexSSP2332Tableau.implicit` when `z ≠ 4` and `z ≠ 3`. -/
theorem imexSSP2332Tableau_implicit_stabilityFunction {z : ℂ} (hz4 : z ≠ 4) (hz3 : z ≠ 3) :
    imexSSP2332Tableau.implicit.stabilityFunction z =
      (1 + z / 6 - 5 * z ^ 2 / 48) / ((1 - z / 4) ^ 2 * (1 - z / 3)) := by
  have h14 : 1 - z / 4 ≠ 0 := fun h0 ↦ hz4 (by linear_combination -4 * h0)
  have h13 : 1 - z / 3 ≠ 0 := fun h0 ↦ hz3 (by linear_combination -3 * h0)
  have hdet : (imexSSP2332Tableau.implicit.stabilityPencil z).det ≠ 0 := by
    rw [imexSSP2332Tableau_implicit_stabilityPencil_det]
    exact mul_ne_zero (pow_ne_zero 2 h14) h13
  rw [imexSSP2332Tableau.implicit.stabilityFunction_eq_det_div hdet,
    imexSSP2332Tableau_implicit_stabilityPencil_det, Matrix.det_fin_three]
  simp only [Matrix.add_apply, ButcherTableau.stabilityPencil_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.one_apply, ButcherTableau.complexWeights_apply, smul_eq_mul,
    imexSSP2332Tableau]
  norm_num
  congr 1
  ring

/-- The implicit part of `IMEX-SSP2(3,3,2)` is $A$-stable (and $L$-stable). -/
theorem imexSSP2332Tableau_implicit_isAStable : imexSSP2332Tableau.implicit.IsAStable := by
  intro z hz
  have h14 : 1 - z / 4 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; linarith
  have h13 : 1 - z / 3 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; linarith
  have hdet : (imexSSP2332Tableau.implicit.stabilityPencil z).det ≠ 0 := by
    rw [imexSSP2332Tableau_implicit_stabilityPencil_det]
    exact mul_ne_zero (pow_ne_zero 2 h14) h13
  have hz4 : z ≠ 4 := fun h ↦ by subst h; norm_num at hz
  have hz3 : z ≠ 3 := fun h ↦ by subst h; norm_num at hz
  refine ⟨hdet, ?_⟩
  rw [imexSSP2332Tableau_implicit_stabilityFunction hz4 hz3, norm_div,
    div_le_one (norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero 2 h14) h13)),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, pow_two (1 - z / 4), Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, pow_two z]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.add_im, Complex.sub_im,
    Complex.one_im, Complex.div_ofNat_im, Complex.mul_im]
  have hdiff :
      (((1 - z.re / 4) * (1 - z.re / 4) + (0 - z.im / 4) * (0 - z.im / 4)) *
        ((1 - z.re / 4) * (1 - z.re / 4) + (0 - z.im / 4) * (0 - z.im / 4))) *
        ((1 - z.re / 3) * (1 - z.re / 3) + (0 - z.im / 3) * (0 - z.im / 3)) -
      ((1 + z.re / 6 -
            (5 * (z.re * z.re - z.im * z.im) - 0 * (z.re * z.im + z.im * z.re)) / 48) *
          (1 + z.re / 6 -
            (5 * (z.re * z.re - z.im * z.im) - 0 * (z.re * z.im + z.im * z.re)) / 48) +
        (0 + z.im / 6 -
            (5 * (z.re * z.im + z.im * z.re) + 0 * (z.re * z.re - z.im * z.im)) / 48) *
          (0 + z.im / 6 -
            (5 * (z.re * z.im + z.im * z.re) + 0 * (z.re * z.re - z.im * z.im)) / 48)) =
      (-2 * z.re) +
      (4 / 3) * z.re ^ 2 +
      (-z.re) * ((2 / 9) * z.im ^ 2 + (11 / 1152) * z.im ^ 4 + (7 / 18) * z.re ^ 2 +
        (11 / 576) * z.re ^ 2 * z.im ^ 2 + (11 / 1152) * z.re ^ 4) +
      (1 / 12) * z.re ^ 2 * z.im ^ 2 +
      (1 / 768) * z.re ^ 2 * z.im ^ 4 +
      (11 / 144) * z.re ^ 4 +
      (1 / 768) * z.re ^ 4 * z.im ^ 2 +
      (1 / 2304) * z.re ^ 6 +
      (1 / 144) * z.im ^ 4 +
      (1 / 2304) * z.im ^ 6 := by
    ring
  have hnonneg :
      0 ≤ (-2 * z.re) +
        (4 / 3) * z.re ^ 2 +
        (-z.re) * ((2 / 9) * z.im ^ 2 + (11 / 1152) * z.im ^ 4 + (7 / 18) * z.re ^ 2 +
          (11 / 576) * z.re ^ 2 * z.im ^ 2 + (11 / 1152) * z.re ^ 4) +
        (1 / 12) * z.re ^ 2 * z.im ^ 2 +
        (1 / 768) * z.re ^ 2 * z.im ^ 4 +
        (11 / 144) * z.re ^ 4 +
        (1 / 768) * z.re ^ 4 * z.im ^ 2 +
        (1 / 2304) * z.re ^ 6 +
        (1 / 144) * z.im ^ 4 +
        (1 / 2304) * z.im ^ 6 := by
    have h1 : 0 ≤ -2 * z.re := by linarith
    have h2 : 0 ≤ (4 / 3) * z.re ^ 2 := by positivity
    have h3 : 0 ≤ (-z.re) * ((2 / 9) * z.im ^ 2 + (11 / 1152) * z.im ^ 4 +
        (7 / 18) * z.re ^ 2 + (11 / 576) * z.re ^ 2 * z.im ^ 2 + (11 / 1152) * z.re ^ 4) :=
      mul_nonneg (by linarith) (by positivity)
    have h4 : 0 ≤ (1 / 12) * z.re ^ 2 * z.im ^ 2 + (1 / 768) * z.re ^ 2 * z.im ^ 4 +
        (11 / 144) * z.re ^ 4 + (1 / 768) * z.re ^ 4 * z.im ^ 2 + (1 / 2304) * z.re ^ 6 +
        (1 / 144) * z.im ^ 4 + (1 / 2304) * z.im ^ 6 := by
      positivity
    linarith
  linarith

/-- The implicit part of `IMEX-SSP2(3,3,2)` is $L$-stable. -/
theorem imexSSP2332Tableau_implicit_isLStable : imexSSP2332Tableau.implicit.IsLStable := by
  refine ⟨imexSSP2332Tableau_implicit_isAStable,
    imexSSP2332Tableau.implicit.tendsto_stabilityFunction_cobounded_zero ?_
      ⟨Fin.last 2, imexSSP2332Tableau_implicit_isStifflyAccurate⟩⟩
  rw [Matrix.det_fin_three]
  simp only [imexSSP2332Tableau, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

/-! #### I5: `IMEX-SSP3(4,3,3)` (`lines 516–535`) -/

/-- The 4-stage third-order IMEX-RK tableau `IMEX-SSP3(4,3,3)` (`lines 516–535`) with the
paper's 14-digit decimal parameters $\alpha, \beta, \eta$ (`line 534`). -/
def imexSSP3433Tableau : IMEXButcherTableau 4 where
  implicit :=
    let α : ℝ := 24169426078821 / 10 ^ 14
    let β : ℝ := 6042356519705 / 10 ^ 14
    let η : ℝ := 12915286960590 / 10 ^ 14
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with
        | 0, 0 => α
        | 1, 0 => -α | 1, 1 => α
        | 2, 1 => 1 - α | 2, 2 => α
        | 3, 0 => β | 3, 1 => η | 3, 2 => 1 / 2 - α - β - η | 3, 3 => α
        | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 6 | 2 => 1 / 6 | _ => 2 / 3
      nodes := fun i ↦ match i.1 with | 0 => α | 1 => 0 | 2 => 1 | _ => 1 / 2 }
  explicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with
        | 2, 1 => 1 | 3, 1 => 1 / 4 | 3, 2 => 1 / 4 | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 6 | 2 => 1 / 6 | _ => 2 / 3
      nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 0 | 2 => 1 | _ => 1 / 2 }

theorem imexSSP3433Tableau_isDIRKExplicit : imexSSP3433Tableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;> fin_cases i <;> fin_cases j <;>
    simp_all [imexSSP3433Tableau]

theorem imexSSP3433Tableau_implicit_isNodeConsistent :
    imexSSP3433Tableau.implicit.IsNodeConsistent := by
  intro i
  fin_cases i <;>
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      imexSSP3433Tableau, Matrix.of_apply] <;>
    norm_num

theorem imexSSP3433Tableau_explicit_isNodeConsistent :
    imexSSP3433Tableau.explicit.IsNodeConsistent := by
  intro i
  fin_cases i <;>
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      imexSSP3433Tableau, Matrix.of_apply] <;>
    norm_num

theorem imexSSP3433Tableau_isIMEXOrderTwo : imexSSP3433Tableau.IsIMEXOrderTwo := by
  rw [IMEXButcherTableau.isIMEXOrderTwo_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    imexSSP3433Tableau]
  norm_num

theorem imexSSP3433Tableau_explicit_isOrderThree : imexSSP3433Tableau.explicit.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    imexSSP3433Tableau]
  norm_num

/-- Strict `< 10 ^ (-9 : ℝ)` bound on the truncated decimal cubic order-3 residual
`∑_{i,j} b_i a_{ij} c_j - 1/6` of `imexSSP3433Tableau.implicit`. -/
theorem imexSSP3433Tableau_implicit_cubic_residual_lt :
    |(∑ i : Fin 4, ∑ j : Fin 4,
      imexSSP3433Tableau.implicit.weights i * imexSSP3433Tableau.implicit.matrix i j *
        imexSSP3433Tableau.implicit.nodes j) - 1 / 6| < (10 : ℝ) ^ (-9 : ℤ) := by
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    imexSSP3433Tableau]
  norm_num

/-! #### I6: `SI-IMEX(4,4,3)` (`lines 536–555`) -/

/-- The 4-stage third-order stiffly accurate IMEX-RK tableau `SI-IMEX(4,4,3)` (`lines 536–555`)
with the paper's 10–12 digit decimal parameters (`line 554`). -/
def siImex443Tableau : IMEXButcherTableau 4 where
  implicit :=
    let α : ℝ := 1208496649176 / 10 ^ 12
    let β : ℝ := 717933260754 / 10 ^ 12
    let η : ℝ := -644363170684 / 10 ^ 12
    let γ : ℝ := 435866521508 / 10 ^ 12
    let μ : ℝ := 282066739245 / 10 ^ 12
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with
        | 0, 0 => γ
        | 1, 1 => γ
        | 2, 1 => μ | 2, 2 => γ
        | 3, 1 => α | 3, 2 => η | 3, 3 => γ
        | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 0 | 1 => α | 2 => η | _ => γ
      nodes := fun i ↦ match i.1 with | 0 => γ | 1 => γ | 2 => β | _ => 1 }
  explicit :=
    let α : ℝ := 1208496649176 / 10 ^ 12
    let β : ℝ := 717933260754 / 10 ^ 12
    let δ : ℝ := 1243893189 / 10 ^ 9
    let η : ℝ := -644363170684 / 10 ^ 12
    let γ : ℝ := 435866521508 / 10 ^ 12
    let ξ : ℝ := -5259599287 / 10 ^ 10
    let ζ : ℝ := 6304125582 / 10 ^ 10
    let τ : ℝ := 7865807402 / 10 ^ 10
    let θ : ℝ := -4169932983 / 10 ^ 10
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 0 => γ
        | 2, 0 => δ | 2, 1 => ξ
        | 3, 0 => ζ | 3, 1 => τ | 3, 2 => θ
        | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 0 | 1 => α | 2 => η | _ => γ
      nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => γ | 2 => β | _ => 1 }

theorem siImex443Tableau_isDIRKExplicit : siImex443Tableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;> fin_cases i <;> fin_cases j <;>
    simp_all [siImex443Tableau]

theorem siImex443Tableau_implicit_isStifflyAccurate :
    siImex443Tableau.implicit.IsStifflyAccurate := by
  intro j; fin_cases j <;> rfl

theorem siImex443Tableau_weights_eq :
    siImex443Tableau.implicit.weights = siImex443Tableau.explicit.weights := rfl

theorem siImex443Tableau_sharedNodes_succ (i : Fin 3) :
    siImex443Tableau.implicit.nodes i.succ = siImex443Tableau.explicit.nodes i.succ := by
  fin_cases i <;> rfl

theorem siImex443Tableau_implicit_isOrderOne : siImex443Tableau.implicit.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    siImex443Tableau]
  norm_num

/-- Strict `< 10 ^ (-9 : ℝ)` bounds on the truncated decimal node-consistency residuals of
`siImex443Tableau`. -/
theorem siImex443Tableau_node_residuals_lt :
    (∀ i : Fin 4,
      |siImex443Tableau.implicit.nodes i - ∑ j : Fin 4, siImex443Tableau.implicit.matrix i j| <
        (10 : ℝ) ^ (-9 : ℤ)) ∧
    (∀ i : Fin 4,
      |siImex443Tableau.explicit.nodes i - ∑ j : Fin 4, siImex443Tableau.explicit.matrix i j| <
        (10 : ℝ) ^ (-9 : ℤ)) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;>
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      siImex443Tableau, Matrix.of_apply] <;>
    norm_num

/-- Strict `< 10 ^ (-9 : ℝ)` bounds on the truncated decimal second- and third-order residuals of
`siImex443Tableau`. -/
theorem siImex443Tableau_order_residuals_lt :
    |(∑ i : Fin 4, siImex443Tableau.implicit.weights i * siImex443Tableau.implicit.nodes i) -
        1 / 2| < (10 : ℝ) ^ (-9 : ℤ) ∧
    |(∑ i : Fin 4, siImex443Tableau.explicit.weights i * siImex443Tableau.explicit.nodes i) -
        1 / 2| < (10 : ℝ) ^ (-9 : ℤ) ∧
    |(∑ i : Fin 4, siImex443Tableau.implicit.weights i * siImex443Tableau.implicit.nodes i ^ 2) -
        1 / 3| < (10 : ℝ) ^ (-9 : ℤ) ∧
    |(∑ i : Fin 4, siImex443Tableau.explicit.weights i * siImex443Tableau.explicit.nodes i ^ 2) -
        1 / 3| < (10 : ℝ) ^ (-9 : ℤ) ∧
    |(∑ i : Fin 4, ∑ j : Fin 4,
        siImex443Tableau.implicit.weights i * siImex443Tableau.implicit.matrix i j *
          siImex443Tableau.implicit.nodes j) - 1 / 6| < (10 : ℝ) ^ (-9 : ℤ) ∧
    |(∑ i : Fin 4, ∑ j : Fin 4,
        siImex443Tableau.explicit.weights i * siImex443Tableau.explicit.matrix i j *
          siImex443Tableau.explicit.nodes j) - 1 / 6| < (10 : ℝ) ^ (-9 : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      siImex443Tableau] <;>
    norm_num

/-- Concrete instantiation of the Asymptotic Preserving QNL constraint preservation theorem on
`IMEX-SA(2,2,2)` (I2), `IMEX-SSP2(3,3,2)` (I4), and `SI-IMEX(4,4,3)` (I6). -/
theorem concrete_tableaux_ap_hypotheses :
    (imexSA222Tableau.IsDIRKExplicit ∧ imexSA222Tableau.implicit.IsStifflyAccurate ∧
      ∀ i : Fin 2, imexSA222Tableau.implicit.matrix i i ≠ 0) ∧
    (imexSSP2332Tableau.IsDIRKExplicit ∧ imexSSP2332Tableau.implicit.IsStifflyAccurate ∧
      ∀ i : Fin 3, imexSSP2332Tableau.implicit.matrix i i ≠ 0) ∧
    (siImex443Tableau.IsDIRKExplicit ∧ siImex443Tableau.implicit.IsStifflyAccurate ∧
      ∀ i : Fin 4, siImex443Tableau.implicit.matrix i i ≠ 0) := by
  refine ⟨⟨imexSA222Tableau_isDIRKExplicit, imexSA222Tableau_implicit_isStifflyAccurate, ?_⟩,
    ⟨imexSSP2332Tableau_isDIRKExplicit, imexSSP2332Tableau_implicit_isStifflyAccurate, ?_⟩,
    ⟨siImex443Tableau_isDIRKExplicit, siImex443Tableau_implicit_isStifflyAccurate, ?_⟩⟩
  · intro i; fin_cases i <;> exact saGamma_pos.ne'
  · intro i; fin_cases i <;> norm_num [imexSSP2332Tableau]
  · intro i; fin_cases i <;> norm_num [siImex443Tableau]

/-- Non-degenerate, non-stationary, ill-prepared-data witness for
`qnl_imex_ap_constraint_preservation` on `IMEX-SSP2(3,3,2)` (`imexSSP2332Tableau`, I4) with
identity mass/stiffness operators and bilinear Coulomb drift $H_V(w)\phi = H_Q(w)\phi = w\phi$. -/
theorem exists_nonstationary_qnl_imex_ap_solution :
    ∃ (coeff : AdimPnpCoeff) (B_V L_VC L_QC L_Phi B_Phi : ℝ →ₗ[ℝ] ℝ)
      (H_V H_Q : ℝ → ℝ →ₗ[ℝ] ℝ) (dt : ℝ) (q₀ : ℝ × ℝ × ℝ)
      (qE qI : Fin 3 → ℝ × ℝ × ℝ),
      B_V = LinearMap.id ∧ L_VC = LinearMap.id ∧ L_QC = LinearMap.id ∧
      L_Phi = LinearMap.id ∧ B_Phi = LinearMap.id ∧
      (∀ w φ : ℝ, H_V w φ = w * φ) ∧ (∀ w φ : ℝ, H_Q w φ = w * φ) ∧
      imexSSP2332Tableau.IsDIRKExplicit ∧ dt ≠ 0 ∧
      imexSSP2332Tableau.implicit.IsStifflyAccurate ∧
      (∀ i : Fin 3, imexSSP2332Tableau.implicit.matrix i i ≠ 0) ∧
      IsImexFluxStageSolution imexSSP2332Tableau (qnlLimitMassOp B_V)
        (qnlLimitOperator coeff L_VC L_QC L_Phi B_Phi H_V H_Q) dt q₀ qE qI ∧
      qE 0 = q₀ ∧
      coeff.dHat • L_QC q₀.1 + H_Q (coeff.dTilde • q₀.1) q₀.2.2 ≠ 0 ∧
      L_Phi q₀.2.2 ≠ B_Phi q₀.2.1 ∧ (qI (Fin.last 2)).1 ≠ q₀.1 ∧
      H_Q (coeff.dTilde • (qE (Fin.last 2)).1) (qI (Fin.last 2)).2.2 ≠ 0 ∧
      IsImexFluxStepUpdate imexSSP2332Tableau (qnlLimitMassOp B_V)
        (qnlLimitOperator coeff L_VC L_QC L_Phi B_Phi H_V H_Q) dt q₀ qE qI
        (qI (Fin.last 2)) ∧
      coeff.dHat • L_QC (qI (Fin.last 2)).1 +
        H_Q (coeff.dTilde • (qE (Fin.last 2)).1) (qI (Fin.last 2)).2.2 = 0 ∧
      L_Phi (qI (Fin.last 2)).2.2 = B_Phi (qI (Fin.last 2)).2.1 := by
  let coeff : AdimPnpCoeff :=
    ⟨3, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let idL : ℝ →ₗ[ℝ] ℝ := LinearMap.id
  let H : ℝ → ℝ →ₗ[ℝ] ℝ := fun w ↦ w • idL
  let q₀ : ℝ × ℝ × ℝ := (1, 99, -42)
  let qE : Fin 3 → ℝ × ℝ × ℝ := ![(1, 99, -42), (13 / 19, 0, 0), (7 / 19, 0, 0)]
  let qI : Fin 3 → ℝ × ℝ × ℝ :=
    ![(16 / 19, -8 / 19, -8 / 19), (16 / 19, -8 / 13, -8 / 13), (44 / 95, -22 / 35, -22 / 35)]
  have hdt : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hDiag : ∀ i : Fin 3, imexSSP2332Tableau.implicit.matrix i i ≠ 0 :=
    concrete_tableaux_ap_hypotheses.2.1.2.2
  have hX : IsImexFluxStageSolution imexSSP2332Tableau (qnlLimitMassOp idL)
      (qnlLimitOperator coeff idL idL idL idL H H) (1 / 2) q₀ qE qI := by
    rw [isImexFluxStageSolution_iff_univ_of_isDIRKExplicit imexSSP2332Tableau_isDIRKExplicit]
    intro i; fin_cases i <;> constructor <;> ext <;>
      simp [Fin.sum_univ_three, imexSSP2332Tableau, qnlLimitOperator,
        idL, H, q₀, qE, qI, coeff, AdimPnpCoeff.dTilde_def, AdimPnpCoeff.dHat_def] <;> norm_num
  have hAP := qnl_imex_ap_constraint_preservation imexSSP2332Tableau_isDIRKExplicit hdt
    imexSSP2332Tableau_implicit_isStifflyAccurate hDiag hX
  refine ⟨coeff, idL, idL, idL, idL, idL, H, H, 1 / 2, q₀, qE, qI,
    rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, imexSSP2332Tableau_isDIRKExplicit, hdt,
    imexSSP2332Tableau_implicit_isStifflyAccurate, hDiag, hX, rfl, ?_, ?_, ?_, ?_,
    hAP.1, hAP.2.1, hAP.2.2⟩ <;>
    simp [idL, H, q₀, qE, qI, coeff, AdimPnpCoeff.dTilde_def, AdimPnpCoeff.dHat_def] <;> norm_num

/-- Non-degenerate, non-stationary, ill-prepared-data witness for
`qnl_imex_ap_constraint_preservation_of_firstColZero` on `ars111Tableau` with identity
mass/stiffness operators and bilinear Coulomb drift $H_V(w)\phi = H_Q(w)\phi = w\phi$. -/
theorem exists_nonstationary_qnl_imex_ap_solution_of_firstColZero :
    ∃ (coeff : AdimPnpCoeff) (B_V L_VC L_QC L_Phi B_Phi : ℝ →ₗ[ℝ] ℝ)
      (H_V H_Q : ℝ → ℝ →ₗ[ℝ] ℝ) (dt : ℝ) (q₀ : ℝ × ℝ × ℝ)
      (qE qI : Fin 2 → ℝ × ℝ × ℝ),
      B_V = LinearMap.id ∧ L_VC = LinearMap.id ∧ L_QC = LinearMap.id ∧
      L_Phi = LinearMap.id ∧ B_Phi = LinearMap.id ∧
      (∀ w φ : ℝ, H_V w φ = w * φ) ∧ (∀ w φ : ℝ, H_Q w φ = w * φ) ∧
      ars111Tableau.IsDIRKExplicit ∧ dt ≠ 0 ∧ ars111Tableau.implicit.IsStifflyAccurate ∧
      ars111Tableau.implicit.matrix 0 0 = 0 ∧ ars111Tableau.explicit.matrix 1 0 ≠ 0 ∧
      (∀ i : Fin 1, ars111Tableau.implicit.matrix i.succ 0 = 0) ∧
      (∀ i : Fin 1, ars111Tableau.implicit.matrix i.succ i.succ ≠ 0) ∧
      IsImexFluxStageSolution ars111Tableau (qnlLimitMassOp B_V)
        (qnlLimitOperator coeff L_VC L_QC L_Phi B_Phi H_V H_Q) dt q₀ qE qI ∧
      qE 0 = q₀ ∧
      coeff.dHat • L_QC q₀.1 + H_Q (coeff.dTilde • q₀.1) q₀.2.2 ≠ 0 ∧
      L_Phi q₀.2.2 ≠ B_Phi q₀.2.1 ∧ (qI (Fin.last 1)).1 ≠ q₀.1 ∧
      H_Q (coeff.dTilde • (qE (Fin.last 1)).1) (qI (Fin.last 1)).2.2 ≠ 0 ∧
      IsImexFluxStepUpdate ars111Tableau (qnlLimitMassOp B_V)
        (qnlLimitOperator coeff L_VC L_QC L_Phi B_Phi H_V H_Q) dt q₀ qE qI (qI (Fin.last 1)) ∧
      coeff.dHat • L_QC (qI (Fin.last 1)).1 +
        H_Q (coeff.dTilde • (qE (Fin.last 1)).1) (qI (Fin.last 1)).2.2 = 0 ∧
      L_Phi (qI (Fin.last 1)).2.2 = B_Phi (qI (Fin.last 1)).2.1 := by
  let coeff : AdimPnpCoeff :=
    ⟨3, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let idL : ℝ →ₗ[ℝ] ℝ := LinearMap.id
  let H : ℝ → ℝ →ₗ[ℝ] ℝ := fun w ↦ w • idL
  let q₀ : ℝ × ℝ × ℝ := (1, 99, -42)
  let qE : Fin 2 → ℝ × ℝ × ℝ := ![(1, 99, -42), (1 / 4, 0, 0)]
  let qI : Fin 2 → ℝ × ℝ × ℝ := ![(1, -1 / 2, -1 / 2), (4 / 7, -8 / 7, -8 / 7)]
  have hdt : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hcol0 : ∀ i : Fin 1, ars111Tableau.implicit.matrix i.succ 0 = 0 := by
    intro i; fin_cases i; exact ars111Tableau_implicit_matrix_one_zero
  have hdiag : ∀ i : Fin 1, ars111Tableau.implicit.matrix i.succ i.succ ≠ 0 := by
    intro i; fin_cases i; simp
  have hX : IsImexFluxStageSolution ars111Tableau (qnlLimitMassOp idL)
      (qnlLimitOperator coeff idL idL idL idL H H) (1 / 2) q₀ qE qI := by
    rw [isImexFluxStageSolution_iff_univ_of_isDIRKExplicit ars111Tableau_isDIRKExplicit]
    intro i; fin_cases i <;> constructor <;> ext <;>
      simp [Fin.sum_univ_two, qnlLimitOperator,
        idL, H, q₀, qE, qI, coeff, AdimPnpCoeff.dTilde_def, AdimPnpCoeff.dHat_def] <;> norm_num
  have hAP := qnl_imex_ap_constraint_preservation_of_firstColZero ars111Tableau_isDIRKExplicit hdt
    ars111Tableau_isStifflyAccurate.1 hcol0 hdiag hX
  refine ⟨coeff, idL, idL, idL, idL, idL, H, H, 1 / 2, q₀, qE, qI,
    rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ars111Tableau_isDIRKExplicit, hdt,
    ars111Tableau_isStifflyAccurate.1, ars111Tableau_implicit_matrix_zero_zero, by simp,
    hcol0, hdiag, hX, rfl, ?_, ?_, ?_, ?_, hAP.1, hAP.2.1, hAP.2.2⟩ <;>
    simp [idL, H, q₀, qE, qI, coeff, AdimPnpCoeff.dTilde_def, AdimPnpCoeff.dHat_def] <;> norm_num

/-- Non-degenerate, non-stationary, ill-prepared-data witness for
`qnl_imex_ap_constraint_preservation_of_isDAEStageSolution` on `IMEX-H(2,2,2)`
(`imexH222Tableau`, I1) with identity mass/stiffness operators, frozen-drift operator
`qnlLimitFrozenDriftOp`, and nonzero nonlinear explicit drift correction
$N(c, q, \phi) = (H_V(\widehat{D} c_{\mathrm{ref}})\phi - H_V(\widehat{D} c)\phi, 0, 0)$. -/
theorem exists_nonstationary_qnl_imex_dae_ap_solution :
    ∃ (coeff : AdimPnpCoeff) (B_V L_VC L_QC L_Phi B_Phi : ℝ →ₗ[ℝ] ℝ)
      (H_V H_Q : ℝ → ℝ →ₗ[ℝ] ℝ) (N : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ))
      (c_ref dt : ℝ) (q₀ : ℝ × ℝ × ℝ) (X : Fin 2 → ℝ × ℝ × ℝ),
      B_V = LinearMap.id ∧ L_VC = LinearMap.id ∧ L_QC = LinearMap.id ∧
      L_Phi = LinearMap.id ∧ B_Phi = LinearMap.id ∧
      (∀ w φ : ℝ, H_V w φ = w * φ) ∧ (∀ w φ : ℝ, H_Q w φ = w * φ) ∧
      imexH222Tableau.IsDIRKExplicit ∧ dt ≠ 0 ∧
      (∀ i : Fin 2, imexH222Tableau.implicit.matrix i i ≠ 0) ∧
      (∀ u, (N u).2.1 = 0 ∧ (N u).2.2 = 0) ∧
      imexH222Tableau.IsDAEStageSolution (qnlLimitMassOp B_V)
        (qnlLimitFrozenDriftOp coeff L_VC L_QC L_Phi B_Phi H_V H_Q c_ref) N dt q₀ X ∧
      coeff.dHat • L_QC q₀.1 + H_Q (coeff.dTilde • c_ref) q₀.2.2 ≠ 0 ∧
      L_Phi q₀.2.2 ≠ B_Phi q₀.2.1 ∧ (N (X 0)).1 ≠ 0 ∧ (N (X 1)).1 ≠ 0 ∧
      (X (Fin.last 1)).1 ≠ q₀.1 ∧
      H_Q (coeff.dTilde • c_ref) (X (Fin.last 1)).2.2 ≠ 0 ∧
      coeff.dHat • L_QC (X (Fin.last 1)).1 +
        H_Q (coeff.dTilde • c_ref) (X (Fin.last 1)).2.2 = 0 ∧
      L_Phi (X (Fin.last 1)).2.2 = B_Phi (X (Fin.last 1)).2.1 := by
  let coeff : AdimPnpCoeff :=
    ⟨3, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let idL : ℝ →ₗ[ℝ] ℝ := LinearMap.id
  let H : ℝ → ℝ →ₗ[ℝ] ℝ := fun w ↦ w • idL
  let c_ref : ℝ := 1
  let N : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) :=
    fun u ↦ (H (coeff.dHat • c_ref) u.2.2 - H (coeff.dHat • u.1) u.2.2, 0, 0)
  let q₀ : ℝ × ℝ × ℝ := (3, 99, -42)
  let X : Fin 2 → ℝ × ℝ × ℝ := ![(2, -1, -1), (22 / 9, -11 / 9, -11 / 9)]
  have hdt : (2 / 3 : ℝ) ≠ 0 := by norm_num
  have hDiag : ∀ i : Fin 2, imexH222Tableau.implicit.matrix i i ≠ 0 := by
    intro i; fin_cases i <;> norm_num [imexH222Tableau]
  have hNalg : ∀ u, (N u).2.1 = 0 ∧ (N u).2.2 = 0 := fun _ ↦ ⟨rfl, rfl⟩
  have hDAE : imexH222Tableau.IsDAEStageSolution (qnlLimitMassOp idL)
      (qnlLimitFrozenDriftOp coeff idL idL idL idL H H c_ref) N (2 / 3) q₀ X := by
    rw [isDAEStageSolution_iff_additive_flux]
    intro i; fin_cases i <;> ext <;>
      simp [Fin.sum_univ_two, imexH222Tableau, qnlLimitOperator,
        idL, H, c_ref, N, q₀, X, coeff, AdimPnpCoeff.dTilde_def, AdimPnpCoeff.dHat_def] <;> norm_num
  have hAP := qnl_imex_ap_constraint_preservation_of_isDAEStageSolution
    imexH222Tableau_isDIRKExplicit hdt hDiag hNalg hDAE
  refine ⟨coeff, idL, idL, idL, idL, idL, H, H, N, c_ref, 2 / 3, q₀, X,
    rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, imexH222Tableau_isDIRKExplicit, hdt,
    hDiag, hNalg, hDAE, ?_, ?_, ?_, ?_, ?_, ?_, hAP.1, hAP.2⟩ <;>
    simp [idL, H, c_ref, N, q₀, X, coeff, AdimPnpCoeff.dTilde_def,
      AdimPnpCoeff.dHat_def] <;> norm_num

end ConcreteTableaux

/-! ### 4. Standard Decoupled Time Discretization (`eq:serial`, `eq:serial1`, `lines 557–573`) -/

section StandardDecoupledScheme

variable {V Φ : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Φ] [Module ℝ Φ]

/-- Standard decoupled time-stepping equations (`eq:serial` and `eq:serial1`, `lines 564–571`):
1. Solve the discrete Poisson equation
   $\varepsilon L_\Phi \Phi^n = B_\Phi (m_+^{-1} c_+^n - m_-^{-1} c_-^n)$ for $\Phi^n$;
2. Solve the decoupled trapezoidal drift-diffusion equations for $c_\pm^{n+1}$:
   $B_V c_\pm^{n+1} = B_V c_\pm^n - \frac{1}{2} \Delta t D_\pm (L_V \pm G[\Phi^n]) c_\pm^{n+1} -
   \frac{1}{2} \Delta t D_\pm (L_V \pm G[\Phi^n]) c_\pm^n$. -/
def IsDecoupledStandardStep (coeff : AdimPnpCoeff) (B_V : V →ₗ[ℝ] V) (B_Phi : V →ₗ[ℝ] Φ)
    (L_V : V →ₗ[ℝ] V) (L_Phi : Φ →ₗ[ℝ] Φ) (G : Φ → V →ₗ[ℝ] V) (dt : ℝ)
    (cPlus_n cMinus_n : V) (phi_n : Φ) (cPlus_next cMinus_next : V) : Prop :=
  coeff.eps • L_Phi phi_n =
    B_Phi (coeff.mPlus⁻¹ • cPlus_n - coeff.mMinus⁻¹ • cMinus_n) ∧
  B_V cPlus_next = B_V cPlus_n -
    ((1 / 2) * dt * coeff.dPlus) • (L_V + G phi_n) cPlus_next -
    ((1 / 2) * dt * coeff.dPlus) • (L_V + G phi_n) cPlus_n ∧
  B_V cMinus_next = B_V cMinus_n -
    ((1 / 2) * dt * coeff.dMinus) • (L_V - G phi_n) cMinus_next -
    ((1 / 2) * dt * coeff.dMinus) • (L_V - G phi_n) cMinus_n

/-- Definitional characterization of `IsDecoupledStandardStep`. -/
theorem isDecoupledStandardStep_def (coeff : AdimPnpCoeff) (B_V : V →ₗ[ℝ] V) (B_Phi : V →ₗ[ℝ] Φ)
    (L_V : V →ₗ[ℝ] V) (L_Phi : Φ →ₗ[ℝ] Φ) (G : Φ → V →ₗ[ℝ] V) (dt : ℝ)
    (cPlus_n cMinus_n : V) (phi_n : Φ) (cPlus_next cMinus_next : V) :
    IsDecoupledStandardStep coeff B_V B_Phi L_V L_Phi G dt cPlus_n cMinus_n phi_n
      cPlus_next cMinus_next =
      (coeff.eps • L_Phi phi_n =
        B_Phi (coeff.mPlus⁻¹ • cPlus_n - coeff.mMinus⁻¹ • cMinus_n) ∧
      B_V cPlus_next = B_V cPlus_n -
        ((1 / 2) * dt * coeff.dPlus) • (L_V + G phi_n) cPlus_next -
        ((1 / 2) * dt * coeff.dPlus) • (L_V + G phi_n) cPlus_n ∧
      B_V cMinus_next = B_V cMinus_n -
        ((1 / 2) * dt * coeff.dMinus) • (L_V - G phi_n) cMinus_next -
        ((1 / 2) * dt * coeff.dMinus) • (L_V - G phi_n) cMinus_n) :=
  rfl

@[simp, grind =]
theorem isDecoupledStandardStep_iff {coeff : AdimPnpCoeff} {B_V : V →ₗ[ℝ] V} {B_Phi : V →ₗ[ℝ] Φ}
    {L_V : V →ₗ[ℝ] V} {L_Phi : Φ →ₗ[ℝ] Φ} {G : Φ → V →ₗ[ℝ] V} {dt : ℝ}
    {cPlus_n cMinus_n : V} {phi_n : Φ} {cPlus_next cMinus_next : V} :
    IsDecoupledStandardStep coeff B_V B_Phi L_V L_Phi G dt cPlus_n cMinus_n phi_n
      cPlus_next cMinus_next ↔
      coeff.eps • L_Phi phi_n =
        B_Phi (coeff.mPlus⁻¹ • cPlus_n - coeff.mMinus⁻¹ • cMinus_n) ∧
      B_V cPlus_next = B_V cPlus_n -
        ((1 / 2) * dt * coeff.dPlus) • (L_V + G phi_n) cPlus_next -
        ((1 / 2) * dt * coeff.dPlus) • (L_V + G phi_n) cPlus_n ∧
      B_V cMinus_next = B_V cMinus_n -
        ((1 / 2) * dt * coeff.dMinus) • (L_V - G phi_n) cMinus_next -
        ((1 / 2) * dt * coeff.dMinus) • (L_V - G phi_n) cMinus_n :=
  Iff.rfl

/-- Equivalence of `IsDecoupledStandardStep` with the decoupled linear-system formulation
$(B_V + \frac{1}{2}\Delta t D_\pm (L_V \pm G[\Phi^n])) c_\pm^{n+1} =
(B_V - \frac{1}{2}\Delta t D_\pm (L_V \pm G[\Phi^n])) c_\pm^n$. -/
theorem isDecoupledStandardStep_iff_linearSystem (coeff : AdimPnpCoeff) (B_V : V →ₗ[ℝ] V)
    (B_Phi : V →ₗ[ℝ] Φ) (L_V : V →ₗ[ℝ] V) (L_Phi : Φ →ₗ[ℝ] Φ) (G : Φ → V →ₗ[ℝ] V) (dt : ℝ)
    (cPlus_n cMinus_n : V) (phi_n : Φ) (cPlus_next cMinus_next : V) :
    IsDecoupledStandardStep coeff B_V B_Phi L_V L_Phi G dt cPlus_n cMinus_n phi_n
      cPlus_next cMinus_next ↔
      coeff.eps • L_Phi phi_n =
        B_Phi (coeff.mPlus⁻¹ • cPlus_n - coeff.mMinus⁻¹ • cMinus_n) ∧
      (B_V + ((1 / 2) * dt * coeff.dPlus) • (L_V + G phi_n)) cPlus_next =
        (B_V - ((1 / 2) * dt * coeff.dPlus) • (L_V + G phi_n)) cPlus_n ∧
      (B_V + ((1 / 2) * dt * coeff.dMinus) • (L_V - G phi_n)) cMinus_next =
        (B_V - ((1 / 2) * dt * coeff.dMinus) • (L_V - G phi_n)) cMinus_n := by
  rw [isDecoupledStandardStep_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, sub_eq_add_neg]
    constructor
    · intro h; rw [h]; module
    · intro h
      set B1 := (1 / 2 * dt * coeff.dPlus) • (L_V cPlus_next + (G phi_n) cPlus_next)
      set B2 := (1 / 2 * dt * coeff.dPlus) • (L_V cPlus_n + (G phi_n) cPlus_n)
      calc
        B_V cPlus_next = (B_V cPlus_next + B1) + -B1 := (add_neg_cancel_right _ _).symm
        _ = (B_V cPlus_n + -B2) + -B1 := by rw [h]
        _ = B_V cPlus_n + -B1 + -B2 := by module
  · simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, sub_eq_add_neg]
    constructor
    · intro h; rw [h]; module
    · intro h
      set B1 := (1 / 2 * dt * coeff.dMinus) • (L_V cMinus_next + -(G phi_n) cMinus_next)
      set B2 := (1 / 2 * dt * coeff.dMinus) • (L_V cMinus_n + -(G phi_n) cMinus_n)
      calc
        B_V cMinus_next = (B_V cMinus_next + B1) + -B1 := (add_neg_cancel_right _ _).symm
        _ = (B_V cMinus_n + -B2) + -B1 := by rw [h]
        _ = B_V cMinus_n + -B1 + -B2 := by module

end StandardDecoupledScheme

end Papers.arxiv_2511_07964
