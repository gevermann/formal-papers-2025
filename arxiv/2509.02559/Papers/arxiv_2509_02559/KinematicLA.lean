module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aguinaldo Fraddosio, Celeste Lasorella,
   Mario Daniele Piccioni, Elio Sacco, "Limit Analysis Approach for Optimal Reinforcement Design
   of Masonry Structures: the Weak Reinforcement Concept", arXiv:2509.02559,
   https://arxiv.org/abs/2509.02559v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02559.LimitAnalysis
public import Papers.arxiv_2509_02559.PolyhedralLP

/-!
# Kinematic Limit Analysis and Strong LP Duality

Kinematic limit analysis (`KLA`), strong polyhedral linear programming duality against repaired
static limit analysis (`SLA2`), and non-associative fixed-point theorems for two-dimensional
reinforced masonry assemblies, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), following Section 4.2 of Fraddosio, Lasorella, Piccioni, and Sacco (*Limit
Analysis Approach for Optimal Reinforcement Design of Masonry Structures: the Weak Reinforcement
Concept*, `arXiv:2509.02559`).

## Main declarations

* **KLA and SLA2 optimality formulations**:
  `Papers.arxiv_2509_02559.IsSLA2Optimal`, `Papers.arxiv_2509_02559.klaObjective`,
  `Papers.arxiv_2509_02559.klaIterObjective`, `Papers.arxiv_2509_02559.IsKLAIterFeasible`,
  `Papers.arxiv_2509_02559.IsKLAIterOptimal`,
  `Papers.arxiv_2509_02559.IsAssociativeKLAFeasible`,
  `Papers.arxiv_2509_02559.isAssociativeKLAFeasible_iff_iter`,
  `Papers.arxiv_2509_02559.IsAssociativeKLAOptimal`.
* **Unified mixed-LP reduction operators and duality helpers**:
  `Papers.arxiv_2509_02559.genMat1`, `Papers.arxiv_2509_02559.genMat2`,
  `Papers.arxiv_2509_02559.genRhs`, `Papers.arxiv_2509_02559.genCost`,
  `Papers.arxiv_2509_02559.genDualVec`, `Papers.arxiv_2509_02559.klaRowMat`,
  `Papers.arxiv_2509_02559.genMixPrimalFeasible_iff`,
  `Papers.arxiv_2509_02559.genMixDualFeasible_sla2_iff`,
  `Papers.arxiv_2509_02559.genIter_optimal_exists_dual`,
  `Papers.arxiv_2509_02559.genIter_optimal_of_mcp`,
  `Papers.arxiv_2509_02559.kla_weak_duality`.
* **Strong LP duality and non-associative KLA fixed-point theorems**:
  `Papers.arxiv_2509_02559.kla_assoc_sla2_strong_duality_of_feasible`,
  `Papers.arxiv_2509_02559.kla_assoc_sla2_strong_duality_of_bddBelow`,
  `Papers.arxiv_2509_02559.kla_assoc_sla2_strong_duality_of_sla2_bddAbove`,
  `Papers.arxiv_2509_02559.assocKLA_bddBelow_of_sla2Feasible`,
  `Papers.arxiv_2509_02559.sla2_bddAbove_of_assocKLAFeasible`,
  `Papers.arxiv_2509_02559.sInf_klaObjective_eq_sSup_sla2_of_feasible`,
  `Papers.arxiv_2509_02559.assocKLA_le_of_sla2`,
  `Papers.arxiv_2509_02559.assocKLAOptimal_of_sla2`,
  `Papers.arxiv_2509_02559.sla2Optimal_of_assocKLA`,
  `Papers.arxiv_2509_02559.isUnilateralMCPSolution_of_assoc_kla_sla2_optimal`,
  `Papers.arxiv_2509_02559.klaIter_optimal_exists_dual`,
  `Papers.arxiv_2509_02559.klaIter_fixed_point_isUnilateralMCPSolution`,
  `Papers.arxiv_2509_02559.isKLAIterOptimal_of_isUnilateralMCPSolution`.

## Source correspondence

* `paper_05.tex` (`arXiv:2509.02559`), Section 4.2:
  - SLA2 optimality: `IsSLA2Optimal`.
  - Homogeneous and iterative KLA: `klaObjective`, `klaIterObjective`,
    `IsKLAIterFeasible`, `IsKLAIterOptimal`, `IsAssociativeKLAFeasible`,
    `IsAssociativeKLAOptimal`, `kla_assoc_sla2_strong_duality_of_feasible`,
    `sInf_klaObjective_eq_sSup_sla2_of_feasible`,
    `isUnilateralMCPSolution_of_assoc_kla_sla2_optimal`, `klaIter_optimal_exists_dual`,
    `klaIter_fixed_point_isUnilateralMCPSolution`, `isKLAIterOptimal_of_isUnilateralMCPSolution`.

## Formalization notes

Two formalization notes apply to Section 4.2 of `arXiv:2509.02559v1`:

1. **Support-constraint equality in iterative KLA**: Equations (29)–(31)
   (`paper_05.tex:569–604`) omit $\mathbf{D}\mathbf{U} - \mathbf{u} = \mathbf{0}$ from their
   displayed constraints, although $\mathbf{u}^{\mathrm{T}}\mathbf{V}$ appears in Eq. (29) and
   Eq. (31) assumes $\mathbf{D}\mathbf{U} = \mathbf{0}$. `IsKLAIterFeasible` includes
   $\mathbf{D}\mathbf{U} - \mathbf{u} = \mathbf{0}$ (Eq. (10), `paper_05.tex:308`) explicitly.
2. **Nonnegativity hypotheses for implicit reinforcement compatibility**: Deducing
   $\mathbf{C}\mathbf{U} \ge \mathbf{0}$ from joint kinematics requires $0 \le \widetilde{\mu}$,
   $0 \le R_y$, and vanishing distortions $\boldsymbol{\delta}_i = \mathbf{0}$ on reinforced
   interfaces, which are stated explicitly on MCP recovery theorems.
-/

public section

namespace Papers.arxiv_2509_02559

open Matrix

/-! ### SLA2 Optimality and Kinematic Limit Analysis Formulations (Section 4.2) -/

section KLAAndSLA2Defs
variable {nb ni nr nc : ℕ}

/-- Optimality for repaired SLA2: `(lam, X, V)` is SLA2 feasible and
maximizes `lam` among all SLA2 feasible triples. -/
def IsSLA2Optimal (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    (lam : ℝ) (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) : Prop :=
  IsSLA2Feasible M Fd Fl lam X V ∧
    ∀ lam' X' V', IsSLA2Feasible M Fd Fl lam' X' V' → lam' ≤ lam

/-- Definitional expansion of `IsSLA2Optimal`. -/
theorem isSLA2Optimal_def (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    (lam : ℝ) (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) :
    IsSLA2Optimal M Fd Fl lam X V =
      (IsSLA2Feasible M Fd Fl lam X V ∧
        ∀ lam' X' V', IsSLA2Feasible M Fd Fl lam' X' V' → lam' ≤ lam) := by rfl

@[simp, grind =]
theorem isSLA2Optimal_iff {M : MasonryAssembly nb ni nr nc} {Fd Fl : Fin nb × Fin 3 → ℝ}
    {lam : ℝ} {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ} :
    IsSLA2Optimal M Fd Fl lam X V ↔
      IsSLA2Feasible M Fd Fl lam X V ∧
        ∀ lam' X' V', IsSLA2Feasible M Fd Fl lam' X' V' → lam' ≤ lam := Iff.rfl

/-- Homogeneous associative KLA objective $\mathbf{U}^{\mathrm{T}}(R_y \mathbf{c} -
\mathbf{F}^d)$. -/
noncomputable def klaObjective (M : MasonryAssembly nb ni nr nc)
    (Fd U : Fin nb × Fin 3 → ℝ) : ℝ :=
  U ⬝ᵥ (M.reinforcementYield • reinfPullVec M - Fd)

/-- Definitional expansion of `klaObjective`. -/
theorem klaObjective_def (M : MasonryAssembly nb ni nr nc) (Fd U : Fin nb × Fin 3 → ℝ) :
    klaObjective M Fd U = U ⬝ᵥ (M.reinforcementYield • reinfPullVec M - Fd) := by rfl

/-- Iterative KLA objective (Eq. (31), `paper_05.tex:596–604`, for perfect constraints
$\mathbf{u} = \mathbf{0}$):
$\boldsymbol{\delta}^{\mathrm{T}}\mathbf{X}^{\star} -
(\boldsymbol{\beta}^{\star})^{\mathrm{T}}\Delta\mathbf{N}^{\mathrm{T}}\mathbf{X}^{\star} +
\mathbf{U}^{\mathrm{T}}(R_y \mathbf{c} - \mathbf{F}^d)$. -/
noncomputable def klaIterObjective (M : MasonryAssembly nb ni nr nc) (Fd : Fin nb × Fin 3 → ℝ)
    (del Xstar : Fin ni × Fin 3 → ℝ) (bstar : Fin ni × Fin 5 → ℝ)
    (U : Fin nb × Fin 3 → ℝ) : ℝ :=
  del ⬝ᵥ Xstar - bstar ⬝ᵥ ((flowDiffMatrix M)ᵀ *ᵥ Xstar) +
    U ⬝ᵥ (M.reinforcementYield • reinfPullVec M - Fd)

/-- Definitional expansion of `klaIterObjective`. -/
theorem klaIterObjective_def (M : MasonryAssembly nb ni nr nc) (Fd : Fin nb × Fin 3 → ℝ)
    (del Xstar : Fin ni × Fin 3 → ℝ) (bstar : Fin ni × Fin 5 → ℝ)
    (U : Fin nb × Fin 3 → ℝ) :
    klaIterObjective M Fd del Xstar bstar U = del ⬝ᵥ Xstar -
      bstar ⬝ᵥ ((flowDiffMatrix M)ᵀ *ᵥ Xstar) +
      U ⬝ᵥ (M.reinforcementYield • reinfPullVec M - Fd) := by rfl

/-- Feasibility for iterative KLA (Eq. (31) with Eq. (10), `paper_05.tex:308,596–604`):
$\mathbf{B}\mathbf{U} - \boldsymbol{\delta} - \mathbf{N}\boldsymbol{\beta} +
\Delta\mathbf{N}\boldsymbol{\beta}^{\star} = 0$, $\mathbf{D}\mathbf{U} - \mathbf{u} = 0$,
$\mathbf{U}^{\mathrm{T}}\mathbf{F}^\ell = 1$, and $\boldsymbol{\beta} \ge 0$. -/
def IsKLAIterFeasible (M : MasonryAssembly nb ni nr nc) (del : Fin ni × Fin 3 → ℝ)
    (u : Fin nc → ℝ) (Fl : Fin nb × Fin 3 → ℝ) (bstar : Fin ni × Fin 5 → ℝ)
    (U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ) : Prop :=
  compatMatrix M *ᵥ U - del - flowMatrix M *ᵥ b + flowDiffMatrix M *ᵥ bstar = 0 ∧
    M.constraintMat *ᵥ U - u = 0 ∧ U ⬝ᵥ Fl = 1 ∧ ∀ ik, 0 ≤ b ik

/-- Definitional expansion of `IsKLAIterFeasible`. -/
theorem isKLAIterFeasible_def (M : MasonryAssembly nb ni nr nc) (del : Fin ni × Fin 3 → ℝ)
    (u : Fin nc → ℝ) (Fl : Fin nb × Fin 3 → ℝ) (bstar : Fin ni × Fin 5 → ℝ)
    (U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ) :
    IsKLAIterFeasible M del u Fl bstar U b =
      (compatMatrix M *ᵥ U - del - flowMatrix M *ᵥ b + flowDiffMatrix M *ᵥ bstar = 0 ∧
        M.constraintMat *ᵥ U - u = 0 ∧ U ⬝ᵥ Fl = 1 ∧ ∀ ik, 0 ≤ b ik) := by rfl

@[simp, grind =]
theorem isKLAIterFeasible_iff {M : MasonryAssembly nb ni nr nc}
    {del : Fin ni × Fin 3 → ℝ} {u : Fin nc → ℝ} {Fl : Fin nb × Fin 3 → ℝ}
    {bstar : Fin ni × Fin 5 → ℝ} {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ} :
    IsKLAIterFeasible M del u Fl bstar U b ↔
      compatMatrix M *ᵥ U - del - flowMatrix M *ᵥ b + flowDiffMatrix M *ᵥ bstar = 0 ∧
        M.constraintMat *ᵥ U - u = 0 ∧ U ⬝ᵥ Fl = 1 ∧ ∀ ik, 0 ≤ b ik := Iff.rfl

/-- Optimality for iterative KLA: `(U, b)` is `IsKLAIterFeasible` and
minimizes `klaIterObjective M Fd del Xstar bstar`. -/
def IsKLAIterOptimal (M : MasonryAssembly nb ni nr nc) (Fd : Fin nb × Fin 3 → ℝ)
    (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ) (Fl : Fin nb × Fin 3 → ℝ)
    (bstar : Fin ni × Fin 5 → ℝ) (Xstar : Fin ni × Fin 3 → ℝ)
    (U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ) : Prop :=
  IsKLAIterFeasible M del u Fl bstar U b ∧
    ∀ U' b', IsKLAIterFeasible M del u Fl bstar U' b' →
      klaIterObjective M Fd del Xstar bstar U ≤ klaIterObjective M Fd del Xstar bstar U'

/-- Definitional expansion of `IsKLAIterOptimal`. -/
theorem isKLAIterOptimal_def (M : MasonryAssembly nb ni nr nc) (Fd : Fin nb × Fin 3 → ℝ)
    (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ) (Fl : Fin nb × Fin 3 → ℝ)
    (bstar : Fin ni × Fin 5 → ℝ) (Xstar : Fin ni × Fin 3 → ℝ) (U : Fin nb × Fin 3 → ℝ)
    (b : Fin ni × Fin 5 → ℝ) :
    IsKLAIterOptimal M Fd del u Fl bstar Xstar U b =
      (IsKLAIterFeasible M del u Fl bstar U b ∧
        ∀ U' b', IsKLAIterFeasible M del u Fl bstar U' b' →
          klaIterObjective M Fd del Xstar bstar U ≤
            klaIterObjective M Fd del Xstar bstar U') := by rfl

@[simp, grind =]
theorem isKLAIterOptimal_iff {M : MasonryAssembly nb ni nr nc}
    {Fd : Fin nb × Fin 3 → ℝ} {del : Fin ni × Fin 3 → ℝ} {u : Fin nc → ℝ}
    {Fl : Fin nb × Fin 3 → ℝ} {bstar : Fin ni × Fin 5 → ℝ} {Xstar : Fin ni × Fin 3 → ℝ}
    {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ} :
    IsKLAIterOptimal M Fd del u Fl bstar Xstar U b ↔
      IsKLAIterFeasible M del u Fl bstar U b ∧
        ∀ U' b', IsKLAIterFeasible M del u Fl bstar U' b' →
          klaIterObjective M Fd del Xstar bstar U ≤ klaIterObjective M Fd del Xstar bstar U' :=
  Iff.rfl

/-- Homogeneous associative KLA feasibility: $\mathbf{B}\mathbf{U} - \mathbf{N}\boldsymbol{\beta}
= 0$, $\mathbf{D}\mathbf{U} = 0$, $\mathbf{U}^{\mathrm{T}}\mathbf{F}^\ell = 1$, and
$\boldsymbol{\beta} \ge 0$. -/
def IsAssociativeKLAFeasible (M : MasonryAssembly nb ni nr nc)
    (Fl U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ) : Prop :=
  compatMatrix M *ᵥ U - flowMatrix M *ᵥ b = 0 ∧
    M.constraintMat *ᵥ U = 0 ∧ U ⬝ᵥ Fl = 1 ∧ ∀ ik, 0 ≤ b ik

/-- Definitional expansion of `IsAssociativeKLAFeasible`. -/
theorem isAssociativeKLAFeasible_def (M : MasonryAssembly nb ni nr nc)
    (Fl U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ) :
    IsAssociativeKLAFeasible M Fl U b =
      (compatMatrix M *ᵥ U - flowMatrix M *ᵥ b = 0 ∧
        M.constraintMat *ᵥ U = 0 ∧ U ⬝ᵥ Fl = 1 ∧ ∀ ik, 0 ≤ b ik) := by rfl

@[simp, grind =]
theorem isAssociativeKLAFeasible_iff {M : MasonryAssembly nb ni nr nc}
    {Fl U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ} :
    IsAssociativeKLAFeasible M Fl U b ↔
      compatMatrix M *ᵥ U - flowMatrix M *ᵥ b = 0 ∧
        M.constraintMat *ᵥ U = 0 ∧ U ⬝ᵥ Fl = 1 ∧ ∀ ik, 0 ≤ b ik := Iff.rfl

/-- Equivalence between `IsAssociativeKLAFeasible` and `IsKLAIterFeasible` at `(0, 0, 0)`. -/
theorem isAssociativeKLAFeasible_iff_iter (M : MasonryAssembly nb ni nr nc)
    (Fl U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ) :
    IsAssociativeKLAFeasible M Fl U b ↔ IsKLAIterFeasible M 0 0 Fl 0 U b := by
  simp only [isAssociativeKLAFeasible_iff (M := M), isKLAIterFeasible_iff, sub_zero,
    Matrix.mulVec_zero, add_zero]

/-- Optimality for homogeneous associative KLA: `(U, b)` is `IsAssociativeKLAFeasible` and
minimizes `klaObjective M Fd`. -/
def IsAssociativeKLAOptimal (M : MasonryAssembly nb ni nr nc)
    (Fd Fl U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ) : Prop :=
  IsAssociativeKLAFeasible M Fl U b ∧
    ∀ U' b', IsAssociativeKLAFeasible M Fl U' b' → klaObjective M Fd U ≤ klaObjective M Fd U'

/-- Definitional expansion of `IsAssociativeKLAOptimal`. -/
theorem isAssociativeKLAOptimal_def (M : MasonryAssembly nb ni nr nc)
    (Fd Fl U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ) :
    IsAssociativeKLAOptimal M Fd Fl U b =
      (IsAssociativeKLAFeasible M Fl U b ∧
        ∀ U' b', IsAssociativeKLAFeasible M Fl U' b' →
          klaObjective M Fd U ≤ klaObjective M Fd U') := by rfl

@[simp, grind =]
theorem isAssociativeKLAOptimal_iff {M : MasonryAssembly nb ni nr nc}
    {Fd Fl U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ} :
    IsAssociativeKLAOptimal M Fd Fl U b ↔
      IsAssociativeKLAFeasible M Fl U b ∧
        ∀ U' b', IsAssociativeKLAFeasible M Fl U' b' →
          klaObjective M Fd U ≤ klaObjective M Fd U' := Iff.rfl

end KLAAndSLA2Defs

/-! ### Unified Polyhedral LP Reduction for KLA and TPE -/

section GenericLP
variable {nb ni nr nc : ℕ}

/-- Pulling back a uniform yielded reinforcement force vector along `reinfMatrix M` yields
`M.reinforcementYield • reinfPullVec M`. -/
theorem reinfMatrix_transpose_mulVec_const (M : MasonryAssembly nb ni nr nc) :
    (reinfMatrix M)ᵀ *ᵥ (fun _ ↦ M.reinforcementYield) =
      M.reinforcementYield • reinfPullVec M := by
  have hc : (fun _ : Fin nr ↦ M.reinforcementYield) =
      M.reinforcementYield • (fun _ : Fin nr ↦ (1 : ℝ)) := by ext r; simp
  rw [hc, Matrix.mulVec_smul, ← reinfPullVec_def]

/-- Pulling back the yielded reinforcement wrench `reinfWrench M (fun _ ↦ M.reinforcementYield)`
along `compatMatrix M` yields `M.reinforcementYield • reinfPullVec M`. -/
theorem compatMatrix_transpose_reinfWrench_const (M : MasonryAssembly nb ni nr nc) :
    (compatMatrix M)ᵀ *ᵥ reinfWrench M (fun _ ↦ M.reinforcementYield) =
      M.reinforcementYield • reinfPullVec M := by
  rw [← reinfMatrix_transpose_mulVec_eq M, reinfMatrix_transpose_mulVec_const M]

/-- Fixed-point compatibility reduction: at `bstar = b`, the iterative compatibility equation
reduces to the dilatant compatibility equation. -/
theorem compat_sub_dilatancy (M : MasonryAssembly nb ni nr nc)
    {del : Fin ni × Fin 3 → ℝ} {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ}
    (hB : compatMatrix M *ᵥ U - del - flowMatrix M *ᵥ b + flowDiffMatrix M *ᵥ b = 0) :
    compatMatrix M *ᵥ U - del - dilatancyMatrix M *ᵥ b = 0 := by
  have hs : flowMatrix M *ᵥ b - flowDiffMatrix M *ᵥ b = dilatancyMatrix M *ᵥ b := by
    rw [flowDiffMatrix_def, Matrix.sub_mulVec, sub_sub_cancel]
  rw [← hB, ← hs]; abel

/-- Converse fixed-point compatibility rewrite expressing dilatant compatibility in iterative
form at `bstar = b`. -/
theorem compat_sub_flow_add_flowDiff (M : MasonryAssembly nb ni nr nc)
    {del : Fin ni × Fin 3 → ℝ} {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ}
    (hB : compatMatrix M *ᵥ U - del - dilatancyMatrix M *ᵥ b = 0) :
    compatMatrix M *ᵥ U - del - flowMatrix M *ᵥ b + flowDiffMatrix M *ᵥ b = 0 := by
  have hs : flowMatrix M *ᵥ b - flowDiffMatrix M *ᵥ b = dilatancyMatrix M *ᵥ b := by
    rw [flowDiffMatrix_def, Matrix.sub_mulVec, sub_sub_cancel]
  rw [← hB, ← hs]; abel

/-- Assembly of a `IsUnilateralMCPSolution` with yielded reinforcements
`fun _ ↦ M.reinforcementYield` from fixed-point primal-dual optimality conditions. -/
theorem unilateralMCP_of_fixedPoint (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (lam : ℝ) (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ)
    (U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ)
    (hB : compatMatrix M *ᵥ U - del - dilatancyMatrix M *ᵥ b = 0)
    (hD : M.constraintMat *ᵥ U - u = 0) (hb : ∀ ik, 0 ≤ b ik)
    (heq : (compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V +
      M.reinforcementYield • reinfPullVec M - (Fd + lam • Fl) = 0)
    (hNX : ∀ ik, ((flowMatrix M)ᵀ *ᵥ X) ik ≤ 0) (hcomp : b ⬝ᵥ ((flowMatrix M)ᵀ *ᵥ X) = 0)
    (hdil : 0 ≤ M.dilatancyCoeff) (hRy : 0 ≤ M.reinforcementYield)
    (hdel : ∀ r : Fin nr, ∀ c : Fin 3, del ((M.reinforcements r).interface, c) = 0) :
    IsUnilateralMCPSolution M Fd Fl del u lam U b X V (fun _ ↦ M.reinforcementYield) := by
  have hkin := isKinematicallyCompatible_of_nonneg_dilatancy M del u U b hB hD hb hdil hdel
  have hstat : IsStaticallyAdmissible M Fd Fl lam X V (fun _ ↦ M.reinforcementYield) :=
    (isStaticallyAdmissible_iff).mpr
      ⟨by rw [reinfMatrix_transpose_mulVec_const]; exact heq, hNX, fun _ ↦ by simp⟩
  exact (isUnilateralMCPSolution_iff).mpr
    ⟨(isMCPSolution_iff).mpr ⟨hkin, hstat, hcomp, by rw [sub_self, dotProduct_zero]⟩, fun _ ↦ hRy⟩

/-- Block primal equality matrix `[B; D; E]` for unified mixed-LP reductions of KLA and TPE. -/
noncomputable def genMat1 {ω : Type} (M : MasonryAssembly nb ni nr nc)
    (E : Matrix ω (Fin nb × Fin 3) ℝ) :
    Matrix ((Fin ni × Fin 3) ⊕ Fin nc ⊕ ω) (Fin nb × Fin 3) ℝ :=
  Matrix.of fun r jc ↦ match r with
    | .inl ic => compatMatrix M ic jc
    | .inr (.inl c) => M.constraintMat c jc
    | .inr (.inr w) => E w jc

/-- Definitional expansion of `genMat1`. -/
theorem genMat1_def {ω : Type} (M : MasonryAssembly nb ni nr nc)
    (E : Matrix ω (Fin nb × Fin 3) ℝ) :
    genMat1 M E = Matrix.of fun r jc ↦ match r with
      | .inl ic => compatMatrix M ic jc
      | .inr (.inl c) => M.constraintMat c jc
      | .inr (.inr w) => E w jc := by rfl

@[simp]
theorem genMat1_inl {ω : Type} (M : MasonryAssembly nb ni nr nc)
    (E : Matrix ω (Fin nb × Fin 3) ℝ) (ic : Fin ni × Fin 3) (jc : Fin nb × Fin 3) :
    genMat1 M E (.inl ic) jc = compatMatrix M ic jc := by rfl

@[simp]
theorem genMat1_inr_inl {ω : Type} (M : MasonryAssembly nb ni nr nc)
    (E : Matrix ω (Fin nb × Fin 3) ℝ) (c : Fin nc) (jc : Fin nb × Fin 3) :
    genMat1 M E (.inr (.inl c)) jc = M.constraintMat c jc := by rfl

@[simp]
theorem genMat1_inr_inr {ω : Type} (M : MasonryAssembly nb ni nr nc)
    (E : Matrix ω (Fin nb × Fin 3) ℝ) (w : ω) (jc : Fin nb × Fin 3) :
    genMat1 M E (.inr (.inr w)) jc = E w jc := by rfl

/-- Block primal nonnegative-variable matrix `[-N; 0; 0]` for unified mixed-LP reductions. -/
noncomputable def genMat2 {ω : Type} (M : MasonryAssembly nb ni nr nc) :
    Matrix ((Fin ni × Fin 3) ⊕ Fin nc ⊕ ω) (Fin ni × Fin 5) ℝ :=
  Matrix.of fun r ik ↦ match r with
    | .inl ic => -flowMatrix M ic ik
    | .inr _ => 0

/-- Definitional expansion of `genMat2`. -/
theorem genMat2_def {ω : Type} (M : MasonryAssembly nb ni nr nc) :
    genMat2 (ω := ω) M = Matrix.of fun r ik ↦ match r with
      | .inl ic => -flowMatrix M ic ik
      | .inr _ => 0 := by rfl

@[simp]
theorem genMat2_inl {ω : Type} (M : MasonryAssembly nb ni nr nc)
    (ic : Fin ni × Fin 3) (ik : Fin ni × Fin 5) :
    genMat2 (ω := ω) M (.inl ic) ik = -flowMatrix M ic ik := by rfl

@[simp]
theorem genMat2_inr {ω : Type} (M : MasonryAssembly nb ni nr nc)
    (r : Fin nc ⊕ ω) (ik : Fin ni × Fin 5) :
    genMat2 (ω := ω) M (.inr r) ik = 0 := by rfl

/-- Right-hand side vector `(del - ΔN *ᵥ bstar, u, e)` for unified mixed-LP reductions. -/
noncomputable def genRhs {ω : Type} (M : MasonryAssembly nb ni nr nc)
    (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ) (bstar : Fin ni × Fin 5 → ℝ)
    (e : ω → ℝ) :
    (Fin ni × Fin 3) ⊕ Fin nc ⊕ ω → ℝ :=
  Sum.elim (del - flowDiffMatrix M *ᵥ bstar) (Sum.elim u e)

/-- Definitional expansion of `genRhs`. -/
theorem genRhs_def {ω : Type} (M : MasonryAssembly nb ni nr nc)
    (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ) (bstar : Fin ni × Fin 5 → ℝ)
    (e : ω → ℝ) :
    genRhs M del u bstar e =
      Sum.elim (del - flowDiffMatrix M *ᵥ bstar) (Sum.elim u e) := by rfl

@[simp]
theorem genRhs_inl {ω : Type} (M : MasonryAssembly nb ni nr nc)
    (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ) (bstar : Fin ni × Fin 5 → ℝ)
    (e : ω → ℝ) (ic : Fin ni × Fin 3) :
    genRhs M del u bstar e (.inl ic) = del ic - (flowDiffMatrix M *ᵥ bstar) ic := by rfl

@[simp]
theorem genRhs_inr_inl {ω : Type} (M : MasonryAssembly nb ni nr nc)
    (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ) (bstar : Fin ni × Fin 5 → ℝ)
    (e : ω → ℝ) (c : Fin nc) :
    genRhs M del u bstar e (.inr (.inl c)) = u c := by rfl

@[simp]
theorem genRhs_inr_inr {ω : Type} (M : MasonryAssembly nb ni nr nc)
    (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ) (bstar : Fin ni × Fin 5 → ℝ)
    (e : ω → ℝ) (w : ω) :
    genRhs M del u bstar e (.inr (.inr w)) = e w := by rfl

/-- Primal free-variable cost vector `R_y • c - rhs` for unified mixed-LP reductions. -/
noncomputable def genCost (M : MasonryAssembly nb ni nr nc) (rhs : Fin nb × Fin 3 → ℝ) :
    Fin nb × Fin 3 → ℝ :=
  M.reinforcementYield • reinfPullVec M - rhs

/-- Definitional expansion of `genCost`. -/
theorem genCost_def (M : MasonryAssembly nb ni nr nc) (rhs : Fin nb × Fin 3 → ℝ) :
    genCost M rhs = M.reinforcementYield • reinfPullVec M - rhs := by rfl

/-- Dual variable vector `(-X, -V, z)` for unified mixed-LP reductions. -/
def genDualVec {ω : Type} {ni nc : ℕ} (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ)
    (z : ω → ℝ) : (Fin ni × Fin 3) ⊕ Fin nc ⊕ ω → ℝ :=
  Sum.elim (-X) (Sum.elim (-V) z)

/-- Definitional expansion of `genDualVec`. -/
theorem genDualVec_def {ω : Type} {ni nc : ℕ} (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ)
    (z : ω → ℝ) :
    genDualVec X V z = Sum.elim (-X) (Sum.elim (-V) z) := by rfl

@[simp]
theorem genDualVec_inl {ω : Type} {ni nc : ℕ} (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ)
    (z : ω → ℝ) (ic : Fin ni × Fin 3) :
    genDualVec X V z (.inl ic) = -X ic := by rfl

@[simp]
theorem genDualVec_inr_inl {ω : Type} {ni nc : ℕ} (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ)
    (z : ω → ℝ) (c : Fin nc) :
    genDualVec X V z (.inr (.inl c)) = -V c := by rfl

@[simp]
theorem genDualVec_inr_inr {ω : Type} {ni nc : ℕ} (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ)
    (z : ω → ℝ) (w : ω) :
    genDualVec X V z (.inr (.inr w)) = z w := by rfl

/-- Decomposition of any dual vector `y : (Fin ni × Fin 3) ⊕ Fin nc ⊕ ω → ℝ` into
`genDualVec X V z`. -/
theorem genDualVec_eq_self {ω : Type} {ni nc : ℕ}
    (y : (Fin ni × Fin 3) ⊕ Fin nc ⊕ ω → ℝ) :
    genDualVec (fun ic ↦ -y (.inl ic)) (fun c ↦ -y (.inr (.inl c)))
      (fun w ↦ y (.inr (.inr w))) = y := by
  ext (ic | c | w) <;> simp

/-- Inner product of `genRhs M del u bstar e` with `genDualVec X V z`. -/
theorem genRhs_dotProduct {ω : Type} [Fintype ω] (M : MasonryAssembly nb ni nr nc)
    (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ) (bstar : Fin ni × Fin 5 → ℝ) (e : ω → ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (z : ω → ℝ) :
    genRhs M del u bstar e ⬝ᵥ genDualVec X V z =
      e ⬝ᵥ z - (del - flowDiffMatrix M *ᵥ bstar) ⬝ᵥ X - u ⬝ᵥ V := by
  simp only [dotProduct, Fintype.sum_sum_type, genRhs_inl M, genRhs_inr_inl M, genRhs_inr_inr M,
    genDualVec_inl, genDualVec_inr_inl, genDualVec_inr_inr, Pi.sub_apply, mul_neg,
    Finset.sum_neg_distrib]
  ring

/-- Transpose matrix-vector action of `genMat1 M E` on `genDualVec X V z`. -/
theorem genMat1_transpose_mulVec {ω : Type} [Fintype ω] (M : MasonryAssembly nb ni nr nc)
    (E : Matrix ω (Fin nb × Fin 3) ℝ) (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (z : ω → ℝ) :
    (genMat1 M E)ᵀ *ᵥ genDualVec X V z =
      -((compatMatrix M)ᵀ *ᵥ X) - M.constraintMatᵀ *ᵥ V + Eᵀ *ᵥ z := by
  ext jc
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    genMat1_inl, genMat1_inr_inl, genMat1_inr_inr, genDualVec_inl, genDualVec_inr_inl,
    genDualVec_inr_inr, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib]
  have h1 : (∑ ic, compatMatrix M ic jc * X ic) = ((compatMatrix M)ᵀ *ᵥ X) jc := rfl
  have h2 : (∑ c, M.constraintMat c jc * V c) = (M.constraintMatᵀ *ᵥ V) jc := rfl
  have h3 : (∑ w, E w jc * z w) = (Eᵀ *ᵥ z) jc := rfl
  rw [h1, h2, h3]
  ring

/-- Transpose matrix-vector action of `genMat2 M` on `genDualVec X V z`. -/
theorem genMat2_transpose_mulVec {ω : Type} [Fintype ω] (M : MasonryAssembly nb ni nr nc)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (z : ω → ℝ) :
    (genMat2 M)ᵀ *ᵥ genDualVec X V z = (flowMatrix M)ᵀ *ᵥ X := by
  ext ik
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, genMat2_inl M, genMat2_inr M]

/-- Characterization of `IsMixPrimalFeasible` for the unified block LP
`(genMat1 M E, genMat2 M)`. -/
theorem genMixPrimalFeasible_iff {ω : Type} (M : MasonryAssembly nb ni nr nc)
    (E : Matrix ω (Fin nb × Fin 3) ℝ) (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ)
    (bstar : Fin ni × Fin 5 → ℝ) (e : ω → ℝ) (U : Fin nb × Fin 3 → ℝ)
    (b : Fin ni × Fin 5 → ℝ) :
    IsMixPrimalFeasible (genMat1 M E) (genMat2 M) (genRhs M del u bstar e) U b ↔
      compatMatrix M *ᵥ U - del - flowMatrix M *ᵥ b + flowDiffMatrix M *ᵥ bstar = 0 ∧
        M.constraintMat *ᵥ U - u = 0 ∧ E *ᵥ U = e ∧ ∀ ik, 0 ≤ b ik := by
  rw [isMixPrimalFeasible_iff]
  have heq : genMat1 M E *ᵥ U + genMat2 M *ᵥ b = genRhs M del u bstar e ↔
      compatMatrix M *ᵥ U - del - flowMatrix M *ᵥ b + flowDiffMatrix M *ᵥ bstar = 0 ∧
        M.constraintMat *ᵥ U - u = 0 ∧ E *ᵥ U = e := by
    rw [funext_iff, Sum.forall, Sum.forall, funext_iff, funext_iff, funext_iff]
    have h1 : ∀ ic : Fin ni × Fin 3,
        (genMat1 M E *ᵥ U) (.inl ic : (Fin ni × Fin 3) ⊕ Fin nc ⊕ ω) +
          (genMat2 M *ᵥ b) (.inl ic : (Fin ni × Fin 3) ⊕ Fin nc ⊕ ω) =
        (compatMatrix M *ᵥ U) ic - (flowMatrix M *ᵥ b) ic := fun ic ↦ by
      simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
      ring
    have h2 : ∀ c : Fin nc,
        (genMat1 M E *ᵥ U) (.inr (.inl c) : (Fin ni × Fin 3) ⊕ Fin nc ⊕ ω) +
          (genMat2 M *ᵥ b) (.inr (.inl c) : (Fin ni × Fin 3) ⊕ Fin nc ⊕ ω) =
        (M.constraintMat *ᵥ U) c := fun c ↦ by
      simp [Matrix.mulVec, dotProduct]
    have h3 : ∀ w : ω,
        (genMat1 M E *ᵥ U) (.inr (.inr w) : (Fin ni × Fin 3) ⊕ Fin nc ⊕ ω) +
          (genMat2 M *ᵥ b) (.inr (.inr w) : (Fin ni × Fin 3) ⊕ Fin nc ⊕ ω) =
        (E *ᵥ U) w := fun w ↦ by
      simp [Matrix.mulVec, dotProduct]
    simp only [Pi.add_apply, h1, h2, h3, genRhs_inl, genRhs_inr_inl, genRhs_inr_inr, Pi.sub_apply,
      Pi.zero_apply]
    exact ⟨fun ⟨ha, hb, hc⟩ ↦
        ⟨fun ic ↦ by linarith [ha ic], fun c ↦ sub_eq_zero.mpr (hb c), hc⟩,
      fun ⟨ha, hb, hc⟩ ↦
        ⟨fun ic ↦ by linarith [ha ic], fun c ↦ sub_eq_zero.mp (hb c), hc⟩⟩
  rw [heq, and_assoc, and_assoc]

/-- Characterization of `IsMixDualFeasible` for `(genMat1 M E, genMat2 M)` in terms of
`(X, V, z)`. -/
theorem genMixDualFeasible_iff {ω : Type} [Fintype ω] (M : MasonryAssembly nb ni nr nc)
    (E : Matrix ω (Fin nb × Fin 3) ℝ) (rhs : Fin nb × Fin 3 → ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (z : ω → ℝ) :
    IsMixDualFeasible (genMat1 M E) (genMat2 M) (genCost M rhs) 0 (genDualVec X V z) ↔
      (compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V +
          M.reinforcementYield • reinfPullVec M - (rhs + Eᵀ *ᵥ z) = 0 ∧
        ∀ ik, ((flowMatrix M)ᵀ *ᵥ X) ik ≤ 0 := by
  rw [isMixDualFeasible_iff, genMat1_transpose_mulVec, genMat2_transpose_mulVec]
  refine and_congr_left fun _ ↦ ⟨fun heq ↦ funext fun jc ↦ ?_, fun heq ↦ funext fun jc ↦ ?_⟩ <;>
    · have h := congrFun heq jc
      simp only [genCost_def, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at h ⊢
      linarith

/-- Characterization of `IsMixDualFeasible` for `(genMat1 M E, genMat2 M)` in shifted SLA2 form. -/
theorem genMixDualFeasible_sla2_iff {ω : Type} [Fintype ω] (M : MasonryAssembly nb ni nr nc)
    (E : Matrix ω (Fin nb × Fin 3) ℝ) (rhs : Fin nb × Fin 3 → ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (z : ω → ℝ) :
    IsMixDualFeasible (genMat1 M E) (genMat2 M) (genCost M rhs) 0 (genDualVec X V z) ↔
      ((compatMatrix M)ᵀ *ᵥ (X + reinfWrench M (fun _ ↦ M.reinforcementYield)) +
          M.constraintMatᵀ *ᵥ V - (rhs + Eᵀ *ᵥ z) = 0 ∧
        ∀ ik, ((flowMatrix M)ᵀ *ᵥ (X + reinfWrench M (fun _ ↦ M.reinforcementYield)) -
          exactReinfAdmissibilityOffset M) ik ≤ 0) := by
  rw [genMixDualFeasible_iff, Matrix.mulVec_add, compatMatrix_transpose_reinfWrench_const,
    Matrix.mulVec_add, ← exactReinfAdmissibilityOffset_def]
  refine ⟨fun ⟨heq, hNX⟩ ↦ ⟨by rw [← heq]; abel, fun ik ↦ ?_⟩,
      fun ⟨heq, hNX⟩ ↦ ⟨by rw [← heq]; abel, fun ik ↦ ?_⟩⟩ <;>
    simpa only [Pi.sub_apply, Pi.add_apply, add_sub_cancel_right] using hNX ik

/-- Dual multiplier extraction from an optimal mixed primal pair of `(genMat1 M E, genMat2 M)`. -/
theorem genIter_optimal_exists_dual {ω : Type} [Fintype ω]
    (M : MasonryAssembly nb ni nr nc) (E : Matrix ω (Fin nb × Fin 3) ℝ)
    {del : Fin ni × Fin 3 → ℝ} {u : Fin nc → ℝ} {bstar : Fin ni × Fin 5 → ℝ} {e : ω → ℝ}
    {rhs : Fin nb × Fin 3 → ℝ} {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ}
    (hx : IsMixPrimalOptimal (genMat1 M E) (genMat2 M)
      (genRhs M del u bstar e) (genCost M rhs) 0 U b) :
    ∃ (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (z : ω → ℝ),
      (compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V +
          M.reinforcementYield • reinfPullVec M - (rhs + Eᵀ *ᵥ z) = 0 ∧
        (∀ ik, ((flowMatrix M)ᵀ *ᵥ X) ik ≤ 0) ∧ b ⬝ᵥ ((flowMatrix M)ᵀ *ᵥ X) = 0 ∧
        genCost M rhs ⬝ᵥ U = e ⬝ᵥ z - (del - flowDiffMatrix M *ᵥ bstar) ⬝ᵥ X - u ⬝ᵥ V := by
  obtain ⟨y, hy, hEq⟩ := exists_isMixDualFeasible_of_isMixPrimalOptimal hx
  rw [← genDualVec_eq_self y] at hy hEq
  have hcs := (mix_complementary_slackness_iff hx.isMixPrimalFeasible hy).mp hEq.symm
  let X : Fin ni × Fin 3 → ℝ := fun ic ↦ -y (.inl ic)
  let V : Fin nc → ℝ := fun c ↦ -y (.inr (.inl c))
  let z : ω → ℝ := fun w ↦ y (.inr (.inr w))
  obtain ⟨heq, hNX⟩ := (genMixDualFeasible_iff M E rhs X V z).mp hy
  refine ⟨X, V, z, heq, hNX, ?_, ?_⟩
  · rw [dotProduct]
    refine Finset.sum_eq_zero fun ik _ ↦ ?_
    have hik := hcs ik
    rw [genMat2_transpose_mulVec, Pi.zero_apply, zero_sub] at hik
    calc b ik * ((flowMatrix M)ᵀ *ᵥ X) ik
        = -((-((flowMatrix M)ᵀ *ᵥ X) ik) * b ik) := by ring
      _ = 0 := by rw [hik, neg_zero]
  · rw [genRhs_dotProduct, zero_dotProduct, add_zero] at hEq
    exact hEq.symm

/-- Converse mixed-LP optimality from a unilateral MCP solution with yielded reinforcements. -/
theorem genIter_optimal_of_mcp {ω : Type} [Fintype ω]
    (M : MasonryAssembly nb ni nr nc) (E : Matrix ω (Fin nb × Fin 3) ℝ)
    {Fd Fl : Fin nb × Fin 3 → ℝ} {lam : ℝ} {del : Fin ni × Fin 3 → ℝ} {u : Fin nc → ℝ}
    {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ} {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ}
    {e : ω → ℝ} {z : ω → ℝ} {rhs : Fin nb × Fin 3 → ℝ}
    (hmcp : IsUnilateralMCPSolution M Fd Fl del u lam U b X V
      (fun _ ↦ M.reinforcementYield))
    (hEU : E *ᵥ U = e) (hrhs : rhs + Eᵀ *ᵥ z = Fd + lam • Fl) :
    IsMixPrimalOptimal (genMat1 M E) (genMat2 M)
      (genRhs M del u b e) (genCost M rhs) 0 U b := by
  rw [isUnilateralMCPSolution_iff, isMCPSolution_iff, isKinematicallyCompatible_iff,
    isStaticallyAdmissible_iff] at hmcp
  obtain ⟨⟨⟨hB, hD, hb, _⟩, ⟨heq, hNX, _⟩, hcomp, _⟩, _⟩ := hmcp
  have hP := (genMixPrimalFeasible_iff M E del u b e U b).mpr
    ⟨compat_sub_flow_add_flowDiff M hB, hD, hEU, hb⟩
  have hy := (genMixDualFeasible_iff M E rhs X V z).mpr
    ⟨by rw [hrhs, ← reinfMatrix_transpose_mulVec_const]; exact heq, hNX⟩
  have hpw := (mcp_contact_comp_iff_pointwise M b X hb hNX).mp hcomp
  have hcs : ∀ ik, ((0 : Fin ni × Fin 5 → ℝ) ik - ((genMat2 M)ᵀ *ᵥ genDualVec X V z) ik) * b ik =
      0 := fun ik ↦ by
    rw [Pi.zero_apply, genMat2_transpose_mulVec, zero_sub]
    rcases hpw ik with h | h <;> simp [h]
  exact isMixPrimalOptimal_of_complementary_slackness hP hy hcs

/-- Single-row normalization matrix `U ↦ (fun _ : Unit ↦ U ⬝ᵥ Fl)` for KLA. -/
noncomputable def klaRowMat (Fl : Fin nb × Fin 3 → ℝ) :
    Matrix Unit (Fin nb × Fin 3) ℝ :=
  Matrix.of fun _ jc ↦ Fl jc

/-- Definitional expansion of `klaRowMat`. -/
theorem klaRowMat_def (Fl : Fin nb × Fin 3 → ℝ) :
    klaRowMat Fl = Matrix.of fun (_ : Unit) jc ↦ Fl jc := by rfl

@[simp]
theorem klaRowMat_apply (Fl : Fin nb × Fin 3 → ℝ) (u : Unit) (jc : Fin nb × Fin 3) :
    klaRowMat Fl u jc = Fl jc := by rfl

/-- Primal action of `klaRowMat Fl` on `U`. -/
theorem klaRowMat_mulVec (Fl U : Fin nb × Fin 3 → ℝ) :
    klaRowMat Fl *ᵥ U = (fun _ ↦ U ⬝ᵥ Fl) := by
  ext u
  simp [Matrix.mulVec, dotProduct_comm]

/-- Transpose action of `klaRowMat Fl` on a scalar multiplier `lam`. -/
theorem klaRowMat_transpose_mulVec (Fl : Fin nb × Fin 3 → ℝ) (lam : ℝ) :
    (klaRowMat Fl)ᵀ *ᵥ (fun _ : Unit ↦ lam) = lam • Fl := by
  ext jc
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Transpose action of any empty-row matrix `E : Matrix Empty (Fin nb × Fin 3) ℝ` vanishes. -/
theorem empty_transpose_mulVec (E : Matrix Empty (Fin nb × Fin 3) ℝ) (z : Empty → ℝ) :
    Eᵀ *ᵥ z = 0 := by
  ext jc
  simp [Matrix.mulVec, dotProduct]

/-- Equivalence between mixed primal feasibility with `klaRowMat Fl` and `IsKLAIterFeasible`. -/
theorem klaMixPrimalFeasible_iff (M : MasonryAssembly nb ni nr nc)
    (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ) (Fl : Fin nb × Fin 3 → ℝ)
    (bstar : Fin ni × Fin 5 → ℝ) (U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ) :
    IsMixPrimalFeasible (genMat1 M (klaRowMat Fl)) (genMat2 M)
        (genRhs M del u bstar (fun _ ↦ 1)) U b ↔
      IsKLAIterFeasible M del u Fl bstar U b := by
  rw [genMixPrimalFeasible_iff, isKLAIterFeasible_iff, klaRowMat_mulVec]
  rw [show (fun _ : Unit ↦ U ⬝ᵥ Fl) = (fun _ : Unit ↦ (1 : ℝ)) ↔ U ⬝ᵥ Fl = 1 from
    ⟨fun h ↦ congrFun h (), fun h ↦ funext fun _ ↦ h⟩]

/-- Equivalence between mixed primal optimality with `klaRowMat Fl` and `IsKLAIterOptimal`. -/
theorem klaMixPrimalOptimal_iff (M : MasonryAssembly nb ni nr nc)
    (Fd : Fin nb × Fin 3 → ℝ) (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ)
    (Fl : Fin nb × Fin 3 → ℝ) (bstar : Fin ni × Fin 5 → ℝ) (Xstar : Fin ni × Fin 3 → ℝ)
    (U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ) :
    IsMixPrimalOptimal (genMat1 M (klaRowMat Fl)) (genMat2 M)
        (genRhs M del u bstar (fun _ ↦ 1)) (genCost M Fd) 0 U b ↔
      IsKLAIterOptimal M Fd del u Fl bstar Xstar U b := by
  simp only [isMixPrimalOptimal_iff, isKLAIterOptimal_iff, klaMixPrimalFeasible_iff,
    zero_dotProduct, add_zero, genCost_def,
    dotProduct_comm (M.reinforcementYield • reinfPullVec M - Fd), klaIterObjective_def,
    add_le_add_iff_left]

/-- Evaluation of the homogeneous KLA right-hand side against `genDualVec X V (fun _ ↦ lam)`. -/
theorem klaRhs_zero_dotProduct (M : MasonryAssembly nb ni nr nc)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (lam : ℝ) :
    genRhs M 0 0 0 (fun _ ↦ 1) ⬝ᵥ genDualVec X V (fun _ : Unit ↦ lam) = lam := by
  rw [genRhs_dotProduct M, Matrix.mulVec_zero, sub_zero, zero_dotProduct, zero_dotProduct,
    sub_zero, sub_zero]
  simp [dotProduct]

/-- Equivalence between mixed dual feasibility for KLA and shifted `IsSLA2Feasible`. -/
theorem klaMixDualFeasible_sla2_iff (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (lam : ℝ) :
    IsMixDualFeasible (genMat1 M (klaRowMat Fl)) (genMat2 M)
        (genCost M Fd) 0 (genDualVec X V (fun _ ↦ lam)) ↔
      IsSLA2Feasible M Fd Fl lam (X + reinfWrench M (fun _ ↦ M.reinforcementYield)) V := by
  rw [genMixDualFeasible_sla2_iff M, isSLA2Feasible_iff, klaRowMat_transpose_mulVec]

/-- Embedding of an `IsSLA2Feasible` triple `(lam, X, V)` into KLA mixed dual feasibility. -/
theorem klaMixDualFeasible_of_sla2 (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) {lam : ℝ} {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ}
    (h : IsSLA2Feasible M Fd Fl lam X V) :
    IsMixDualFeasible (genMat1 M (klaRowMat Fl)) (genMat2 M)
      (genCost M Fd) 0 (genDualVec (X - reinfWrench M (fun _ ↦ M.reinforcementYield)) V
        (fun _ ↦ lam)) := by
  rwa [klaMixDualFeasible_sla2_iff M, sub_add_cancel]

/-- Weak LP duality between homogeneous associative KLA and repaired SLA2: every SLA2 feasible
multiplier `lam` is bounded above by `klaObjective M Fd U` for every associative KLA feasible
mechanism `(U, b)`. -/
theorem kla_weak_duality (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    {lam : ℝ} {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ}
    {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ}
    (hK : IsAssociativeKLAFeasible M Fl U b) (hS : IsSLA2Feasible M Fd Fl lam X V) :
    lam ≤ klaObjective M Fd U := by
  have hwd := mix_weak_duality ((klaMixPrimalFeasible_iff M 0 0 Fl 0 U b).mpr
    ((isAssociativeKLAFeasible_iff_iter M Fl U b).mp hK)) (klaMixDualFeasible_of_sla2 M Fd Fl hS)
  rwa [klaRhs_zero_dotProduct, zero_dotProduct, add_zero, genCost_def, dotProduct_comm _ U,
    ← klaObjective_def] at hwd

/-- Extraction of joint `IsAssociativeKLAOptimal` and `IsSLA2Optimal` witnesses from a zero-gap
mixed LP primal-dual optimal pair. -/
theorem kla_sla2_of_lp_pair (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ}
    {y : (Fin ni × Fin 3) ⊕ Fin nc ⊕ Unit → ℝ}
    (hx : IsMixPrimalOptimal (genMat1 M (klaRowMat Fl)) (genMat2 M)
      (genRhs M 0 0 0 (fun _ ↦ 1)) (genCost M Fd) 0 U b)
    (hy : IsMixDualOptimal (genMat1 M (klaRowMat Fl)) (genMat2 M)
      (genRhs M 0 0 0 (fun _ ↦ 1)) (genCost M Fd) 0 y)
    (hEq : genCost M Fd ⬝ᵥ U + (0 : Fin ni × Fin 5 → ℝ) ⬝ᵥ b =
      genRhs M 0 0 0 (fun _ ↦ 1) ⬝ᵥ y) :
    ∃ U' b' lam X V, IsAssociativeKLAOptimal M Fd Fl U' b' ∧ IsSLA2Optimal M Fd Fl lam X V ∧
      klaObjective M Fd U' = lam := by
  have hy_eq : y = genDualVec (fun ic ↦ -y (.inl ic)) (fun c ↦ -y (.inr (.inl c)))
      (fun _ : Unit ↦ y (.inr (.inr ()))) := (genDualVec_eq_self y).symm
  rw [hy_eq] at hy hEq
  rw [klaRhs_zero_dotProduct, zero_dotProduct, add_zero, genCost_def, dotProduct_comm _ U,
    ← klaObjective_def] at hEq
  have hKopt : IsAssociativeKLAOptimal M Fd Fl U b := by
    simp only [isMixPrimalOptimal_iff, klaMixPrimalFeasible_iff,
      ← isAssociativeKLAFeasible_iff_iter, zero_dotProduct, add_zero, genCost_def,
      dotProduct_comm (M.reinforcementYield • reinfPullVec M - Fd), ← klaObjective_def] at hx
    exact hx
  have hSopt : IsSLA2Optimal M Fd Fl (y (.inr (.inr ())))
      ((fun ic ↦ -y (.inl ic)) + reinfWrench M (fun _ ↦ M.reinforcementYield))
      (fun c ↦ -y (.inr (.inl c))) := by
    rw [isMixDualOptimal_iff, klaMixDualFeasible_sla2_iff] at hy
    exact ⟨hy.1, fun lam' X' V' hS' ↦ by
      simpa only [klaRhs_zero_dotProduct] using hy.2 _ (klaMixDualFeasible_of_sla2 M Fd Fl hS')⟩
  exact ⟨U, b, _, _, _, hKopt, hSopt, hEq⟩

end GenericLP

/-! ### Strong LP Duality, MCP Recovery, and Non-Associative KLA Fixed-Point Theorems -/

section KLADualityAndMCP
variable {nb ni nr nc : ℕ}

/-- Strong LP duality between homogeneous associative KLA and SLA2 from joint feasibility of
associative KLA and unilateral static admissibility (when `0 ≤ M.frictionCoeff` and
`0 ≤ M.reinforcementYield`). -/
theorem kla_assoc_sla2_strong_duality_of_feasible
    (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    (hmu : 0 ≤ M.frictionCoeff) (hRy : 0 ≤ M.reinforcementYield)
    (hK : ∃ U₀ b₀, IsAssociativeKLAFeasible M Fl U₀ b₀)
    (hS : ∃ lam₀ X₀ V₀ R₀, IsUnilateralStaticallyAdmissible M Fd Fl lam₀ X₀ V₀ R₀) :
    ∃ U b lam X V, IsAssociativeKLAOptimal M Fd Fl U b ∧ IsSLA2Optimal M Fd Fl lam X V ∧
      klaObjective M Fd U = lam := by
  obtain ⟨U₀, b₀, hK₀⟩ := hK
  obtain ⟨lam₀, X₀, V₀, R₀, hS₀⟩ := hS
  obtain ⟨X₂, V₂, hS₂⟩ := (exists_isUnilateralSLA1Feasible_iff_exists_isSLA2Feasible M Fd Fl lam₀
    hmu hRy).mp ⟨X₀, V₀, R₀, (isUnilateralSLA1Feasible_iff).mpr hS₀⟩
  obtain ⟨U, b, y, hx, hy, hEq⟩ :=
    exists_isMixPrimalOptimal_and_isMixDualOptimal_of_feasible
      ⟨U₀, b₀, (klaMixPrimalFeasible_iff M 0 0 Fl 0 U₀ b₀).mpr
        ((isAssociativeKLAFeasible_iff_iter M Fl U₀ b₀).mp hK₀)⟩
      ⟨_, klaMixDualFeasible_of_sla2 M Fd Fl hS₂⟩
  exact kla_sla2_of_lp_pair M Fd Fl hx hy hEq

/-- Strong LP duality between homogeneous associative KLA and SLA2 when associative KLA is
feasible and its objective is bounded below. -/
theorem kla_assoc_sla2_strong_duality_of_bddBelow
    (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    (hK : ∃ U₀ b₀, IsAssociativeKLAFeasible M Fl U₀ b₀)
    (hbdd : ∃ δ, ∀ U b, IsAssociativeKLAFeasible M Fl U b → δ ≤ klaObjective M Fd U) :
    ∃ U b lam X V, IsAssociativeKLAOptimal M Fd Fl U b ∧ IsSLA2Optimal M Fd Fl lam X V ∧
      klaObjective M Fd U = lam := by
  obtain ⟨U₀, b₀, hK₀⟩ := hK
  obtain ⟨δ, hδ⟩ := hbdd
  have hbdd' : ∃ δ, ∀ U b, IsMixPrimalFeasible (genMat1 M (klaRowMat Fl))
      (genMat2 M) (genRhs M 0 0 0 (fun _ ↦ 1)) U b →
      δ ≤ genCost M Fd ⬝ᵥ U + (0 : Fin ni × Fin 5 → ℝ) ⬝ᵥ b := ⟨δ, fun U b hP ↦ by
    rw [zero_dotProduct, add_zero, genCost_def, dotProduct_comm _ U, ← klaObjective_def]
    exact hδ U b ((isAssociativeKLAFeasible_iff_iter M Fl U b).mpr
      ((klaMixPrimalFeasible_iff M 0 0 Fl 0 U b).mp hP))⟩
  obtain ⟨U, b, y, hx, hy, hEq⟩ :=
    exists_isMixPrimalOptimal_and_isMixDualOptimal_of_bddBelow
      ⟨U₀, b₀, (klaMixPrimalFeasible_iff M 0 0 Fl 0 U₀ b₀).mpr
        ((isAssociativeKLAFeasible_iff_iter M Fl U₀ b₀).mp hK₀)⟩ hbdd'
  exact kla_sla2_of_lp_pair M Fd Fl hx hy hEq

/-- Strong LP duality between homogeneous associative KLA and SLA2 when SLA2 is feasible and its
load multiplier is bounded above. -/
theorem kla_assoc_sla2_strong_duality_of_sla2_bddAbove
    (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    (hS : ∃ lam₀ X₀ V₀, IsSLA2Feasible M Fd Fl lam₀ X₀ V₀)
    (hbdd : ∃ δ, ∀ lam X V, IsSLA2Feasible M Fd Fl lam X V → lam ≤ δ) :
    ∃ U b lam X V, IsAssociativeKLAOptimal M Fd Fl U b ∧ IsSLA2Optimal M Fd Fl lam X V ∧
      klaObjective M Fd U = lam := by
  obtain ⟨lam₀, X₀, V₀, hS₀⟩ := hS
  obtain ⟨δ, hδ⟩ := hbdd
  have hbdd' : ∃ δ, ∀ y, IsMixDualFeasible (genMat1 M (klaRowMat Fl))
      (genMat2 M) (genCost M Fd) 0 y → genRhs M 0 0 0 (fun _ ↦ 1) ⬝ᵥ y ≤ δ := ⟨δ, fun y hy ↦ by
    have hy_eq : y = genDualVec (fun ic ↦ -y (.inl ic)) (fun c ↦ -y (.inr (.inl c)))
        (fun _ : Unit ↦ y (.inr (.inr ()))) := (genDualVec_eq_self y).symm
    rw [hy_eq] at hy ⊢
    rw [klaMixDualFeasible_sla2_iff] at hy
    rw [klaRhs_zero_dotProduct]
    exact hδ _ _ _ hy⟩
  obtain ⟨U, b, y, hx, hy, hEq⟩ :=
    exists_isMixPrimalOptimal_and_isMixDualOptimal_of_dual_bddAbove
      ⟨_, klaMixDualFeasible_of_sla2 M Fd Fl hS₀⟩ hbdd'
  exact kla_sla2_of_lp_pair M Fd Fl hx hy hEq

/-- Any SLA2 feasible triple bounds the associative KLA objective values below. -/
theorem assocKLA_bddBelow_of_sla2Feasible
    (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    {lam₀ : ℝ} {X₀ : Fin ni × Fin 3 → ℝ} {V₀ : Fin nc → ℝ}
    (hS : IsSLA2Feasible M Fd Fl lam₀ X₀ V₀) :
    BddBelow {z | ∃ U b, IsAssociativeKLAFeasible M Fl U b ∧ z = klaObjective M Fd U} :=
  ⟨lam₀, by rintro _ ⟨U, b, hK, rfl⟩; exact kla_weak_duality M Fd Fl hK hS⟩

/-- Any associative KLA feasible mechanism bounds SLA2 load multipliers above. -/
theorem sla2_bddAbove_of_assocKLAFeasible
    (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    {U₀ : Fin nb × Fin 3 → ℝ} {b₀ : Fin ni × Fin 5 → ℝ}
    (hK : IsAssociativeKLAFeasible M Fl U₀ b₀) :
    BddAbove {lam | ∃ X V, IsSLA2Feasible M Fd Fl lam X V} :=
  ⟨klaObjective M Fd U₀, by rintro lam ⟨X, V, hS⟩; exact kla_weak_duality M Fd Fl hK hS⟩

/-- Infimum-supremum equality between homogeneous associative KLA and SLA2 when both problems are
feasible. -/
theorem sInf_klaObjective_eq_sSup_sla2_of_feasible
    (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    (hK : ∃ U₀ b₀, IsAssociativeKLAFeasible M Fl U₀ b₀)
    (hS : ∃ lam₀ X₀ V₀, IsSLA2Feasible M Fd Fl lam₀ X₀ V₀) :
    sInf {z | ∃ U b, IsAssociativeKLAFeasible M Fl U b ∧ z = klaObjective M Fd U} =
      sSup {lam | ∃ X V, IsSLA2Feasible M Fd Fl lam X V} := by
  obtain ⟨U₀, b₀, hK₀⟩ := hK
  obtain ⟨lam₀, X₀, V₀, hS₀⟩ := hS
  have hPset : {z | ∃ U b, IsAssociativeKLAFeasible M Fl U b ∧ z = klaObjective M Fd U} =
      {z : ℝ | ∃ U b, IsMixPrimalFeasible (genMat1 M (klaRowMat Fl))
        (genMat2 M) (genRhs M 0 0 0 (fun _ ↦ 1)) U b ∧
        z = genCost M Fd ⬝ᵥ U + (0 : Fin ni × Fin 5 → ℝ) ⬝ᵥ b} := by
    ext z
    simp only [Set.mem_ofPred_eq, klaMixPrimalFeasible_iff,
      isAssociativeKLAFeasible_iff_iter, zero_dotProduct, add_zero, genCost_def, klaObjective_def,
      dotProduct_comm (M.reinforcementYield • reinfPullVec M - Fd)]
  have hDset : {lam | ∃ X V, IsSLA2Feasible M Fd Fl lam X V} =
      (genRhs M 0 0 0 (fun _ ↦ 1) ⬝ᵥ ·) '' {y | IsMixDualFeasible
        (genMat1 M (klaRowMat Fl)) (genMat2 M) (genCost M Fd) 0 y} := by
    ext lam
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun ⟨X, V, hS'⟩ ↦
        ⟨_, klaMixDualFeasible_of_sla2 M Fd Fl hS', klaRhs_zero_dotProduct M _ V lam⟩,
      fun ⟨y, hy, hdot⟩ ↦ ?_⟩
    have hy_eq : y = genDualVec (fun ic ↦ -y (.inl ic)) (fun c ↦ -y (.inr (.inl c)))
        (fun _ : Unit ↦ y (.inr (.inr ()))) := (genDualVec_eq_self y).symm
    rw [hy_eq] at hy hdot
    rw [klaMixDualFeasible_sla2_iff] at hy
    rw [klaRhs_zero_dotProduct] at hdot
    subst hdot
    exact ⟨_, _, hy⟩
  rw [hPset, hDset]
  exact sInf_mixPrimalObj_eq_sSup_mixDualObj_of_feasible
    ⟨U₀, b₀, (klaMixPrimalFeasible_iff M 0 0 Fl 0 U₀ b₀).mpr
      ((isAssociativeKLAFeasible_iff_iter M Fl U₀ b₀).mp hK₀)⟩
    ⟨_, klaMixDualFeasible_of_sla2 M Fd Fl hS₀⟩

/-- Weak duality inequality between any associative KLA feasible mechanism `(U, b)` and any
repaired SLA2 feasible triple `(lam, X, V)`. -/
theorem assocKLA_le_of_sla2 (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) {lam : ℝ} {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ}
    {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ}
    (hK : IsAssociativeKLAFeasible M Fl U b) (hS : IsSLA2Feasible M Fd Fl lam X V) :
    lam ≤ klaObjective M Fd U :=
  kla_weak_duality M Fd Fl hK hS

/-- Zero-gap certification of `IsAssociativeKLAOptimal` from feasible KLA and SLA2 witnesses with
equal objective values. -/
theorem assocKLAOptimal_of_sla2 (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) {lam : ℝ} {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ}
    {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ}
    (hK : IsAssociativeKLAFeasible M Fl U b) (hS : IsSLA2Feasible M Fd Fl lam X V)
    (hEq : klaObjective M Fd U = lam) : IsAssociativeKLAOptimal M Fd Fl U b :=
  ⟨hK, fun _ _ hK' ↦ hEq.trans_le (assocKLA_le_of_sla2 M Fd Fl hK' hS)⟩

/-- Zero-gap certification of `IsSLA2Optimal` from feasible KLA and SLA2 witnesses with equal
objective values. -/
theorem sla2Optimal_of_assocKLA (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) {lam : ℝ} {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ}
    {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ}
    (hK : IsAssociativeKLAFeasible M Fl U b) (hS : IsSLA2Feasible M Fd Fl lam X V)
    (hEq : klaObjective M Fd U = lam) : IsSLA2Optimal M Fd Fl lam X V :=
  ⟨hS, fun _ _ _ hS' ↦ (assocKLA_le_of_sla2 M Fd Fl hK hS').trans_eq hEq⟩

/-- Under associative friction (`M.dilatancyCoeff = M.frictionCoeff`, `0 ≤ M.dilatancyCoeff`,
`0 ≤ M.reinforcementYield`), any equal-value pair of an associative KLA optimal mechanism `(U, b)`
and an SLA2 optimal triple `(lam, X, V)` yields a unilateral MCP solution with shifted tractions
`X - reinfWrench M (fun _ ↦ M.reinforcementYield)` and yielded reinforcements. -/
theorem isUnilateralMCPSolution_of_assoc_kla_sla2_optimal
    (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    {lam : ℝ} {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ}
    {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ}
    (hassoc : M.dilatancyCoeff = M.frictionCoeff)
    (hdil : 0 ≤ M.dilatancyCoeff) (hRy : 0 ≤ M.reinforcementYield)
    (hK : IsAssociativeKLAOptimal M Fd Fl U b) (hS : IsSLA2Optimal M Fd Fl lam X V)
    (heq : klaObjective M Fd U = lam) :
    IsUnilateralMCPSolution M Fd Fl 0 0 lam U b
      (X - reinfWrench M (fun _ ↦ M.reinforcementYield)) V (fun _ ↦ M.reinforcementYield) := by
  rw [isAssociativeKLAOptimal_iff, isAssociativeKLAFeasible_iff] at hK
  rw [isSLA2Optimal_iff, isSLA2Feasible_iff] at hS
  obtain ⟨⟨hKB, hKD, hKFl, hKb⟩, _⟩ := hK
  obtain ⟨⟨hSe, hSN⟩, _⟩ := hS
  obtain ⟨hN, hdiff⟩ := flowDiffMatrix_eq_zero_of_eq M hassoc
  have hkin := isKinematicallyCompatible_of_nonneg_dilatancy M 0 0 U b
    (by simpa only [sub_zero, hN] using hKB) (by simpa only [sub_zero] using hKD)
    hKb hdil (fun _ _ ↦ rfl)
  have hkin' := (isKinematicallyCompatible_iff).mp hkin
  have hstat : IsStaticallyAdmissible M Fd Fl lam
      (X - reinfWrench M (fun _ ↦ M.reinforcementYield)) V (fun _ ↦ M.reinforcementYield) := by
    refine (isStaticallyAdmissible_iff).mpr ⟨?_, fun ik ↦ ?_, fun _ ↦ by simp⟩
    · rw [Matrix.mulVec_sub, reinfMatrix_transpose_mulVec_eq, ← hSe]; abel
    · rw [Matrix.mulVec_sub, Pi.sub_apply, ← exactReinfAdmissibilityOffset_def]; exact hSN ik
  have hstat' := (isStaticallyAdmissible_iff).mp hstat
  have hvw := virtual_work_identity M Fd Fl 0 0 lam U b
    (X - reinfWrench M (fun _ ↦ M.reinforcementYield)) V (fun _ ↦ M.reinforcementYield)
    hkin'.1 hkin'.2.1 hstat'.1
  simp only [hKFl, mul_one, zero_dotProduct, hdiff, Matrix.transpose_zero, Matrix.zero_mulVec,
    dotProduct_zero, sub_self, ← klaObjective_def, heq, add_zero, zero_add] at hvw
  exact (isUnilateralMCPSolution_iff).mpr
    ⟨(isMCPSolution_iff).mpr ⟨hkin, hstat, by linarith, by rw [sub_self, dotProduct_zero]⟩,
      fun _ ↦ hRy⟩

/-- Dual multiplier extraction from an optimal iterative KLA solution:
there exist `(lam, X, V)` satisfying equilibrium, Coulomb admissibility, contact complementarity,
and the exact non-associative objective identity. -/
theorem klaIter_optimal_exists_dual (M : MasonryAssembly nb ni nr nc)
    {Fd : Fin nb × Fin 3 → ℝ} {del : Fin ni × Fin 3 → ℝ} {u : Fin nc → ℝ}
    {Fl : Fin nb × Fin 3 → ℝ} {bstar : Fin ni × Fin 5 → ℝ}
    {Xstar : Fin ni × Fin 3 → ℝ} {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ}
    (hopt : IsKLAIterOptimal M Fd del u Fl bstar Xstar U b) :
    ∃ lam X V, (compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V +
          M.reinforcementYield • reinfPullVec M - (Fd + lam • Fl) = 0 ∧
        (∀ ik, ((flowMatrix M)ᵀ *ᵥ X) ik ≤ 0) ∧ b ⬝ᵥ ((flowMatrix M)ᵀ *ᵥ X) = 0 ∧
        klaIterObjective M Fd del Xstar bstar U =
          lam + (del - flowDiffMatrix M *ᵥ bstar) ⬝ᵥ (Xstar - X) - u ⬝ᵥ V := by
  obtain ⟨X, V, z, heq, hNX, hcomp, hEq⟩ := genIter_optimal_exists_dual M (klaRowMat Fl)
    ((klaMixPrimalOptimal_iff M Fd del u Fl bstar Xstar U b).mpr hopt)
  have hz : z = fun _ ↦ z () := funext fun () ↦ rfl
  rw [hz, klaRowMat_transpose_mulVec] at heq
  rw [hz] at hEq
  have h1 : (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ (fun _ : Unit ↦ z ()) = z () := by simp [dotProduct]
  rw [h1, genCost_def, dotProduct_comm _ U, ← klaObjective_def] at hEq
  refine ⟨z (), X, V, heq, hNX, hcomp, ?_⟩
  rw [klaIterObjective_def, ← klaObjective_def, hEq, Matrix.dotProduct_transpose_mulVec,
    dotProduct_comm Xstar]
  simp_rw [sub_dotProduct, dotProduct_sub]
  ring

/-- Forward fixed-point theorem for non-associative iterative KLA: if
`(U, b)` is feasible at `(bstar = b, u = 0)` and `(lam, X, V)` satisfies dual feasibility and
`b ⬝ᵥ (Nᵀ X) = 0`, with `0 ≤ M.dilatancyCoeff`, `0 ≤ M.reinforcementYield`, and `del = 0` on
reinforced interfaces, then `(lam, U, b, X, V, fun _ ↦ M.reinforcementYield)` solves the
unilateral MCP and `klaIterObjective M Fd del X b U = lam`. -/
theorem klaIter_fixed_point_isUnilateralMCPSolution
    (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ) (del : Fin ni × Fin 3 → ℝ)
    {lam : ℝ} {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ}
    {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ}
    (hfeas : IsKLAIterFeasible M del 0 Fl b U b)
    (heq : (compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V +
      M.reinforcementYield • reinfPullVec M - (Fd + lam • Fl) = 0)
    (hNX : ∀ ik, ((flowMatrix M)ᵀ *ᵥ X) ik ≤ 0) (hcomp : b ⬝ᵥ ((flowMatrix M)ᵀ *ᵥ X) = 0)
    (hdil : 0 ≤ M.dilatancyCoeff) (hRy : 0 ≤ M.reinforcementYield)
    (hdel : ∀ r : Fin nr, ∀ c : Fin 3, del ((M.reinforcements r).interface, c) = 0) :
    IsUnilateralMCPSolution M Fd Fl del 0 lam U b X V (fun _ ↦ M.reinforcementYield) ∧
      klaIterObjective M Fd del X b U = lam := by
  rcases hfeas with ⟨hB, hD, hFl, hb⟩
  have hmcp := unilateralMCP_of_fixedPoint M Fd Fl lam del 0 U b X V
    (compat_sub_dilatancy M hB) hD hb heq hNX hcomp hdil hRy hdel
  have hlam := mcp_load_multiplier_eq ((isUnilateralMCPSolution_iff).mp hmcp).1 hFl
  rw [zero_dotProduct, add_zero, ← klaIterObjective_def] at hlam
  exact ⟨hmcp, hlam.symm⟩

/-- Converse fixed-point theorem for non-associative iterative KLA: any
unilateral MCP solution with `u = 0`, yielded reinforcements `fun _ ↦ M.reinforcementYield`, and
`U ⬝ᵥ Fl = 1` attains `IsKLAIterOptimal M Fd del 0 Fl b X U b` with value `lam`. -/
theorem isKLAIterOptimal_of_isUnilateralMCPSolution
    (M : MasonryAssembly nb ni nr nc) {Fd Fl : Fin nb × Fin 3 → ℝ}
    {del : Fin ni × Fin 3 → ℝ} {lam : ℝ} {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ}
    {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ}
    (hmcp : IsUnilateralMCPSolution M Fd Fl del 0 lam U b X V (fun _ ↦ M.reinforcementYield))
    (hnorm : U ⬝ᵥ Fl = 1) :
    IsKLAIterOptimal M Fd del 0 Fl b X U b ∧ klaIterObjective M Fd del X b U = lam := by
  have hlam := mcp_load_multiplier_eq ((isUnilateralMCPSolution_iff).mp hmcp).1 hnorm
  rw [zero_dotProduct, add_zero, ← klaIterObjective_def] at hlam
  exact ⟨(klaMixPrimalOptimal_iff M Fd del 0 Fl b X U b).mp
    (genIter_optimal_of_mcp M (klaRowMat Fl) (z := fun _ : Unit ↦ lam) (rhs := Fd) hmcp
      (by rw [klaRowMat_mulVec]; exact funext fun _ ↦ hnorm)
      (by rw [klaRowMat_transpose_mulVec])), hlam.symm⟩

end KLADualityAndMCP

end Papers.arxiv_2509_02559
