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

public import Papers.arxiv_2509_02559.Matrices

/-!
# Limit Analysis Formulations for Reinforced 2D Masonry Assemblies

Static, kinematic, and mixed complementarity limit analysis formulations for two-dimensional
rigid-block masonry assemblies reinforced at interface extremities, following Sections 3.2, 4,
4.1, and 4.2 of Fraddosio, Lasorella, Piccioni, and Sacco (*Limit Analysis Approach for Optimal
Reinforcement Design of Masonry Structures: the Weak Reinforcement Concept*, `arXiv:2509.02559`).

## Main declarations

* `Papers.arxiv_2509_02559.IsKinematicallyCompatible`,
  `Papers.arxiv_2509_02559.isKinematicallyCompatible_of_nonneg_dilatancy`,
  `Papers.arxiv_2509_02559.IsStaticallyAdmissible`,
  `Papers.arxiv_2509_02559.IsUnilateralStaticallyAdmissible`,
  `Papers.arxiv_2509_02559.IsMCPSolution`,
  `Papers.arxiv_2509_02559.IsUnilateralMCPSolution`,
  `Papers.arxiv_2509_02559.mcp_contact_comp_iff_pointwise`,
  `Papers.arxiv_2509_02559.mcp_reinf_comp_iff_pointwise`.
* `Papers.arxiv_2509_02559.virtual_work_identity`,
  `Papers.arxiv_2509_02559.mcp_load_multiplier_eq`,
  `Papers.arxiv_2509_02559.assoc_weak_duality_bound`,
  `Papers.arxiv_2509_02559.nonassoc_mcp_le_assoc_kinematic`,
  `Papers.arxiv_2509_02559.kinematic_internal_work_eq_of_comp`.
* `Papers.arxiv_2509_02559.sla1Objective`,
  `Papers.arxiv_2509_02559.IsSLA1Feasible`,
  `Papers.arxiv_2509_02559.IsUnilateralSLA1Feasible`,
  `Papers.arxiv_2509_02559.IsSLA1Optimal`,
  `Papers.arxiv_2509_02559.IsUnilateralSLA1Optimal`,
  `Papers.arxiv_2509_02559.IsSLA1IterFeasible`,
  `Papers.arxiv_2509_02559.isSLA1IterFeasible_self_iff`,
  `Papers.arxiv_2509_02559.isSLA1IterFeasible_iff_of_assoc`,
  `Papers.arxiv_2509_02559.unilateralSLA1_load_bound_of_optimal`,
  `Papers.arxiv_2509_02559.unilateralSLA1_reinfSum_min_of_optimal`.
* `Papers.arxiv_2509_02559.paperReinfAdmissibilityOffset`,
  `Papers.arxiv_2509_02559.IsPaperSLA2Feasible`,
  `Papers.arxiv_2509_02559.exactReinfAdmissibilityOffset`,
  `Papers.arxiv_2509_02559.exactReinfAdmissibilityOffset_apply`,
  `Papers.arxiv_2509_02559.IsSLA2Feasible`,
  `Papers.arxiv_2509_02559.IsSLA2IterFeasible`,
  `Papers.arxiv_2509_02559.isSLA2IterFeasible_self_iff`,
  `Papers.arxiv_2509_02559.isSLA2IterFeasible_iff_of_assoc`,
  `Papers.arxiv_2509_02559.exists_isUnilateralSLA1Feasible_iff_exists_isSLA2Feasible`,
  `Papers.arxiv_2509_02559.exists_isSLA1Feasible_iff_exists_isSLA2Feasible`.
* `Papers.arxiv_2509_02559.IsRigidReinfKinematicallyCompatible`,
  `Papers.arxiv_2509_02559.reinfMatrix_mulVec_eq_zero_of_lt_yield`,
  `Papers.arxiv_2509_02559.mcp_reinf_opening_eq_zero_of_lt_yield`,
  `Papers.arxiv_2509_02559.IsUnboundedYieldStaticallyAdmissible`,
  `Papers.arxiv_2509_02559.isUnboundedYieldStaticallyAdmissible_iff_exists_yield`,
  `Papers.arxiv_2509_02559.isUnboundedYieldStaticallyAdmissible_iff_forall_large_yield`,
  `Papers.arxiv_2509_02559.rigidReinf_mcp_iff_large_yield`.

## Source correspondence

* `paper_05.tex` (`arXiv:2509.02559`), Sections 3.2, 4, 4.1, and 4.2:
  - Equilibrium and static admissibility:
    `IsStaticallyAdmissible`, `IsUnilateralStaticallyAdmissible`.
  - Mixed Complementarity Problem:
    `IsKinematicallyCompatible`, `IsMCPSolution`, `IsUnilateralMCPSolution`,
    `mcp_contact_comp_iff_pointwise`, `mcp_reinf_comp_iff_pointwise`.
  - Virtual work and kinematic internal work:
    `virtual_work_identity`, `mcp_load_multiplier_eq`, `assoc_weak_duality_bound`,
    `nonassoc_mcp_le_assoc_kinematic`, `kinematic_internal_work_eq_of_comp`.
  - SLA1 and iterative SLA1: `sla1Objective`,
    `IsSLA1Feasible`, `IsUnilateralSLA1Feasible`, `IsSLA1Optimal`, `IsUnilateralSLA1Optimal`,
    `IsSLA1IterFeasible`, `unilateralSLA1_load_bound_of_optimal`.
  - SLA2 and iterative SLA2: `paperReinfAdmissibilityOffset`,
    `IsPaperSLA2Feasible`, `exactReinfAdmissibilityOffset`, `IsSLA2Feasible`,
    `IsSLA2IterFeasible`, `exists_isUnilateralSLA1Feasible_iff_exists_isSLA2Feasible`.
  - Infinite reinforcement yield strength remark ($R_y \to +\infty$, Section 4.1):
    `IsRigidReinfKinematicallyCompatible`, `reinfMatrix_mulVec_eq_zero_of_lt_yield`,
    `mcp_reinf_opening_eq_zero_of_lt_yield`, `IsUnboundedYieldStaticallyAdmissible`,
    `isUnboundedYieldStaticallyAdmissible_iff_exists_yield`,
    `isUnboundedYieldStaticallyAdmissible_iff_forall_large_yield`,
    `rigidReinf_mcp_iff_large_yield`.

## Formalization notes

Two formalization notes apply to Section 4.1 of `arXiv:2509.02559v1` (concrete witnesses on
`twoBlockWall` are separated into `ErrataWitnesses.lean`):

1. **Unilateral lower bound in SLA1**: Although prose states that reinforcements act only in
   tension, Eq. (16) (`paper_05.tex:375`) and Eq. (21) (`paper_05.tex:480`) omit
   $\mathbf{0} \le \mathbf{R}$, permitting negative forces to inflate `sla1Objective`.
2. **Interface admissibility offset in SLA2**: The offset $\widehat{\mathbf{R}}$ in
   Eqs. (23)–(27) (`paper_05.tex:498–544`) modifies only rocking entries $3, 4$ and omits the
   shifts $(R_y, \mu R_y, \mu R_y)$ on Coulomb no-tension and friction bounds. Thus
   `IsPaperSLA2Feasible` can underpredict SLA1, while `exactReinfAdmissibilityOffset` restores
   exact equivalence (`exists_isUnilateralSLA1Feasible_iff_exists_isSLA2Feasible`).
-/

public section

namespace Papers.arxiv_2509_02559

open Matrix

section LimitAnalysisCore

variable {nb ni nr nc : ℕ}

/-! ### Kinematics, Equilibrium, and Mixed Complementarity Problem (Section 4) -/

/-- Kinematic compatibility conditions for block displacements `U`,
contact parameters `b`, prescribed interface distortions `del`, and support settlements `u`:
$\mathbf{B}\mathbf{U} - \boldsymbol{\delta} - \widetilde{\mathbf{N}}\boldsymbol{\beta} = 0$,
$\mathbf{D}\mathbf{U} - \mathbf{u} = 0$, $\boldsymbol{\beta} \ge 0$, and
$\mathbf{C}\mathbf{U} \ge 0$. -/
def IsKinematicallyCompatible (M : MasonryAssembly nb ni nr nc)
    (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ)
    (U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ) : Prop :=
  compatMatrix M *ᵥ U - del - dilatancyMatrix M *ᵥ b = 0 ∧
    M.constraintMat *ᵥ U - u = 0 ∧ (∀ ik, 0 ≤ b ik) ∧ ∀ r, 0 ≤ (reinfMatrix M *ᵥ U) r

/-- Definitional expansion of `IsKinematicallyCompatible`. -/
theorem isKinematicallyCompatible_def (M : MasonryAssembly nb ni nr nc)
    (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ) (U : Fin nb × Fin 3 → ℝ)
    (b : Fin ni × Fin 5 → ℝ) :
    IsKinematicallyCompatible M del u U b =
      (compatMatrix M *ᵥ U - del - dilatancyMatrix M *ᵥ b = 0 ∧ M.constraintMat *ᵥ U - u = 0 ∧
        (∀ ik, 0 ≤ b ik) ∧ ∀ r, 0 ≤ (reinfMatrix M *ᵥ U) r) := by rfl

@[simp, grind =]
theorem isKinematicallyCompatible_iff {M : MasonryAssembly nb ni nr nc}
    {del : Fin ni × Fin 3 → ℝ} {u : Fin nc → ℝ} {U : Fin nb × Fin 3 → ℝ}
    {b : Fin ni × Fin 5 → ℝ} :
    IsKinematicallyCompatible M del u U b ↔
      compatMatrix M *ᵥ U - del - dilatancyMatrix M *ᵥ b = 0 ∧ M.constraintMat *ᵥ U - u = 0 ∧
        (∀ ik, 0 ≤ b ik) ∧ ∀ r, 0 ≤ (reinfMatrix M *ᵥ U) r := Iff.rfl

/-- When dilatancy is nonnegative (`0 ≤ M.dilatancyCoeff`) and no distortions `del` are
prescribed at reinforced interfaces, the first three kinematic conditions automatically imply
nonnegative reinforcement openings `0 ≤ (reinfMatrix M *ᵥ U) r` and thus full
`IsKinematicallyCompatible`. -/
theorem isKinematicallyCompatible_of_nonneg_dilatancy (M : MasonryAssembly nb ni nr nc)
    (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ)
    (U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ)
    (hB : compatMatrix M *ᵥ U - del - dilatancyMatrix M *ᵥ b = 0)
    (hD : M.constraintMat *ᵥ U - u = 0) (hb : ∀ ik, 0 ≤ b ik) (hmu : 0 ≤ M.dilatancyCoeff)
    (hdel : ∀ r : Fin nr, ∀ c : Fin 3, del ((M.reinforcements r).interface, c) = 0) :
    IsKinematicallyCompatible M del u U b := by
  have hkin : compatMatrix M *ᵥ U = del + dilatancyMatrix M *ᵥ b := by
    rw [sub_sub, sub_eq_zero] at hB
    exact hB
  exact ⟨hB, hD, hb, reinfMatrix_mulVec_nonneg_of_compat M U del b hkin hb hmu hdel⟩

/-- Static admissibility under dead loads `Fd`, live loads `Fl`, load
multiplier `lam`, interface tractions `X`, support reactions `V`, and reinforcement forces `R`:
$\mathbf{B}^{\mathrm{T}}\mathbf{X} + \mathbf{D}^{\mathrm{T}}\mathbf{V} +
\mathbf{C}^{\mathrm{T}}\mathbf{R} - (\mathbf{F}^d + \lambda\mathbf{F}^\ell) = 0$,
$\mathbf{N}^{\mathrm{T}}\mathbf{X} \le 0$, and $\mathbf{R} - \mathbf{1}R_y \le 0$. -/
def IsStaticallyAdmissible (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (lam : ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (R : Fin nr → ℝ) : Prop :=
  (compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V + (reinfMatrix M)ᵀ *ᵥ R - (Fd + lam • Fl) = 0 ∧
    (∀ ik, ((flowMatrix M)ᵀ *ᵥ X) ik ≤ 0) ∧ ∀ r, R r - M.reinforcementYield ≤ 0

/-- Definitional expansion of `IsStaticallyAdmissible`. -/
theorem isStaticallyAdmissible_def (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (lam : ℝ) (X : Fin ni × Fin 3 → ℝ)
    (V : Fin nc → ℝ) (R : Fin nr → ℝ) :
    IsStaticallyAdmissible M Fd Fl lam X V R =
      ((compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V + (reinfMatrix M)ᵀ *ᵥ R -
          (Fd + lam • Fl) = 0 ∧
        (∀ ik, ((flowMatrix M)ᵀ *ᵥ X) ik ≤ 0) ∧ ∀ r, R r - M.reinforcementYield ≤ 0) := by rfl

@[simp, grind =]
theorem isStaticallyAdmissible_iff {M : MasonryAssembly nb ni nr nc}
    {Fd Fl : Fin nb × Fin 3 → ℝ} {lam : ℝ} {X : Fin ni × Fin 3 → ℝ}
    {V : Fin nc → ℝ} {R : Fin nr → ℝ} :
    IsStaticallyAdmissible M Fd Fl lam X V R ↔
      (compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V + (reinfMatrix M)ᵀ *ᵥ R -
          (Fd + lam • Fl) = 0 ∧
        (∀ ik, ((flowMatrix M)ᵀ *ᵥ X) ik ≤ 0) ∧ ∀ r, R r - M.reinforcementYield ≤ 0 := Iff.rfl

/-- Unilateral static admissibility augmenting `IsStaticallyAdmissible` with the tension-only
condition `0 ≤ R r` for all reinforcements `r`. -/
def IsUnilateralStaticallyAdmissible (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (lam : ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (R : Fin nr → ℝ) : Prop :=
  IsStaticallyAdmissible M Fd Fl lam X V R ∧ ∀ r, 0 ≤ R r

/-- Definitional expansion of `IsUnilateralStaticallyAdmissible`. -/
theorem isUnilateralStaticallyAdmissible_def (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (lam : ℝ) (X : Fin ni × Fin 3 → ℝ)
    (V : Fin nc → ℝ) (R : Fin nr → ℝ) :
    IsUnilateralStaticallyAdmissible M Fd Fl lam X V R =
      (IsStaticallyAdmissible M Fd Fl lam X V R ∧ ∀ r, 0 ≤ R r) := by rfl

@[simp, grind =]
theorem isUnilateralStaticallyAdmissible_iff {M : MasonryAssembly nb ni nr nc}
    {Fd Fl : Fin nb × Fin 3 → ℝ} {lam : ℝ} {X : Fin ni × Fin 3 → ℝ}
    {V : Fin nc → ℝ} {R : Fin nr → ℝ} :
    IsUnilateralStaticallyAdmissible M Fd Fl lam X V R ↔
      IsStaticallyAdmissible M Fd Fl lam X V R ∧ ∀ r, 0 ≤ R r := Iff.rfl

/-- Mixed Complementarity Problem solution (Eqs. (18)–(20), `paper_05.tex:409–440`) combining
kinematic compatibility, static admissibility, contact complementarity
$\boldsymbol{\beta}^{\mathrm{T}}\mathbf{N}^{\mathrm{T}}\mathbf{X} = 0$, and reinforcement
complementarity $(\mathbf{C}\mathbf{U})^{\mathrm{T}}(\mathbf{R} - \mathbf{1}R_y) = 0$. -/
def IsMCPSolution (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ) (lam : ℝ)
    (U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (R : Fin nr → ℝ) : Prop :=
  IsKinematicallyCompatible M del u U b ∧ IsStaticallyAdmissible M Fd Fl lam X V R ∧
    b ⬝ᵥ ((flowMatrix M)ᵀ *ᵥ X) = 0 ∧
    (reinfMatrix M *ᵥ U) ⬝ᵥ (R - fun _ ↦ M.reinforcementYield) = 0

/-- Definitional expansion of `IsMCPSolution`. -/
theorem isMCPSolution_def (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ) (lam : ℝ)
    (U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (R : Fin nr → ℝ) :
    IsMCPSolution M Fd Fl del u lam U b X V R =
      (IsKinematicallyCompatible M del u U b ∧ IsStaticallyAdmissible M Fd Fl lam X V R ∧
        b ⬝ᵥ ((flowMatrix M)ᵀ *ᵥ X) = 0 ∧
        (reinfMatrix M *ᵥ U) ⬝ᵥ (R - fun _ ↦ M.reinforcementYield) = 0) := by rfl

@[simp, grind =]
theorem isMCPSolution_iff {M : MasonryAssembly nb ni nr nc}
    {Fd Fl : Fin nb × Fin 3 → ℝ} {del : Fin ni × Fin 3 → ℝ} {u : Fin nc → ℝ} {lam : ℝ}
    {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ}
    {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ} {R : Fin nr → ℝ} :
    IsMCPSolution M Fd Fl del u lam U b X V R ↔
      IsKinematicallyCompatible M del u U b ∧ IsStaticallyAdmissible M Fd Fl lam X V R ∧
        b ⬝ᵥ ((flowMatrix M)ᵀ *ᵥ X) = 0 ∧
        (reinfMatrix M *ᵥ U) ⬝ᵥ (R - fun _ ↦ M.reinforcementYield) = 0 := Iff.rfl

/-- Unilateral Mixed Complementarity Problem solution augmenting `IsMCPSolution` with `0 ≤ R`. -/
def IsUnilateralMCPSolution (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ) (lam : ℝ)
    (U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (R : Fin nr → ℝ) : Prop :=
  IsMCPSolution M Fd Fl del u lam U b X V R ∧ ∀ r, 0 ≤ R r

/-- Definitional expansion of `IsUnilateralMCPSolution`. -/
theorem isUnilateralMCPSolution_def (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ) (lam : ℝ)
    (U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (R : Fin nr → ℝ) :
    IsUnilateralMCPSolution M Fd Fl del u lam U b X V R =
      (IsMCPSolution M Fd Fl del u lam U b X V R ∧ ∀ r, 0 ≤ R r) := by rfl

@[simp, grind =]
theorem isUnilateralMCPSolution_iff {M : MasonryAssembly nb ni nr nc}
    {Fd Fl : Fin nb × Fin 3 → ℝ} {del : Fin ni × Fin 3 → ℝ} {u : Fin nc → ℝ} {lam : ℝ}
    {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ}
    {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ} {R : Fin nr → ℝ} :
    IsUnilateralMCPSolution M Fd Fl del u lam U b X V R ↔
      IsMCPSolution M Fd Fl del u lam U b X V R ∧ ∀ r, 0 ≤ R r := Iff.rfl

private lemma dotProduct_eq_zero_iff_pointwise {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, b i ≤ 0) :
    a ⬝ᵥ b = 0 ↔ ∀ i, a i = 0 ∨ b i = 0 := by
  have hnonpos : ∀ i ∈ (Finset.univ : Finset ι), a i * b i ≤ 0 := fun i _ ↦
    mul_nonpos_of_nonneg_of_nonpos (ha i) (hb i)
  have hsum : a ⬝ᵥ b = 0 ↔ ∀ i ∈ (Finset.univ : Finset ι), a i * b i = 0 := by
    rw [dotProduct, Finset.sum_eq_zero_iff_of_nonpos hnonpos]
  simp only [Finset.mem_univ, forall_true_left, mul_eq_zero] at hsum
  exact hsum

/-- Pointwise equivalence for the contact complementarity law: when
`0 ≤ b` and `(flowMatrix M)ᵀ *ᵥ X ≤ 0`, `b ⬝ᵥ ((flowMatrix M)ᵀ *ᵥ X) = 0` holds iff at every
index either `b ik = 0` or `((flowMatrix M)ᵀ *ᵥ X) ik = 0`. -/
theorem mcp_contact_comp_iff_pointwise (M : MasonryAssembly nb ni nr nc)
    (b : Fin ni × Fin 5 → ℝ) (X : Fin ni × Fin 3 → ℝ)
    (hb : ∀ ik, 0 ≤ b ik) (hNX : ∀ ik, ((flowMatrix M)ᵀ *ᵥ X) ik ≤ 0) :
    b ⬝ᵥ ((flowMatrix M)ᵀ *ᵥ X) = 0 ↔
      ∀ ik, b ik = 0 ∨ ((flowMatrix M)ᵀ *ᵥ X) ik = 0 :=
  dotProduct_eq_zero_iff_pointwise b ((flowMatrix M)ᵀ *ᵥ X) hb hNX

/-- Pointwise equivalence for the reinforcement complementarity law:
when `0 ≤ reinfMatrix M *ᵥ U` and `R r - M.reinforcementYield ≤ 0`,
`(reinfMatrix M *ᵥ U) ⬝ᵥ (R - fun _ ↦ M.reinforcementYield) = 0` holds iff at every
reinforcement either `(reinfMatrix M *ᵥ U) r = 0` or `R r = M.reinforcementYield`. -/
theorem mcp_reinf_comp_iff_pointwise (M : MasonryAssembly nb ni nr nc)
    (U : Fin nb × Fin 3 → ℝ) (R : Fin nr → ℝ)
    (hg : ∀ r, 0 ≤ (reinfMatrix M *ᵥ U) r)
    (hR : ∀ r, R r - M.reinforcementYield ≤ 0) :
    (reinfMatrix M *ᵥ U) ⬝ᵥ (R - fun _ ↦ M.reinforcementYield) = 0 ↔
      ∀ r, (reinfMatrix M *ᵥ U) r = 0 ∨ R r = M.reinforcementYield := by
  have h := dotProduct_eq_zero_iff_pointwise (reinfMatrix M *ᵥ U)
    (R - fun _ ↦ M.reinforcementYield) hg hR
  simpa only [Pi.sub_apply, sub_eq_zero] using h

/-! ### Virtual Work, Non-Associative Identity, and Drucker–Radenkovic Upper Bound -/

/-- Virtual work identity linking compatible kinematics `(U, b)` under `(del, u)` with
equilibrated forces `(lam, X, V, R)` via `flowDiffMatrix`. -/
theorem virtual_work_identity (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ) (lam : ℝ)
    (U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (R : Fin nr → ℝ)
    (hB : compatMatrix M *ᵥ U - del - dilatancyMatrix M *ᵥ b = 0)
    (hD : M.constraintMat *ᵥ U - u = 0)
    (heq : (compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V + (reinfMatrix M)ᵀ *ᵥ R -
      (Fd + lam • Fl) = 0) :
    lam * (U ⬝ᵥ Fl) =
      del ⬝ᵥ X - b ⬝ᵥ ((flowDiffMatrix M)ᵀ *ᵥ X) + b ⬝ᵥ ((flowMatrix M)ᵀ *ᵥ X) +
        (reinfMatrix M *ᵥ U) ⬝ᵥ (R - fun _ ↦ M.reinforcementYield) +
        U ⬝ᵥ (M.reinforcementYield • reinfPullVec M - Fd) + u ⬝ᵥ V := by
  have hBU : compatMatrix M *ᵥ U = del + dilatancyMatrix M *ᵥ b := by
    rw [sub_sub, sub_eq_zero] at hB; exact hB
  have hDU : M.constraintMat *ᵥ U = u := sub_eq_zero.mp hD
  have hdot := congrArg (U ⬝ᵥ ·) (sub_eq_zero.mp heq)
  rw [dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot
  have hcompat : U ⬝ᵥ ((compatMatrix M)ᵀ *ᵥ X) =
      del ⬝ᵥ X + b ⬝ᵥ ((flowMatrix M)ᵀ *ᵥ X) - b ⬝ᵥ ((flowDiffMatrix M)ᵀ *ᵥ X) := by
    rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm, hBU, add_dotProduct]
    have hdil : dilatancyMatrix M = flowMatrix M - flowDiffMatrix M := by
      rw [flowDiffMatrix_def, sub_sub_cancel]
    rw [hdil, Matrix.sub_mulVec, sub_dotProduct, dotProduct_comm (flowMatrix M *ᵥ b),
      dotProduct_comm (flowDiffMatrix M *ᵥ b),
      ← Matrix.dotProduct_transpose_mulVec (flowMatrix M),
      ← Matrix.dotProduct_transpose_mulVec (flowDiffMatrix M)]
    ring
  have hconstr : U ⬝ᵥ (M.constraintMatᵀ *ᵥ V) = u ⬝ᵥ V := by
    rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm, hDU]
  have hreinf : U ⬝ᵥ ((reinfMatrix M)ᵀ *ᵥ R) =
      (reinfMatrix M *ᵥ U) ⬝ᵥ (R - fun _ ↦ M.reinforcementYield) +
        U ⬝ᵥ (M.reinforcementYield • reinfPullVec M) := by
    have hRsplit : R = (R - fun _ ↦ M.reinforcementYield) + fun _ ↦ M.reinforcementYield :=
      (sub_add_cancel R _).symm
    have hconst : (fun _ : Fin nr ↦ M.reinforcementYield) =
        M.reinforcementYield • fun _ : Fin nr ↦ 1 := by ext r; simp
    calc
      U ⬝ᵥ ((reinfMatrix M)ᵀ *ᵥ R) = (reinfMatrix M *ᵥ U) ⬝ᵥ R := by
        rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
      _ = (reinfMatrix M *ᵥ U) ⬝ᵥ (R - fun _ ↦ M.reinforcementYield) +
            (reinfMatrix M *ᵥ U) ⬝ᵥ (M.reinforcementYield • fun _ ↦ 1) := by
        nth_rw 1 [hRsplit]; rw [dotProduct_add, hconst]
      _ = (reinfMatrix M *ᵥ U) ⬝ᵥ (R - fun _ ↦ M.reinforcementYield) +
            U ⬝ᵥ (M.reinforcementYield • reinfPullVec M) := by
        rw [dotProduct_smul, dotProduct_smul]; congr 1
        rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec (reinfMatrix M),
          ← reinfPullVec_def]
  have hdiff : U ⬝ᵥ (M.reinforcementYield • reinfPullVec M) - U ⬝ᵥ Fd =
      U ⬝ᵥ (M.reinforcementYield • reinfPullVec M - Fd) := (dotProduct_sub U _ Fd).symm
  linarith

/-- Non-associative load multiplier formula on any normalized
`IsMCPSolution` (`U ⬝ᵥ Fl = 1`). -/
theorem mcp_load_multiplier_eq {M : MasonryAssembly nb ni nr nc}
    {Fd Fl : Fin nb × Fin 3 → ℝ} {del : Fin ni × Fin 3 → ℝ} {u : Fin nc → ℝ} {lam : ℝ}
    {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ}
    {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ} {R : Fin nr → ℝ}
    (hmcp : IsMCPSolution M Fd Fl del u lam U b X V R) (hnorm : U ⬝ᵥ Fl = 1) :
    lam = del ⬝ᵥ X - b ⬝ᵥ ((flowDiffMatrix M)ᵀ *ᵥ X) +
      U ⬝ᵥ (M.reinforcementYield • reinfPullVec M - Fd) + u ⬝ᵥ V := by
  rcases hmcp with ⟨⟨hB, hD, _, _⟩, ⟨heq, _, _⟩, hcompB, hcompR⟩
  have hvw := virtual_work_identity M Fd Fl del u lam U b X V R hB hD heq
  rw [hnorm, mul_one, hcompB, hcompR] at hvw; linarith

/-- Associative weak duality bound: when `M.dilatancyCoeff = M.frictionCoeff`, `del = 0`,
`u = 0`, and `U ⬝ᵥ Fl = 1`, every statically admissible multiplier `lam` is bounded above by
the kinematic internal-minus-dead dissipation `U ⬝ᵥ (M.reinforcementYield • reinfPullVec M - Fd)`
for any compatible mechanism `(U, b)`. -/
theorem assoc_weak_duality_bound (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) {lam : ℝ}
    {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ}
    {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ} {R : Fin nr → ℝ}
    (hassoc : M.dilatancyCoeff = M.frictionCoeff)
    (hkin : IsKinematicallyCompatible M 0 0 U b)
    (hstat : IsStaticallyAdmissible M Fd Fl lam X V R) (hnorm : U ⬝ᵥ Fl = 1) :
    lam ≤ U ⬝ᵥ (M.reinforcementYield • reinfPullVec M - Fd) := by
  rcases hkin with ⟨hB, hD, hb, hCU⟩
  rcases hstat with ⟨heq, hNX, hR⟩
  have hvw := virtual_work_identity M Fd Fl 0 0 lam U b X V R hB hD heq
  have hdiff : flowDiffMatrix M = 0 := (flowDiffMatrix_eq_zero_of_eq M hassoc).2
  rw [hnorm, mul_one, zero_dotProduct, hdiff, Matrix.transpose_zero, Matrix.zero_mulVec,
    dotProduct_zero, zero_dotProduct] at hvw
  have hcontact_nonpos : b ⬝ᵥ ((flowMatrix M)ᵀ *ᵥ X) ≤ 0 :=
    Finset.sum_nonpos fun ik _ ↦ mul_nonpos_of_nonneg_of_nonpos (hb ik) (hNX ik)
  have hreinf_nonpos : (reinfMatrix M *ᵥ U) ⬝ᵥ (R - fun _ ↦ M.reinforcementYield) ≤ 0 :=
    Finset.sum_nonpos fun r _ ↦ mul_nonpos_of_nonneg_of_nonpos (hCU r) (hR r)
  linarith

/-- Drucker–Radenkovic upper bound for non-associative limit analysis: every MCP load multiplier
`lam` (even with `M.dilatancyCoeff ≠ M.frictionCoeff` and nonzero `del`, `u`) is bounded above
by `Ua ⬝ᵥ (M.reinforcementYield • reinfPullVec M - Fd)` for every associative homogeneous
(`del = 0, u = 0`) kinematically compatible mechanism `(Ua, ba)` satisfying `Ua ⬝ᵥ Fl = 1`. -/
theorem nonassoc_mcp_le_assoc_kinematic (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) {del : Fin ni × Fin 3 → ℝ} {u : Fin nc → ℝ} {lam : ℝ}
    {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ}
    {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ} {R : Fin nr → ℝ}
    (hmcp : IsMCPSolution M Fd Fl del u lam U b X V R)
    (Ua : Fin nb × Fin 3 → ℝ) (ba : Fin ni × Fin 5 → ℝ)
    (hBa : compatMatrix M *ᵥ Ua - flowMatrix M *ᵥ ba = 0) (hDa : M.constraintMat *ᵥ Ua = 0)
    (hba : ∀ ik, 0 ≤ ba ik) (hCa : ∀ r, 0 ≤ (reinfMatrix M *ᵥ Ua) r) (hnorm : Ua ⬝ᵥ Fl = 1) :
    lam ≤ Ua ⬝ᵥ (M.reinforcementYield • reinfPullVec M - Fd) := by
  let Ma := M.withDilatancyCoeff M.frictionCoeff
  have hkin : IsKinematicallyCompatible Ma 0 0 Ua ba := by
    refine ⟨?_, ?_, hba, ?_⟩
    · rw [sub_zero, compatMatrix_withDilatancyCoeff, dilatancyMatrix_withDilatancyCoeff_self]
      exact hBa
    · rw [sub_zero, MasonryAssembly.withDilatancyCoeff_constraintMat]
      exact hDa
    · intro r
      rw [reinfMatrix_withDilatancyCoeff]
      exact hCa r
  have hstat : IsStaticallyAdmissible Ma Fd Fl lam X V R := by
    obtain ⟨heq, hNX, hR⟩ := hmcp.2.1
    refine ⟨?_, ?_, ?_⟩
    · rw [compatMatrix_withDilatancyCoeff, MasonryAssembly.withDilatancyCoeff_constraintMat,
        reinfMatrix_withDilatancyCoeff]
      exact heq
    · intro ik
      rw [flowMatrix_withDilatancyCoeff]
      exact hNX ik
    · intro r
      rw [MasonryAssembly.withDilatancyCoeff_reinforcementYield]
      exact hR r
  have hassoc : Ma.dilatancyCoeff = Ma.frictionCoeff := by simp [Ma]
  have hbound := assoc_weak_duality_bound Ma Fd Fl hassoc hkin hstat hnorm
  simpa only [Ma, MasonryAssembly.withDilatancyCoeff_reinforcementYield,
    reinfPullVec_withDilatancyCoeff] using hbound

/-- Kinematic internal work identity (Section 4.2): under compatibility
$\mathbf{B}\mathbf{U} - \boldsymbol{\delta} - \widetilde{\mathbf{N}}\boldsymbol{\beta} = 0$
and contact complementarity $\boldsymbol{\beta}^{\mathrm{T}}\mathbf{N}^{\mathrm{T}}\mathbf{X} = 0$,
internal work satisfies
$\mathbf{U}^{\mathrm{T}}\mathbf{B}^{\mathrm{T}}\mathbf{X} =
(\boldsymbol{\delta} - \Delta\mathbf{N}\boldsymbol{\beta})^{\mathrm{T}}\mathbf{X}$. -/
theorem kinematic_internal_work_eq_of_comp (M : MasonryAssembly nb ni nr nc)
    (del : Fin ni × Fin 3 → ℝ) (U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ)
    (X : Fin ni × Fin 3 → ℝ)
    (hB : compatMatrix M *ᵥ U - del - dilatancyMatrix M *ᵥ b = 0)
    (hcomp : b ⬝ᵥ ((flowMatrix M)ᵀ *ᵥ X) = 0) :
    U ⬝ᵥ ((compatMatrix M)ᵀ *ᵥ X) = (del - flowDiffMatrix M *ᵥ b) ⬝ᵥ X := by
  have hBU : compatMatrix M *ᵥ U = del + dilatancyMatrix M *ᵥ b := by
    rw [sub_sub, sub_eq_zero] at hB
    exact hB
  calc
    U ⬝ᵥ ((compatMatrix M)ᵀ *ᵥ X)
        = (compatMatrix M *ᵥ U) ⬝ᵥ X := by
          rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    _ = (del + dilatancyMatrix M *ᵥ b) ⬝ᵥ X := by rw [hBU]
    _ = (del + (flowMatrix M - flowDiffMatrix M) *ᵥ b) ⬝ᵥ X := by
          rw [flowDiffMatrix_def, sub_sub_cancel]
    _ = del ⬝ᵥ X + b ⬝ᵥ ((flowMatrix M)ᵀ *ᵥ X) - (flowDiffMatrix M *ᵥ b) ⬝ᵥ X := by
          rw [Matrix.sub_mulVec, add_dotProduct, sub_dotProduct,
            dotProduct_comm (flowMatrix M *ᵥ b), ← Matrix.dotProduct_transpose_mulVec]
          ring
    _ = (del - flowDiffMatrix M *ᵥ b) ⬝ᵥ X := by
          rw [hcomp, add_zero, sub_dotProduct]

/-! ### Static Limit Analysis SLA1 and Iterative LP Formulation (Section 4.1) -/

/-- SLA1 objective function:
$\lambda - \frac{\alpha}{N_R R_y}\sum_{r=1}^{N_R} R_r$. Callers should guard `0 < nr` and
`0 < M.reinforcementYield`. -/
noncomputable def sla1Objective (M : MasonryAssembly nb ni nr nc) (alpha lam : ℝ)
    (R : Fin nr → ℝ) : ℝ :=
  lam - (alpha / ((nr : ℝ) * M.reinforcementYield)) * ∑ r, R r

/-- Definitional expansion of `sla1Objective`. -/
theorem sla1Objective_def (M : MasonryAssembly nb ni nr nc) (alpha lam : ℝ) (R : Fin nr → ℝ) :
    sla1Objective M alpha lam R =
      lam - (alpha / ((nr : ℝ) * M.reinforcementYield)) * ∑ r, R r := by rfl

/-- Literal SLA1 feasibility, identical to `IsStaticallyAdmissible`. -/
def IsSLA1Feasible (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ) (lam : ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (R : Fin nr → ℝ) : Prop :=
  IsStaticallyAdmissible M Fd Fl lam X V R

/-- Definitional expansion of `IsSLA1Feasible`. -/
theorem isSLA1Feasible_def (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    (lam : ℝ) (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (R : Fin nr → ℝ) :
    IsSLA1Feasible M Fd Fl lam X V R = IsStaticallyAdmissible M Fd Fl lam X V R := by rfl

@[simp, grind =]
theorem isSLA1Feasible_iff {M : MasonryAssembly nb ni nr nc} {Fd Fl : Fin nb × Fin 3 → ℝ}
    {lam : ℝ} {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ} {R : Fin nr → ℝ} :
    IsSLA1Feasible M Fd Fl lam X V R ↔ IsStaticallyAdmissible M Fd Fl lam X V R := Iff.rfl

/-- Unilateral SLA1 feasibility, identical to `IsUnilateralStaticallyAdmissible`. -/
def IsUnilateralSLA1Feasible (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    (lam : ℝ) (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (R : Fin nr → ℝ) : Prop :=
  IsUnilateralStaticallyAdmissible M Fd Fl lam X V R

/-- Definitional expansion of `IsUnilateralSLA1Feasible`. -/
theorem isUnilateralSLA1Feasible_def (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (lam : ℝ) (X : Fin ni × Fin 3 → ℝ)
    (V : Fin nc → ℝ) (R : Fin nr → ℝ) :
    IsUnilateralSLA1Feasible M Fd Fl lam X V R =
      IsUnilateralStaticallyAdmissible M Fd Fl lam X V R := by rfl

@[simp, grind =]
theorem isUnilateralSLA1Feasible_iff {M : MasonryAssembly nb ni nr nc}
    {Fd Fl : Fin nb × Fin 3 → ℝ} {lam : ℝ} {X : Fin ni × Fin 3 → ℝ}
    {V : Fin nc → ℝ} {R : Fin nr → ℝ} :
    IsUnilateralSLA1Feasible M Fd Fl lam X V R ↔
      IsUnilateralStaticallyAdmissible M Fd Fl lam X V R := Iff.rfl

/-- Optimality for literal SLA1 with reinforcement weight `alpha`. -/
def IsSLA1Optimal (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    (alpha lam : ℝ) (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (R : Fin nr → ℝ) : Prop :=
  IsSLA1Feasible M Fd Fl lam X V R ∧
    ∀ lam' X' V' R', IsSLA1Feasible M Fd Fl lam' X' V' R' →
      sla1Objective M alpha lam' R' ≤ sla1Objective M alpha lam R

/-- Definitional expansion of `IsSLA1Optimal`. -/
theorem isSLA1Optimal_def (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    (alpha lam : ℝ) (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (R : Fin nr → ℝ) :
    IsSLA1Optimal M Fd Fl alpha lam X V R =
      (IsSLA1Feasible M Fd Fl lam X V R ∧ ∀ lam' X' V' R',
        IsSLA1Feasible M Fd Fl lam' X' V' R' →
          sla1Objective M alpha lam' R' ≤ sla1Objective M alpha lam R) := by rfl

@[simp, grind =]
theorem isSLA1Optimal_iff {M : MasonryAssembly nb ni nr nc} {Fd Fl : Fin nb × Fin 3 → ℝ}
    {alpha lam : ℝ} {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ} {R : Fin nr → ℝ} :
    IsSLA1Optimal M Fd Fl alpha lam X V R ↔
      IsSLA1Feasible M Fd Fl lam X V R ∧ ∀ lam' X' V' R',
        IsSLA1Feasible M Fd Fl lam' X' V' R' →
          sla1Objective M alpha lam' R' ≤ sla1Objective M alpha lam R := Iff.rfl

/-- Optimality for unilateral SLA1 (including `0 ≤ R`) with reinforcement weight `alpha`. -/
def IsUnilateralSLA1Optimal (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    (alpha lam : ℝ) (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (R : Fin nr → ℝ) : Prop :=
  IsUnilateralSLA1Feasible M Fd Fl lam X V R ∧
    ∀ lam' X' V' R', IsUnilateralSLA1Feasible M Fd Fl lam' X' V' R' →
      sla1Objective M alpha lam' R' ≤ sla1Objective M alpha lam R

/-- Definitional expansion of `IsUnilateralSLA1Optimal`. -/
theorem isUnilateralSLA1Optimal_def (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (alpha lam : ℝ) (X : Fin ni × Fin 3 → ℝ)
    (V : Fin nc → ℝ) (R : Fin nr → ℝ) :
    IsUnilateralSLA1Optimal M Fd Fl alpha lam X V R =
      (IsUnilateralSLA1Feasible M Fd Fl lam X V R ∧ ∀ lam' X' V' R',
        IsUnilateralSLA1Feasible M Fd Fl lam' X' V' R' →
          sla1Objective M alpha lam' R' ≤ sla1Objective M alpha lam R) := by rfl

@[simp, grind =]
theorem isUnilateralSLA1Optimal_iff {M : MasonryAssembly nb ni nr nc}
    {Fd Fl : Fin nb × Fin 3 → ℝ} {alpha lam : ℝ} {X : Fin ni × Fin 3 → ℝ}
    {V : Fin nc → ℝ} {R : Fin nr → ℝ} :
    IsUnilateralSLA1Optimal M Fd Fl alpha lam X V R ↔
      IsUnilateralSLA1Feasible M Fd Fl lam X V R ∧ ∀ lam' X' V' R',
        IsUnilateralSLA1Feasible M Fd Fl lam' X' V' R' →
          sla1Objective M alpha lam' R' ≤ sla1Objective M alpha lam R := Iff.rfl

/-- Iterative LP modification of unilateral SLA1 at previous iterate
`Xstar`: replaces $\mathbf{N}^{\mathrm{T}}\mathbf{X} \le 0$ by
$\widetilde{\mathbf{N}}^{\mathrm{T}}\mathbf{X} + \Delta\mathbf{N}^{\mathrm{T}}\mathbf{X}^{\star}
\le 0$. -/
def IsSLA1IterFeasible (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (Xstar : Fin ni × Fin 3 → ℝ) (lam : ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (R : Fin nr → ℝ) : Prop :=
  (compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V + (reinfMatrix M)ᵀ *ᵥ R - (Fd + lam • Fl) = 0 ∧
    (∀ ik, ((dilatancyMatrix M)ᵀ *ᵥ X + (flowDiffMatrix M)ᵀ *ᵥ Xstar) ik ≤ 0) ∧
    (∀ r, R r - M.reinforcementYield ≤ 0) ∧ ∀ r, 0 ≤ R r

/-- Definitional expansion of `IsSLA1IterFeasible`. -/
theorem isSLA1IterFeasible_def (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (Xstar : Fin ni × Fin 3 → ℝ) (lam : ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (R : Fin nr → ℝ) :
    IsSLA1IterFeasible M Fd Fl Xstar lam X V R =
      ((compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V + (reinfMatrix M)ᵀ *ᵥ R -
          (Fd + lam • Fl) = 0 ∧
        (∀ ik, ((dilatancyMatrix M)ᵀ *ᵥ X + (flowDiffMatrix M)ᵀ *ᵥ Xstar) ik ≤ 0) ∧
        (∀ r, R r - M.reinforcementYield ≤ 0) ∧ ∀ r, 0 ≤ R r) := by rfl

@[simp, grind =]
theorem isSLA1IterFeasible_iff {M : MasonryAssembly nb ni nr nc}
    {Fd Fl : Fin nb × Fin 3 → ℝ} {Xstar : Fin ni × Fin 3 → ℝ} {lam : ℝ}
    {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ} {R : Fin nr → ℝ} :
    IsSLA1IterFeasible M Fd Fl Xstar lam X V R ↔
      (compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V + (reinfMatrix M)ᵀ *ᵥ R -
          (Fd + lam • Fl) = 0 ∧
        (∀ ik, ((dilatancyMatrix M)ᵀ *ᵥ X + (flowDiffMatrix M)ᵀ *ᵥ Xstar) ik ≤ 0) ∧
        (∀ r, R r - M.reinforcementYield ≤ 0) ∧ ∀ r, 0 ≤ R r := Iff.rfl

/-- Fixed-point equivalence of the iterative SLA1 scheme: at `Xstar = X`, `IsSLA1IterFeasible`
coincides with `IsUnilateralSLA1Feasible`. -/
theorem isSLA1IterFeasible_self_iff (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (lam : ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (R : Fin nr → ℝ) :
    IsSLA1IterFeasible M Fd Fl X lam X V R ↔ IsUnilateralSLA1Feasible M Fd Fl lam X V R := by
  have hsum : (dilatancyMatrix M)ᵀ *ᵥ X + (flowDiffMatrix M)ᵀ *ᵥ X = (flowMatrix M)ᵀ *ᵥ X := by
    rw [flowDiffMatrix_def, Matrix.transpose_sub, Matrix.sub_mulVec, add_sub_cancel]
  simp only [isSLA1IterFeasible_iff, isUnilateralSLA1Feasible_iff,
    isUnilateralStaticallyAdmissible_iff, isStaticallyAdmissible_iff, hsum]
  tauto

/-- Under an associative friction law (`M.dilatancyCoeff = M.frictionCoeff`), the iterative
SLA1 problem collapses in one step to `IsUnilateralSLA1Feasible` for every `Xstar`. -/
theorem isSLA1IterFeasible_iff_of_assoc (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (Xstar : Fin ni × Fin 3 → ℝ) (lam : ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (R : Fin nr → ℝ)
    (hassoc : M.dilatancyCoeff = M.frictionCoeff) :
    IsSLA1IterFeasible M Fd Fl Xstar lam X V R ↔ IsUnilateralSLA1Feasible M Fd Fl lam X V R := by
  obtain ⟨hN, hdiff⟩ := flowDiffMatrix_eq_zero_of_eq M hassoc
  simp only [isSLA1IterFeasible_iff, isUnilateralSLA1Feasible_iff,
    isUnilateralStaticallyAdmissible_iff, isStaticallyAdmissible_iff, hN, hdiff,
    Matrix.transpose_zero, Matrix.zero_mulVec, add_zero]
  tauto

/-- Load-multiplier comparison for an optimal unilateral SLA1 solution: when `0 < nr`,
`0 < M.reinforcementYield`, and `0 ≤ alpha`, every unilaterally admissible state at load `lam0`
satisfies `lam0 - alpha ≤ lamOpt`. -/
theorem unilateralSLA1_load_bound_of_optimal (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (alpha : ℝ)
    (hnr : 0 < nr) (hRy : 0 < M.reinforcementYield) (halpha : 0 ≤ alpha)
    {lamOpt : ℝ} {XOpt : Fin ni × Fin 3 → ℝ} {VOpt : Fin nc → ℝ} {ROpt : Fin nr → ℝ}
    (hopt : IsUnilateralSLA1Optimal M Fd Fl alpha lamOpt XOpt VOpt ROpt)
    {lam0 : ℝ} {X0 : Fin ni × Fin 3 → ℝ} {V0 : Fin nc → ℝ} {R0 : Fin nr → ℝ}
    (h0 : IsUnilateralStaticallyAdmissible M Fd Fl lam0 X0 V0 R0) :
    lam0 - alpha ≤ lamOpt := by
  have hobj := hopt.2 lam0 X0 V0 R0 h0
  rw [sla1Objective_def, sla1Objective_def] at hobj
  have hdenom : 0 < (nr : ℝ) * M.reinforcementYield := mul_pos (Nat.cast_pos.mpr hnr) hRy
  have hw : 0 ≤ alpha / ((nr : ℝ) * M.reinforcementYield) := div_nonneg halpha hdenom.le
  have hsum0 : ∑ r, R0 r ≤ (nr : ℝ) * M.reinforcementYield := by
    calc ∑ r : Fin nr, R0 r ≤ ∑ _r : Fin nr, M.reinforcementYield :=
            Finset.sum_le_sum fun r _ ↦ sub_nonpos.mp (h0.1.2.2 r)
      _ = (nr : ℝ) * M.reinforcementYield := by simp [Finset.sum_const, nsmul_eq_mul]
  have hpenOpt : 0 ≤ (alpha / ((nr : ℝ) * M.reinforcementYield)) * ∑ r, ROpt r :=
    mul_nonneg hw (Finset.sum_nonneg fun r _ ↦ hopt.1.2 r)
  have hpen0 : (alpha / ((nr : ℝ) * M.reinforcementYield)) * ∑ r, R0 r ≤ alpha :=
    (mul_le_mul_of_nonneg_left hsum0 hw).trans_eq (div_mul_cancel₀ alpha hdenom.ne')
  linarith

/-- At the optimal unilateral SLA1 multiplier `lamOpt`, whenever `0 < alpha`, `0 < nr`, and
`0 < M.reinforcementYield`, an optimal force vector `ROpt` minimizes `∑ r, R r` among all
unilaterally admissible states at load `lamOpt`. -/
theorem unilateralSLA1_reinfSum_min_of_optimal (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (alpha : ℝ)
    (hnr : 0 < nr) (hRy : 0 < M.reinforcementYield) (halpha : 0 < alpha)
    {lamOpt : ℝ} {XOpt : Fin ni × Fin 3 → ℝ} {VOpt : Fin nc → ℝ} {ROpt : Fin nr → ℝ}
    (hopt : IsUnilateralSLA1Optimal M Fd Fl alpha lamOpt XOpt VOpt ROpt)
    {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ} {R : Fin nr → ℝ}
    (h : IsUnilateralStaticallyAdmissible M Fd Fl lamOpt X V R) :
    ∑ r, ROpt r ≤ ∑ r, R r := by
  have hobj := hopt.2 lamOpt X V R h
  rw [sla1Objective_def, sla1Objective_def] at hobj
  have hw : 0 < alpha / ((nr : ℝ) * M.reinforcementYield) :=
    div_pos halpha (mul_pos (Nat.cast_pos.mpr hnr) hRy)
  exact le_of_mul_le_mul_left (by linarith) hw

/-! ### SLA2 Formulations, Exact Offset, and Equivalence (Section 4.1) -/

/-- Literal offset vector $\widehat{\mathbf{R}}$ from Eqs. (23)–(25) (`paper_05.tex:503–534`):
places `2 * ρᵢ * R_y` in component `4` for `.left` reinforcements, `2 * ρᵢ * R_y` in component
`3` for `.right` reinforcements, and `0` in components `0`, `1`, `2`. -/
noncomputable def paperReinfAdmissibilityOffset (M : MasonryAssembly nb ni nr nc) :
    Fin ni × Fin 5 → ℝ :=
  fun ik ↦ ∑ r : Fin nr,
    if (M.reinforcements r).interface = ik.1 then
      2 * (M.interfaces ik.1).halfLength * M.reinforcementYield *
        match (M.reinforcements r).side, ik.2 with
        | .left, 4 => 1
        | .right, 3 => 1
        | _, _ => 0
    else 0

/-- Definitional expansion of `paperReinfAdmissibilityOffset`. -/
theorem paperReinfAdmissibilityOffset_def (M : MasonryAssembly nb ni nr nc) :
    paperReinfAdmissibilityOffset M = fun ik ↦ ∑ r : Fin nr,
      if (M.reinforcements r).interface = ik.1 then
        2 * (M.interfaces ik.1).halfLength * M.reinforcementYield *
          match (M.reinforcements r).side, ik.2 with
          | .left, 4 => 1
          | .right, 3 => 1
          | _, _ => 0
      else 0 := by rfl

@[simp, grind =]
theorem paperReinfAdmissibilityOffset_apply (M : MasonryAssembly nb ni nr nc)
    (i : Fin ni) (k : Fin 5) :
    paperReinfAdmissibilityOffset M (i, k) = ∑ r : Fin nr,
      if (M.reinforcements r).interface = i then
        2 * (M.interfaces i).halfLength * M.reinforcementYield *
          match (M.reinforcements r).side, k with
          | .left, 4 => 1
          | .right, 3 => 1
          | _, _ => 0
      else 0 := by rfl

/-- Literal SLA2 feasibility using `paperReinfAdmissibilityOffset`. -/
def IsPaperSLA2Feasible (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ) (lam : ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) : Prop :=
  (compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V - (Fd + lam • Fl) = 0 ∧
    ∀ ik, ((flowMatrix M)ᵀ *ᵥ X - paperReinfAdmissibilityOffset M) ik ≤ 0

/-- Definitional expansion of `IsPaperSLA2Feasible`. -/
theorem isPaperSLA2Feasible_def (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    (lam : ℝ) (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) :
    IsPaperSLA2Feasible M Fd Fl lam X V =
      ((compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V - (Fd + lam • Fl) = 0 ∧
        ∀ ik, ((flowMatrix M)ᵀ *ᵥ X - paperReinfAdmissibilityOffset M) ik ≤ 0) := by rfl

@[simp, grind =]
theorem isPaperSLA2Feasible_iff {M : MasonryAssembly nb ni nr nc} {Fd Fl : Fin nb × Fin 3 → ℝ}
    {lam : ℝ} {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ} :
    IsPaperSLA2Feasible M Fd Fl lam X V ↔
      (compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V - (Fd + lam • Fl) = 0 ∧
        ∀ ik, ((flowMatrix M)ᵀ *ᵥ X - paperReinfAdmissibilityOffset M) ik ≤ 0 := Iff.rfl

/-- Exact interface admissibility offset $\mathbf{N}^{\mathrm{T}}\mathbf{W}(\mathbf{1}R_y)$
capturing all normal, frictional, and moment shifts induced by reinforcements at yield `R_y`. -/
noncomputable def exactReinfAdmissibilityOffset (M : MasonryAssembly nb ni nr nc) :
    Fin ni × Fin 5 → ℝ :=
  (flowMatrix M)ᵀ *ᵥ reinfWrench M (fun _ ↦ M.reinforcementYield)

/-- Definitional expansion of `exactReinfAdmissibilityOffset`. -/
theorem exactReinfAdmissibilityOffset_def (M : MasonryAssembly nb ni nr nc) :
    exactReinfAdmissibilityOffset M =
      (flowMatrix M)ᵀ *ᵥ reinfWrench M (fun _ ↦ M.reinforcementYield) := by rfl

/-- Coordinatewise formula for `exactReinfAdmissibilityOffset`, displaying the shifts
`R_y`, `μ * R_y`, `μ * R_y`, `ρᵢ * (1 + p.sign) * R_y`, `ρᵢ * (1 - p.sign) * R_y`. -/
@[simp, grind =]
theorem exactReinfAdmissibilityOffset_apply (M : MasonryAssembly nb ni nr nc)
    (i : Fin ni) (k : Fin 5) :
    exactReinfAdmissibilityOffset M (i, k) =
      ∑ r : Fin nr,
        if (M.reinforcements r).interface = i then
          M.reinforcementYield *
            match k with
            | 0 => 1
            | 1 => M.frictionCoeff
            | 2 => M.frictionCoeff
            | 3 => (M.interfaces i).halfLength * (1 + (M.reinforcements r).side.sign)
            | 4 => (M.interfaces i).halfLength * (1 - (M.reinforcements r).side.sign)
        else 0 := by
  classical
  rw [exactReinfAdmissibilityOffset_def, flowMatrix_transpose_mulVec_apply]
  have hw : (fun c ↦ reinfWrench M (fun _ ↦ M.reinforcementYield) (i, c)) =
      ∑ r : Fin nr,
        if (M.reinforcements r).interface = i then
          M.reinforcementYield •
            contactBasisVec (M.reinforcements r).side (M.interfaces i).halfLength
        else 0 := by
    ext c
    rw [reinfWrench_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]
  rw [hw, Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs
  · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, localFlowMatAt_transpose_contactBasisVec]
    fin_cases k <;> rfl
  · simp

/-- Exact repaired SLA2 feasibility using `exactReinfAdmissibilityOffset`. -/
def IsSLA2Feasible (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ) (lam : ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) : Prop :=
  (compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V - (Fd + lam • Fl) = 0 ∧
    ∀ ik, ((flowMatrix M)ᵀ *ᵥ X - exactReinfAdmissibilityOffset M) ik ≤ 0

/-- Definitional expansion of `IsSLA2Feasible`. -/
theorem isSLA2Feasible_def (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    (lam : ℝ) (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) :
    IsSLA2Feasible M Fd Fl lam X V =
      ((compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V - (Fd + lam • Fl) = 0 ∧
        ∀ ik, ((flowMatrix M)ᵀ *ᵥ X - exactReinfAdmissibilityOffset M) ik ≤ 0) := by rfl

@[simp, grind =]
theorem isSLA2Feasible_iff {M : MasonryAssembly nb ni nr nc} {Fd Fl : Fin nb × Fin 3 → ℝ}
    {lam : ℝ} {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ} :
    IsSLA2Feasible M Fd Fl lam X V ↔
      (compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V - (Fd + lam • Fl) = 0 ∧
        ∀ ik, ((flowMatrix M)ᵀ *ᵥ X - exactReinfAdmissibilityOffset M) ik ≤ 0 := Iff.rfl

/-- Iterative LP modification of repaired SLA2 at previous iterate
`Xstar`: $\widetilde{\mathbf{N}}^{\mathrm{T}}\mathbf{X} +
\Delta\mathbf{N}^{\mathrm{T}}\mathbf{X}^{\star} - \widehat{\mathbf{R}}_{\mathrm{exact}} \le 0$. -/
def IsSLA2IterFeasible (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (Xstar : Fin ni × Fin 3 → ℝ) (lam : ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) : Prop :=
  (compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V - (Fd + lam • Fl) = 0 ∧
    ∀ ik, ((dilatancyMatrix M)ᵀ *ᵥ X + (flowDiffMatrix M)ᵀ *ᵥ Xstar -
      exactReinfAdmissibilityOffset M) ik ≤ 0

/-- Definitional expansion of `IsSLA2IterFeasible`. -/
theorem isSLA2IterFeasible_def (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    (Xstar : Fin ni × Fin 3 → ℝ) (lam : ℝ) (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) :
    IsSLA2IterFeasible M Fd Fl Xstar lam X V =
      ((compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V - (Fd + lam • Fl) = 0 ∧
        ∀ ik, ((dilatancyMatrix M)ᵀ *ᵥ X + (flowDiffMatrix M)ᵀ *ᵥ Xstar -
          exactReinfAdmissibilityOffset M) ik ≤ 0) := by rfl

@[simp, grind =]
theorem isSLA2IterFeasible_iff {M : MasonryAssembly nb ni nr nc} {Fd Fl : Fin nb × Fin 3 → ℝ}
    {Xstar : Fin ni × Fin 3 → ℝ} {lam : ℝ} {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ} :
    IsSLA2IterFeasible M Fd Fl Xstar lam X V ↔
      (compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V - (Fd + lam • Fl) = 0 ∧
        ∀ ik, ((dilatancyMatrix M)ᵀ *ᵥ X + (flowDiffMatrix M)ᵀ *ᵥ Xstar -
          exactReinfAdmissibilityOffset M) ik ≤ 0 := Iff.rfl

/-- Fixed-point equivalence of the iterative SLA2 scheme: at `Xstar = X`, `IsSLA2IterFeasible`
coincides with `IsSLA2Feasible`. -/
theorem isSLA2IterFeasible_self_iff (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (lam : ℝ) (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) :
    IsSLA2IterFeasible M Fd Fl X lam X V ↔ IsSLA2Feasible M Fd Fl lam X V := by
  have hsum : (dilatancyMatrix M)ᵀ *ᵥ X + (flowDiffMatrix M)ᵀ *ᵥ X = (flowMatrix M)ᵀ *ᵥ X := by
    rw [flowDiffMatrix_def, Matrix.transpose_sub, Matrix.sub_mulVec, add_sub_cancel]
  simp only [isSLA2IterFeasible_iff, isSLA2Feasible_iff, hsum]

/-- Under an associative friction law (`M.dilatancyCoeff = M.frictionCoeff`), the iterative
SLA2 problem collapses in one step to `IsSLA2Feasible` for every `Xstar`. -/
theorem isSLA2IterFeasible_iff_of_assoc (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (Xstar : Fin ni × Fin 3 → ℝ) (lam : ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ)
    (hassoc : M.dilatancyCoeff = M.frictionCoeff) :
    IsSLA2IterFeasible M Fd Fl Xstar lam X V ↔ IsSLA2Feasible M Fd Fl lam X V := by
  obtain ⟨hN, hdiff⟩ := flowDiffMatrix_eq_zero_of_eq M hassoc
  simp only [isSLA2IterFeasible_iff, isSLA2Feasible_iff, hN, hdiff,
    Matrix.transpose_zero, Matrix.zero_mulVec, add_zero]

private lemma sla2Feasible_of_sla1Feasible (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (lam : ℝ) (hmu : 0 ≤ M.frictionCoeff)
    {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ} {R : Fin nr → ℝ}
    (h : IsSLA1Feasible M Fd Fl lam X V R) :
    IsSLA2Feasible M Fd Fl lam (X + reinfWrench M R) V := by
  rcases h with ⟨heq, hNX, hR⟩
  refine ⟨?_, fun ik ↦ ?_⟩
  · rw [Matrix.mulVec_add, ← reinfMatrix_transpose_mulVec_eq, ← heq]; abel
  · rw [Matrix.mulVec_add, Pi.sub_apply, Pi.add_apply, exactReinfAdmissibilityOffset_def]
    have hmono := flowMatrix_transpose_reinfWrench_mono M hmu (fun r ↦ sub_nonpos.mp (hR r)) ik
    linarith [hNX ik]

private lemma sla1Feasible_of_sla2Feasible (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (lam : ℝ) {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ}
    (h : IsSLA2Feasible M Fd Fl lam X V) :
    IsSLA1Feasible M Fd Fl lam (X - reinfWrench M (fun _ ↦ M.reinforcementYield)) V
      (fun _ ↦ M.reinforcementYield) := by
  rcases h with ⟨heq, hNX⟩
  refine ⟨?_, fun ik ↦ ?_, fun _ ↦ by simp⟩
  · rw [Matrix.mulVec_sub, reinfMatrix_transpose_mulVec_eq, ← heq]; abel
  · rw [Matrix.mulVec_sub, Pi.sub_apply, ← exactReinfAdmissibilityOffset_def]
    exact hNX ik

/-- Exact feasibility equivalence between unilateral SLA1 and repaired SLA2: when
`0 ≤ M.frictionCoeff` and `0 ≤ M.reinforcementYield`, a load multiplier `lam` is feasible for
`IsUnilateralSLA1Feasible` iff it is feasible for `IsSLA2Feasible`. -/
theorem exists_isUnilateralSLA1Feasible_iff_exists_isSLA2Feasible
    (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ) (lam : ℝ)
    (hmu : 0 ≤ M.frictionCoeff) (hRy : 0 ≤ M.reinforcementYield) :
    (∃ X V R, IsUnilateralSLA1Feasible M Fd Fl lam X V R) ↔
      (∃ X V, IsSLA2Feasible M Fd Fl lam X V) := by
  constructor
  · rintro ⟨X, V, R, h, _⟩
    exact ⟨X + reinfWrench M R, V, sla2Feasible_of_sla1Feasible M Fd Fl lam hmu h⟩
  · rintro ⟨X, V, h⟩
    exact ⟨X - reinfWrench M (fun _ ↦ M.reinforcementYield), V, fun _ ↦ M.reinforcementYield,
      sla1Feasible_of_sla2Feasible M Fd Fl lam h, fun _ ↦ hRy⟩

/-- Exact feasibility equivalence between literal SLA1 (without `0 ≤ R`) and repaired SLA2 when
`0 ≤ M.frictionCoeff`. -/
theorem exists_isSLA1Feasible_iff_exists_isSLA2Feasible
    (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ) (lam : ℝ)
    (hmu : 0 ≤ M.frictionCoeff) :
    (∃ X V R, IsSLA1Feasible M Fd Fl lam X V R) ↔
      (∃ X V, IsSLA2Feasible M Fd Fl lam X V) := by
  constructor
  · rintro ⟨X, V, R, h⟩
    exact ⟨X + reinfWrench M R, V, sla2Feasible_of_sla1Feasible M Fd Fl lam hmu h⟩
  · rintro ⟨X, V, h⟩
    exact ⟨X - reinfWrench M (fun _ ↦ M.reinforcementYield), V, fun _ ↦ M.reinforcementYield,
      sla1Feasible_of_sla2Feasible M Fd Fl lam h⟩

/-! ### Infinite Reinforcement Yield Strength Limit ($R_y \to +\infty$, Section 4.1 Remark) -/

/-- Rigid-reinforcement kinematic compatibility (Section 4.1 Remark, $R_y \to +\infty$):
$\mathbf{B}\mathbf{U} - \boldsymbol{\delta} - \widetilde{\mathbf{N}}\boldsymbol{\beta} = 0$,
$\mathbf{D}\mathbf{U} - \mathbf{u} = 0$, $\boldsymbol{\beta} \ge 0$, and
$\mathbf{C}\mathbf{U} = 0$. -/
def IsRigidReinfKinematicallyCompatible (M : MasonryAssembly nb ni nr nc)
    (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ)
    (U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ) : Prop :=
  compatMatrix M *ᵥ U - del - dilatancyMatrix M *ᵥ b = 0 ∧
    M.constraintMat *ᵥ U - u = 0 ∧ (∀ ik, 0 ≤ b ik) ∧ reinfMatrix M *ᵥ U = 0

/-- Definitional expansion of `IsRigidReinfKinematicallyCompatible`. -/
theorem isRigidReinfKinematicallyCompatible_def (M : MasonryAssembly nb ni nr nc)
    (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ) (U : Fin nb × Fin 3 → ℝ)
    (b : Fin ni × Fin 5 → ℝ) :
    IsRigidReinfKinematicallyCompatible M del u U b =
      (compatMatrix M *ᵥ U - del - dilatancyMatrix M *ᵥ b = 0 ∧
        M.constraintMat *ᵥ U - u = 0 ∧ (∀ ik, 0 ≤ b ik) ∧ reinfMatrix M *ᵥ U = 0) := by rfl

@[simp, grind =]
theorem isRigidReinfKinematicallyCompatible_iff {M : MasonryAssembly nb ni nr nc}
    {del : Fin ni × Fin 3 → ℝ} {u : Fin nc → ℝ} {U : Fin nb × Fin 3 → ℝ}
    {b : Fin ni × Fin 5 → ℝ} :
    IsRigidReinfKinematicallyCompatible M del u U b ↔
      compatMatrix M *ᵥ U - del - dilatancyMatrix M *ᵥ b = 0 ∧
        M.constraintMat *ᵥ U - u = 0 ∧ (∀ ik, 0 ≤ b ik) ∧ reinfMatrix M *ᵥ U = 0 := Iff.rfl

/-- Every rigid-reinforcement kinematically compatible mechanism (`C *ᵥ U = 0`) is in
particular kinematically compatible (`0 ≤ C *ᵥ U`). -/
theorem IsRigidReinfKinematicallyCompatible.isKinematicallyCompatible
    {M : MasonryAssembly nb ni nr nc} {del : Fin ni × Fin 3 → ℝ} {u : Fin nc → ℝ}
    {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ}
    (h : IsRigidReinfKinematicallyCompatible M del u U b) :
    IsKinematicallyCompatible M del u U b := by
  rcases h with ⟨hB, hD, hb, hC⟩
  exact ⟨hB, hD, hb, fun r ↦ by rw [hC, Pi.zero_apply]⟩

/-- When reinforcement openings are nonnegative (`0 ≤ C *ᵥ U`), reinforcement complementarity
`(C *ᵥ U) ⬝ᵥ (R - 1 * R_y) = 0` holds, and every reinforcement force is strictly below yield
(`R r < R_y`), all reinforcement openings vanish (`C *ᵥ U = 0`). -/
theorem reinfMatrix_mulVec_eq_zero_of_lt_yield (M : MasonryAssembly nb ni nr nc)
    (U : Fin nb × Fin 3 → ℝ) (R : Fin nr → ℝ)
    (hg : ∀ r, 0 ≤ (reinfMatrix M *ᵥ U) r)
    (hcomp : (reinfMatrix M *ᵥ U) ⬝ᵥ (R - fun _ ↦ M.reinforcementYield) = 0)
    (hlt : ∀ r, R r < M.reinforcementYield) :
    reinfMatrix M *ᵥ U = 0 := by
  have hpt := (mcp_reinf_comp_iff_pointwise M U R hg fun r ↦ sub_nonpos.mpr (hlt r).le).mp hcomp
  ext r
  rcases hpt r with hr | heq
  · exact hr
  · exact absurd heq (hlt r).ne

/-- In any MCP solution whose reinforcement forces remain strictly below yield
(`∀ r, R r < M.reinforcementYield`), reinforcement openings vanish (`C *ᵥ U = 0`) and
`IsRigidReinfKinematicallyCompatible` holds. -/
theorem mcp_reinf_opening_eq_zero_of_lt_yield {M : MasonryAssembly nb ni nr nc}
    {Fd Fl : Fin nb × Fin 3 → ℝ} {del : Fin ni × Fin 3 → ℝ} {u : Fin nc → ℝ} {lam : ℝ}
    {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ}
    {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ} {R : Fin nr → ℝ}
    (hmcp : IsMCPSolution M Fd Fl del u lam U b X V R)
    (hlt : ∀ r, R r < M.reinforcementYield) :
    reinfMatrix M *ᵥ U = 0 ∧ IsRigidReinfKinematicallyCompatible M del u U b := by
  rcases hmcp with ⟨⟨hB, hD, hb, hg⟩, _, _, hcompR⟩
  have hC := reinfMatrix_mulVec_eq_zero_of_lt_yield M U R hg hcompR hlt
  exact ⟨hC, hB, hD, hb, hC⟩

/-- Unbounded-yield static admissibility (Section 4.1 Remark, $R_y \to +\infty$): drops the
upper yield bound $\mathbf{R} \le \mathbf{1}R_y$ while retaining equilibrium, Coulomb interface
admissibility $\mathbf{N}^{\mathrm{T}}\mathbf{X} \le 0$, and unilateral reinforcement tension
$\mathbf{0} \le \mathbf{R}$. -/
def IsUnboundedYieldStaticallyAdmissible (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (lam : ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (R : Fin nr → ℝ) : Prop :=
  (compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V + (reinfMatrix M)ᵀ *ᵥ R - (Fd + lam • Fl) = 0 ∧
    (∀ ik, ((flowMatrix M)ᵀ *ᵥ X) ik ≤ 0) ∧ ∀ r, 0 ≤ R r

/-- Definitional expansion of `IsUnboundedYieldStaticallyAdmissible`. -/
theorem isUnboundedYieldStaticallyAdmissible_def (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (lam : ℝ) (X : Fin ni × Fin 3 → ℝ)
    (V : Fin nc → ℝ) (R : Fin nr → ℝ) :
    IsUnboundedYieldStaticallyAdmissible M Fd Fl lam X V R =
      ((compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V + (reinfMatrix M)ᵀ *ᵥ R -
          (Fd + lam • Fl) = 0 ∧
        (∀ ik, ((flowMatrix M)ᵀ *ᵥ X) ik ≤ 0) ∧ ∀ r, 0 ≤ R r) := by rfl

@[simp, grind =]
theorem isUnboundedYieldStaticallyAdmissible_iff {M : MasonryAssembly nb ni nr nc}
    {Fd Fl : Fin nb × Fin 3 → ℝ} {lam : ℝ} {X : Fin ni × Fin 3 → ℝ}
    {V : Fin nc → ℝ} {R : Fin nr → ℝ} :
    IsUnboundedYieldStaticallyAdmissible M Fd Fl lam X V R ↔
      (compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V + (reinfMatrix M)ᵀ *ᵥ R -
          (Fd + lam • Fl) = 0 ∧
        (∀ ik, ((flowMatrix M)ᵀ *ᵥ X) ik ≤ 0) ∧ ∀ r, 0 ≤ R r := Iff.rfl

/-- Unbounded-yield static admissibility holds iff `(X, V, R)` is unilaterally statically
admissible for `M.withReinforcementYield Ry` for some `Ry ≥ 0`. -/
theorem isUnboundedYieldStaticallyAdmissible_iff_exists_yield
    (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ) (lam : ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (R : Fin nr → ℝ) :
    IsUnboundedYieldStaticallyAdmissible M Fd Fl lam X V R ↔
      ∃ Ry : ℝ, 0 ≤ Ry ∧
        IsUnilateralStaticallyAdmissible (M.withReinforcementYield Ry) Fd Fl lam X V R := by
  constructor
  · rintro ⟨heq, hNX, hR0⟩
    refine ⟨∑ r, R r, Finset.sum_nonneg fun r _ ↦ hR0 r, ?_⟩
    simp only [isUnilateralStaticallyAdmissible_iff, isStaticallyAdmissible_iff,
      compatMatrix_withReinforcementYield, MasonryAssembly.withReinforcementYield_constraintMat,
      reinfMatrix_withReinforcementYield, flowMatrix_withReinforcementYield,
      MasonryAssembly.withReinforcementYield_reinforcementYield]
    refine ⟨⟨heq, hNX, fun r ↦ sub_nonpos.mpr ?_⟩, hR0⟩
    exact Finset.single_le_sum (fun r' _ ↦ hR0 r') (Finset.mem_univ r)
  · rintro ⟨Ry, _, huni⟩
    simp only [isUnilateralStaticallyAdmissible_iff, isStaticallyAdmissible_iff,
      compatMatrix_withReinforcementYield, MasonryAssembly.withReinforcementYield_constraintMat,
      reinfMatrix_withReinforcementYield, flowMatrix_withReinforcementYield,
      MasonryAssembly.withReinforcementYield_reinforcementYield] at huni
    exact ⟨huni.1.1, huni.1.2.1, huni.2⟩

/-- Unbounded-yield static admissibility holds iff `(X, V, R)` is strictly below yield and
unilaterally statically admissible for all sufficiently large `Ry ≥ Ry₀ > 0`. -/
theorem isUnboundedYieldStaticallyAdmissible_iff_forall_large_yield
    (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ) (lam : ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (R : Fin nr → ℝ) :
    IsUnboundedYieldStaticallyAdmissible M Fd Fl lam X V R ↔
      ∃ Ry₀ : ℝ, 0 < Ry₀ ∧ ∀ Ry : ℝ, Ry₀ ≤ Ry →
        (∀ r, R r < Ry) ∧
        IsUnilateralStaticallyAdmissible (M.withReinforcementYield Ry) Fd Fl lam X V R := by
  constructor
  · rintro ⟨heq, hNX, hR0⟩
    have hsum_nonneg : 0 ≤ ∑ r : Fin nr, R r := Finset.sum_nonneg fun r _ ↦ hR0 r
    refine ⟨(∑ r, R r) + 1, by linarith, fun Ry hRy ↦ ?_⟩
    have hlt : ∀ r, R r < Ry := fun r ↦ by
      have hle : R r ≤ ∑ r' : Fin nr, R r' :=
        Finset.single_le_sum (fun r' _ ↦ hR0 r') (Finset.mem_univ r)
      linarith
    refine ⟨hlt, ?_⟩
    simp only [isUnilateralStaticallyAdmissible_iff, isStaticallyAdmissible_iff,
      compatMatrix_withReinforcementYield, MasonryAssembly.withReinforcementYield_constraintMat,
      reinfMatrix_withReinforcementYield, flowMatrix_withReinforcementYield,
      MasonryAssembly.withReinforcementYield_reinforcementYield]
    exact ⟨⟨heq, hNX, fun r ↦ sub_nonpos.mpr (hlt r).le⟩, hR0⟩
  · rintro ⟨Ry₀, _, hforall⟩
    obtain ⟨_, huni⟩ := hforall Ry₀ le_rfl
    simp only [isUnilateralStaticallyAdmissible_iff, isStaticallyAdmissible_iff,
      compatMatrix_withReinforcementYield, MasonryAssembly.withReinforcementYield_constraintMat,
      reinfMatrix_withReinforcementYield, flowMatrix_withReinforcementYield,
      MasonryAssembly.withReinforcementYield_reinforcementYield] at huni
    exact ⟨huni.1.1, huni.1.2.1, huni.2⟩

/-- Asymptotic equivalence of the rigid-reinforcement MCP (`C *ᵥ U = 0`, unbounded yield) with
`IsUnilateralMCPSolution (M.withReinforcementYield Ry)` for all sufficiently large `Ry ≥ Ry₀`:
`(U, b, X, V, R)` solves the rigid-reinforcement MCP iff it solves the unilateral MCP for all
sufficiently large yield limits `Ry`. -/
theorem rigidReinf_mcp_iff_large_yield (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ) (lam : ℝ)
    (U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ)
    (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) (R : Fin nr → ℝ) :
    (IsRigidReinfKinematicallyCompatible M del u U b ∧
      IsUnboundedYieldStaticallyAdmissible M Fd Fl lam X V R ∧
      b ⬝ᵥ ((flowMatrix M)ᵀ *ᵥ X) = 0) ↔
      ∃ Ry₀ : ℝ, 0 < Ry₀ ∧ ∀ Ry : ℝ, Ry₀ ≤ Ry →
        IsUnilateralMCPSolution (M.withReinforcementYield Ry) Fd Fl del u lam U b X V R := by
  constructor
  · rintro ⟨hkin, hstat, hcompB⟩
    obtain ⟨Ry₀, hRy₀, hlarge⟩ :=
      (isUnboundedYieldStaticallyAdmissible_iff_forall_large_yield M Fd Fl lam X V R).mp hstat
    refine ⟨Ry₀, hRy₀, fun Ry hRy ↦ ?_⟩
    obtain ⟨_, huni⟩ := hlarge Ry hRy
    refine ⟨⟨?_, huni.1, ?_, ?_⟩, huni.2⟩
    · have hkin' := hkin.isKinematicallyCompatible
      simpa only [isKinematicallyCompatible_iff, compatMatrix_withReinforcementYield,
        MasonryAssembly.withReinforcementYield_constraintMat,
          dilatancyMatrix_withReinforcementYield,
        reinfMatrix_withReinforcementYield] using hkin'
    · rw [flowMatrix_withReinforcementYield]
      exact hcompB
    · rw [reinfMatrix_withReinforcementYield, hkin.2.2.2, zero_dotProduct]
  · rintro ⟨Ry₀, _, hforall⟩
    have hmcp₀ := hforall Ry₀ le_rfl
    have hR0 : ∀ r, 0 ≤ R r := hmcp₀.2
    let Ry₁ := max Ry₀ ((∑ r : Fin nr, R r) + 1)
    have hmcp₁ := hforall Ry₁ (le_max_left _ _)
    have hlt₁ : ∀ r, R r < (M.withReinforcementYield Ry₁).reinforcementYield := fun r ↦ by
      rw [MasonryAssembly.withReinforcementYield_reinforcementYield]
      have hle : R r ≤ ∑ r' : Fin nr, R r' :=
        Finset.single_le_sum (fun r' _ ↦ hR0 r') (Finset.mem_univ r)
      have hmax : (∑ r' : Fin nr, R r') + 1 ≤ Ry₁ := le_max_right _ _
      linarith
    obtain ⟨_, hrigid₁⟩ := mcp_reinf_opening_eq_zero_of_lt_yield hmcp₁.1 hlt₁
    have hrigid : IsRigidReinfKinematicallyCompatible M del u U b := by
      simpa only [isRigidReinfKinematicallyCompatible_iff, compatMatrix_withReinforcementYield,
        MasonryAssembly.withReinforcementYield_constraintMat,
        dilatancyMatrix_withReinforcementYield, reinfMatrix_withReinforcementYield] using hrigid₁
    have hstat : IsUnboundedYieldStaticallyAdmissible M Fd Fl lam X V R := by
      refine (isUnboundedYieldStaticallyAdmissible_iff_exists_yield M Fd Fl lam X V R).mpr
        ⟨Ry₁, ?_, hmcp₁.1.2.1, hR0⟩
      have hsum_nonneg : 0 ≤ ∑ r : Fin nr, R r := Finset.sum_nonneg fun r _ ↦ hR0 r
      have hmax : (∑ r : Fin nr, R r) + 1 ≤ Ry₁ := le_max_right _ _
      linarith
    have hcompB : b ⬝ᵥ ((flowMatrix M)ᵀ *ᵥ X) = 0 := by
      simpa only [flowMatrix_withReinforcementYield] using hmcp₁.1.2.2.1
    exact ⟨hrigid, hstat, hcompB⟩

end LimitAnalysisCore

end Papers.arxiv_2509_02559
