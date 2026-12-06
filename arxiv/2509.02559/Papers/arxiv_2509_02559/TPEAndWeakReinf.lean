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

public import Papers.arxiv_2509_02559.KinematicLA
public import Papers.arxiv_2509_02559.TwoBlockWall

/-!
# Total Potential Energy and Weak Reinforcement Design

Iterative total potential energy (`TPE`) minimization under prescribed interface distortions and
support settlements, settlement adaptability and associative collapse-load invariance, weak
reinforcement monotonicity and strict strengthening theorems, and a concrete nondegenerate
`twoBlockWall` witness, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), following Sections 5 and 6 of Fraddosio, Lasorella, Piccioni, and Sacco (*Limit
Analysis Approach for Optimal Reinforcement Design of Masonry Structures: the Weak Reinforcement
Concept*, `arXiv:2509.02559`).

## Main declarations

* **Total potential energy minimization and MCP equivalence**:
  `Papers.arxiv_2509_02559.tpeEnergy`, `Papers.arxiv_2509_02559.tpeEnergy_def`,
  `Papers.arxiv_2509_02559.IsTPEIterFeasible`,
  `Papers.arxiv_2509_02559.isTPEIterFeasible_def`,
  `Papers.arxiv_2509_02559.isTPEIterFeasible_iff`,
  `Papers.arxiv_2509_02559.IsTPEIterOptimal`,
  `Papers.arxiv_2509_02559.isTPEIterOptimal_def`,
  `Papers.arxiv_2509_02559.isTPEIterOptimal_iff`,
  `Papers.arxiv_2509_02559.tpeIter_optimal_exists_dual`,
  `Papers.arxiv_2509_02559.tpe_assoc_attains_mcp_of_safe_load`,
  `Papers.arxiv_2509_02559.tpe_assoc_unbounded_above_collapse`,
  `Papers.arxiv_2509_02559.tpe_nonassoc_fixed_point_isUnilateralMCPSolution`,
  `Papers.arxiv_2509_02559.isTPEIterOptimal_of_isUnilateralMCPSolution`.
* **Settlement adaptability, invariance, and weak reinforcement design**:
  `Papers.arxiv_2509_02559.addReinforcement_preserves_settlement_kinematics`,
  `Papers.arxiv_2509_02559.kla_assoc_support_settlement_invariance_of_compatible`,
  `Papers.arxiv_2509_02559.kla_assoc_settlement_invariance_of_compatible`,
  `Papers.arxiv_2509_02559.addReinforcement_unilateralSLA1_feasible`,
  `Papers.arxiv_2509_02559.addReinforcement_sla2_feasible`,
  `Papers.arxiv_2509_02559.addReinforcement_sSup_sla2_le`,
  `Papers.arxiv_2509_02559.isAssociativeKLAFeasible_addReinforcement_iff`,
  `Papers.arxiv_2509_02559.klaObjective_addReinforcement`,
  `Papers.arxiv_2509_02559.addReinforcement_assocKLA_feasible_and_obj_le`,
  `Papers.arxiv_2509_02559.addReinforcement_sInf_kla_le`,
  `Papers.arxiv_2509_02559.addReinforcement_assocKLA_strict_increase_of_pos_opening`.
* **Nondegenerate two-block wall witness**:
  `Papers.arxiv_2509_02559.twoBlockWall_assoc_kla_sla2_and_strict_increase`.

## Source correspondence

* `paper_05.tex` (`arXiv:2509.02559`), Section 5:
  - Total potential energy objective and iterative minimization
    (Eq. (33) with Eq. (10), `paper_05.tex:308,622–626`): `tpeEnergy`, `IsTPEIterFeasible`,
    `IsTPEIterOptimal`, `tpeIter_optimal_exists_dual`, `tpe_assoc_attains_mcp_of_safe_load`,
    `tpe_assoc_unbounded_above_collapse`, `tpe_nonassoc_fixed_point_isUnilateralMCPSolution`,
    `isTPEIterOptimal_of_isUnilateralMCPSolution`.
* `paper_05.tex` (`arXiv:2509.02559`), Section 6:
  - Settlement adaptability and collapse-load invariance under interface distortions and support
    settlements:
    `addReinforcement_preserves_settlement_kinematics`,
    `kla_assoc_support_settlement_invariance_of_compatible`,
    `kla_assoc_settlement_invariance_of_compatible`.
  - Weak reinforcement monotonicity and strict strengthening:
    `addReinforcement_unilateralSLA1_feasible`, `addReinforcement_sla2_feasible`,
    `addReinforcement_sSup_sla2_le`, `isAssociativeKLAFeasible_addReinforcement_iff`,
    `klaObjective_addReinforcement`, `addReinforcement_assocKLA_feasible_and_obj_le`,
    `addReinforcement_sInf_kla_le`,
    `addReinforcement_assocKLA_strict_increase_of_pos_opening`.

## Formalization notes

Two formalization notes apply to Sections 5 and 6 of `arXiv:2509.02559v1`:

1. **Support-constraint equality in iterative TPE and KLA**: The kinematic constraint
   $\mathbf{D}\mathbf{U} - \mathbf{u} = \mathbf{0}$ is included explicitly in `IsTPEIterFeasible`
   and `IsKLAIterFeasible`, allowing arbitrary prescribed support settlements `u : Fin nc → ℝ`
   throughout `tpe_assoc_attains_mcp_of_safe_load`, `tpe_assoc_unbounded_above_collapse`, and
   `kla_assoc_support_settlement_invariance_of_compatible`.
2. **Nonnegativity and distortion hypotheses**: Deducing reinforcement compatibility
   $\mathbf{C}\mathbf{U} \ge \mathbf{0}$ from joint kinematics requires $0 \le \widetilde{\mu}$
   (or $0 \le \mu$ under associativity), $0 \le R_y$, and vanishing distortions
   $\boldsymbol{\delta}_i = \mathbf{0}$ on reinforced interfaces, which are stated explicitly.
-/

public section

namespace Papers.arxiv_2509_02559

open Matrix

/-! ### Total Potential Energy Approach (Section 5, Eqs. 32–33) -/

section TotalPotentialEnergy
variable {nb ni nr nc : ℕ}

/-- Iterative total potential energy:
$-(\Delta\mathbf{N}\boldsymbol{\beta}^{\star})^{\mathrm{T}}\mathbf{X}^{\star} +
\mathbf{U}^{\mathrm{T}}(R_y \mathbf{c}) - \mathbf{U}^{\mathrm{T}}(\mathbf{F}^d +
\lambda_a \mathbf{F}^\ell)$. -/
noncomputable def tpeEnergy (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (lamA : ℝ) (Xstar : Fin ni × Fin 3 → ℝ)
    (bstar : Fin ni × Fin 5 → ℝ) (U : Fin nb × Fin 3 → ℝ) : ℝ :=
  -(flowDiffMatrix M *ᵥ bstar) ⬝ᵥ Xstar +
    U ⬝ᵥ (M.reinforcementYield • reinfPullVec M) - U ⬝ᵥ (Fd + lamA • Fl)

/-- Definitional expansion of `tpeEnergy`. -/
theorem tpeEnergy_def (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    (lamA : ℝ) (Xstar : Fin ni × Fin 3 → ℝ) (bstar : Fin ni × Fin 5 → ℝ)
    (U : Fin nb × Fin 3 → ℝ) :
    tpeEnergy M Fd Fl lamA Xstar bstar U =
      -(flowDiffMatrix M *ᵥ bstar) ⬝ᵥ Xstar +
        U ⬝ᵥ (M.reinforcementYield • reinfPullVec M) - U ⬝ᵥ (Fd + lamA • Fl) := by rfl

/-- Feasibility for iterative total potential energy minimization (Eq. (33) with Eq. (10),
`paper_05.tex:308,622–626`):
$\mathbf{B}\mathbf{U} - \boldsymbol{\delta} - \mathbf{N}\boldsymbol{\beta} +
\Delta\mathbf{N}\boldsymbol{\beta}^{\star} = 0$, $\mathbf{D}\mathbf{U} - \mathbf{u} = 0$, and
$\boldsymbol{\beta} \ge 0$. -/
def IsTPEIterFeasible (M : MasonryAssembly nb ni nr nc) (del : Fin ni × Fin 3 → ℝ)
    (u : Fin nc → ℝ) (bstar : Fin ni × Fin 5 → ℝ) (U : Fin nb × Fin 3 → ℝ)
    (b : Fin ni × Fin 5 → ℝ) : Prop :=
  compatMatrix M *ᵥ U - del - flowMatrix M *ᵥ b + flowDiffMatrix M *ᵥ bstar = 0 ∧
    M.constraintMat *ᵥ U - u = 0 ∧ ∀ ik, 0 ≤ b ik

/-- Definitional expansion of `IsTPEIterFeasible`. -/
theorem isTPEIterFeasible_def (M : MasonryAssembly nb ni nr nc) (del : Fin ni × Fin 3 → ℝ)
    (u : Fin nc → ℝ) (bstar : Fin ni × Fin 5 → ℝ) (U : Fin nb × Fin 3 → ℝ)
    (b : Fin ni × Fin 5 → ℝ) :
    IsTPEIterFeasible M del u bstar U b =
      (compatMatrix M *ᵥ U - del - flowMatrix M *ᵥ b + flowDiffMatrix M *ᵥ bstar = 0 ∧
        M.constraintMat *ᵥ U - u = 0 ∧ ∀ ik, 0 ≤ b ik) := by rfl

@[simp, grind =]
theorem isTPEIterFeasible_iff {M : MasonryAssembly nb ni nr nc}
    {del : Fin ni × Fin 3 → ℝ} {u : Fin nc → ℝ} {bstar : Fin ni × Fin 5 → ℝ}
    {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ} :
    IsTPEIterFeasible M del u bstar U b ↔
      compatMatrix M *ᵥ U - del - flowMatrix M *ᵥ b + flowDiffMatrix M *ᵥ bstar = 0 ∧
        M.constraintMat *ᵥ U - u = 0 ∧ ∀ ik, 0 ≤ b ik :=
  Iff.rfl

/-- Optimality for iterative total potential energy minimization: `(U, b)`
is `IsTPEIterFeasible` and minimizes `tpeEnergy M Fd Fl lamA Xstar bstar`. -/
def IsTPEIterOptimal (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    (lamA : ℝ) (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ) (bstar : Fin ni × Fin 5 → ℝ)
    (Xstar : Fin ni × Fin 3 → ℝ) (U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ) : Prop :=
  IsTPEIterFeasible M del u bstar U b ∧
    ∀ U' b', IsTPEIterFeasible M del u bstar U' b' →
      tpeEnergy M Fd Fl lamA Xstar bstar U ≤ tpeEnergy M Fd Fl lamA Xstar bstar U'

/-- Definitional expansion of `IsTPEIterOptimal`. -/
theorem isTPEIterOptimal_def (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    (lamA : ℝ) (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ) (bstar : Fin ni × Fin 5 → ℝ)
    (Xstar : Fin ni × Fin 3 → ℝ) (U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ) :
    IsTPEIterOptimal M Fd Fl lamA del u bstar Xstar U b =
      (IsTPEIterFeasible M del u bstar U b ∧
        ∀ U' b', IsTPEIterFeasible M del u bstar U' b' →
          tpeEnergy M Fd Fl lamA Xstar bstar U ≤
            tpeEnergy M Fd Fl lamA Xstar bstar U') := by rfl

@[simp, grind =]
theorem isTPEIterOptimal_iff {M : MasonryAssembly nb ni nr nc}
    {Fd Fl : Fin nb × Fin 3 → ℝ} {lamA : ℝ} {del : Fin ni × Fin 3 → ℝ}
    {u : Fin nc → ℝ} {bstar : Fin ni × Fin 5 → ℝ} {Xstar : Fin ni × Fin 3 → ℝ}
    {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ} :
    IsTPEIterOptimal M Fd Fl lamA del u bstar Xstar U b ↔
      IsTPEIterFeasible M del u bstar U b ∧
        ∀ U' b', IsTPEIterFeasible M del u bstar U' b' →
          tpeEnergy M Fd Fl lamA Xstar bstar U ≤ tpeEnergy M Fd Fl lamA Xstar bstar U' :=
  Iff.rfl

private noncomputable def tpeRowMat {nb : ℕ} : Matrix Empty (Fin nb × Fin 3) ℝ := Empty.elim

private lemma tpeMixPrimalFeasible_iff (M : MasonryAssembly nb ni nr nc)
    (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ) (bstar : Fin ni × Fin 5 → ℝ)
    (U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ) :
    IsMixPrimalFeasible (genMat1 M (tpeRowMat (nb := nb))) (genMat2 M)
        (genRhs M del u bstar Empty.elim) U b ↔
      IsTPEIterFeasible M del u bstar U b := by
  rw [genMixPrimalFeasible_iff, isTPEIterFeasible_iff]
  simp only [Subsingleton.elim (tpeRowMat *ᵥ U) Empty.elim, true_and]

private lemma tpeMixPrimalOptimal_iff (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (lamA : ℝ) (del : Fin ni × Fin 3 → ℝ)
    (u : Fin nc → ℝ) (bstar : Fin ni × Fin 5 → ℝ) (Xstar : Fin ni × Fin 3 → ℝ)
    (U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ) :
    IsMixPrimalOptimal (genMat1 M (tpeRowMat (nb := nb))) (genMat2 M)
        (genRhs M del u bstar Empty.elim) (genCost M (Fd + lamA • Fl)) 0 U b ↔
      IsTPEIterOptimal M Fd Fl lamA del u bstar Xstar U b := by
  simp only [isMixPrimalOptimal_iff, isTPEIterOptimal_iff, tpeMixPrimalFeasible_iff,
    zero_dotProduct, add_zero, genCost_def,
    dotProduct_comm (M.reinforcementYield • reinfPullVec M - (Fd + lamA • Fl)), dotProduct_sub,
    tpeEnergy_def, add_sub_assoc, add_le_add_iff_left]

private lemma tpeMixDualFeasible_sla2_iff (M : MasonryAssembly nb ni nr nc)
    (Fd Fl : Fin nb × Fin 3 → ℝ) (lamA : ℝ) (X : Fin ni × Fin 3 → ℝ) (V : Fin nc → ℝ) :
    IsMixDualFeasible (genMat1 M (tpeRowMat (nb := nb))) (genMat2 M)
        (genCost M (Fd + lamA • Fl)) 0 (genDualVec X V Empty.elim) ↔
      IsSLA2Feasible M Fd Fl lamA (X + reinfWrench M (fun _ ↦ M.reinforcementYield)) V := by
  rw [genMixDualFeasible_sla2_iff, isSLA2Feasible_iff, empty_transpose_mulVec, add_zero]

/-- Dual multiplier extraction from an optimal iterative TPE solution:
there exist equilibrated admissible `(X, V)` satisfying contact complementarity and the exact
TPE duality identity. -/
theorem tpeIter_optimal_exists_dual
    (M : MasonryAssembly nb ni nr nc) {Fd Fl : Fin nb × Fin 3 → ℝ} {lamA : ℝ}
    {del : Fin ni × Fin 3 → ℝ} {u : Fin nc → ℝ} {bstar : Fin ni × Fin 5 → ℝ}
    {Xstar : Fin ni × Fin 3 → ℝ} {U : Fin nb × Fin 3 → ℝ} {b : Fin ni × Fin 5 → ℝ}
    (hopt : IsTPEIterOptimal M Fd Fl lamA del u bstar Xstar U b) :
    ∃ X V, (compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V +
          M.reinforcementYield • reinfPullVec M - (Fd + lamA • Fl) = 0 ∧
        (∀ ik, ((flowMatrix M)ᵀ *ᵥ X) ik ≤ 0) ∧ b ⬝ᵥ ((flowMatrix M)ᵀ *ᵥ X) = 0 ∧
        tpeEnergy M Fd Fl lamA Xstar bstar U =
          -(flowDiffMatrix M *ᵥ bstar) ⬝ᵥ (Xstar - X) - del ⬝ᵥ X - u ⬝ᵥ V := by
  obtain ⟨X, V, z, heq, hNX, hcomp, hEq⟩ := genIter_optimal_exists_dual M (tpeRowMat (nb := nb))
    ((tpeMixPrimalOptimal_iff M Fd Fl lamA del u bstar Xstar U b).mpr hopt)
  rw [empty_transpose_mulVec, add_zero] at heq
  have hE0 : (Empty.elim : Empty → ℝ) ⬝ᵥ z = 0 := by simp [dotProduct]
  rw [hE0, zero_sub, genCost_def, dotProduct_comm _ U, dotProduct_sub] at hEq
  refine ⟨X, V, heq, hNX, hcomp, ?_⟩
  rw [tpeEnergy_def, add_sub_assoc, hEq]
  simp_rw [sub_dotProduct, dotProduct_sub, neg_dotProduct]
  ring

/-- Under associative friction (`M.dilatancyCoeff = M.frictionCoeff`, `0 ≤ M.frictionCoeff`,
`0 ≤ M.reinforcementYield`) and vanishing distortions on reinforced interfaces, if TPE at
`(del, u, 0)` is feasible and `lamA` is unilaterally statically admissible, then TPE attains
optimality and yields a unilateral MCP solution at `lamA`. -/
theorem tpe_assoc_attains_mcp_of_safe_load
    (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ) (lamA : ℝ)
    (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ) (hmu : 0 ≤ M.frictionCoeff)
    (hRy : 0 ≤ M.reinforcementYield) (hassoc : M.dilatancyCoeff = M.frictionCoeff)
    (hdel : ∀ r : Fin nr, ∀ c : Fin 3, del ((M.reinforcements r).interface, c) = 0)
    (hP : ∃ U₀ b₀, IsTPEIterFeasible M del u 0 U₀ b₀)
    (hS : ∃ X₀ V₀ R₀, IsUnilateralStaticallyAdmissible M Fd Fl lamA X₀ V₀ R₀) :
    ∃ U b X V, IsTPEIterOptimal M Fd Fl lamA del u 0 0 U b ∧
      IsUnilateralMCPSolution M Fd Fl del u lamA U b X V (fun _ ↦ M.reinforcementYield) := by
  obtain ⟨U₀, b₀, hP₀⟩ := hP
  obtain ⟨X₀, V₀, R₀, hS₀⟩ := hS
  obtain ⟨X₂, V₂, hS₂⟩ := (exists_isUnilateralSLA1Feasible_iff_exists_isSLA2Feasible M Fd Fl lamA
    hmu hRy).mp ⟨X₀, V₀, R₀, (isUnilateralSLA1Feasible_iff).mpr hS₀⟩
  have hD₂ : IsMixDualFeasible (genMat1 M (tpeRowMat (nb := nb))) (genMat2 M)
      (genCost M (Fd + lamA • Fl)) 0 (genDualVec
        (X₂ - reinfWrench M (fun _ ↦ M.reinforcementYield)) V₂ Empty.elim) := by
    rwa [tpeMixDualFeasible_sla2_iff, sub_add_cancel]
  obtain ⟨U, b, _, hx, _, _⟩ := exists_isMixPrimalOptimal_and_isMixDualOptimal_of_feasible
    ⟨U₀, b₀, (tpeMixPrimalFeasible_iff M del u 0 U₀ b₀).mpr hP₀⟩ ⟨_, hD₂⟩
  have hopt := (tpeMixPrimalOptimal_iff M Fd Fl lamA del u 0 0 U b).mp hx
  obtain ⟨X, V, heq, hNX, hcomp, _⟩ := tpeIter_optimal_exists_dual M hopt
  obtain ⟨hB, hD, hb⟩ := (isTPEIterFeasible_iff).mp ((isTPEIterOptimal_iff).mp hopt).1
  obtain ⟨hN, _⟩ := flowDiffMatrix_eq_zero_of_eq M hassoc
  exact ⟨U, b, X, V, hopt, unilateralMCP_of_fixedPoint M Fd Fl lamA del u U b X V
    (by simpa only [Matrix.mulVec_zero, add_zero, hN] using hB) hD hb heq hNX hcomp
    (by rw [hassoc]; exact hmu) hRy hdel⟩

/-- Collapse unboundedness of TPE above the static collapse load: when `0 ≤ M.frictionCoeff`,
`0 ≤ M.reinforcementYield`, TPE at `(del, u, 0)` is feasible, and `lamA` is not unilaterally
statically admissible, `tpeEnergy M Fd Fl lamA 0 0` is unbounded below. -/
theorem tpe_assoc_unbounded_above_collapse
    (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ) (lamA : ℝ)
    (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ) (hmu : 0 ≤ M.frictionCoeff)
    (hRy : 0 ≤ M.reinforcementYield)
    (hP : ∃ U₀ b₀, IsTPEIterFeasible M del u 0 U₀ b₀)
    (hunsat : ¬ ∃ X V R, IsUnilateralStaticallyAdmissible M Fd Fl lamA X V R) :
    ∀ K : ℝ, ∃ U b, IsTPEIterFeasible M del u 0 U b ∧ tpeEnergy M Fd Fl lamA 0 0 U < K := by
  obtain ⟨U₀, b₀, hP₀⟩ := hP
  have hinfeas : ¬ ∃ y, IsMixDualFeasible (genMat1 M (tpeRowMat (nb := nb)))
      (genMat2 M) (genCost M (Fd + lamA • Fl)) 0 y := by
    rintro ⟨y, hy⟩
    have hy_eq : y = genDualVec (fun ic ↦ -y (.inl ic)) (fun c ↦ -y (.inr (.inl c))) Empty.elim :=
      by ext (ic | c | w) <;> [simp; simp; exact w.elim]
    rw [hy_eq, tpeMixDualFeasible_sla2_iff] at hy
    obtain ⟨X, V, R, hR⟩ := (exists_isUnilateralSLA1Feasible_iff_exists_isSLA2Feasible M Fd Fl lamA
      hmu hRy).mpr ⟨_, _, hy⟩
    exact hunsat ⟨X, V, R, (isUnilateralSLA1Feasible_iff).mp hR⟩
  intro K
  obtain ⟨U, b, hfeas, hlt⟩ := not_bddBelow_mixPrimal_of_dual_infeasible
    ⟨U₀, b₀, (tpeMixPrimalFeasible_iff M del u 0 U₀ b₀).mpr hP₀⟩ hinfeas K
  rw [zero_dotProduct, add_zero, genCost_def, dotProduct_comm _ U, dotProduct_sub] at hlt
  refine ⟨U, b, (tpeMixPrimalFeasible_iff M del u 0 U b).mp hfeas, ?_⟩
  rwa [tpeEnergy_def, Matrix.mulVec_zero, neg_zero, zero_dotProduct, zero_add]

/-- Forward fixed-point theorem for non-associative iterative TPE: a
fixed-point `(U, b)` with `bstar = b` paired with equilibrated admissible `(X, V)` satisfying
`b ⬝ᵥ (Nᵀ X) = 0` yields a unilateral MCP solution at `lamA`. -/
theorem tpe_nonassoc_fixed_point_isUnilateralMCPSolution
    (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ) (lamA : ℝ)
    (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ) {U : Fin nb × Fin 3 → ℝ}
    {b : Fin ni × Fin 5 → ℝ} {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ}
    (hfeas : IsTPEIterFeasible M del u b U b)
    (heq : (compatMatrix M)ᵀ *ᵥ X + M.constraintMatᵀ *ᵥ V +
      M.reinforcementYield • reinfPullVec M - (Fd + lamA • Fl) = 0)
    (hNX : ∀ ik, ((flowMatrix M)ᵀ *ᵥ X) ik ≤ 0) (hcomp : b ⬝ᵥ ((flowMatrix M)ᵀ *ᵥ X) = 0)
    (hdil : 0 ≤ M.dilatancyCoeff) (hRy : 0 ≤ M.reinforcementYield)
    (hdel : ∀ r : Fin nr, ∀ c : Fin 3, del ((M.reinforcements r).interface, c) = 0) :
    IsUnilateralMCPSolution M Fd Fl del u lamA U b X V (fun _ ↦ M.reinforcementYield) := by
  obtain ⟨hB, hD, hb⟩ := (isTPEIterFeasible_iff).mp hfeas
  exact unilateralMCP_of_fixedPoint M Fd Fl lamA del u U b X V
    (compat_sub_dilatancy M hB) hD hb heq hNX hcomp hdil hRy hdel

/-- Converse fixed-point theorem for non-associative iterative TPE: every
unilateral MCP solution at `lamA` with yielded reinforcements `fun _ ↦ M.reinforcementYield`
attains `IsTPEIterOptimal M Fd Fl lamA del u b X U b`. -/
theorem isTPEIterOptimal_of_isUnilateralMCPSolution
    (M : MasonryAssembly nb ni nr nc) {Fd Fl : Fin nb × Fin 3 → ℝ} {lamA : ℝ}
    {del : Fin ni × Fin 3 → ℝ} {u : Fin nc → ℝ} {U : Fin nb × Fin 3 → ℝ}
    {b : Fin ni × Fin 5 → ℝ} {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ}
    (hmcp : IsUnilateralMCPSolution M Fd Fl del u lamA U b X V (fun _ ↦ M.reinforcementYield)) :
    IsTPEIterOptimal M Fd Fl lamA del u b X U b :=
  (tpeMixPrimalOptimal_iff M Fd Fl lamA del u b X U b).mp
    (genIter_optimal_of_mcp M tpeRowMat (z := (Empty.elim : Empty → ℝ)) (rhs := Fd + lamA • Fl)
      hmcp (Subsingleton.elim _ _) (by rw [empty_transpose_mulVec, add_zero]))

end TotalPotentialEnergy

/-! ### Settlement Adaptability, Invariance, and Weak Reinforcement Design (Section 6) -/

section SettlementAndWeakReinforcement
variable {nb ni nr nc : ℕ}

/-- Adding a reinforcement `r` preserves kinematic compatibility under settlement `(del, u)`
whenever `0 ≤ M.dilatancyCoeff` and `del` vanishes at `r.interface`. -/
theorem addReinforcement_preserves_settlement_kinematics
    (M : MasonryAssembly nb ni nr nc) (r : Reinforcement ni) (del : Fin ni × Fin 3 → ℝ)
    (u : Fin nc → ℝ) (U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ)
    (hkin : IsKinematicallyCompatible M del u U b) (hdil : 0 ≤ M.dilatancyCoeff)
    (hdel : ∀ c : Fin 3, del (r.interface, c) = 0) :
    IsKinematicallyCompatible (M.addReinforcement r) del u U b := by
  obtain ⟨hB, hD, hb, hCU⟩ := (isKinematicallyCompatible_iff).mp hkin
  refine (isKinematicallyCompatible_iff).mpr ⟨
    by simpa only [compatMatrix_addReinforcement, dilatancyMatrix_addReinforcement] using hB,
    by simpa only [MasonryAssembly.addReinforcement_constraintMat] using hD, hb, fun k ↦ ?_⟩
  cases k using Fin.lastCases with
  | cast k => rw [reinfMatrix_addReinforcement_castSucc]; exact hCU k
  | last =>
    rw [reinfMatrix_addReinforcement_last]
    exact localReinfRow_dotProduct_nonneg_of_compat M r.interface r.side U del b
      (by rw [sub_sub, sub_eq_zero] at hB; exact hB) hb hdil hdel

/-- Settlement invariance of the associative collapse multiplier under combined interface
distortions `del` and prescribed support settlements `u`: under associative
friction, superimposing a settlement-accommodating mechanism `(U₀, b₀)` (`B U₀ - del - N b₀ = 0`,
`D U₀ - u = 0`, `0 ≤ b₀`, `U₀ ⬝ᵥ Fl = 0`, `b₀ ⬝ᵥ (Nᵀ (X_tot - W(Ry))) = 0`) onto an optimal
homogeneous mechanism `(U_hom, b_hom)` solves the settled KLA problem including the support
reaction work term `u ⬝ᵥ V` at the same collapse multiplier `lam`. -/
theorem kla_assoc_support_settlement_invariance_of_compatible
    (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    (del : Fin ni × Fin 3 → ℝ) (u : Fin nc → ℝ)
    {lam : ℝ} {X_tot : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ}
    {U_hom U₀ : Fin nb × Fin 3 → ℝ} {b_hom b₀ : Fin ni × Fin 5 → ℝ}
    (hassoc : M.dilatancyCoeff = M.frictionCoeff)
    (hdil : 0 ≤ M.dilatancyCoeff) (hRy : 0 ≤ M.reinforcementYield)
    (hS : IsSLA2Optimal M Fd Fl lam X_tot V)
    (hK : IsAssociativeKLAOptimal M Fd Fl U_hom b_hom)
    (heq_obj : klaObjective M Fd U_hom = lam)
    (hB₀ : compatMatrix M *ᵥ U₀ - del - flowMatrix M *ᵥ b₀ = 0)
    (hD₀ : M.constraintMat *ᵥ U₀ - u = 0) (hb₀ : ∀ ik, 0 ≤ b₀ ik) (hFl₀ : U₀ ⬝ᵥ Fl = 0)
    (hcomp₀ : b₀ ⬝ᵥ ((flowMatrix M)ᵀ *ᵥ
      (X_tot - reinfWrench M (fun _ ↦ M.reinforcementYield))) = 0) :
    let X := X_tot - reinfWrench M (fun _ ↦ M.reinforcementYield)
    IsKLAIterFeasible M del u Fl 0 (U₀ + U_hom) (b₀ + b_hom) ∧
      klaIterObjective M Fd del X 0 (U₀ + U_hom) + u ⬝ᵥ V = lam ∧
      ∀ U' b', IsKLAIterFeasible M del u Fl 0 U' b' →
        klaIterObjective M Fd del X 0 (U₀ + U_hom) + u ⬝ᵥ V ≤
          klaIterObjective M Fd del X 0 U' + u ⬝ᵥ V := by
  let X := X_tot - reinfWrench M (fun _ ↦ M.reinforcementYield)
  have hcomp₀' : b₀ ⬝ᵥ ((flowMatrix M)ᵀ *ᵥ X) = 0 := hcomp₀
  have hmcp := isUnilateralMCPSolution_of_assoc_kla_sla2_optimal M Fd Fl hassoc hdil hRy hK hS
    heq_obj
  have heq_stat := ((isStaticallyAdmissible_iff).mp
    ((isMCPSolution_iff).mp ((isUnilateralMCPSolution_iff).mp hmcp).1).2.1).1
  obtain ⟨hN, hdiff⟩ := flowDiffMatrix_eq_zero_of_eq M hassoc
  have hvw := virtual_work_identity M Fd Fl del u lam U₀ b₀ X V
    (fun _ ↦ M.reinforcementYield) (by rwa [hN]) hD₀ heq_stat
  simp only [hFl₀, mul_zero, hdiff, Matrix.transpose_zero, Matrix.zero_mulVec, dotProduct_zero,
    sub_zero, hcomp₀', add_zero, sub_self] at hvw
  rw [klaObjective_def] at heq_obj
  have hobj : klaIterObjective M Fd del X 0 (U₀ + U_hom) + u ⬝ᵥ V = lam := by
    rw [klaIterObjective_def, zero_dotProduct, sub_zero, add_dotProduct, heq_obj]
    linarith
  have hfeas : IsKLAIterFeasible M del u Fl 0 (U₀ + U_hom) (b₀ + b_hom) := by
    obtain ⟨hKB, hKD, hKFl, hKb⟩ :=
      (isAssociativeKLAFeasible_iff).mp ((isAssociativeKLAOptimal_iff).mp hK).1
    refine (isKLAIterFeasible_iff).mpr ⟨?_, ?_,
      by rw [add_dotProduct, hFl₀, hKFl, zero_add], fun ik ↦ add_nonneg (hb₀ ik) (hKb ik)⟩
    · rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_zero, add_zero]
      ext ic
      have h1 := congrFun hB₀ ic
      have h2 := congrFun hKB ic
      simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢
      linarith
    · rw [Matrix.mulVec_add, hKD, add_zero]
      exact hD₀
  refine ⟨hfeas, hobj, fun U' b' h' ↦ ?_⟩
  have hwd := mix_weak_duality
    ((klaMixPrimalFeasible_iff M del u Fl 0 U' b').mpr h')
    (klaMixDualFeasible_of_sla2 M Fd Fl ((isSLA2Optimal_iff).mp hS).1)
  rw [genRhs_dotProduct, Matrix.mulVec_zero, sub_zero, zero_dotProduct, add_zero, genCost_def,
    dotProduct_comm _ U'] at hwd
  have h1 : (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ (fun _ : Unit ↦ lam) = lam := by simp [dotProduct]
  rw [h1] at hwd
  rw [hobj, klaIterObjective_def, zero_dotProduct, sub_zero]
  linarith

/-- Settlement invariance of the associative collapse multiplier: under associative friction,
superimposing a settlement-accommodating mechanism `(U₀, b₀)` (`B U₀ - del - N b₀ = 0`,
`D U₀ = 0`, `0 ≤ b₀`, `U₀ ⬝ᵥ Fl = 0`, `b₀ ⬝ᵥ (Nᵀ (X_tot - W(Ry))) = 0`) onto an optimal
homogeneous mechanism `(U_hom, b_hom)` solves the settled iterative KLA problem at the same
collapse multiplier `lam`. -/
theorem kla_assoc_settlement_invariance_of_compatible
    (M : MasonryAssembly nb ni nr nc) (Fd Fl : Fin nb × Fin 3 → ℝ)
    (del : Fin ni × Fin 3 → ℝ) {lam : ℝ} {X_tot : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ}
    {U_hom U₀ : Fin nb × Fin 3 → ℝ} {b_hom b₀ : Fin ni × Fin 5 → ℝ}
    (hassoc : M.dilatancyCoeff = M.frictionCoeff)
    (hdil : 0 ≤ M.dilatancyCoeff) (hRy : 0 ≤ M.reinforcementYield)
    (hS : IsSLA2Optimal M Fd Fl lam X_tot V) (hK : IsAssociativeKLAOptimal M Fd Fl U_hom b_hom)
    (heq_obj : klaObjective M Fd U_hom = lam)
    (hB₀ : compatMatrix M *ᵥ U₀ - del - flowMatrix M *ᵥ b₀ = 0)
    (hD₀ : M.constraintMat *ᵥ U₀ = 0) (hb₀ : ∀ ik, 0 ≤ b₀ ik) (hFl₀ : U₀ ⬝ᵥ Fl = 0)
    (hcomp₀ : b₀ ⬝ᵥ ((flowMatrix M)ᵀ *ᵥ
      (X_tot - reinfWrench M (fun _ ↦ M.reinforcementYield))) = 0) :
    IsKLAIterOptimal M Fd del 0 Fl 0 (X_tot - reinfWrench M (fun _ ↦ M.reinforcementYield))
        (U₀ + U_hom) (b₀ + b_hom) ∧
      klaIterObjective M Fd del (X_tot - reinfWrench M (fun _ ↦ M.reinforcementYield)) 0
        (U₀ + U_hom) = lam := by
  obtain ⟨hfeas, hobj, hmin⟩ := kla_assoc_support_settlement_invariance_of_compatible M Fd Fl del 0
    hassoc hdil hRy hS hK heq_obj hB₀ (by rwa [sub_zero]) hb₀ hFl₀ hcomp₀
  simp only [zero_dotProduct, add_zero] at hobj hmin
  exact ⟨(isKLAIterOptimal_iff).mpr ⟨hfeas, hmin⟩, hobj⟩

/-- Extending `R` by `0` preserves unilateral SLA1 feasibility upon adding reinforcement `r`
(whenever `0 ≤ M.reinforcementYield`). -/
theorem addReinforcement_unilateralSLA1_feasible
    (M : MasonryAssembly nb ni nr nc) (r : Reinforcement ni) (Fd Fl : Fin nb × Fin 3 → ℝ)
    {lam : ℝ} {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ} {R : Fin nr → ℝ}
    (hRy : 0 ≤ M.reinforcementYield) (h : IsUnilateralSLA1Feasible M Fd Fl lam X V R) :
    IsUnilateralSLA1Feasible (M.addReinforcement r) Fd Fl lam X V
      (Fin.snoc (α := fun _ ↦ ℝ) R 0) := by
  obtain ⟨hstat, hR0⟩ :=
    (isUnilateralStaticallyAdmissible_iff).mp ((isUnilateralSLA1Feasible_iff).mp h)
  obtain ⟨heq, hNX, hR⟩ := (isStaticallyAdmissible_iff).mp hstat
  refine (isUnilateralSLA1Feasible_iff).mpr ((isUnilateralStaticallyAdmissible_iff).mpr
    ⟨(isStaticallyAdmissible_iff).mpr
      ⟨?_, by simpa only [flowMatrix_addReinforcement] using hNX, fun k ↦ ?_⟩, fun k ↦ ?_⟩)
  · rwa [compatMatrix_addReinforcement, MasonryAssembly.addReinforcement_constraintMat,
      reinfMatrix_addReinforcement_transpose_mulVec, zero_smul, add_zero]
  · cases k using Fin.lastCases with
    | cast k =>
      simpa only [Fin.snoc_castSucc, MasonryAssembly.addReinforcement_reinforcementYield] using hR k
    | last => rw [Fin.snoc_last, MasonryAssembly.addReinforcement_reinforcementYield]; linarith
  · cases k using Fin.lastCases with
    | cast k => simpa only [Fin.snoc_castSucc] using hR0 k
    | last => simp

/-- Adding reinforcement `r` preserves repaired SLA2 feasibility at the same `(lam, X, V)`
whenever `0 ≤ M.frictionCoeff` and `0 ≤ M.reinforcementYield`. -/
theorem addReinforcement_sla2_feasible
    (M : MasonryAssembly nb ni nr nc) (r : Reinforcement ni) (Fd Fl : Fin nb × Fin 3 → ℝ)
    {lam : ℝ} {X : Fin ni × Fin 3 → ℝ} {V : Fin nc → ℝ}
    (hmu : 0 ≤ M.frictionCoeff) (hRy : 0 ≤ M.reinforcementYield)
    (h : IsSLA2Feasible M Fd Fl lam X V) :
    IsSLA2Feasible (M.addReinforcement r) Fd Fl lam X V := by
  obtain ⟨heq, hNX⟩ := (isSLA2Feasible_iff).mp h
  refine (isSLA2Feasible_iff).mpr ⟨by simpa only [compatMatrix_addReinforcement,
      MasonryAssembly.addReinforcement_constraintMat] using heq, fun ik ↦ ?_⟩
  rw [Pi.sub_apply, exactReinfAdmissibilityOffset_def, flowMatrix_addReinforcement,
    MasonryAssembly.addReinforcement_reinforcementYield]
  have hle := flowMatrix_transpose_reinfWrench_addReinforcement_le M r hmu hRy ik
  rw [flowMatrix_addReinforcement] at hle
  have hNXik := hNX ik
  rw [Pi.sub_apply, exactReinfAdmissibilityOffset_def] at hNXik
  linarith

/-- Adding reinforcement `r` cannot decrease the SLA2 supremum collapse load multiplier
(assuming `0 ≤ M.frictionCoeff`, `0 ≤ M.reinforcementYield`, feasibility of `M`, and boundedness
above of the reinforced SLA2 multipliers). -/
theorem addReinforcement_sSup_sla2_le
    (M : MasonryAssembly nb ni nr nc) (r : Reinforcement ni) (Fd Fl : Fin nb × Fin 3 → ℝ)
    (hmu : 0 ≤ M.frictionCoeff) (hRy : 0 ≤ M.reinforcementYield)
    (hS : ∃ lam X V, IsSLA2Feasible M Fd Fl lam X V)
    (hbdd : BddAbove {lam | ∃ X V, IsSLA2Feasible (M.addReinforcement r) Fd Fl lam X V}) :
    sSup {lam | ∃ X V, IsSLA2Feasible M Fd Fl lam X V} ≤
      sSup {lam | ∃ X V, IsSLA2Feasible (M.addReinforcement r) Fd Fl lam X V} := by
  obtain ⟨lam₀, X₀, V₀, hS₀⟩ := hS
  exact csSup_le_csSup hbdd ⟨lam₀, X₀, V₀, hS₀⟩
    fun lam ⟨X, V, h⟩ ↦ ⟨X, V, addReinforcement_sla2_feasible M r Fd Fl hmu hRy h⟩

/-- Associative KLA feasibility is invariant under adding a reinforcement `r`. -/
theorem isAssociativeKLAFeasible_addReinforcement_iff
    (M : MasonryAssembly nb ni nr nc) (r : Reinforcement ni)
    (Fl U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ) :
    IsAssociativeKLAFeasible (M.addReinforcement r) Fl U b ↔
      IsAssociativeKLAFeasible M Fl U b := by
  simp only [isAssociativeKLAFeasible_iff, compatMatrix_addReinforcement M r,
    flowMatrix_addReinforcement M r, MasonryAssembly.addReinforcement_constraintMat]

/-- Exact update of `klaObjective` upon adding reinforcement `r`. -/
theorem klaObjective_addReinforcement
    (M : MasonryAssembly nb ni nr nc) (r : Reinforcement ni) (Fd U : Fin nb × Fin 3 → ℝ) :
    klaObjective (M.addReinforcement r) Fd U =
      klaObjective M Fd U + M.reinforcementYield * (localReinfRow M r.interface r.side ⬝ᵥ U) := by
  rw [klaObjective_def, MasonryAssembly.addReinforcement_reinforcementYield,
    reinfPullVec_addReinforcement M r, smul_add, add_sub_right_comm, dotProduct_add,
    dotProduct_smul, smul_eq_mul, ← klaObjective_def, dotProduct_comm U]

private lemma localReinfRow_nonneg_of_assocKLA
    (M : MasonryAssembly nb ni nr nc) (r : Reinforcement ni) (Fl U : Fin nb × Fin 3 → ℝ)
    (b : Fin ni × Fin 5 → ℝ) (hmu : 0 ≤ M.frictionCoeff)
    (hK : IsAssociativeKLAFeasible M Fl U b) :
    0 ≤ localReinfRow M r.interface r.side ⬝ᵥ U := by
  obtain ⟨hKB, _, _, hKb⟩ := (isAssociativeKLAFeasible_iff).mp hK
  let Ma := M.withDilatancyCoeff M.frictionCoeff
  have hkin : compatMatrix Ma *ᵥ U = 0 + dilatancyMatrix Ma *ᵥ b := by
    have hB : compatMatrix Ma = compatMatrix M := compatMatrix_withDilatancyCoeff M M.frictionCoeff
    have hN : dilatancyMatrix Ma = flowMatrix M := by
      rw [dilatancyMatrix_def, flowMatrix_def]
      simp [Ma]
    rw [zero_add, hB, hN]
    exact sub_eq_zero.mp hKB
  have hrow : localReinfRow Ma r.interface r.side = localReinfRow M r.interface r.side := by
    rw [localReinfRow_def, localReinfRow_def]
    simp [Ma]
  rw [← hrow]
  exact localReinfRow_dotProduct_nonneg_of_compat Ma r.interface r.side U 0 b hkin hKb hmu
    (fun _ ↦ rfl)

/-- Every associative KLA feasible mechanism `(U, b)` remains feasible after adding `r` and
satisfies `klaObjective M Fd U ≤ klaObjective (M.addReinforcement r) Fd U` whenever
`0 ≤ M.frictionCoeff` and `0 ≤ M.reinforcementYield`. -/
theorem addReinforcement_assocKLA_feasible_and_obj_le
    (M : MasonryAssembly nb ni nr nc) (r : Reinforcement ni)
    (Fd Fl U : Fin nb × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ)
    (hmu : 0 ≤ M.frictionCoeff) (hRy : 0 ≤ M.reinforcementYield)
    (hK : IsAssociativeKLAFeasible M Fl U b) :
    IsAssociativeKLAFeasible (M.addReinforcement r) Fl U b ∧
      klaObjective M Fd U ≤ klaObjective (M.addReinforcement r) Fd U := by
  refine ⟨(isAssociativeKLAFeasible_addReinforcement_iff M r Fl U b).mpr hK, ?_⟩
  rw [klaObjective_addReinforcement]
  exact le_add_of_nonneg_right (mul_nonneg hRy (localReinfRow_nonneg_of_assocKLA M r Fl U b hmu hK))

/-- Adding reinforcement `r` cannot decrease the infimum associative KLA collapse load multiplier
(assuming `0 ≤ M.frictionCoeff`, `0 ≤ M.reinforcementYield`, feasibility, and boundedness below). -/
theorem addReinforcement_sInf_kla_le
    (M : MasonryAssembly nb ni nr nc) (r : Reinforcement ni) (Fd Fl : Fin nb × Fin 3 → ℝ)
    (hmu : 0 ≤ M.frictionCoeff) (hRy : 0 ≤ M.reinforcementYield)
    (hK : ∃ U b, IsAssociativeKLAFeasible M Fl U b)
    (hbdd : BddBelow {z | ∃ U b, IsAssociativeKLAFeasible M Fl U b ∧ z = klaObjective M Fd U}) :
    sInf {z | ∃ U b, IsAssociativeKLAFeasible M Fl U b ∧ z = klaObjective M Fd U} ≤
      sInf {z | ∃ U b, IsAssociativeKLAFeasible (M.addReinforcement r) Fl U b ∧
        z = klaObjective (M.addReinforcement r) Fd U} := by
  obtain ⟨U₀, b₀, hK₀⟩ := hK
  refine le_csInf ⟨klaObjective (M.addReinforcement r) Fd U₀, U₀, b₀,
      (isAssociativeKLAFeasible_addReinforcement_iff M r Fl U₀ b₀).mpr hK₀, rfl⟩ ?_
  rintro _ ⟨U, b, h', rfl⟩
  have h := (isAssociativeKLAFeasible_addReinforcement_iff M r Fl U b).mp h'
  exact (csInf_le hbdd ⟨U, b, h, rfl⟩).trans
    (addReinforcement_assocKLA_feasible_and_obj_le M r Fd Fl U b hmu hRy h).2

/-- Section 6 strict strengthening theorem: when `0 ≤ M.frictionCoeff`, `0 < M.reinforcementYield`,
and every associative KLA optimal mechanism of `M` exhibits strictly positive opening at
`(r.interface, r.side)`, adding reinforcement `r` strictly increases the associative KLA optimal
collapse multiplier. -/
theorem addReinforcement_assocKLA_strict_increase_of_pos_opening
    (M : MasonryAssembly nb ni nr nc) (r : Reinforcement ni) (Fd Fl : Fin nb × Fin 3 → ℝ)
    {U₀ U' : Fin nb × Fin 3 → ℝ} {b₀ b' : Fin ni × Fin 5 → ℝ}
    (hmu : 0 ≤ M.frictionCoeff) (hRy : 0 < M.reinforcementYield)
    (hopt₀ : IsAssociativeKLAOptimal M Fd Fl U₀ b₀)
    (hopt' : IsAssociativeKLAOptimal (M.addReinforcement r) Fd Fl U' b')
    (hpos : ∀ U b, IsAssociativeKLAOptimal M Fd Fl U b →
      0 < localReinfRow M r.interface r.side ⬝ᵥ U) :
    klaObjective M Fd U₀ < klaObjective (M.addReinforcement r) Fd U' := by
  obtain ⟨hopt₀_feas, hopt₀_min⟩ := (isAssociativeKLAOptimal_iff).mp hopt₀
  obtain ⟨hopt'_feas, _⟩ := (isAssociativeKLAOptimal_iff).mp hopt'
  have hfeas' := (isAssociativeKLAFeasible_addReinforcement_iff M r Fl U' b').mp hopt'_feas
  have hle : klaObjective M Fd U₀ ≤ klaObjective M Fd U' := hopt₀_min U' b' hfeas'
  rw [klaObjective_addReinforcement]
  rcases hle.lt_or_eq with hlt | heq
  · exact lt_of_lt_of_le hlt (le_add_of_nonneg_right
      (mul_nonneg hRy.le (localReinfRow_nonneg_of_assocKLA M r Fl U' b' hmu hfeas')))
  · have hoptU' : IsAssociativeKLAOptimal M Fd Fl U' b' :=
      (isAssociativeKLAOptimal_iff).mpr
        ⟨hfeas', fun U'' b'' h'' ↦ heq.symm.trans_le (hopt₀_min U'' b'' h'')⟩
    linarith [mul_pos hRy (hpos U' b' hoptU')]

end SettlementAndWeakReinforcement

/-! ### Nondegenerate `twoBlockWall` Witnesses -/

section TwoBlockWallWitnesses

/-- Concrete associative witness on `twoBlockWall` (`h = 2`, `μ = μ̃ = 1`, `R_y = 10`): adding a
left-extremity reinforcement `(0, .left)` strictly increases the associative KLA collapse load
from `2` to `12`, attaining joint KLA/SLA2 optimality and a unilateral MCP solution. -/
theorem twoBlockWall_assoc_kla_sla2_and_strict_increase :
    let M₀ := twoBlockWall 2 (by norm_num) 1 1 10 (Fin.elim0 : Fin 0 → Reinforcement 1)
    let M₁ := M₀.addReinforcement ⟨0, .left⟩
    let Fd : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 1) then -2 else 0
    let Fl : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 0) then 1 else 0
    let U : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 0) ∨ jc = (1, 1) then 1 else 0
    let b : Fin 1 × Fin 5 → ℝ := fun ik ↦ if ik = (0, 1) then 1 else 0
    let X₁ : Fin 1 × Fin 3 → ℝ := fun ic ↦ match ic.2 with | 0 => 12 | 1 => -2 | 2 => -12
    let V₁ : Fin 3 → ℝ := fun c ↦ match c with | 0 => 12 | 1 => -2 | 2 => -18
    IsAssociativeKLAOptimal M₀ Fd Fl U b ∧ klaObjective M₀ Fd U = 2 ∧
      IsAssociativeKLAOptimal M₁ Fd Fl U b ∧ IsSLA2Optimal M₁ Fd Fl 12 X₁ V₁ ∧
      klaObjective M₁ Fd U = 12 ∧ IsUnilateralMCPSolution M₁ Fd Fl 0 0 12 U b
        (X₁ - reinfWrench M₁ (fun _ ↦ M₁.reinforcementYield)) V₁
        (fun _ ↦ M₁.reinforcementYield) ∧ klaObjective M₀ Fd U < klaObjective M₁ Fd U := by
  intro M₀ M₁ Fd Fl U b X₁ V₁
  let X₀ : Fin 1 × Fin 3 → ℝ := fun ic ↦ match ic.2 with | 0 => 2 | 1 => -2 | 2 => -2
  let V₀ : Fin 3 → ℝ := fun c ↦ match c with | 0 => 2 | 1 => -2 | 2 => -3
  have hM₀_feas : IsAssociativeKLAFeasible M₀ Fl U b := by
    refine (isAssociativeKLAFeasible_iff).mpr ⟨?_, ?_, by simp [dotProduct, Fl, U],
      fun ik ↦ by dsimp only [b]; split_ifs <;> norm_num⟩
    · ext ⟨i, c⟩
      rw [Fin.eq_zero i, Pi.sub_apply, twoBlockWall_compatMatrix_mulVec,
        flowMatrix_mulVec_apply, twoBlockWall_interface_halfLength, twoBlockWall_frictionCoeff,
        localFlowMatAt_mulVec]
      fin_cases c <;> simp [U, b]
    · ext c
      rw [twoBlockWall_constraintMat_mulVec]
      fin_cases c <;> simp [U]
  have hM₁_feas :=
    (isAssociativeKLAFeasible_addReinforcement_iff M₀ ⟨0, .left⟩ Fl U b).mpr hM₀_feas
  have hS₀ : IsSLA2Feasible M₀ Fd Fl 2 X₀ V₀ := (isSLA2Feasible_iff).mpr ⟨by
    ext ⟨j, c⟩
    dsimp only [Fd, Fl, X₀, V₀]
    fin_cases j <;> fin_cases c <;> simp [M₀]
    norm_num,
    fun ⟨i, k⟩ ↦ by
    rw [Fin.eq_zero i, Pi.sub_apply, twoBlockWall_flowMatrix_transpose_mulVec,
      exactReinfAdmissibilityOffset_apply]
    dsimp only [X₀]
    fin_cases k <;> simp [M₀]⟩
  have hS₁ : IsSLA2Feasible M₁ Fd Fl 12 X₁ V₁ := (isSLA2Feasible_iff).mpr ⟨by
    ext ⟨j, c⟩
    rw [compatMatrix_addReinforcement, MasonryAssembly.addReinforcement_constraintMat]
    dsimp only [M₁, Fd, Fl, X₁, V₁]
    fin_cases j <;> fin_cases c <;> simp [M₀]
    norm_num,
    fun ⟨i, k⟩ ↦ by
    rw [Fin.eq_zero i, Pi.sub_apply, flowMatrix_addReinforcement,
      twoBlockWall_flowMatrix_transpose_mulVec, exactReinfAdmissibilityOffset_apply,
      Fin.sum_univ_one]
    have hr : (M₁.reinforcements 0) = ⟨0, .left⟩ :=
      MasonryAssembly.addReinforcement_reinforcements_last M₀ ⟨0, .left⟩
    dsimp only [X₁]
    fin_cases k <;> simp [M₁, M₀, hr, MasonryAssembly.addReinforcement_frictionCoeff,
      MasonryAssembly.addReinforcement_reinforcementYield,
      MasonryAssembly.addReinforcement_interfaces, twoBlockWall_interface_halfLength] <;>
      norm_num⟩
  have hobj₀ : klaObjective M₀ Fd U = 2 := by
    rw [klaObjective_def, reinfPullVec_def]
    simp [M₀, Fd, U, dotProduct]
  have hobj₁ : klaObjective M₁ Fd U = 12 := by
    rw [klaObjective_addReinforcement, hobj₀, localReinfRow_dotProduct_eq_compat]
    have hB : ∀ c : Fin 3, (compatMatrix M₀ *ᵥ U) (0, c) = (flowMatrix M₀ *ᵥ b) (0, c) :=
      fun c ↦ sub_eq_zero.mp (congrFun ((isAssociativeKLAFeasible_iff).mp hM₀_feas).1 (0, c))
    simp only [hB, flowMatrix_mulVec_apply, twoBlockWall_interface_halfLength,
      twoBlockWall_frictionCoeff, localFlowMatAt_mulVec, M₀, twoBlockWall_reinforcementYield,
      dotProduct, Fin.sum_univ_three, contactBasisVec_zero, contactBasisVec_one,
      contactBasisVec_two, Extremity.sign_left, mul_one, b]
    norm_num
  have hopt₀ : IsAssociativeKLAOptimal M₀ Fd Fl U b :=
    (isAssociativeKLAOptimal_iff).mpr
      ⟨hM₀_feas, fun U' b' hK' ↦ by linarith [kla_weak_duality M₀ Fd Fl hK' hS₀]⟩
  have hopt₁ : IsAssociativeKLAOptimal M₁ Fd Fl U b :=
    (isAssociativeKLAOptimal_iff).mpr
      ⟨hM₁_feas, fun U' b' hK' ↦ by linarith [kla_weak_duality M₁ Fd Fl hK' hS₁]⟩
  have hSopt₁ : IsSLA2Optimal M₁ Fd Fl 12 X₁ V₁ :=
    (isSLA2Optimal_iff).mpr
      ⟨hS₁, fun lam' X' V' hS' ↦ by linarith [kla_weak_duality M₁ Fd Fl hM₁_feas hS']⟩
  have hpos : ∀ U' b', IsAssociativeKLAOptimal M₀ Fd Fl U' b' →
      0 < localReinfRow M₀ 0 .left ⬝ᵥ U' := by
    intro U' b' hopt'
    obtain ⟨hB', hD', hFl', hb'⟩ :=
      (isAssociativeKLAFeasible_iff).mp ((isAssociativeKLAOptimal_iff).mp hopt').1
    have hU0 : ∀ c : Fin 3, U' (0, c) = 0 := fun c ↦ by
      have hc := congrFun hD' c
      rwa [twoBlockWall_constraintMat_mulVec] at hc
    have hFl1 : U' (1, 0) = 1 := by simpa [dotProduct, Fl] using hFl'
    have hBc : ∀ c : Fin 3, (compatMatrix M₀ *ᵥ U') (0, c) = (flowMatrix M₀ *ᵥ b') (0, c) :=
      fun c ↦ sub_eq_zero.mp (congrFun hB' (0, c))
    have h0 := hBc 0
    have h1 := hBc 1
    have h2 := hBc 2
    dsimp only [M₀] at h0 h1 h2
    rw [twoBlockWall_compatMatrix_mulVec, flowMatrix_mulVec_apply,
      twoBlockWall_interface_halfLength, twoBlockWall_frictionCoeff, localFlowMatAt_mulVec]
      at h0 h1 h2
    simp only [hU0, sub_zero, mul_zero, add_zero, one_mul, hFl1, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h0 h1 h2
    have hrow : localReinfRow M₀ 0 .left ⬝ᵥ U' =
        (U' (1, 1) - U' (0, 1)) - (U' (1, 2) - U' (0, 2)) := by
      dsimp only [M₀]
      rw [localReinfRow_dotProduct_eq_compat]
      simp_rw [twoBlockWall_compatMatrix_mulVec]
      simp [dotProduct, Fin.sum_univ_three, twoBlockWall_interface_halfLength]
      ring
    rw [hrow, hU0 1, hU0 2, sub_zero, sub_zero]
    linarith [hb' (0, 0), hb' (0, 2), hb' (0, 3), hb' (0, 4)]
  exact ⟨hopt₀, hobj₀, hopt₁, hSopt₁, hobj₁,
    isUnilateralMCPSolution_of_assoc_kla_sla2_optimal M₁ Fd Fl (by simp [M₁, M₀])
      (by norm_num [M₁, M₀]) (by norm_num [M₁, M₀]) hopt₁ hSopt₁ hobj₁,
    addReinforcement_assocKLA_strict_increase_of_pos_opening M₀ ⟨0, .left⟩ Fd Fl
      (by norm_num [M₀]) (by norm_num [M₀]) hopt₀ hopt₁ hpos⟩

end TwoBlockWallWitnesses

end Papers.arxiv_2509_02559
