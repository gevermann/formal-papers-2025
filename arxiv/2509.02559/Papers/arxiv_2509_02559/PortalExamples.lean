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

public import Papers.arxiv_2509_02559.TPEAndWeakReinf
public import Papers.arxiv_2509_02559.PortalAssembly

/-!
# Concrete Portal Frame Mechanism Switch, TPE Sharpness, and Settlement Invariance

Verified weak-reinforcement rocking-to-sliding mechanism switching, total potential energy (`TPE`)
equilibrium attainment and collapse sharpness under both interface distortions and prescribed
support settlements, associative `KLA` settlement invariance, and unified non-associative MCP /
`KLA` / `TPE` / `SLA1` / Drucker–Radenkovic upper-bound correspondence on the parametric
nondegenerate `portalFrame` assembly, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), following Sections 5–7 of Fraddosio, Lasorella, Piccioni, and
Sacco (*Limit Analysis Approach for Optimal Reinforcement Design of Masonry Structures: the Weak
Reinforcement Concept*, `arXiv:2509.02559`).

## Main declarations

* `Papers.arxiv_2509_02559.portalFrame_rocking_to_sliding_mechanism_switch`:
  Joint associative `KLA`/`SLA2` optimality, unilateral MCP attainment, and rocking-to-sliding
  mechanism switch on `portalFrame` under added outer-left reinforcement `(0, .left)`, strictly
  increasing the collapse multiplier from `8 / 3` to `14`.
* `Papers.arxiv_2509_02559.portalFrame_tpe_settlement_and_collapse_sharpness`:
  Sharpness of iterative `TPE` minimization on weakly reinforced `portalFrame` under prescribed
  interface distortion `del` at unreinforced interface `1`: attainment and unilateral MCP at safe
  load `lamA = 5 < 14`, and unboundedness below at supercritical load `lamA = 15 > 14`.
* `Papers.arxiv_2509_02559.portalFrame_tpe_support_settlement_and_collapse_sharpness`:
  Sharpness of iterative `TPE` minimization on weakly reinforced `portalFrame` under nonzero
  right-pier vertical support settlement `u_set` (`del = 0`): attainment and unilateral MCP at
  safe load `lamA = 5 < 14`, and unboundedness below at supercritical load `lamA = 15 > 14`.
* `Papers.arxiv_2509_02559.portalFrame_kla_settlement_invariance_witness`:
  Associative `KLA` collapse-load invariance under compatible lintel settlement `U₀` and
  preservation of the right-pier settlement mechanism `U_set` under added reinforcement.
* `Papers.arxiv_2509_02559.portalFrame_nonassoc_mcp_kla_tpe_correspondence`:
  Unified non-associative unilateral `SLA1`, MCP, iterative `KLA`, iterative `TPE`, complementarity,
  and Drucker–Radenkovic upper-bound correspondence on dilatant `portalFrame`.

## Source correspondence

* `paper_05.tex` (`arXiv:2509.02559`), Sections 5–7:
  - Iterative `TPE` attainment below collapse vs. unboundedness above collapse under interface
    distortions and support settlements: `portalFrame_tpe_settlement_and_collapse_sharpness`,
    `portalFrame_tpe_support_settlement_and_collapse_sharpness`.
  - Weak reinforcement mechanism switching and settlement invariance:
    `portalFrame_rocking_to_sliding_mechanism_switch`,
    `portalFrame_kla_settlement_invariance_witness`.
  - Non-associative MCP, `KLA`, `TPE`, `SLA1`, and kinematic upper-bound correspondence:
    `portalFrame_nonassoc_mcp_kla_tpe_correspondence`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_02559

open Matrix

/-! ### Portal Frame Weak Reinforcement, TPE Adaptation, and Settlement Invariance -/

section PortalFrameExamples

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma portalFrame_addLeft_eq (h L t : ℝ) (hh : 0 < h) (hL : 0 < L) (ht : 0 < t)
    (μ muTilde Ry : ℝ) :
    (portalFrame h L t hh hL ht μ muTilde Ry
        (Fin.elim0 : Fin 0 → Reinforcement 2)).addReinforcement ⟨0, .left⟩ =
      portalFrame h L t hh hL ht μ muTilde Ry (fun _ : Fin 1 ↦ ⟨0, .left⟩) := by
  refine MasonryAssembly.ext
    (by rw [MasonryAssembly.addReinforcement_blocks, portalFrame_blocks, portalFrame_blocks])
    (by
      rw [MasonryAssembly.addReinforcement_interfaces, portalFrame_interfaces,
        portalFrame_interfaces])
    (funext fun k ↦ by
      rw [Fin.eq_zero k, show (0 : Fin 1) = Fin.last 0 from rfl,
        MasonryAssembly.addReinforcement_reinforcements_last, portalFrame_reinforcements])
    (by
      rw [MasonryAssembly.addReinforcement_constraintMat, portalFrame_constraintMat,
        portalFrame_constraintMat])
    (by
      rw [MasonryAssembly.addReinforcement_frictionCoeff, portalFrame_frictionCoeff,
        portalFrame_frictionCoeff])
    (by
      rw [MasonryAssembly.addReinforcement_dilatancyCoeff, portalFrame_dilatancyCoeff,
        portalFrame_dilatancyCoeff])
    (by
      rw [MasonryAssembly.addReinforcement_reinforcementYield, portalFrame_reinforcementYield,
        portalFrame_reinforcementYield])

private lemma portalFrame_P1_unilateral_cap_iff (lam : ℝ) (hlam : 0 ≤ lam) :
    let P₀ := portalFrame 2 2 6 (by norm_num) (by norm_num) (by norm_num) 1 1 10 Fin.elim0
    let P₁ := P₀.addReinforcement ⟨0, .left⟩
    let Fd : Fin 3 × Fin 3 → ℝ := fun jc ↦ if jc = (2, 1) then -4 else 0
    let Fl : Fin 3 × Fin 3 → ℝ := fun jc ↦ if jc = (2, 0) then 1 else 0
    (∃ X V R, IsUnilateralStaticallyAdmissible P₁ Fd Fl lam X V R) ↔ lam ≤ 14 := by
  intro P₀ P₁ Fd Fl
  dsimp only [P₁, P₀]
  rw [portalFrame_addLeft_eq 2 2 6 _ _ _ 1 1 10]
  have hiff := portalFrame_horizontal_collapse_load_iff 2 2 6 (by norm_num) (by norm_num)
    (by norm_num) 1 1 10 (fun _ : Fin 1 ↦ ⟨0, .left⟩) Fd Fl 4 lam
    (by norm_num) (by norm_num) (by norm_num) hlam
    ⟨by simp [Fd], by simp [Fd], by simp [Fd]⟩ ⟨by simp [Fl], by simp [Fl], by simp [Fl]⟩
  simp_rw [isUnilateralSLA1Feasible_iff] at hiff
  conv_rhs at hiff => simp [Extremity.sign_left]; norm_num
  exact hiff.trans ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith⟩⟩

/-- Weak reinforcement mechanism switch on `portalFrame` (`h = 2, L = 2, t = 6, μ = μ̃ = 1,
Ry = 10`, `W = 4`): unreinforced `P₀` collapses by rocking at `8 / 3 < 4` while every optimal
associative mechanism opens `(0, .left)`; adding `(0, .left)` switches the mechanism to sliding
at `14`, producing a joint `IsUnilateralMCPSolution` and strictly increasing the associative KLA
collapse multiplier. -/
theorem portalFrame_rocking_to_sliding_mechanism_switch :
    let P₀ := portalFrame 2 2 6 (by norm_num) (by norm_num) (by norm_num) 1 1 10 Fin.elim0
    let P₁ := P₀.addReinforcement ⟨0, .left⟩
    let Fd : Fin 3 × Fin 3 → ℝ := fun jc ↦ if jc = (2, 1) then -4 else 0
    let Fl : Fin 3 × Fin 3 → ℝ := fun jc ↦ if jc = (2, 0) then 1 else 0
    let U_rock : Fin 3 × Fin 3 → ℝ := fun jc ↦ match jc with
      | (2, 0) => 1 | (2, 1) => 2 / 3 | (2, 2) => -1 / 3 | _ => 0
    let b_rock : Fin 2 × Fin 5 → ℝ := fun ik ↦ match ik with
      | (0, 0) => 1 | (0, 4) => 1 / 3 | (1, 4) => 1 / 3 | _ => 0
    let X₀ : Fin 2 × Fin 3 → ℝ := fun ic ↦ match ic with
      | (1, 0) => 8 / 3 | (1, 1) => -4 | (1, 2) => -2 | _ => 0
    let V₀ : Fin 6 → ℝ := fun c ↦ match c with
      | 3 => 8 / 3 | 4 => -4 | 5 => -14 / 3 | _ => 0
    let U_slide : Fin 3 × Fin 3 → ℝ := fun jc ↦ match jc with
      | (2, 0) => 1 | (2, 1) => 1 | _ => 0
    let b_slide : Fin 2 × Fin 5 → ℝ := fun ik ↦ if ik.2 = 1 then 1 else 0
    let X₁ : Fin 2 × Fin 3 → ℝ := fun ic ↦ match ic with
      | (0, 0) => 2 | (0, 1) => 8 | (0, 2) => -6
      | (1, 0) => 12 | (1, 1) => -12 | (1, 2) => -6
    let V₁ : Fin 6 → ℝ := fun c ↦ match c with
      | 0 => 2 | 1 => 8 | 2 => -8 | 3 => 12 | 4 => -12 | 5 => -18
    IsAssociativeKLAOptimal P₀ Fd Fl U_rock b_rock ∧
      IsSLA2Optimal P₀ Fd Fl (8 / 3) X₀ V₀ ∧
      klaObjective P₀ Fd U_rock = 8 / 3 ∧
      (∀ U' b', IsAssociativeKLAOptimal P₀ Fd Fl U' b' →
        0 < localReinfRow P₀ 0 .left ⬝ᵥ U') ∧
      IsAssociativeKLAOptimal P₁ Fd Fl U_slide b_slide ∧
      IsSLA2Optimal P₁ Fd Fl 14 X₁ V₁ ∧
      klaObjective P₁ Fd U_slide = 14 ∧
      IsUnilateralMCPSolution P₁ Fd Fl 0 0 14 U_slide b_slide
        (X₁ - reinfWrench P₁ (fun _ ↦ P₁.reinforcementYield)) V₁
        (fun _ ↦ P₁.reinforcementYield) ∧
      klaObjective P₀ Fd U_rock < klaObjective P₁ Fd U_slide := by
  intro P₀ P₁ Fd Fl U_rock b_rock X₀ V₀ U_slide b_slide X₁ V₁
  have hP₁_eq : P₁ = portalFrame 2 2 6 (by norm_num) (by norm_num) (by norm_num) 1 1 10
      (fun _ : Fin 1 ↦ ⟨0, .left⟩) := portalFrame_addLeft_eq 2 2 6 _ _ _ 1 1 10
  have hK₀_feas : IsAssociativeKLAFeasible P₀ Fl U_rock b_rock := by
    refine (isAssociativeKLAFeasible_iff).mpr ⟨?_, ?_, by simp [dotProduct, Fl, U_rock],
      fun ⟨i, k⟩ ↦ by fin_cases i <;> fin_cases k <;> simp [b_rock]⟩
    · ext ⟨i, c⟩
      rw [Pi.sub_apply, portalFrame_compatMatrix_mulVec, flowMatrix_mulVec_apply,
        portalFrame_frictionCoeff]
      rcases fin_two_cases i with rfl | rfl
      · rw [portalFrame_interface_0_halfLength, localFlowMatAt_mulVec]
        fin_cases c <;> simp [U_rock, b_rock] <;> norm_num
      · rw [portalFrame_interface_1_halfLength, localFlowMatAt_mulVec]
        fin_cases c <;> simp [U_rock, b_rock] <;> norm_num
    · ext c; rw [portalFrame_constraintMat_mulVec]; fin_cases c <;> simp [U_rock]
  have hK₁_feas : IsAssociativeKLAFeasible P₁ Fl U_slide b_slide := by
    rw [isAssociativeKLAFeasible_addReinforcement_iff, isAssociativeKLAFeasible_iff]
    refine ⟨?_, ?_, by simp [dotProduct, Fl, U_slide],
      fun ⟨i, k⟩ ↦ by fin_cases i <;> fin_cases k <;> simp [b_slide]⟩
    · ext ⟨i, c⟩
      rw [Pi.sub_apply, portalFrame_compatMatrix_mulVec, flowMatrix_mulVec_apply,
        portalFrame_frictionCoeff]
      rcases fin_two_cases i with rfl | rfl
      · rw [portalFrame_interface_0_halfLength, localFlowMatAt_mulVec]
        fin_cases c <;> simp [U_slide, b_slide]
      · rw [portalFrame_interface_1_halfLength, localFlowMatAt_mulVec]
        fin_cases c <;> simp [U_slide, b_slide]
    · ext c; rw [portalFrame_constraintMat_mulVec]; fin_cases c <;> simp [U_slide]
  have hS₀_feas : IsSLA2Feasible P₀ Fd Fl (8 / 3) X₀ V₀ := by
    refine (isSLA2Feasible_iff).mpr ⟨?_, fun ⟨i, k⟩ ↦ ?_⟩
    · ext ⟨j, c⟩
      simp only [P₀, Fd, Fl, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        portalFrame_compatMatrix_transpose_mulVec, portalFrame_constraintMat_transpose_mulVec]
      fin_cases j <;> fin_cases c <;> simp [X₀, V₀] <;> norm_num
    · rw [Pi.sub_apply, portalFrame_flowMatrix_transpose_mulVec,
        exactReinfAdmissibilityOffset_apply, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
      fin_cases i <;> fin_cases k <;> simp [X₀] <;> norm_num
  have hS₁_feas : IsSLA2Feasible P₁ Fd Fl 14 X₁ V₁ := by
    rw [hP₁_eq]; refine (isSLA2Feasible_iff).mpr ⟨?_, fun ⟨i, k⟩ ↦ ?_⟩
    · ext ⟨j, c⟩
      simp only [Fd, Fl, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        portalFrame_compatMatrix_transpose_mulVec, portalFrame_constraintMat_transpose_mulVec]
      fin_cases j <;> fin_cases c <;> simp [X₁, V₁] <;> norm_num
    · rw [Pi.sub_apply, portalFrame_flowMatrix_transpose_mulVec,
        portalFrame_exactReinfAdmissibilityOffset, Fin.sum_univ_one]
      fin_cases i <;> fin_cases k <;> simp [X₁] <;> norm_num
  have hobj₀ : klaObjective P₀ Fd U_rock = 8 / 3 := by
    rw [klaObjective_def, reinfPullVec_def]; simp [P₀, Fd, U_rock, dotProduct]; norm_num
  have hobj₁ : klaObjective P₁ Fd U_slide = 14 := by
    rw [klaObjective_addReinforcement, localReinfRow_dotProduct_eq_compat]
    have hB : ∀ c : Fin 3,
        (compatMatrix P₀ *ᵥ U_slide) (0, c) = (flowMatrix P₀ *ᵥ b_slide) (0, c) :=
      fun c ↦ sub_eq_zero.mp (congrFun ((isAssociativeKLAFeasible_iff).mp
        ((isAssociativeKLAFeasible_addReinforcement_iff P₀ ⟨0, .left⟩ Fl U_slide b_slide).mp
          hK₁_feas)).1 (0, c))
    have hK₀_obj : klaObjective P₀ Fd U_slide = 4 := by
      rw [klaObjective_def, reinfPullVec_def]; simp [P₀, Fd, U_slide, dotProduct]
    have hdot : (contactBasisVec Extremity.left (P₀.interfaces 0).halfLength ⬝ᵥ
        fun c ↦ (compatMatrix P₀ *ᵥ U_slide) (0, c)) = 1 := by
      simp_rw [hB]; dsimp only [P₀]
      simp [flowMatrix_mulVec_apply, portalFrame_interface_0_halfLength,
        portalFrame_frictionCoeff, localFlowMatAt_mulVec, b_slide, dotProduct, Fin.sum_univ_three]
    rw [hK₀_obj, hdot]; dsimp only [P₀]; rw [portalFrame_reinforcementYield]; norm_num
  have hoptK₀ := assocKLAOptimal_of_sla2 P₀ Fd Fl hK₀_feas hS₀_feas hobj₀
  have hoptS₀ := sla2Optimal_of_assocKLA P₀ Fd Fl hK₀_feas hS₀_feas hobj₀
  have hoptK₁ := assocKLAOptimal_of_sla2 P₁ Fd Fl hK₁_feas hS₁_feas hobj₁
  have hoptS₁ := sla2Optimal_of_assocKLA P₁ Fd Fl hK₁_feas hS₁_feas hobj₁
  have hpos : ∀ U' b', IsAssociativeKLAOptimal P₀ Fd Fl U' b' →
      0 < localReinfRow P₀ 0 .left ⬝ᵥ U' := by
    rintro U' b' hopt'
    rw [isAssociativeKLAOptimal_iff, isAssociativeKLAFeasible_iff] at hopt'
    rcases hopt'.1 with ⟨hB', hD', hFl', hb'⟩
    have hU0 : ∀ c : Fin 3, U' (0, c) = 0 := fun c ↦ by
      have hc := congrFun hD' ⟨c.val, by omega⟩
      dsimp only [P₀] at hc; rw [portalFrame_constraintMat_mulVec] at hc
      fin_cases c <;> exact hc
    have hFl1 : U' (2, 0) = 1 := by simpa [dotProduct, Fl] using hFl'
    have hBc : ∀ c : Fin 3, (compatMatrix P₀ *ᵥ U') (0, c) = (flowMatrix P₀ *ᵥ b') (0, c) :=
      fun c ↦ sub_eq_zero.mp (congrFun hB' (0, c))
    have h0 := hBc 0; have h1 := hBc 1; have h2 := hBc 2
    rw [portalFrame_compatMatrix_mulVec, flowMatrix_mulVec_apply,
      portalFrame_interface_0_halfLength, portalFrame_frictionCoeff, localFlowMatAt_mulVec]
      at h0 h1 h2
    simp only [hU0, sub_zero, mul_zero, add_zero, one_mul, hFl1, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    have hrow : localReinfRow P₀ 0 .left ⬝ᵥ U' = U' (2, 1) - 2 * U' (2, 2) := by
      rw [localReinfRow_dotProduct_eq_compat]; dsimp only [P₀]
      simp_rw [portalFrame_compatMatrix_mulVec]
      simp [dotProduct, Fin.sum_univ_three, portalFrame_interface_0_halfLength, hU0]; ring
    rw [hrow]; linarith [hb' (0, 0), hb' (0, 1), hb' (0, 2), hb' (0, 3), hb' (0, 4)]
  refine ⟨hoptK₀, hoptS₀, hobj₀, hpos, hoptK₁, hoptS₁, hobj₁,
    isUnilateralMCPSolution_of_assoc_kla_sla2_optimal P₁ Fd Fl (by simp [P₁, P₀])
      (by simp [P₁, P₀]) (by simp [P₁, P₀]) hoptK₁ hoptS₁ hobj₁,
    addReinforcement_assocKLA_strict_increase_of_pos_opening P₀ ⟨0, .left⟩ Fd Fl
      (by dsimp only [P₀]; rw [portalFrame_frictionCoeff]; norm_num)
      (by dsimp only [P₀]; rw [portalFrame_reinforcementYield]; norm_num)
      hoptK₀ hoptK₁ hpos⟩

/-- Sharpness of the Total Potential Energy (TPE) approach on weakly reinforced `portalFrame` `P₁`
under prescribed interface settlement `del` at unreinforced interface `1` (`del (1, 1) = -1 / 10`,
vanishing at reinforced interface `0`): at safe load `lamA = 5 < 14`, TPE attains optimality and a
unilateral MCP solution; at supercritical load `lamA = 15 > 14`, TPE is unbounded below. -/
theorem portalFrame_tpe_settlement_and_collapse_sharpness :
    let P₀ := portalFrame 2 2 6 (by norm_num) (by norm_num) (by norm_num) 1 1 10 Fin.elim0
    let P₁ := P₀.addReinforcement ⟨0, .left⟩
    let Fd : Fin 3 × Fin 3 → ℝ := fun jc ↦ if jc = (2, 1) then -4 else 0
    let Fl : Fin 3 × Fin 3 → ℝ := fun jc ↦ if jc = (2, 0) then 1 else 0
    let del : Fin 2 × Fin 3 → ℝ := fun ic ↦ if ic = (1, 1) then (-1 / 10 : ℝ) else 0
    (∃ U b X V, IsTPEIterOptimal P₁ Fd Fl 5 del 0 0 0 U b ∧
        IsUnilateralMCPSolution P₁ Fd Fl del 0 5 U b X V (fun _ ↦ 10)) ∧
      (∀ K : ℝ, ∃ U b, IsTPEIterFeasible P₁ del 0 0 U b ∧ tpeEnergy P₁ Fd Fl 15 0 0 U < K) := by
  intro P₀ P₁ Fd Fl del
  have hP₁_eq : P₁ = portalFrame 2 2 6 (by norm_num) (by norm_num) (by norm_num) 1 1 10
      (fun _ : Fin 1 ↦ ⟨0, .left⟩) := portalFrame_addLeft_eq 2 2 6 _ _ _ 1 1 10
  have hP_feas : ∃ U₀ b₀, IsTPEIterFeasible P₁ del 0 0 U₀ b₀ := by
    refine ⟨0, fun ik ↦ if ik = (1, 0) then (1 / 10 : ℝ) else 0, ?_⟩
    rw [isTPEIterFeasible_iff]
    refine ⟨?_, by rw [Matrix.mulVec_zero, sub_zero], fun ik ↦ by split_ifs <;> norm_num⟩
    ext ⟨i, c⟩
    rw [Pi.add_apply, Pi.sub_apply, Pi.sub_apply, Matrix.mulVec_zero, Matrix.mulVec_zero,
      flowMatrix_mulVec_apply, hP₁_eq]
    simp only [Pi.zero_apply, add_zero, zero_sub]
    rcases fin_two_cases i with rfl | rfl
    · rw [portalFrame_interface_0_halfLength, portalFrame_frictionCoeff, localFlowMatAt_mulVec]
      fin_cases c <;> simp [del]
    · rw [portalFrame_interface_1_halfLength, portalFrame_frictionCoeff, localFlowMatAt_mulVec]
      fin_cases c <;> simp [del]; norm_num
  have hcap := portalFrame_P1_unilateral_cap_iff
  have hdel : ∀ r : Fin 1, ∀ c : Fin 3, del ((P₁.reinforcements r).interface, c) = 0 := by
    intro r c
    rw [Fin.eq_zero r, show (0 : Fin 1) = Fin.last 0 from rfl,
      MasonryAssembly.addReinforcement_reinforcements_last]; simp [del]
  obtain ⟨U, b, X, V, hopt, hmcp⟩ := tpe_assoc_attains_mcp_of_safe_load P₁ Fd Fl 5 del 0
    (by simp [P₁, P₀]) (by simp [P₁, P₀]) (by simp [P₁, P₀]) hdel hP_feas
    ((hcap 5 (by norm_num)).mpr (by norm_num))
  have hRy : (fun _ : Fin 1 ↦ P₁.reinforcementYield) = fun _ ↦ 10 := by ext r; simp [P₁, P₀]
  rw [hRy] at hmcp
  exact ⟨⟨U, b, X, V, hopt, hmcp⟩, tpe_assoc_unbounded_above_collapse P₁ Fd Fl 15 del 0
    (by simp [P₁, P₀]) (by simp [P₁, P₀]) hP_feas
    (fun h ↦ by linarith [(hcap 15 (by norm_num)).mp h])⟩

/-- Sharpness of the Total Potential Energy (TPE) approach on weakly reinforced `portalFrame` `P₁`
under vanishing interface distortions (`del = 0`) and nonzero right-pier vertical support settlement
`u_set` (`u_set 4 = -1 / 10`): at safe load `lamA = 5 < 14`, TPE attains optimality and a
unilateral MCP solution; at supercritical load `lamA = 15 > 14`, TPE is unbounded below. -/
theorem portalFrame_tpe_support_settlement_and_collapse_sharpness :
    let P₀ := portalFrame 2 2 6 (by norm_num) (by norm_num) (by norm_num) 1 1 10 Fin.elim0
    let P₁ := P₀.addReinforcement ⟨0, .left⟩
    let Fd : Fin 3 × Fin 3 → ℝ := fun jc ↦ if jc = (2, 1) then -4 else 0
    let Fl : Fin 3 × Fin 3 → ℝ := fun jc ↦ if jc = (2, 0) then 1 else 0
    let u_set : Fin 6 → ℝ := fun c ↦ if c = 4 then (-1 / 10 : ℝ) else 0
    (∃ U b X V, IsTPEIterOptimal P₁ Fd Fl 5 0 u_set 0 0 U b ∧
        IsUnilateralMCPSolution P₁ Fd Fl 0 u_set 5 U b X V (fun _ ↦ 10)) ∧
      (∀ K : ℝ, ∃ U b, IsTPEIterFeasible P₁ 0 u_set 0 U b ∧ tpeEnergy P₁ Fd Fl 15 0 0 U < K) := by
  intro P₀ P₁ Fd Fl u_set
  have hP₁_eq : P₁ = portalFrame 2 2 6 (by norm_num) (by norm_num) (by norm_num) 1 1 10
      (fun _ : Fin 1 ↦ ⟨0, .left⟩) := portalFrame_addLeft_eq 2 2 6 _ _ _ 1 1 10
  have hP_feas : ∃ U₀ b₀, IsTPEIterFeasible P₁ 0 u_set 0 U₀ b₀ := by
    let U_set : Fin 3 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 1) then (-1 / 10 : ℝ) else 0
    let b_set : Fin 2 × Fin 5 → ℝ := fun ik ↦ if ik = (1, 0) then (1 / 10 : ℝ) else 0
    refine ⟨U_set, b_set, ?_⟩
    rw [isTPEIterFeasible_iff]
    refine ⟨?_, ?_, fun ik ↦ by dsimp only [b_set]; split_ifs <;> norm_num⟩
    · ext ⟨i, c⟩
      rw [Pi.add_apply, Pi.sub_apply, Pi.sub_apply, Matrix.mulVec_zero, flowMatrix_mulVec_apply,
        hP₁_eq, portalFrame_compatMatrix_mulVec, portalFrame_frictionCoeff]
      simp only [Pi.zero_apply, sub_zero, add_zero]
      rcases fin_two_cases i with rfl | rfl
      · rw [portalFrame_interface_0_halfLength, localFlowMatAt_mulVec]
        fin_cases c <;> simp [U_set, b_set]
      · rw [portalFrame_interface_1_halfLength, localFlowMatAt_mulVec]
        fin_cases c <;> simp [U_set, b_set]; norm_num
    · ext c
      rw [Pi.sub_apply, MasonryAssembly.addReinforcement_constraintMat,
        portalFrame_constraintMat_mulVec]
      fin_cases c <;> simp [U_set, u_set]
  have hcap := portalFrame_P1_unilateral_cap_iff
  obtain ⟨U, b, X, V, hopt, hmcp⟩ := tpe_assoc_attains_mcp_of_safe_load P₁ Fd Fl 5 0 u_set
    (by simp [P₁, P₀]) (by simp [P₁, P₀]) (by simp [P₁, P₀]) (fun _ _ ↦ rfl) hP_feas
    ((hcap 5 (by norm_num)).mpr (by norm_num))
  have hRy : (fun _ : Fin 1 ↦ P₁.reinforcementYield) = fun _ ↦ 10 := by ext r; simp [P₁, P₀]
  rw [hRy] at hmcp
  exact ⟨⟨U, b, X, V, hopt, hmcp⟩, tpe_assoc_unbounded_above_collapse P₁ Fd Fl 15 0 u_set
    (by simp [P₁, P₀]) (by simp [P₁, P₀]) hP_feas
    (fun h ↦ by linarith [(hcap 15 (by norm_num)).mp h])⟩

/-- Settlement invariance of the associative KLA collapse load multiplier on `portalFrame` `P₁`:
superimposing compatible vertical lintel settlement `U₀` (`del₀ = B *ᵥ U₀`, `b₀ = 0`) preserves
optimality and exact collapse load `14`, and adding reinforcement `(0, .left)` preserves the
concrete right-pier settlement mechanism `U_set`. -/
theorem portalFrame_kla_settlement_invariance_witness :
    let P₀ := portalFrame 2 2 6 (by norm_num) (by norm_num) (by norm_num) 1 1 10 Fin.elim0
    let P₁ := P₀.addReinforcement ⟨0, .left⟩
    let Fd : Fin 3 × Fin 3 → ℝ := fun jc ↦ if jc = (2, 1) then -4 else 0
    let Fl : Fin 3 × Fin 3 → ℝ := fun jc ↦ if jc = (2, 0) then 1 else 0
    let U_slide : Fin 3 × Fin 3 → ℝ := fun jc ↦ match jc with
      | (2, 0) => 1 | (2, 1) => 1 | _ => 0
    let b_slide : Fin 2 × Fin 5 → ℝ := fun ik ↦ if ik.2 = 1 then 1 else 0
    let X₁ : Fin 2 × Fin 3 → ℝ := fun ic ↦ match ic with
      | (0, 0) => 2 | (0, 1) => 8 | (0, 2) => -6
      | (1, 0) => 12 | (1, 1) => -12 | (1, 2) => -6
    let U₀ : Fin 3 × Fin 3 → ℝ := fun jc ↦ if jc = (2, 1) then (-1 / 10 : ℝ) else 0
    let del₀ : Fin 2 × Fin 3 → ℝ := compatMatrix P₁ *ᵥ U₀
    let u_set : Fin 6 → ℝ := fun c ↦ if c = 4 then (-1 / 10 : ℝ) else 0
    let U_set : Fin 3 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 1) then (-1 / 10 : ℝ) else 0
    let b_set : Fin 2 × Fin 5 → ℝ := fun ik ↦ if ik = (1, 0) then (1 / 10 : ℝ) else 0
    IsKLAIterOptimal P₁ Fd del₀ 0 Fl 0 (X₁ - reinfWrench P₁ (fun _ ↦ 10))
        (U₀ + U_slide) (0 + b_slide) ∧
      klaIterObjective P₁ Fd del₀ (X₁ - reinfWrench P₁ (fun _ ↦ 10)) 0
        (U₀ + U_slide) = 14 ∧
      IsKinematicallyCompatible P₀ 0 u_set U_set b_set ∧
      IsKinematicallyCompatible P₁ 0 u_set U_set b_set := by
  intro P₀ P₁ Fd Fl U_slide b_slide X₁ U₀ del₀ u_set U_set b_set
  obtain ⟨_, _, _, _, hoptK₁, hoptS₁, hobj₁, _, _⟩ :=
    portalFrame_rocking_to_sliding_mechanism_switch
  have hD₀ : P₁.constraintMat *ᵥ U₀ = 0 := by
    ext c; rw [MasonryAssembly.addReinforcement_constraintMat, portalFrame_constraintMat_mulVec]
    fin_cases c <;> simp [U₀]
  have hFl₀ : U₀ ⬝ᵥ Fl = 0 := by simp [dotProduct, U₀, Fl]
  have hRy : (fun _ : Fin 1 ↦ P₁.reinforcementYield) = fun _ ↦ 10 := by ext r; simp [P₁, P₀]
  have hinv := kla_assoc_settlement_invariance_of_compatible P₁ Fd Fl del₀ (by simp [P₁, P₀])
    (by simp [P₁, P₀]) (by simp [P₁, P₀]) hoptS₁ hoptK₁ hobj₁
    (by dsimp only [del₀]; rw [sub_self, show (fun _ : Fin 2 × Fin 5 ↦ (0 : ℝ)) = 0 from rfl,
      Matrix.mulVec_zero, sub_zero]) hD₀ (fun _ ↦ le_rfl) hFl₀ (zero_dotProduct _)
  rw [hRy] at hinv
  have hkin₀ : IsKinematicallyCompatible P₀ 0 u_set U_set b_set := by
    refine isKinematicallyCompatible_of_nonneg_dilatancy P₀ 0 u_set U_set b_set ?_ ?_
      (fun ik ↦ by dsimp only [b_set]; split_ifs <;> norm_num) (by simp [P₀]) (fun r ↦ Fin.elim0 r)
    · ext ⟨i, c⟩
      rw [Pi.sub_apply, Pi.sub_apply, Pi.zero_apply, sub_zero, portalFrame_compatMatrix_mulVec,
        portalFrame_dilatancyMatrix_mulVec]
      fin_cases i <;> fin_cases c <;> simp [U_set, b_set]; norm_num
    · ext c
      rw [Pi.sub_apply, portalFrame_constraintMat_mulVec]; fin_cases c <;> simp [U_set, u_set]
  exact ⟨hinv.1, hinv.2, hkin₀,
    addReinforcement_preserves_settlement_kinematics P₀ ⟨0, .left⟩ 0 u_set U_set b_set
      hkin₀ (by simp [P₀]) (fun _ ↦ rfl)⟩

/-- Unified non-associative MCP, iterative `KLA`, `TPE`, unilateral `SLA1`, and Drucker–Radenkovic
upper-bound correspondence on `portalFrame` (`h = 2, L = 2, t = 1, μ = 1, μ̃ = 1 / 2, Ry = 10`). -/
theorem portalFrame_nonassoc_mcp_kla_tpe_correspondence :
    let reinfs : Fin 1 → Reinforcement 2 := fun _ ↦ ⟨0, .left⟩
    let M := portalFrame 2 2 1 (by norm_num) (by norm_num) (by norm_num) 1 (1 / 2) 10 reinfs
    let Fd : Fin 3 × Fin 3 → ℝ := fun jc ↦ if jc = (2, 1) then -4 else 0
    let Fl : Fin 3 × Fin 3 → ℝ := fun jc ↦ if jc = (2, 0) then 1 else 0
    let U_assoc : Fin 3 × Fin 3 → ℝ := fun jc ↦ match jc with
      | (2, 0) => 1 | (2, 1) => 1 | _ => 0
    (∃ XOpt VOpt, IsUnilateralSLA1Optimal M Fd Fl 1 14 XOpt VOpt (fun _ ↦ 10)) ∧
      (∃ U b X V,
        IsUnilateralMCPSolution M Fd Fl 0 0 14 U b X V (fun _ ↦ 10) ∧
        IsKLAIterOptimal M Fd 0 0 Fl b X U b ∧
        klaIterObjective M Fd 0 X b U = 14 ∧
        IsTPEIterOptimal M Fd Fl 14 0 0 b X U b ∧
        (∀ ik, b ik = 0 ∨ ((flowMatrix M)ᵀ *ᵥ X) ik = 0) ∧
        (∀ r, (reinfMatrix M *ᵥ U) r = 0 ∨ (10 : ℝ) = M.reinforcementYield) ∧
        14 ≤ U_assoc ⬝ᵥ (M.reinforcementYield • reinfPullVec M - Fd)) := by
  intro reinfs M Fd Fl U_assoc
  let b_assoc : Fin 2 × Fin 5 → ℝ := fun ik ↦ if ik.2 = 1 then 1 else 0
  have hS_opt : ∃ XOpt VOpt, IsUnilateralSLA1Optimal M Fd Fl 1 14 XOpt VOpt (fun _ ↦ 10) := by
    have hopt := portalFrame_unilateralSLA1Optimal_leftOuter 2 2 1 (by norm_num) (by norm_num)
      (by norm_num) 1 (1 / 2) 10 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa only [show min ((1 : ℝ) * (4 + 10)) (((2 + 2) * 4 + 2 * 10 * (2 + 2)) / 1) = 14 by
      norm_num] using hopt
  obtain ⟨X, V, hmcp, hnorm⟩ := portalFrame_sliding_unilateralMCPSolution 2 2 1 (by norm_num)
    (by norm_num) (by norm_num) 1 (1 / 2) 10 reinfs 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by simp [reinfs]; norm_num)
  let U_mcp : Fin 3 × Fin 3 → ℝ := fun jc ↦ match jc with | (2, 0) => 1 | (2, 1) => 1 / 2 | _ => 0
  let b_mcp : Fin 2 × Fin 5 → ℝ := fun ik ↦ if ik.2 = 1 then 1 else 0
  rw [show (1 : ℝ) * (4 + ((1 : ℕ) : ℝ) * 10) = 14 by norm_num] at hmcp
  have hRy : (fun _ : Fin 1 ↦ M.reinforcementYield) = fun _ ↦ 10 := by ext r; simp [M]
  have hmcp' : IsUnilateralMCPSolution M Fd Fl 0 0 14 U_mcp b_mcp X V
      (fun _ ↦ M.reinforcementYield) := by rwa [hRy]
  obtain ⟨hkla_opt, hkla_obj⟩ := isKLAIterOptimal_of_isUnilateralMCPSolution M hmcp' hnorm
  have htpe_opt := isTPEIterOptimal_of_isUnilateralMCPSolution M hmcp'
  have hmcp_un := hmcp
  rw [isUnilateralMCPSolution_iff, isMCPSolution_iff] at hmcp_un
  obtain ⟨⟨hkin_m, hstat_m, hcc_m, hrc_m⟩, _⟩ := hmcp_un
  obtain ⟨_, _, hb_m, hCU_m⟩ := (isKinematicallyCompatible_iff).mp hkin_m
  obtain ⟨_, hNX_m, hR_m⟩ := (isStaticallyAdmissible_iff).mp hstat_m
  have hcc := (mcp_contact_comp_iff_pointwise M b_mcp X hb_m hNX_m).mp hcc_m
  have hrc := (mcp_reinf_comp_iff_pointwise M U_mcp (fun _ ↦ 10) hCU_m hR_m).mp hrc_m
  have hBa : compatMatrix M *ᵥ U_assoc - flowMatrix M *ᵥ b_assoc = 0 := by
    ext ⟨i, c⟩; rw [Pi.sub_apply, portalFrame_compatMatrix_mulVec, flowMatrix_mulVec_apply,
      portalFrame_frictionCoeff]
    rcases fin_two_cases i with rfl | rfl
    · rw [portalFrame_interface_0_halfLength, localFlowMatAt_mulVec]
      fin_cases c <;> simp [U_assoc, b_assoc]
    · rw [portalFrame_interface_1_halfLength, localFlowMatAt_mulVec]
      fin_cases c <;> simp [U_assoc, b_assoc]
  have hDa : M.constraintMat *ᵥ U_assoc = 0 := by
    ext c; rw [portalFrame_constraintMat_mulVec]; fin_cases c <;> simp [U_assoc]
  have hba : ∀ ik, 0 ≤ b_assoc ik := fun ik ↦ by dsimp only [b_assoc]; split_ifs <;> norm_num
  have hCa : ∀ r, 0 ≤ (reinfMatrix M *ᵥ U_assoc) r := fun r ↦ by
    rw [portalFrame_reinfMatrix_mulVec]; simp [reinfs, U_assoc]
  have hnorm_a : U_assoc ⬝ᵥ Fl = 1 := by simp [dotProduct, U_assoc, Fl]
  have hub := nonassoc_mcp_le_assoc_kinematic M Fd Fl ((isUnilateralMCPSolution_iff).mp hmcp).1
    U_assoc b_assoc hBa hDa hba hCa hnorm_a
  refine ⟨hS_opt, ⟨U_mcp, b_mcp, X, V, hmcp, hkla_opt, hkla_obj, htpe_opt, hcc, fun r ↦ ?_, hub⟩⟩
  rcases hrc r with hr | hr <;> [exact Or.inl hr; exact Or.inr (by simp [M])]

end PortalFrameExamples

end Papers.arxiv_2509_02559
