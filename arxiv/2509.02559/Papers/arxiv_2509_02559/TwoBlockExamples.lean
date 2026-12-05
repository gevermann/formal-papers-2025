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
public import Papers.arxiv_2509_02559.TwoBlockWall

/-!
# Concrete Two-Block Wall Capacity, Mechanism Switch, and Rigid-vs-Weak Contrast

Verified limit-analysis capacities, weak-reinforcement mechanism switching, strong LP duality,
reinforcement monotonicity, and rigid-versus-weak reinforcement contrast on the parametric
nondegenerate `twoBlockWall` assembly, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), following Sections 4 and 6 of Fraddosio, Lasorella, Piccioni,
and Sacco (*Limit Analysis Approach for Optimal Reinforcement Design of Masonry Structures: the
Weak Reinforcement Concept*, `arXiv:2509.02559`).

## Main declarations

* `Papers.arxiv_2509_02559.twoBlockWall_unreinforced_sla2_iff`,
  `Papers.arxiv_2509_02559.twoBlockWall_leftReinf_sla2_iff`:
  Exact closed-form repaired `SLA2` collapse capacities for unreinforced and left-reinforced
  two-block walls.
* `Papers.arxiv_2509_02559.twoBlockWall_rocking_to_sliding_mechanism_switch`:
  Joint associative KLA/SLA2 optimality and rocking-to-sliding mechanism switch under added left
  reinforcement, strictly increasing the collapse multiplier from `8 / 5` to `12`.
* `Papers.arxiv_2509_02559.twoBlockWall_symmetric_sla1_optimal_force`:
  Optimal unilateral `SLA1` force distribution on a symmetrically reinforced non-associative wall.
* `Papers.arxiv_2509_02559.twoBlockWall_duality_and_monotonicity`:
  Strong LP duality, `sInf`/`sSup` equality, reinforcement monotonicity, and optimal unilateral
  `SLA1` load and force-sum bounds across associative and non-associative walls.
* `Papers.arxiv_2509_02559.twoBlockWall_rigid_vs_weak_reinf_contrast`:
  Rigid-versus-weak reinforcement contrast showing that rigid reinforcement admits no normalized
  kinematically compatible collapse mechanism, whereas finite-yield weak reinforcement activates
  positive plastic opening and attains a unilateral MCP collapse solution strictly above the
  unreinforced capacity.

## Source correspondence

* `paper_05.tex` (`arXiv:2509.02559`), Sections 4 and 6:
  - Unilateral `SLA1` and repaired `SLA2` capacities:
    `twoBlockWall_unreinforced_sla2_iff`, `twoBlockWall_leftReinf_sla2_iff`,
    `twoBlockWall_symmetric_sla1_optimal_force`.
  - Weak reinforcement mechanism switching, duality, and monotonicity:
    `twoBlockWall_rocking_to_sliding_mechanism_switch`, `twoBlockWall_duality_and_monotonicity`.
  - Infinite-yield rigid reinforcement vs. finite-yield weak reinforcement contrast
    (Section 4.1 Remark and Section 6): `twoBlockWall_rigid_vs_weak_reinf_contrast`.

## Formalization notes

None for the concrete two-block wall evaluations established in this module.
-/

public section

namespace Papers.arxiv_2509_02559

open Matrix

/-! ### Two-Block Wall Parametric Capacities and Mechanism Switching -/

section TwoBlockWallExamples

private lemma twoBlockWall_addLeft_eq (h : ℝ) (hh : 0 < h) (μ muTilde Ry : ℝ) :
    (twoBlockWall h hh μ muTilde Ry (Fin.elim0 : Fin 0 → Reinforcement 1)).addReinforcement
        ⟨0, .left⟩ =
      twoBlockWall h hh μ muTilde Ry (fun _ : Fin 1 ↦ ⟨0, .left⟩) := by
  refine MasonryAssembly.ext
    (by rw [MasonryAssembly.addReinforcement_blocks, twoBlockWall_blocks, twoBlockWall_blocks])
    (by
      rw [MasonryAssembly.addReinforcement_interfaces, twoBlockWall_interfaces,
        twoBlockWall_interfaces])
    (funext fun k ↦ by
      rw [Fin.eq_zero k, show (0 : Fin 1) = Fin.last 0 from rfl,
        MasonryAssembly.addReinforcement_reinforcements_last, twoBlockWall_reinforcements])
    (by
      rw [MasonryAssembly.addReinforcement_constraintMat, twoBlockWall_constraintMat,
        twoBlockWall_constraintMat])
    (by
      rw [MasonryAssembly.addReinforcement_frictionCoeff, twoBlockWall_frictionCoeff,
        twoBlockWall_frictionCoeff])
    (by
      rw [MasonryAssembly.addReinforcement_dilatancyCoeff, twoBlockWall_dilatancyCoeff,
        twoBlockWall_dilatancyCoeff])
    (by
      rw [MasonryAssembly.addReinforcement_reinforcementYield, twoBlockWall_reinforcementYield,
        twoBlockWall_reinforcementYield])

private lemma twoBlockWall_sla2_eq_extract {h μ muTilde Ry W lam : ℝ} (hh : 0 < h)
    {nr : ℕ} {reinfs : Fin nr → Reinforcement 1}
    {X : Fin 1 × Fin 3 → ℝ} {V : Fin 3 → ℝ}
    (heq : (compatMatrix (twoBlockWall h hh μ muTilde Ry reinfs))ᵀ *ᵥ X +
        (twoBlockWall h hh μ muTilde Ry reinfs).constraintMatᵀ *ᵥ V -
        ((fun jc ↦ if jc = (1, 1) then -W else 0) +
          lam • fun jc ↦ if jc = (1, 0) then 1 else 0) = 0) :
    X (0, 0) = lam ∧ X (0, 1) = -W ∧ X (0, 2) = -(h / 2) * lam := by
  have h10 := congrFun heq (1, 0)
  have h11 := congrFun heq (1, 1)
  have h12 := congrFun heq (1, 2)
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    twoBlockWall_compatMatrix_transpose_mulVec, twoBlockWall_constraintMat_transpose_mulVec]
    at h10 h11 h12
  norm_num at h10 h11 h12
  have h0 : X (0, 0) = lam := by linarith
  have h1 : X (0, 1) = -W := by linarith
  rw [h0] at h12
  exact ⟨h0, h1, by linarith⟩

private lemma twoBlockWall_sla2_witness_eq (h : ℝ) (hh : 0 < h) (μ muTilde Ry W lam : ℝ)
    {nr : ℕ} (reinfs : Fin nr → Reinforcement 1) :
    let X : Fin 1 × Fin 3 → ℝ := fun ic ↦ match ic.2 with
      | 0 => lam | 1 => -W | 2 => -(h / 2) * lam
    let V : Fin 3 → ℝ := fun c ↦ match c with
      | 0 => lam | 1 => -W | 2 => -(h / 2) * lam - (1 / 2) * lam
    (compatMatrix (twoBlockWall h hh μ muTilde Ry reinfs))ᵀ *ᵥ X +
        (twoBlockWall h hh μ muTilde Ry reinfs).constraintMatᵀ *ᵥ V -
        ((fun jc ↦ if jc = (1, 1) then -W else 0) +
          lam • fun jc ↦ if jc = (1, 0) then 1 else 0) = 0 := by
  intro X V
  ext ⟨j, c⟩
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    twoBlockWall_compatMatrix_transpose_mulVec, twoBlockWall_constraintMat_transpose_mulVec]
  fin_cases j <;> fin_cases c <;> simp [X, V]; ring

/-- Exact closed-form repaired `SLA2` load capacity for the unreinforced `twoBlockWall` under
downward dead load `W ≥ 0` and unit rightward horizontal live load (`lam ≥ 0`):
`lam ≤ min (μ * W) (2 * W / h)`. -/
theorem twoBlockWall_unreinforced_sla2_iff (h : ℝ) (hh : 0 < h) (μ muTilde Ry W lam : ℝ)
    (hmu : 0 ≤ μ) (hW : 0 ≤ W) (hlam : 0 ≤ lam) :
    let Fd : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 1) then -W else 0
    let Fl : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 0) then 1 else 0
    (∃ X V, IsSLA2Feasible (twoBlockWall h hh μ muTilde Ry Fin.elim0) Fd Fl lam X V) ↔
      lam ≤ min (μ * W) (2 * W / h) := by
  intro Fd Fl
  constructor
  · rintro ⟨X, V, hS⟩
    rw [isSLA2Feasible_iff] at hS
    obtain ⟨hX0, hX1, hX2⟩ := twoBlockWall_sla2_eq_extract hh hS.1
    have hk1 := hS.2 (0, 1)
    have hk4 := hS.2 (0, 4)
    simp only [Pi.sub_apply, twoBlockWall_flowMatrix_transpose_mulVec,
      exactReinfAdmissibilityOffset_apply, Finset.univ_eq_empty, Finset.sum_empty,
      sub_zero, hX0, hX1, hX2] at hk1 hk4
    exact le_min_iff.mpr ⟨by linarith, (le_div_iff₀ hh).mpr (by linarith)⟩
  · intro hcap
    rw [le_min_iff, le_div_iff₀ hh] at hcap
    have hmuW : 0 ≤ μ * W := mul_nonneg hmu hW
    refine ⟨fun ic ↦ match ic.2 with | 0 => lam | 1 => -W | 2 => -(h / 2) * lam,
      fun c ↦ match c with | 0 => lam | 1 => -W | 2 => -(h / 2) * lam - (1 / 2) * lam,
      (isSLA2Feasible_iff).mpr
        ⟨twoBlockWall_sla2_witness_eq h hh μ muTilde Ry W lam Fin.elim0, fun ⟨i, k⟩ ↦ ?_⟩⟩
    rw [Fin.eq_zero i, Pi.sub_apply, twoBlockWall_flowMatrix_transpose_mulVec,
      exactReinfAdmissibilityOffset_apply, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    fin_cases k <;> dsimp only <;> first | linarith | nlinarith

/-- Exact closed-form repaired `SLA2` load capacity for the left-reinforced `twoBlockWall`
(`reinfs = fun _ ↦ ⟨0, .left⟩`) under downward dead load `W ≥ 0`, `0 ≤ μ`, `0 ≤ Ry`, and unit
rightward horizontal live load (`lam ≥ 0`): `lam ≤ min (μ * (W + Ry)) (2 * (W + 2 * Ry) / h)`. -/
theorem twoBlockWall_leftReinf_sla2_iff (h : ℝ) (hh : 0 < h) (μ muTilde Ry W lam : ℝ)
    (hmu : 0 ≤ μ) (hRy : 0 ≤ Ry) (hW : 0 ≤ W) (hlam : 0 ≤ lam) :
    let reinfs : Fin 1 → Reinforcement 1 := fun _ ↦ ⟨0, .left⟩
    let Fd : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 1) then -W else 0
    let Fl : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 0) then 1 else 0
    (∃ X V, IsSLA2Feasible (twoBlockWall h hh μ muTilde Ry reinfs) Fd Fl lam X V) ↔
      lam ≤ min (μ * (W + Ry)) (2 * (W + 2 * Ry) / h) := by
  intro reinfs Fd Fl
  constructor
  · rintro ⟨X, V, hS⟩
    rw [isSLA2Feasible_iff] at hS
    obtain ⟨hX0, hX1, hX2⟩ := twoBlockWall_sla2_eq_extract hh hS.1
    have hk1 := hS.2 (0, 1)
    have hk4 := hS.2 (0, 4)
    simp only [Pi.sub_apply, twoBlockWall_flowMatrix_transpose_mulVec,
      exactReinfAdmissibilityOffset_apply, Fin.sum_univ_one, twoBlockWall_reinforcements,
      Fin.eq_zero, ite_true, twoBlockWall_reinforcementYield, twoBlockWall_frictionCoeff,
      twoBlockWall_interface_halfLength, Extremity.sign_left, hX0, hX1, hX2, reinfs] at hk1 hk4
    exact le_min_iff.mpr ⟨by linarith, (le_div_iff₀ hh).mpr (by linarith)⟩
  · intro hcap
    rw [le_min_iff, le_div_iff₀ hh] at hcap
    have hmuWR : 0 ≤ μ * (W + Ry) := mul_nonneg hmu (add_nonneg hW hRy)
    refine ⟨fun ic ↦ match ic.2 with | 0 => lam | 1 => -W | 2 => -(h / 2) * lam,
      fun c ↦ match c with | 0 => lam | 1 => -W | 2 => -(h / 2) * lam - (1 / 2) * lam,
      (isSLA2Feasible_iff).mpr
        ⟨twoBlockWall_sla2_witness_eq h hh μ muTilde Ry W lam reinfs, fun ⟨i, k⟩ ↦ ?_⟩⟩
    rw [Fin.eq_zero i, Pi.sub_apply, twoBlockWall_flowMatrix_transpose_mulVec,
      exactReinfAdmissibilityOffset_apply, Fin.sum_univ_one, twoBlockWall_reinforcements,
      twoBlockWall_reinforcementYield, twoBlockWall_frictionCoeff,
      twoBlockWall_interface_halfLength]
    dsimp only [reinfs]
    fin_cases k <;> simp <;> nlinarith

/-- Weak reinforcement mechanism switch on `twoBlockWall` (`h = 5 / 2`, `μ = μ̃ = 1`, `Ry = 10`,
`W = 2`): unreinforced `M₀` collapses by rocking at `8 / 5 < 2` while every optimal associative
mechanism strictly opens `(0, .left)`; adding `(0, .left)` switches the optimal collapse mode to
sliding at `12`, strictly increasing the collapse multiplier by
`addReinforcement_assocKLA_strict_increase_of_pos_opening`. -/
theorem twoBlockWall_rocking_to_sliding_mechanism_switch :
    let M₀ := twoBlockWall (5 / 2) (by norm_num) 1 1 10 (Fin.elim0 : Fin 0 → Reinforcement 1)
    let M₁ := M₀.addReinforcement ⟨0, .left⟩
    let Fd : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 1) then -2 else 0
    let Fl : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 0) then 1 else 0
    let U_rock : Fin 2 × Fin 3 → ℝ := fun jc ↦ match jc with
      | (1, 0) => 1 | (1, 1) => 4 / 5 | (1, 2) => -4 / 5 | _ => 0
    let b_rock : Fin 1 × Fin 5 → ℝ := fun ik ↦ if ik = (0, 4) then 4 / 5 else 0
    let X₀ : Fin 1 × Fin 3 → ℝ := fun ic ↦ match ic.2 with
      | 0 => 8 / 5 | 1 => -2 | 2 => -2
    let V₀ : Fin 3 → ℝ := fun c ↦ match c with
      | 0 => 8 / 5 | 1 => -2 | 2 => -14 / 5
    let U_slide : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 0) ∨ jc = (1, 1) then 1 else 0
    let b_slide : Fin 1 × Fin 5 → ℝ := fun ik ↦ if ik = (0, 1) then 1 else 0
    let X₁ : Fin 1 × Fin 3 → ℝ := fun ic ↦ match ic.2 with
      | 0 => 12 | 1 => -2 | 2 => -15
    let V₁ : Fin 3 → ℝ := fun c ↦ match c with
      | 0 => 12 | 1 => -2 | 2 => -21
    IsAssociativeKLAOptimal M₀ Fd Fl U_rock b_rock ∧
      IsSLA2Optimal M₀ Fd Fl (8 / 5) X₀ V₀ ∧
      klaObjective M₀ Fd U_rock = 8 / 5 ∧
      (∀ U' b', IsAssociativeKLAOptimal M₀ Fd Fl U' b' →
        0 < localReinfRow M₀ 0 .left ⬝ᵥ U') ∧
      IsAssociativeKLAOptimal M₁ Fd Fl U_slide b_slide ∧
      IsSLA2Optimal M₁ Fd Fl 12 X₁ V₁ ∧
      klaObjective M₁ Fd U_slide = 12 ∧
      klaObjective M₀ Fd U_rock < klaObjective M₁ Fd U_slide := by
  intro M₀ M₁ Fd Fl U_rock b_rock X₀ V₀ U_slide b_slide X₁ V₁
  have hM₁_eq : M₁ =
      twoBlockWall (5 / 2) (by norm_num) 1 1 10 (fun _ : Fin 1 ↦ ⟨0, .left⟩) :=
    twoBlockWall_addLeft_eq (5 / 2) (by norm_num) 1 1 10
  have hK₀_feas : IsAssociativeKLAFeasible M₀ Fl U_rock b_rock := by
    refine (isAssociativeKLAFeasible_iff).mpr ⟨?_, ?_, by simp [dotProduct, Fl, U_rock],
      fun ik ↦ by dsimp only [b_rock]; split_ifs <;> norm_num⟩
    · ext ⟨i, c⟩
      rw [Fin.eq_zero i, Pi.sub_apply, twoBlockWall_compatMatrix_mulVec, flowMatrix_mulVec_apply,
        twoBlockWall_interface_halfLength, twoBlockWall_frictionCoeff, localFlowMatAt_mulVec]
      fin_cases c <;> simp [U_rock, b_rock] <;> norm_num
    · ext c
      rw [twoBlockWall_constraintMat_mulVec]
      fin_cases c <;> simp [U_rock]
  have hK₁_feas : IsAssociativeKLAFeasible M₁ Fl U_slide b_slide := by
    rw [isAssociativeKLAFeasible_addReinforcement_iff]
    refine (isAssociativeKLAFeasible_iff).mpr ⟨?_, ?_, by simp [dotProduct, Fl, U_slide],
      fun ik ↦ by dsimp only [b_slide]; split_ifs <;> norm_num⟩
    · ext ⟨i, c⟩
      rw [Fin.eq_zero i, Pi.sub_apply, twoBlockWall_compatMatrix_mulVec, flowMatrix_mulVec_apply,
        twoBlockWall_interface_halfLength, twoBlockWall_frictionCoeff, localFlowMatAt_mulVec]
      fin_cases c <;> simp [U_slide, b_slide]
    · ext c
      rw [twoBlockWall_constraintMat_mulVec]
      fin_cases c <;> simp [U_slide]
  have hS₀_feas : IsSLA2Feasible M₀ Fd Fl (8 / 5) X₀ V₀ := by
    refine (isSLA2Feasible_iff).mpr ⟨?_, fun ⟨i, k⟩ ↦ ?_⟩
    · have hw := twoBlockWall_sla2_witness_eq (5 / 2) (by norm_num) 1 1 10 2 (8 / 5) Fin.elim0
      have hX₀ : X₀ = fun ic ↦ match ic.2 with
          | 0 => (8 / 5 : ℝ) | 1 => -2 | 2 => -((5 / 2) / 2) * (8 / 5) := by
        ext ic; fin_cases ic <;> simp [X₀]; norm_num
      have hV₀ : V₀ = fun c ↦ match c with
          | 0 => (8 / 5 : ℝ) | 1 => -2 | 2 => -((5 / 2) / 2) * (8 / 5) - (1 / 2) * (8 / 5) := by
        ext c; fin_cases c <;> simp [V₀]; norm_num
      rwa [hX₀, hV₀]
    · rw [Fin.eq_zero i, Pi.sub_apply, twoBlockWall_flowMatrix_transpose_mulVec,
        exactReinfAdmissibilityOffset_apply, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
      fin_cases k <;> simp [X₀] <;> norm_num
  have hS₁_feas : IsSLA2Feasible M₁ Fd Fl 12 X₁ V₁ := by
    rw [hM₁_eq]
    refine (isSLA2Feasible_iff).mpr ⟨?_, fun ⟨i, k⟩ ↦ ?_⟩
    · have hw := twoBlockWall_sla2_witness_eq (5 / 2) (by norm_num) 1 1 10 2 12
        (fun _ : Fin 1 ↦ ⟨0, .left⟩)
      have hX₁ : X₁ = fun ic ↦ match ic.2 with
          | 0 => (12 : ℝ) | 1 => -2 | 2 => -((5 / 2) / 2) * 12 := by
        ext ic; fin_cases ic <;> simp [X₁]; norm_num
      have hV₁ : V₁ = fun c ↦ match c with
          | 0 => (12 : ℝ) | 1 => -2 | 2 => -((5 / 2) / 2) * 12 - (1 / 2) * 12 := by
        ext c; fin_cases c <;> simp [V₁]; norm_num
      rwa [hX₁, hV₁]
    · rw [Fin.eq_zero i, Pi.sub_apply, twoBlockWall_flowMatrix_transpose_mulVec,
        exactReinfAdmissibilityOffset_apply, Fin.sum_univ_one, twoBlockWall_reinforcements,
        twoBlockWall_reinforcementYield, twoBlockWall_frictionCoeff,
        twoBlockWall_interface_halfLength]
      fin_cases k <;> simp [X₁] <;> norm_num
  have hobj₀ : klaObjective M₀ Fd U_rock = 8 / 5 := by
    rw [klaObjective_def, reinfPullVec_def]
    simp [M₀, Fd, U_rock, dotProduct]
    norm_num
  have hobj₁ : klaObjective M₁ Fd U_slide = 12 := by
    rw [klaObjective_addReinforcement, klaObjective_def, reinfPullVec_def,
      localReinfRow_dotProduct_eq_compat]
    have hK₁' := (isAssociativeKLAFeasible_iff).mp
      ((isAssociativeKLAFeasible_addReinforcement_iff M₀ ⟨0, .left⟩ Fl U_slide b_slide).mp
        hK₁_feas)
    have hB : ∀ c : Fin 3,
        (compatMatrix M₀ *ᵥ U_slide) (0, c) = (flowMatrix M₀ *ᵥ b_slide) (0, c) :=
      fun c ↦ sub_eq_zero.mp (congrFun hK₁'.1 (0, c))
    simp [M₀, Fd, U_slide, dotProduct, hB, localFlowMatAt_mulVec, b_slide, Fin.sum_univ_three]
    norm_num
  have hoptK₀ := assocKLAOptimal_of_sla2 M₀ Fd Fl hK₀_feas hS₀_feas hobj₀
  have hoptS₀ := sla2Optimal_of_assocKLA M₀ Fd Fl hK₀_feas hS₀_feas hobj₀
  have hoptK₁ := assocKLAOptimal_of_sla2 M₁ Fd Fl hK₁_feas hS₁_feas hobj₁
  have hoptS₁ := sla2Optimal_of_assocKLA M₁ Fd Fl hK₁_feas hS₁_feas hobj₁
  have hpos : ∀ U' b', IsAssociativeKLAOptimal M₀ Fd Fl U' b' →
      0 < localReinfRow M₀ 0 .left ⬝ᵥ U' := by
    rintro U' b' hopt'
    rw [isAssociativeKLAOptimal_iff, isAssociativeKLAFeasible_iff] at hopt'
    rcases hopt'.1 with ⟨hB', hD', hFl', hb'⟩
    have hU0 : ∀ c : Fin 3, U' (0, c) = 0 := fun c ↦ by
      have hc := congrFun hD' c
      rwa [twoBlockWall_constraintMat_mulVec] at hc
    have hFl1 : U' (1, 0) = 1 := by simpa [dotProduct, Fl] using hFl'
    have hBc : ∀ c : Fin 3, (compatMatrix M₀ *ᵥ U') (0, c) = (flowMatrix M₀ *ᵥ b') (0, c) :=
      fun c ↦ sub_eq_zero.mp (congrFun hB' (0, c))
    have h0 := hBc 0
    have h1 := hBc 1
    have h2 := hBc 2
    rw [twoBlockWall_compatMatrix_mulVec, flowMatrix_mulVec_apply,
      twoBlockWall_interface_halfLength, twoBlockWall_frictionCoeff, localFlowMatAt_mulVec]
      at h0 h1 h2
    simp only [hU0, sub_zero, mul_zero, add_zero, one_mul, hFl1, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    have hrow : localReinfRow M₀ 0 .left ⬝ᵥ U' =
        (U' (1, 1) - U' (0, 1)) - (U' (1, 2) - U' (0, 2)) := by
      rw [localReinfRow_dotProduct_eq_compat]
      dsimp only [M₀]
      simp_rw [twoBlockWall_compatMatrix_mulVec]
      simp [dotProduct, Fin.sum_univ_three, twoBlockWall_interface_halfLength]
      ring
    rw [hrow, hU0 1, hU0 2, sub_zero, sub_zero]
    linarith [hb' (0, 0), hb' (0, 1), hb' (0, 2), hb' (0, 3), hb' (0, 4)]
  refine ⟨hoptK₀, hoptS₀, hobj₀, hpos, hoptK₁, hoptS₁, hobj₁, ?_⟩
  exact addReinforcement_assocKLA_strict_increase_of_pos_opening M₀ ⟨0, .left⟩ Fd Fl
    (by dsimp only [M₀]; rw [twoBlockWall_frictionCoeff]; norm_num)
    (by dsimp only [M₀]; rw [twoBlockWall_reinforcementYield]; norm_num) hoptK₀ hoptK₁ hpos

/-- Optimal unilateral `SLA1` force distribution on symmetrically reinforced `twoBlockWall`
(`h = 2`, `μ = 2`, `μ̃ = 0`, `Ry = 10`, `nr = 2`, `α = 1 / 10`): attains optimal load multiplier
`22` with yielded left tie `R₀ = 10` and inactive right tie `R₁ = 0`. -/
theorem twoBlockWall_symmetric_sla1_optimal_force :
    let M := twoBlockWall 2 (by norm_num) 2 0 10 ![⟨0, .left⟩, ⟨0, .right⟩]
    let Fd : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 1) then -2 else 0
    let Fl : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 0) then 1 else 0
    ∃ XOpt VOpt, IsUnilateralSLA1Optimal M Fd Fl (1 / 10) 22 XOpt VOpt ![10, 0] := by
  intro M Fd Fl
  refine ⟨fun ic ↦ match ic.2 with | 0 => 22 | 1 => -12 | 2 => -12,
    fun c ↦ match c with | 0 => 22 | 1 => -2 | 2 => -33, ?_⟩
  rw [isUnilateralSLA1Optimal_iff, isUnilateralSLA1Feasible_iff,
    isUnilateralStaticallyAdmissible_iff, isStaticallyAdmissible_iff]
  refine ⟨⟨⟨?_, fun ⟨i, k⟩ ↦ ?_, fun r ↦ ?_⟩, fun r ↦ ?_⟩, fun lam' X' V' R' h' ↦ ?_⟩
  · ext ⟨j, c⟩
    simp only [M, Fd, Fl, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      twoBlockWall_compatMatrix_transpose_mulVec, twoBlockWall_constraintMat_transpose_mulVec,
      twoBlockWall_reinfMatrix_transpose_mulVec, Fin.sum_univ_two]
    fin_cases j <;> fin_cases c <;> simp <;> norm_num
  · rw [Fin.eq_zero i, twoBlockWall_flowMatrix_transpose_mulVec]
    fin_cases k <;> simp <;> norm_num
  · fin_cases r <;> dsimp only [M] <;> rw [twoBlockWall_reinforcementYield] <;> norm_num
  · fin_cases r <;> norm_num
  · rw [isUnilateralSLA1Feasible_iff, isUnilateralStaticallyAdmissible_iff,
      isStaticallyAdmissible_iff] at h'
    rcases h' with ⟨⟨heq', hNX', hRle'⟩, hR0'⟩
    have h10 := congrFun heq' (1, 0)
    have h11 := congrFun heq' (1, 1)
    have h12 := congrFun heq' (1, 2)
    simp only [M, Fd, Fl, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      twoBlockWall_compatMatrix_transpose_mulVec, twoBlockWall_constraintMat_transpose_mulVec,
      twoBlockWall_reinfMatrix_transpose_mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Extremity.sign_left, Extremity.sign_right, Prod.mk.injEq,
      Fin.isValue, one_ne_zero, zero_ne_one, and_false, add_zero] at h10 h11 h12
    norm_num at h10 h11 h12
    have h4 := hNX' (0, 4)
    rw [twoBlockWall_flowMatrix_transpose_mulVec] at h4
    dsimp only at h4
    have hlam : lam' ≤ 2 + 2 * R' 0 := by linarith
    have hR0le : R' 0 ≤ 10 := by simpa [M] using hRle' 0
    have hR1nn : 0 ≤ R' 1 := hR0' 1
    rw [sla1Objective_def, sla1Objective_def]
    simp only [M, twoBlockWall_reinforcementYield, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
    linarith

/-- Strong LP duality, `sInf`/`sSup` equality, reinforcement monotonicity, and optimal unilateral
`SLA1` bounds on `twoBlockWall` across both associative (`M₀`, `M₁`) and non-associative
(`M_sym`) assemblies. -/
theorem twoBlockWall_duality_and_monotonicity :
    let M₀ := twoBlockWall (5 / 2) (by norm_num) 1 1 10 (Fin.elim0 : Fin 0 → Reinforcement 1)
    let M₁ := M₀.addReinforcement ⟨0, .left⟩
    let M_sym := twoBlockWall 2 (by norm_num) 2 0 10 ![⟨0, .left⟩, ⟨0, .right⟩]
    let Fd : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 1) then -2 else 0
    let Fl : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 0) then 1 else 0
    let U_rock : Fin 2 × Fin 3 → ℝ := fun jc ↦ match jc with
      | (1, 0) => 1 | (1, 1) => 4 / 5 | (1, 2) => -4 / 5 | _ => 0
    let b_rock : Fin 1 × Fin 5 → ℝ := fun ik ↦ if ik = (0, 4) then 4 / 5 else 0
    let X₀ : Fin 1 × Fin 3 → ℝ := fun ic ↦ match ic.2 with
      | 0 => 8 / 5 | 1 => -2 | 2 => -2
    let V₀ : Fin 3 → ℝ := fun c ↦ match c with
      | 0 => 8 / 5 | 1 => -2 | 2 => -14 / 5
    sInf {z | ∃ U b, IsAssociativeKLAFeasible M₀ Fl U b ∧ z = klaObjective M₀ Fd U} =
        sSup {lam | ∃ X V, IsSLA2Feasible M₀ Fd Fl lam X V} ∧
      sInf {z | ∃ U b, IsAssociativeKLAFeasible M₀ Fl U b ∧ z = klaObjective M₀ Fd U} ≤
        sInf {z | ∃ U b, IsAssociativeKLAFeasible M₁ Fl U b ∧ z = klaObjective M₁ Fd U} ∧
      sSup {lam | ∃ X V, IsSLA2Feasible M₀ Fd Fl lam X V} ≤
        sSup {lam | ∃ X V, IsSLA2Feasible M₁ Fd Fl lam X V} ∧
      IsAssociativeKLAFeasible M₁ Fl U_rock b_rock ∧
      klaObjective M₀ Fd U_rock ≤ klaObjective M₁ Fd U_rock ∧
      IsSLA2Feasible M₁ Fd Fl (8 / 5) X₀ V₀ ∧
      IsUnilateralSLA1Feasible M₁ Fd Fl (8 / 5) X₀ V₀ (Fin.snoc (α := fun _ ↦ ℝ) Fin.elim0 0) ∧
      (∀ lam0 X0 V0 R0, IsUnilateralStaticallyAdmissible M_sym Fd Fl lam0 X0 V0 R0 →
        lam0 - (1 / 10 : ℝ) ≤ 22) ∧
      (∀ X V R, IsUnilateralStaticallyAdmissible M_sym Fd Fl 22 X V R →
        (10 : ℝ) ≤ R 0 + R 1) := by
  intro M₀ M₁ M_sym Fd Fl U_rock b_rock X₀ V₀
  obtain ⟨hoptK₀, hoptS₀, _, _, hoptK₁, _, _, _⟩ :=
    twoBlockWall_rocking_to_sliding_mechanism_switch
  have hK₀_feas : IsAssociativeKLAFeasible M₀ Fl U_rock b_rock :=
    ((isAssociativeKLAOptimal_iff).mp hoptK₀).1
  have hS₀_feas : IsSLA2Feasible M₀ Fd Fl (8 / 5) X₀ V₀ :=
    ((isSLA2Optimal_iff).mp hoptS₀).1
  have hK₁_feas := ((isAssociativeKLAOptimal_iff).mp hoptK₁).1
  have hK₀_ex : ∃ U b, IsAssociativeKLAFeasible M₀ Fl U b := ⟨U_rock, b_rock, hK₀_feas⟩
  have hS₀_ex : ∃ lam X V, IsSLA2Feasible M₀ Fd Fl lam X V := ⟨8 / 5, X₀, V₀, hS₀_feas⟩
  have hbddK₀ := assocKLA_bddBelow_of_sla2Feasible M₀ Fd Fl hS₀_feas
  have hbddS₁ := sla2_bddAbove_of_assocKLAFeasible M₁ Fd Fl hK₁_feas
  have hinf_sup := sInf_klaObjective_eq_sSup_sla2_of_feasible M₀ Fd Fl hK₀_ex hS₀_ex
  have haddK := addReinforcement_assocKLA_feasible_and_obj_le M₀ ⟨0, .left⟩ Fd Fl U_rock b_rock
    (by simp [M₀]) (by simp [M₀]) hK₀_feas
  have haddS := addReinforcement_sla2_feasible M₀ ⟨0, .left⟩ Fd Fl (by simp [M₀]) (by simp [M₀])
    hS₀_feas
  have hU₁ : IsUnilateralSLA1Feasible M₀ Fd Fl (8 / 5) X₀ V₀ Fin.elim0 := by
    rw [isUnilateralSLA1Feasible_iff, isUnilateralStaticallyAdmissible_iff,
      isStaticallyAdmissible_iff]
    have hS₀' := (isSLA2Feasible_iff).mp hS₀_feas
    refine ⟨⟨?_, fun ik ↦ ?_, fun r ↦ Fin.elim0 r⟩, fun r ↦ Fin.elim0 r⟩
    · have h0 : (reinfMatrix M₀)ᵀ *ᵥ Fin.elim0 = 0 := by ext jc; simp [Matrix.mulVec, dotProduct]
      rw [h0, add_zero]
      exact hS₀'.1
    · have hoff : exactReinfAdmissibilityOffset M₀ ik = 0 := by
        rw [exactReinfAdmissibilityOffset_apply]; simp [M₀]
      have hsub := hS₀'.2 ik
      rwa [Pi.sub_apply, hoff, sub_zero] at hsub
  have haddU₁ := addReinforcement_unilateralSLA1_feasible M₀ ⟨0, .left⟩ Fd Fl (by simp [M₀]) hU₁
  obtain ⟨_, _, hopt_sym⟩ := twoBlockWall_symmetric_sla1_optimal_force
  refine ⟨hinf_sup, addReinforcement_sInf_kla_le M₀ ⟨0, .left⟩ Fd Fl (by simp [M₀]) (by simp [M₀])
      hK₀_ex hbddK₀,
    addReinforcement_sSup_sla2_le M₀ ⟨0, .left⟩ Fd Fl (by simp [M₀]) (by simp [M₀]) hS₀_ex hbddS₁,
    haddK.1, haddK.2, haddS, haddU₁,
    fun lam0 X0 V0 R0 h0 ↦ unilateralSLA1_load_bound_of_optimal M_sym Fd Fl (1 / 10)
      (by norm_num) (by simp [M_sym]) (by norm_num) hopt_sym h0,
    fun X V R h ↦ ?_⟩
  have hsum := unilateralSLA1_reinfSum_min_of_optimal M_sym Fd Fl (1 / 10)
    (by norm_num) (by simp [M_sym]) (by norm_num) hopt_sym h
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
  linarith

/-- Rigid-versus-weak reinforcement contrast on `twoBlockWall` (`h = 5 / 2`, `μ = μ̃ = 1`, `W = 2`,
reinforcement at `(0, .left)`): under rigid reinforcement (`IsRigidReinfKinematicallyCompatible`,
i.e. zero reinforcement opening from infinite yield strength), no normalized collapse mechanism
(`U ⬝ᵥ Fl = 1`) exists because associative dilatant sliding requires positive opening at
`(0, .left)`. Under finite-yield weak reinforcement (`Ry = 1 / 2`), plastic opening
`(reinfMatrix M_weak *ᵥ U_rock) 0 = 8 / 5 > 0` activates at `R 0 = 1 / 2` (dissipating work
`(1 / 2) * (8 / 5) = 4 / 5`), attaining an `IsUnilateralMCPSolution` and joint associative
KLA/SLA2 optimality at collapse multiplier `12 / 5`, strictly above the unreinforced capacity
`8 / 5`. -/
theorem twoBlockWall_rigid_vs_weak_reinf_contrast :
    let M₀ := twoBlockWall (5 / 2) (by norm_num) 1 1 (1 / 2) (Fin.elim0 : Fin 0 → Reinforcement 1)
    let M_weak := twoBlockWall (5 / 2) (by norm_num) 1 1 (1 / 2) (fun _ : Fin 1 ↦ ⟨0, .left⟩)
    let Fd : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 1) then -2 else 0
    let Fl : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 0) then 1 else 0
    let U_rock : Fin 2 × Fin 3 → ℝ := fun jc ↦ match jc with
      | (1, 0) => 1 | (1, 1) => 4 / 5 | (1, 2) => -4 / 5 | _ => 0
    let b_rock : Fin 1 × Fin 5 → ℝ := fun ik ↦ if ik = (0, 4) then 4 / 5 else 0
    let X_sla2 : Fin 1 × Fin 3 → ℝ := fun ic ↦ match ic.2 with
      | 0 => 12 / 5 | 1 => -2 | 2 => -3
    let V_weak : Fin 3 → ℝ := fun c ↦ match c with
      | 0 => 12 / 5 | 1 => -2 | 2 => -21 / 5
    (¬ ∃ U b, IsRigidReinfKinematicallyCompatible M_weak 0 0 U b ∧ U ⬝ᵥ Fl = 1) ∧
      (reinfMatrix M_weak *ᵥ U_rock) 0 = 8 / 5 ∧
      0 < (reinfMatrix M_weak *ᵥ U_rock) 0 ∧
      IsAssociativeKLAOptimal M_weak Fd Fl U_rock b_rock ∧
      IsSLA2Optimal M_weak Fd Fl (12 / 5) X_sla2 V_weak ∧
      klaObjective M_weak Fd U_rock = 12 / 5 ∧
      IsUnilateralMCPSolution M_weak Fd Fl 0 0 (12 / 5) U_rock b_rock
        (X_sla2 - reinfWrench M_weak (fun _ ↦ 1 / 2)) V_weak (fun _ ↦ 1 / 2) ∧
      klaObjective M₀ Fd U_rock = 8 / 5 ∧
      klaObjective M₀ Fd U_rock < klaObjective M_weak Fd U_rock := by
  intro M₀ M_weak Fd Fl U_rock b_rock X_sla2 V_weak
  have hno_rigid :
      ¬ ∃ U b, IsRigidReinfKinematicallyCompatible M_weak 0 0 U b ∧ U ⬝ᵥ Fl = 1 := by
    rintro ⟨U, b, hrig, hFl⟩
    rw [isRigidReinfKinematicallyCompatible_iff] at hrig
    rcases hrig with ⟨hB, hD, hb, hC⟩
    have hU0 : ∀ c : Fin 3, U (0, c) = 0 := fun c ↦ by
      have hc := congrFun hD c
      dsimp only [M_weak] at hc
      simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, twoBlockWall_constraintMat_mulVec] at hc
      exact hc
    have hU10 : U (1, 0) = 1 := by simpa [dotProduct, Fl] using hFl
    have hBc : ∀ c : Fin 3,
        (compatMatrix M_weak *ᵥ U) (0, c) = (dilatancyMatrix M_weak *ᵥ b) (0, c) := fun c ↦ by
      have hc := congrFun hB (0, c)
      simp only [Pi.sub_apply, Pi.zero_apply, sub_zero] at hc
      linarith
    have h0 := hBc 0
    have h1 := hBc 1
    have h2 := hBc 2
    dsimp only [M_weak] at h0 h1 h2
    rw [twoBlockWall_compatMatrix_mulVec, twoBlockWall_dilatancyMatrix_mulVec] at h0 h1 h2
    simp only [hU0, hU10, sub_zero, mul_zero, add_zero, one_mul] at h0 h1 h2
    have hC0 := congrFun hC 0
    dsimp only [M_weak] at hC0
    rw [twoBlockWall_reinfMatrix_mulVec, Pi.zero_apply] at hC0
    simp only [hU0, sub_zero, Extremity.sign_left] at hC0
    linarith [hb (0, 0), hb (0, 1), hb (0, 2), hb (0, 3), hb (0, 4)]
  have hopen : (reinfMatrix M_weak *ᵥ U_rock) 0 = 8 / 5 := by
    dsimp only [M_weak]
    rw [twoBlockWall_reinfMatrix_mulVec]
    simp [U_rock]
    norm_num
  have hM_eq : M_weak = M₀.addReinforcement ⟨0, .left⟩ :=
    (twoBlockWall_addLeft_eq (5 / 2) (by norm_num) 1 1 (1 / 2)).symm
  have hK₀_feas : IsAssociativeKLAFeasible M₀ Fl U_rock b_rock := by
    refine (isAssociativeKLAFeasible_iff).mpr ⟨?_, ?_, by simp [dotProduct, Fl, U_rock],
      fun ik ↦ by dsimp only [b_rock]; split_ifs <;> norm_num⟩
    · ext ⟨i, c⟩
      rw [Fin.eq_zero i, Pi.sub_apply, twoBlockWall_compatMatrix_mulVec, flowMatrix_mulVec_apply,
        twoBlockWall_interface_halfLength, twoBlockWall_frictionCoeff, localFlowMatAt_mulVec]
      fin_cases c <;> simp [U_rock, b_rock] <;> norm_num
    · ext c
      rw [twoBlockWall_constraintMat_mulVec]
      fin_cases c <;> simp [U_rock]
  have hK_weak : IsAssociativeKLAFeasible M_weak Fl U_rock b_rock := by
    rw [hM_eq, isAssociativeKLAFeasible_addReinforcement_iff]
    exact hK₀_feas
  have hS_weak : IsSLA2Feasible M_weak Fd Fl (12 / 5) X_sla2 V_weak := by
    refine (isSLA2Feasible_iff).mpr ⟨?_, fun ⟨i, k⟩ ↦ ?_⟩
    · have hw := twoBlockWall_sla2_witness_eq (5 / 2) (by norm_num) 1 1 (1 / 2) 2 (12 / 5)
        (fun _ : Fin 1 ↦ ⟨0, .left⟩)
      have hX : X_sla2 = fun ic ↦ match ic.2 with
          | 0 => (12 / 5 : ℝ) | 1 => -2 | 2 => -((5 / 2) / 2) * (12 / 5) := by
        ext ic; fin_cases ic <;> simp [X_sla2]; norm_num
      have hV : V_weak = fun c ↦ match c with
          | 0 => (12 / 5 : ℝ) | 1 => -2 | 2 => -((5 / 2) / 2) * (12 / 5) - (1 / 2) * (12 / 5) := by
        ext c; fin_cases c <;> simp [V_weak]; norm_num
      rwa [hX, hV]
    · rw [Fin.eq_zero i, Pi.sub_apply, twoBlockWall_flowMatrix_transpose_mulVec,
        exactReinfAdmissibilityOffset_apply, Fin.sum_univ_one, twoBlockWall_reinforcements,
        twoBlockWall_reinforcementYield, twoBlockWall_frictionCoeff,
        twoBlockWall_interface_halfLength]
      fin_cases k <;> simp [X_sla2] <;> norm_num
  have hobj₀ : klaObjective M₀ Fd U_rock = 8 / 5 := by
    rw [klaObjective_def, reinfPullVec_def]
    simp [M₀, Fd, U_rock, dotProduct]
    norm_num
  have hobj_weak : klaObjective M_weak Fd U_rock = 12 / 5 := by
    rw [klaObjective_def, dotProduct_sub, dotProduct_smul, smul_eq_mul, reinfPullVec_def,
      Matrix.dotProduct_transpose_mulVec]
    have hdot1 : (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ (reinfMatrix M_weak *ᵥ U_rock) = 8 / 5 := by
      simp only [dotProduct, Fin.sum_univ_one, one_mul, hopen]
    rw [hdot1]
    simp [M_weak, Fd, U_rock, dotProduct]
    norm_num
  have hoptK_weak := assocKLAOptimal_of_sla2 M_weak Fd Fl hK_weak hS_weak hobj_weak
  have hoptS_weak := sla2Optimal_of_assocKLA M_weak Fd Fl hK_weak hS_weak hobj_weak
  have hmcp : IsUnilateralMCPSolution M_weak Fd Fl 0 0 (12 / 5) U_rock b_rock
      (X_sla2 - reinfWrench M_weak (fun _ ↦ 1 / 2)) V_weak (fun _ ↦ 1 / 2) := by
    have hRy_eq : (fun _ : Fin 1 ↦ M_weak.reinforcementYield) = fun _ ↦ (1 / 2 : ℝ) := by
      ext r; simp [M_weak]
    have hraw := isUnilateralMCPSolution_of_assoc_kla_sla2_optimal M_weak Fd Fl
      (by simp [M_weak]) (by simp [M_weak]) (by simp [M_weak])
      hoptK_weak hoptS_weak hobj_weak
    rwa [hRy_eq] at hraw
  exact ⟨hno_rigid, hopen, by linarith, hoptK_weak, hoptS_weak, hobj_weak, hmcp, hobj₀, by linarith⟩

end TwoBlockWallExamples

end Papers.arxiv_2509_02559
