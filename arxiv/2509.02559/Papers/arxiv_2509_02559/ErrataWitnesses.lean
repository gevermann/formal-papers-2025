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
public import Papers.arxiv_2509_02559.TwoBlockWall

/-!
# Section 4.1 Source Discrepancy Witnesses and Infinite-Yield Non-Vacuity

This module provides compiling witnesses under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on the nondegenerate two-block masonry wall `Papers.arxiv_2509_02559.twoBlockWall`
for Section 4.1 of Fraddosio, Lasorella, Piccioni, and Sacco (*Limit Analysis Approach for Optimal
Reinforcement Design of Masonry Structures: the Weak Reinforcement Concept*, `arXiv:2509.02559`):

* **Unilateral lower bound in SLA1**:
  `Papers.arxiv_2509_02559.twoBlockWall_unilateralSLA1_right_max` exhibits a right-reinforced
  two-block wall where `IsUnilateralSLA1Feasible` (enforcing `0 ≤ R`) caps `sla1Objective` at `2`,
  whereas literal `IsSLA1Feasible` (omitting `0 ≤ R`) admits `R = -1` with objective
  `2 + 1 / 100 > 2`.
* **Exact interface admissibility offset in SLA2**:
  `Papers.arxiv_2509_02559.twoBlockWall_paperSLA2_strictly_below_sla1` exhibits a left-reinforced
  two-block wall where `IsUnilateralSLA1Feasible` and repaired `IsSLA2Feasible` attain `λ = 12`,
  whereas literal `IsPaperSLA2Feasible` is bounded above by `λ ≤ 2`.
* **Infinite-yield rigid-reinforcement non-vacuity**:
  `Papers.arxiv_2509_02559.twoBlockWall_infiniteYield_rigidReinf_witness` exhibits a
  left-reinforced two-block wall with a pure horizontal sliding mechanism (`reinfMatrix M *ᵥ U = 0`)
  and equilibrated forces satisfying `IsRigidReinfKinematicallyCompatible`,
  `IsUnboundedYieldStaticallyAdmissible`, and `IsUnilateralMCPSolution` for all `Ry ≥ 1` via
  `Papers.arxiv_2509_02559.rigidReinf_mcp_iff_large_yield`.

## Main declarations

* `Papers.arxiv_2509_02559.twoBlockWall_unilateralSLA1_right_max`
* `Papers.arxiv_2509_02559.twoBlockWall_paperSLA2_strictly_below_sla1`
* `Papers.arxiv_2509_02559.twoBlockWall_infiniteYield_rigidReinf_witness`

## Source correspondence

* `paper_05.tex` (`arXiv:2509.02559`), Section 4.1:
  - Unilateral lower bound $\mathbf{0} \le \mathbf{R}$: `twoBlockWall_unilateralSLA1_right_max`.
  - Interface admissibility offset $\widehat{\mathbf{R}}$ (Eqs. (23)–(27), `paper_05.tex:498–544`):
    `twoBlockWall_paperSLA2_strictly_below_sla1`.
  - Infinite reinforcement yield limit $R_y \to +\infty$ (Section 4.1 Remark):
    `twoBlockWall_infiniteYield_rigidReinf_witness`.

## Formalization notes

Two formalization notes apply to Section 4.1 of `arXiv:2509.02559v1`:

1. **Unilateral lower bound in SLA1**: Eq. (16) (`paper_05.tex:375`) and Eq. (21)
   (`paper_05.tex:480`) display only $\mathbf{R} - \mathbf{1}R_y \le \mathbf{0}$ and omit
   $\mathbf{0} \le \mathbf{R}$.
2. **Interface admissibility offset in SLA2**: Eqs. (23)–(27) (`paper_05.tex:498–544`) omit the
   normal and frictional shifts $(R_y, \mu R_y, \mu R_y)$ in $\widehat{\mathbf{R}}$.
-/

public section

namespace Papers.arxiv_2509_02559

open Matrix

/-! ### Source Discrepancy Witnesses and Infinite-Yield Non-Vacuity on `twoBlockWall` -/

section TwoBlockWallWitnesses

private lemma twoBlockWall_sla2_top_eq {μ muTilde Ry : ℝ}
    {reinfs : Fin 1 → Reinforcement 1} {lam : ℝ} {X : Fin 1 × Fin 3 → ℝ} {V : Fin 3 → ℝ}
    (heq : (compatMatrix (twoBlockWall 2 (by norm_num) μ muTilde Ry reinfs))ᵀ *ᵥ X +
        (twoBlockWall 2 (by norm_num) μ muTilde Ry reinfs).constraintMatᵀ *ᵥ V -
        ((fun jc ↦ if jc = (1, 1) then -2 else 0) +
          lam • fun jc ↦ if jc = (1, 0) then 1 else 0) = 0) :
    X (0, 0) = lam ∧ X (0, 1) = -2 := by
  have h10 := congrFun heq (1, 0)
  have h11 := congrFun heq (1, 1)
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    twoBlockWall_compatMatrix_transpose_mulVec, twoBlockWall_constraintMat_transpose_mulVec,
    Prod.mk.injEq, Fin.isValue, one_ne_zero, zero_ne_one, and_false, ↓reduceIte,
    add_zero, zero_add] at h10 h11
  norm_num at h10 h11
  exact ⟨by linarith, by linarith⟩

/-- Witness on `twoBlockWall` for the omitted `0 ≤ R` lower bound in Eq. (21) (`paper_05.tex:480`):
with height `2`, `μ = 2`, `μ̃ = 0`, `R_y = 10`, one reinforcement at `(0, .right)`, downward dead
load `-2` on the upper block, unit horizontal live load `+1`, and `α = 1/10`, every unilateral
SLA1 solution has `sla1Objective ≤ 2` (attained at `λ = 2, R = 0`), whereas literal SLA1 without
`0 ≤ R` admits `λ = 2, R = -1` with objective `2 + 1 / 100 > 2`. -/
theorem twoBlockWall_unilateralSLA1_right_max :
    let M := twoBlockWall 2 (by norm_num) 2 0 10 (fun _ : Fin 1 ↦ ⟨0, .right⟩)
    let Fd : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 1) then -2 else 0
    let Fl : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 0) then 1 else 0
    (∀ lam X V R, IsUnilateralSLA1Feasible M Fd Fl lam X V R →
      sla1Objective M (1 / 10) lam R ≤ 2) ∧
    (∃ X V, IsUnilateralSLA1Feasible M Fd Fl 2 X V 0 ∧
      sla1Objective M (1 / 10) 2 0 = 2) ∧
    (∃ X V, IsSLA1Feasible M Fd Fl 2 X V (fun _ ↦ -1) ∧
      sla1Objective M (1 / 10) 2 (fun _ ↦ -1) = 2 + 1 / 100 ∧
      2 < sla1Objective M (1 / 10) 2 (fun _ ↦ -1)) := by
  intro M Fd Fl
  have hobj : ∀ lam (R : Fin 1 → ℝ), sla1Objective M (1 / 10) lam R = lam - (1 / 100) * R 0 := by
    intro lam R; rw [sla1Objective_def]
    simp only [M, twoBlockWall_reinforcementYield, Nat.cast_one, Fin.sum_univ_one]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro lam X V R huni
    rw [isUnilateralSLA1Feasible_iff, isUnilateralStaticallyAdmissible_iff,
      isStaticallyAdmissible_iff] at huni
    rcases huni with ⟨⟨heq, hNX, _⟩, hR0⟩
    have h10 := congrFun heq (1, 0)
    have h11 := congrFun heq (1, 1)
    have h12 := congrFun heq (1, 2)
    simp only [Fd, Fl, M, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      twoBlockWall_compatMatrix_transpose_mulVec, twoBlockWall_constraintMat_transpose_mulVec,
      twoBlockWall_reinfMatrix_transpose_mulVec, Fin.sum_univ_one, Extremity.sign_right, one_mul,
      Prod.mk.injEq, Fin.isValue, one_ne_zero, zero_ne_one, and_false, ↓reduceIte, add_zero,
      zero_add] at h10 h11 h12
    norm_num at h10 h11 h12
    have h4 := hNX (0, 4)
    rw [twoBlockWall_flowMatrix_transpose_mulVec] at h4
    dsimp only at h4
    have hlam : lam ≤ 2 := by linarith
    rw [hobj]; linarith [hR0 0]
  · refine ⟨fun ic ↦ match ic.2 with | 0 => 2 | 1 => -2 | 2 => -2,
      fun c ↦ match c with | 0 => 2 | 1 => -2 | 2 => -3, ?_, ?_⟩
    · rw [isUnilateralSLA1Feasible_iff, isUnilateralStaticallyAdmissible_iff,
        isStaticallyAdmissible_iff]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · ext ⟨j, c⟩
        simp only [M, Fd, Fl, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          twoBlockWall_compatMatrix_transpose_mulVec, twoBlockWall_constraintMat_transpose_mulVec,
          twoBlockWall_reinfMatrix_transpose_mulVec]
        fin_cases j <;> fin_cases c <;> simp; norm_num
      · rintro ⟨i, k⟩; rw [Fin.eq_zero i, twoBlockWall_flowMatrix_transpose_mulVec]
        fin_cases k <;> norm_num
      · intro r; simp [M]
      · intro r; simp
    · rw [hobj]; norm_num
  · refine ⟨fun ic ↦ match ic.2 with | 0 => 2 | 1 => -1 | 2 => -1,
      fun c ↦ match c with | 0 => 2 | 1 => -2 | 2 => -3, ?_, ?_, ?_⟩
    · rw [isSLA1Feasible_iff, isStaticallyAdmissible_iff]
      refine ⟨?_, ?_, ?_⟩
      · ext ⟨j, c⟩
        simp only [M, Fd, Fl, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          twoBlockWall_compatMatrix_transpose_mulVec, twoBlockWall_constraintMat_transpose_mulVec,
          twoBlockWall_reinfMatrix_transpose_mulVec, Fin.sum_univ_one, Extremity.sign_right]
        fin_cases j <;> fin_cases c <;> simp <;> norm_num
      · rintro ⟨i, k⟩; rw [Fin.eq_zero i, twoBlockWall_flowMatrix_transpose_mulVec]
        fin_cases k <;> norm_num
      · intro r; simp [M]; norm_num
    · rw [hobj]; norm_num
    · rw [hobj]; norm_num

/-- Witness on `twoBlockWall` for the incomplete offset $\widehat{\mathbf{R}}$ in
Eqs. (23)–(27) (`paper_05.tex:498–544`): with height `2`, `μ = 1`, `μ̃ = 0`, `R_y = 10`, one
reinforcement at `(0, .left)`, downward dead load `-2`, and unit horizontal live load `+1`, both
`IsUnilateralSLA1Feasible` and repaired `IsSLA2Feasible` achieve the optimal multiplier `λ = 12`,
whereas every solution of literal `IsPaperSLA2Feasible` satisfies `λ ≤ 2`. -/
theorem twoBlockWall_paperSLA2_strictly_below_sla1 :
    let M := twoBlockWall 2 (by norm_num) 1 0 10 (fun _ : Fin 1 ↦ ⟨0, .left⟩)
    let Fd : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 1) then -2 else 0
    let Fl : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 0) then 1 else 0
    (∃ X V R, IsUnilateralSLA1Feasible M Fd Fl 12 X V R) ∧
    (∀ lam X V R, IsUnilateralSLA1Feasible M Fd Fl lam X V R → lam ≤ 12) ∧
    (∃ X V, IsSLA2Feasible M Fd Fl 12 X V) ∧
    (∀ lam X V, IsSLA2Feasible M Fd Fl lam X V → lam ≤ 12) ∧
    (∀ lam X V, IsPaperSLA2Feasible M Fd Fl lam X V → lam ≤ 2) := by
  intro M Fd Fl
  have hsla2_ub : ∀ lam X V, IsSLA2Feasible M Fd Fl lam X V → lam ≤ 12 := by
    intro lam X V hsla2
    rw [isSLA2Feasible_iff] at hsla2
    rcases hsla2 with ⟨heq, hNX⟩
    obtain ⟨hX0, hX1⟩ := twoBlockWall_sla2_top_eq heq
    have h1 := hNX (0, 1)
    rw [Pi.sub_apply, twoBlockWall_flowMatrix_transpose_mulVec,
      exactReinfAdmissibilityOffset_apply] at h1
    simp only [M, twoBlockWall_reinforcements, twoBlockWall_frictionCoeff,
      twoBlockWall_reinforcementYield, Fin.sum_univ_one, ↓reduceIte, mul_one] at h1
    linarith
  have hsla2_wit : ∃ X V, IsSLA2Feasible M Fd Fl 12 X V := by
    refine ⟨fun ic ↦ match ic.2 with | 0 => 12 | 1 => -2 | 2 => -12,
      fun c ↦ match c with | 0 => 12 | 1 => -2 | 2 => -18, ?_⟩
    rw [isSLA2Feasible_iff]
    refine ⟨?_, ?_⟩
    · ext ⟨j, c⟩
      simp only [M, Fd, Fl, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        twoBlockWall_compatMatrix_transpose_mulVec, twoBlockWall_constraintMat_transpose_mulVec]
      fin_cases j <;> fin_cases c <;> simp; norm_num
    · rintro ⟨i, k⟩
      rw [Fin.eq_zero i, Pi.sub_apply, twoBlockWall_flowMatrix_transpose_mulVec,
        exactReinfAdmissibilityOffset_apply]
      simp only [M, twoBlockWall_reinforcements, twoBlockWall_frictionCoeff,
        twoBlockWall_reinforcementYield, twoBlockWall_interface_halfLength, Extremity.sign_left,
        Fin.sum_univ_one, ↓reduceIte]
      fin_cases k <;> norm_num
  refine ⟨?_, ?_, hsla2_wit, hsla2_ub, ?_⟩
  · exact (exists_isUnilateralSLA1Feasible_iff_exists_isSLA2Feasible M Fd Fl 12
      (by simp [M]) (by simp [M])).mpr hsla2_wit
  · intro lam X V R h
    rcases (exists_isUnilateralSLA1Feasible_iff_exists_isSLA2Feasible M Fd Fl lam
      (by simp [M]) (by simp [M])).mp ⟨X, V, R, h⟩ with ⟨X', V', h'⟩
    exact hsla2_ub lam X' V' h'
  · intro lam X V hpap
    rw [isPaperSLA2Feasible_iff] at hpap
    rcases hpap with ⟨heq, hNX⟩
    obtain ⟨hX0, hX1⟩ := twoBlockWall_sla2_top_eq heq
    have h1 := hNX (0, 1)
    rw [Pi.sub_apply, twoBlockWall_flowMatrix_transpose_mulVec,
      paperReinfAdmissibilityOffset_apply] at h1
    simp only [M, twoBlockWall_reinforcements, Fin.sum_univ_one, ↓reduceIte, mul_zero] at h1
    linarith

/-- Standing-hypothesis non-vacuity and infinite-yield rigid-reinforcement witness on
`twoBlockWall` (`h = 2, μ = 1, μ̃ = 0`) with a left-extremity reinforcement: a pure horizontal
sliding mechanism `(U, b)` satisfies `reinfMatrix M *ᵥ U = 0` and
`IsRigidReinfKinematicallyCompatible`, equilibrated forces `(λ = 2, X, V, R = 0)` satisfy
`IsUnboundedYieldStaticallyAdmissible` and contact complementarity, and
`rigidReinf_mcp_iff_large_yield` yields `IsUnilateralMCPSolution` for all sufficiently large yield
limits `Ry` (explicitly all `Ry ≥ 1`). -/
theorem twoBlockWall_infiniteYield_rigidReinf_witness :
    let M := twoBlockWall 2 (by norm_num) 1 0 10 (fun _ : Fin 1 ↦ ⟨0, .left⟩)
    let Fd : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 1) then -2 else 0
    let Fl : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 0) then 1 else 0
    let U : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 0) then 1 else 0
    let b : Fin 1 × Fin 5 → ℝ := fun ik ↦ if ik = (0, 1) then 1 else 0
    let X : Fin 1 × Fin 3 → ℝ := fun ic ↦ match ic.2 with | 0 => 2 | 1 => -2 | 2 => -2
    let V : Fin 3 → ℝ := fun c ↦ match c with | 0 => 2 | 1 => -2 | 2 => -3
    let R : Fin 1 → ℝ := 0
    IsRigidReinfKinematicallyCompatible M 0 0 U b ∧
    IsUnboundedYieldStaticallyAdmissible M Fd Fl 2 X V R ∧
    (∃ Ry₀ : ℝ, 0 < Ry₀ ∧ ∀ Ry : ℝ, Ry₀ ≤ Ry →
      IsUnilateralMCPSolution (M.withReinforcementYield Ry) Fd Fl 0 0 2 U b X V R) ∧
    (∀ Ry : ℝ, 1 ≤ Ry →
      IsUnilateralMCPSolution (M.withReinforcementYield Ry) Fd Fl 0 0 2 U b X V R) := by
  intro M Fd Fl U b X V R
  have hrigid : IsRigidReinfKinematicallyCompatible M 0 0 U b := by
    rw [isRigidReinfKinematicallyCompatible_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext ⟨i, c⟩
      rw [Fin.eq_zero i, Pi.sub_apply, Pi.sub_apply, Pi.zero_apply, sub_zero,
        twoBlockWall_compatMatrix_mulVec, twoBlockWall_dilatancyMatrix_mulVec]
      fin_cases c <;> simp [U, b]
    · ext c
      rw [Pi.sub_apply, Pi.zero_apply, sub_zero, twoBlockWall_constraintMat_mulVec]
      fin_cases c <;> simp [U]
    · intro ik
      dsimp only [b]
      split_ifs <;> norm_num
    · ext r
      rw [Fin.eq_zero r, Pi.zero_apply, twoBlockWall_reinfMatrix_mulVec]
      simp [U]
  have hstat : IsUnboundedYieldStaticallyAdmissible M Fd Fl 2 X V R := by
    rw [isUnboundedYieldStaticallyAdmissible_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext ⟨j, c⟩
      simp only [M, Fd, Fl, R, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        twoBlockWall_compatMatrix_transpose_mulVec, twoBlockWall_constraintMat_transpose_mulVec,
        twoBlockWall_reinfMatrix_transpose_mulVec, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, neg_zero]
      fin_cases j <;> fin_cases c <;> simp <;> norm_num
    · rintro ⟨i, k⟩
      rw [Fin.eq_zero i, twoBlockWall_flowMatrix_transpose_mulVec]
      fin_cases k <;> norm_num [X]
    · intro r
      simp [R]
  have hcompB : b ⬝ᵥ ((flowMatrix M)ᵀ *ᵥ X) = 0 := by
    rw [dotProduct, Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Fin.sum_univ_five, twoBlockWall_flowMatrix_transpose_mulVec]
    simp [M, b, X]
  obtain ⟨hB, hD, hb, hC⟩ := isRigidReinfKinematicallyCompatible_iff.mp hrigid
  obtain ⟨heq, hNX, hR0⟩ := isUnboundedYieldStaticallyAdmissible_iff.mp hstat
  refine ⟨hrigid, hstat,
    (rigidReinf_mcp_iff_large_yield M Fd Fl 0 0 2 U b X V R).mp ⟨hrigid, hstat, hcompB⟩,
    fun Ry hRy ↦ ?_⟩
  rw [isUnilateralMCPSolution_iff, isMCPSolution_iff, isKinematicallyCompatible_iff,
    isStaticallyAdmissible_iff]
  refine ⟨⟨⟨?_, ?_, hb, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, hR0⟩
  · simpa only [compatMatrix_withReinforcementYield, dilatancyMatrix_withReinforcementYield]
      using hB
  · simpa only [MasonryAssembly.withReinforcementYield_constraintMat] using hD
  · intro r
    rw [reinfMatrix_withReinforcementYield, hC, Pi.zero_apply]
  · simpa only [compatMatrix_withReinforcementYield,
      MasonryAssembly.withReinforcementYield_constraintMat,
      reinfMatrix_withReinforcementYield] using heq
  · simpa only [flowMatrix_withReinforcementYield] using hNX
  · intro r
    rw [MasonryAssembly.withReinforcementYield_reinforcementYield]
    simp only [R, Pi.zero_apply, zero_sub, neg_nonpos]
    linarith
  · simpa only [flowMatrix_withReinforcementYield] using hcompB
  · rw [reinfMatrix_withReinforcementYield, hC, zero_dotProduct]

end TwoBlockWallWitnesses

end Papers.arxiv_2509_02559
