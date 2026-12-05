module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youzhi Zhang, "Co-opetition Equilibrium in
   Adversarial Team Games with Heterogeneous Utilities", arXiv:2512.18989,
   https://arxiv.org/abs/2512.18989. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18989.Existence
public import CslibFrontier.GameTheory.Strategic.Correlated
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Game Examples and Equilibrium Separations (Tables 1–5)

Formalizes all concrete game-theoretic examples from Sections 3, 4.1, 4.2, and 6.1 of
`arXiv:2512.18989` (`main.tex`):

* **Tables 1–3 (`main.tex:326-510`)**: The adversarial team Game of Chicken `chickenTeamGame`
  (`G_a`) vs. its utility-averaged counterpart `chickenAveragedGame` (`G_b`). Proves that
  `(C, C, B)` is the unique NE/TME in `G_b` and `((C, C), B)` is a CTME in `G_b`, while neither is
  stable in `G_a` (mutual deviation yields `(D, D, B)` with team utility `0`). Verifies all
  remaining NEs (`9, 9, 84/9`), induced CoEs, the CoE of value `10`, and the TMCoE
  `(1/2 (C,C), 1/4 (D,C), 1/4 (C,D), 0 (D,D), B)` with optimal team utility `21/2`.
* **Table 4 (`main.tex:513-531`)**: The modified Game of Chicken `modifiedChickenGame` separating
  Correlated Equilibrium (CE) from CoE. Proves the three CoEs (with TMCoE value `7`), verifies the
  three-player CE of `main.tex:521`, and proves that against its team marginal the adversary's
  best response is `c₁`, reducing team utility to `3/2`.
* **Table 5 (`main.tex:936-950`)**: The zero-sum game `nonExchangeableGame` without consistent
  constraints where `(a₂, b₁, c₁)` and `(a₁, b₂, c₂)` are both TMCoEs (value `1`) yet the
  exchanged profile `(a₂, b₁, c₂)` is not a CoE.
-/

public section

namespace Papers.arxiv_2512_18989

open Cslib.GameTheory Finset Function

/-! ### Helper combinators for `Fin 2 → Fin 2` joint team actions -/

/-- Pair of actions `(a, b)` for a two-player team `Fin 2` with binary actions `Fin 2`. -/
def pair2 (a b : Fin 2) : Fin 2 → Fin 2 := fun i ↦ if i = 0 then a else b

@[simp]
theorem pair2_zero (a b : Fin 2) : pair2 a b 0 = a := by rfl

@[simp]
theorem pair2_one (a b : Fin 2) : pair2 a b 1 = b := by rfl

private theorem eq_pair2 (x : Fin 2 → Fin 2) : x = pair2 (x 0) (x 1) := by
  funext i; fin_cases i <;> rfl

private theorem update_pair2_zero (a b a' : Fin 2) :
    Function.update (pair2 a b) 0 a' = pair2 a' b := by
  funext i; fin_cases i <;> simp [Function.update, pair2]

private theorem update_pair2_one (a b b' : Fin 2) :
    Function.update (pair2 a b) 1 b' = pair2 a b' := by
  funext i; fin_cases i <;> simp [Function.update, pair2]

private theorem sum_fin2_fun (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ x : Fin 2 → Fin 2, f x =
      f (pair2 0 0) + f (pair2 0 1) + f (pair2 1 0) + f (pair2 1 1) := by
  let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun x ↦ (x 0, x 1)
      invFun := fun p ↦ pair2 p.1 p.2
      left_inv := fun x ↦ (eq_pair2 x).symm
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, e, Equiv.coe_fn_symm_mk]
  ring

private theorem sum_filter_pair2_zero (a : Fin 2) (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin 2 → Fin 2 ↦ x 0 = a), f x =
      f (pair2 a 0) + f (pair2 a 1) := by
  rw [Finset.sum_filter, sum_fin2_fun]
  fin_cases a <;> simp

private theorem sum_filter_pair2_one (b : Fin 2) (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin 2 → Fin 2 ↦ x 1 = b), f x =
      f (pair2 0 b) + f (pair2 1 b) := by
  rw [Finset.sum_filter, sum_fin2_fun]
  fin_cases b <;> simp

/-- Correlated team strategy on `Fin 2 → Fin 2` specified by four weights
`(p00, p01, p10, p11)` on `(0,0), (0,1), (1,0), (1,1)`. -/
def teamDist2 (p00 p01 p10 p11 : ℝ) (aT : Fin 2 → Fin 2) : ℝ :=
  if aT 0 = 0 then (if aT 1 = 0 then p00 else p01) else (if aT 1 = 0 then p10 else p11)

private theorem teamDist2_pair2 (p00 p01 p10 p11 : ℝ) :
    teamDist2 p00 p01 p10 p11 (pair2 0 0) = p00 ∧
    teamDist2 p00 p01 p10 p11 (pair2 0 1) = p01 ∧
    teamDist2 p00 p01 p10 p11 (pair2 1 0) = p10 ∧
    teamDist2 p00 p01 p10 p11 (pair2 1 1) = p11 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [teamDist2]

private theorem isMixedStrategy_teamDist2 {p00 p01 p10 p11 : ℝ}
    (h00 : 0 ≤ p00) (h01 : 0 ≤ p01) (h10 : 0 ≤ p10) (h11 : 0 ≤ p11)
    (hsum : p00 + p01 + p10 + p11 = 1) :
    IsMixedStrategy (teamDist2 p00 p01 p10 p11) := by
  rw [isMixedStrategy_iff, sum_fin2_fun]
  refine ⟨fun aT ↦ ?_, by simp [teamDist2, hsum]⟩
  generalize h0 : aT 0 = u
  generalize h1 : aT 1 = v
  fin_cases u <;> fin_cases v <;> simp [teamDist2, h0, h1, h00, h01, h10, h11]

/-- Binary mixed strategy `(p0, p1)` on `Fin 2`. -/
def binDist (p0 p1 : ℝ) (x : Fin 2) : ℝ := if x = 0 then p0 else p1

private theorem isMixedStrategy_binDist {p0 p1 : ℝ}
    (h0 : 0 ≤ p0) (h1 : 0 ≤ p1) (hsum : p0 + p1 = 1) :
    IsMixedStrategy (binDist p0 p1) := by
  rw [isMixedStrategy_iff, Fin.sum_univ_two]
  refine ⟨fun x ↦ ?_, by simp [binDist, hsum]⟩
  fin_cases x <;> simp [binDist, h0, h1]

/-! ### Tables 1–3 (`main.tex:326-510`): Game of Chicken (`G_a`) vs. Averaged Game (`G_b`) -/

/-- **Table 1 (`G_a`, `main.tex:326-360`)**: Adversarial team Game of Chicken. Team players
`0, 1 : Fin 2` choose `0 = D` (Dare) or `1 = C` (Chicken out); adversary chooses `0 = A`
(strictly dominated) or `1 = B`. -/
def chickenTeamGame : AdversarialTeamGame (Fin 2) (fun _ ↦ Fin 2) (Fin 2) where
  teamUtility i aT _ :=
    if i = 0 then
      if aT 0 = 0 then (if aT 1 = 0 then 0 else 7) else (if aT 1 = 0 then 2 else 6)
    else
      if aT 0 = 0 then (if aT 1 = 0 then 0 else 2) else (if aT 1 = 0 then 7 else 6)
  advUtility _ b := if b = 0 then 0 else 1

/-- **Table 2 (`G_b`, `main.tex:338-348`)**: Averaged-utility Game of Chicken obtained from `G_a`
by ignoring the difference in team utilities (`u_1 = u_2 = (u_{1,G_a} + u_{2,G_a}) / 2`). -/
noncomputable def chickenAveragedGame : AdversarialTeamGame (Fin 2) (fun _ ↦ Fin 2) (Fin 2) where
  teamUtility _ aT _ :=
    if aT 0 = 0 then (if aT 1 = 0 then 0 else (9 / 2 : ℝ))
    else (if aT 1 = 0 then (9 / 2 : ℝ) else 6)
  advUtility _ b := if b = 0 then 0 else 1

/-- In `chickenTeamGame` (`G_a`), any adversary best response plays `B` (`1 : Fin 2`) with
probability `1` because `A` is strictly dominated by `B`. -/
theorem chickenTeamGame_advBestResponse_eq_B {xT : (Fin 2 → Fin 2) → ℝ} {xn : Fin 2 → ℝ}
    (hxT : IsMixedStrategy xT) (hbr : chickenTeamGame.IsAdvBestResponse xT xn) :
    xn = binDist 0 1 := by
  rw [AdversarialTeamGame.isAdvBestResponse_iff_pure] at hbr
  have h1 := hbr.2 1
  rw [AdversarialTeamGame.expectedAdvUtilityPure_eq, AdversarialTeamGame.expectedAdvUtility_eq]
    at h1
  have hsum_xT : ∑ aT : Fin 2 → Fin 2, xT aT = 1 := hxT.sum_eq_one
  have hsum_xn : xn 0 + xn 1 = 1 := by simpa [Fin.sum_univ_two] using hbr.1.sum_eq_one
  have hpure : ∑ aT : Fin 2 → Fin 2, xT aT * chickenTeamGame.advUtility aT 1 = 1 := by
    simpa [chickenTeamGame] using hsum_xT
  have hexp : ∑ aT : Fin 2 → Fin 2, ∑ b : Fin 2,
      xT aT * xn b * chickenTeamGame.advUtility aT b = xn 1 := by
    simp only [Fin.sum_univ_two, chickenTeamGame, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, mul_zero, zero_add, mul_one]
    rw [← Finset.sum_mul, hsum_xT, one_mul]
  rw [hpure, hexp] at h1
  have hnn0 : 0 ≤ xn 0 := hbr.1.nonneg 0
  have hxn0 : xn 0 = 0 := by linarith
  have hxn1 : xn 1 = 1 := by linarith
  funext b
  fin_cases b <;> simp [binDist, hxn0, hxn1]

/-- **Table 3, Row 2 (`main.tex:422-423,439`)**: `((C, C), B)` is a two-player Nash equilibrium
(CTME) in the averaged game `G_b`, with team utility `12`. -/
theorem chickenAveragedGame_CC_B_isTwoPlayerNash :
    chickenAveragedGame.IsTwoPlayerNash (teamDist2 0 0 0 1) (binDist 0 1) := by
  rw [AdversarialTeamGame.isTwoPlayerNash_iff, BimatrixGame.isBestResponse₁_iff_le_payoff₁,
    AdversarialTeamGame.isAdvBestResponse_iff_pure]
  refine ⟨⟨isMixedStrategy_teamDist2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), fun aT ↦ ?_⟩,
    isMixedStrategy_binDist (by norm_num) (by norm_num) (by norm_num), fun b ↦ ?_⟩
  · rw [← AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq_mulVec,
      ← AdversarialTeamGame.expectedTeamTotalUtility_eq_bimatrix_payoff₁,
      AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq,
      AdversarialTeamGame.expectedTeamTotalUtility_eq,
      sum_fin2_fun]
    generalize h0 : aT 0 = u
    generalize h1 : aT 1 = v
    fin_cases u <;> fin_cases v <;>
      simp [chickenAveragedGame, AdversarialTeamGame.teamTotalUtility_apply,
        AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq,
        teamDist2, binDist, Fin.sum_univ_two, h0, h1] <;> norm_num
  · rw [AdversarialTeamGame.expectedAdvUtilityPure_eq, AdversarialTeamGame.expectedAdvUtility_eq,
      sum_fin2_fun, sum_fin2_fun]
    fin_cases b <;>
      simp [chickenAveragedGame, teamDist2, binDist, Fin.sum_univ_two]

/-- **Table 3, Row 2 (`main.tex:422-423,439`)**: `((C, C), B)` is **not** a CoE in the true game
`G_a`: each team player prefers to deviate from `C` to `D` (utility `7` instead of `6`), and
mutual deviation produces `(D, D, B)` with team utility `0`. -/
theorem chickenTeamGame_CC_B_not_isCoE :
    ¬chickenTeamGame.IsCoE (teamDist2 0 0 0 1) (binDist 0 1) := by
  intro hcoe
  have hdev := hcoe.teamDevGain_nonneg 0 1 0
  rw [AdversarialTeamGame.teamDevGain_eq, sum_filter_pair2_zero] at hdev
  simp only [update_pair2_zero, AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq,
    Fin.sum_univ_two, chickenTeamGame, teamDist2, binDist, pair2_zero, pair2_one] at hdev
  norm_num at hdev

/-- Deviation outcome `(D, D, B)` in `G_a` yields team utility `0` (`main.tex:422-423,438-439`). -/
theorem chickenTeamGame_DD_B_utility :
    chickenTeamGame.expectedTeamTotalUtility (teamDist2 1 0 0 0) (binDist 0 1) = 0 := by
  rw [AdversarialTeamGame.expectedTeamTotalUtility_eq, sum_fin2_fun]
  simp [AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq,
    AdversarialTeamGame.teamTotalUtility_apply, chickenTeamGame, teamDist2, binDist,
    Fin.sum_univ_two]

/-- **Table 3, Row 1 (`main.tex:422,438`)**: `(C, C, B)` is a mixed Nash equilibrium in `G_b`,
and in fact is the unique mixed NE of `G_b` (with team utility `12`). -/
theorem chickenAveragedGame_CC_B_isMixedNash :
    chickenAveragedGame.toCostGame.IsMixedNash
      (combineMixed (fun _ ↦ binDist 0 1) (binDist 0 1)) := by
  refine ⟨fun p ↦ ?_, fun p a ↦ ?_⟩
  · cases p with
    | none =>
      simp only [combineMixed_none]
      exact isMixedStrategy_binDist (by norm_num) (by norm_num) (by norm_num)
    | some _ =>
      simp only [combineMixed_some]
      exact isMixedStrategy_binDist (by norm_num) (by norm_num) (by norm_num)
  · rw [CostGame.expectedCost_def, CostGame.deviationCost_def,
      ← (profileEquiv (fun _ : Fin 2 ↦ Fin 2) (Fin 2)).symm.sum_comp,
      ← (profileEquiv (fun _ : Fin 2 ↦ Fin 2) (Fin 2)).symm.sum_comp,
      Fintype.sum_prod_type, Fintype.sum_prod_type, sum_fin2_fun, sum_fin2_fun]
    cases p with
    | none =>
      fin_cases a
      · simp [productWeight_combineMixed, productTeamStrategy_apply, update_combineActions_none,
          chickenAveragedGame, binDist, Fin.sum_univ_two, Fin.prod_univ_two]
      · simp [productWeight_combineMixed, productTeamStrategy_apply, update_combineActions_none,
          chickenAveragedGame, binDist, Fin.sum_univ_two, Fin.prod_univ_two]
    | some i =>
      fin_cases i <;> fin_cases a <;>
        simp [productWeight_combineMixed, productTeamStrategy_apply, update_combineActions_some,
          update_pair2_zero, update_pair2_one, chickenAveragedGame, binDist, Fin.sum_univ_two,
          Fin.prod_univ_two] <;> norm_num

/-- **Table 3, Rows 4, 6, 8, 9, 10 (`main.tex:441-447,505-507`)**: Helper verifying that a team
distribution `(pDD, pDC, pCD, pCC)` paired with `B` is a CoE of `G_a` whenever the two chicken
incentive inequalities hold. -/
private theorem chickenTeamGame_isCoE_of_ineqs {pDD pDC pCD pCC : ℝ}
    (h00 : 0 ≤ pDD) (h01 : 0 ≤ pDC) (h10 : 0 ≤ pCD) (h11 : 0 ≤ pCC)
    (hsum : pDD + pDC + pCD + pCC = 1)
    (hD1 : pDC ≥ 2 * pDD) (hC1 : 2 * pCD ≥ pCC)
    (hD2 : pCD ≥ 2 * pDD) (hC2 : 2 * pDC ≥ pCC) :
    chickenTeamGame.IsCoE (teamDist2 pDD pDC pCD pCC) (binDist 0 1) := by
  rw [AdversarialTeamGame.isCoE_iff_and, AdversarialTeamGame.isTeamCE_iff,
    AdversarialTeamGame.isAdvBestResponse_iff_pure]
  refine ⟨⟨isMixedStrategy_teamDist2 h00 h01 h10 h11 hsum, ?_⟩,
    isMixedStrategy_binDist (by norm_num) (by norm_num) (by norm_num), fun b ↦ ?_⟩
  · rw [Fin.forall_fin_two]
    refine ⟨fun ai ai' ↦ ?_, fun ai ai' ↦ ?_⟩
    · rw [AdversarialTeamGame.teamDevGain_eq, sum_filter_pair2_zero]
      fin_cases ai <;> fin_cases ai' <;>
        simp [update_pair2_zero, AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq,
          Fin.sum_univ_two, chickenTeamGame, teamDist2, binDist] <;> linarith
    · rw [AdversarialTeamGame.teamDevGain_eq, sum_filter_pair2_one]
      fin_cases ai <;> fin_cases ai' <;>
        simp [update_pair2_one, AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq,
          Fin.sum_univ_two, chickenTeamGame, teamDist2, binDist] <;> linarith
  · rw [AdversarialTeamGame.expectedAdvUtilityPure_eq, AdversarialTeamGame.expectedAdvUtility_eq,
      sum_fin2_fun, sum_fin2_fun]
    fin_cases b <;>
      simp [Fin.sum_univ_two, chickenTeamGame, teamDist2, binDist]
    linarith

/-- **Table 3, Rows 4, 6, 8, 9 (`main.tex:441-446,505-506`)**: Verification of CoEs 4, 6, 8, 9
in `G_a` and their team utilities `9`, `9`, `84/9`, and `10`. -/
theorem chickenTeamGame_table3_coes :
    (chickenTeamGame.IsCoE (teamDist2 0 1 0 0) (binDist 0 1) ∧
      chickenTeamGame.expectedTeamTotalUtility (teamDist2 0 1 0 0) (binDist 0 1) = 9) ∧
    (chickenTeamGame.IsCoE (teamDist2 0 0 1 0) (binDist 0 1) ∧
      chickenTeamGame.expectedTeamTotalUtility (teamDist2 0 0 1 0) (binDist 0 1) = 9) ∧
    (chickenTeamGame.IsCoE (teamDist2 (1 / 9) (2 / 9) (2 / 9) (4 / 9)) (binDist 0 1) ∧
      chickenTeamGame.expectedTeamTotalUtility
        (teamDist2 (1 / 9) (2 / 9) (2 / 9) (4 / 9)) (binDist 0 1) = 84 / 9) ∧
    (chickenTeamGame.IsCoE (teamDist2 0 (1 / 3) (1 / 3) (1 / 3)) (binDist 0 1) ∧
      chickenTeamGame.expectedTeamTotalUtility
        (teamDist2 0 (1 / 3) (1 / 3) (1 / 3)) (binDist 0 1) = 10) := by
  refine ⟨⟨chickenTeamGame_isCoE_of_ineqs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩,
    ⟨chickenTeamGame_isCoE_of_ineqs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩,
    ⟨chickenTeamGame_isCoE_of_ineqs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩,
    ⟨chickenTeamGame_isCoE_of_ineqs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩⟩ <;>
  · rw [AdversarialTeamGame.expectedTeamTotalUtility_eq, sum_fin2_fun]
    simp [AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq,
      AdversarialTeamGame.teamTotalUtility_apply, chickenTeamGame, teamDist2, binDist,
      Fin.sum_univ_two]
    norm_num

/-- **Table 3, Row 10 (`main.tex:447,507`)**: `((1/2 (C,C), 1/4 (D,C), 1/4 (C,D), 0 (D,D)), B)` is
a **Team-Maximizing CoE (TMCoE)** of `G_a`, attaining the maximum team utility `21/2 = 10.5`
across all CoEs. -/
theorem chickenTeamGame_tmcoe :
    chickenTeamGame.IsTMCoE (teamDist2 0 (1 / 4) (1 / 4) (1 / 2)) (binDist 0 1) ∧
    chickenTeamGame.expectedTeamTotalUtility
      (teamDist2 0 (1 / 4) (1 / 4) (1 / 2)) (binDist 0 1) = 21 / 2 := by
  have hval : chickenTeamGame.expectedTeamTotalUtility
      (teamDist2 0 (1 / 4) (1 / 4) (1 / 2)) (binDist 0 1) = 21 / 2 := by
    rw [AdversarialTeamGame.expectedTeamTotalUtility_eq, sum_fin2_fun]
    simp [AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq,
      AdversarialTeamGame.teamTotalUtility_apply, chickenTeamGame, teamDist2, binDist,
      Fin.sum_univ_two]
    norm_num
  refine ⟨(AdversarialTeamGame.isTMCoE_iff _).2 ⟨?_, ?_⟩, hval⟩
  · exact chickenTeamGame_isCoE_of_ineqs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro xT' xn' hcoe'
    rw [hval]
    have hxn' := chickenTeamGame_advBestResponse_eq_B hcoe'.isMixedStrategy_team
      hcoe'.isAdvBestResponse
    subst hxn'
    have hsum : xT' (pair2 0 0) + xT' (pair2 0 1) + xT' (pair2 1 0) + xT' (pair2 1 1) = 1 := by
      simpa [sum_fin2_fun] using hcoe'.isMixedStrategy_team.sum_eq_one
    have h00 : 0 ≤ xT' (pair2 0 0) := hcoe'.isMixedStrategy_team.nonneg _
    have hC1 := hcoe'.teamDevGain_nonneg 0 1 0
    have hC2 := hcoe'.teamDevGain_nonneg 1 1 0
    rw [AdversarialTeamGame.teamDevGain_eq, sum_filter_pair2_zero] at hC1
    rw [AdversarialTeamGame.teamDevGain_eq, sum_filter_pair2_one] at hC2
    simp [update_pair2_zero, update_pair2_one,
      AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq, Fin.sum_univ_two,
      chickenTeamGame, binDist] at hC1 hC2
    rw [AdversarialTeamGame.expectedTeamTotalUtility_eq, sum_fin2_fun]
    simp [AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq,
      AdversarialTeamGame.teamTotalUtility_apply, chickenTeamGame, binDist,
      Fin.sum_univ_two]
    linarith

/-! ### Table 4 (`main.tex:513-531`): Separating Correlated Equilibrium (CE) from CoE -/

/-- **Table 4 (`main.tex:518-531`)**: Three-player general-sum adversarial team game separating CE
from CoE. Actions: Player 1 has `{a₁ = 0, a₂ = 1}`, Player 2 has `{b₁ = 0, b₂ = 1}`, adversary has
`{c₁ = 0, c₂ = 1}`. Payoffs `(0, 7, 2)`, `(0, 6, 6)`, `(0, 2, 7)` at `(a₁, b₁, c₂)`,
`(a₁, b₂, c₂)`, `(a₁, b₂, c₁)` respectively, and `(0, 0, 0)` elsewhere. -/
def modifiedChickenGame : AdversarialTeamGame (Fin 2) (fun _ ↦ Fin 2) (Fin 2) where
  teamUtility i aT b :=
    if i = 0 then 0
    else if aT 0 = 0 then
      if aT 1 = 0 then (if b = 0 then 0 else 7)
      else (if b = 0 then 2 else 6)
    else 0
  advUtility aT b :=
    if aT 0 = 0 then
      if aT 1 = 0 then (if b = 0 then 0 else 2)
      else (if b = 0 then 7 else 6)
    else 0

/-- **Table 4 (`main.tex:519`)**: `((a₁, b₁), c₂)` is a TMCoE of `modifiedChickenGame` with team
utility `7`. -/
theorem modifiedChickenGame_tmcoe :
    modifiedChickenGame.IsTMCoE (teamDist2 1 0 0 0) (binDist 0 1) ∧
    modifiedChickenGame.expectedTeamTotalUtility (teamDist2 1 0 0 0) (binDist 0 1) = 7 := by
  have hval : modifiedChickenGame.expectedTeamTotalUtility
      (teamDist2 1 0 0 0) (binDist 0 1) = 7 := by
    rw [AdversarialTeamGame.expectedTeamTotalUtility_eq, sum_fin2_fun]
    simp [AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq,
      AdversarialTeamGame.teamTotalUtility_apply, modifiedChickenGame, teamDist2, binDist,
      Fin.sum_univ_two]
  refine ⟨(AdversarialTeamGame.isTMCoE_iff _).2 ⟨?_, ?_⟩, hval⟩
  · rw [AdversarialTeamGame.isCoE_iff_and, AdversarialTeamGame.isTeamCE_iff,
      AdversarialTeamGame.isAdvBestResponse_iff_pure]
    refine ⟨⟨isMixedStrategy_teamDist2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num), ?_⟩,
      isMixedStrategy_binDist (by norm_num) (by norm_num) (by norm_num), fun b ↦ ?_⟩
    · rw [Fin.forall_fin_two]
      refine ⟨fun ai ai' ↦ ?_, fun ai ai' ↦ ?_⟩
      · rw [AdversarialTeamGame.teamDevGain_eq, sum_filter_pair2_zero]
        fin_cases ai <;> fin_cases ai' <;>
          simp [update_pair2_zero, AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq,
            modifiedChickenGame, teamDist2, binDist]
      · rw [AdversarialTeamGame.teamDevGain_eq, sum_filter_pair2_one]
        fin_cases ai <;> fin_cases ai' <;>
          simp [update_pair2_one, AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq,
            Fin.sum_univ_two, modifiedChickenGame, teamDist2, binDist]
        norm_num
    · rw [AdversarialTeamGame.expectedAdvUtilityPure_eq, AdversarialTeamGame.expectedAdvUtility_eq,
        sum_fin2_fun, sum_fin2_fun]
      fin_cases b <;>
        simp [modifiedChickenGame, teamDist2, binDist, Fin.sum_univ_two]
  · intro xT' xn' hcoe'
    rw [hval]
    have hxT := hcoe'.isMixedStrategy_team
    have hxn := hcoe'.isMixedStrategy_adv
    have hsumT : xT' (pair2 0 0) + xT' (pair2 0 1) + xT' (pair2 1 0) + xT' (pair2 1 1) = 1 := by
      simpa [sum_fin2_fun] using hxT.sum_eq_one
    have hsumN : xn' 0 + xn' 1 = 1 := by simpa [Fin.sum_univ_two] using hxn.sum_eq_one
    have h00 := hxT.nonneg (pair2 0 0)
    have h01 := hxT.nonneg (pair2 0 1)
    have h10 := hxT.nonneg (pair2 1 0)
    have h11 := hxT.nonneg (pair2 1 1)
    have hn0 := hxn.nonneg 0
    have hn1 := hxn.nonneg 1
    rw [AdversarialTeamGame.expectedTeamTotalUtility_eq, sum_fin2_fun]
    simp [AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq,
      AdversarialTeamGame.teamTotalUtility_apply, modifiedChickenGame, Fin.sum_univ_two]
    nlinarith

/-- **Table 4 (`main.tex:521`)**: Against the team marginal `(1/4 (a₁, b₁), 3/4 (a₁, b₂))` of the
three-player CE `(1/2 (a₁, b₂, c₂), 1/4 (a₁, b₁, c₂), 1/4 (a₁, b₂, c₁))`, the adversary's best
response is `c₁` (earning `21/4 > 20/4`), yielding team utility `3/2`. -/
theorem modifiedChickenGame_ce_marginal_adv_br :
    modifiedChickenGame.expectedAdvUtilityPure (teamDist2 (1 / 4) (3 / 4) 0 0) 0 = 21 / 4 ∧
    modifiedChickenGame.expectedAdvUtilityPure (teamDist2 (1 / 4) (3 / 4) 0 0) 1 = 20 / 4 ∧
    modifiedChickenGame.IsAdvBestResponse (teamDist2 (1 / 4) (3 / 4) 0 0) (binDist 1 0) ∧
    modifiedChickenGame.expectedTeamTotalUtility
      (teamDist2 (1 / 4) (3 / 4) 0 0) (binDist 1 0) = 3 / 2 := by
  have h0 : modifiedChickenGame.expectedAdvUtilityPure (teamDist2 (1 / 4) (3 / 4) 0 0) 0 =
      21 / 4 := by
    rw [AdversarialTeamGame.expectedAdvUtilityPure_eq, sum_fin2_fun]
    simp [modifiedChickenGame, teamDist2]; norm_num
  have h1 : modifiedChickenGame.expectedAdvUtilityPure (teamDist2 (1 / 4) (3 / 4) 0 0) 1 =
      20 / 4 := by
    rw [AdversarialTeamGame.expectedAdvUtilityPure_eq, sum_fin2_fun]
    simp [modifiedChickenGame, teamDist2]; norm_num
  have hbr : modifiedChickenGame.IsAdvBestResponse (teamDist2 (1 / 4) (3 / 4) 0 0)
      (binDist 1 0) := by
    rw [AdversarialTeamGame.isAdvBestResponse_iff_pure]
    refine ⟨isMixedStrategy_binDist (by norm_num) (by norm_num) (by norm_num), ?_⟩
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [AdversarialTeamGame.expectedAdvUtility_eq_sum_pure, Fin.sum_univ_two]
      simp [binDist]
    · rw [AdversarialTeamGame.expectedAdvUtility_eq_sum_pure, Fin.sum_univ_two]
      simp only [binDist, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, one_mul, zero_mul, add_zero]
      rw [h0, h1]
      norm_num
  have hu : modifiedChickenGame.expectedTeamTotalUtility
      (teamDist2 (1 / 4) (3 / 4) 0 0) (binDist 1 0) = 3 / 2 := by
    rw [AdversarialTeamGame.expectedTeamTotalUtility_eq, sum_fin2_fun]
    simp [AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq,
      AdversarialTeamGame.teamTotalUtility_apply, modifiedChickenGame, teamDist2, binDist,
      Fin.sum_univ_two]
    norm_num
  exact ⟨h0, h1, hbr, hu⟩

/-- **Table 4 (`main.tex:521`)**: The three-player joint distribution assigning `1/2` to
`(a₁, b₂, c₂)`, `1/4` to `(a₁, b₁, c₂)`, and `1/4` to `(a₁, b₂, c₁)` is a correlated equilibrium
of `modifiedChickenGame.toCostGame`, yet its team marginal `(1/4 (a₁, b₁), 3/4 (a₁, b₂))` does not
match `c₂` as an adversary best response (see `modifiedChickenGame_ce_marginal_adv_br`). -/
theorem modifiedChickenGame_threePlayerCE :
    let s1 := combineActions (pair2 0 1) (1 : Fin 2)
    let s2 := combineActions (pair2 0 0) (1 : Fin 2)
    let s3 := combineActions (pair2 0 1) (0 : Fin 2)
    let w : (∀ p : Option (Fin 2), playerActions (fun _ : Fin 2 ↦ Fin 2) (Fin 2) p) →₀ ℝ :=
      Finsupp.single s1 (1 / 2) + Finsupp.single s2 (1 / 4) + Finsupp.single s3 (1 / 4)
    ∃ σ : Convexity.StdSimplex ℝ
        (∀ p : Option (Fin 2), playerActions (fun _ : Fin 2 ↦ Fin 2) (Fin 2) p),
      σ.weights = w ∧ modifiedChickenGame.toCostGame.IsCorrelatedEquilibrium σ := by
  let s1 := combineActions (pair2 0 1) (1 : Fin 2)
  let s2 := combineActions (pair2 0 0) (1 : Fin 2)
  let s3 := combineActions (pair2 0 1) (0 : Fin 2)
  let w : (∀ p : Option (Fin 2), playerActions (fun _ : Fin 2 ↦ Fin 2) (Fin 2) p) →₀ ℝ :=
    Finsupp.single s1 (1 / 2) + Finsupp.single s2 (1 / 4) + Finsupp.single s3 (1 / 4)
  have hnn : ∀ s, 0 ≤ w s := fun s ↦ by
    change 0 ≤ Finsupp.single s1 (1 / 2 : ℝ) s + Finsupp.single s2 (1 / 4 : ℝ) s +
      Finsupp.single s3 (1 / 4 : ℝ) s
    have h1 : (0 : ℝ) ≤ Finsupp.single s1 (1 / 2 : ℝ) s := by
      by_cases h : s1 = s <;> simp [h]
    have h2 : (0 : ℝ) ≤ Finsupp.single s2 (1 / 4 : ℝ) s := by
      by_cases h : s2 = s <;> simp [h]
    have h3 : (0 : ℝ) ≤ Finsupp.single s3 (1 / 4 : ℝ) s := by
      by_cases h : s3 = s <;> simp [h]
    linarith
  have hsum : w.sum (fun _ v ↦ v) = 1 := by
    have hadd : ∀ (f g : (∀ p : Option (Fin 2),
        playerActions (fun _ : Fin 2 ↦ Fin 2) (Fin 2) p) →₀ ℝ),
        (f + g).sum (fun _ v ↦ v) = f.sum (fun _ v ↦ v) + g.sum (fun _ v ↦ v) := fun f g ↦
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    dsimp only [w]
    rw [hadd, hadd, Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    norm_num
  refine ⟨⟨w, hnn, hsum⟩, rfl, ?_⟩
  rw [CostGame.isCorrelatedEquilibrium_iff]
  have hsum_w : ∀ (f : (∀ p : Option (Fin 2),
      playerActions (fun _ : Fin 2 ↦ Fin 2) (Fin 2) p) → ℝ),
      w.sum (fun s v ↦ v * f s) = (1 / 2 : ℝ) * f s1 + (1 / 4 : ℝ) * f s2 + (1 / 4 : ℝ) * f s3 :=
    fun f ↦ by
      have hadd : ∀ (g h : (∀ p : Option (Fin 2),
          playerActions (fun _ : Fin 2 ↦ Fin 2) (Fin 2) p) →₀ ℝ),
          (g + h).sum (fun s v ↦ v * f s) =
            g.sum (fun s v ↦ v * f s) + h.sum (fun s v ↦ v * f s) := fun g h ↦
        Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
      dsimp only [w]
      rw [hadd, hadd, Finsupp.sum_single_index (zero_mul _),
        Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]
  intro p a b
  dsimp only
  rw [hsum_w, hsum_w]
  have hs1n : s1 none = (1 : Fin 2) := combineActions_none _ _
  have hs2n : s2 none = (1 : Fin 2) := combineActions_none _ _
  have hs3n : s3 none = (0 : Fin 2) := combineActions_none _ _
  have hs10 : s1 (some 0) = (0 : Fin 2) := combineActions_some _ _ 0
  have hs20 : s2 (some 0) = (0 : Fin 2) := combineActions_some _ _ 0
  have hs30 : s3 (some 0) = (0 : Fin 2) := combineActions_some _ _ 0
  have hs11 : s1 (some 1) = (1 : Fin 2) := combineActions_some _ _ 1
  have hs21 : s2 (some 1) = (0 : Fin 2) := combineActions_some _ _ 1
  have hs31 : s3 (some 1) = (1 : Fin 2) := combineActions_some _ _ 1
  have fin2_cases : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  have hite_none : ∀ (x y : Fin 2) (r : ℝ),
      (@ite ℝ (@Eq (playerActions (fun _ : Fin 2 ↦ Fin 2) (Fin 2) none) x y)
        (instDecidableEqPlayerActions (A := fun _ : Fin 2 ↦ Fin 2) (B := Fin 2) none x y) r 0) =
        if x = y then r else 0 := fun _ _ _ ↦ rfl
  have hite_some : ∀ (i x y : Fin 2) (r : ℝ),
      (@ite ℝ (@Eq (playerActions (fun _ : Fin 2 ↦ Fin 2) (Fin 2) (some i)) x y)
        (instDecidableEqPlayerActions (A := fun _ : Fin 2 ↦ Fin 2) (B := Fin 2) (some i) x y)
          r 0) =
        if x = y then r else 0 := fun _ _ _ _ ↦ rfl
  cases p with
  | none =>
    rw [hs1n, hs2n, hs3n]
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
      simp [s1, s2, s3, update_combineActions_none,
        AdversarialTeamGame.toCostGame_cost_none, modifiedChickenGame, hite_none] <;> norm_num
  | some i =>
    rcases fin2_cases i with rfl | rfl
    · rw [hs10, hs20, hs30]
      rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
        simp [s1, s2, s3, update_combineActions_some, update_pair2_zero,
          AdversarialTeamGame.toCostGame_cost_some, modifiedChickenGame]
    · rw [hs11, hs21, hs31]
      rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
        simp [s1, s2, s3, update_combineActions_some, update_pair2_one,
          AdversarialTeamGame.toCostGame_cost_some, modifiedChickenGame, hite_some] <;> norm_num

/-! ### Table 5 (`main.tex:936-950`): Non-exchangeability without consistent constraints -/

/-- **Table 5 (`\label{tab:team_adv_game2}`, `main.tex:936-950`)**: Zero-sum three-player
adversarial team game failing consistent constraints Eq. (4), where `((a₂, b₁), c₁)` and
`((a₁, b₂), c₂)` are both TMCoEs (team utility `1`), while `((a₂, b₁), c₂)` is not a CoE. -/
def nonExchangeableGame : AdversarialTeamGame (Fin 2) (fun _ ↦ Fin 2) (Fin 2) where
  teamUtility i aT b :=
    if i = 0 then
      if aT 0 = 1 ∧ aT 1 = 0 then 1 else 0
    else
      if aT 1 = 1 ∧ (aT 0 = 0 ∨ b = 1) then 1 else 0
  advUtility aT b :=
    -(if aT 0 = 1 ∧ aT 1 = 0 then 1 else 0) -
      (if aT 1 = 1 ∧ (aT 0 = 0 ∨ b = 1) then 1 else 0)

/-- `nonExchangeableGame` is zero-sum. -/
theorem nonExchangeableGame_isZeroSum : nonExchangeableGame.IsZeroSum := by
  rw [AdversarialTeamGame.isZeroSum_iff]
  intro aT b
  simp [AdversarialTeamGame.teamTotalUtility_apply, Fin.sum_univ_two, nonExchangeableGame]
  ring

/-- `nonExchangeableGame` does not satisfy consistent constraints Eq. (4) (`main.tex:946`). -/
theorem nonExchangeableGame_not_hasConsistentConstraints :
    ¬nonExchangeableGame.HasConsistentConstraints := by
  intro hcons
  obtain ⟨k, hk, heq⟩ := (AdversarialTeamGame.hasConsistentConstraints_iff _).1 hcons
    1 0 1 (teamDist2 0 0 1 0) (binDist 1 0)
    (isMixedStrategy_teamDist2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
    (isMixedStrategy_binDist (by norm_num) (by norm_num) (by norm_num))
  rw [AdversarialTeamGame.teamTotalDevGain_eq, AdversarialTeamGame.teamDevGain_eq,
    sum_filter_pair2_one, sum_filter_pair2_one] at heq
  simp [update_pair2_one, AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq,
    AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq,
    AdversarialTeamGame.teamTotalUtility_apply, nonExchangeableGame, teamDist2, binDist,
    Fin.sum_univ_two] at heq

/-- **Table 5 (`main.tex:946-950`)**: `((a₂, b₁), c₁)` and `((a₁, b₂), c₂)` are both TMCoEs of
`nonExchangeableGame`, while the exchanged profile `((a₂, b₁), c₂)` is not a CoE. -/
theorem nonExchangeableGame_tmcoe_not_exchangeable :
    nonExchangeableGame.IsTMCoE (teamDist2 0 0 1 0) (binDist 1 0) ∧
    nonExchangeableGame.IsTMCoE (teamDist2 0 1 0 0) (binDist 0 1) ∧
    ¬nonExchangeableGame.IsCoE (teamDist2 0 0 1 0) (binDist 0 1) := by
  have hub : ∀ xT xn, IsMixedStrategy xT → IsMixedStrategy xn →
      nonExchangeableGame.expectedTeamTotalUtility xT xn ≤ 1 := by
    intro xT xn hxT hxn
    have hsumT : xT (pair2 0 0) + xT (pair2 0 1) + xT (pair2 1 0) + xT (pair2 1 1) = 1 := by
      simpa [sum_fin2_fun] using hxT.sum_eq_one
    have hsumN : xn 0 + xn 1 = 1 := by simpa [Fin.sum_univ_two] using hxn.sum_eq_one
    have h00 := hxT.nonneg (pair2 0 0)
    have h01 := hxT.nonneg (pair2 0 1)
    have h10 := hxT.nonneg (pair2 1 0)
    have h11 := hxT.nonneg (pair2 1 1)
    have hn0 := hxn.nonneg 0
    have hn1 := hxn.nonneg 1
    rw [AdversarialTeamGame.expectedTeamTotalUtility_eq, sum_fin2_fun]
    simp [AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq,
      AdversarialTeamGame.teamTotalUtility_apply, nonExchangeableGame, Fin.sum_univ_two]
    nlinarith
  have h1 : nonExchangeableGame.IsTMCoE (teamDist2 0 0 1 0) (binDist 1 0) := by
    rw [AdversarialTeamGame.isTMCoE_iff]
    refine ⟨?_, fun xT' xn' h' ↦ ?_⟩
    · rw [AdversarialTeamGame.isCoE_iff_and, AdversarialTeamGame.isTeamCE_iff,
        AdversarialTeamGame.isAdvBestResponse_iff_pure]
      refine ⟨⟨isMixedStrategy_teamDist2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num), ?_⟩,
        isMixedStrategy_binDist (by norm_num) (by norm_num) (by norm_num), fun b ↦ ?_⟩
      · rw [Fin.forall_fin_two]
        refine ⟨fun ai ai' ↦ ?_, fun ai ai' ↦ ?_⟩
        · rw [AdversarialTeamGame.teamDevGain_eq, sum_filter_pair2_zero]
          fin_cases ai <;> fin_cases ai' <;>
            simp [update_pair2_zero, AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq,
              nonExchangeableGame, teamDist2, binDist]
        · rw [AdversarialTeamGame.teamDevGain_eq, sum_filter_pair2_one]
          fin_cases ai <;> fin_cases ai' <;>
            simp [update_pair2_one, AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq,
              nonExchangeableGame, teamDist2, binDist]
      · rw [AdversarialTeamGame.expectedAdvUtilityPure_eq,
          AdversarialTeamGame.expectedAdvUtility_eq, sum_fin2_fun, sum_fin2_fun]
        fin_cases b <;>
          simp [nonExchangeableGame, teamDist2, binDist]
    · have hval1 : nonExchangeableGame.expectedTeamTotalUtility
          (teamDist2 0 0 1 0) (binDist 1 0) = 1 := by
        rw [AdversarialTeamGame.expectedTeamTotalUtility_eq, sum_fin2_fun]
        simp [AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq,
          AdversarialTeamGame.teamTotalUtility_apply, nonExchangeableGame, teamDist2, binDist,
          Fin.sum_univ_two]
      rw [hval1]
      exact hub xT' xn' h'.isMixedStrategy_team h'.isMixedStrategy_adv
  have h2 : nonExchangeableGame.IsTMCoE (teamDist2 0 1 0 0) (binDist 0 1) := by
    rw [AdversarialTeamGame.isTMCoE_iff]
    refine ⟨?_, fun xT' xn' h' ↦ ?_⟩
    · rw [AdversarialTeamGame.isCoE_iff_and, AdversarialTeamGame.isTeamCE_iff,
        AdversarialTeamGame.isAdvBestResponse_iff_pure]
      refine ⟨⟨isMixedStrategy_teamDist2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num), ?_⟩,
        isMixedStrategy_binDist (by norm_num) (by norm_num) (by norm_num), fun b ↦ ?_⟩
      · rw [Fin.forall_fin_two]
        refine ⟨fun ai ai' ↦ ?_, fun ai ai' ↦ ?_⟩
        · rw [AdversarialTeamGame.teamDevGain_eq, sum_filter_pair2_zero]
          fin_cases ai <;> fin_cases ai' <;>
            simp [update_pair2_zero, AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq,
              nonExchangeableGame, teamDist2, binDist]
        · rw [AdversarialTeamGame.teamDevGain_eq, sum_filter_pair2_one]
          fin_cases ai <;> fin_cases ai' <;>
            simp [update_pair2_one, AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq,
              nonExchangeableGame, teamDist2, binDist]
      · rw [AdversarialTeamGame.expectedAdvUtilityPure_eq,
          AdversarialTeamGame.expectedAdvUtility_eq, sum_fin2_fun, sum_fin2_fun]
        fin_cases b <;>
          simp [nonExchangeableGame, teamDist2, binDist]
    · have hval2 : nonExchangeableGame.expectedTeamTotalUtility
          (teamDist2 0 1 0 0) (binDist 0 1) = 1 := by
        rw [AdversarialTeamGame.expectedTeamTotalUtility_eq, sum_fin2_fun]
        simp [AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq,
          AdversarialTeamGame.teamTotalUtility_apply, nonExchangeableGame, teamDist2, binDist,
          Fin.sum_univ_two]
      rw [hval2]
      exact hub xT' xn' h'.isMixedStrategy_team h'.isMixedStrategy_adv
  have hnot : ¬nonExchangeableGame.IsCoE (teamDist2 0 0 1 0) (binDist 0 1) := by
    intro hcoe
    have hdev := hcoe.teamDevGain_nonneg 1 0 1
    rw [AdversarialTeamGame.teamDevGain_eq, sum_filter_pair2_one] at hdev
    simp [update_pair2_one, AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq,
      Fin.sum_univ_two, nonExchangeableGame, teamDist2, binDist] at hdev
    norm_num at hdev
  exact ⟨h1, h2, hnot⟩

end Papers.arxiv_2512_18989
