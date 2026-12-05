module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Tian Li, Po-Wen Yang, "Constructing the
   antimagic labelings for double stars union paths on three vertices", arXiv:2503.15296 (v1),
   https://arxiv.org/abs/2503.15296v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ArithmeticAntimagic
public import Papers.arxiv_2503_15296.HighCopiesConstructions
public import Papers.arxiv_2503_15296.LowCopiesConstructions
public import Papers.arxiv_2503_15296.UpperBounds

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Main Theorem, Monotonicity Conjecture, Strict-Inequality Question, and Exact Parameter Table

Combines the double-star upper bounds (`UpperBounds.lean`) with the low-copy and high-copy
antimagic labeling constructions (`LowCopiesConstructions.lean` and
`HighCopiesConstructions.lean`) under standard Lean axioms to prove the main theorem of
Wei-Tian Li and Po-Wen Yang, *Constructing the antimagic labelings for double stars union paths
on three vertices* (`arXiv:2503.15296v1`), together with the $P_3$-union antimagic monotonicity
conjecture on double stars, the Hartsfield–Ringel tree check on double stars, a constructive
negative-gap answer to Chaves et al.'s strict-inequality question, and the complete classification
of exact and strict-improvement parameter regimes.

## Main declarations

- **Exact double-star $P_3$-union characterization**:
  `isAntimagic_doubleStar_unionThreePaths_of_le_formula`,
  `isAntimagic_doubleStar_unionThreePaths_iff`, `isAntimagic_doubleStar_unionThreePaths_iff_symm`.
- **Main theorem for $\tau(S_{a,b})$**: `tau_doubleStar`, `tau_doubleStar_of_le_two`,
  `tau_doubleStar_of_two_le_le_six`, `tau_doubleStar_of_eq_seven_le`,
  `tau_doubleStar_of_eq_seven_ge_or_eight_le`, `tau_doubleStar_symm`.
- **$P_3$-monotonicity and Hartsfield–Ringel tree checks**:
  `isThreePathAntimagicMonotone_doubleStar`, `isAntimagic_doubleStar_symm`,
  `doubleStar_satisfies_hartsfieldRingel_tree`.
- **Strict-inequality question ($\tau(G) < \beta(G)$)**: `ChavezQuestionTwo`,
  `chavezQuestionTwo_def`, `chavezQuestionTwo_iff`, `tau_doubleStar_lt_beta_of_le_two`,
  `chavezQuestionTwo_witness_tau`, `chavezQuestionTwo_witness_beta`, `chavezQuestionTwo_answer`.
- **Parameter table characterizations and concrete regime checks**:
  `tau_doubleStar_eq_tauZero_of_le_fifteen`, `tau_doubleStar_eq_beta_iff`,
  `tau_doubleStar_lt_beta_iff`, `tau_doubleStar_lt_beta_iff_branches`,
  `tau_doubleStar_one_one`, `beta_doubleStar_one_one`,
  `tau_doubleStar_one_eleven`, `beta_doubleStar_one_eleven`,
  `tau_doubleStar_one_twelve`, `beta_doubleStar_one_twelve`,
  `tau_doubleStar_three_twelve`, `beta_doubleStar_three_twelve`,
  `tau_doubleStar_seven_twentyOne`, `beta_doubleStar_seven_twentyOne`,
  `tau_doubleStar_seven_twentyTwo`, `beta_doubleStar_seven_twentyTwo`.

## Source correspondence

Corresponds to `main.tex`, Section 1:
- Conjecture 2 (`\label{conj2}`, `lines 112–114`): `isAntimagic_doubleStar_symm`,
  `doubleStar_satisfies_hartsfieldRingel_tree`.
- Conjecture 3 (`\label{conjecture}`, `lines 141–143, 160`):
  `isThreePathAntimagicMonotone_doubleStar`.
- Question 4 (Question 2 of Chaves et al., `lines 154–156, 171–172`):
  `ChavezQuestionTwo`, `tau_doubleStar_lt_beta_of_le_two`, `chavezQuestionTwo_witness_tau`,
  `chavezQuestionTwo_witness_beta`, `chavezQuestionTwo_answer`.
- Theorem 2 (`\label{main}`, `lines 175–197`): `tau_doubleStar`, `tau_doubleStar_of_le_two`,
  `tau_doubleStar_of_two_le_le_six`, `tau_doubleStar_of_eq_seven_le`,
  `tau_doubleStar_of_eq_seven_ge_or_eight_le`, `tau_doubleStar_symm`.
- Table 1 (`\label{tab:upb}`, `lines 199–280`): `tau_doubleStar_eq_tauZero_of_le_fifteen`,
  `tau_doubleStar_eq_beta_iff`, `tau_doubleStar_lt_beta_iff`,
  `tau_doubleStar_lt_beta_iff_branches`, and the representative cell spot checks across all
  branches.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_15296

/-! ### 1. Exact Antimagicness Characterization for $S_{a,b} + c P_3$ -/

/-- **Combined constructive characterization for $S_{a,b} + c P_3$ ($1 \le a \le b$)**:
if `(c : ℤ) ≤ doubleStarTauFormula a b`, then `unionThreePaths (SimpleGraph.doubleStar a b) c`
is antimagic. -/
theorem isAntimagic_doubleStar_unionThreePaths_of_le_formula {a b c : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hc : (c : ℤ) ≤ doubleStarTauFormula a b) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic := by
  by_cases hc_lin : c ≤ 2 * (a + b + 1) + 1
  · have htau0 : (c : ℤ) ≤ tauZero (a + b + 1) := by
      rw [doubleStarTauFormula_def] at hc
      dsimp only at hc
      split_ifs at hc <;> exact le_of_le_min_left hc
    exact isAntimagic_doubleStar_unionThreePaths_of_le_two_mul_add_one ha hab hc_lin htau0
  · exact isAntimagic_doubleStar_unionThreePaths_of_two_mul_add_two_le ha hab (by omega) hc

/-- **Exact antimagicness equivalence for $S_{a,b} + c P_3$ ($1 \le a \le b$)**:
`unionThreePaths (SimpleGraph.doubleStar a b) c` is antimagic if and only if
`(c : ℤ) ≤ doubleStarTauFormula a b`. -/
theorem isAntimagic_doubleStar_unionThreePaths_iff {a b c : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic ↔
      (c : ℤ) ≤ doubleStarTauFormula a b :=
  ⟨c_le_doubleStarTauFormula_of_isAntimagic ha hab,
    isAntimagic_doubleStar_unionThreePaths_of_le_formula ha hab⟩

/-! ### 2. Main Theorem for $\tau(S_{a,b})$ and Arbitrary-Order Symmetry -/

/-- **Main double-star theorem**: for every double star `SimpleGraph.doubleStar a b` with
`1 ≤ a` and `a ≤ b`, `tau (SimpleGraph.doubleStar a b)` equals `doubleStarTauFormula a b`. -/
theorem tau_doubleStar {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    tau (SimpleGraph.doubleStar a b) = (doubleStarTauFormula a b : WithBot ℤ) := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (nonneg_doubleStarTauFormula ha (ha.trans hab))
  rw [hk, tau_eq_coe_iff]
  refine ⟨fun c hc ↦ (isAntimagic_doubleStar_unionThreePaths_iff ha hab).mpr (by omega),
    fun hk1 ↦ ?_⟩
  have hle := (isAntimagic_doubleStar_unionThreePaths_iff ha hab).mp hk1
  omega

/-- First piecewise branch of the main double-star formula (`1 ≤ a ≤ 2`, `a ≤ b`). -/
theorem tau_doubleStar_of_le_two {a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hab : a ≤ b) :
    tau (SimpleGraph.doubleStar a b) =
      (min (tauZero (a + b + 1)) (tauLinear (a + b + 1) 1) : WithBot ℤ) := by
  rw [tau_doubleStar ha1 hab, doubleStarTauFormula_of_le_two ha2, WithBot.coe_min]

/-- Second piecewise branch of the main double-star formula (`2 ≤ a ≤ 6`, `a ≤ b`). -/
theorem tau_doubleStar_of_two_le_le_six {a b : ℕ} (ha2 : 2 ≤ a) (ha6 : a ≤ 6) (hab : a ≤ b) :
    tau (SimpleGraph.doubleStar a b) =
      (min (tauZero (a + b + 1)) (tauLinear (a + b + 1) (a - 1)) : WithBot ℤ) := by
  rw [tau_doubleStar (by omega) hab, doubleStarTauFormula_of_two_le_le_six ha2 ha6,
    WithBot.coe_min]

/-- Third piecewise branch of the main double-star formula (`a = 7`, `7 ≤ b ≤ 21`). -/
theorem tau_doubleStar_of_eq_seven_le {b : ℕ} (hb : 7 ≤ b) (hb21 : b ≤ 21) :
    tau (SimpleGraph.doubleStar 7 b) =
      (min (tauZero (7 + b + 1)) (tauLinear (7 + b + 1) 5) : WithBot ℤ) := by
  rw [tau_doubleStar (by omega) hb, doubleStarTauFormula_of_eq_seven_le hb21, WithBot.coe_min]

/-- Fourth piecewise branch of the main double-star formula (`a ≤ b`, and either
`a = 7 ∧ 22 ≤ b` or `8 ≤ a`). -/
theorem tau_doubleStar_of_eq_seven_ge_or_eight_le {a b : ℕ} (hab : a ≤ b)
    (h : (a = 7 ∧ 22 ≤ b) ∨ 8 ≤ a) :
    tau (SimpleGraph.doubleStar a b) =
      (min (tauZero (a + b + 1)) (tauLinear (a + b + 1) 6) : WithBot ℤ) := by
  rcases h with ⟨rfl, hb22⟩ | ha8
  · rw [tau_doubleStar (by omega) hab, doubleStarTauFormula_of_eq_seven_ge hb22, WithBot.coe_min]
  · rw [tau_doubleStar (by omega) hab, doubleStarTauFormula_of_eight_le ha8, WithBot.coe_min]

/-- **Arbitrary-order antimagicness equivalence for $S_{a,b} + c P_3$**: for all `1 ≤ a` and
`1 ≤ b` (without assuming `a ≤ b`), `unionThreePaths (SimpleGraph.doubleStar a b) c` is antimagic
if and only if `(c : ℤ) ≤ doubleStarTauFormula (min a b) (max a b)`. -/
theorem isAntimagic_doubleStar_unionThreePaths_iff_symm {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic ↔
      (c : ℤ) ≤ doubleStarTauFormula (min a b) (max a b) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
    exact isAntimagic_doubleStar_unionThreePaths_iff ha hab
  · rw [min_eq_right hba, max_eq_left hba,
      (unionThreePathsCongr (SimpleGraph.doubleStarCommIso a b) c).isAntimagic_iff]
    exact isAntimagic_doubleStar_unionThreePaths_iff hb hba

/-- **Arbitrary-order main formula for $\tau(S_{a,b})$**: for all `1 ≤ a` and `1 ≤ b`,
`tau (SimpleGraph.doubleStar a b)` equals `doubleStarTauFormula (min a b) (max a b)`. -/
theorem tau_doubleStar_symm {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    tau (SimpleGraph.doubleStar a b) =
      (doubleStarTauFormula (min a b) (max a b) : WithBot ℤ) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
    exact tau_doubleStar ha hab
  · rw [min_eq_right hba, max_eq_left hba, tau_eq_of_iso (SimpleGraph.doubleStarCommIso a b)]
    exact tau_doubleStar hb hba

/-! ### 3. $P_3$-Monotonicity and Hartsfield–Ringel Tree Checks on Double Stars -/

/-- Every double star `SimpleGraph.doubleStar a b` with `1 ≤ a` and `1 ≤ b` satisfies
`IsThreePathAntimagicMonotone`, confirming the Chaves et al. $P_3$-union monotonicity property on
all double stars. -/
theorem isThreePathAntimagicMonotone_doubleStar {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsThreePathAntimagicMonotone (SimpleGraph.doubleStar a b) := by
  rw [isThreePathAntimagicMonotone_iff]
  intro c
  rw [isAntimagic_doubleStar_unionThreePaths_iff_symm ha hb, tau_doubleStar_symm ha hb,
    WithBot.coe_le_coe]

/-- Every double star `SimpleGraph.doubleStar a b` with `1 ≤ a` and `1 ≤ b` is antimagic
without order assumptions on `a` and `b`. -/
theorem isAntimagic_doubleStar_symm {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (SimpleGraph.doubleStar a b).IsAntimagic := by
  rcases le_total a b with hab | hba
  · exact isAntimagic_doubleStar ha hab
  · exact (SimpleGraph.doubleStarCommIso a b).isAntimagic_iff.mpr (isAntimagic_doubleStar hb hba)

/-- Verification of the Hartsfield–Ringel tree property on every double star
`SimpleGraph.doubleStar a b` with `1 ≤ a` and `1 ≤ b`: every such graph is a finite tree not
isomorphic to `SimpleGraph.pathGraph 2` and is antimagic. -/
theorem doubleStar_satisfies_hartsfieldRingel_tree {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (SimpleGraph.doubleStar a b).IsTree ∧
      IsEmpty (SimpleGraph.doubleStar a b ≃g SimpleGraph.pathGraph 2) ∧
      (SimpleGraph.doubleStar a b).IsAntimagic :=
  ⟨SimpleGraph.isTree_doubleStar a b, isEmpty_doubleStar_iso_pathGraph_two ha,
    isAntimagic_doubleStar_symm ha hb⟩

/-! ### 4. Chaves et al. Strict-Inequality Question ($\tau(G) < \beta(G)$) -/

/-- The **Chaves–Le–Lin–Liu–Shurman strict-inequality question**: does there exist a finite graph
`G` without isolated vertices or `SimpleGraph.pathGraph 2` connected components such that
`0 ≤ beta G` and `tau G < (beta G : WithBot ℤ)`? -/
def ChavezQuestionTwo : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    (∀ v : V, ∃ w : V, G.Adj v w) ∧
    (∀ K : G.ConnectedComponent, IsEmpty (G.induce K.supp ≃g SimpleGraph.pathGraph 2)) ∧
    0 ≤ beta G ∧ tau G < (beta G : WithBot ℤ)

/-- Definitional unfolding of `ChavezQuestionTwo`. -/
theorem chavezQuestionTwo_def :
    ChavezQuestionTwo =
      (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        (∀ v : V, ∃ w : V, G.Adj v w) ∧
        (∀ K : G.ConnectedComponent, IsEmpty (G.induce K.supp ≃g SimpleGraph.pathGraph 2)) ∧
        0 ≤ beta G ∧ tau G < (beta G : WithBot ℤ)) := by rfl

/-- Characterization of `ChavezQuestionTwo`. -/
@[simp, grind =]
theorem chavezQuestionTwo_iff :
    ChavezQuestionTwo ↔
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        (∀ v : V, ∃ w : V, G.Adj v w) ∧
        (∀ K : G.ConnectedComponent, IsEmpty (G.induce K.supp ≃g SimpleGraph.pathGraph 2)) ∧
        0 ≤ beta G ∧ tau G < (beta G : WithBot ℤ) := by rfl

/-- Strict separation `tau < beta` for double stars `SimpleGraph.doubleStar a b` with
`1 ≤ a ≤ 2`, `a ≤ b`, and `16 ≤ a + b + 1`. -/
theorem tau_doubleStar_lt_beta_of_le_two {a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2)
    (hab : a ≤ b) (hm : 16 ≤ a + b + 1) :
    tau (SimpleGraph.doubleStar a b) < (beta (SimpleGraph.doubleStar a b) : WithBot ℤ) := by
  rw [tau_doubleStar ha1 hab, WithBot.coe_lt_coe]
  exact doubleStarTauFormula_lt_beta_of_le_two ha1 ha2 hab hm

/-- Exact $\tau$ value for the smallest strict-inequality witness $S_{1,14}$:
`tau (SimpleGraph.doubleStar 1 14) = 33`. -/
theorem chavezQuestionTwo_witness_tau :
    tau (SimpleGraph.doubleStar 1 14) = ((33 : ℤ) : WithBot ℤ) := by
  rw [tau_doubleStar_of_le_two (by decide) (by decide) (by decide),
    show (1 + 14 + 1 : ℕ) = 16 from rfl, tauZero_sixteen, tauLinear_def, ← WithBot.coe_min,
    min_eq_right (by norm_num)]
  norm_num

/-- Exact $\beta$ value for the smallest strict-inequality witness $S_{1,14}$:
`beta (SimpleGraph.doubleStar 1 14) = 34`. -/
theorem chavezQuestionTwo_witness_beta :
    beta (SimpleGraph.doubleStar 1 14) = 34 := by
  rw [beta_doubleStar_of_le_twentyFive (by decide) (by decide) (by decide),
    show (1 + 14 + 1 : ℕ) = 16 from rfl, tauZero_sixteen]

/-- Affirmative resolution of `ChavezQuestionTwo` using `SimpleGraph.doubleStar 1 14`, which has
no isolated vertices, no `SimpleGraph.pathGraph 2` components, `beta = 34 ≥ 0`, and
`tau = 33 < 34`. -/
theorem chavezQuestionTwo_answer : ChavezQuestionTwo := by
  refine ⟨Option (Fin 1) ⊕ Option (Fin 14), inferInstance, SimpleGraph.doubleStar 1 14,
    doubleStar_no_isolated 1 14, isEmpty_doubleStar_component_iso_pathGraph_two (by decide), ?_,
    ?_⟩
  · rw [chavezQuestionTwo_witness_beta]
    norm_num
  · rw [chavezQuestionTwo_witness_tau, chavezQuestionTwo_witness_beta, WithBot.coe_lt_coe]
    norm_num

/-! ### 5. Exact Parameter Table and Strict-Improvement Classifications -/

private lemma tauZero_le_tauLinear_of_bound {m r bound : ℕ} (hm : m ≤ bound)
    (hbound : (1 + (14143 : ℝ) / 10000) * ((bound : ℝ) - 3 / 2) <
      2 * (bound : ℝ) + (r : ℝ) + 2) :
    tauZero m ≤ tauLinear m r := by
  rw [tauZero_def, tauLinear_def]
  suffices hfl : ⌊(1 + Real.sqrt 2) * ((m : ℝ) - 3 / 2)⌋ ≤ 2 * (m : ℤ) + (r : ℤ) + 1 by omega
  rw [Int.floor_le_iff]
  by_cases hm2 : 2 ≤ m
  · have hsqrt : Real.sqrt 2 < (14143 : ℝ) / 10000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hm_r : (m : ℝ) ≤ (bound : ℝ) := by exact_mod_cast hm
    have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have h1 : (1 + Real.sqrt 2) * ((m : ℝ) - 3 / 2) <
        (1 + (14143 : ℝ) / 10000) * ((m : ℝ) - 3 / 2) :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
    have hdiff : (1 + (14143 : ℝ) / 10000 - 2) * ((m : ℝ) - (bound : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith)
    push_cast
    linarith
  · have hm1 : m ≤ 1 := by omega
    have hm_r : (m : ℝ) ≤ 1 := by exact_mod_cast hm1
    have hneg : (1 + Real.sqrt 2) * ((m : ℝ) - 3 / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast
    linarith

private lemma tauLinear_lt_tauZero_of_bound {m r bound : ℕ} (hb1 : 1 ≤ bound)
    (hm : bound + 1 ≤ m)
    (hbound : 2 * ((bound : ℝ) + 1) + (r : ℝ) + 2 ≤
      (1 + (41 : ℝ) / 29) * (((bound : ℝ) + 1) - 3 / 2)) :
    tauLinear m r < tauZero m := by
  rw [tauLinear_def, tauZero_def]
  suffices hfl : 2 * (m : ℤ) + (r : ℤ) + 2 ≤ ⌊(1 + Real.sqrt 2) * ((m : ℝ) - 3 / 2)⌋ by omega
  rw [Int.le_floor]
  have hsqrt : (41 : ℝ) / 29 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hb1_r : (1 : ℝ) ≤ (bound : ℝ) := by exact_mod_cast hb1
  have hm_r : (bound : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) - 3 / 2 := by linarith
  have h1 : (1 + (41 : ℝ) / 29) * ((m : ℝ) - 3 / 2) <
      (1 + Real.sqrt 2) * ((m : ℝ) - 3 / 2) :=
    mul_lt_mul_of_pos_right (by linarith) hm_pos
  have hdiff : 0 ≤ (1 + (41 : ℝ) / 29 - 2) * ((m : ℝ) - ((bound : ℝ) + 1)) :=
    mul_nonneg (by norm_num) (by linarith)
  push_cast
  linarith

/-- Whenever `a + b + 1 ≤ 15` (with `1 ≤ a ≤ b`), `tau (SimpleGraph.doubleStar a b)` equals the
quadratic upper bound `tauZero (a + b + 1)`. -/
theorem tau_doubleStar_eq_tauZero_of_le_fifteen {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hm : a + b + 1 ≤ 15) :
    tau (SimpleGraph.doubleStar a b) = (tauZero (a + b + 1) : WithBot ℤ) := by
  have h1 : tauZero (a + b + 1) ≤ tauLinear (a + b + 1) 1 :=
    tauZero_le_tauLinear_of_bound hm (by norm_num)
  have hlin : ∀ {i : ℕ}, 1 ≤ i → tauZero (a + b + 1) ≤ tauLinear (a + b + 1) i := by
    intro i hi
    refine le_trans h1 ?_
    rw [tauLinear_def, tauLinear_def]
    omega
  rw [tau_doubleStar ha hab, doubleStarTauFormula_def]
  dsimp only
  split_ifs with h2 h6 _
  · rw [min_eq_left (hlin le_rfl)]
  · rw [min_eq_left (hlin (by omega))]
  · rw [min_eq_left (hlin (by norm_num))]
  · rw [min_eq_left (hlin (by norm_num))]

/-- **Exact characterization of $\tau(S_{a,b}) = \beta(S_{a,b})$**: for `1 ≤ a ≤ b`, equality
holds if and only if `(a, b)` avoids all strict-improvement regimes of the parameter table. -/
theorem tau_doubleStar_eq_beta_iff {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    tau (SimpleGraph.doubleStar a b) = (beta (SimpleGraph.doubleStar a b) : WithBot ℤ) ↔
      a + b + 1 ≤ 15 ∨ (3 ≤ a ∧ a + b + 1 ≤ 18) ∨ (4 ≤ a ∧ a + b + 1 ≤ 20) ∨
        (5 ≤ a ∧ a + b + 1 ≤ 23) ∨ (6 ≤ a ∧ a + b + 1 ≤ 25) ∨
        (a = 7 ∧ 22 ≤ b) ∨ 8 ≤ a := by
  have hb : 1 ≤ b := ha.trans hab
  rw [tau_doubleStar ha hab, WithBot.coe_inj]
  by_cases hm25 : a + b + 1 ≤ 25
  · rw [beta_doubleStar_of_le_twentyFive ha hb hm25]
    by_cases ha2 : a ≤ 2
    · rw [doubleStarTauFormula_of_le_two ha2, min_eq_left_iff]
      constructor
      · intro hle
        left
        by_contra hm16
        have hlt := tauLinear_lt_tauZero_of_bound (m := a + b + 1) (r := 1) (bound := 15)
          (by decide) (by omega) (by norm_num)
        omega
      · intro hrhs
        have hm15 : a + b + 1 ≤ 15 := by omega
        exact tauZero_le_tauLinear_of_bound hm15 (by norm_num)
    · by_cases ha6 : a ≤ 6
      · rw [doubleStarTauFormula_of_two_le_le_six (by omega) ha6, min_eq_left_iff]
        interval_cases a
        · rw [show (3 - 1 : ℕ) = 2 from rfl]
          constructor
          · intro hle
            right; left
            refine ⟨by omega, ?_⟩
            by_contra hm19
            have hlt := tauLinear_lt_tauZero_of_bound (m := 3 + b + 1) (r := 2) (bound := 18)
              (by decide) (by omega) (by norm_num)
            omega
          · intro hrhs
            have hm18 : 3 + b + 1 ≤ 18 := by omega
            exact tauZero_le_tauLinear_of_bound hm18 (by norm_num)
        · rw [show (4 - 1 : ℕ) = 3 from rfl]
          constructor
          · intro hle
            right; right; left
            refine ⟨by omega, ?_⟩
            by_contra hm21
            have hlt := tauLinear_lt_tauZero_of_bound (m := 4 + b + 1) (r := 3) (bound := 20)
              (by decide) (by omega) (by norm_num)
            omega
          · intro hrhs
            have hm20 : 4 + b + 1 ≤ 20 := by omega
            exact tauZero_le_tauLinear_of_bound hm20 (by norm_num)
        · rw [show (5 - 1 : ℕ) = 4 from rfl]
          constructor
          · intro hle
            right; right; right; left
            refine ⟨by omega, ?_⟩
            by_contra hm24
            have hlt := tauLinear_lt_tauZero_of_bound (m := 5 + b + 1) (r := 4) (bound := 23)
              (by decide) (by omega) (by norm_num)
            omega
          · intro hrhs
            have hm23 : 5 + b + 1 ≤ 23 := by omega
            exact tauZero_le_tauLinear_of_bound hm23 (by norm_num)
        · rw [show (6 - 1 : ℕ) = 5 from rfl]
          constructor
          · intro _
            right; right; right; right; left
            exact ⟨le_rfl, hm25⟩
          · intro _
            exact tauZero_le_tauLinear_of_bound hm25 (by norm_num)
      · by_cases ha7 : a = 7
        · subst ha7
          have hb21 : b ≤ 21 := by omega
          rw [doubleStarTauFormula_of_eq_seven_le hb21,
            min_eq_left (tauZero_le_tauLinear_five hm25)]
          exact iff_of_true rfl (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by omega, hm25⟩)
        · have ha8 : 8 ≤ a := by omega
          have h6 : tauZero (a + b + 1) ≤ tauLinear (a + b + 1) 6 := by
            have h5 := tauZero_le_tauLinear_five hm25
            rw [tauLinear_def] at h5 ⊢
            omega
          rw [doubleStarTauFormula_of_eight_le ha8, min_eq_left h6]
          exact iff_of_true rfl (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ha8)
  · have hm26 : 26 ≤ a + b + 1 := by omega
    rw [beta_doubleStar_of_ge_twentySix ha hb hm26]
    have h6_tau : tauLinear (a + b + 1) 6 ≤ tauZero (a + b + 1) := tauLinear_six_le_tauZero hm26
    have h6_val : tauLinear (a + b + 1) 6 = 2 * ((a : ℤ) + (b : ℤ) + 1) + 6 := by
      rw [tauLinear_def]
      push_cast
      ring
    by_cases ha2 : a ≤ 2
    · rw [doubleStarTauFormula_of_le_two ha2]
      have h16 : tauLinear (a + b + 1) 1 < tauLinear (a + b + 1) 6 := by
        rw [tauLinear_def, tauLinear_def]
        omega
      rw [min_eq_right (le_trans h16.le h6_tau), tauLinear_def]
      constructor <;> intro h <;> omega
    · by_cases ha6 : a ≤ 6
      · rw [doubleStarTauFormula_of_two_le_le_six (by omega) ha6]
        have ha6' : tauLinear (a + b + 1) (a - 1) < tauLinear (a + b + 1) 6 := by
          rw [tauLinear_def, tauLinear_def]
          omega
        rw [min_eq_right (le_trans ha6'.le h6_tau), tauLinear_def]
        constructor <;> intro h <;> omega
      · by_cases h7 : a = 7 ∧ b ≤ 21
        · rcases h7 with ⟨rfl, hb21⟩
          rw [doubleStarTauFormula_of_eq_seven_le hb21]
          have h56 : tauLinear (7 + b + 1) 5 < tauLinear (7 + b + 1) 6 := by
            rw [tauLinear_def, tauLinear_def]
            omega
          rw [min_eq_right (le_trans h56.le h6_tau), tauLinear_def]
          constructor <;> intro h <;> omega
        · have hge : (a = 7 ∧ 22 ≤ b) ∨ 8 ≤ a := by omega
          have heq : doubleStarTauFormula a b =
              min (tauZero (a + b + 1)) (tauLinear (a + b + 1) 6) := by
            rcases hge with ⟨rfl, hb22⟩ | ha8
            · exact doubleStarTauFormula_of_eq_seven_ge hb22
            · exact doubleStarTauFormula_of_eight_le ha8
          rw [heq, min_eq_right h6_tau, h6_val]
          exact iff_of_true rfl (by tauto)

/-- **Strict-improvement characterization (`tau < beta`)**: for `1 ≤ a ≤ b`,
`tau (SimpleGraph.doubleStar a b) < (beta (SimpleGraph.doubleStar a b) : WithBot ℤ)` holds if and
only if `(a, b)` fails the equality condition in `tau_doubleStar_eq_beta_iff`. -/
theorem tau_doubleStar_lt_beta_iff {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    tau (SimpleGraph.doubleStar a b) < (beta (SimpleGraph.doubleStar a b) : WithBot ℤ) ↔
      ¬ (a + b + 1 ≤ 15 ∨ (3 ≤ a ∧ a + b + 1 ≤ 18) ∨ (4 ≤ a ∧ a + b + 1 ≤ 20) ∨
        (5 ≤ a ∧ a + b + 1 ≤ 23) ∨ (6 ≤ a ∧ a + b + 1 ≤ 25) ∨
        (a = 7 ∧ 22 ≤ b) ∨ 8 ≤ a) := by
  have hle : tau (SimpleGraph.doubleStar a b) ≤
      (beta (SimpleGraph.doubleStar a b) : WithBot ℤ) :=
    tau_le_beta (SimpleGraph.doubleStar a b) (doubleStar_no_isolated a b)
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq, tau_doubleStar_eq_beta_iff ha hab]

/-- **Explicit branch classification of strict-improvement pairs (`tau < beta`)**: for
`1 ≤ a ≤ b`, `tau (SimpleGraph.doubleStar a b) < (beta (SimpleGraph.doubleStar a b) : WithBot ℤ)`
holds if and only if `(a, b)` lies in one of the six strict-improvement regions of the double-star
parameter table. -/
theorem tau_doubleStar_lt_beta_iff_branches {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    tau (SimpleGraph.doubleStar a b) < (beta (SimpleGraph.doubleStar a b) : WithBot ℤ) ↔
      (a ≤ 2 ∧ 16 ≤ a + b + 1) ∨
      (a = 3 ∧ 19 ≤ 3 + b + 1) ∨
      (a = 4 ∧ 21 ≤ 4 + b + 1) ∨
      (a = 5 ∧ 24 ≤ 5 + b + 1) ∨
      (a = 6 ∧ 26 ≤ 6 + b + 1) ∨
      (a = 7 ∧ 18 ≤ b ∧ b ≤ 21) := by
  rw [tau_doubleStar_lt_beta_iff ha hab]
  omega

/-- Spot check at `(1, 1)` ($m = 3$, quadratic regime):
`tau (SimpleGraph.doubleStar 1 1) = 2`. -/
theorem tau_doubleStar_one_one :
    tau (SimpleGraph.doubleStar 1 1) = ((2 : ℤ) : WithBot ℤ) := by
  rw [tau_doubleStar_eq_tauZero_of_le_fifteen (by decide) (by decide) (by decide),
    show (1 + 1 + 1 : ℕ) = 3 from rfl, tauZero_three]

/-- Spot check at `(1, 1)`: `beta (SimpleGraph.doubleStar 1 1) = 2`. -/
theorem beta_doubleStar_one_one : beta (SimpleGraph.doubleStar 1 1) = 2 := by
  rw [beta_doubleStar_of_le_twentyFive (by decide) (by decide) (by decide),
    show (1 + 1 + 1 : ℕ) = 3 from rfl, tauZero_three]

/-- Spot check at `(1, 11)` ($m = 13$, top quadratic-only row):
`tau (SimpleGraph.doubleStar 1 11) = 26`. -/
theorem tau_doubleStar_one_eleven :
    tau (SimpleGraph.doubleStar 1 11) = ((26 : ℤ) : WithBot ℤ) := by
  rw [tau_doubleStar_eq_tauZero_of_le_fifteen (by decide) (by decide) (by decide),
    show (1 + 11 + 1 : ℕ) = 13 from rfl, tauZero_thirteen]

/-- Spot check at `(1, 11)`: `beta (SimpleGraph.doubleStar 1 11) = 26`. -/
theorem beta_doubleStar_one_eleven : beta (SimpleGraph.doubleStar 1 11) = 26 := by
  rw [beta_doubleStar_of_le_twentyFive (by decide) (by decide) (by decide),
    show (1 + 11 + 1 : ℕ) = 13 from rfl, tauZero_thirteen]

/-- Spot check at `(1, 12)` ($m = 14$, first coincidence `tauZero 14 = tauLinear 14 1 = 29`):
`tau (SimpleGraph.doubleStar 1 12) = 29`. -/
theorem tau_doubleStar_one_twelve :
    tau (SimpleGraph.doubleStar 1 12) = ((29 : ℤ) : WithBot ℤ) := by
  rw [tau_doubleStar_eq_tauZero_of_le_fifteen (by decide) (by decide) (by decide),
    show (1 + 12 + 1 : ℕ) = 14 from rfl, tauZero_fourteen]

/-- Spot check at `(1, 12)`: `beta (SimpleGraph.doubleStar 1 12) = 29`. -/
theorem beta_doubleStar_one_twelve : beta (SimpleGraph.doubleStar 1 12) = 29 := by
  rw [beta_doubleStar_of_le_twentyFive (by decide) (by decide) (by decide),
    show (1 + 12 + 1 : ℕ) = 14 from rfl, tauZero_fourteen]

/-- Spot check at `(3, 12)` ($m = 16$, coincidence `tauZero 16 = tauLinear 16 2 = 34`):
`tau (SimpleGraph.doubleStar 3 12) = 34`. -/
theorem tau_doubleStar_three_twelve :
    tau (SimpleGraph.doubleStar 3 12) = ((34 : ℤ) : WithBot ℤ) := by
  rw [tau_doubleStar_of_two_le_le_six (by decide) (by decide) (by decide),
    show (3 + 12 + 1 : ℕ) = 16 from rfl, show (3 - 1 : ℕ) = 2 from rfl, tauZero_sixteen,
    tauLinear_def, ← WithBot.coe_min, min_eq_left (by norm_num)]

/-- Spot check at `(3, 12)`: `beta (SimpleGraph.doubleStar 3 12) = 34`. -/
theorem beta_doubleStar_three_twelve : beta (SimpleGraph.doubleStar 3 12) = 34 := by
  rw [beta_doubleStar_of_le_twentyFive (by decide) (by decide) (by decide),
    show (3 + 12 + 1 : ℕ) = 16 from rfl, tauZero_sixteen]

/-- Spot check at `(7, 21)` ($m = 29$, strict-improvement boundary cell for `a = 7`):
`tau (SimpleGraph.doubleStar 7 21) = 63`. -/
theorem tau_doubleStar_seven_twentyOne :
    tau (SimpleGraph.doubleStar 7 21) = ((63 : ℤ) : WithBot ℤ) := by
  have hm29 : (7 + 21 + 1 : ℕ) = 29 := rfl
  have h56 : tauLinear 29 5 ≤ tauLinear 29 6 := by
    rw [tauLinear_def, tauLinear_def]
    omega
  have h50 : tauLinear 29 5 ≤ tauZero 29 := le_trans h56 (tauLinear_six_le_tauZero (by decide))
  rw [tau_doubleStar_of_eq_seven_le (by decide) (by decide), hm29, ← WithBot.coe_min,
    min_eq_right h50, tauLinear_def]
  norm_num

/-- Spot check at `(7, 21)`: `beta (SimpleGraph.doubleStar 7 21) = 64`. -/
theorem beta_doubleStar_seven_twentyOne : beta (SimpleGraph.doubleStar 7 21) = 64 := by
  rw [beta_doubleStar_of_ge_twentySix (by decide) (by decide) (by decide)]
  norm_num

/-- Spot check at `(7, 22)` ($m = 30$, first `a = 7` equality cell in the linear regime):
`tau (SimpleGraph.doubleStar 7 22) = 66`. -/
theorem tau_doubleStar_seven_twentyTwo :
    tau (SimpleGraph.doubleStar 7 22) = ((66 : ℤ) : WithBot ℤ) := by
  have hm30 : (7 + 22 + 1 : ℕ) = 30 := rfl
  rw [tau_doubleStar_of_eq_seven_ge_or_eight_le (by decide) (Or.inl ⟨rfl, by decide⟩), hm30,
    ← WithBot.coe_min, min_eq_right (tauLinear_six_le_tauZero (by decide)), tauLinear_def]
  norm_num

/-- Spot check at `(7, 22)`: `beta (SimpleGraph.doubleStar 7 22) = 66`. -/
theorem beta_doubleStar_seven_twentyTwo : beta (SimpleGraph.doubleStar 7 22) = 66 := by
  rw [beta_doubleStar_of_ge_twentySix (by decide) (by decide) (by decide)]
  norm_num

end Papers.arxiv_2503_15296

end
