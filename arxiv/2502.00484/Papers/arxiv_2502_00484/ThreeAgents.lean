module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Gourvès, Michael Lampis, Nikolaos
   Melissinos, Aris Pagourtzis, "Satisfactory Budget Division", arXiv:2502.00484,
   https://arxiv.org/abs/2502.00484. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00484.Defs
public import Papers.arxiv_2502_00484.GuaranteedFraction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3.1 & Appendix 7.2: Satisfying Three Agents When `τ = m / 2` (Theorem 3)

This module formalizes Observation 6 and the full constructive 7-region column-reshuffling proof of
Theorem 3 from Section 3.1 (`techreport.tex:704-738`) and Appendix 7.2
(`\label{sec:proof:lem:pair}`, `techreport.tex:1496-1766`, Figures 1 and 2) of Gourvès, Lampis,
Melissinos, and Pagourtzis (`arXiv:2502.00484`):

* **Observation 6** (`techreport.tex:1517-1521`): `even_projects_of_odd_projects_half` — when
  `τ = m / 2`, satisfying at least `ρ · n` agents for all `(n, 2k + 1)` instances transfers to all
  `(n, 2k + 2)` instances by dropping one project and assigning it budget `0`.
* **Polymorphic 7-region coloring & Figure 2 pairing** (`techreport.tex:1539-1765`): `ColRegion`,
  `classifyTriple`, `pairRemaining`, `cyclicColorAssignments`, `cyclicThreeCandidates`,
  `solveThreeOdd`, and `solveThreeOdd_spec` — verified over any linearly ordered commutative ring
  so the exact same computable procedure yields both the real existence theorem here (`K = ℝ`) and
  the certified multi-tape Turing-machine polynomial-time solver (`K = ℚ`) in
  `PolyTimeAlgorithms.lean`.
* **Theorem 3 (existence)** (`\label{thm3}`, `techreport.tex:704-714, 1496-1766`):
  `allAgentsSat_half_three_agents` — when `τ = m / 2`, every instance with `3` agents and `m ≥ 3`
  projects admits a budget-feasible solution satisfying all three agents.
-/

public section

namespace Papers.arxiv_2502_00484

open scoped List

/-! ### Observation 6: parity reduction from `2k + 2` to `2k + 1` projects -/

/-- Drop the last project of an `(m + 1)`-project instance to obtain a feasible `m`-project
instance (`techreport.tex:1521`). -/
def dropLastProject {n m : ℕ} (I : BudgetDivisionInstance n (m + 1)) :
    BudgetDivisionInstance n m where
  demand i j := I.demand i j.castSucc
  demand_nonneg i j := I.demand_nonneg i j.castSucc
  sum_demand_le_one i := by
    have h := I.sum_demand_le_one i
    rw [Fin.sum_univ_castSucc] at h
    linarith [I.demand_nonneg i (Fin.last m)]

/-- Extend an `m`-project allocation by assigning `0` to project `m + 1`. -/
def extendByZero {m : ℕ} (x : Fin m → ℝ) (j : Fin (m + 1)) : ℝ :=
  if hj : j.val < m then x ⟨j.val, hj⟩ else 0

/-- Extending a budget-feasible allocation by `0` preserves budget feasibility. -/
theorem isBudgetFeasible_extendByZero {m : ℕ} {x : Fin m → ℝ} (hx : IsBudgetFeasible x) :
    IsBudgetFeasible (extendByZero x) := by
  refine ⟨fun j => ?_, ?_⟩
  · unfold extendByZero
    split_ifs with hj
    · exact hx.1 ⟨j.val, hj⟩
    · exact le_rfl
  · rw [totalBudget_eq_sum, Fin.sum_univ_castSucc]
    simp only [extendByZero, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last,
      lt_self_iff_false, add_zero]
    rw [← totalBudget_eq_sum]
    exact hx.2

/-- Extending an allocation on `2k + 1` projects by `0` preserves at-least-half satisfaction on
`2k + 2` projects (`techreport.tex:1521`). -/
theorem satisfies_extendByZero_half {n k : ℕ} (I : BudgetDivisionInstance n (2 * k + 2))
    {x : Fin (2 * k + 1) → ℝ} {i : Fin n}
    (h : (dropLastProject I).Satisfies (((2 * k + 1 : ℕ) : ℝ) / 2) x i) :
    I.Satisfies (((2 * k + 2 : ℕ) : ℝ) / 2) (extendByZero x) i := by
  classical
  rw [BudgetDivisionInstance.satisfies_iff_covers, covers_half_iff,
    coverCount_eq_card_filter] at h ⊢
  have hsub :
      ((Finset.univ.filter fun j : Fin (2 * k + 1) =>
          (dropLastProject I).demand i j ≤ x j).map Fin.castSuccEmb) ⊆
        Finset.univ.filter (fun j : Fin (2 * k + 2) => I.demand i j ≤ extendByZero x j) := by
    intro j hj
    rcases Finset.mem_map.mp hj with ⟨j', hj', rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hle := (Finset.mem_filter.mp hj').2
    simpa [dropLastProject, extendByZero, j'.isLt] using hle
  have hcard :
      (Finset.univ.filter fun j : Fin (2 * k + 1) =>
        (dropLastProject I).demand i j ≤ x j).card ≤
      (Finset.univ.filter fun j : Fin (2 * k + 2) =>
        I.demand i j ≤ extendByZero x j).card := by
    simpa using Finset.card_le_card hsub
  omega

/-- **Observation 6** (`techreport.tex:1517-1521`): when `τ = m / 2`, given any algorithm `alg`
that maps every `(n, 2k + 1)` instance to a budget-feasible solution satisfying at least `ρ · n`
agents, running `alg` after dropping one project and assigning `0` to the dropped project yields a
budget-feasible solution satisfying at least `ρ · n` agents for every `(n, 2k + 2)` instance. -/
theorem even_projects_of_odd_projects_half {n k : ℕ} {ρ : ℝ}
    (alg : BudgetDivisionInstance n (2 * k + 1) → Fin (2 * k + 1) → ℝ)
    (halg : ∀ I' : BudgetDivisionInstance n (2 * k + 1),
      IsBudgetFeasible (alg I') ∧
        ρ * (n : ℝ) ≤ (I'.satisfiedCount (((2 * k + 1 : ℕ) : ℝ) / 2) (alg I') : ℝ))
    (I : BudgetDivisionInstance n (2 * k + 2)) :
    IsBudgetFeasible (extendByZero (alg (dropLastProject I))) ∧
      ρ * (n : ℝ) ≤
        (I.satisfiedCount (((2 * k + 2 : ℕ) : ℝ) / 2)
          (extendByZero (alg (dropLastProject I))) : ℝ) := by
  obtain ⟨hfeas, hcnt⟩ := halg (dropLastProject I)
  refine ⟨isBudgetFeasible_extendByZero hfeas, hcnt.trans ?_⟩
  have hle :
      (dropLastProject I).satisfiedCount (((2 * k + 1 : ℕ) : ℝ) / 2) (alg (dropLastProject I)) ≤
        I.satisfiedCount (((2 * k + 2 : ℕ) : ℝ) / 2)
          (extendByZero (alg (dropLastProject I))) := by
    classical
    simp only [BudgetDivisionInstance.satisfiedCount_eq_card_filter]
    exact Finset.card_le_card fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        satisfies_extendByZero_half I (Finset.mem_filter.mp hi).2⟩
  exact Nat.cast_le.mpr hle

/-! ### Constructive 7-region coloring and balanced pairing for Theorem 3 (Appendix 7.2) -/

/-- The seven pairwise disjoint regions `Q₁, …, Q₇` of Figure 1 (`techreport.tex:1539-1594`)
classifying a project column `(a, b, c)` of three agents' demands. -/
inductive ColRegion where
  /-- `Q₁ = S_{ab} ∩ S_{ca} \ S_{bc}`: `c > a > b`. -/
  | q1
  /-- `Q₂ = S_{ca} ∩ S_{bc} \ S_{ab}`: `b > c > a`. -/
  | q2
  /-- `Q₃ = S_{ab} ∩ S_{bc} \ S_{ca}`: `a > b > c`. -/
  | q3
  /-- `Q₄ = S_{ab} \ (S_{ca} ∪ S_{bc})`: `a ≥ c ≥ b` with `a > b`. -/
  | q4
  /-- `Q₅ = S_{ca} \ (S_{ab} ∪ S_{bc})`: `c ≥ b ≥ a` with `c > a`. -/
  | q5
  /-- `Q₆ = S_{bc} \ (S_{ab} ∪ S_{ca})`: `b ≥ a ≥ c` with `b > c`. -/
  | q6
  /-- `Q₇ = [m] \ (S_{ab} ∪ S_{bc} ∪ S_{ca})`: `a = b = c`. -/
  | q7
  deriving DecidableEq, Repr

/-- Classify a triple `(a, b, c)` in any linear order into its unique region `Q₁, …, Q₇`
(`techreport.tex:1584-1594`). -/
@[expose] def classifyTriple {K : Type*} [LinearOrder K] (a b c : K) : ColRegion :=
  if b < a then if a < c then .q1 else if c < b then .q3 else .q4
  else if a < c then if c < b then .q2 else .q5
  else if c < b then .q6 else .q7

/-- Order inequalities characterizing each `ColRegion` returned by `classifyTriple`. -/
theorem classifyTriple_spec {K : Type*} [LinearOrder K] {a b c : K} :
    match classifyTriple a b c with
    | .q1 => b < a ∧ a < c | .q2 => a < c ∧ c < b | .q3 => c < b ∧ b < a
    | .q4 => b ≤ c ∧ c ≤ a ∧ b < a | .q5 => a ≤ b ∧ b ≤ c ∧ a < c
    | .q6 => c ≤ a ∧ a ≤ b ∧ c < b | .q7 => a = b ∧ b = c := by
  unfold classifyTriple; split_ifs with hba hac hcb hac2 hcb2 hcb3
  · exact ⟨hba, hac⟩
  · exact ⟨hcb, hba⟩
  · exact ⟨not_lt.mp hcb, not_lt.mp hac, hba⟩
  · exact ⟨hac2, hcb2⟩
  · exact ⟨not_lt.mp hba, not_lt.mp hcb2, hac2⟩
  · exact ⟨not_lt.mp hac2, not_lt.mp hba, hcb3⟩
  · have hab := not_lt.mp hba; have hca := not_lt.mp hac2; have hbc := not_lt.mp hcb3
    exact ⟨le_antisymm hab (hbc.trans hca), le_antisymm hbc (hca.trans hab)⟩

/-- Exact region characterization of `c ≤ a` (`techreport.tex:1598`). -/
theorem le_ca_iff_classifyTriple {K : Type*} [LinearOrder K] {a b c : K} :
    c ≤ a ↔ classifyTriple a b c ∈ ([.q3, .q4, .q6, .q7] : List ColRegion) := by
  have h := classifyTriple_spec (a := a) (b := b) (c := c)
  cases hcl : classifyTriple a b c <;> simp only [hcl] at h <;> first
    | exact iff_of_true
        (by first | exact h.1 | exact h.2.1 | exact (h.1.trans h.2).le | simp [h.1, h.2])
        (by decide)
    | exact iff_of_false (not_le.mpr (by first | exact h.1 | exact h.2 | exact h.2.2)) (by decide)

/-- Exact region characterization of `b ≤ c` (`techreport.tex:1598`). -/
theorem le_bc_iff_classifyTriple {K : Type*} [LinearOrder K] {a b c : K} :
    b ≤ c ↔ classifyTriple a b c ∈ ([.q1, .q4, .q5, .q7] : List ColRegion) := by
  have h := classifyTriple_spec (a := a) (b := b) (c := c)
  cases hcl : classifyTriple a b c <;> simp only [hcl] at h <;> first
    | exact iff_of_true
        (by first | exact h.1 | exact h.2.1 | exact h.2.le | exact (h.1.trans h.2).le) (by decide)
    | exact iff_of_false (not_le.mpr (by first | exact h.1 | exact h.2 | exact h.2.2)) (by decide)

/-- Exact region characterization of `a ≤ b` (`techreport.tex:1598`). -/
theorem le_ab_iff_classifyTriple {K : Type*} [LinearOrder K] {a b c : K} :
    a ≤ b ↔ classifyTriple a b c ∈ ([.q2, .q5, .q6, .q7] : List ColRegion) := by
  have h := classifyTriple_spec (a := a) (b := b) (c := c)
  cases hcl : classifyTriple a b c <;> simp only [hcl] at h <;> first
    | exact iff_of_true
        (by first | exact h.1 | exact h.2.1 | exact h.1.le | exact (h.1.trans h.2).le) (by decide)
    | exact iff_of_false (not_le.mpr (by first | exact h.1 | exact h.2 | exact h.2.2)) (by decide)

/-- The six permutations of `Fin 3` assigning colors `(0 = red, 1 = green, 2 = yellow)` to agents
`(0 = a, 1 = b, 2 = c)` on a single project column (`techreport.tex:1620-1758`). -/
@[expose] def colPerm (i₀ i₁ i₂ : Fin 3) : Fin 3 → Fin 3 | 0 => i₀ | 1 => i₁ | 2 => i₂

/-- Sum conservation across the three colors for each of the six permutations of `Fin 3`. -/
private lemma colPerm_sum_eq {K : Type*} [AddCommMonoid K] (v : Fin 3 → K)
    {p : Fin 3 → Fin 3}
    (hp : p = colPerm 0 1 2 ∨ p = colPerm 0 2 1 ∨ p = colPerm 1 0 2 ∨
          p = colPerm 1 2 0 ∨ p = colPerm 2 0 1 ∨ p = colPerm 2 1 0) :
    v (p 0) + v (p 1) + v (p 2) = v 0 + v 1 + v 2 := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [colPerm, add_assoc, add_comm, add_left_comm]

/-- A tagged pair of remaining indices from `Q₁, Q₂, Q₃, Q₇` produced by the Figure 2 matching
(`techreport.tex:1679-1755`). -/
inductive RemPair (α : Type*) where
  /-- Pair `(j₂ ∈ Q₂, j₃ ∈ Q₃)` (`techreport.tex:1729-1730`). -/
  | q2q3 (j₂ j₃ : α)
  /-- Pair `(j₂ ∈ Q₂, j₁ ∈ Q₁)` (`techreport.tex:1733-1734`). -/
  | q2q1 (j₂ j₁ : α)
  /-- Pair `(j₁ ∈ Q₁, j₃ ∈ Q₃)` (`techreport.tex:1738-1739`). -/
  | q1q3 (j₁ j₃ : α)
  /-- Pair `(j ∈ Q₁ ∪ Q₂ ∪ Q₃ ∪ Q₇, j₇ ∈ Q₇)` (`techreport.tex:1743-1754`). -/
  | anyQ7 (j j₇ : α)
  deriving DecidableEq, Repr

/-- Underlying list of matched elements of a list of `RemPair`s. -/
def remPairsElems {α : Type*} : List (RemPair α) → List α
  | [] => [] | .q2q3 a b :: ps | .q2q1 a b :: ps | .q1q3 a b :: ps | .anyQ7 a b :: ps =>
    a :: b :: remPairsElems ps

/-- Computable linear-time balanced pairing of remaining indices `(r1, r2, r3, r7)` from
`Q₁, Q₂, Q₃, Q₇` (`techreport.tex:1677-1726`, Figure 2): whenever the total count is `2t` and each
of `r1, r2, r3` has length at most `t`, partitions all indices into `t` pairs without pairing two
elements from the same `Q_s` (`s ∈ {1, 2, 3}`). -/
@[expose] def pairRemaining {α : Type*} : List α → List α → List α → List α → List (RemPair α)
  | r1, r2, r3, r7 =>
    if r2.length ≤ r1.length ∧ r3.length ≤ r1.length then
      match r1 with
      | a :: r1' =>
        if r3.length ≤ r2.length then
          match r2 with
          | b :: r2' => .q2q1 b a :: pairRemaining r1' r2' r3 r7
          | [] =>
            match r7 with
            | d :: r7' => .anyQ7 a d :: pairRemaining r1' [] r3 r7'
            | [] => []
        else
          match r3 with
          | c :: r3' => .q1q3 a c :: pairRemaining r1' r2 r3' r7
          | [] => []
      | [] =>
        match r7 with
        | d₁ :: d₂ :: r7' => .anyQ7 d₁ d₂ :: pairRemaining [] [] [] r7'
        | _ => []
    else if r1.length ≤ r2.length ∧ r3.length ≤ r2.length then
      match r2 with
      | b :: r2' =>
        if r3.length ≤ r1.length then
          match r1 with
          | a :: r1' => .q2q1 b a :: pairRemaining r1' r2' r3 r7
          | [] =>
            match r7 with
            | d :: r7' => .anyQ7 b d :: pairRemaining [] r2' r3 r7'
            | [] => []
        else
          match r3 with
          | c :: r3' => .q2q3 b c :: pairRemaining r1 r2' r3' r7
          | [] => []
      | [] => []
    else
      match r3 with
      | c :: r3' =>
        if r2.length ≤ r1.length then
          match r1 with
          | a :: r1' => .q1q3 a c :: pairRemaining r1' r2 r3' r7
          | [] =>
            match r7 with
            | d :: r7' => .anyQ7 c d :: pairRemaining [] r2 r3' r7'
            | [] => []
        else
          match r2 with
          | b :: r2' => .q2q3 b c :: pairRemaining r1 r2' r3' r7
          | [] => []
      | [] => []
termination_by r1 r2 r3 r7 => r1.length + r2.length + r3.length + r7.length

/-- Step reduction of `pairRemaining` when `r1` has maximum length. -/
theorem pairRemaining_of_max1 {α : Type*} {r1 r2 r3 r7 : List α} :
    r2.length ≤ r1.length ∧ r3.length ≤ r1.length →
    pairRemaining r1 r2 r3 r7 = match r1 with
      | a :: r1' => if r3.length ≤ r2.length then match r2 with
          | b :: r2' => .q2q1 b a :: pairRemaining r1' r2' r3 r7
          | [] => match r7 with
            | d :: r7' => .anyQ7 a d :: pairRemaining r1' [] r3 r7' | [] => []
        else match r3 with | c :: r3' => .q1q3 a c :: pairRemaining r1' r2 r3' r7 | [] => []
      | [] => match r7 with
        | d₁ :: d₂ :: r7' => .anyQ7 d₁ d₂ :: pairRemaining [] [] [] r7' | _ => [] := by
  intro h; rw [pairRemaining.eq_def]; dsimp only; rw [ite_eq_left h]

/-- Step reduction of `pairRemaining` when `r2` strictly beats `r1` and achieves maximum length. -/
theorem pairRemaining_of_max2 {α : Type*} {r1 r2 r3 r7 : List α} :
    ¬ (r2.length ≤ r1.length ∧ r3.length ≤ r1.length) →
    r1.length ≤ r2.length ∧ r3.length ≤ r2.length →
    pairRemaining r1 r2 r3 r7 = match r2 with
      | b :: r2' => if r3.length ≤ r1.length then match r1 with
          | a :: r1' => .q2q1 b a :: pairRemaining r1' r2' r3 r7
          | [] => match r7 with
            | d :: r7' => .anyQ7 b d :: pairRemaining [] r2' r3 r7' | [] => []
        else match r3 with | c :: r3' => .q2q3 b c :: pairRemaining r1 r2' r3' r7 | [] => []
      | [] => [] := by
  intro h1 h2; rw [pairRemaining.eq_def]; dsimp only; rw [ite_eq_right h1, ite_eq_left h2]

/-- Step reduction of `pairRemaining` when `r3` strictly exceeds both `r1` and `r2`. -/
theorem pairRemaining_of_max3 {α : Type*} {r1 r2 r3 r7 : List α} :
    ¬ (r2.length ≤ r1.length ∧ r3.length ≤ r1.length) →
    ¬ (r1.length ≤ r2.length ∧ r3.length ≤ r2.length) →
    pairRemaining r1 r2 r3 r7 = match r3 with
      | c :: r3' => if r2.length ≤ r1.length then match r1 with
          | a :: r1' => .q1q3 a c :: pairRemaining r1' r2 r3' r7
          | [] => match r7 with
            | d :: r7' => .anyQ7 c d :: pairRemaining [] r2 r3' r7' | [] => []
        else match r2 with | b :: r2' => .q2q3 b c :: pairRemaining r1 r2' r3' r7 | [] => []
      | [] => [] := by
  intro h1 h2; rw [pairRemaining.eq_def]; dsimp only; rw [ite_eq_right h1, ite_eq_right h2]

/-- Well-typedness of every `RemPair` with respect to a region classifier `reg : α → ColRegion`. -/
@[expose] def RemPair.Valid {α : Type*} (reg : α → ColRegion) : RemPair α → Prop
  | .q2q3 j₂ j₃ => reg j₂ = .q2 ∧ reg j₃ = .q3
  | .q2q1 j₂ j₁ => reg j₂ = .q2 ∧ reg j₁ = .q1
  | .q1q3 j₁ j₃ => reg j₁ = .q1 ∧ reg j₃ = .q3
  | .anyQ7 _ j₇ => reg j₇ = .q7

/-- Complete correctness of `pairRemaining`: produces exactly `t` valid pairs permuting
`r1 ++ r2 ++ r3 ++ r7`. -/
theorem pairRemaining_spec {α : Type*} (reg : α → ColRegion) :
    ∀ (t : ℕ) (r1 r2 r3 r7 : List α),
      r1.length + r2.length + r3.length + r7.length = 2 * t →
      r1.length ≤ t → r2.length ≤ t → r3.length ≤ t →
      (∀ x ∈ r1, reg x = .q1) → (∀ x ∈ r2, reg x = .q2) →
      (∀ x ∈ r3, reg x = .q3) → (∀ x ∈ r7, reg x = .q7) →
      (pairRemaining r1 r2 r3 r7).length = t ∧
        (∀ p ∈ pairRemaining r1 r2 r3 r7, p.Valid reg) ∧
        (remPairsElems (pairRemaining r1 r2 r3 r7)).Perm (r1 ++ r2 ++ r3 ++ r7) := by
  intro t
  induction t with
  | zero =>
    intro r1 r2 r3 r7 htot _ _ _ _ _ _ _
    have h1 : r1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : r2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h3 : r3 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h7 : r7 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1; subst h2; subst h3; subst h7
    unfold pairRemaining
    simp [remPairsElems]
  | succ t ih =>
    intro r1 r2 r3 r7 htot h1 h2 h3 hr1 hr2 hr3 hr7
    rw [pairRemaining.eq_def]
    dsimp only
    by_cases hc1 : r2.length ≤ r1.length ∧ r3.length ≤ r1.length
    · rw [ite_eq_left hc1]
      rcases r1 with _ | ⟨a, r1'⟩
      · have h20 : r2 = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hc1.1)
        have h30 : r3 = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hc1.2)
        subst h20; subst h30
        rcases r7 with _ | ⟨d₁, _ | ⟨d₂, r7'⟩⟩
        · simp at htot
        · simp at htot; omega
        · dsimp only
          obtain ⟨hl, hv, hp⟩ := ih [] [] [] r7' (by simp at htot ⊢; omega)
            (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
            (by simp) (by simp) (by simp)
            (fun x hx => hr7 x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
          refine ⟨by simp [hl], ?_, ?_⟩
          · intro p hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact hr7 d₂ (List.mem_cons_of_mem _ List.mem_cons_self)
            · exact hv p hmem'
          · simpa [remPairsElems] using (hp.cons d₂).cons d₁
      · dsimp only
        by_cases h32 : r3.length ≤ r2.length
        · rw [ite_eq_left h32]
          rcases r2 with _ | ⟨b, r2'⟩
          · have h30 : r3 = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h32)
            subst h30
            rcases r7 with _ | ⟨d, r7'⟩
            · simp at htot h1; omega
            · dsimp only
              obtain ⟨hl, hv, hp⟩ := ih r1' [] [] r7' (by simp at htot ⊢; omega)
                (by simp at h1; omega) (Nat.zero_le _) (Nat.zero_le _)
                (fun x hx => hr1 x (List.mem_cons_of_mem _ hx)) (by simp) (by simp)
                (fun x hx => hr7 x (List.mem_cons_of_mem _ hx))
              refine ⟨by simp [hl], ?_, ?_⟩
              · intro p hmem
                rcases List.mem_cons.mp hmem with rfl | hmem'
                · exact hr7 d List.mem_cons_self
                · exact hv p hmem'
              · dsimp [remPairsElems]
                refine ((hp.cons d).cons a).trans ?_
                simpa using (List.perm_middle (l₁ := r1') (a := d) (l₂ := r7')).symm.cons a
          · dsimp only
            have h3' : r3.length ≤ t := by simp only [List.length_cons] at hc1 htot h1 h2 h32; omega
            obtain ⟨hl, hv, hp⟩ := ih r1' r2' r3 r7 (by simp at htot ⊢; omega)
              (by simp at h1; omega) (by simp at h2; omega) h3'
              (fun x hx => hr1 x (List.mem_cons_of_mem _ hx))
              (fun x hx => hr2 x (List.mem_cons_of_mem _ hx)) hr3 hr7
            refine ⟨by simp [hl], ?_, ?_⟩
            · intro p hmem
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · exact ⟨hr2 b List.mem_cons_self, hr1 a List.mem_cons_self⟩
              · exact hv p hmem'
            · dsimp [remPairsElems]
              refine (List.Perm.swap a b _).trans (((hp.cons b).cons a).trans ?_)
              simp only [List.cons_append, List.append_assoc]
              exact (List.perm_middle (l₁ := r1') (a := b) (l₂ := r2' ++ (r3 ++ r7))).symm.cons a
        · rw [ite_eq_right h32]
          rcases r3 with _ | ⟨c, r3'⟩
          · simp at h32
          · dsimp only
            have h2' : r2.length ≤ t := by simp only [List.length_cons] at hc1 h3 h32; omega
            obtain ⟨hl, hv, hp⟩ := ih r1' r2 r3' r7 (by simp at htot ⊢; omega)
              (by simp at h1; omega) h2' (by simp at h3; omega)
              (fun x hx => hr1 x (List.mem_cons_of_mem _ hx)) hr2
              (fun x hx => hr3 x (List.mem_cons_of_mem _ hx)) hr7
            refine ⟨by simp [hl], ?_, ?_⟩
            · intro p hmem
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · exact ⟨hr1 a List.mem_cons_self, hr3 c List.mem_cons_self⟩
              · exact hv p hmem'
            · dsimp [remPairsElems]
              refine ((hp.cons c).cons a).trans ?_
              simp only [List.cons_append, List.append_assoc]
              have hm := (List.perm_middle (l₁ := r1' ++ r2) (a := c) (l₂ := r3' ++ r7)).symm
              simpa [List.append_assoc] using hm.cons a
    · rw [ite_eq_right hc1]
      by_cases hc2 : r1.length ≤ r2.length ∧ r3.length ≤ r2.length
      · rw [ite_eq_left hc2]
        rcases r2 with _ | ⟨b, r2'⟩
        · have : r1.length = 0 ∧ r3.length = 0 :=
            ⟨Nat.eq_zero_of_le_zero hc2.1, Nat.eq_zero_of_le_zero hc2.2⟩
          exact absurd ⟨by simp, by simp [this.2]⟩ hc1
        · dsimp only
          by_cases h31 : r3.length ≤ r1.length
          · rw [ite_eq_left h31]
            rcases r1 with _ | ⟨a, r1'⟩
            · have h30 : r3 = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h31)
              subst h30
              rcases r7 with _ | ⟨d, r7'⟩
              · simp at htot h2; omega
              · dsimp only
                obtain ⟨hl, hv, hp⟩ := ih [] r2' [] r7' (by simp at htot ⊢; omega)
                  (Nat.zero_le _) (by simp at h2; omega) (Nat.zero_le _)
                  (by simp) (fun x hx => hr2 x (List.mem_cons_of_mem _ hx)) (by simp)
                  (fun x hx => hr7 x (List.mem_cons_of_mem _ hx))
                refine ⟨by simp [hl], ?_, ?_⟩
                · intro p hmem
                  rcases List.mem_cons.mp hmem with rfl | hmem'
                  · exact hr7 d List.mem_cons_self
                  · exact hv p hmem'
                · dsimp [remPairsElems]
                  refine ((hp.cons d).cons b).trans ?_
                  simpa using (List.perm_middle (l₁ := r2') (a := d) (l₂ := r7')).symm.cons b
            · dsimp only
              have h3' : r3.length ≤ t := by simp only [List.length_cons] at htot h1 h2 h31; omega
              obtain ⟨hl, hv, hp⟩ := ih r1' r2' r3 r7 (by simp at htot ⊢; omega)
                (by simp at h1; omega) (by simp at h2; omega) h3'
                (fun x hx => hr1 x (List.mem_cons_of_mem _ hx))
                (fun x hx => hr2 x (List.mem_cons_of_mem _ hx)) hr3 hr7
              refine ⟨by simp [hl], ?_, ?_⟩
              · intro p hmem
                rcases List.mem_cons.mp hmem with rfl | hmem'
                · exact ⟨hr2 b List.mem_cons_self, hr1 a List.mem_cons_self⟩
                · exact hv p hmem'
              · dsimp [remPairsElems]
                refine (List.Perm.swap a b _).trans (((hp.cons b).cons a).trans ?_)
                simp only [List.cons_append, List.append_assoc]
                exact (List.perm_middle (l₁ := r1') (a := b) (l₂ := r2' ++ (r3 ++ r7))).symm.cons a
          · rw [ite_eq_right h31]
            rcases r3 with _ | ⟨c, r3'⟩
            · simp at h31
            · dsimp only
              have h1' : r1.length ≤ t := by simp only [List.length_cons] at h3 h31; omega
              obtain ⟨hl, hv, hp⟩ := ih r1 r2' r3' r7 (by simp at htot ⊢; omega)
                h1' (by simp at h2; omega) (by simp at h3; omega)
                hr1 (fun x hx => hr2 x (List.mem_cons_of_mem _ hx))
                (fun x hx => hr3 x (List.mem_cons_of_mem _ hx)) hr7
              refine ⟨by simp [hl], ?_, ?_⟩
              · intro p hmem
                rcases List.mem_cons.mp hmem with rfl | hmem'
                · exact ⟨hr2 b List.mem_cons_self, hr3 c List.mem_cons_self⟩
                · exact hv p hmem'
              · dsimp [remPairsElems]
                refine ((hp.cons c).cons b).trans ?_
                simp only [List.append_assoc]
                have hstep1 : c :: (r1 ++ (r2' ++ (r3' ++ r7))) ~
                    r1 ++ (r2' ++ (c :: (r3' ++ r7))) := by
                  simpa [List.append_assoc] using
                    (List.perm_middle (l₁ := r1 ++ r2') (a := c) (l₂ := r3' ++ r7)).symm
                exact (hstep1.cons b).trans
                  (List.perm_middle (l₁ := r1) (a := b) (l₂ := r2' ++ (c :: (r3' ++ r7)))).symm
      · rw [ite_eq_right hc2]
        have h3_pos : 0 < r3.length := by omega
        rcases r3 with _ | ⟨c, r3'⟩
        · simp at h3_pos
        · dsimp only
          by_cases h21 : r2.length ≤ r1.length
          · rw [ite_eq_left h21]
            rcases r1 with _ | ⟨a, r1'⟩
            · have h20 : r2 = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h21)
              subst h20
              rcases r7 with _ | ⟨d, r7'⟩
              · simp at htot h3; omega
              · dsimp only
                obtain ⟨hl, hv, hp⟩ := ih [] [] r3' r7' (by simp at htot ⊢; omega)
                  (Nat.zero_le _) (Nat.zero_le _) (by simp at h3; omega)
                  (by simp) (by simp) (fun x hx => hr3 x (List.mem_cons_of_mem _ hx))
                  (fun x hx => hr7 x (List.mem_cons_of_mem _ hx))
                refine ⟨by simp [hl], ?_, ?_⟩
                · intro p hmem
                  rcases List.mem_cons.mp hmem with rfl | hmem'
                  · exact hr7 d List.mem_cons_self
                  · exact hv p hmem'
                · dsimp [remPairsElems]
                  refine ((hp.cons d).cons c).trans ?_
                  simpa using (List.perm_middle (l₁ := r3') (a := d) (l₂ := r7')).symm.cons c
            · dsimp only
              have h2' : r2.length ≤ t := by simp only [List.length_cons] at htot h1 h3 h21; omega
              obtain ⟨hl, hv, hp⟩ := ih r1' r2 r3' r7 (by simp at htot ⊢; omega)
                (by simp at h1; omega) h2' (by simp at h3; omega)
                (fun x hx => hr1 x (List.mem_cons_of_mem _ hx)) hr2
                (fun x hx => hr3 x (List.mem_cons_of_mem _ hx)) hr7
              refine ⟨by simp [hl], ?_, ?_⟩
              · intro p hmem
                rcases List.mem_cons.mp hmem with rfl | hmem'
                · exact ⟨hr1 a List.mem_cons_self, hr3 c List.mem_cons_self⟩
                · exact hv p hmem'
              · dsimp [remPairsElems]
                refine ((hp.cons c).cons a).trans ?_
                simp only [List.cons_append, List.append_assoc]
                have hm := (List.perm_middle (l₁ := r1' ++ r2) (a := c) (l₂ := r3' ++ r7)).symm
                simpa [List.append_assoc] using hm.cons a
          · rw [ite_eq_right h21]
            rcases r2 with _ | ⟨b, r2'⟩
            · simp at h21
            · dsimp only
              have h1' : r1.length ≤ t := by simp only [List.length_cons] at h2 h21; omega
              obtain ⟨hl, hv, hp⟩ := ih r1 r2' r3' r7 (by simp at htot ⊢; omega)
                h1' (by simp at h2; omega) (by simp at h3; omega)
                hr1 (fun x hx => hr2 x (List.mem_cons_of_mem _ hx))
                (fun x hx => hr3 x (List.mem_cons_of_mem _ hx)) hr7
              refine ⟨by simp [hl], ?_, ?_⟩
              · intro p hmem
                rcases List.mem_cons.mp hmem with rfl | hmem'
                · exact ⟨hr2 b List.mem_cons_self, hr3 c List.mem_cons_self⟩
                · exact hv p hmem'
              · dsimp [remPairsElems]
                refine ((hp.cons c).cons b).trans ?_
                simp only [List.append_assoc]
                have hstep1 : c :: (r1 ++ (r2' ++ (r3' ++ r7))) ~
                    r1 ++ (r2' ++ (c :: (r3' ++ r7))) := by
                  simpa [List.append_assoc] using
                    (List.perm_middle (l₁ := r1 ++ r2') (a := c) (l₂ := r3' ++ r7)).symm
                exact (hstep1.cons b).trans
                  (List.perm_middle (l₁ := r1) (a := b) (l₂ := r2' ++ (c :: (r3' ++ r7)))).symm

/-- Pair coloring assignments for every `RemPair` from equations `(13)`–`(18)`
(`techreport.tex:1728-1755`). -/
@[expose] def remPairPerms {α : Type*} : RemPair α → (α × (Fin 3 → Fin 3)) × (α × (Fin 3 → Fin 3))
  | .q2q3 j₂ j₃ => ((j₂, colPerm 1 0 2), (j₃, colPerm 2 1 0))
  | .q2q1 j₂ j₁ => ((j₂, colPerm 1 2 0), (j₁, colPerm 0 1 2))
  | .q1q3 j₁ j₃ => ((j₁, colPerm 2 0 1), (j₃, colPerm 1 2 0))
  | .anyQ7 j j₇ => ((j, colPerm 0 1 2), (j₇, colPerm 0 1 2))

/-- Base triple coverage check (`techreport.tex:1620-1631, 1759-1761`): on `(j₁ ∈ Q₁, j₂ ∈ Q₂,
j₃ ∈ Q₃)` with permutations `(colPerm 0 2 1, colPerm 1 0 2, colPerm 2 1 0)`, every color `col`
locally satisfies every agent `ag` on at least `2` of the `3` columns. -/
theorem triple_color_covers {K : Type*} [LinearOrder K] (v₁ v₂ v₃ : Fin 3 → K)
    (h1 : classifyTriple (v₁ 0) (v₁ 1) (v₁ 2) = .q1)
    (h2 : classifyTriple (v₂ 0) (v₂ 1) (v₂ 2) = .q2)
    (h3 : classifyTriple (v₃ 0) (v₃ 1) (v₃ 2) = .q3)
    (col ag : Fin 3) :
    2 ≤ (if v₁ ag ≤ v₁ (colPerm 0 2 1 col) then 1 else 0) +
        (if v₂ ag ≤ v₂ (colPerm 1 0 2 col) then 1 else 0) +
        (if v₃ ag ≤ v₃ (colPerm 2 1 0 col) then 1 else 0) := by
  have s1 : v₁ 1 < v₁ 0 ∧ v₁ 0 < v₁ 2 := by
    have h := classifyTriple_spec (a := v₁ 0) (b := v₁ 1) (c := v₁ 2); simpa [h1] using h
  have s2 : v₂ 0 < v₂ 2 ∧ v₂ 2 < v₂ 1 := by
    have h := classifyTriple_spec (a := v₂ 0) (b := v₂ 1) (c := v₂ 2); simpa [h2] using h
  have s3 : v₃ 2 < v₃ 1 ∧ v₃ 1 < v₃ 0 := by
    have h := classifyTriple_spec (a := v₃ 0) (b := v₃ 1) (c := v₃ 2); simpa [h3] using h
  have h1_12 : v₁ 1 ≤ v₁ 2 := (s1.1.trans s1.2).le
  have h2_01 : v₂ 0 ≤ v₂ 1 := (s2.1.trans s2.2).le
  have h3_20 : v₃ 2 ≤ v₃ 0 := (s3.1.trans s3.2).le
  fin_cases col <;> fin_cases ag <;>
    simp [colPerm, s1.1.le, s1.2.le, h1_12, s2.1.le, s2.2.le, h2_01, s3.1.le, s3.2.le, h3_20]

/-- Matched `(Q₁, Q₆)`, `(Q₂, Q₄)`, `(Q₃, Q₅)` pair coverage check (`techreport.tex:1633-1646`). -/
theorem outer_pair_color_covers {K : Type*} [LinearOrder K] (v v' : Fin 3 → K)
    (col ag : Fin 3) :
    (classifyTriple (v 0) (v 1) (v 2) = .q1 →
      classifyTriple (v' 0) (v' 1) (v' 2) = .q6 →
      v ag ≤ v (colPerm 2 1 0 col) ∨ v' ag ≤ v' (colPerm 1 0 2 col)) ∧
    (classifyTriple (v 0) (v 1) (v 2) = .q2 →
      classifyTriple (v' 0) (v' 1) (v' 2) = .q4 →
      v ag ≤ v (colPerm 1 0 2 col) ∨ v' ag ≤ v' (colPerm 0 2 1 col)) ∧
    (classifyTriple (v 0) (v 1) (v 2) = .q3 →
      classifyTriple (v' 0) (v' 1) (v' 2) = .q5 →
      v ag ≤ v (colPerm 0 2 1 col) ∨ v' ag ≤ v' (colPerm 2 1 0 col)) := by
  refine ⟨fun h h' => ?_, fun h h' => ?_, fun h h' => ?_⟩
  · have s : v 1 < v 0 ∧ v 0 < v 2 := by
      have hs := classifyTriple_spec (a := v 0) (b := v 1) (c := v 2); simpa [h] using hs
    have s' : v' 2 ≤ v' 0 ∧ v' 0 ≤ v' 1 ∧ v' 2 < v' 1 := by
      have hs := classifyTriple_spec (a := v' 0) (b := v' 1) (c := v' 2); simpa [h'] using hs
    have h12 : v 1 ≤ v 2 := (s.1.trans s.2).le
    fin_cases col <;> fin_cases ag <;>
      simp [colPerm, s.1.le, s.2.le, h12, s'.1, s'.2.1, s'.2.2.le]
  · have s : v 0 < v 2 ∧ v 2 < v 1 := by
      have hs := classifyTriple_spec (a := v 0) (b := v 1) (c := v 2); simpa [h] using hs
    have s' : v' 1 ≤ v' 2 ∧ v' 2 ≤ v' 0 ∧ v' 1 < v' 0 := by
      have hs := classifyTriple_spec (a := v' 0) (b := v' 1) (c := v' 2); simpa [h'] using hs
    have h01 : v 0 ≤ v 1 := (s.1.trans s.2).le
    fin_cases col <;> fin_cases ag <;>
      simp [colPerm, s.1.le, s.2.le, h01, s'.1, s'.2.1, s'.2.2.le]
  · have s : v 2 < v 1 ∧ v 1 < v 0 := by
      have hs := classifyTriple_spec (a := v 0) (b := v 1) (c := v 2); simpa [h] using hs
    have s' : v' 0 ≤ v' 1 ∧ v' 1 ≤ v' 2 ∧ v' 0 < v' 2 := by
      have hs := classifyTriple_spec (a := v' 0) (b := v' 1) (c := v' 2); simpa [h'] using hs
    have h20 : v 2 ≤ v 0 := (s.1.trans s.2).le
    fin_cases col <;> fin_cases ag <;>
      simp [colPerm, s.1.le, s.2.le, h20, s'.1, s'.2.1, s'.2.2.le]

/-- Remaining-pair coverage check for equations `(13)`–`(18)` (`techreport.tex:1728-1755`). -/
theorem remPair_color_covers {K : Type*} [LinearOrder K] {α : Type*} (d : α → Fin 3 → K)
    {p : RemPair α}
    (hp : p.Valid (fun j => classifyTriple (d j 0) (d j 1) (d j 2)))
    (col ag : Fin 3) :
    let ((j, π), (j', π')) := remPairPerms p
    d j ag ≤ d j (π col) ∨ d j' ag ≤ d j' (π' col) := by
  cases p with
  | q2q3 j₂ j₃ =>
    rcases hp with ⟨h2, h3⟩
    have s2 : d j₂ 0 < d j₂ 2 ∧ d j₂ 2 < d j₂ 1 := by
      have hs := classifyTriple_spec (a := d j₂ 0) (b := d j₂ 1) (c := d j₂ 2); simpa [h2] using hs
    have s3 : d j₃ 2 < d j₃ 1 ∧ d j₃ 1 < d j₃ 0 := by
      have hs := classifyTriple_spec (a := d j₃ 0) (b := d j₃ 1) (c := d j₃ 2); simpa [h3] using hs
    have h01 : d j₂ 0 ≤ d j₂ 1 := (s2.1.trans s2.2).le
    have h20 : d j₃ 2 ≤ d j₃ 0 := (s3.1.trans s3.2).le
    fin_cases col <;> fin_cases ag <;>
      simp [remPairPerms, colPerm, s2.1.le, s2.2.le, h01, s3.1.le, s3.2.le, h20]
  | q2q1 j₂ j₁ =>
    rcases hp with ⟨h2, h1⟩
    have s2 : d j₂ 0 < d j₂ 2 ∧ d j₂ 2 < d j₂ 1 := by
      have hs := classifyTriple_spec (a := d j₂ 0) (b := d j₂ 1) (c := d j₂ 2); simpa [h2] using hs
    have s1 : d j₁ 1 < d j₁ 0 ∧ d j₁ 0 < d j₁ 2 := by
      have hs := classifyTriple_spec (a := d j₁ 0) (b := d j₁ 1) (c := d j₁ 2); simpa [h1] using hs
    have h01 : d j₂ 0 ≤ d j₂ 1 := (s2.1.trans s2.2).le
    have h12 : d j₁ 1 ≤ d j₁ 2 := (s1.1.trans s1.2).le
    fin_cases col <;> fin_cases ag <;>
      simp [remPairPerms, colPerm, s2.1.le, s2.2.le, h01, s1.1.le, s1.2.le, h12]
  | q1q3 j₁ j₃ =>
    rcases hp with ⟨h1, h3⟩
    have s1 : d j₁ 1 < d j₁ 0 ∧ d j₁ 0 < d j₁ 2 := by
      have hs := classifyTriple_spec (a := d j₁ 0) (b := d j₁ 1) (c := d j₁ 2); simpa [h1] using hs
    have s3 : d j₃ 2 < d j₃ 1 ∧ d j₃ 1 < d j₃ 0 := by
      have hs := classifyTriple_spec (a := d j₃ 0) (b := d j₃ 1) (c := d j₃ 2); simpa [h3] using hs
    have h12 : d j₁ 1 ≤ d j₁ 2 := (s1.1.trans s1.2).le
    have h20 : d j₃ 2 ≤ d j₃ 0 := (s3.1.trans s3.2).le
    fin_cases col <;> fin_cases ag <;>
      simp [remPairPerms, colPerm, s1.1.le, s1.2.le, h12, s3.1.le, s3.2.le, h20]
  | anyQ7 j j₇ =>
    have h7 : classifyTriple (d j₇ 0) (d j₇ 1) (d j₇ 2) = .q7 := hp
    have s7 : d j₇ 0 = d j₇ 1 ∧ d j₇ 1 = d j₇ 2 := by
      have hs := classifyTriple_spec (a := d j₇ 0) (b := d j₇ 1) (c := d j₇ 2); simpa [h7] using hs
    dsimp only [remPairPerms]
    right
    rcases s7 with ⟨e01, e12⟩
    fin_cases col <;> fin_cases ag <;> simp [colPerm, e01, e12]

/-- Computable 3-coloring assignment for a cyclic `3 × m` matrix (`col : ℕ → Fin 3 → K`) over
indices `List.range m`: returns a list of `(j, π_j)` pairs giving the column permutation for each
project `j < m` (`techreport.tex:1584-1765`). -/
@[expose] def cyclicColorAssignments {K : Type*} [LinearOrder K] (m : ℕ) (col : ℕ → Fin 3 → K) :
    List (ℕ × (Fin 3 → Fin 3)) :=
  let reg : ℕ → ColRegion := fun j => classifyTriple (col j 0) (col j 1) (col j 2)
  let js := List.range m
  let l1 := js.filter fun j => decide (reg j = .q1)
  let l2 := js.filter fun j => decide (reg j = .q2)
  let l3 := js.filter fun j => decide (reg j = .q3)
  let l4 := js.filter fun j => decide (reg j = .q4)
  let l5 := js.filter fun j => decide (reg j = .q5)
  let l6 := js.filter fun j => decide (reg j = .q6)
  let l7 := js.filter fun j => decide (reg j = .q7)
  let base :=
    [(l1.headD 0, colPerm 0 2 1), (l2.headD 0, colPerm 1 0 2), (l3.headD 0, colPerm 2 1 0)]
  let p16 := ((l1.tail.take l6.length).zip l6).flatMap fun q =>
    [(q.1, colPerm 2 1 0), (q.2, colPerm 1 0 2)]
  let p24 := ((l2.tail.take l4.length).zip l4).flatMap fun q =>
    [(q.1, colPerm 1 0 2), (q.2, colPerm 0 2 1)]
  let p35 := ((l3.tail.take l5.length).zip l5).flatMap fun q =>
    [(q.1, colPerm 0 2 1), (q.2, colPerm 2 1 0)]
  let r1 := l1.tail.drop l6.length
  let r2 := l2.tail.drop l4.length
  let r3 := l3.tail.drop l5.length
  let prem := (pairRemaining r1 r2 r3 l7).flatMap fun p =>
    [(remPairPerms p).1, (remPairPerms p).2]
  base ++ p16 ++ p24 ++ p35 ++ prem

/-- Look up the permutation assigned to column `j` in an assignment list (defaulting to
`colPerm 0 1 2`). -/
@[expose] def lookupPerm (assigns : List (ℕ × (Fin 3 → Fin 3))) (j : ℕ) : Fin 3 → Fin 3 :=
  match assigns.find? (fun p => p.1 == j) with
  | some (_, π) => π
  | none => colPerm 0 1 2

/-- Build the three candidate solutions `(0 = red, 1 = green, 2 = yellow)` for a cyclic `3 × m`
matrix (`techreport.tex:1757-1762`). -/
@[expose] def cyclicThreeCandidates {K : Type*} [LinearOrder K] (m : ℕ) (col : ℕ → Fin 3 → K)
    (c : Fin 3) (j : ℕ) : K :=
  col j (lookupPerm (cyclicColorAssignments m col) j c)

/-- Partition of a list among the 7 `ColRegion` filters is a permutation. -/
private lemma perm_seven_regions {α : Type*} (reg : α → ColRegion) (js : List α) :
    ((js.filter fun j => decide (reg j = .q1)) ++
     (js.filter fun j => decide (reg j = .q2)) ++
     (js.filter fun j => decide (reg j = .q3)) ++
     (js.filter fun j => decide (reg j = .q4)) ++
     (js.filter fun j => decide (reg j = .q5)) ++
     (js.filter fun j => decide (reg j = .q6)) ++
     (js.filter fun j => decide (reg j = .q7))).Perm js := by
  induction js with
  | nil => simp
  | cons x xs ih =>
    have hstep : ∀ (a b c d e f g : List α),
        (x :: a ++ b ++ c ++ d ++ e ++ f ++ g ~ x :: (a ++ b ++ c ++ d ++ e ++ f ++ g)) ∧
        (a ++ x :: b ++ c ++ d ++ e ++ f ++ g ~ x :: (a ++ b ++ c ++ d ++ e ++ f ++ g)) ∧
        (a ++ b ++ x :: c ++ d ++ e ++ f ++ g ~ x :: (a ++ b ++ c ++ d ++ e ++ f ++ g)) ∧
        (a ++ b ++ c ++ x :: d ++ e ++ f ++ g ~ x :: (a ++ b ++ c ++ d ++ e ++ f ++ g)) ∧
        (a ++ b ++ c ++ d ++ x :: e ++ f ++ g ~ x :: (a ++ b ++ c ++ d ++ e ++ f ++ g)) ∧
        (a ++ b ++ c ++ d ++ e ++ x :: f ++ g ~ x :: (a ++ b ++ c ++ d ++ e ++ f ++ g)) ∧
        (a ++ b ++ c ++ d ++ e ++ f ++ x :: g ~ x :: (a ++ b ++ c ++ d ++ e ++ f ++ g)) := by
      intro a b c d e f g
      refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h := List.perm_middle (l₁ := a) (a := x) (l₂ := b ++ c ++ d ++ e ++ f ++ g)
        simp only [List.append_assoc] at h ⊢; exact h
      · have h := List.perm_middle (l₁ := a ++ b) (a := x) (l₂ := c ++ d ++ e ++ f ++ g)
        simp only [List.append_assoc] at h ⊢; exact h
      · have h := List.perm_middle (l₁ := a ++ b ++ c) (a := x) (l₂ := d ++ e ++ f ++ g)
        simp only [List.append_assoc] at h ⊢; exact h
      · have h := List.perm_middle (l₁ := a ++ b ++ c ++ d) (a := x) (l₂ := e ++ f ++ g)
        simp only [List.append_assoc] at h ⊢; exact h
      · have h := List.perm_middle (l₁ := a ++ b ++ c ++ d ++ e) (a := x) (l₂ := f ++ g)
        simp only [List.append_assoc] at h ⊢; exact h
      · exact List.perm_middle (l₁ := a ++ b ++ c ++ d ++ e ++ f) (a := x) (l₂ := g)
    obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hstep
      (xs.filter fun j => decide (reg j = .q1))
      (xs.filter fun j => decide (reg j = .q2))
      (xs.filter fun j => decide (reg j = .q3))
      (xs.filter fun j => decide (reg j = .q4))
      (xs.filter fun j => decide (reg j = .q5))
      (xs.filter fun j => decide (reg j = .q6))
      (xs.filter fun j => decide (reg j = .q7))
    cases hx : reg x <;> simp only [List.filter_cons, hx, decide_true, decide_false, reduceCtorEq]
    · exact s1.trans (ih.cons x)
    · exact s2.trans (ih.cons x)
    · exact s3.trans (ih.cons x)
    · exact s4.trans (ih.cons x)
    · exact s5.trans (ih.cons x)
    · exact s6.trans (ih.cons x)
    · exact s7.trans (ih.cons x)

private lemma zip_flatMap_fst_perm {α β : Type*} :
    ∀ (u v : List α) (f g : β), u.length = v.length →
      (((u.zip v).flatMap fun p => [(p.1, f), (p.2, g)]).map Prod.fst).Perm (u ++ v)
  | [], [], _, _, _ => by simp
  | _ :: _, [], _, _, h => by simp at h
  | [], _ :: _, _, _, h => by simp at h
  | a :: u, b :: v, f, g, h => by
    have ih := zip_flatMap_fst_perm u v f g (by simp at h; omega)
    simp only [List.zip_cons_cons, List.flatMap_cons, List.cons_append, List.nil_append,
      List.map_cons]
    exact ((ih.cons b).trans (List.perm_middle (l₁ := u) (a := b) (l₂ := v)).symm).cons a

private lemma remPairs_flatMap_fst {α : Type*} (ps : List (RemPair α)) :
    ((ps.flatMap fun p => [(remPairPerms p).1, (remPairPerms p).2]).map Prod.fst) =
      remPairsElems ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simpa [remPairPerms, remPairsElems] using ih

private lemma lookupPerm_eq_of_nodup {assigns : List (ℕ × (Fin 3 → Fin 3))}
    (hnodup : (assigns.map Prod.fst).Nodup) {j : ℕ} {π : Fin 3 → Fin 3}
    (hmem : (j, π) ∈ assigns) :
    lookupPerm assigns j = π := by
  unfold lookupPerm
  cases hfind : assigns.find? (fun p => p.1 == j) with
  | none =>
    have := (List.find?_eq_none.mp hfind) (j, π) hmem
    simp at this
  | some q =>
    have hq_mem : q ∈ assigns := List.mem_of_find?_eq_some hfind
    have hq_eq : q.1 = j := by simpa using List.find?_some hfind
    rcases q with ⟨j', π'⟩
    dsimp at hq_eq
    subst hq_eq
    dsimp only
    clear hfind
    induction assigns with
    | nil => simp at hmem
    | cons hd tl ih =>
      rw [List.map_cons, List.nodup_cons] at hnodup
      rcases List.mem_cons.mp hmem with rfl | hm_tl
      · rcases List.mem_cons.mp hq_mem with heq | hq_tl
        · exact (Prod.mk.inj heq).2
        · exact absurd (List.mem_map_of_mem (f := Prod.fst) hq_tl) hnodup.1
      · rcases List.mem_cons.mp hq_mem with rfl | hq_tl
        · exact absurd (List.mem_map_of_mem (f := Prod.fst) hm_tl) hnodup.1
        · exact ih hnodup.2 hq_tl hm_tl

private lemma count_sat_pair_ge {K : Type*} [LinearOrder K] (col : ℕ → Fin 3 → K)
    (assigns : List (ℕ × (Fin 3 → Fin 3))) (hnodup : (assigns.map Prod.fst).Nodup)
    (c ag : Fin 3) :
    ∀ {u v : List ℕ} {π₁ π₂ : Fin 3 → Fin 3},
      u.length = v.length →
      (∀ p ∈ (u.zip v).flatMap (fun q => [(q.1, π₁), (q.2, π₂)]), p ∈ assigns) →
      (∀ j ∈ u, ∀ j' ∈ v, col j ag ≤ col j (π₁ c) ∨ col j' ag ≤ col j' (π₂ c)) →
      v.length ≤
        (((u.zip v).flatMap fun q => [q.1, q.2]).filter fun j =>
          decide (col j ag ≤ col j (lookupPerm assigns j c))).length
  | [], [], _, _, _, _, _ => by simp
  | _ :: _, [], _, _, h, _, _ => by simp at h
  | [], _ :: _, _, _, h, _, _ => by simp at h
  | a :: u, b :: v, π₁, π₂, hlen, hsub, hcov => by
    have ih := count_sat_pair_ge col assigns hnodup c ag
      (u := u) (v := v) (π₁ := π₁) (π₂ := π₂) (by simp at hlen; omega)
      (fun p hp => hsub p (by simp [hp]))
      (fun j hj j' hj' => hcov j (List.mem_cons_of_mem _ hj) j' (List.mem_cons_of_mem _ hj'))
    have ha : lookupPerm assigns a = π₁ :=
      lookupPerm_eq_of_nodup hnodup (hsub (a, π₁) (by simp))
    have hb : lookupPerm assigns b = π₂ :=
      lookupPerm_eq_of_nodup hnodup (hsub (b, π₂) (by simp))
    have hor := hcov a List.mem_cons_self b List.mem_cons_self
    simp only [List.zip_cons_cons, List.flatMap_cons, List.cons_append, List.nil_append,
      List.filter_cons, ha, hb, List.length_cons]
    rcases hor with h1 | h2
    · rw [ite_eq_left (decide_eq_true h1)]
      split_ifs <;> simp <;> omega
    · rw [ite_eq_left (decide_eq_true h2)]
      split_ifs <;> simp <;> omega

private lemma count_sat_remPairs_ge {K : Type*} [LinearOrder K] (col : ℕ → Fin 3 → K)
    (assigns : List (ℕ × (Fin 3 → Fin 3))) (hnodup : (assigns.map Prod.fst).Nodup)
    (c ag : Fin 3) :
    ∀ ps : List (RemPair ℕ),
      (∀ p ∈ ps, p.Valid (fun j => classifyTriple (col j 0) (col j 1) (col j 2))) →
      (∀ q ∈ ps.flatMap (fun p => [(remPairPerms p).1, (remPairPerms p).2]), q ∈ assigns) →
      ps.length ≤
        ((remPairsElems ps).filter fun j =>
          decide (col j ag ≤ col j (lookupPerm assigns j c))).length
  | [], _, _ => by simp [remPairsElems]
  | p :: ps, hval, hsub => by
    have ih := count_sat_remPairs_ge col assigns hnodup c ag ps
      (fun r hr => hval r (List.mem_cons_of_mem _ hr))
      (fun q hq => hsub q (by rw [List.flatMap_cons]; exact List.mem_append_right _ hq))
    have hcov := remPair_color_covers col (hval p List.mem_cons_self) c ag
    have hfst : (remPairPerms p).1 ∈ assigns :=
      hsub _ (by rw [List.flatMap_cons]; exact List.mem_cons_self)
    have hsnd : (remPairPerms p).2 ∈ assigns :=
      hsub _ (by rw [List.flatMap_cons]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    cases p <;>
      (dsimp [remPairPerms] at hcov hfst hsnd
       have h1 := lookupPerm_eq_of_nodup hnodup hfst
       have h2 := lookupPerm_eq_of_nodup hnodup hsnd
       simp only [remPairsElems, List.filter_cons, h1, h2, List.length_cons]
       rcases hcov with ha | hb
       · rw [ite_eq_left (decide_eq_true ha)]; split_ifs <;> simp <;> omega
       · rw [ite_eq_left (decide_eq_true hb)]; split_ifs <;> simp <;> omega)

/-- **Master polymorphic correctness theorem for Appendix 7.2** (`techreport.tex:1525-1765`): over
any linearly ordered additive commutative monoid (in particular both `ℝ` and `ℚ`), for any odd
`m = 2k + 1` (`k ≥ 1`) and any `3 × m` demand matrix `col : ℕ → Fin 3 → K` in the cyclic
non-dictator configuration (`0` does not cover `2`, `2` does not cover `1`, `1` does not cover
`0`), each of the three candidate rows `c ∈ Fin 3` of `cyclicThreeCandidates m col`:
1. is a column-by-column permutation of `col` (so the sum across all three candidates equals the
   sum across all three agents at every column `j < m`, and every entry is nonnegative whenever
   `col` is nonnegative), and
2. locally satisfies every agent `ag ∈ Fin 3` on at least `k + 1` of the `2k + 1` projects. -/
theorem cyclicThreeCandidates_spec {K : Type*} [AddCommMonoid K] [LinearOrder K]
    (k : ℕ) (hk : 1 ≤ k) (col : ℕ → Fin 3 → K)
    (h_not_02 : ((List.range (2 * k + 1)).filter fun j => decide (col j 2 ≤ col j 0)).length ≤ k)
    (h_not_21 : ((List.range (2 * k + 1)).filter fun j => decide (col j 1 ≤ col j 2)).length ≤ k)
    (h_not_10 : ((List.range (2 * k + 1)).filter fun j => decide (col j 0 ≤ col j 1)).length ≤ k) :
    (∀ j < 2 * k + 1, ∀ c : Fin 3, ∃ ag : Fin 3,
      cyclicThreeCandidates (2 * k + 1) col c j = col j ag) ∧
    (∀ j < 2 * k + 1,
      cyclicThreeCandidates (2 * k + 1) col 0 j +
        cyclicThreeCandidates (2 * k + 1) col 1 j +
        cyclicThreeCandidates (2 * k + 1) col 2 j =
      col j 0 + col j 1 + col j 2) ∧
    (∀ (c ag : Fin 3),
      k + 1 ≤ ((List.range (2 * k + 1)).filter fun j =>
        decide (col j ag ≤ cyclicThreeCandidates (2 * k + 1) col c j)).length) := by
  let m := 2 * k + 1
  let reg : ℕ → ColRegion := fun j => classifyTriple (col j 0) (col j 1) (col j 2)
  let js := List.range m
  have hjs_def : js = List.range (2 * k + 1) := rfl
  let l1 := js.filter fun j => decide (reg j = .q1)
  let l2 := js.filter fun j => decide (reg j = .q2)
  let l3 := js.filter fun j => decide (reg j = .q3)
  let l4 := js.filter fun j => decide (reg j = .q4)
  let l5 := js.filter fun j => decide (reg j = .q5)
  let l6 := js.filter fun j => decide (reg j = .q6)
  let l7 := js.filter fun j => decide (reg j = .q7)
  have hperm7 : (l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7).Perm js := perm_seven_regions reg js
  have hsum7 :
      l1.length + l2.length + l3.length + l4.length + l5.length + l6.length + l7.length =
        2 * k + 1 := by
    have hlen := hperm7.length_eq
    simp only [List.length_append, List.length_range, js, m] at hlen
    omega
  -- Inequalities (5)–(7) (`techreport.tex:1599-1603`).
  have hregion_count : ∀ (P : ℕ → Bool) (rs : List ColRegion),
      (∀ j, P j = true ↔ reg j ∈ rs) →
      (js.filter P).length =
        (if .q1 ∈ rs then l1.length else 0) + (if .q2 ∈ rs then l2.length else 0) +
        (if .q3 ∈ rs then l3.length else 0) + (if .q4 ∈ rs then l4.length else 0) +
        (if .q5 ∈ rs then l5.length else 0) + (if .q6 ∈ rs then l6.length else 0) +
        (if .q7 ∈ rs then l7.length else 0) := by
    intro P rs hiff
    have hflt : ∀ (r : ColRegion) (l : List ℕ), (∀ j ∈ l, reg j = r) →
        (l.filter P).length = if r ∈ rs then l.length else 0 := by
      intro r l hl
      by_cases hr : r ∈ rs
      · rw [ite_eq_left hr, List.filter_eq_self.mpr]
        exact fun j hj => (hiff j).mpr (hl j hj ▸ hr)
      · rw [ite_eq_right hr, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        exact fun j hj hp => hr (hl j hj ▸ (hiff j).mp hp)
    have hperm_sub := (hperm7.filter P).length_eq
    simp only [List.filter_append, List.length_append,
      hflt .q1 l1 (fun j hj => of_decide_eq_true (List.mem_filter.mp hj).2),
      hflt .q2 l2 (fun j hj => of_decide_eq_true (List.mem_filter.mp hj).2),
      hflt .q3 l3 (fun j hj => of_decide_eq_true (List.mem_filter.mp hj).2),
      hflt .q4 l4 (fun j hj => of_decide_eq_true (List.mem_filter.mp hj).2),
      hflt .q5 l5 (fun j hj => of_decide_eq_true (List.mem_filter.mp hj).2),
      hflt .q6 l6 (fun j hj => of_decide_eq_true (List.mem_filter.mp hj).2),
      hflt .q7 l7 (fun j hj => of_decide_eq_true (List.mem_filter.mp hj).2)] at hperm_sub
    exact hperm_sub.symm
  have hineq1 : l3.length + l4.length + l6.length + l7.length ≤ k := by
    have hc := hregion_count (fun j => decide (col j 2 ≤ col j 0)) [.q3, .q4, .q6, .q7]
      (fun j => decide_eq_true_iff.trans le_ca_iff_classifyTriple)
    rw [hjs_def] at hc; simp at hc; omega
  have hineq2 : l1.length + l4.length + l5.length + l7.length ≤ k := by
    have hc := hregion_count (fun j => decide (col j 1 ≤ col j 2)) [.q1, .q4, .q5, .q7]
      (fun j => decide_eq_true_iff.trans le_bc_iff_classifyTriple)
    rw [hjs_def] at hc; simp at hc; omega
  have hineq3 : l2.length + l5.length + l6.length + l7.length ≤ k := by
    have hc := hregion_count (fun j => decide (col j 0 ≤ col j 1)) [.q2, .q5, .q6, .q7]
      (fun j => decide_eq_true_iff.trans le_ab_iff_classifyTriple)
    rw [hjs_def] at hc; simp at hc; omega
  -- Key consequences (`techreport.tex:1617-1674`): `q₁ ≥ q₆ + 1`, `q₂ ≥ q₄ + 1`, `q₃ ≥ q₅ + 1`,
  -- and `δ_s ≤ t` where `t = k - 1 - q₄ - q₅ - q₆`.
  have hq1 : l6.length + 1 ≤ l1.length := by omega
  have hq2 : l4.length + 1 ≤ l2.length := by omega
  have hq3 : l5.length + 1 ≤ l3.length := by omega
  let r1 := l1.tail.drop l6.length
  let r2 := l2.tail.drop l4.length
  let r3 := l3.tail.drop l5.length
  let t : ℕ := k - 1 - l4.length - l5.length - l6.length
  have ht_def : t = k - 1 - l4.length - l5.length - l6.length := rfl
  have ht_sum : l4.length + l5.length + l6.length + t = k - 1 := by omega
  have hr1_len : r1.length = l1.length - 1 - l6.length := by simp [r1]; omega
  have hr2_len : r2.length = l2.length - 1 - l4.length := by simp [r2]; omega
  have hr3_len : r3.length = l3.length - 1 - l5.length := by simp [r3]; omega
  have hrem_tot : r1.length + r2.length + r3.length + l7.length = 2 * t := by omega
  have hr1_le : r1.length ≤ t := by omega
  have hr2_le : r2.length ≤ t := by omega
  have hr3_le : r3.length ≤ t := by omega
  -- Every assigned permutation is one of the 6 permutations of `Fin 3`.
  set assigns := cyclicColorAssignments m col with hassigns_def
  have hassigns_expand :
      assigns =
        [(l1.headD 0, colPerm 0 2 1), (l2.headD 0, colPerm 1 0 2), (l3.headD 0, colPerm 2 1 0)] ++
        (((l1.tail.take l6.length).zip l6).flatMap
          fun q => [(q.1, colPerm 2 1 0), (q.2, colPerm 1 0 2)]) ++
        (((l2.tail.take l4.length).zip l4).flatMap
          fun q => [(q.1, colPerm 1 0 2), (q.2, colPerm 0 2 1)]) ++
        (((l3.tail.take l5.length).zip l5).flatMap
          fun q => [(q.1, colPerm 0 2 1), (q.2, colPerm 2 1 0)]) ++
        ((pairRemaining r1 r2 r3 l7).flatMap fun p => [(remPairPerms p).1, (remPairPerms p).2]) :=
    rfl
  have hall_perm : ∀ j : ℕ,
      let p := lookupPerm assigns j
      p = colPerm 0 1 2 ∨ p = colPerm 0 2 1 ∨ p = colPerm 1 0 2 ∨
      p = colPerm 1 2 0 ∨ p = colPerm 2 0 1 ∨ p = colPerm 2 1 0 := by
    intro j
    have hmem_perm : ∀ q ∈ assigns,
        q.2 = colPerm 0 1 2 ∨ q.2 = colPerm 0 2 1 ∨ q.2 = colPerm 1 0 2 ∨
        q.2 = colPerm 1 2 0 ∨ q.2 = colPerm 2 0 1 ∨ q.2 = colPerm 2 1 0 := by
      intro q hq
      rw [hassigns_expand] at hq
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap] at hq
      rcases hq with (((hq | hq) | hq) | hq) | ⟨rp, _, hrp⟩
      · rcases hq with rfl | rfl | rfl <;> simp
      · rcases hq with ⟨_, _, rfl | rfl⟩ <;> simp
      · rcases hq with ⟨_, _, rfl | rfl⟩ <;> simp
      · rcases hq with ⟨_, _, rfl | rfl⟩ <;> simp
      · cases rp <;> (rcases hrp with rfl | rfl <;> simp [remPairPerms])
    dsimp
    unfold lookupPerm
    cases hf : assigns.find? (fun p => p.1 == j) with
    | none => exact Or.inl rfl
    | some q => exact hmem_perm q (List.mem_of_find?_eq_some hf)
  -- Establish `(assigns.map Prod.fst).Perm js` and hence `Nodup`.
  have hl1_reg : ∀ x ∈ l1, reg x = .q1 := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hl2_reg : ∀ x ∈ l2, reg x = .q2 := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hl3_reg : ∀ x ∈ l3, reg x = .q3 := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hl4_reg : ∀ x ∈ l4, reg x = .q4 := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hl5_reg : ∀ x ∈ l5, reg x = .q5 := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hl6_reg : ∀ x ∈ l6, reg x = .q6 := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hl7_reg : ∀ x ∈ l7, reg x = .q7 := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hr1_reg : ∀ x ∈ r1, reg x = .q1 :=
    fun x hx => hl1_reg x (List.mem_of_mem_tail (List.mem_of_mem_drop hx))
  have hr2_reg : ∀ x ∈ r2, reg x = .q2 :=
    fun x hx => hl2_reg x (List.mem_of_mem_tail (List.mem_of_mem_drop hx))
  have hr3_reg : ∀ x ∈ r3, reg x = .q3 :=
    fun x hx => hl3_reg x (List.mem_of_mem_tail (List.mem_of_mem_drop hx))
  obtain ⟨hpr_len, hpr_val, hpr_perm⟩ :=
    pairRemaining_spec reg t r1 r2 r3 l7 hrem_tot hr1_le hr2_le hr3_le
      hr1_reg hr2_reg hr3_reg hl7_reg
  have hl1_split : l1.headD 0 :: (l1.tail.take l6.length ++ r1) = l1 := by
    rcases heq : l1 with _ | ⟨a, tl⟩
    · simp [heq] at hq1
    · simp [r1, heq, List.take_append_drop]
  have hl2_split : l2.headD 0 :: (l2.tail.take l4.length ++ r2) = l2 := by
    rcases heq : l2 with _ | ⟨a, tl⟩
    · simp [heq] at hq2
    · simp [r2, heq, List.take_append_drop]
  have hl3_split : l3.headD 0 :: (l3.tail.take l5.length ++ r3) = l3 := by
    rcases heq : l3 with _ | ⟨a, tl⟩
    · simp [heq] at hq3
    · simp [r3, heq, List.take_append_drop]
  have ht16_len : (l1.tail.take l6.length).length = l6.length := by simp; omega
  have ht24_len : (l2.tail.take l4.length).length = l4.length := by simp; omega
  have ht35_len : (l3.tail.take l5.length).length = l5.length := by simp; omega
  have hassigns_perm : (assigns.map Prod.fst).Perm js := by
    have hp16 := zip_flatMap_fst_perm (l1.tail.take l6.length) l6
      (colPerm 2 1 0) (colPerm 1 0 2) ht16_len
    have hp24 := zip_flatMap_fst_perm (l2.tail.take l4.length) l4
      (colPerm 1 0 2) (colPerm 0 2 1) ht24_len
    have hp35 := zip_flatMap_fst_perm (l3.tail.take l5.length) l5
      (colPerm 0 2 1) (colPerm 2 1 0) ht35_len
    have hmap_eq :
        assigns.map Prod.fst =
          [l1.headD 0, l2.headD 0, l3.headD 0] ++
          (((l1.tail.take l6.length).zip l6).flatMap
            fun p => [(p.1, colPerm 2 1 0), (p.2, colPerm 1 0 2)]).map Prod.fst ++
          (((l2.tail.take l4.length).zip l4).flatMap
            fun p => [(p.1, colPerm 1 0 2), (p.2, colPerm 0 2 1)]).map Prod.fst ++
          (((l3.tail.take l5.length).zip l5).flatMap
            fun p => [(p.1, colPerm 0 2 1), (p.2, colPerm 2 1 0)]).map Prod.fst ++
          remPairsElems (pairRemaining r1 r2 r3 l7) := by
      rw [hassigns_expand]
      simp only [List.map_append, List.map_cons, List.map_nil, remPairs_flatMap_fst]
    rw [hmap_eq]
    refine (((((List.Perm.refl _).append hp16).append hp24).append hp35).append hpr_perm).trans ?_
    refine List.Perm.trans ?_ hperm7
    rw [List.perm_iff_count]
    intro x
    have c1 : List.count x l1 = List.count x [l1.headD 0] +
        List.count x (l1.tail.take l6.length) + List.count x r1 := by
      conv_lhs => rw [← hl1_split]
      simp only [List.count_cons, List.count_append, List.count_nil]
      ring
    have c2 : List.count x l2 = List.count x [l2.headD 0] +
        List.count x (l2.tail.take l4.length) + List.count x r2 := by
      conv_lhs => rw [← hl2_split]
      simp only [List.count_cons, List.count_append, List.count_nil]
      ring
    have c3 : List.count x l3 = List.count x [l3.headD 0] +
        List.count x (l3.tail.take l5.length) + List.count x r3 := by
      conv_lhs => rw [← hl3_split]
      simp only [List.count_cons, List.count_append, List.count_nil]
      ring
    simp only [List.count_append, c1, c2, c3, List.count_cons, List.count_nil]
    ring
  have hnodup : (assigns.map Prod.fst).Nodup :=
    hassigns_perm.nodup_iff.mpr List.nodup_range
  refine ⟨?_, ?_, ?_⟩
  · intro j _ c
    exact ⟨lookupPerm assigns j c, rfl⟩
  · intro j _
    exact colPerm_sum_eq (col j) (hall_perm j)
  · intro c ag
    change k + 1 ≤ (js.filter fun j => decide (col j ag ≤ col j (lookupPerm assigns j c))).length
    rw [← (hassigns_perm.filter fun j =>
      decide (col j ag ≤ col j (lookupPerm assigns j c))).length_eq]
    -- 1. Base triple contributes `≥ 2`.
    have hj1_reg : reg (l1.headD 0) = .q1 := by
      rcases heq : l1 with _ | ⟨a, tl⟩
      · simp [heq] at hq1
      · exact hl1_reg a (by simp [heq])
    have hj2_reg : reg (l2.headD 0) = .q2 := by
      rcases heq : l2 with _ | ⟨a, tl⟩
      · simp [heq] at hq2
      · exact hl2_reg a (by simp [heq])
    have hj3_reg : reg (l3.headD 0) = .q3 := by
      rcases heq : l3 with _ | ⟨a, tl⟩
      · simp [heq] at hq3
      · exact hl3_reg a (by simp [heq])
    have hb1 : lookupPerm assigns (l1.headD 0) = colPerm 0 2 1 :=
      lookupPerm_eq_of_nodup hnodup (by simp [assigns, cyclicColorAssignments, l1, js, reg])
    have hb2 : lookupPerm assigns (l2.headD 0) = colPerm 1 0 2 :=
      lookupPerm_eq_of_nodup hnodup (by simp [assigns, cyclicColorAssignments, l2, js, reg])
    have hb3 : lookupPerm assigns (l3.headD 0) = colPerm 2 1 0 :=
      lookupPerm_eq_of_nodup hnodup (by simp [assigns, cyclicColorAssignments, l3, js, reg])
    have hbase_ge : 2 ≤
        (([l1.headD 0, l2.headD 0, l3.headD 0]).filter fun j =>
          decide (col j ag ≤ col j (lookupPerm assigns j c))).length := by
      have htr := triple_color_covers (col (l1.headD 0)) (col (l2.headD 0)) (col (l3.headD 0))
        hj1_reg hj2_reg hj3_reg c ag
      simp only [List.filter_cons, List.filter_nil, hb1, hb2, hb3, decide_eq_true_eq]
      split_ifs at htr ⊢ <;> simp_all
    -- 2. Outer pairings contribute `≥ q₆`, `≥ q₄`, `≥ q₅`.
    have hmap_flat : ∀ (uv : List (ℕ × ℕ)) (π₁ π₂ : Fin 3 → Fin 3),
        (uv.flatMap fun q => [(q.1, π₁), (q.2, π₂)]).map Prod.fst =
          uv.flatMap fun q => [q.1, q.2] := by
      intro uv π₁ π₂
      induction uv with
      | nil => rfl
      | cons q uv ih => simp [ih]
    have hp16_ge : l6.length ≤
        ((((l1.tail.take l6.length).zip l6).flatMap fun q =>
            [(q.1, colPerm 2 1 0), (q.2, colPerm 1 0 2)]).map Prod.fst
          |>.filter fun j => decide (col j ag ≤ col j (lookupPerm assigns j c))).length := by
      rw [hmap_flat]
      refine count_sat_pair_ge col assigns hnodup c ag ht16_len
        (fun p hp => by
          rw [hassigns_expand]
          simp only [List.mem_append]
          exact Or.inl (Or.inl (Or.inl (Or.inr hp))))
        (fun j hj j' hj' =>
          (outer_pair_color_covers (col j) (col j') c ag).1
            (hl1_reg j (List.mem_of_mem_tail (List.mem_of_mem_take hj))) (hl6_reg j' hj'))
    have hp24_ge : l4.length ≤
        ((((l2.tail.take l4.length).zip l4).flatMap fun q =>
            [(q.1, colPerm 1 0 2), (q.2, colPerm 0 2 1)]).map Prod.fst
          |>.filter fun j => decide (col j ag ≤ col j (lookupPerm assigns j c))).length := by
      rw [hmap_flat]
      refine count_sat_pair_ge col assigns hnodup c ag ht24_len
        (fun p hp => by
          rw [hassigns_expand]
          simp only [List.mem_append]
          exact Or.inl (Or.inl (Or.inr hp)))
        (fun j hj j' hj' =>
          (outer_pair_color_covers (col j) (col j') c ag).2.1
            (hl2_reg j (List.mem_of_mem_tail (List.mem_of_mem_take hj))) (hl4_reg j' hj'))
    have hp35_ge : l5.length ≤
        ((((l3.tail.take l5.length).zip l5).flatMap fun q =>
            [(q.1, colPerm 0 2 1), (q.2, colPerm 2 1 0)]).map Prod.fst
          |>.filter fun j => decide (col j ag ≤ col j (lookupPerm assigns j c))).length := by
      rw [hmap_flat]
      refine count_sat_pair_ge col assigns hnodup c ag ht35_len
        (fun p hp => by
          rw [hassigns_expand]
          simp only [List.mem_append]
          exact Or.inl (Or.inr hp))
        (fun j hj j' hj' =>
          (outer_pair_color_covers (col j) (col j') c ag).2.2
            (hl3_reg j (List.mem_of_mem_tail (List.mem_of_mem_take hj))) (hl5_reg j' hj'))
    -- 3. Remaining pairings contribute `≥ t`.
    have hprem_ge : t ≤
        ((remPairsElems (pairRemaining r1 r2 r3 l7)).filter
          fun j => decide (col j ag ≤ col j (lookupPerm assigns j c))).length := by
      rw [← hpr_len]
      exact count_sat_remPairs_ge col assigns hnodup c ag _ hpr_val
        (fun q hq => by rw [hassigns_expand]; exact List.mem_append_right _ hq)
    have hsplit_len :
        ((assigns.map Prod.fst).filter
          fun j => decide (col j ag ≤ col j (lookupPerm assigns j c))).length =
        (([l1.headD 0, l2.headD 0, l3.headD 0]).filter
          fun j => decide (col j ag ≤ col j (lookupPerm assigns j c))).length +
        ((((l1.tail.take l6.length).zip l6).flatMap
            fun q => [(q.1, colPerm 2 1 0), (q.2, colPerm 1 0 2)]).map Prod.fst
          |>.filter fun j => decide (col j ag ≤ col j (lookupPerm assigns j c))).length +
        ((((l2.tail.take l4.length).zip l4).flatMap
            fun q => [(q.1, colPerm 1 0 2), (q.2, colPerm 0 2 1)]).map Prod.fst
          |>.filter fun j => decide (col j ag ≤ col j (lookupPerm assigns j c))).length +
        ((((l3.tail.take l5.length).zip l5).flatMap
            fun q => [(q.1, colPerm 0 2 1), (q.2, colPerm 2 1 0)]).map Prod.fst
          |>.filter fun j => decide (col j ag ≤ col j (lookupPerm assigns j c))).length +
        ((remPairsElems (pairRemaining r1 r2 r3 l7)).filter
          fun j => decide (col j ag ≤ col j (lookupPerm assigns j c))).length := by
      rw [hassigns_expand]
      simp only [List.map_append, List.map_cons, List.map_nil, List.filter_append,
        List.length_append, remPairs_flatMap_fst]
    rw [hsplit_len]
    omega

/-- Full polymorphic 3-agent solver for odd `m = 2k + 1` (`k ≥ 1`) over any linearly ordered ring:
checks if any single agent `0, 1, 2` already `(k + 1)`-covers the other two; otherwise orients the
3-cycle (swapping agents `1` and `2` if agent `0` covers `2` instead of `1`) and returns the first
candidate in `cyclicThreeCandidates` whose total sum is at most `1` (`techreport.tex:1525-1765`). -/
@[expose] def solveThreeOdd {K : Type*} [Ring K] [LinearOrder K] (k : ℕ) (d : Fin 3 → ℕ → K) : ℕ →
  K :=
  let m := 2 * k + 1
  let covers (x y : ℕ → K) : Bool :=
    decide (k + 1 ≤ ((List.range m).filter fun j => decide (y j ≤ x j)).length)
  if covers (d 0) (d 1) && covers (d 0) (d 2) then d 0
  else if covers (d 1) (d 0) && covers (d 1) (d 2) then d 1
  else if covers (d 2) (d 0) && covers (d 2) (d 1) then d 2
  else
    let perm : Fin 3 → Fin 3 := if covers (d 0) (d 1) then colPerm 0 1 2 else colPerm 0 2 1
    let col : ℕ → Fin 3 → K := fun j ag => d (perm ag) j
    let cand := cyclicThreeCandidates m col
    if ((List.range m).map (cand 0)).sum ≤ 1 then cand 0
    else if ((List.range m).map (cand 1)).sum ≤ 1 then cand 1
    else cand 2

/-- Pairwise coverage for odd `m = 2k + 1` over any linear order. -/
private lemma list_covers_odd_total {K : Type*} [LinearOrder K] (k : ℕ) (x y : ℕ → K) :
    k + 1 ≤ ((List.range (2 * k + 1)).filter fun j => decide (y j ≤ x j)).length ∨
    k + 1 ≤ ((List.range (2 * k + 1)).filter fun j => decide (x j ≤ y j)).length := by
  have h : ∀ l : List ℕ,
      l.length ≤ (l.filter fun j => decide (y j ≤ x j)).length +
                 (l.filter fun j => decide (x j ≤ y j)).length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.filter_cons, List.length_cons]
      rcases le_total (y a) (x a) with h1 | h2
      · rw [ite_eq_left (decide_eq_true h1)]; split_ifs <;> simp <;> omega
      · rw [ite_eq_left (decide_eq_true h2)]; split_ifs <;> simp <;> omega
  have htot := h (List.range (2 * k + 1))
  rw [List.length_range] at htot
  omega

/-- Polymorphic correctness of `solveThreeOdd` over any linearly ordered commutative ring (used
both for `K = ℝ` in Theorem 3 here and for `K = ℚ` in the certified polynomial-time algorithm in
`PolyTimeAlgorithms.lean`). -/
theorem solveThreeOdd_spec {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (k : ℕ) (hk : 1 ≤ k) (d : Fin 3 → ℕ → K)
    (hnonneg : ∀ ag : Fin 3, ∀ j < 2 * k + 1, 0 ≤ d ag j)
    (hsum : ∀ ag : Fin 3, ((List.range (2 * k + 1)).map (d ag)).sum ≤ 1) :
    let x := solveThreeOdd k d
    (∀ j < 2 * k + 1, 0 ≤ x j) ∧
    ((List.range (2 * k + 1)).map x).sum ≤ 1 ∧
    (∀ ag : Fin 3,
      k + 1 ≤ ((List.range (2 * k + 1)).filter fun j => decide (d ag j ≤ x j)).length) := by
  have hself : ∀ ag : Fin 3,
      k + 1 ≤ ((List.range (2 * k + 1)).filter fun j => decide (d ag j ≤ d ag j)).length := by
    intro ag
    simp only [le_rfl, decide_true, List.filter_true, List.length_range]
    omega
  have hbody : ∀ (perm : Fin 3 → Fin 3),
      Function.Surjective perm →
      ((List.range (2 * k + 1)).filter fun j => decide (d (perm 2) j ≤ d (perm 0) j)).length ≤ k →
      ((List.range (2 * k + 1)).filter fun j => decide (d (perm 1) j ≤ d (perm 2) j)).length ≤ k →
      ((List.range (2 * k + 1)).filter fun j => decide (d (perm 0) j ≤ d (perm 1) j)).length ≤ k →
      let cand := cyclicThreeCandidates (2 * k + 1) (fun j ag => d (perm ag) j)
      let x := if ((List.range (2 * k + 1)).map (cand 0)).sum ≤ 1 then cand 0
               else if ((List.range (2 * k + 1)).map (cand 1)).sum ≤ 1 then cand 1
               else cand 2
      (∀ j < 2 * k + 1, 0 ≤ x j) ∧
      ((List.range (2 * k + 1)).map x).sum ≤ 1 ∧
      (∀ ag : Fin 3,
        k + 1 ≤ ((List.range (2 * k + 1)).filter fun j => decide (d ag j ≤ x j)).length) := by
    intro perm hperm_surj hc1 hc2 hc3
    let col : ℕ → Fin 3 → K := fun j ag => d (perm ag) j
    obtain ⟨hmem_c, hsum_col, hcov_c⟩ := cyclicThreeCandidates_spec k hk col hc1 hc2 hc3
    let cand := cyclicThreeCandidates (2 * k + 1) col
    have hcand_nn : ∀ c : Fin 3, ∀ j < 2 * k + 1, 0 ≤ cand c j := by
      intro c j hj
      obtain ⟨ag, hag⟩ := hmem_c j hj c
      change 0 ≤ cyclicThreeCandidates (2 * k + 1) col c j
      rw [hag]
      exact hnonneg (perm ag) j hj
    have hcand_cov : ∀ c ag : Fin 3,
        k + 1 ≤ ((List.range (2 * k + 1)).filter fun j => decide (d ag j ≤ cand c j)).length := by
      intro c ag
      obtain ⟨ag', rfl⟩ := hperm_surj ag
      exact hcov_c c ag'
    have hsum3 :
        ((List.range (2 * k + 1)).map (cand 0)).sum +
        ((List.range (2 * k + 1)).map (cand 1)).sum +
        ((List.range (2 * k + 1)).map (cand 2)).sum ≤ 3 := by
      have hlist_add : ∀ l : List ℕ, (∀ j ∈ l, j < 2 * k + 1) →
          (l.map (cand 0)).sum + (l.map (cand 1)).sum + (l.map (cand 2)).sum =
          (l.map (fun j => col j 0)).sum + (l.map (fun j => col j 1)).sum +
          (l.map (fun j => col j 2)).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons j l ih =>
          have hj := hl j List.mem_cons_self
          have hcol : cand 0 j + cand 1 j + cand 2 j = col j 0 + col j 1 + col j 2 :=
            hsum_col j hj
          have hih := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
          simp only [List.map_cons, List.sum_cons]
          calc
            cand 0 j + (l.map (cand 0)).sum + (cand 1 j + (l.map (cand 1)).sum) +
                (cand 2 j + (l.map (cand 2)).sum)
              = (cand 0 j + cand 1 j + cand 2 j) +
                ((l.map (cand 0)).sum + (l.map (cand 1)).sum + (l.map (cand 2)).sum) := by ring
            _ = (col j 0 + col j 1 + col j 2) +
                ((l.map (col · 0)).sum + (l.map (col · 1)).sum + (l.map (col · 2)).sum) := by
                rw [hcol, hih]
            _ = _ := by ring
      rw [hlist_add _ (fun j hj => List.mem_range.mp hj)]
      have h123 : (1 : K) + 1 + 1 = 3 := by ring
      rw [← h123]
      exact add_le_add (add_le_add (hsum (perm 0)) (hsum (perm 1))) (hsum (perm 2))
    dsimp only
    by_cases hs0 : ((List.range (2 * k + 1)).map (cand 0)).sum ≤ 1
    · rw [ite_eq_left hs0]; exact ⟨hcand_nn 0, hs0, hcand_cov 0⟩
    · rw [ite_eq_right hs0]
      by_cases hs1 : ((List.range (2 * k + 1)).map (cand 1)).sum ≤ 1
      · rw [ite_eq_left hs1]; exact ⟨hcand_nn 1, hs1, hcand_cov 1⟩
      · rw [ite_eq_right hs1]
        refine ⟨hcand_nn 2, ?_, hcand_cov 2⟩
        by_contra hs2
        have hgt3 : (3 : K) <
            ((List.range (2 * k + 1)).map (cand 0)).sum +
            ((List.range (2 * k + 1)).map (cand 1)).sum +
            ((List.range (2 * k + 1)).map (cand 2)).sum := by
          have h123 : (3 : K) = 1 + 1 + 1 := by ring
          rw [h123]
          exact add_lt_add (add_lt_add (not_le.mp hs0) (not_le.mp hs1)) (not_le.mp hs2)
        exact not_le.mpr hgt3 hsum3
  unfold solveThreeOdd
  dsimp only
  by_cases h0 : (decide (k + 1 ≤ ((List.range (2 * k + 1)).filter fun j =>
        decide (d 1 j ≤ d 0 j)).length) &&
      decide (k + 1 ≤ ((List.range (2 * k + 1)).filter fun j =>
        decide (d 2 j ≤ d 0 j)).length)) = true
  · rw [ite_eq_left h0]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
    refine ⟨hnonneg 0, hsum 0, fun ag => ?_⟩
    fin_cases ag; exacts [hself 0, h0.1, h0.2]
  · rw [ite_eq_right h0]
    by_cases h1 : (decide (k + 1 ≤ ((List.range (2 * k + 1)).filter fun j =>
          decide (d 0 j ≤ d 1 j)).length) &&
        decide (k + 1 ≤ ((List.range (2 * k + 1)).filter fun j =>
          decide (d 2 j ≤ d 1 j)).length)) = true
    · rw [ite_eq_left h1]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      refine ⟨hnonneg 1, hsum 1, fun ag => ?_⟩
      fin_cases ag; exacts [h1.1, hself 1, h1.2]
    · rw [ite_eq_right h1]
      by_cases h2 : (decide (k + 1 ≤ ((List.range (2 * k + 1)).filter fun j =>
            decide (d 0 j ≤ d 2 j)).length) &&
          decide (k + 1 ≤ ((List.range (2 * k + 1)).filter fun j =>
            decide (d 1 j ≤ d 2 j)).length)) = true
      · rw [ite_eq_left h2]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        refine ⟨hnonneg 2, hsum 2, fun ag => ?_⟩
        fin_cases ag; exacts [h2.1, h2.2, hself 2]
      · rw [ite_eq_right h2]
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_le] at h0 h1 h2
        by_cases h01 : k + 1 ≤
            ((List.range (2 * k + 1)).filter fun j => decide (d 1 j ≤ d 0 j)).length
        · have h01b : decide (k + 1 ≤ ((List.range (2 * k + 1)).filter fun j =>
              decide (d 1 j ≤ d 0 j)).length) = true := decide_eq_true h01
          have hn02 := h0 h01
          have hc20 := (list_covers_odd_total k (d 0) (d 2)).resolve_left (by omega)
          have hn21 := h2 hc20
          have hc12 := (list_covers_odd_total k (d 1) (d 2)).resolve_right (by omega)
          have hn10 : ((List.range (2 * k + 1)).filter fun j => decide (d 0 j ≤ d 1 j)).length ≤
              k := by
            by_contra hge
            have := h1 (by omega)
            omega
          have hsurj : Function.Surjective (colPerm 0 1 2) := fun ag => by
            fin_cases ag; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
          have hres := hbody (colPerm 0 1 2) hsurj
            (show ((List.range (2 * k + 1)).filter fun j => decide (d 2 j ≤ d 0 j)).length ≤ k
              by omega)
            (show ((List.range (2 * k + 1)).filter fun j => decide (d 1 j ≤ d 2 j)).length ≤ k
              by omega)
            hn10
          simpa only [h01b, ↓reduceIte] using hres
        · have h01b : decide (k + 1 ≤ ((List.range (2 * k + 1)).filter fun j =>
              decide (d 1 j ≤ d 0 j)).length) = false := decide_eq_false h01
          have hc10 := (list_covers_odd_total k (d 0) (d 1)).resolve_left h01
          have hn12 := h1 hc10
          have hc21 := (list_covers_odd_total k (d 1) (d 2)).resolve_left (by omega)
          have hn20 : ((List.range (2 * k + 1)).filter fun j => decide (d 0 j ≤ d 2 j)).length ≤
              k := by
            by_contra hge
            have := h2 (by omega)
            omega
          have hsurj : Function.Surjective (colPerm 0 2 1) := fun ag => by
            fin_cases ag; exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩]
          have hres := hbody (colPerm 0 2 1) hsurj
            (show ((List.range (2 * k + 1)).filter fun j => decide (d 1 j ≤ d 0 j)).length ≤ k
              by omega)
            (show ((List.range (2 * k + 1)).filter fun j => decide (d 2 j ≤ d 1 j)).length ≤ k
              by omega)
            hn20
          simpa only [h01b, Bool.false_eq_true, ↓reduceIte] using hres

/-- Explicit budget-feasible solution generator for `3`-agent, `(2k + 1)`-project instances
(`k ≥ 1`). -/
noncomputable def threeAgentOddSolution {k : ℕ} (I : BudgetDivisionInstance 3 (2 * k + 1))
    (j : Fin (2 * k + 1)) : ℝ := by
  classical
  exact solveThreeOdd k
    (fun ag t => if ht : t < 2 * k + 1 then I.demand ag ⟨t, ht⟩ else 0) j.val

private lemma list_range_map_sum_eq_fin_sum {m : ℕ} (f : ℕ → ℝ) :
    ((List.range m).map f).sum = ∑ j : Fin m, f j.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction m with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private lemma list_range_filter_length_eq_card {m : ℕ} (p : ℕ → Prop) [DecidablePred p] :
    ((List.range m).filter fun j => decide (p j)).length =
      (Finset.univ.filter fun j : Fin m => p j.val).card := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun t => if p t then 1 else 0)]
  induction m with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
    simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]; split_ifs <;> simp

/-- **Theorem 3 (existence)** (`\label{thm3}`, `techreport.tex:704-714, 1496-1766`): when
`τ = m / 2`, every instance with `3` agents and `m ≥ 3` projects admits a budget-feasible solution
satisfying all three agents. -/
theorem allAgentsSat_half_three_agents {m : ℕ} (hm : 3 ≤ m) (I : BudgetDivisionInstance 3 m) :
    I.AllAgentsSat ((m : ℝ) / 2) := by
  classical
  have hodd : ∀ (k : ℕ), 1 ≤ k → ∀ I' : BudgetDivisionInstance 3 (2 * k + 1),
      IsBudgetFeasible (threeAgentOddSolution I') ∧
        I'.SatisfiesAll (((2 * k + 1 : ℕ) : ℝ) / 2) (threeAgentOddSolution I') := by
    intro k hk I'
    let d : Fin 3 → ℕ → ℝ := fun ag t =>
      if ht : t < 2 * k + 1 then I'.demand ag ⟨t, ht⟩ else 0
    have hd_fin : ∀ (ag : Fin 3) (j : Fin (2 * k + 1)), d ag j.val = I'.demand ag j :=
      fun _ j => dite_eq_left j.isLt
    have hnn : ∀ ag : Fin 3, ∀ t < 2 * k + 1, 0 ≤ d ag t := fun ag t ht => by
      dsimp [d]; rw [dite_eq_left ht]; exact I'.demand_nonneg ag ⟨t, ht⟩
    have hsm : ∀ ag : Fin 3, ((List.range (2 * k + 1)).map (d ag)).sum ≤ 1 := fun ag => by
      rw [list_range_map_sum_eq_fin_sum]; simpa only [hd_fin] using I'.sum_demand_le_one ag
    obtain ⟨hx_nn, hx_sum, hx_cov⟩ := solveThreeOdd_spec k hk d hnn hsm
    have heq : ∀ j : Fin (2 * k + 1), threeAgentOddSolution I' j = solveThreeOdd k d j.val :=
      fun j => by unfold threeAgentOddSolution; convert rfl
    refine ⟨⟨fun j => heq j ▸ hx_nn j.val j.isLt, ?_⟩, fun ag => ?_⟩
    · rw [totalBudget_eq_sum]
      rw [list_range_map_sum_eq_fin_sum] at hx_sum; simpa [heq] using hx_sum
    · rw [BudgetDivisionInstance.satisfies_iff_covers, covers_half_iff, coverCount_eq_card_filter]
      have hcov := hx_cov ag
      rw [list_range_filter_length_eq_card (fun t => d ag t ≤ solveThreeOdd k d t)] at hcov
      have hcongr :
          (Finset.univ.filter fun j : Fin (2 * k + 1) => d ag j.val ≤ solveThreeOdd k d j.val) =
          (Finset.univ.filter fun j : Fin (2 * k + 1) =>
            I'.demand ag j ≤ threeAgentOddSolution I' j) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd_fin, heq j]
      rw [hcongr] at hcov; omega
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨k, hk⟩
  · have hm_eq : m = 2 * (r - 1) + 2 := by omega
    subst hm_eq
    have hobs := even_projects_of_odd_projects_half (n := 3) (k := r - 1) (ρ := 1)
      threeAgentOddSolution (fun I' => by
        obtain ⟨hf, hs⟩ := hodd (r - 1) (by omega) I'
        exact ⟨hf, by rw [(I'.satisfiesAll_iff_satisfiedCount_eq _ _).mp hs]; norm_num⟩) I
    refine ⟨extendByZero (threeAgentOddSolution (dropLastProject I)), hobs.1, ?_⟩
    rw [I.satisfiesAll_iff_satisfiedCount_eq]
    have hle := I.satisfiedCount_le (((2 * (r - 1) + 2 : ℕ) : ℝ) / 2)
      (extendByZero (threeAgentOddSolution (dropLastProject I)))
    have hge : 3 ≤ I.satisfiedCount (((2 * (r - 1) + 2 : ℕ) : ℝ) / 2)
        (extendByZero (threeAgentOddSolution (dropLastProject I))) :=
      by exact_mod_cast (by linarith [hobs.2] : (3 : ℝ) ≤ (I.satisfiedCount _ _ : ℝ))
    omega
  · subst hk; obtain ⟨hf, hs⟩ := hodd k (by omega) I; exact ⟨threeAgentOddSolution I, hf, hs⟩

end Papers.arxiv_2502_00484
